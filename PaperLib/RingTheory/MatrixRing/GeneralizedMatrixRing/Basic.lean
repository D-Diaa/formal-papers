module

public import PaperLib.RingTheory.Morita.Context.Defs
public import Mathlib.Data.Matrix.Mul

/-!
# Generalized Matrix Pairings, Associativity, Block Calculus, and Realizations

This module develops generalized matrix rings over arbitrary (possibly non-unital) associative
diagonal rings $R_i = M_{ii}$ and abelian groups $M_{ij}$ ($i \neq j$):

1. Generalized matrix prepairings (`PaperLib.Ring.GeneralizedMatrixPrepairing`), their
   non-associative matrix rings (`PaperLib.Ring.GeneralizedMatrixPrepairing.NonAssocMatrixRing`),
   and the exact equivalence showing that matrix multiplication is associative if and only if the
   underlying pairings satisfy $(a \circ b) \circ c = a \circ (b \circ c)$ across all index
   quadruples (`PaperLib.Ring.GeneralizedMatrixPrepairing.nonAssocMatrixRing_mul_assoc_iff`).
2. Associative generalized matrix pairings (`PaperLib.Ring.GeneralizedMatrixPairing`), their
   associative non-unital matrix rings (`PaperLib.Ring.GeneralizedMatrixPairing.MatrixRing`), and
   unitality (`PaperLib.Ring.GeneralizedMatrixPairing.IsUnital`,
   `PaperLib.Ring.GeneralizedMatrixPairing.MatrixRing.instRing`).
3. Elementary block embeddings `single` ($\mathfrak{G}_{ij}$), block subgroups
   `blockAddSubgroup`, diagonal subring `diagSubring`, off-diagonal subgroup `offDiagAddSubgroup`,
   the canonical decomposition $x = x_{\mathrm{diag}} + x_{\mathrm{off}}$, and `single` laws.
4. Concrete realizations: square matrices $M_\iota(R)$ via
   `PaperLib.Ring.GeneralizedMatrixPairing.ofMatrix` (`matrixRingEquivMatrix`) and $2 \times 2$
   Morita context algebras via `PaperLib.Ring.GeneralizedMatrixPairing.ofMoritaPairing`
   (`matrixRingEquivMorita`).

## Main definitions

- `PaperLib.Ring.GeneralizedMatrixPrepairing`,
  `PaperLib.Ring.GeneralizedMatrixPrepairing.NonAssocMatrixRing`
- `PaperLib.Ring.GeneralizedMatrixPairing`, `PaperLib.Ring.GeneralizedMatrixPairing.MatrixRing`,
  `PaperLib.Ring.GeneralizedMatrixPairing.IsUnital`
- `PaperLib.Ring.GeneralizedMatrixPairing.single`,
  `PaperLib.Ring.GeneralizedMatrixPairing.blockAddSubgroup`,
  `PaperLib.Ring.GeneralizedMatrixPairing.diag`,
  `PaperLib.Ring.GeneralizedMatrixPairing.diagSubring`,
  `PaperLib.Ring.GeneralizedMatrixPairing.offDiagAddSubgroup`,
  `PaperLib.Ring.GeneralizedMatrixPairing.diagPart`,
  `PaperLib.Ring.GeneralizedMatrixPairing.offDiagPart`
- `PaperLib.Ring.GeneralizedMatrixPairing.ofMatrix`,
  `PaperLib.Ring.GeneralizedMatrixPairing.matrixRingEquivMatrix`,
  `PaperLib.Ring.GeneralizedMatrixPairing.MoritaBlock`,
  `PaperLib.Ring.GeneralizedMatrixPairing.ofMoritaPairing`,
  `PaperLib.Ring.GeneralizedMatrixPairing.matrixRingEquivMorita`

## Main results

- `PaperLib.Ring.GeneralizedMatrixPrepairing.nonAssocMatrixRing_mul_assoc_iff`
- `PaperLib.Ring.GeneralizedMatrixPairing.single_mul_mul_single`
- `PaperLib.Ring.GeneralizedMatrixPairing.diagPart_add_offDiagPart`

## References

- P. Krylov and A. Tuganbaev, *Formal Matrices*, Springer, Cham, 2017,
  DOI `10.1007/978-3-319-53907-2`.
- T. Y. Lam, *Lectures on Modules and Rings*, Springer, New York, 1999,
  DOI `10.1007/978-1-4612-0525-8`.
- J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, AMS, 2001,
  DOI `10.1090/gsm/030`.
- S. A. Amitsur, *Rings of quotients and Morita contexts*, J. Algebra 17 (1971), 273–298,
  DOI `10.1016/0021-8693(71)90034-2`.
- A. D. Sands, *Radicals and Morita contexts*, J. Algebra 24 (1973), 335–345,
  DOI `10.1016/0021-8693(73)90143-9`.
-/

public section

namespace PaperLib.Ring

/-! ### Generalized matrix prepairings and the associativity equivalence -/

section PrepairingDefs

variable (ι : Type*) (M : ι → ι → Type*)
  [∀ i j, AddCommGroup (M i j)] [∀ i, Mul (M i i)]

/-- A generalized matrix prepairing on an indexed family `M i j` of abelian groups whose diagonal
groups `M i i` carry multiplication `(*)` : a family of biadditive block multiplications
`M i j → M j k → M i k` restricting to `(*)` on each diagonal `M i i`. -/
@[ext]
structure GeneralizedMatrixPrepairing where
  /-- Biadditive block multiplication `M i j → M j k → M i k`. -/
  mul : ∀ {i j k : ι}, M i j → M j k → M i k
  /-- Diagonal restriction agrees with multiplication `(*)` in `M i i`. -/
  mul_diag : ∀ {i : ι} (a b : M i i), mul a b = a * b
  /-- Left additivity of block multiplication. -/
  add_mul : ∀ {i j k : ι} (a₁ a₂ : M i j) (b : M j k), mul (a₁ + a₂) b = mul a₁ b + mul a₂ b
  /-- Right additivity of block multiplication. -/
  mul_add : ∀ {i j k : ι} (a : M i j) (b₁ b₂ : M j k), mul a (b₁ + b₂) = mul a b₁ + mul a b₂

end PrepairingDefs

namespace GeneralizedMatrixPrepairing

section PrepairingRingStruct

variable {ι : Type*} {M : ι → ι → Type*}
  [∀ i j, AddCommGroup (M i j)] [∀ i, Mul (M i i)]

/-- The non-associative generalized matrix ring attached to a prepairing `P`. -/
@[ext]
structure NonAssocMatrixRing (P : GeneralizedMatrixPrepairing ι M) where
  /-- The `(i, j)`-block entry in `M i j`. -/
  entry : ∀ i j : ι, M i j

end PrepairingRingStruct

section PrepairingOps

variable {ι : Type*} {M : ι → ι → Type*}
  [∀ i j, AddCommGroup (M i j)] [∀ i, Mul (M i i)]
  (P : GeneralizedMatrixPrepairing ι M)

private lemma zero_mul_pre {i j k : ι} (b : M j k) : P.mul (0 : M i j) b = 0 := by
  have h : P.mul (0 : M i j) b + P.mul (0 : M i j) b = P.mul (0 : M i j) b + 0 := by
    rw [← P.add_mul, zero_add, add_zero]
  exact add_left_cancel h

private lemma mul_zero_pre {i j k : ι} (a : M i j) : P.mul a (0 : M j k) = 0 := by
  have h : P.mul a (0 : M j k) + P.mul a (0 : M j k) = P.mul a (0 : M j k) + 0 := by
    rw [← P.mul_add, zero_add, add_zero]
  exact add_left_cancel h

namespace NonAssocMatrixRing

variable {P}

/-- Zero matrix in `P.NonAssocMatrixRing`. -/
instance instZero : Zero P.NonAssocMatrixRing where zero := ⟨fun _ _ ↦ 0⟩

/-- Entrywise matrix addition in `P.NonAssocMatrixRing`. -/
instance instAdd : Add P.NonAssocMatrixRing where
  add x y := ⟨fun i j ↦ x.entry i j + y.entry i j⟩

/-- Entrywise matrix negation in `P.NonAssocMatrixRing`. -/
instance instNeg : Neg P.NonAssocMatrixRing where neg x := ⟨fun i j ↦ -x.entry i j⟩

/-- Entrywise matrix subtraction in `P.NonAssocMatrixRing`. -/
instance instSub : Sub P.NonAssocMatrixRing where
  sub x y := ⟨fun i j ↦ x.entry i j - y.entry i j⟩

/-- The `(i, j)`-entry of `0 : P.NonAssocMatrixRing` is `0`. -/
@[simp, grind =] theorem zero_entry (i j : ι) : (0 : P.NonAssocMatrixRing).entry i j = 0 := rfl

/-- The `(i, j)`-entry of `x + y` is `x.entry i j + y.entry i j`. -/
@[simp, grind =] theorem add_entry (x y : P.NonAssocMatrixRing) (i j : ι) :
    (x + y).entry i j = x.entry i j + y.entry i j := rfl

/-- The `(i, j)`-entry of `-x` is `-x.entry i j`. -/
@[simp, grind =] theorem neg_entry (x : P.NonAssocMatrixRing) (i j : ι) :
    (-x).entry i j = -x.entry i j := rfl

/-- The `(i, j)`-entry of `x - y` is `x.entry i j - y.entry i j`. -/
@[simp, grind =] theorem sub_entry (x y : P.NonAssocMatrixRing) (i j : ι) :
    (x - y).entry i j = x.entry i j - y.entry i j := rfl

/-- Additive abelian group structure on `P.NonAssocMatrixRing`. -/
instance instAddCommGroup : AddCommGroup P.NonAssocMatrixRing where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext; exact add_comm _ _

/-- Matrix multiplication on `P.NonAssocMatrixRing` induced by `P.mul`. -/
instance instMul [Fintype ι] : Mul P.NonAssocMatrixRing where
  mul x y := ⟨fun i j ↦ ∑ k : ι, P.mul (x.entry i k) (y.entry k j)⟩

/-- The `(i, j)`-entry of `x * y` in `P.NonAssocMatrixRing`. -/
@[simp, grind =] theorem mul_entry [Fintype ι] (x y : P.NonAssocMatrixRing) (i j : ι) :
    (x * y).entry i j = ∑ k : ι, P.mul (x.entry i k) (y.entry k j) := rfl

/-- Non-associative non-unital ring structure on `P.NonAssocMatrixRing`. -/
instance instNonUnitalNonAssocRing [Fintype ι] : NonUnitalNonAssocRing P.NonAssocMatrixRing where
  left_distrib _ _ _ := by
    ext i j; simp [mul_entry, add_entry, P.mul_add, Finset.sum_add_distrib]
  right_distrib _ _ _ := by
    ext i j; simp [mul_entry, add_entry, P.add_mul, Finset.sum_add_distrib]
  zero_mul _ := by ext i j; simp [mul_entry, zero_mul_pre]
  mul_zero _ := by ext i j; simp [mul_entry, mul_zero_pre]

end NonAssocMatrixRing

/-- Elementary matrix in `P.NonAssocMatrixRing` supported at `(i, j)`. -/
def nonAssocSingle [DecidableEq ι] (i j : ι) (m : M i j) : P.NonAssocMatrixRing where
  entry a b := if hi : i = a then if hj : j = b then hj ▸ hi ▸ m else 0 else 0

/-- The `(i, j)`-entry of `P.nonAssocSingle i j m` is `m`. -/
@[simp, grind =] theorem nonAssocSingle_entry_same [DecidableEq ι] (i j : ι) (m : M i j) :
    (P.nonAssocSingle i j m).entry i j = m := by simp [nonAssocSingle]

/-- Any entry of `P.nonAssocSingle i j m` in row `a ≠ i` vanishes. -/
@[simp] theorem nonAssocSingle_entry_of_row_ne [DecidableEq ι] {i a : ι} (hi : i ≠ a)
    (j b : ι) (m : M i j) : (P.nonAssocSingle i j m).entry a b = 0 := by
  simp [nonAssocSingle, hi]

/-- Any entry of `P.nonAssocSingle i j m` in column `b ≠ j` vanishes. -/
@[simp] theorem nonAssocSingle_entry_of_col_ne [DecidableEq ι] (i a : ι) {j b : ι}
    (hj : j ≠ b) (m : M i j) : (P.nonAssocSingle i j m).entry a b = 0 := by
  simp [nonAssocSingle, hj]

/-- Associativity characterization for generalized matrix rings: `P.NonAssocMatrixRing` is an
associative non-unital ring if and only if `P.mul (P.mul a b) c = P.mul a (P.mul b c)` holds
for all index quadruples `i, k, l, j`. -/
theorem nonAssocMatrixRing_mul_assoc_iff [Fintype ι] :
    (∀ x y z : P.NonAssocMatrixRing, (x * y) * z = x * (y * z)) ↔
      ∀ {i k l j : ι} (a : M i k) (b : M k l) (c : M l j),
        P.mul (P.mul a b) c = P.mul a (P.mul b c) := by
  classical
  have sum_mul_pre (S : Finset ι) {i k j : ι} (f : ι → M i k) (b : M k j) :
      P.mul (∑ t ∈ S, f t) b = ∑ t ∈ S, P.mul (f t) b := by
    induction S using Finset.induction with
    | empty => simp [zero_mul_pre]
    | @insert t S ht ih => simp [Finset.sum_insert ht, P.add_mul, ih]
  have mul_sum_pre (S : Finset ι) {i k j : ι} (a : M i k) (g : ι → M k j) :
      P.mul a (∑ t ∈ S, g t) = ∑ t ∈ S, P.mul a (g t) := by
    induction S using Finset.induction with
    | empty => simp [mul_zero_pre]
    | @insert t S ht ih => simp [Finset.sum_insert ht, P.mul_add, ih]
  refine ⟨fun hassoc i k l j a b c ↦ ?_, fun hassoc x y z ↦ ?_⟩
  · have h := congr_arg (fun w : P.NonAssocMatrixRing ↦ w.entry i j)
      (hassoc (P.nonAssocSingle i k a) (P.nonAssocSingle k l b) (P.nonAssocSingle l j c))
    have hL : ((P.nonAssocSingle i k a * P.nonAssocSingle k l b) *
        P.nonAssocSingle l j c).entry i j = P.mul (P.mul a b) c := by
      rw [NonAssocMatrixRing.mul_entry, Finset.sum_eq_single l]
      · rw [NonAssocMatrixRing.mul_entry, Finset.sum_eq_single k]
        · simp
        · intro r _ hr; simp [hr.symm, zero_mul_pre]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      · intro r _ hr; simp [hr.symm, mul_zero_pre]
      · intro hl; exact (hl (Finset.mem_univ l)).elim
    have hR : (P.nonAssocSingle i k a * (P.nonAssocSingle k l b *
        P.nonAssocSingle l j c)).entry i j = P.mul a (P.mul b c) := by
      rw [NonAssocMatrixRing.mul_entry, Finset.sum_eq_single k]
      · rw [NonAssocMatrixRing.mul_entry, Finset.sum_eq_single l]
        · simp
        · intro r _ hr; simp [hr.symm, mul_zero_pre]
        · intro hl; exact (hl (Finset.mem_univ l)).elim
      · intro r _ hr; simp [hr.symm, zero_mul_pre]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    rw [hL, hR] at h
    exact h
  · ext i j
    simp only [NonAssocMatrixRing.mul_entry]
    rw [Finset.sum_congr rfl (fun l _ ↦ sum_mul_pre Finset.univ _ _),
      Finset.sum_congr rfl (fun k _ ↦ mul_sum_pre Finset.univ _ _), Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ hassoc _ _ _

end PrepairingOps

end GeneralizedMatrixPrepairing

/-! ### Associative generalized matrix pairings and matrix rings -/

section PairingDefs

variable (ι : Type*) (M : ι → ι → Type*)
  [∀ i j, AddCommGroup (M i j)] [∀ i, Mul (M i i)]

/-- An associative generalized matrix pairing on an indexed family `M i j` of abelian groups whose
diagonal groups `M i i` carry multiplication `(*)`. -/
@[ext]
structure GeneralizedMatrixPairing where
  /-- Biadditive block multiplication `M i j → M j k → M i k`. -/
  mul : ∀ {i j k : ι}, M i j → M j k → M i k
  /-- Diagonal restriction agrees with multiplication `(*)` in `M i i`. -/
  mul_diag : ∀ {i : ι} (a b : M i i), mul a b = a * b
  /-- Left additivity of block multiplication. -/
  add_mul : ∀ {i j k : ι} (a₁ a₂ : M i j) (b : M j k), mul (a₁ + a₂) b = mul a₁ b + mul a₂ b
  /-- Right additivity of block multiplication. -/
  mul_add : ∀ {i j k : ι} (a : M i j) (b₁ b₂ : M j k), mul a (b₁ + b₂) = mul a b₁ + mul a b₂
  /-- Mixed associativity across all index quadruples `i, j, k, l`. -/
  mul_assoc : ∀ {i j k l : ι} (a : M i j) (b : M j k) (c : M k l),
    mul (mul a b) c = mul a (mul b c)

end PairingDefs

namespace GeneralizedMatrixPairing

section MatrixRingStruct

variable {ι : Type*} {M : ι → ι → Type*}
  [∀ i j, AddCommGroup (M i j)] [∀ i, Mul (M i i)]

/-- The generalized matrix ring `G(P)` attached to an associative pairing `P`. -/
@[ext]
structure MatrixRing (P : GeneralizedMatrixPairing ι M) where
  /-- The `(i, j)`-block entry in `M i j`. -/
  entry : ∀ i j : ι, M i j

end MatrixRingStruct

section PairingAlgebra

variable {ι : Type*} {M : ι → ι → Type*}
  [∀ i j, AddCommGroup (M i j)] [∀ i, Mul (M i i)]
  (P : GeneralizedMatrixPairing ι M)

/-- Forgetful map from an associative pairing `P` to its underlying prepairing. -/
def toPrepairing : GeneralizedMatrixPrepairing ι M :=
  ⟨P.mul, P.mul_diag, P.add_mul, P.mul_add⟩

/-- Unfolding equation for `GeneralizedMatrixPairing.toPrepairing`. -/
theorem toPrepairing_def :
    P.toPrepairing = ⟨P.mul, P.mul_diag, P.add_mul, P.mul_add⟩ := by rfl

/-- Construct an associative generalized matrix pairing from a prepairing satisfying mixed
associativity. -/
def ofPrepairing (Q : GeneralizedMatrixPrepairing ι M)
    (hassoc : ∀ {i j k l : ι} (a : M i j) (b : M j k) (c : M k l),
      Q.mul (Q.mul a b) c = Q.mul a (Q.mul b c)) :
    GeneralizedMatrixPairing ι M :=
  ⟨Q.mul, Q.mul_diag, Q.add_mul, Q.mul_add, hassoc⟩

/-- Left zero absorption for pairing multiplication. -/
@[simp, grind =] theorem zero_mul {i j k : ι} (b : M j k) : P.mul (0 : M i j) b = 0 :=
  P.toPrepairing.zero_mul_pre b

/-- Right zero absorption for pairing multiplication. -/
@[simp, grind =] theorem mul_zero {i j k : ι} (a : M i j) : P.mul a (0 : M j k) = 0 :=
  P.toPrepairing.mul_zero_pre a

/-- Left negation compatibility for pairing multiplication. -/
@[simp] theorem neg_mul {i j k : ι} (a : M i j) (b : M j k) :
    P.mul (-a) b = -P.mul a b :=
  eq_neg_of_add_eq_zero_left <| by rw [← P.add_mul, neg_add_cancel, P.zero_mul]

/-- Right negation compatibility for pairing multiplication. -/
@[simp] theorem mul_neg {i j k : ι} (a : M i j) (b : M j k) :
    P.mul a (-b) = -P.mul a b :=
  eq_neg_of_add_eq_zero_left <| by rw [← P.mul_add, neg_add_cancel, P.mul_zero]

/-- Left subtraction compatibility for pairing multiplication. -/
theorem sub_mul {i j k : ι} (a₁ a₂ : M i j) (b : M j k) :
    P.mul (a₁ - a₂) b = P.mul a₁ b - P.mul a₂ b := by
  rw [sub_eq_add_neg, P.add_mul, P.neg_mul, ← sub_eq_add_neg]

/-- Right subtraction compatibility for pairing multiplication. -/
theorem mul_sub {i j k : ι} (a : M i j) (b₁ b₂ : M j k) :
    P.mul a (b₁ - b₂) = P.mul a b₁ - P.mul a b₂ := by
  rw [sub_eq_add_neg, P.mul_add, P.mul_neg, ← sub_eq_add_neg]

/-- Left finite-sum distribution for pairing multiplication. -/
theorem sum_mul {α : Type*} (s : Finset α) {i j k : ι} (f : α → M i j) (b : M j k) :
    P.mul (∑ x ∈ s, f x) b = ∑ x ∈ s, P.mul (f x) b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, P.add_mul, ih]

/-- Right finite-sum distribution for pairing multiplication. -/
theorem mul_sum {α : Type*} (s : Finset α) {i j k : ι} (a : M i j) (g : α → M j k) :
    P.mul a (∑ x ∈ s, g x) = ∑ x ∈ s, P.mul a (g x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, P.mul_add, ih]

/-- Canonical associative `NonUnitalRing (M i i)` instance induced by the diagonal pairing
`P.mul` via `P.mul_diag`, sharing all additive and multiplicative operations definitionally. -/
@[expose, reducible]
def diagNonUnitalRing (P : GeneralizedMatrixPairing ι M) (i : ι) : NonUnitalRing (M i i) :=
  { (inferInstance : AddCommGroup (M i i)) with
    mul := (· * ·)
    left_distrib := fun a b c ↦ by simpa only [← P.mul_diag] using P.mul_add a b c
    right_distrib := fun a b c ↦ by simpa only [← P.mul_diag] using P.add_mul a b c
    zero_mul := fun a ↦ by simpa only [← P.mul_diag] using P.zero_mul a
    mul_zero := fun a ↦ by simpa only [← P.mul_diag] using P.mul_zero a
    mul_assoc := fun a b c ↦ by simpa only [← P.mul_diag] using P.mul_assoc a b c }

namespace MatrixRing

variable {P}

/-- Zero matrix in `P.MatrixRing`. -/
instance instZero : Zero P.MatrixRing where zero := ⟨fun _ _ ↦ 0⟩

/-- Entrywise addition in `P.MatrixRing`. -/
instance instAdd : Add P.MatrixRing where add x y := ⟨fun i j ↦ x.entry i j + y.entry i j⟩

/-- Entrywise negation in `P.MatrixRing`. -/
instance instNeg : Neg P.MatrixRing where neg x := ⟨fun i j ↦ -x.entry i j⟩

/-- Entrywise subtraction in `P.MatrixRing`. -/
instance instSub : Sub P.MatrixRing where sub x y := ⟨fun i j ↦ x.entry i j - y.entry i j⟩

/-- The `(i, j)`-entry of `0 : P.MatrixRing` is `0`. -/
@[simp, grind =] theorem zero_entry (i j : ι) : (0 : P.MatrixRing).entry i j = 0 := rfl

/-- The `(i, j)`-entry of `x + y` is `x.entry i j + y.entry i j`. -/
@[simp, grind =] theorem add_entry (x y : P.MatrixRing) (i j : ι) :
    (x + y).entry i j = x.entry i j + y.entry i j := rfl

/-- The `(i, j)`-entry of `-x` is `-x.entry i j`. -/
@[simp, grind =] theorem neg_entry (x : P.MatrixRing) (i j : ι) :
    (-x).entry i j = -x.entry i j := rfl

/-- The `(i, j)`-entry of `x - y` is `x.entry i j - y.entry i j`. -/
@[simp, grind =] theorem sub_entry (x y : P.MatrixRing) (i j : ι) :
    (x - y).entry i j = x.entry i j - y.entry i j := rfl

/-- Additive abelian group structure on `P.MatrixRing`. -/
instance instAddCommGroup : AddCommGroup P.MatrixRing where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  add_comm _ _ := by ext; exact add_comm _ _

/-- The `(i, j)`-entry of a finite sum `∑ a ∈ s, f a` in `P.MatrixRing`. -/
@[simp, grind =] theorem sum_entry {α : Type*} (s : Finset α) (f : α → P.MatrixRing) (i j : ι) :
    (∑ a ∈ s, f a).entry i j = ∑ a ∈ s, (f a).entry i j :=
  map_sum (AddMonoidHom.mk ⟨fun x : P.MatrixRing ↦ x.entry i j, rfl⟩ fun _ _ ↦ rfl) f s

/-- Block matrix multiplication on `P.MatrixRing` via `P.mul`. -/
instance instMul [Fintype ι] : Mul P.MatrixRing where
  mul x y := ⟨fun i j ↦ ∑ k : ι, P.mul (x.entry i k) (y.entry k j)⟩

/-- The `(i, j)`-entry of a product `x * y` in `P.MatrixRing`. -/
@[grind =] theorem mul_entry [Fintype ι] (x y : P.MatrixRing) (i j : ι) :
    (x * y).entry i j = ∑ k : ι, P.mul (x.entry i k) (y.entry k j) := rfl

/-- Associative non-unital ring structure on `P.MatrixRing`. -/
instance instNonUnitalRing [Fintype ι] : NonUnitalRing P.MatrixRing where
  left_distrib _ _ _ := by
    ext i j; simp [mul_entry, add_entry, P.mul_add, Finset.sum_add_distrib]
  right_distrib _ _ _ := by
    ext i j; simp [mul_entry, add_entry, P.add_mul, Finset.sum_add_distrib]
  zero_mul _ := by ext i j; simp [mul_entry]
  mul_zero _ := by ext i j; simp [mul_entry]
  mul_assoc _ _ _ := by
    ext i j
    simp only [mul_entry, P.sum_mul, P.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ P.mul_assoc _ _ _

/-- Diagonal entry extraction as an additive homomorphism `P.MatrixRing →+ M i i`. -/
def diagProjAddHom (i : ι) : P.MatrixRing →+ M i i where
  toFun x := x.entry i i
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Unfolding equation for `MatrixRing.diagProjAddHom`. -/
theorem diagProjAddHom_def (i : ι) :
    (diagProjAddHom i : P.MatrixRing →+ M i i) =
      { toFun := fun x ↦ x.entry i i, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } := by rfl

/-- Evaluating `diagProjAddHom i` at `x` returns `x.entry i i`. -/
@[simp, grind =] theorem diagProjAddHom_apply (i : ι) (x : P.MatrixRing) :
    diagProjAddHom i x = x.entry i i := by rfl

end MatrixRing

/-! ### Elementary blocks, diagonal subring, and direct-sum decomposition -/

section BlockSubgroups

variable {ι : Type*} {M : ι → ι → Type*}
  [∀ i j, AddCommGroup (M i j)] [∀ i, Mul (M i i)]
  (P : GeneralizedMatrixPairing ι M)

/-- The `(i, j)`-block additive subgroup $\mathfrak{G}_{ij} \subseteq \mathfrak{G}(P)$,
consisting of matrices whose entries outside `(i, j)` vanish. -/
def blockAddSubgroup (i j : ι) : AddSubgroup P.MatrixRing where
  carrier := {x | ∀ a b : ι, ¬(i = a ∧ j = b) → x.entry a b = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy a b h := by rw [MatrixRing.add_entry, hx a b h, hy a b h, add_zero]
  neg_mem' hx a b h := by rw [MatrixRing.neg_entry, hx a b h, neg_zero]

/-- Characterization of membership in `P.blockAddSubgroup i j`. -/
@[grind =] theorem mem_blockAddSubgroup_iff {i j : ι} {x : P.MatrixRing} :
    x ∈ P.blockAddSubgroup i j ↔ ∀ a b : ι, ¬(i = a ∧ j = b) → x.entry a b = 0 := Iff.rfl

/-- Disjointness of distinct block subgroups: if `(i, j) ≠ (k, l)`, then
`P.blockAddSubgroup i j ⊓ P.blockAddSubgroup k l = ⊥`. -/
theorem blockAddSubgroup_inf_eq_bot_of_ne {i j k l : ι} (h : i ≠ k ∨ j ≠ l) :
    P.blockAddSubgroup i j ⊓ P.blockAddSubgroup k l = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [AddSubgroup.mem_inf, mem_blockAddSubgroup_iff, mem_blockAddSubgroup_iff] at hx
  rw [AddSubgroup.mem_bot]
  ext a b
  by_cases hij : i = a ∧ j = b
  · exact hx.2 a b fun hkl ↦ h.elim (fun hik ↦ hik (hij.1.trans hkl.1.symm))
      (fun hjl ↦ hjl (hij.2.trans hkl.2.symm))
  · exact hx.1 a b hij

end BlockSubgroups

section Blocks

variable [DecidableEq ι]

/-- Elementary block matrix `single P i j m` having `m : M i j` at position `(i, j)` and `0`
elsewhere. -/
def single (i j : ι) (m : M i j) : P.MatrixRing where
  entry a b := if hi : i = a then if hj : j = b then hj ▸ hi ▸ m else 0 else 0

/-- The `(i, j)`-entry of `single P i j m` is `m`. -/
@[simp, grind =] theorem single_entry_same (i j : ι) (m : M i j) :
    (P.single i j m).entry i j = m := by simp [single]

/-- Any entry of `single P i j m` in row `a ≠ i` vanishes. -/
@[simp] theorem single_entry_of_row_ne {i a : ι} (hi : i ≠ a) (j b : ι) (m : M i j) :
    (P.single i j m).entry a b = 0 := by simp [single, hi]

/-- Any entry of `single P i j m` in column `b ≠ j` vanishes. -/
@[simp] theorem single_entry_of_col_ne (i a : ι) {j b : ι} (hj : j ≠ b) (m : M i j) :
    (P.single i j m).entry a b = 0 := by simp [single, hj]

/-- Any entry `(a, b) ≠ (i, j)` of `single P i j m` vanishes. -/
theorem single_entry_of_ne {i j a b : ι} (h : ¬(i = a ∧ j = b)) (m : M i j) :
    (P.single i j m).entry a b = 0 := by
  by_cases ha : i = a
  · subst ha; exact P.single_entry_of_col_ne i i (fun hb ↦ h ⟨rfl, hb⟩) m
  · exact P.single_entry_of_row_ne ha j b m

/-- `P.single i j` is injective. -/
theorem single_injective (i j : ι) : Function.Injective (P.single i j) := fun a b hab ↦ by
  simpa using congr_arg (fun x : P.MatrixRing ↦ x.entry i j) hab

/-- `P.single i j a = P.single i j b` iff `a = b`. -/
@[simp] theorem single_inj {i j : ι} {a b : M i j} : P.single i j a = P.single i j b ↔ a = b :=
  (P.single_injective i j).eq_iff

/-- `P.single i j 0 = 0`. -/
@[simp] theorem single_zero (i j : ι) : P.single i j 0 = 0 := by
  ext a b
  by_cases ha : i = a
  · subst ha
    by_cases hb : j = b
    · subst hb; simp
    · simp [hb]
  · simp [ha]

/-- `P.single i j a = 0` iff `a = 0`. -/
@[simp] theorem single_eq_zero_iff {i j : ι} {a : M i j} : P.single i j a = 0 ↔ a = 0 := by
  rw [← P.single_zero i j, P.single_inj]

/-- `P.single i j` preserves addition. -/
theorem single_add (i j : ι) (a b : M i j) :
    P.single i j (a + b) = P.single i j a + P.single i j b := by
  ext x y
  by_cases hx : i = x
  · subst hx
    by_cases hy : j = y
    · subst hy; simp
    · simp [hy]
  · simp [hx]

/-- `P.single i j` preserves negation. -/
@[simp] theorem single_neg (i j : ι) (a : M i j) : P.single i j (-a) = -P.single i j a := by
  ext x y
  by_cases hx : i = x
  · subst hx
    by_cases hy : j = y
    · subst hy; simp
    · simp [hy]
  · simp [hx]

/-- `P.single i j` preserves subtraction. -/
theorem single_sub (i j : ι) (a b : M i j) :
    P.single i j (a - b) = P.single i j a - P.single i j b := by
  rw [sub_eq_add_neg, P.single_add, P.single_neg, ← sub_eq_add_neg]

/-- `P.single i j` as a bundled additive homomorphism `M i j →+ P.MatrixRing`. -/
def singleAddHom (i j : ι) : M i j →+ P.MatrixRing where
  toFun := P.single i j
  map_zero' := P.single_zero i j
  map_add' := P.single_add i j

/-- Unfolding equation for `singleAddHom`. -/
theorem singleAddHom_def (i j : ι) :
    P.singleAddHom i j = ⟨⟨P.single i j, P.single_zero i j⟩, P.single_add i j⟩ := by rfl

/-- Evaluating `P.singleAddHom i j` at `m` yields `P.single i j m`. -/
@[simp, grind =] theorem singleAddHom_apply (i j : ι) (m : M i j) :
    P.singleAddHom i j m = P.single i j m := by rfl

/-- `P.single i j m` lies in `P.blockAddSubgroup i j`. -/
@[simp] theorem single_mem_blockAddSubgroup (i j : ι) (m : M i j) :
    P.single i j m ∈ P.blockAddSubgroup i j :=
  fun _ _ h ↦ P.single_entry_of_ne h m

/-- Any element of `P.blockAddSubgroup i j` equals `P.single i j (x.entry i j)`. -/
theorem eq_single_of_mem_blockAddSubgroup {i j : ι} {x : P.MatrixRing}
    (hx : x ∈ P.blockAddSubgroup i j) : x = P.single i j (x.entry i j) := by
  ext a b
  by_cases h : i = a ∧ j = b
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [hx a b h, P.single_entry_of_ne h]

/-- `P.single i i` as a non-unital ring homomorphism `M i i →ₙ+* P.MatrixRing`. -/
def singleDiagHom [Fintype ι] (i : ι) :
    let _ := P.diagNonUnitalRing i
    M i i →ₙ+* P.MatrixRing :=
  let _ := P.diagNonUnitalRing i
  { toFun := P.single i i
    map_zero' := P.single_zero i i
    map_add' := P.single_add i i
    map_mul' := fun a b ↦ by
      ext x y
      by_cases hx : i = x
      · subst hx
        by_cases hy : i = y
        · subst hy
          rw [single_entry_same, MatrixRing.mul_entry, Finset.sum_eq_single i]
          · simp [P.mul_diag]
          · intro k _ hk; simp [hk.symm]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        · rw [P.single_entry_of_col_ne i i hy, MatrixRing.mul_entry]
          exact (Finset.sum_eq_zero fun k _ ↦ by
            by_cases hk : i = k
            · subst hk; simp [hy]
            · simp [hk]).symm
      · rw [P.single_entry_of_row_ne hx, MatrixRing.mul_entry]
        exact (Finset.sum_eq_zero fun k _ ↦ by simp [hx]).symm }

/-- Unfolding equation for `singleDiagHom`. -/
theorem singleDiagHom_def [Fintype ι] (i : ι) :
    (P.singleDiagHom i : M i i → P.MatrixRing) = P.single i i := by rfl

/-- Evaluating `P.singleDiagHom i` at `a` yields `P.single i i a`. -/
@[simp, grind =] theorem singleDiagHom_apply [Fintype ι] (i : ι) (a : M i i) :
    P.singleDiagHom i a = P.single i i a := by rfl

section SingleMul

variable [Fintype ι]

/-- Multiplication of matching elementary blocks:
`single P i j a * single P j k b = single P i k (P.mul a b)`. -/
@[simp] theorem single_mul_single_same (i j k : ι) (a : M i j) (b : M j k) :
    P.single i j a * P.single j k b = P.single i k (P.mul a b) := by
  ext x y
  by_cases hx : i = x
  · subst hx
    by_cases hy : k = y
    · subst hy
      rw [MatrixRing.mul_entry, single_entry_same, Finset.sum_eq_single j]
      · simp
      · intro r _ hr; simp [hr.symm]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    · rw [MatrixRing.mul_entry, P.single_entry_of_col_ne i i hy]
      exact Finset.sum_eq_zero fun r _ ↦ by simp [hy]
  · rw [MatrixRing.mul_entry, P.single_entry_of_row_ne hx]
    exact Finset.sum_eq_zero fun r _ ↦ by simp [hx]

/-- Multiplication of mismatched elementary blocks vanishes when `j ≠ k`. -/
@[simp] theorem single_mul_single_of_ne {i j k l : ι} (h : j ≠ k) (a : M i j) (b : M k l) :
    P.single i j a * P.single k l b = 0 := by
  ext x y
  rw [MatrixRing.mul_entry, MatrixRing.zero_entry]
  exact Finset.sum_eq_zero fun r _ ↦ by
    by_cases hjr : j = r
    · subst hjr; simp [h.symm]
    · simp [hjr]

/-- Entry `(i, b)` of `single P i j m * x` equals `P.mul m (x.entry j b)`. -/
@[simp] theorem single_mul_entry_same (i j b : ι) (m : M i j) (x : P.MatrixRing) :
    (P.single i j m * x).entry i b = P.mul m (x.entry j b) := by
  rw [MatrixRing.mul_entry, Finset.sum_eq_single j]
  · simp
  · intro r _ hr; simp [hr.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Any entry `(a, b)` of `single P i j m * x` with `i ≠ a` vanishes. -/
@[simp] theorem single_mul_entry_of_ne {i a : ι} (ha : i ≠ a) (j b : ι) (m : M i j)
    (x : P.MatrixRing) : (P.single i j m * x).entry a b = 0 := by
  rw [MatrixRing.mul_entry]
  exact Finset.sum_eq_zero fun r _ ↦ by simp [ha]

/-- Entry `(a, j)` of `x * single P i j m` equals `P.mul (x.entry a i) m`. -/
@[simp] theorem mul_single_entry_same (a i j : ι) (x : P.MatrixRing) (m : M i j) :
    (x * P.single i j m).entry a j = P.mul (x.entry a i) m := by
  rw [MatrixRing.mul_entry, Finset.sum_eq_single i]
  · simp
  · intro r _ hr; simp [hr.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Any entry `(a, b)` of `x * single P i j m` with `j ≠ b` vanishes. -/
@[simp] theorem mul_single_entry_of_ne (a i : ι) {j b : ι} (hb : j ≠ b) (x : P.MatrixRing)
    (m : M i j) : (x * P.single i j m).entry a b = 0 := by
  rw [MatrixRing.mul_entry]
  exact Finset.sum_eq_zero fun r _ ↦ by simp [hb]

/-- Two-sided sandwich identity
`single i j a * x * single k l b = single i l ((a ∘ x_{jk}) ∘ b)`. -/
@[simp] theorem single_mul_mul_single (i j k l : ι) (a : M i j) (x : P.MatrixRing)
    (b : M k l) :
    P.single i j a * x * P.single k l b = P.single i l (P.mul (P.mul a (x.entry j k)) b) := by
  ext r s
  by_cases hr : i = r
  · subst hr
    by_cases hs : l = s
    · subst hs
      rw [mul_single_entry_same, single_mul_entry_same, single_entry_same]
    · rw [P.mul_single_entry_of_ne _ _ hs, P.single_entry_of_col_ne i i hs]
  · rw [_root_.mul_assoc, P.single_mul_entry_of_ne hr, P.single_entry_of_row_ne hr]

end SingleMul

/-- Diagonal matrix `diag P r` with diagonal entries `r i : M i i` and `0` off the diagonal. -/
def diag (r : ∀ i : ι, M i i) : P.MatrixRing where
  entry i j := if h : i = j then h ▸ r i else 0

/-- The `(i, i)`-entry of `diag P r` is `r i`. -/
@[simp, grind =] theorem diag_entry_same (r : ∀ i : ι, M i i) (i : ι) :
    (P.diag r).entry i i = r i := by simp [diag]

/-- Any off-diagonal entry of `diag P r` vanishes. -/
@[simp] theorem diag_entry_of_ne (r : ∀ i : ι, M i i) {i j : ι} (h : i ≠ j) :
    (P.diag r).entry i j = 0 := by simp [diag, h]

/-- `P.diag` as a non-unital ring homomorphism `(∀ i, M i i) →ₙ+* P.MatrixRing`. -/
def diagRingHom [Fintype ι] :
    let _ := P.diagNonUnitalRing
    (∀ i : ι, M i i) →ₙ+* P.MatrixRing :=
  let _ := P.diagNonUnitalRing
  { toFun := P.diag
    map_zero' := by
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    map_add' := fun r s ↦ by
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    map_mul' := fun r s ↦ by
      ext i j
      by_cases h : i = j
      · subst h
        rw [diag_entry_same, MatrixRing.mul_entry, Finset.sum_eq_single i]
        · simp [P.mul_diag]
        · intro k _ hk; simp [hk.symm]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      · rw [P.diag_entry_of_ne _ h, MatrixRing.mul_entry]
        exact (Finset.sum_eq_zero fun k _ ↦ by
          by_cases hik : i = k
          · subst hik; simp [h]
          · simp [hik]).symm }

/-- Unfolding equation for `diagRingHom`. -/
theorem diagRingHom_def [Fintype ι] :
    let _ := P.diagNonUnitalRing
    (P.diagRingHom : (∀ i, M i i) → P.MatrixRing) = P.diag := by rfl

/-- Evaluating `P.diagRingHom r` gives `P.diag r`. -/
@[simp, grind =] theorem diagRingHom_apply [Fintype ι] (r : ∀ i : ι, M i i) :
    P.diagRingHom r = P.diag r := by rfl

/-- `diag P r` equals the finite sum `∑ i, single P i i (r i)`. -/
theorem diag_eq_sum_single [Fintype ι] (r : ∀ i : ι, M i i) :
    P.diag r = ∑ i : ι, P.single i i (r i) := by
  ext a b
  rw [MatrixRing.sum_entry]
  by_cases hab : a = b
  · subst hab
    rw [diag_entry_same, Finset.sum_eq_single a]
    · simp
    · intro k _ hk; simp [hk]
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  · rw [P.diag_entry_of_ne r hab]
    exact (Finset.sum_eq_zero fun k _ ↦ by
      by_cases hk : k = a
      · subst hk; exact P.single_entry_of_col_ne k k hab (r k)
      · exact P.single_entry_of_row_ne hk k b (r k)).symm

/-- Diagonal entry `(i, i)` of `∑ k, single P k k (r k)` is `r i`. -/
theorem sum_single_diag_entry_same [Fintype ι] (r : ∀ i : ι, M i i) (i : ι) :
    (∑ k : ι, P.single k k (r k)).entry i i = r i := by
  rw [← P.diag_eq_sum_single, P.diag_entry_same]

/-- Off-diagonal entry `(i, j)` (`i ≠ j`) of `∑ k, single P k k (r k)` is `0`. -/
theorem sum_single_diag_entry_of_ne [Fintype ι] (r : ∀ i : ι, M i i) {i j : ι}
    (h : i ≠ j) : (∑ k : ι, P.single k k (r k)).entry i j = 0 := by
  rw [← P.diag_eq_sum_single, P.diag_entry_of_ne r h]

end Blocks

end PairingAlgebra

section Decomposition

variable {ι : Type*} {M : ι → ι → Type*}
  [∀ i j, AddCommGroup (M i j)] [∀ i, Mul (M i i)]
  (P : GeneralizedMatrixPairing ι M)

/-- The non-unital subring of diagonal matrices in `P.MatrixRing`. -/
def diagSubring [Fintype ι] : NonUnitalSubring P.MatrixRing where
  carrier := {x | ∀ i j : ι, i ≠ j → x.entry i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy i j hij := by rw [MatrixRing.add_entry, hx i j hij, hy i j hij, add_zero]
  neg_mem' hx i j hij := by rw [MatrixRing.neg_entry, hx i j hij, neg_zero]
  mul_mem' hx hy i j hij := by
    rw [MatrixRing.mul_entry]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hik : i = k
      · subst hik; rw [hy i j hij, P.mul_zero]
      · rw [hx i k hik, P.zero_mul]

/-- Characterization of membership in `P.diagSubring`. -/
@[grind =] theorem mem_diagSubring_iff [Fintype ι] {x : P.MatrixRing} :
    x ∈ P.diagSubring ↔ ∀ i j : ι, i ≠ j → x.entry i j = 0 := Iff.rfl

/-- Every `P.diag r` belongs to `P.diagSubring`. -/
@[simp] theorem diag_mem_diagSubring [DecidableEq ι] [Fintype ι] (r : ∀ i : ι, M i i) :
    P.diag r ∈ P.diagSubring := fun _ _ hij ↦ P.diag_entry_of_ne r hij

/-- Every diagonal elementary block `P.single i i a` belongs to `P.diagSubring`. -/
@[simp] theorem single_diag_mem_diagSubring [DecidableEq ι] [Fintype ι] (i : ι) (a : M i i) :
    P.single i i a ∈ P.diagSubring := fun r s hij ↦ by
  by_cases ha : i = r
  · subst ha; exact P.single_entry_of_col_ne _ _ hij a
  · exact P.single_entry_of_row_ne ha _ _ a

/-- The additive subgroup of off-diagonal matrices in `P.MatrixRing` (vanishing diagonal). -/
def offDiagAddSubgroup : AddSubgroup P.MatrixRing where
  carrier := {x | ∀ i : ι, x.entry i i = 0}
  zero_mem' _ := rfl
  add_mem' {x y} hx hy i := by change x.entry i i + y.entry i i = 0; rw [hx i, hy i, add_zero]
  neg_mem' {x} hx i := by change -x.entry i i = 0; rw [hx i, neg_zero]

/-- Characterization of membership in `P.offDiagAddSubgroup`. -/
@[grind =] theorem mem_offDiagAddSubgroup_iff {x : P.MatrixRing} :
    x ∈ P.offDiagAddSubgroup ↔ ∀ i : ι, x.entry i i = 0 := Iff.rfl

/-- Every off-diagonal elementary block `P.single i j m` (`i ≠ j`) lies in
`P.offDiagAddSubgroup`. -/
@[simp] theorem single_mem_offDiagAddSubgroup [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (m : M i j) : P.single i j m ∈ P.offDiagAddSubgroup := fun _ ↦
  P.single_entry_of_ne (fun ⟨h1, h2⟩ ↦ hij (h1.trans h2.symm)) m

/-- Canonical diagonal projection `P.MatrixRing →+ P.MatrixRing`. -/
def diagPart [DecidableEq ι] : P.MatrixRing →+ P.MatrixRing where
  toFun x := P.diag (fun i ↦ x.entry i i)
  map_zero' := by
    ext a b
    by_cases h : a = b
    · subst h; simp
    · simp [h]
  map_add' x y := by
    ext a b
    by_cases h : a = b
    · subst h; simp
    · simp [h]

/-- Canonical off-diagonal projection `P.MatrixRing →+ P.MatrixRing`. -/
def offDiagPart [DecidableEq ι] : P.MatrixRing →+ P.MatrixRing :=
  AddMonoidHom.id P.MatrixRing - P.diagPart

/-- Diagonal entry of `P.diagPart x` equals `x.entry i i`. -/
@[simp, grind =] theorem diagPart_entry_same [DecidableEq ι] (x : P.MatrixRing) (i : ι) :
    (P.diagPart x).entry i i = x.entry i i := P.diag_entry_same (fun k ↦ x.entry k k) i

/-- Off-diagonal entry of `P.diagPart x` is `0`. -/
@[simp] theorem diagPart_entry_of_ne [DecidableEq ι] (x : P.MatrixRing) {i j : ι} (h : i ≠ j) :
    (P.diagPart x).entry i j = 0 := P.diag_entry_of_ne (fun k ↦ x.entry k k) h

/-- Diagonal entry of `P.offDiagPart x` is `0`. -/
@[simp, grind =] theorem offDiagPart_entry_same [DecidableEq ι] (x : P.MatrixRing) (i : ι) :
    (P.offDiagPart x).entry i i = 0 := by
  change x.entry i i - (P.diagPart x).entry i i = 0
  rw [P.diagPart_entry_same, sub_self]

/-- Off-diagonal entry of `P.offDiagPart x` equals `x.entry i j`. -/
@[simp] theorem offDiagPart_entry_of_ne [DecidableEq ι] (x : P.MatrixRing) {i j : ι} (h : i ≠ j) :
    (P.offDiagPart x).entry i j = x.entry i j := by
  change x.entry i j - (P.diagPart x).entry i j = x.entry i j
  rw [P.diagPart_entry_of_ne x h, sub_zero]

/-- `P.diagPart x + P.offDiagPart x = x`. -/
@[simp] theorem diagPart_add_offDiagPart [DecidableEq ι] (x : P.MatrixRing) :
    P.diagPart x + P.offDiagPart x = x := by
  simp [offDiagPart]

/-- `P.diagPart x ∈ P.diagSubring`. -/
@[simp] theorem diagPart_mem_diagSubring [DecidableEq ι] [Fintype ι] (x : P.MatrixRing) :
    P.diagPart x ∈ P.diagSubring :=
  P.diag_mem_diagSubring (fun i ↦ x.entry i i)

/-- `P.offDiagPart x ∈ P.offDiagAddSubgroup`. -/
@[simp] theorem offDiagPart_mem_offDiagAddSubgroup [DecidableEq ι] (x : P.MatrixRing) :
    P.offDiagPart x ∈ P.offDiagAddSubgroup :=
  fun i ↦ P.offDiagPart_entry_same x i

/-- Expressing `P.diagPart x` as the sum `∑ i, P.single i i (x.entry i i)`. -/
theorem diagPart_eq_sum_single [DecidableEq ι] [Fintype ι] (x : P.MatrixRing) :
    P.diagPart x = ∑ i : ι, P.single i i (x.entry i i) :=
  P.diag_eq_sum_single (fun i ↦ x.entry i i)

/-- Expressing `P.offDiagPart x` as the sum over `(Finset.univ : Finset ι).offDiag`. -/
theorem offDiagPart_eq_sum_single [DecidableEq ι] [Fintype ι] (x : P.MatrixRing) :
    P.offDiagPart x =
      ∑ p ∈ (Finset.univ : Finset ι).offDiag, P.single p.1 p.2 (x.entry p.1 p.2) := by
  ext a b
  rw [MatrixRing.sum_entry]
  by_cases hab : a = b
  · subst hab
    rw [P.offDiagPart_entry_same]
    exact (Finset.sum_eq_zero fun (p : ι × ι) hp ↦ by
      have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
      by_cases h1 : p.1 = a
      · exact P.single_entry_of_col_ne p.1 a (fun h2 ↦ hpne (h1.trans h2.symm)) _
      · exact P.single_entry_of_row_ne h1 p.2 a _).symm
  · rw [P.offDiagPart_entry_of_ne x hab, Finset.sum_eq_single (a, b)]
    · simp
    · intro p _ hp
      exact P.single_entry_of_ne (fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)) _
    · intro hmem
      exact (hmem (Finset.mem_offDiag.mpr ⟨Finset.mem_univ a, Finset.mem_univ b, hab⟩)).elim

/-- Every `x : P.MatrixRing` equals `∑ i, ∑ j, P.single i j (x.entry i j)`. -/
theorem sum_sum_single [DecidableEq ι] [Fintype ι] (x : P.MatrixRing) :
    ∑ i : ι, ∑ j : ι, P.single i j (x.entry i j) = x := by
  ext a b
  rw [MatrixRing.sum_entry, Finset.sum_eq_single a]
  · rw [MatrixRing.sum_entry, Finset.sum_eq_single b]
    · simp
    · intro j _ hj; simp [hj]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · intro i _ hi
    rw [MatrixRing.sum_entry]
    exact Finset.sum_eq_zero fun j _ ↦ P.single_entry_of_row_ne hi j b (x.entry i j)
  · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- Diagonal entry `(i, i)` of `∑ p ∈ offDiag, single p.1 p.2 (f p.1 p.2)` vanishes. -/
theorem sum_offDiag_single_entry_self [DecidableEq ι] [Fintype ι]
    (f : ∀ i j : ι, M i j) (i : ι) :
    (∑ p ∈ (Finset.univ : Finset ι).offDiag, P.single p.1 p.2 (f p.1 p.2)).entry i i = 0 := by
  rw [MatrixRing.sum_entry]
  exact Finset.sum_eq_zero fun (p : ι × ι) hp ↦ by
    have hpne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    by_cases h1 : p.1 = i
    · exact P.single_entry_of_col_ne p.1 i (fun h2 ↦ hpne (h1.trans h2.symm)) _
    · exact P.single_entry_of_row_ne h1 p.2 i _

/-- Off-diagonal entry `(i, j)` (`i ≠ j`) of
`∑ p ∈ offDiag, single p.1 p.2 (f p.1 p.2)` is `f i j`. -/
theorem sum_offDiag_single_entry_of_ne [DecidableEq ι] [Fintype ι]
    (f : ∀ i j : ι, M i j) {i j : ι} (h : i ≠ j) :
    (∑ p ∈ (Finset.univ : Finset ι).offDiag, P.single p.1 p.2 (f p.1 p.2)).entry i j = f i j := by
  rw [MatrixRing.sum_entry, Finset.sum_eq_single (i, j)]
  · simp
  · intro p _ hp
    exact P.single_entry_of_ne (fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)) _
  · intro hmem
    exact (hmem (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, h⟩)).elim

/-- Ring isomorphism between `P.diagSubring` and the direct product `∀ i, M i i`. -/
def diagSubringEquiv [DecidableEq ι] [Fintype ι] :
    let _ := P.diagNonUnitalRing
    P.diagSubring ≃+* ∀ i : ι, M i i :=
  let _ := P.diagNonUnitalRing
  { toFun := fun x i ↦ x.1.entry i i
    invFun := fun r ↦ ⟨P.diag r, P.diag_mem_diagSubring r⟩
    left_inv := fun x ↦ Subtype.ext <| by
      ext i j
      by_cases h : i = j
      · subst h; rw [P.diag_entry_same]
      · rw [P.diag_entry_of_ne _ h, (mem_diagSubring_iff P).mp x.2 i j h]
    right_inv := fun r ↦ by ext i; exact P.diag_entry_same r i
    map_mul' := fun x y ↦ by
      ext i
      change (x.1 * y.1).entry i i = x.1.entry i i * y.1.entry i i
      rw [MatrixRing.mul_entry, Finset.sum_eq_single i]
      · exact P.mul_diag _ _
      · intro k _ hk; rw [(mem_diagSubring_iff P).mp x.2 i k hk.symm, P.zero_mul]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    map_add' := fun _ _ ↦ rfl }

/-- Unfolding equation for `diagSubringEquiv`. -/
theorem diagSubringEquiv_def [DecidableEq ι] [Fintype ι] (x : P.diagSubring) (i : ι) :
    P.diagSubringEquiv x i = x.1.entry i i := by rfl

end Decomposition

/-! ### Unital generalized matrix pairings -/

section Unital

variable {ι : Type*} {M : ι → ι → Type*}
  [∀ i j, AddCommGroup (M i j)] [∀ i, Mul (M i i)] [∀ i, One (M i i)]

/-- Predicate asserting that `1 : M i i` acts as left and right identity on every block `M i j`. -/
class IsUnital (P : GeneralizedMatrixPairing ι M) : Prop where
  /-- Left unit action `P.mul (1 : M i i) m = m`. -/
  one_mul : ∀ {i j : ι} (m : M i j), P.mul (1 : M i i) m = m
  /-- Right unit action `P.mul m (1 : M j j) = m`. -/
  mul_one : ∀ {i j : ι} (m : M i j), P.mul m (1 : M j j) = m

/-- Explicit characterization of `GeneralizedMatrixPairing.IsUnital`. -/
theorem isUnital_def (P : GeneralizedMatrixPairing ι M) :
    P.IsUnital ↔
      (∀ {i j : ι} (m : M i j), P.mul (1 : M i i) m = m) ∧
        (∀ {i j : ι} (m : M i j), P.mul m (1 : M j j) = m) :=
  ⟨fun h ↦ ⟨h.one_mul, h.mul_one⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Associative unital ring structure on `P.MatrixRing` when `P` is unital. -/
instance MatrixRing.instRing (P : GeneralizedMatrixPairing ι M) [Fintype ι]
    [DecidableEq ι] [hU : P.IsUnital] : Ring P.MatrixRing where
  __ := MatrixRing.instNonUnitalRing
  one := P.diag (fun _ ↦ 1)
  one_mul x := by
    ext i j
    change (P.diag (fun _ ↦ 1) * x).entry i j = x.entry i j
    rw [MatrixRing.mul_entry, Finset.sum_eq_single i]
    · rw [P.diag_entry_same, hU.one_mul]
    · intro k _ hk; rw [P.diag_entry_of_ne _ hk.symm, P.zero_mul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  mul_one x := by
    ext i j
    change (x * P.diag (fun _ ↦ 1)).entry i j = x.entry i j
    rw [MatrixRing.mul_entry, Finset.sum_eq_single j]
    · rw [P.diag_entry_same, hU.mul_one]
    · intro k _ hk; rw [P.diag_entry_of_ne _ hk, P.mul_zero]
    · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Coherence check ensuring `MatrixRing.instRing` has no `NonUnitalRing` diamond with
`MatrixRing.instNonUnitalRing`. -/
theorem MatrixRing.instRing_toNonUnitalRing (P : GeneralizedMatrixPairing ι M) [Fintype ι]
    [DecidableEq ι] [P.IsUnital] :
    (MatrixRing.instRing P).toNonUnitalRing = MatrixRing.instNonUnitalRing := rfl

end Unital

/-! ### Canonical matrix and Morita context realizations -/

section MatrixRealization

variable (ι : Type*) (R : Type*) [NonUnitalRing R]

/-- Canonical generalized matrix pairing realizing `Matrix ι ι R` over a non-unital ring `R`. -/
@[expose] def ofMatrix : GeneralizedMatrixPairing ι (fun _ _ ↦ R) where
  mul a b := a * b
  mul_diag _ _ := rfl
  add_mul := _root_.add_mul
  mul_add := _root_.mul_add
  mul_assoc := _root_.mul_assoc

/-- Coherence check ensuring `(ofMatrix ι R).diagNonUnitalRing i` matches `[NonUnitalRing R]`. -/
theorem diagNonUnitalRing_ofMatrix (i : ι) :
    (ofMatrix ι R).diagNonUnitalRing i = (inferInstance : NonUnitalRing R) := rfl

/-- Unfolding equation for `(ofMatrix ι R).mul`. -/
@[simp, grind =] theorem ofMatrix_mul {i j k : ι} (a b : R) :
    (ofMatrix ι R).mul (i := i) (j := j) (k := k) a b = a * b := rfl

/-- Canonical ring isomorphism `(ofMatrix ι R).MatrixRing ≃+* Matrix ι ι R`. -/
def matrixRingEquivMatrix [Fintype ι] : (ofMatrix ι R).MatrixRing ≃+* Matrix ι ι R where
  toFun x := Matrix.of x.entry
  invFun A := ⟨A⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := by ext i j; rfl
  map_add' _ _ := rfl

/-- Evaluating `matrixRingEquivMatrix` at `x` returns `Matrix.of x.entry`. -/
@[simp, grind =] theorem matrixRingEquivMatrix_apply [Fintype ι]
    (x : (ofMatrix ι R).MatrixRing) : matrixRingEquivMatrix ι R x = Matrix.of x.entry := by rfl

/-- Evaluating `(matrixRingEquivMatrix ι R).symm` at `A` returns `⟨A⟩`. -/
@[simp, grind =] theorem matrixRingEquivMatrix_symm_apply [Fintype ι] (A : Matrix ι ι R) :
    (matrixRingEquivMatrix ι R).symm A = ⟨A⟩ := by rfl

/-- `ofMatrix ι R` is unital when `R` is a unital ring. -/
instance isUnital_ofMatrix (S : Type*) [Ring S] : (ofMatrix ι S).IsUnital where
  one_mul m := _root_.one_mul m
  mul_one m := _root_.mul_one m

end MatrixRealization

section MoritaRealization

universe u

/-- Block family indexed by `Bool × Bool` for a `2 × 2` Morita context `(A, P, Q, B)`. -/
@[expose, reducible] def MoritaBlock (A B P Q : Type u) : Bool → Bool → Type u
  | false, false => A
  | false, true => P
  | true, false => Q
  | true, true => B

section MoritaInstances

variable {A B P Q : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup P] [AddCommGroup Q]

/-- Additive abelian group structure on each Morita block `MoritaBlock A B P Q i j`. -/
instance instAddCommGroupMoritaBlock :
    (i j : Bool) → AddCommGroup (MoritaBlock A B P Q i j)
  | false, false => inferInstanceAs (AddCommGroup A)
  | false, true => inferInstanceAs (AddCommGroup P)
  | true, false => inferInstanceAs (AddCommGroup Q)
  | true, true => inferInstanceAs (AddCommGroup B)

end MoritaInstances

section MoritaDiagInstances

variable {A B P Q : Type u} [Ring A] [Ring B]

/-- Multiplication instance on each diagonal Morita block `MoritaBlock A B P Q i i`. -/
instance instMulMoritaBlockDiag : (i : Bool) → Mul (MoritaBlock A B P Q i i)
  | false => inferInstanceAs (Mul A)
  | true => inferInstanceAs (Mul B)

end MoritaDiagInstances

section MoritaBridge

variable {R : Type*} {A B P Q : Type u} [CommSemiring R] [Ring A] [Algebra R A]
  [Ring B] [Algebra R B]
  [AddCommGroup P] [Module R P] [Module A P] [Module Bᵐᵒᵖ P] [SMulCommClass A Bᵐᵒᵖ P]
  [AddCommGroup Q] [Module R Q] [Module B Q] [Module Aᵐᵒᵖ Q] [SMulCommClass B Aᵐᵒᵖ Q]

open MulOpposite

/-- Blockwise multiplication induced by an `Algebra.MoritaPairing`. -/
@[expose] def moritaMul (C : Algebra.MoritaPairing R A B P Q) :
    ∀ {i j k : Bool}, MoritaBlock A B P Q i j → MoritaBlock A B P Q j k → MoritaBlock A B P Q i k
  | false, false, false => fun (a₁ a₂ : A) ↦ a₁ * a₂
  | false, false, true => fun (a : A) (p : P) ↦ a • p
  | false, true, false => fun (p : P) (q : Q) ↦ C.fstPairing p q
  | false, true, true => fun (p : P) (b : B) ↦ op b • p
  | true, false, false => fun (q : Q) (a : A) ↦ op a • q
  | true, false, true => fun (q : Q) (p : P) ↦ C.sndPairing q p
  | true, true, false => fun (b : B) (q : Q) ↦ b • q
  | true, true, true => fun (b₁ b₂ : B) ↦ b₁ * b₂

/-- Canonical `Bool`-indexed `GeneralizedMatrixPairing` built from an `Algebra.MoritaPairing`. -/
@[expose] def ofMoritaPairing (C : Algebra.MoritaPairing R A B P Q) :
    GeneralizedMatrixPairing Bool (MoritaBlock A B P Q) where
  mul := moritaMul C
  mul_diag := by rintro ⟨⟩ a b <;> rfl
  add_mul := by
    rintro ⟨⟩ ⟨⟩ ⟨⟩ a₁ a₂ b <;> dsimp only [moritaMul] <;>
      simp [_root_.add_mul, add_smul, smul_add]
  mul_add := by
    rintro ⟨⟩ ⟨⟩ ⟨⟩ a b₁ b₂ <;> dsimp only [moritaMul] <;>
      simp [MulOpposite.op_add, _root_.mul_add, add_smul, smul_add]
  mul_assoc := by
    have htr (a : A) (b : B) (p : P) : op b • (a • p) = a • (op b • p) := (smul_comm a _ p).symm
    have hbl (b : B) (a : A) (q : Q) : op a • (b • q) = b • (op a • q) := (smul_comm b _ q).symm
    rintro ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩ a b c <;>
      simp [moritaMul, _root_.mul_assoc, mul_smul, op_mul, htr, hbl,
        C.fstPairing_smul_left, C.fstPairing_smul_right, C.fstPairing_balance,
        C.sndPairing_smul_left, C.sndPairing_smul_right, C.sndPairing_balance,
        C.fstPairing_smul_eq_sndPairing, C.sndPairing_smul_eq_fstPairing]

/-- `(ofMoritaPairing C).mul` on `(false, false, false)` is multiplication in `A`. -/
@[simp] theorem ofMoritaPairing_mul_fff (C : Algebra.MoritaPairing R A B P Q) (a₁ a₂ : A) :
    (ofMoritaPairing C).mul (i := false) (j := false) (k := false) a₁ a₂ = a₁ * a₂ := rfl

/-- `(ofMoritaPairing C).mul` on `(false, false, true)` is the left `A`-action on `P`. -/
@[simp] theorem ofMoritaPairing_mul_fft (C : Algebra.MoritaPairing R A B P Q) (a : A) (p : P) :
    (ofMoritaPairing C).mul (i := false) (j := false) (k := true) a p = a • p := rfl

/-- `(ofMoritaPairing C).mul` on `(false, true, false)` is `C.fstPairing`. -/
@[simp] theorem ofMoritaPairing_mul_ftf (C : Algebra.MoritaPairing R A B P Q) (p : P) (q : Q) :
    (ofMoritaPairing C).mul (i := false) (j := true) (k := false) p q = C.fstPairing p q := rfl

/-- `(ofMoritaPairing C).mul` on `(false, true, true)` is the right `B`-action on `P`. -/
@[simp] theorem ofMoritaPairing_mul_ftt (C : Algebra.MoritaPairing R A B P Q) (p : P) (b : B) :
    (ofMoritaPairing C).mul (i := false) (j := true) (k := true) p b = op b • p := rfl

/-- `(ofMoritaPairing C).mul` on `(true, false, false)` is the right `A`-action on `Q`. -/
@[simp] theorem ofMoritaPairing_mul_tff (C : Algebra.MoritaPairing R A B P Q) (q : Q) (a : A) :
    (ofMoritaPairing C).mul (i := true) (j := false) (k := false) q a = op a • q := rfl

/-- `(ofMoritaPairing C).mul` on `(true, false, true)` is `C.sndPairing`. -/
@[simp] theorem ofMoritaPairing_mul_tft (C : Algebra.MoritaPairing R A B P Q) (q : Q) (p : P) :
    (ofMoritaPairing C).mul (i := true) (j := false) (k := true) q p = C.sndPairing q p := rfl

/-- `(ofMoritaPairing C).mul` on `(true, true, false)` is the left `B`-action on `Q`. -/
@[simp] theorem ofMoritaPairing_mul_ttf (C : Algebra.MoritaPairing R A B P Q) (b : B) (q : Q) :
    (ofMoritaPairing C).mul (i := true) (j := true) (k := false) b q = b • q := rfl

/-- `(ofMoritaPairing C).mul` on `(true, true, true)` is multiplication in `B`. -/
@[simp] theorem ofMoritaPairing_mul_ttt (C : Algebra.MoritaPairing R A B P Q) (b₁ b₂ : B) :
    (ofMoritaPairing C).mul (i := true) (j := true) (k := true) b₁ b₂ = b₁ * b₂ := rfl

/-- Canonical ring isomorphism `(ofMoritaPairing C).MatrixRing ≃+* C.MatrixRing`. -/
def matrixRingEquivMorita (C : Algebra.MoritaPairing R A B P Q) :
    (ofMoritaPairing C).MatrixRing ≃+* C.MatrixRing where
  toFun x := ⟨x.entry false false, x.entry false true, x.entry true false, x.entry true true⟩
  invFun y :=
    ⟨fun i j ↦ match i, j with
      | false, false => y.tl
      | false, true => y.tr
      | true, false => y.bl
      | true, true => y.br⟩
  left_inv x := by ext ⟨⟩ ⟨⟩ <;> rfl
  right_inv y := by ext <;> rfl
  map_mul' x y := by ext <;> simp [MatrixRing.mul_entry, add_comm]
  map_add' _ _ := rfl

/-- Evaluating `matrixRingEquivMorita C` extracts the four Morita block entries. -/
@[simp, grind =] theorem matrixRingEquivMorita_apply (C : Algebra.MoritaPairing R A B P Q)
    (x : (ofMoritaPairing C).MatrixRing) :
    matrixRingEquivMorita C x =
      ⟨x.entry false false, x.entry false true, x.entry true false, x.entry true true⟩ := by rfl

end MoritaBridge

end MoritaRealization

end GeneralizedMatrixPairing

end PaperLib.Ring
