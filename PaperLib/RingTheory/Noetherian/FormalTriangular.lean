module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Noetherian.Defs

import Mathlib.RingTheory.Noetherian.Basic

/-!
# Formal Upper-Triangular Matrix Rings

Given semirings or rings `A` and `B` and an `(A, B)`-bimodule `M`, this module constructs the
formal `2 × 2` upper-triangular matrix semiring and ring
$T(A, B, M) = \begin{pmatrix} A & M \\ 0 & B \end{pmatrix}$
on the canonical carrier `FormalTriangular A B M`, and develops its coordinate calculus,
orthogonal corner idempotents, nontriviality criteria, diagonal semiring projections and
splitting, square-zero two-sided off-diagonal ideal, diagonal quotient ring isomorphism,
opposite-ring transpose isomorphism, and concrete noncommutativity and nilpotency witnesses
over `ℤ`. Left-ideal Peirce decompositions, Hesselink--Goodearl--Warfield Noetherian criteria,
and Small's asymmetric examples are planned for a future companion module.

## Main declarations

- `FormalTriangular`: formal `2 × 2` upper-triangular matrix carrier `(fst, offDiag, snd)` with
  componentwise `AddCommMonoid` / `AddCommGroup` instances and matrix `Semiring` / `Ring`
  multiplication `(a₁, m₁, b₁) * (a₂, m₂, b₂) = (a₁ * a₂, a₁ • m₂ + op b₂ • m₁, b₁ * b₂)`.
- `FormalTriangular.idemLeft`, `FormalTriangular.idemRight`: orthogonal corner idempotents
  `e₁ = ⟨1, 0, 0⟩` and `e₂ = ⟨0, 0, 1⟩` decomposing `1 = e₁ + e₂`.
- `FormalTriangular.subsingleton_iff`, `FormalTriangular.nontrivial_iff`,
  `FormalTriangular.instNontrivialLeft`, `FormalTriangular.instNontrivialRight`: subsingleton and
  nontriviality characterizations of `FormalTriangular A B M`.
- `FormalTriangular.fstHom`, `FormalTriangular.sndHom`, `FormalTriangular.diagHom`,
  `FormalTriangular.diagInl`: surjective diagonal `RingHom` projections onto `A`, `B`, `A × B`
  and the injective diagonal `RingHom` section `A × B →+* FormalTriangular A B M`.
- `FormalTriangular.offDiagIdeal`, `FormalTriangular.offDiagIdeal_eq_bot_iff`,
  `FormalTriangular.quotientOffDiagIdealRingEquiv`: the square-zero two-sided off-diagonal ideal
  `I_M = ker diagHom`, its triviality characterization, and the explicit quotient ring isomorphism
  `(FormalTriangular A B M ⧸ offDiagIdeal A B M) ≃+* A × B`.
- `FormalTriangular.OpBimodule`, `FormalTriangular.OpBimodule.linearEquiv`,
  `FormalTriangular.OpBimodule.isNoetherian_iff`, `FormalTriangular.opRingEquiv`: diamond-free
  transposed `(Bᵐᵒᵖ, Aᵐᵒᵖ)`-bimodule wrapper on `M`, its `Bᵐᵒᵖ`-linear equivalence with `M`, and
  the explicit opposite-ring transpose isomorphism
  `(FormalTriangular A B M)ᵐᵒᵖ ≃+* FormalTriangular Bᵐᵒᵖ Aᵐᵒᵖ (OpBimodule A M)`.
- `FormalTriangular.offDiagIdeal_int_ne_bot`,
  `FormalTriangular.exists_ne_zero_mul_self_eq_zero_int`,
  `FormalTriangular.exists_mul_ne_mul_int`: concrete witnesses of a nonzero square-zero
  off-diagonal ideal, nonzero square-zero elements, and noncommutativity in
  `FormalTriangular ℤ ℤ ℤ`.
-/

@[expose] public section

/-- Formal `2 × 2` upper-triangular matrix carrier
`T(A, B, M) = { (fst, offDiag, snd) ∈ A × M × B }` representing upper-triangular matrices with
`(1, 1)`-entry `fst : A`, `(1, 2)`-entry `offDiag : M`, and `(2, 2)`-entry `snd : B`. -/
@[ext]
structure FormalTriangular (A B M : Type*) where
  /-- Top-left `(1, 1)` diagonal entry in `A`. -/
  fst : A
  /-- Top-right `(1, 2)` off-diagonal bimodule entry in `M`. -/
  offDiag : M
  /-- Bottom-right `(2, 2)` diagonal entry in `B`. -/
  snd : B

namespace FormalTriangular

open MulOpposite

/-! ### 1. Additive, cast, and multiplicative coordinate API -/

section Coordinates

variable {A B M : Type*}

/-- Zero element `⟨0, 0, 0⟩` of `FormalTriangular A B M`. -/
instance instZero [Zero A] [Zero B] [Zero M] : Zero (FormalTriangular A B M) := ⟨⟨0, 0, 0⟩⟩

/-- Default element `0` of `FormalTriangular A B M`. -/
instance instInhabited [Zero A] [Zero B] [Zero M] : Inhabited (FormalTriangular A B M) := ⟨0⟩

/-- Multiplicative identity `⟨1, 0, 1⟩` of `FormalTriangular A B M`. -/
instance instOne [One A] [One B] [Zero M] : One (FormalTriangular A B M) := ⟨⟨1, 0, 1⟩⟩

/-- Componentwise addition on `FormalTriangular A B M`. -/
instance instAdd [Add A] [Add B] [Add M] : Add (FormalTriangular A B M) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.offDiag + y.offDiag, x.snd + y.snd⟩⟩

/-- Componentwise negation on `FormalTriangular A B M`. -/
instance instNeg [Neg A] [Neg B] [Neg M] : Neg (FormalTriangular A B M) :=
  ⟨fun x ↦ ⟨-x.fst, -x.offDiag, -x.snd⟩⟩

/-- Componentwise subtraction on `FormalTriangular A B M`. -/
instance instSub [Sub A] [Sub B] [Sub M] : Sub (FormalTriangular A B M) :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.offDiag - y.offDiag, x.snd - y.snd⟩⟩

/-- Diagonal natural-number cast `n ↦ ⟨n, 0, n⟩` into `FormalTriangular A B M`. -/
instance instNatCast [NatCast A] [NatCast B] [Zero M] : NatCast (FormalTriangular A B M) :=
  ⟨fun n ↦ ⟨n, 0, n⟩⟩

/-- Diagonal integer cast `n ↦ ⟨n, 0, n⟩` into `FormalTriangular A B M`. -/
instance instIntCast [IntCast A] [IntCast B] [Zero M] : IntCast (FormalTriangular A B M) :=
  ⟨fun n ↦ ⟨n, 0, n⟩⟩

/-- Upper-triangular matrix multiplication
`(a₁, m₁, b₁) * (a₂, m₂, b₂) = (a₁ * a₂, a₁ • m₂ + op b₂ • m₁, b₁ * b₂)` on
`FormalTriangular A B M`. -/
instance instMul [Mul A] [Mul B] [Add M] [SMul A M] [SMul Bᵐᵒᵖ M] :
    Mul (FormalTriangular A B M) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, x.fst • y.offDiag + op y.snd • x.offDiag, x.snd * y.snd⟩⟩

/-- Top-left `(1, 1)` entry of `0 : FormalTriangular A B M`. -/
@[simp, grind =] theorem zero_fst [Zero A] [Zero B] [Zero M] :
    (0 : FormalTriangular A B M).fst = 0 := rfl

/-- Off-diagonal `(1, 2)` entry of `0 : FormalTriangular A B M`. -/
@[simp, grind =] theorem zero_offDiag [Zero A] [Zero B] [Zero M] :
    (0 : FormalTriangular A B M).offDiag = 0 := rfl

/-- Bottom-right `(2, 2)` entry of `0 : FormalTriangular A B M`. -/
@[simp, grind =] theorem zero_snd [Zero A] [Zero B] [Zero M] :
    (0 : FormalTriangular A B M).snd = 0 := rfl

/-- Top-left `(1, 1)` entry of `1 : FormalTriangular A B M`. -/
@[simp, grind =] theorem one_fst [One A] [One B] [Zero M] :
    (1 : FormalTriangular A B M).fst = 1 := rfl

/-- Off-diagonal `(1, 2)` entry of `1 : FormalTriangular A B M`. -/
@[simp, grind =] theorem one_offDiag [One A] [One B] [Zero M] :
    (1 : FormalTriangular A B M).offDiag = 0 := rfl

/-- Bottom-right `(2, 2)` entry of `1 : FormalTriangular A B M`. -/
@[simp, grind =] theorem one_snd [One A] [One B] [Zero M] :
    (1 : FormalTriangular A B M).snd = 1 := rfl

/-- Constructor normal form for `0 : FormalTriangular A B M`. -/
@[simp] theorem mk_zero [Zero A] [Zero B] [Zero M] :
    (⟨0, 0, 0⟩ : FormalTriangular A B M) = 0 := rfl

/-- Constructor normal form for `1 : FormalTriangular A B M`. -/
@[simp] theorem mk_one [One A] [One B] [Zero M] :
    (⟨1, 0, 1⟩ : FormalTriangular A B M) = 1 := rfl

/-- Top-left `(1, 1)` entry of a sum in `FormalTriangular A B M`. -/
@[simp, grind =] theorem add_fst [Add A] [Add B] [Add M] (x y : FormalTriangular A B M) :
    (x + y).fst = x.fst + y.fst := rfl

/-- Off-diagonal `(1, 2)` entry of a sum in `FormalTriangular A B M`. -/
@[simp, grind =] theorem add_offDiag [Add A] [Add B] [Add M] (x y : FormalTriangular A B M) :
    (x + y).offDiag = x.offDiag + y.offDiag := rfl

/-- Bottom-right `(2, 2)` entry of a sum in `FormalTriangular A B M`. -/
@[simp, grind =] theorem add_snd [Add A] [Add B] [Add M] (x y : FormalTriangular A B M) :
    (x + y).snd = x.snd + y.snd := rfl

/-- Top-left `(1, 1)` entry of a negation in `FormalTriangular A B M`. -/
@[simp, grind =] theorem neg_fst [Neg A] [Neg B] [Neg M] (x : FormalTriangular A B M) :
    (-x).fst = -x.fst := rfl

/-- Off-diagonal `(1, 2)` entry of a negation in `FormalTriangular A B M`. -/
@[simp, grind =] theorem neg_offDiag [Neg A] [Neg B] [Neg M] (x : FormalTriangular A B M) :
    (-x).offDiag = -x.offDiag := rfl

/-- Bottom-right `(2, 2)` entry of a negation in `FormalTriangular A B M`. -/
@[simp, grind =] theorem neg_snd [Neg A] [Neg B] [Neg M] (x : FormalTriangular A B M) :
    (-x).snd = -x.snd := rfl

/-- Top-left `(1, 1)` entry of a difference in `FormalTriangular A B M`. -/
@[simp, grind =] theorem sub_fst [Sub A] [Sub B] [Sub M] (x y : FormalTriangular A B M) :
    (x - y).fst = x.fst - y.fst := rfl

/-- Off-diagonal `(1, 2)` entry of a difference in `FormalTriangular A B M`. -/
@[simp, grind =] theorem sub_offDiag [Sub A] [Sub B] [Sub M] (x y : FormalTriangular A B M) :
    (x - y).offDiag = x.offDiag - y.offDiag := rfl

/-- Bottom-right `(2, 2)` entry of a difference in `FormalTriangular A B M`. -/
@[simp, grind =] theorem sub_snd [Sub A] [Sub B] [Sub M] (x y : FormalTriangular A B M) :
    (x - y).snd = x.snd - y.snd := rfl

/-- Top-left `(1, 1)` entry of a natural number cast in `FormalTriangular A B M`. -/
@[simp, grind =] theorem natCast_fst [NatCast A] [NatCast B] [Zero M] (n : ℕ) :
    (n : FormalTriangular A B M).fst = n := rfl

/-- Off-diagonal `(1, 2)` entry of a natural number cast in `FormalTriangular A B M`. -/
@[simp, grind =] theorem natCast_offDiag [NatCast A] [NatCast B] [Zero M] (n : ℕ) :
    (n : FormalTriangular A B M).offDiag = 0 := rfl

/-- Bottom-right `(2, 2)` entry of a natural number cast in `FormalTriangular A B M`. -/
@[simp, grind =] theorem natCast_snd [NatCast A] [NatCast B] [Zero M] (n : ℕ) :
    (n : FormalTriangular A B M).snd = n := rfl

/-- Top-left `(1, 1)` entry of an integer cast in `FormalTriangular A B M`. -/
@[simp, grind =] theorem intCast_fst [IntCast A] [IntCast B] [Zero M] (n : ℤ) :
    (n : FormalTriangular A B M).fst = n := rfl

/-- Off-diagonal `(1, 2)` entry of an integer cast in `FormalTriangular A B M`. -/
@[simp, grind =] theorem intCast_offDiag [IntCast A] [IntCast B] [Zero M] (n : ℤ) :
    (n : FormalTriangular A B M).offDiag = 0 := rfl

/-- Bottom-right `(2, 2)` entry of an integer cast in `FormalTriangular A B M`. -/
@[simp, grind =] theorem intCast_snd [IntCast A] [IntCast B] [Zero M] (n : ℤ) :
    (n : FormalTriangular A B M).snd = n := rfl

/-- Top-left `(1, 1)` entry of a product in `FormalTriangular A B M`. -/
@[simp, grind =] theorem mul_fst [Mul A] [Mul B] [Add M] [SMul A M] [SMul Bᵐᵒᵖ M]
    (x y : FormalTriangular A B M) : (x * y).fst = x.fst * y.fst := rfl

/-- Off-diagonal `(1, 2)` entry of a product in `FormalTriangular A B M`. -/
@[simp, grind =] theorem mul_offDiag [Mul A] [Mul B] [Add M] [SMul A M] [SMul Bᵐᵒᵖ M]
    (x y : FormalTriangular A B M) :
    (x * y).offDiag = x.fst • y.offDiag + op y.snd • x.offDiag := rfl

/-- Bottom-right `(2, 2)` entry of a product in `FormalTriangular A B M`. -/
@[simp, grind =] theorem mul_snd [Mul A] [Mul B] [Add M] [SMul A M] [SMul Bᵐᵒᵖ M]
    (x y : FormalTriangular A B M) : (x * y).snd = x.snd * y.snd := rfl

/-- Componentwise additive commutative monoid structure on `FormalTriangular A B M`. -/
instance instAddCommMonoid [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid M] :
    AddCommMonoid (FormalTriangular A B M) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n x := ⟨n • x.fst, n • x.offDiag, n • x.snd⟩
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  add_comm _ _ := by ext <;> exact add_comm _ _

/-- Top-left `(1, 1)` entry of a natural-number multiple in `FormalTriangular A B M`. -/
@[simp, grind =] theorem nsmul_fst [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid M]
    (n : ℕ) (x : FormalTriangular A B M) : (n • x).fst = n • x.fst := rfl

/-- Off-diagonal `(1, 2)` entry of a natural-number multiple in `FormalTriangular A B M`. -/
@[simp, grind =] theorem nsmul_offDiag [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid M]
    (n : ℕ) (x : FormalTriangular A B M) : (n • x).offDiag = n • x.offDiag := rfl

/-- Bottom-right `(2, 2)` entry of a natural-number multiple in `FormalTriangular A B M`. -/
@[simp, grind =] theorem nsmul_snd [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid M]
    (n : ℕ) (x : FormalTriangular A B M) : (n • x).snd = n • x.snd := rfl

/-- Componentwise additive commutative group structure on `FormalTriangular A B M`. -/
instance instAddCommGroup [AddCommGroup A] [AddCommGroup B] [AddCommGroup M] :
    AddCommGroup (FormalTriangular A B M) where
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  zsmul n x := ⟨n • x.fst, n • x.offDiag, n • x.snd⟩
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _

/-- Top-left `(1, 1)` entry of an integer multiple in `FormalTriangular A B M`. -/
@[simp, grind =] theorem zsmul_fst [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    (n : ℤ) (x : FormalTriangular A B M) : (n • x).fst = n • x.fst := rfl

/-- Off-diagonal `(1, 2)` entry of an integer multiple in `FormalTriangular A B M`. -/
@[simp, grind =] theorem zsmul_offDiag [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    (n : ℤ) (x : FormalTriangular A B M) : (n • x).offDiag = n • x.offDiag := rfl

/-- Bottom-right `(2, 2)` entry of an integer multiple in `FormalTriangular A B M`. -/
@[simp, grind =] theorem zsmul_snd [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    (n : ℤ) (x : FormalTriangular A B M) : (n • x).snd = n • x.snd := rfl

end Coordinates

/-! ### 2. Semiring and ring structures, diagonal morphisms, idempotents, and off-diagonal ideal -/

section IdempotentDefs

variable {A B M : Type*} [Semiring A] [Semiring B] [AddCommMonoid M]

variable (A B M) in
/-- Top-left `(1, 1)` corner idempotent `e₁ = ⟨1, 0, 0⟩` in `FormalTriangular A B M`. -/
def idemLeft : FormalTriangular A B M := ⟨1, 0, 0⟩

/-- Definitional unfolding of `FormalTriangular.idemLeft`. -/
theorem idemLeft_def : idemLeft A B M = ⟨1, 0, 0⟩ := rfl

/-- Top-left `(1, 1)` entry of `idemLeft A B M`. -/
@[simp, grind =] theorem idemLeft_fst : (idemLeft A B M).fst = 1 := rfl

/-- Off-diagonal `(1, 2)` entry of `idemLeft A B M`. -/
@[simp, grind =] theorem idemLeft_offDiag : (idemLeft A B M).offDiag = 0 := rfl

/-- Bottom-right `(2, 2)` entry of `idemLeft A B M`. -/
@[simp, grind =] theorem idemLeft_snd : (idemLeft A B M).snd = 0 := rfl

/-- Constructor normal form for `idemLeft A B M`. -/
@[simp] theorem mk_idemLeft : (⟨1, 0, 0⟩ : FormalTriangular A B M) = idemLeft A B M := rfl

variable (A B M) in
/-- Bottom-right `(2, 2)` corner idempotent `e₂ = ⟨0, 0, 1⟩` in `FormalTriangular A B M`. -/
def idemRight : FormalTriangular A B M := ⟨0, 0, 1⟩

/-- Definitional unfolding of `FormalTriangular.idemRight`. -/
theorem idemRight_def : idemRight A B M = ⟨0, 0, 1⟩ := rfl

/-- Top-left `(1, 1)` entry of `idemRight A B M`. -/
@[simp, grind =] theorem idemRight_fst : (idemRight A B M).fst = 0 := rfl

/-- Off-diagonal `(1, 2)` entry of `idemRight A B M`. -/
@[simp, grind =] theorem idemRight_offDiag : (idemRight A B M).offDiag = 0 := rfl

/-- Bottom-right `(2, 2)` entry of `idemRight A B M`. -/
@[simp, grind =] theorem idemRight_snd : (idemRight A B M).snd = 1 := rfl

/-- Constructor normal form for `idemRight A B M`. -/
@[simp] theorem mk_idemRight : (⟨0, 0, 1⟩ : FormalTriangular A B M) = idemRight A B M := rfl

/-- Completeness `e₁ + e₂ = 1` of the corner idempotents. -/
@[simp]
theorem idemLeft_add_idemRight : idemLeft A B M + idemRight A B M = 1 := by
  ext <;> simp

end IdempotentDefs

section IdempotentMul

variable {A B M : Type*} [Semiring A] [Semiring B] [AddCommMonoid M]
  [Module A M] [Module Bᵐᵒᵖ M]

/-- Right multiplication by `idemLeft A B M` projects onto the `(1, 1)` corner `⟨x.fst, 0, 0⟩`. -/
@[simp, grind =]
theorem mul_idemLeft (x : FormalTriangular A B M) : x * idemLeft A B M = ⟨x.fst, 0, 0⟩ := by
  ext <;> simp

/-- Right multiplication by `idemRight A B M` retains the second column `⟨0, x.offDiag, x.snd⟩`. -/
@[simp, grind =]
theorem mul_idemRight (x : FormalTriangular A B M) :
    x * idemRight A B M = ⟨0, x.offDiag, x.snd⟩ := by
  ext <;> simp

/-- Left multiplication by `idemLeft A B M` retains the first row `⟨x.fst, x.offDiag, 0⟩`. -/
@[simp, grind =]
theorem idemLeft_mul (x : FormalTriangular A B M) :
    idemLeft A B M * x = ⟨x.fst, x.offDiag, 0⟩ := by
  ext <;> simp

/-- Left multiplication by `idemRight A B M` projects onto the `(2, 2)` corner `⟨0, 0, x.snd⟩`. -/
@[simp, grind =]
theorem idemRight_mul (x : FormalTriangular A B M) : idemRight A B M * x = ⟨0, 0, x.snd⟩ := by
  ext <;> simp

/-- Right Peirce decomposition `x = x * e₁ + x * e₂` of any element in `FormalTriangular A B M`. -/
theorem eq_mul_idemLeft_add_mul_idemRight (x : FormalTriangular A B M) :
    x = x * idemLeft A B M + x * idemRight A B M := by
  ext <;> simp

/-- Left Peirce decomposition `x = e₁ * x + e₂ * x` of any element in `FormalTriangular A B M`. -/
theorem eq_idemLeft_mul_add_idemRight_mul (x : FormalTriangular A B M) :
    x = idemLeft A B M * x + idemRight A B M * x := by
  ext <;> simp

/-- The corner element `idemLeft` is idempotent (`e₁ * e₁ = e₁`). -/
theorem isIdempotentElem_idemLeft : IsIdempotentElem (idemLeft A B M) := by
  change idemLeft A B M * idemLeft A B M = idemLeft A B M
  ext <;> simp

/-- Idempotency `e₁ * e₁ = e₁` of `idemLeft`. -/
theorem idemLeft_mul_idemLeft : idemLeft A B M * idemLeft A B M = idemLeft A B M :=
  isIdempotentElem_idemLeft

/-- The corner element `idemRight` is idempotent (`e₂ * e₂ = e₂`). -/
theorem isIdempotentElem_idemRight : IsIdempotentElem (idemRight A B M) := by
  change idemRight A B M * idemRight A B M = idemRight A B M
  ext <;> simp

/-- Idempotency `e₂ * e₂ = e₂` of `idemRight`. -/
theorem idemRight_mul_idemRight : idemRight A B M * idemRight A B M = idemRight A B M :=
  isIdempotentElem_idemRight

/-- Orthogonality `e₁ * e₂ = 0` of the corner idempotents. -/
theorem idemLeft_mul_idemRight : idemLeft A B M * idemRight A B M = 0 := by
  ext <;> simp

/-- Orthogonality `e₂ * e₁ = 0` of the corner idempotents. -/
theorem idemRight_mul_idemLeft : idemRight A B M * idemLeft A B M = 0 := by
  ext <;> simp

end IdempotentMul

section Nontriviality

/-- `FormalTriangular A B M` is nontrivial whenever `A` is nontrivial and `B`, `M` have zero
elements. -/
instance instNontrivialLeft {A B M : Type*} [Nontrivial A] [Zero B] [Zero M] :
    Nontrivial (FormalTriangular A B M) := by
  obtain ⟨a₁, a₂, ha⟩ := exists_pair_ne A
  exact ⟨⟨a₁, 0, 0⟩, ⟨a₂, 0, 0⟩, fun h ↦ ha (congrArg fst h)⟩

/-- `FormalTriangular A B M` is nontrivial whenever `B` is nontrivial and `A`, `M` have zero
elements. -/
instance instNontrivialRight {A B M : Type*} [Zero A] [Nontrivial B] [Zero M] :
    Nontrivial (FormalTriangular A B M) := by
  obtain ⟨b₁, b₂, hb⟩ := exists_pair_ne B
  exact ⟨⟨0, 0, b₁⟩, ⟨0, 0, b₂⟩, fun h ↦ hb (congrArg snd h)⟩

variable {A B M : Type*} [Semiring A] [Semiring B] [AddCommMonoid M] [Module A M]

/-- For semirings `A` and `B` and a left `A`-module `M`, `FormalTriangular A B M` is a
subsingleton if and only if both `A` and `B` are subsingletons. -/
theorem subsingleton_iff :
    Subsingleton (FormalTriangular A B M) ↔ Subsingleton A ∧ Subsingleton B := by
  constructor
  · intro h
    refine ⟨⟨fun a₁ a₂ ↦ ?_⟩, ⟨fun b₁ b₂ ↦ ?_⟩⟩
    · exact congrArg fst (Subsingleton.elim (⟨a₁, 0, 0⟩ : FormalTriangular A B M) ⟨a₂, 0, 0⟩)
    · exact congrArg snd (Subsingleton.elim (⟨0, 0, b₁⟩ : FormalTriangular A B M) ⟨0, 0, b₂⟩)
  · rintro ⟨hA, hB⟩
    have hM : Subsingleton M := Module.subsingleton A M
    exact ⟨fun x y ↦ FormalTriangular.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)⟩

/-- For semirings `A` and `B` and a left `A`-module `M`, `FormalTriangular A B M` is nontrivial
if and only if `A` is nontrivial or `B` is nontrivial. -/
@[simp]
theorem nontrivial_iff :
    Nontrivial (FormalTriangular A B M) ↔ Nontrivial A ∨ Nontrivial B := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_iff, not_and_or,
    not_subsingleton_iff_nontrivial, not_subsingleton_iff_nontrivial]

end Nontriviality

section Semiring

variable {A B M : Type*} [Semiring A] [Semiring B] [AddCommMonoid M]
  [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

/-- Associative unital semiring structure on `FormalTriangular A B M` for semirings `A`, `B` and
an `(A, B)`-bimodule `M`. -/
instance instSemiring : Semiring (FormalTriangular A B M) where
  left_distrib x y z := by
    ext
    · exact mul_add x.fst y.fst z.fst
    · simp only [mul_offDiag, add_offDiag, add_snd, smul_add, op_add, add_smul]
      abel
    · exact mul_add x.snd y.snd z.snd
  right_distrib x y z := by
    ext
    · exact add_mul x.fst y.fst z.fst
    · simp only [mul_offDiag, add_fst, add_offDiag, add_smul, smul_add]
      abel
    · exact add_mul x.snd y.snd z.snd
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc x y z := by
    ext
    · exact mul_assoc x.fst y.fst z.fst
    · simp only [mul_offDiag, mul_fst, mul_snd, mul_smul, smul_add, op_mul, smul_comm]
      abel
    · exact mul_assoc x.snd y.snd z.snd
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  natCast_zero := by ext <;> simp
  natCast_succ _ := by ext <;> simp

/-- Top-left `(1, 1)` entry of a power `x ^ n` in `FormalTriangular A B M`. -/
@[simp, grind =]
theorem pow_fst (x : FormalTriangular A B M) (n : ℕ) : (x ^ n).fst = x.fst ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_fst, ih, pow_succ]

/-- Bottom-right `(2, 2)` entry of a power `x ^ n` in `FormalTriangular A B M`. -/
@[simp, grind =]
theorem pow_snd (x : FormalTriangular A B M) (n : ℕ) : (x ^ n).snd = x.snd ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_snd, ih, pow_succ]

variable (A B M) in
/-- Top-left `(1, 1)` diagonal semiring projection `π_A : T(A, B, M) →+* A`, `(a, m, b) ↦ a`. -/
def fstHom : FormalTriangular A B M →+* A where
  toFun := fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `FormalTriangular.fstHom`. -/
theorem fstHom_def :
    fstHom A B M =
      { toFun := fst, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl } := rfl

/-- Evaluation of the top-left diagonal projection `fstHom A B M`. -/
@[simp, grind =]
theorem fstHom_apply (x : FormalTriangular A B M) : fstHom A B M x = x.fst := rfl

/-- The top-left diagonal projection `fstHom A B M` is surjective. -/
theorem fstHom_surjective : Function.Surjective (fstHom A B M) :=
  fun a ↦ ⟨⟨a, 0, 0⟩, rfl⟩

/-- `RingHomSurjective` instance for `FormalTriangular.fstHom`. -/
instance instRingHomSurjectiveFstHom : RingHomSurjective (fstHom A B M) := ⟨fstHom_surjective⟩

variable (A B M) in
/-- Bottom-right `(2, 2)` diagonal semiring projection `π_B : T(A, B, M) →+* B`,
`(a, m, b) ↦ b`. -/
def sndHom : FormalTriangular A B M →+* B where
  toFun := snd
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `FormalTriangular.sndHom`. -/
theorem sndHom_def :
    sndHom A B M =
      { toFun := snd, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl } := rfl

/-- Evaluation of the bottom-right diagonal projection `sndHom A B M`. -/
@[simp, grind =]
theorem sndHom_apply (x : FormalTriangular A B M) : sndHom A B M x = x.snd := rfl

/-- The bottom-right diagonal projection `sndHom A B M` is surjective. -/
theorem sndHom_surjective : Function.Surjective (sndHom A B M) :=
  fun b ↦ ⟨⟨0, 0, b⟩, rfl⟩

/-- `RingHomSurjective` instance for `FormalTriangular.sndHom`. -/
instance instRingHomSurjectiveSndHom : RingHomSurjective (sndHom A B M) := ⟨sndHom_surjective⟩

variable (A B M) in
/-- Full diagonal semiring projection `π_{A × B} : T(A, B, M) →+* A × B`, `(a, m, b) ↦ (a, b)`. -/
def diagHom : FormalTriangular A B M →+* A × B :=
  RingHom.prod (fstHom A B M) (sndHom A B M)

/-- Definitional unfolding of `FormalTriangular.diagHom`. -/
theorem diagHom_def : diagHom A B M = RingHom.prod (fstHom A B M) (sndHom A B M) := rfl

/-- Evaluation of the full diagonal projection `diagHom A B M`. -/
@[simp, grind =]
theorem diagHom_apply (x : FormalTriangular A B M) : diagHom A B M x = (x.fst, x.snd) := rfl

/-- The full diagonal projection `diagHom A B M` is surjective. -/
theorem diagHom_surjective : Function.Surjective (diagHom A B M) :=
  fun p ↦ ⟨⟨p.1, 0, p.2⟩, rfl⟩

/-- `RingHomSurjective` instance for `FormalTriangular.diagHom`. -/
instance instRingHomSurjectiveDiagHom : RingHomSurjective (diagHom A B M) := ⟨diagHom_surjective⟩

variable (A B M) in
/-- Diagonal semiring embedding `δ : A × B →+* T(A, B, M)`, `(a, b) ↦ ⟨a, 0, b⟩`, splitting
`diagHom`. -/
def diagInl : A × B →+* FormalTriangular A B M where
  toFun p := ⟨p.1, 0, p.2⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

/-- Definitional unfolding of `FormalTriangular.diagInl`. -/
theorem diagInl_def :
    diagInl A B M =
      { toFun := fun p ↦ ⟨p.1, 0, p.2⟩, map_one' := rfl,
        map_mul' := fun _ _ ↦ by ext <;> simp, map_zero' := rfl,
        map_add' := fun _ _ ↦ by ext <;> simp } := rfl

/-- Evaluation of the diagonal embedding `diagInl A B M`. -/
@[simp, grind =] theorem diagInl_apply (p : A × B) : diagInl A B M p = ⟨p.1, 0, p.2⟩ := rfl

/-- Top-left `(1, 1)` entry of `diagInl A B M p`. -/
@[simp, grind =] theorem diagInl_fst (p : A × B) : (diagInl A B M p).fst = p.1 := rfl

/-- Off-diagonal `(1, 2)` entry of `diagInl A B M p`. -/
@[simp, grind =] theorem diagInl_offDiag (p : A × B) : (diagInl A B M p).offDiag = 0 := rfl

/-- Bottom-right `(2, 2)` entry of `diagInl A B M p`. -/
@[simp, grind =] theorem diagInl_snd (p : A × B) : (diagInl A B M p).snd = p.2 := rfl

/-- The diagonal embedding `diagInl A B M` is injective. -/
theorem diagInl_injective : Function.Injective (diagInl A B M) :=
  fun _ _ h ↦ Prod.ext (congrArg fst h) (congrArg snd h)

/-- Composing `diagHom A B M` with `diagInl A B M` yields `RingHom.id (A × B)`. -/
@[simp]
theorem diagHom_comp_diagInl : (diagHom A B M).comp (diagInl A B M) = RingHom.id (A × B) := by
  ext <;> rfl

/-- Pointwise splitting identity `diagHom A B M (diagInl A B M p) = p`. -/
theorem diagHom_diagInl (p : A × B) : diagHom A B M (diagInl A B M p) = p :=
  Prod.ext rfl rfl

/-- Composing `fstHom A B M` with `diagInl A B M` yields `RingHom.fst A B`. -/
@[simp]
theorem fstHom_comp_diagInl : (fstHom A B M).comp (diagInl A B M) = RingHom.fst A B := rfl

/-- Composing `sndHom A B M` with `diagInl A B M` yields `RingHom.snd A B`. -/
@[simp]
theorem sndHom_comp_diagInl : (sndHom A B M).comp (diagInl A B M) = RingHom.snd A B := rfl

variable (A B M) in
/-- The strictly upper-triangular (off-diagonal) two-sided ideal
`I_M = {x : T(A, B, M) | x.fst = 0 ∧ x.snd = 0} = ker(diagHom A B M)`. -/
def offDiagIdeal : Ideal (FormalTriangular A B M) where
  carrier := {x | x.fst = 0 ∧ x.snd = 0}
  add_mem' {x y} hx hy := ⟨by rw [add_fst, hx.1, hy.1, add_zero],
    by rw [add_snd, hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' r {x} hx := ⟨by rw [smul_eq_mul, mul_fst, hx.1, mul_zero],
    by rw [smul_eq_mul, mul_snd, hx.2, mul_zero]⟩

/-- Definitional unfolding of `FormalTriangular.offDiagIdeal`. -/
theorem offDiagIdeal_def :
    offDiagIdeal A B M =
      { carrier := {x | x.fst = 0 ∧ x.snd = 0}
        add_mem' := fun hx hy ↦ ⟨by rw [add_fst, hx.1, hy.1, add_zero],
          by rw [add_snd, hx.2, hy.2, add_zero]⟩
        zero_mem' := ⟨rfl, rfl⟩
        smul_mem' := fun r _ hx ↦ ⟨by rw [smul_eq_mul, mul_fst, hx.1, mul_zero],
          by rw [smul_eq_mul, mul_snd, hx.2, mul_zero]⟩ } := rfl

/-- An element of `FormalTriangular A B M` lies in `offDiagIdeal A B M` if and only if both
diagonal entries vanish. -/
@[simp, grind =]
theorem mem_offDiagIdeal_iff {x : FormalTriangular A B M} :
    x ∈ offDiagIdeal A B M ↔ x.fst = 0 ∧ x.snd = 0 := Iff.rfl

/-- `offDiagIdeal A B M` coincides with the kernel of `diagHom A B M`. -/
theorem offDiagIdeal_eq_ker_diagHom :
    offDiagIdeal A B M = RingHom.ker (diagHom A B M) := by
  ext x
  simp [Prod.ext_iff]

/-- `offDiagIdeal A B M` is a two-sided ideal of `FormalTriangular A B M`. -/
instance instIsTwoSidedOffDiagIdeal : (offDiagIdeal A B M).IsTwoSided where
  mul_mem_of_left {x} y hx :=
    ⟨by rw [mul_fst, hx.1, zero_mul], by rw [mul_snd, hx.2, zero_mul]⟩

/-- The product of any two elements of `offDiagIdeal A B M` is zero. -/
theorem mul_eq_zero_of_mem_offDiagIdeal {x y : FormalTriangular A B M}
    (hx : x ∈ offDiagIdeal A B M) (hy : y ∈ offDiagIdeal A B M) : x * y = 0 := by
  ext
  · rw [mul_fst, hx.1, zero_mul, zero_fst]
  · rw [mul_offDiag, hx.1, hy.2, zero_smul, op_zero, zero_smul, add_zero, zero_offDiag]
  · rw [mul_snd, hx.2, zero_mul, zero_snd]

/-- Square-zero law `I_M * I_M = ⊥` for the off-diagonal ideal. -/
@[simp]
theorem offDiagIdeal_mul_offDiagIdeal :
    offDiagIdeal A B M * offDiagIdeal A B M = ⊥ := by
  rw [eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [Submodule.mem_bot]
  exact mul_eq_zero_of_mem_offDiagIdeal hx hy

/-- Square-zero law `I_M ^ 2 = ⊥` for the off-diagonal ideal. -/
@[simp]
theorem offDiagIdeal_sq : offDiagIdeal A B M ^ 2 = ⊥ := by
  rw [Submodule.pow_succ, Submodule.pow_one, offDiagIdeal_mul_offDiagIdeal]

/-- The off-diagonal ideal `offDiagIdeal A B M` is nilpotent (`I_M ^ 2 = ⊥`). -/
theorem isNilpotent_offDiagIdeal : IsNilpotent (offDiagIdeal A B M) :=
  ⟨2, offDiagIdeal_sq⟩

/-- The off-diagonal ideal `offDiagIdeal A B M` vanishes if and only if `M` is a subsingleton. -/
@[simp]
theorem offDiagIdeal_eq_bot_iff : offDiagIdeal A B M = ⊥ ↔ Subsingleton M := by
  constructor
  · intro h
    refine subsingleton_iff_forall_eq 0 |>.mpr fun m ↦ ?_
    have hm : (⟨0, m, 0⟩ : FormalTriangular A B M) ∈ offDiagIdeal A B M := ⟨rfl, rfl⟩
    rw [h, Submodule.mem_bot] at hm
    exact congrArg offDiag hm
  · intro hM
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    exact FormalTriangular.ext hx.1 (Subsingleton.elim x.offDiag 0) hx.2

/-- Whenever `M` is nontrivial, `offDiagIdeal A B M` is a nonzero square-zero two-sided ideal. -/
theorem offDiagIdeal_ne_bot [Nontrivial M] : offDiagIdeal A B M ≠ ⊥ :=
  mt offDiagIdeal_eq_bot_iff.mp (not_subsingleton M)

end Semiring

section Ring

variable {A B M : Type*} [Ring A] [Ring B] [AddCommGroup M]
  [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

/-- Associative unital ring structure on `FormalTriangular A B M` for rings `A`, `B` and an
`(A, B)`-bimodule `M`. -/
instance instRing : Ring (FormalTriangular A B M) where
  __ := instSemiring
  __ := instAddCommGroup
  intCast := Int.cast
  intCast_ofNat _ := by ext <;> simp
  intCast_negSucc _ := by ext <;> simp

variable (A B M) in
/-- Explicit ring isomorphism `(FormalTriangular A B M ⧸ offDiagIdeal A B M) ≃+* A × B` induced by
`diagHom A B M` with explicit inverse
`(Ideal.Quotient.mk (offDiagIdeal A B M)).comp (diagInl A B M)`. -/
def quotientOffDiagIdealRingEquiv :
    (FormalTriangular A B M ⧸ offDiagIdeal A B M) ≃+* A × B :=
  RingEquiv.ofRingHom
    (Ideal.Quotient.lift (offDiagIdeal A B M) (diagHom A B M) fun _ hx ↦
      Prod.ext hx.1 hx.2)
    ((Ideal.Quotient.mk (offDiagIdeal A B M)).comp (diagInl A B M))
    (by ext p <;> simp)
    (by
      apply Ideal.Quotient.ringHom_ext
      ext x : 1
      simp only [RingHom.comp_apply, RingHom.id_apply, Ideal.Quotient.lift_mk,
        diagHom_apply, diagInl_apply]
      rw [Ideal.Quotient.eq]
      exact ⟨by simp, by simp⟩)

/-- Definitional unfolding of `FormalTriangular.quotientOffDiagIdealRingEquiv`. -/
theorem quotientOffDiagIdealRingEquiv_def :
    quotientOffDiagIdealRingEquiv A B M =
      RingEquiv.ofRingHom
        (Ideal.Quotient.lift (offDiagIdeal A B M) (diagHom A B M) fun _ hx ↦
          Prod.ext hx.1 hx.2)
        ((Ideal.Quotient.mk (offDiagIdeal A B M)).comp (diagInl A B M))
        (by ext p <;> simp)
        (by
          apply Ideal.Quotient.ringHom_ext
          ext x : 1
          simp only [RingHom.comp_apply, RingHom.id_apply, Ideal.Quotient.lift_mk,
            diagHom_apply, diagInl_apply]
          rw [Ideal.Quotient.eq]
          exact ⟨by simp, by simp⟩) := rfl

/-- Evaluation of `quotientOffDiagIdealRingEquiv A B M` on a quotient class. -/
@[simp, grind =]
theorem quotientOffDiagIdealRingEquiv_mk (x : FormalTriangular A B M) :
    quotientOffDiagIdealRingEquiv A B M (Ideal.Quotient.mk (offDiagIdeal A B M) x) =
      (x.fst, x.snd) := rfl

/-- Evaluation of `(quotientOffDiagIdealRingEquiv A B M).symm` on a diagonal pair. -/
@[simp, grind =]
theorem quotientOffDiagIdealRingEquiv_symm_apply (p : A × B) :
    (quotientOffDiagIdealRingEquiv A B M).symm p =
      Ideal.Quotient.mk (offDiagIdeal A B M) (diagInl A B M p) := rfl

end Ring

/-! ### 3. Opposite-ring transpose isomorphism -/

section OpBimodule

/-- Diamond-free wrapper on `M` carrying the transposed `(Bᵐᵒᵖ, Aᵐᵒᵖ)`-bimodule structure
`b • m = b • m` (for `b : Bᵐᵒᵖ`) and `a • m = a.unop.unop • m` (for `a : (Aᵐᵒᵖ)ᵐᵒᵖ`). -/
@[ext]
structure OpBimodule (A : Type*) (M : Type*) where
  /-- Wrap an element of `M` in `OpBimodule A M`. -/
  ofOp ::
  /-- Underlying element of `M`. -/
  toOp : M

namespace OpBimodule

variable {A B M : Type*}

/-- Unwrapping `ofOp m` recovers `m`. -/
@[simp]
theorem toOp_ofOp (m : M) : (ofOp m : OpBimodule A M).toOp = m := rfl

/-- Re-wrapping `x.toOp` recovers `x`. -/
@[simp]
theorem ofOp_toOp (x : OpBimodule A M) : ofOp x.toOp = x := rfl

/-- Zero element of `OpBimodule A M`. -/
instance instZero [Zero M] : Zero (OpBimodule A M) := ⟨⟨0⟩⟩

/-- Default element `0` of `OpBimodule A M`. -/
instance instInhabited [Zero M] : Inhabited (OpBimodule A M) := ⟨0⟩

/-- Addition on `OpBimodule A M`. -/
instance instAdd [Add M] : Add (OpBimodule A M) := ⟨fun x y ↦ ⟨x.toOp + y.toOp⟩⟩

/-- Negation on `OpBimodule A M`. -/
instance instNeg [Neg M] : Neg (OpBimodule A M) := ⟨fun x ↦ ⟨-x.toOp⟩⟩

/-- Subtraction on `OpBimodule A M`. -/
instance instSub [Sub M] : Sub (OpBimodule A M) := ⟨fun x y ↦ ⟨x.toOp - y.toOp⟩⟩

/-- Underlying element of `0 : OpBimodule A M`. -/
@[simp, grind =] theorem zero_toOp [Zero M] : (0 : OpBimodule A M).toOp = 0 := rfl

/-- Wrapping `0 : M` in `OpBimodule A M` yields `0`. -/
@[simp, grind =] theorem ofOp_zero [Zero M] : (ofOp 0 : OpBimodule A M) = 0 := rfl

/-- Underlying element of a sum in `OpBimodule A M`. -/
@[simp, grind =] theorem add_toOp [Add M] (x y : OpBimodule A M) :
    (x + y).toOp = x.toOp + y.toOp := rfl

/-- Wrapping a sum in `OpBimodule A M` distributes over addition. -/
@[simp, grind =] theorem ofOp_add [Add M] (m n : M) :
    (ofOp (m + n) : OpBimodule A M) = ofOp m + ofOp n := rfl

/-- Underlying element of a negation in `OpBimodule A M`. -/
@[simp, grind =] theorem neg_toOp [Neg M] (x : OpBimodule A M) : (-x).toOp = -x.toOp := rfl

/-- Wrapping a negation in `OpBimodule A M` commutes with negation. -/
@[simp, grind =] theorem ofOp_neg [Neg M] (m : M) : (ofOp (-m) : OpBimodule A M) = -ofOp m := rfl

/-- Underlying element of a difference in `OpBimodule A M`. -/
@[simp, grind =] theorem sub_toOp [Sub M] (x y : OpBimodule A M) :
    (x - y).toOp = x.toOp - y.toOp := rfl

/-- Wrapping a difference in `OpBimodule A M` distributes over subtraction. -/
@[simp, grind =] theorem ofOp_sub [Sub M] (m n : M) :
    (ofOp (m - n) : OpBimodule A M) = ofOp m - ofOp n := rfl

/-- Additive commutative monoid structure on `OpBimodule A M`. -/
instance instAddCommMonoid [AddCommMonoid M] : AddCommMonoid (OpBimodule A M) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul n x := ⟨n • x.toOp⟩
  nsmul_zero _ := by ext; exact zero_smul ℕ _
  nsmul_succ n _ := by ext; exact succ_nsmul _ n
  add_comm _ _ := by ext; exact add_comm _ _

/-- Additive commutative group structure on `OpBimodule A M`. -/
instance instAddCommGroup [AddCommGroup M] : AddCommGroup (OpBimodule A M) where
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  zsmul n x := ⟨n • x.toOp⟩
  zsmul_zero' _ := by ext; exact zero_zsmul _
  zsmul_succ' n _ := by ext; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

/-- Left `Bᵐᵒᵖ`-module structure on `OpBimodule A M`, matching the right `B`-action on `M`. -/
instance instModuleLeft [Semiring B] [AddCommMonoid M] [Module Bᵐᵒᵖ M] :
    Module Bᵐᵒᵖ (OpBimodule A M) where
  smul b x := ⟨b • x.toOp⟩
  one_smul x := by ext; exact one_smul Bᵐᵒᵖ x.toOp
  mul_smul b₁ b₂ x := by ext; exact mul_smul b₁ b₂ x.toOp
  smul_zero b := by ext; exact smul_zero b
  smul_add b x y := by ext; exact smul_add b x.toOp y.toOp
  add_smul b₁ b₂ x := by ext; exact add_smul b₁ b₂ x.toOp
  zero_smul x := by ext; exact zero_smul Bᵐᵒᵖ x.toOp

/-- Underlying element of a left `Bᵐᵒᵖ`-scalar multiple in `OpBimodule A M`. -/
@[simp, grind =]
theorem left_smul_toOp [Semiring B] [AddCommMonoid M] [Module Bᵐᵒᵖ M]
    (b : Bᵐᵒᵖ) (x : OpBimodule A M) : (b • x).toOp = b • x.toOp := rfl

/-- Wrapping a `Bᵐᵒᵖ`-scalar multiple in `OpBimodule A M` commutes with scalar multiplication. -/
@[simp, grind =]
theorem ofOp_left_smul [Semiring B] [AddCommMonoid M] [Module Bᵐᵒᵖ M]
    (b : Bᵐᵒᵖ) (m : M) : (ofOp (b • m) : OpBimodule A M) = b • ofOp m := rfl

/-- Right `Aᵐᵒᵖ`-module structure (`Module (Aᵐᵒᵖ)ᵐᵒᵖ`) on `OpBimodule A M` induced by the left
`A`-action `a.unop.unop • m` on `M`. -/
instance instModuleRight [Semiring A] [AddCommMonoid M] [Module A M] :
    Module (Aᵐᵒᵖ)ᵐᵒᵖ (OpBimodule A M) where
  smul a x := ⟨a.unop.unop • x.toOp⟩
  one_smul x := by ext; exact one_smul A x.toOp
  mul_smul a₁ a₂ x := by
    ext
    change (a₁ * a₂).unop.unop • x.toOp = a₁.unop.unop • a₂.unop.unop • x.toOp
    rw [unop_mul, unop_mul, mul_smul]
  smul_zero a := by ext; exact smul_zero a.unop.unop
  smul_add a x y := by ext; exact smul_add a.unop.unop x.toOp y.toOp
  add_smul a₁ a₂ x := by ext; exact add_smul a₁.unop.unop a₂.unop.unop x.toOp
  zero_smul x := by ext; exact zero_smul A x.toOp

/-- Underlying element of a right `(Aᵐᵒᵖ)ᵐᵒᵖ`-scalar multiple in `OpBimodule A M`. -/
@[simp, grind =]
theorem right_smul_toOp [Semiring A] [AddCommMonoid M] [Module A M]
    (a : (Aᵐᵒᵖ)ᵐᵒᵖ) (x : OpBimodule A M) : (a • x).toOp = a.unop.unop • x.toOp := rfl

/-- Commutativity of the `Bᵐᵒᵖ` and `(Aᵐᵒᵖ)ᵐᵒᵖ` actions on `OpBimodule A M`. -/
instance instSMulCommClass [Semiring A] [Semiring B] [AddCommMonoid M]
    [Module A M] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] :
    SMulCommClass Bᵐᵒᵖ (Aᵐᵒᵖ)ᵐᵒᵖ (OpBimodule A M) where
  smul_comm b a x := by
    ext
    exact (smul_comm a.unop.unop b x.toOp).symm

variable (A B M) in
/-- Canonical `Bᵐᵒᵖ`-linear isomorphism between `OpBimodule A M` and `M`. -/
def linearEquiv [Semiring B] [AddCommMonoid M] [Module Bᵐᵒᵖ M] :
    OpBimodule A M ≃ₗ[Bᵐᵒᵖ] M where
  toFun := toOp
  invFun := ofOp
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `FormalTriangular.OpBimodule.linearEquiv`. -/
theorem linearEquiv_def [Semiring B] [AddCommMonoid M] [Module Bᵐᵒᵖ M] :
    linearEquiv A B M =
      { toFun := toOp, invFun := ofOp, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } := rfl

/-- Evaluation of `OpBimodule.linearEquiv A B M`. -/
@[simp, grind =]
theorem linearEquiv_apply [Semiring B] [AddCommMonoid M] [Module Bᵐᵒᵖ M]
    (x : OpBimodule A M) : linearEquiv A B M x = x.toOp := rfl

/-- Evaluation of `(OpBimodule.linearEquiv A B M).symm`. -/
@[simp, grind =]
theorem linearEquiv_symm_apply [Semiring B] [AddCommMonoid M] [Module Bᵐᵒᵖ M]
    (m : M) : (linearEquiv A B M).symm m = ofOp m := rfl

/-- `OpBimodule A M` is Noetherian over `Bᵐᵒᵖ` if and only if `M` is Noetherian over `Bᵐᵒᵖ`. -/
@[simp]
theorem isNoetherian_iff [Semiring B] [AddCommMonoid M] [Module Bᵐᵒᵖ M] :
    IsNoetherian Bᵐᵒᵖ (OpBimodule A M) ↔ IsNoetherian Bᵐᵒᵖ M :=
  (linearEquiv A B M).isNoetherian_iff

end OpBimodule

section OpRingEquiv

variable {A B M : Type*} [Semiring A] [Semiring B] [AddCommMonoid M]
  [Module A M] [Module Bᵐᵒᵖ M]

variable (A B M) in
/-- Opposite-ring transpose isomorphism
`τ : (FormalTriangular A B M)ᵐᵒᵖ ≃+* FormalTriangular Bᵐᵒᵖ Aᵐᵒᵖ (OpBimodule A M)` sending
`op ⟨a, m, b⟩ ↦ ⟨op b, ofOp m, op a⟩`. -/
def opRingEquiv :
    (FormalTriangular A B M)ᵐᵒᵖ ≃+* FormalTriangular Bᵐᵒᵖ Aᵐᵒᵖ (OpBimodule A M) where
  toFun x := ⟨op x.unop.snd, OpBimodule.ofOp x.unop.offDiag, op x.unop.fst⟩
  invFun y := op ⟨y.snd.unop, y.offDiag.toOp, y.fst.unop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    ext
    · rfl
    · simp only [unop_mul, mul_offDiag, OpBimodule.add_toOp,
        OpBimodule.left_smul_toOp, OpBimodule.right_smul_toOp, unop_op]
      exact add_comm _ _
    · rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `FormalTriangular.opRingEquiv`. -/
theorem opRingEquiv_def :
    opRingEquiv A B M =
      { toFun := fun x ↦ ⟨op x.unop.snd, OpBimodule.ofOp x.unop.offDiag, op x.unop.fst⟩
        invFun := fun y ↦ op ⟨y.snd.unop, y.offDiag.toOp, y.fst.unop⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun x y ↦ by
          ext
          · rfl
          · simp only [unop_mul, mul_offDiag, OpBimodule.add_toOp,
              OpBimodule.left_smul_toOp, OpBimodule.right_smul_toOp, unop_op]
            exact add_comm _ _
          · rfl
        map_add' := fun _ _ ↦ rfl } := rfl

/-- Evaluation of `opRingEquiv A B M` on an opposite element `x`. -/
@[simp, grind =]
theorem opRingEquiv_apply (x : (FormalTriangular A B M)ᵐᵒᵖ) :
    opRingEquiv A B M x = ⟨op x.unop.snd, OpBimodule.ofOp x.unop.offDiag, op x.unop.fst⟩ := rfl

/-- Evaluation of `opRingEquiv A B M` on `op x`. -/
@[simp, grind =]
theorem opRingEquiv_op (x : FormalTriangular A B M) :
    opRingEquiv A B M (op x) = ⟨op x.snd, OpBimodule.ofOp x.offDiag, op x.fst⟩ := rfl

/-- Evaluation of `(opRingEquiv A B M).symm` on an element of the transposed triangular ring. -/
@[simp, grind =]
theorem opRingEquiv_symm_apply (y : FormalTriangular Bᵐᵒᵖ Aᵐᵒᵖ (OpBimodule A M)) :
    (opRingEquiv A B M).symm y = op ⟨y.snd.unop, y.offDiag.toOp, y.fst.unop⟩ := rfl

end OpRingEquiv

end OpBimodule

/-! ### 4. Concrete witnesses on integral upper-triangular matrices -/

section IntWitnesses

/-- The square-zero off-diagonal two-sided ideal `offDiagIdeal ℤ ℤ ℤ` is nonzero. -/
theorem offDiagIdeal_int_ne_bot : offDiagIdeal ℤ ℤ ℤ ≠ ⊥ :=
  offDiagIdeal_ne_bot

/-- `FormalTriangular ℤ ℤ ℤ` contains a nonzero strictly upper-triangular element whose square is
zero, witnessing that `FormalTriangular ℤ ℤ ℤ` is not reduced. -/
theorem exists_ne_zero_mul_self_eq_zero_int :
    ∃ x : FormalTriangular ℤ ℤ ℤ, x ≠ 0 ∧ x * x = 0 := by
  refine ⟨⟨0, 1, 0⟩, ?_, mul_eq_zero_of_mem_offDiagIdeal ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩
  intro h
  exact one_ne_zero (congrArg offDiag h)

/-- `FormalTriangular ℤ ℤ ℤ` is genuinely noncommutative even though both diagonal factors are `ℤ`:
the corner idempotent `e₁ = ⟨1, 0, 0⟩` and off-diagonal unit `e₁₂ = ⟨0, 1, 0⟩` satisfy
`e₁ * e₁₂ = e₁₂ ≠ 0 = e₁₂ * e₁`. -/
theorem exists_mul_ne_mul_int :
    ∃ x y : FormalTriangular ℤ ℤ ℤ, x * y ≠ y * x := by
  refine ⟨idemLeft ℤ ℤ ℤ, ⟨0, 1, 0⟩, ?_⟩
  intro h
  have h1 : ((idemLeft ℤ ℤ ℤ * ⟨0, 1, 0⟩).offDiag : ℤ) =
      ((⟨0, 1, 0⟩ * idemLeft ℤ ℤ ℤ).offDiag : ℤ) := congrArg offDiag h
  simp at h1

end IntWitnesses

end FormalTriangular
