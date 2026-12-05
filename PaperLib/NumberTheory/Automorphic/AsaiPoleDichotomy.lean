module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Determinant

import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Separation.Hausdorff
import TauCeti.LinearAlgebra.Pi

/-!
# Twisted-Tensor Satake Factorization and the Asai Simple-Pole Dichotomy

Local algebraic Euler-factor theory and global Laurent simple-pole parity analysis for standard
and quadratic-twisted Asai $L$-functions over a quadratic extension $E / F$:

1. **Asai sign group (`AutomorphicForm.AsaiSign`)**: order-$2$ group $\{\mathrm{pos},
   \mathrm{neg}\}$ with opposite involution `opp`, `equivUnitsInt : AsaiSign ≃* ℤˣ`, and `zval`.
2. **Local split and inert Asai operators (`splitAsaiMap`, `inertAsaiMap`)**: split tensor action
   $X \mapsto A X B^{\mathsf{T}}$ and signed inert action $T_\varepsilon(A)(X) = \varepsilon A
   X^{\mathsf{T}}$ on $M_n(R)$ with $T_\varepsilon(A)^2 = \mathrm{splitAsaiMap}(A, A)$ and
   character-twist swap $T_\varepsilon(-A) = T_{\mathrm{opp}(\varepsilon)}(A)$.
3. **Diagonal Satake block decomposition and Euler factorization (`matrixAsaiBlockEquiv`,
   `inertAsaiInvEulerPoly_pos_mul_neg`)**: $1 \times 1$ diagonal and $2 \times 2$ transpose-pair
   decomposition of $M_n(R)$, exact `LinearMap.det` formulas, Rankin--Selberg factorization
   $\det(I - X T_+(\alpha))\det(I - X T_-(\alpha)) = \prod_{i, j} (1 - \alpha_i \alpha_j X^2)$,
   and explicit $\mathrm{GL}_1$ / $\mathrm{GL}_2$ trace-determinant polynomials.
4. **Complex Laurent pole-order calculus and simple-pole dichotomy (`HasPoleOrderAt`,
   `asai_simple_pole_dichotomy`)**: complex pole-order additivity, exclusive simple-pole dichotomy
   and residue formula at $s = 1$, concrete ground producers, and sharpness witnesses.

All results in this module hold under standard Lean axioms.

## Main declarations

- `AutomorphicForm.AsaiSign`, `AutomorphicForm.splitAsaiMap`, `AutomorphicForm.inertAsaiMap`
- `AutomorphicForm.matrixAsaiBlockEquiv`, `AutomorphicForm.inertAsaiInvEulerPoly`,
  `AutomorphicForm.splitAsaiInvEulerPoly`, `AutomorphicForm.inertAsaiInvEulerPoly_pos_mul_neg`,
  `AutomorphicForm.inertAsaiInvEulerPoly_fin_two_trace_det`
- `AutomorphicForm.IsHolomorphicNonzeroAt`, `AutomorphicForm.HasResidueAt`,
  `AutomorphicForm.HasSimplePoleAt`, `AutomorphicForm.HasPoleOrderAt`,
  `AutomorphicForm.asai_simple_pole_dichotomy`,
  `AutomorphicForm.exists_gl1_untwisted_pos_pole_dichotomy`,
  `AutomorphicForm.exists_gl1_twisted_euler_neg_pole_dichotomy`,
  `AutomorphicForm.exists_double_pole_zero_violating_shahidi_dichotomy`
-/

public section

open Filter Finset Matrix Polynomial
open scoped Topology

namespace AutomorphicForm

/-! ### 1. Asai Sign Group and Scalar Valuation -/

/-- Two-element sign group indexing standard (`pos`, $\mathrm{As}^+$) and quadratic-twisted
(`neg`, $\mathrm{As}^-$) Asai representations of ${}^L(\mathrm{Res}_{E/F}\mathrm{GL}_n)$. -/
inductive AsaiSign : Type
  | pos : AsaiSign
  | neg : AsaiSign

namespace AsaiSign

/-- Decidable equality on `AutomorphicForm.AsaiSign`. -/
instance instDecidableEq : DecidableEq AsaiSign
  | .pos, .pos => isTrue rfl
  | .pos, .neg => isFalse (fun h ↦ by cases h)
  | .neg, .pos => isFalse (fun h ↦ by cases h)
  | .neg, .neg => isTrue rfl

/-- `AutomorphicForm.AsaiSign` is inhabited by the untwisted sign `pos`. -/
instance instInhabited : Inhabited AsaiSign := ⟨.pos⟩

/-- Finite enumeration `{pos, neg}` of `AutomorphicForm.AsaiSign`. -/
instance instFintype : Fintype AsaiSign where
  elems := {.pos, .neg}
  complete ε := by cases ε with | pos => simp | neg => simp

/-- Identity sign `1 = pos` in `AsaiSign`. -/
instance instOne : One AsaiSign := ⟨.pos⟩

/-- Sign multiplication on `AsaiSign` corresponding to `{+1, -1}` multiplication. -/
def mulSign : AsaiSign → AsaiSign → AsaiSign
  | .pos, ε => ε
  | .neg, .pos => .neg
  | .neg, .neg => .pos

/-- Multiplicative structure on `AsaiSign`. -/
instance instMul : Mul AsaiSign := ⟨mulSign⟩

/-- Group inversion on `AsaiSign` (`ε⁻¹ = ε`). -/
instance instInv : Inv AsaiSign := ⟨fun ε ↦ ε⟩

/-- Commutative group structure of order `2` on `AutomorphicForm.AsaiSign`. -/
instance instCommGroup : CommGroup AsaiSign where
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide
  mul_comm := by decide

/-- Opposite-sign involution swapping `pos` and `neg`. -/
def opp : AsaiSign → AsaiSign
  | .pos => .neg
  | .neg => .pos

/-- Unfolding identity `(1 : AsaiSign) = pos`. -/
@[scoped simp] theorem one_eq_pos : (1 : AsaiSign) = .pos := by rfl

/-- Distinctness `pos ≠ neg` in `AsaiSign`. -/
theorem pos_ne_neg : (AsaiSign.pos : AsaiSign) ≠ .neg := by decide

/-- Distinctness `neg ≠ pos` in `AsaiSign`. -/
theorem neg_ne_pos : (AsaiSign.neg : AsaiSign) ≠ .pos := by decide

/-- Evaluation of `pos * ε` in `AsaiSign`. -/
@[scoped simp] theorem pos_mul (ε : AsaiSign) : AsaiSign.pos * ε = ε := by rfl

/-- Evaluation of `ε * pos` in `AsaiSign`. -/
@[scoped simp] theorem mul_pos (ε : AsaiSign) : ε * AsaiSign.pos = ε := mul_one ε

/-- Evaluation `neg * neg = pos` in `AsaiSign`. -/
@[scoped simp] theorem neg_mul_neg : AsaiSign.neg * AsaiSign.neg = .pos := by rfl

/-- Evaluation `neg * pos = neg` in `AsaiSign`. -/
@[scoped simp] theorem neg_mul_pos : AsaiSign.neg * AsaiSign.pos = .neg := by rfl

/-- Evaluation `pos * neg = neg` in `AsaiSign`. -/
@[scoped simp] theorem pos_mul_neg : AsaiSign.pos * AsaiSign.neg = .neg := by rfl

/-- Every sign in `AsaiSign` squares to `pos`. -/
@[scoped simp] theorem mul_self (ε : AsaiSign) : ε * ε = .pos := by decide +revert

/-- Second power `ε ^ 2 = pos` in `AsaiSign`. -/
@[scoped simp] theorem sq_eq_pos (ε : AsaiSign) : ε ^ 2 = .pos := by decide +revert

/-- Inversion on `AsaiSign` is the identity. -/
@[scoped simp] theorem inv_eq_self (ε : AsaiSign) : ε⁻¹ = ε := by rfl

/-- Evaluation of `opp` at `pos`. -/
@[scoped simp] theorem opp_pos : opp .pos = .neg := by rfl

/-- Evaluation of `opp` at `neg`. -/
@[scoped simp] theorem opp_neg : opp .neg = .pos := by rfl

/-- Involution law `opp (opp ε) = ε` on `AsaiSign`. -/
@[scoped simp] theorem opp_opp (ε : AsaiSign) : ε.opp.opp = ε := by decide +revert

/-- Expressing `opp` as multiplication by `neg`. -/
theorem opp_eq_neg_mul (ε : AsaiSign) : ε.opp = .neg * ε := by decide +revert

/-- Multiplication of `opp` on the left shifts the product to its opposite. -/
theorem opp_mul (ε₁ ε₂ : AsaiSign) : ε₁.opp * ε₂ = (ε₁ * ε₂).opp := by decide +revert

/-- Multiplication of `opp` on the right shifts the product to its opposite. -/
theorem mul_opp (ε₁ ε₂ : AsaiSign) : ε₁ * ε₂.opp = (ε₁ * ε₂).opp := by decide +revert

/-- No sign equals its opposite. -/
theorem opp_ne_self (ε : AsaiSign) : ε.opp ≠ ε := by decide +revert

/-- Dichotomy characterization of inequality in `AsaiSign`: `ε₁ ≠ ε₂ ↔ ε₁ = ε₂.opp`. -/
theorem ne_iff_eq_opp {ε₁ ε₂ : AsaiSign} : ε₁ ≠ ε₂ ↔ ε₁ = ε₂.opp := by decide +revert

/-- Exhaustive two-element universe decomposition `univ = {pos, neg}`. -/
theorem univ_eq : (Finset.univ : Finset AsaiSign) = {.pos, .neg} := by rfl

/-- Canonical multiplicative isomorphism `AsaiSign ≃* ℤˣ` sending `pos ↦ 1` and `neg ↦ -1`. -/
def equivUnitsInt : AsaiSign ≃* ℤˣ where
  toFun | .pos => 1 | .neg => -1
  invFun u := if (u : ℤ) = 1 then .pos else .neg
  left_inv ε := by cases ε with | pos => simp | neg => simp
  right_inv u := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simp
  map_mul' a b := by
    cases a with
    | pos => cases b with | pos => simp | neg => simp
    | neg => cases b with | pos => simp | neg => simp

/-- Scalar valuation of `ε : AsaiSign` inside any ring `R`, mapping `pos ↦ 1` and `neg ↦ -1`. -/
def zval (R : Type*) [Ring R] : AsaiSign → R
  | .pos => 1
  | .neg => -1

/-- Evaluation of `zval R` at `pos`. -/
@[scoped simp] theorem zval_pos (R : Type*) [Ring R] : zval R .pos = 1 := by rfl

/-- Evaluation of `zval R` at `neg`. -/
@[scoped simp] theorem zval_neg (R : Type*) [Ring R] : zval R .neg = -1 := by rfl

/-- Evaluation of `zval R` on `opp` negates the ring value. -/
@[scoped simp] theorem zval_opp (R : Type*) [Ring R] (ε : AsaiSign) :
    zval R ε.opp = -zval R ε := by
  cases ε with | pos => simp [zval] | neg => simp [zval]

/-- Multiplicativity of `zval R` across `AsaiSign` multiplication. -/
theorem zval_mul (R : Type*) [Ring R] (ε₁ ε₂ : AsaiSign) :
    zval R (ε₁ * ε₂) = zval R ε₁ * zval R ε₂ := by
  cases ε₁ with
  | pos => cases ε₂ with | pos => simp [zval] | neg => simp [zval]
  | neg => cases ε₂ with | pos => simp [zval] | neg => simp [zval]

/-- Multiplicative homomorphism `AsaiSign →* Rˣ` sending `pos ↦ 1` and `neg ↦ -1`. -/
def toUnits (R : Type*) [Ring R] : AsaiSign →* Rˣ where
  toFun | .pos => 1 | .neg => -1
  map_one' := rfl
  map_mul' a b := by
    ext
    cases a with
    | pos => cases b with | pos => simp | neg => simp
    | neg => cases b with | pos => simp | neg => simp

/-- Coercion of `toUnits R ε` into `R` agrees with `zval R ε`. -/
theorem val_toUnits (R : Type*) [Ring R] (ε : AsaiSign) :
    ((toUnits R ε : Rˣ) : R) = zval R ε := by
  cases ε with | pos => rfl | neg => rfl

/-- Every `zval R ε` squares to `1` in `R`. -/
@[scoped simp] theorem zval_mul_self (R : Type*) [Ring R] (ε : AsaiSign) :
    zval R ε * zval R ε = 1 := by rw [← zval_mul, mul_self, zval_pos]

/-- Second power `(zval R ε) ^ 2 = 1` in any ring `R`. -/
@[scoped simp] theorem zval_sq (R : Type*) [Ring R] (ε : AsaiSign) : zval R ε ^ 2 = 1 := by
  rw [sq, zval_mul_self]

/-- Natural-number power preservation `zval R (ε ^ m) = (zval R ε) ^ m`. -/
theorem zval_pow (R : Type*) [Ring R] (ε : AsaiSign) (m : ℕ) :
    zval R (ε ^ m) = zval R ε ^ m := by
  have hval : zval R (ε ^ m) = ((toUnits R (ε ^ m) : Rˣ) : R) := (val_toUnits R (ε ^ m)).symm
  rw [hval, map_pow, Units.val_pow_eq_pow_val, val_toUnits]

/-- Ring homomorphism compatibility `f (zval R ε) = zval S ε`. -/
theorem map_zval {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (ε : AsaiSign) :
    f (zval R ε) = zval S ε := by
  cases ε with
  | pos => exact map_one f
  | neg => rw [zval_neg, zval_neg, map_neg, map_one]

/-- Over any ring with `2 ≠ 0`, `zval R ε = 1 ↔ ε = pos`. -/
theorem zval_eq_one_iff {R : Type*} [Ring R] (h2 : (2 : R) ≠ 0) (ε : AsaiSign) :
    zval R ε = 1 ↔ ε = .pos := by
  cases ε with
  | pos => simp [zval]
  | neg =>
    simp only [zval_neg, reduceCtorEq, iff_false]
    intro hEq
    have hadd := congrArg (· + (1 : R)) hEq
    rw [neg_add_cancel, one_add_one_eq_two] at hadd
    exact h2 hadd.symm

end AsaiSign

/-! ### 2. Local Split-Place and Inert-Place Twisted Asai Operators -/

section LocalOperators

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Split-place Asai linear operator $X \mapsto A X B^{\mathsf{T}}$ on $M_n(R)$. -/
def splitAsaiMap (A B : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun X := A * X * B.transpose
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- Evaluation of `splitAsaiMap A B` at `X`. -/
@[scoped simp] theorem splitAsaiMap_apply (A B X : Matrix (Fin n) (Fin n) R) :
    splitAsaiMap A B X = A * X * B.transpose := by rfl

/-- Identity functoriality `splitAsaiMap 1 1 = LinearMap.id`. -/
theorem splitAsaiMap_one : splitAsaiMap (1 : Matrix (Fin n) (Fin n) R) 1 = LinearMap.id := by
  ext X i j
  simp [splitAsaiMap]

/-- Multiplicative functoriality `(A₁ A₂) ⊗ (B₁ B₂)` of `splitAsaiMap`. -/
theorem splitAsaiMap_mul (A₁ A₂ B₁ B₂ : Matrix (Fin n) (Fin n) R) :
    splitAsaiMap (A₁ * A₂) (B₁ * B₂) = (splitAsaiMap A₁ B₁).comp (splitAsaiMap A₂ B₂) := by
  ext X i j
  simp only [splitAsaiMap_apply, LinearMap.comp_apply, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Unramified split-place twist invariance when $c_1 c_2 = 1$. -/
theorem splitAsaiMap_smul_inv {c₁ c₂ : R} (hc : c₁ * c₂ = 1) (A B : Matrix (Fin n) (Fin n) R) :
    splitAsaiMap (c₁ • A) (c₂ • B) = splitAsaiMap A B := by
  ext X i j
  have hcomm : c₂ * (c₁ * (A * X * B.transpose) i j) = (A * X * B.transpose) i j := by
    rw [← mul_assoc, mul_comm c₂ c₁, hc, one_mul]
  simpa [splitAsaiMap_apply, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul] using hcomm

/-- Signed inert-place Asai linear operator $T_\varepsilon(A)(X) = \varepsilon A X^{\mathsf{T}}$
(Goldberg 1994, Section 2 and Mok 2015, Section 2.2). -/
def inertAsaiMap (ε : AsaiSign) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun X := ε.zval R • (A * X.transpose)
  map_add' X Y := by rw [Matrix.transpose_add, Matrix.mul_add, smul_add]
  map_smul' r X := by rw [Matrix.transpose_smul, Matrix.mul_smul, RingHom.id_apply, smul_comm]

/-- Evaluation of `inertAsaiMap ε A` at `X`. -/
@[scoped simp] theorem inertAsaiMap_apply (ε : AsaiSign) (A X : Matrix (Fin n) (Fin n) R) :
    inertAsaiMap ε A X = ε.zval R • (A * X.transpose) := by rfl

/-- Entrywise formula $(T_\varepsilon(D(\alpha))(X))_{i, j} = \varepsilon \alpha_i X_{j, i}$. -/
theorem inertAsaiMap_diagonal_apply (ε : AsaiSign) (α : Fin n → R)
    (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    inertAsaiMap ε (Matrix.diagonal α) X i j = ε.zval R * α i * X j i := by
  simp [inertAsaiMap_apply, Matrix.diagonal_mul, mul_assoc]

/-- Entrywise formula $(D(\alpha) X D(\beta)^{\mathsf{T}})_{i, j} = \alpha_i \beta_j X_{i, j}$. -/
theorem splitAsaiMap_diagonal_apply (α β : Fin n → R)
    (X : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    splitAsaiMap (Matrix.diagonal α) (Matrix.diagonal β) X i j = α i * β j * X i j := by
  rw [splitAsaiMap_apply, Matrix.diagonal_transpose]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- Composing two inert-place Asai operators of sign $\varepsilon$ recovers `splitAsaiMap`. -/
theorem inertAsaiMap_comp_inertAsaiMap (ε : AsaiSign) (A B : Matrix (Fin n) (Fin n) R) :
    (inertAsaiMap ε A).comp (inertAsaiMap ε B) = splitAsaiMap A B := by
  ext X i j
  simp only [LinearMap.comp_apply, inertAsaiMap_apply, splitAsaiMap_apply, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_smul, smul_smul,
    AsaiSign.zval_mul_self, one_smul, Matrix.mul_assoc]

/-- Squaring $T_\varepsilon(A)$ yields $X \mapsto A X A^{\mathsf{T}}$ for both signs. -/
theorem inertAsaiMap_comp_self (ε : AsaiSign) (A : Matrix (Fin n) (Fin n) R) :
    (inertAsaiMap ε A).comp (inertAsaiMap ε A) = splitAsaiMap A A :=
  inertAsaiMap_comp_inertAsaiMap ε A A

/-- On diagonal matrices $X = \mathrm{diag}(x)$ and $D = \mathrm{diag}(\alpha)$,
$T_\varepsilon(D)^2(X) = (D D^{\mathsf{T}}) X$. -/
theorem inertAsaiMap_diagonal_apply_diagonal (ε : AsaiSign) (α x : Fin n → R) :
    inertAsaiMap ε (Matrix.diagonal α)
        (inertAsaiMap ε (Matrix.diagonal α) (Matrix.diagonal x)) =
      (Matrix.diagonal α * (Matrix.diagonal α).transpose) * Matrix.diagonal x := by
  have hcomp :=
    LinearMap.congr_fun (inertAsaiMap_comp_self ε (Matrix.diagonal α)) (Matrix.diagonal x)
  rw [LinearMap.comp_apply] at hcomp
  rw [hcomp, splitAsaiMap_apply, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  ring

/-- Replacing $\varepsilon$ by $\varepsilon.\mathrm{opp}$ negates `inertAsaiMap`. -/
theorem inertAsaiMap_opp (ε : AsaiSign) (A : Matrix (Fin n) (Fin n) R) :
    inertAsaiMap ε.opp A = -inertAsaiMap ε A := by
  ext X i j
  simp [inertAsaiMap_apply, AsaiSign.zval_opp]

/-- Scaling $A$ by $\eta.\mathrm{zval}\,R$ shifts the Asai sign to $\varepsilon \cdot \eta$. -/
theorem inertAsaiMap_zval_smul (ε η : AsaiSign) (A : Matrix (Fin n) (Fin n) R) :
    inertAsaiMap ε (η.zval R • A) = inertAsaiMap (ε * η) A := by
  ext X i j
  simp [inertAsaiMap_apply, AsaiSign.zval_mul, mul_assoc]

/-- Unramified inert twist: $T_\varepsilon(-A) = T_{\varepsilon.\mathrm{opp}}(A)$. -/
theorem inertAsaiMap_neg_matrix (ε : AsaiSign) (A : Matrix (Fin n) (Fin n) R) :
    inertAsaiMap ε (-A) = inertAsaiMap ε.opp A := by
  have hneg : (-A : Matrix (Fin n) (Fin n) R) = AsaiSign.neg.zval R • A := by
    ext i j
    simp [AsaiSign.zval_neg]
  rw [hneg, inertAsaiMap_zval_smul, mul_comm ε AsaiSign.neg, ← AsaiSign.opp_eq_neg_mul]

end LocalOperators

/-! ### 3. Diagonal Satake Block Decomposition and Exact Euler-Factor Factorization -/

section SatakeFactorization

/-- Index set of strict upper-triangular off-diagonal pairs $(i, j)$ with $i < j$ in `Fin n`. -/
abbrev UpperOffDiagIdx (n : ℕ) : Type := { p : Fin n × Fin n // p.1 < p.2 }

/-- Dimension (`1` on diagonal indices, `2` on off-diagonal transpose pairs) of each Asai block. -/
abbrev asaiBlockSize {n : ℕ} : Fin n ⊕ UpperOffDiagIdx n → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => 2

/-- Fiber family `Fin (asaiBlockSize k) → S` of the Asai transpose-block decomposition. -/
abbrev AsaiBlockFiber (S : Type*) (n : ℕ) (k : Fin n ⊕ UpperOffDiagIdx n) : Type _ :=
  Fin (asaiBlockSize k) → S

/-- Reassemble a matrix in $M_n(S)$ from its diagonal entries and off-diagonal transpose pairs. -/
def matrixOfAsaiBlocks {S : Type*} (n : ℕ)
    (g : (k : Fin n ⊕ UpperOffDiagIdx n) → AsaiBlockFiber S n k) : Matrix (Fin n) (Fin n) S :=
  Matrix.of fun i j ↦
    if hEq : i = j then g (Sum.inl i) 0
    else if hlt : i < j then g (Sum.inr ⟨(i, j), hlt⟩) 0
    else g (Sum.inr ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hEq)⟩) 1

/-- Linear isomorphism decomposing $M_n(S)$ into $n$ diagonal entries and $\binom{n}{2}$
off-diagonal transpose planes $\{E_{ij}, E_{ji}\}$ ($i < j$). -/
def matrixAsaiBlockEquiv (S : Type*) [Semiring S] (n : ℕ) :
    Matrix (Fin n) (Fin n) S ≃ₗ[S] ((k : Fin n ⊕ UpperOffDiagIdx n) → AsaiBlockFiber S n k) where
  toFun X k := match k with
    | Sum.inl i => fun _ ↦ X i i
    | Sum.inr p => ![X p.1.1 p.1.2, X p.1.2 p.1.1]
  invFun := matrixOfAsaiBlocks n
  map_add' X Y := by
    funext k
    cases k with
    | inl _ => exact rfl
    | inr _ =>
      funext u
      fin_cases u
      · exact rfl
      · exact rfl
  map_smul' r X := by
    funext k
    cases k with
    | inl _ => exact rfl
    | inr _ =>
      funext u
      fin_cases u
      · exact rfl
      · exact rfl
  left_inv X := by
    ext i j
    dsimp [matrixOfAsaiBlocks]
    split_ifs with hEq hlt
    · subst hEq
      rfl
    · rfl
    · rfl
  right_inv g := by
    funext k
    cases k with
    | inl i =>
      funext u
      fin_cases u
      dsimp [matrixOfAsaiBlocks]
      simp
    | inr p =>
      funext u
      fin_cases u
      · dsimp [matrixOfAsaiBlocks]
        simp [ne_of_lt p.2, p.2]
      · dsimp [matrixOfAsaiBlocks]
        simp [ne_of_gt p.2, not_lt_of_gt p.2]

/-- Block-diagonal family representing $\mathrm{id} - x T_\varepsilon(\mathrm{diag}(\alpha))$. -/
def asaiSatakeBlockEndo {S : Type*} [CommRing S] {n : ℕ}
    (ε : AsaiSign) (α : Fin n → S) (x : S) :
    (k : Fin n ⊕ UpperOffDiagIdx n) → AsaiBlockFiber S n k →ₗ[S] AsaiBlockFiber S n k
  | Sum.inl i => Matrix.mulVecLin (Matrix.of ![![1 - ε.zval S * α i * x]])
  | Sum.inr p =>
    Matrix.mulVecLin
      (Matrix.of ![![1, -(ε.zval S * α p.1.1 * x)], ![-(ε.zval S * α p.1.2 * x), 1]])

private lemma conj_one_sub_smul_inertAsaiMap_diagonal {S : Type*} [CommRing S] {n : ℕ}
    (ε : AsaiSign) (α : Fin n → S) (x : S) :
    (matrixAsaiBlockEquiv S n : Matrix (Fin n) (Fin n) S →ₗ[S] _) ∘ₗ
        (LinearMap.id - x • inertAsaiMap ε (Matrix.diagonal α)) ∘ₗ
        ((matrixAsaiBlockEquiv S n).symm : _ →ₗ[S] Matrix (Fin n) (Fin n) S) =
      LinearMap.piMap (asaiSatakeBlockEndo ε α x) := by
  let L : Matrix (Fin n) (Fin n) S →ₗ[S] Matrix (Fin n) (Fin n) S :=
    LinearMap.id - x • inertAsaiMap ε (Matrix.diagonal α)
  apply LinearMap.ext
  intro g
  funext k
  cases k with
  | inl i =>
    funext u
    fin_cases u
    change L (matrixOfAsaiBlocks n g) i i = asaiSatakeBlockEndo ε α x (Sum.inl i) (g (Sum.inl i)) 0
    simp only [L, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, inertAsaiMap_diagonal_apply]
    dsimp [matrixOfAsaiBlocks, asaiSatakeBlockEndo, Matrix.mulVecLin, Matrix.mulVec, dotProduct]
    simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, ↓reduceDIte]
    ring
  | inr p =>
    have hne12 : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    have hne21 : p.1.2 ≠ p.1.1 := ne_of_gt p.2
    have hnlt21 : ¬ p.1.2 < p.1.1 := not_lt_of_gt p.2
    funext u
    fin_cases u
    · change L (matrixOfAsaiBlocks n g) p.1.1 p.1.2 =
        asaiSatakeBlockEndo ε α x (Sum.inr p) (g (Sum.inr p)) 0
      simp only [L, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, inertAsaiMap_diagonal_apply]
      dsimp [matrixOfAsaiBlocks, asaiSatakeBlockEndo, Matrix.mulVecLin, Matrix.mulVec, dotProduct]
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hne12, p.2, hne21, hnlt21, ↓reduceDIte]
      ring
    · change L (matrixOfAsaiBlocks n g) p.1.2 p.1.1 =
        asaiSatakeBlockEndo ε α x (Sum.inr p) (g (Sum.inr p)) 1
      simp only [L, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul, inertAsaiMap_diagonal_apply]
      dsimp [matrixOfAsaiBlocks, asaiSatakeBlockEndo, Matrix.mulVecLin, Matrix.mulVec, dotProduct]
      simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hne12, p.2, hne21, hnlt21, ↓reduceDIte]
      ring

private lemma det_mulVecLin_eq {S : Type*} [CommRing S] {m : ℕ} (M : Matrix (Fin m) (Fin m) S) :
    LinearMap.det (Matrix.mulVecLin M) = M.det := by
  have hEq : Matrix.mulVecLin M = Matrix.toLin' M := rfl
  rw [hEq, LinearMap.det_toLin']

/-- **Exact Inert Satake Determinant Identity**:
$\det(\mathrm{id} - x T_\varepsilon(\mathrm{diag}(\alpha))) =
(\prod_i (1 - \varepsilon \alpha_i x)) \prod_{i < j} (1 - \alpha_i \alpha_j x^2)$. -/
theorem det_one_sub_smul_inertAsaiMap_diagonal {S : Type*} [CommRing S] {n : ℕ}
    (ε : AsaiSign) (α : Fin n → S) (x : S) :
    LinearMap.det (LinearMap.id - x • inertAsaiMap ε (Matrix.diagonal α)) =
      (∏ i : Fin n, (1 - ε.zval S * α i * x)) *
        ∏ p : UpperOffDiagIdx n, (1 - α p.1.1 * α p.1.2 * x ^ 2) := by
  rw [← LinearMap.det_conj (LinearMap.id - x • inertAsaiMap ε (Matrix.diagonal α))
    (matrixAsaiBlockEquiv S n)]
  rw [conj_one_sub_smul_inertAsaiMap_diagonal, LinearMap.det_piMap, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [asaiSatakeBlockEndo]
    rw [det_mulVecLin_eq, Matrix.det_fin_one]
    rfl
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    dsimp [asaiSatakeBlockEndo]
    rw [det_mulVecLin_eq, Matrix.det_fin_two]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    calc
      1 * 1 - -(ε.zval S * α p.1.1 * x) * -(ε.zval S * α p.1.2 * x)
          = 1 - (ε.zval S ^ 2) * (α p.1.1 * α p.1.2 * x ^ 2) := by ring
      _ = 1 - α p.1.1 * α p.1.2 * x ^ 2 := by rw [AsaiSign.zval_sq, one_mul]

/-- Linear isomorphism flattening $M_n(S)$ into `Fin n × Fin n → (Fin 1 → S)`. -/
def matrixEntryLineEquiv (S : Type*) [Semiring S] (n : ℕ) :
    Matrix (Fin n) (Fin n) S ≃ₗ[S] (Fin n × Fin n → (Fin 1 → S)) where
  toFun X p _ := X p.1 p.2
  invFun g := Matrix.of fun i j ↦ g (i, j) 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv X := by
    ext i j
    rfl
  right_inv g := by
    funext p u
    fin_cases u
    rfl

/-- **Exact Split Satake Determinant Identity**: $\det(\mathrm{id} - x S(\mathrm{diag}(\alpha),
\mathrm{diag}(\beta))) = \prod_{i, j} (1 - \alpha_i \beta_j x)$. -/
theorem det_one_sub_smul_splitAsaiMap_diagonal {S : Type*} [CommRing S] {n : ℕ}
    (α β : Fin n → S) (x : S) :
    LinearMap.det
        (LinearMap.id - x • splitAsaiMap (Matrix.diagonal α) (Matrix.diagonal β)) =
      ∏ i : Fin n, ∏ j : Fin n, (1 - α i * β j * x) := by
  let f : Matrix (Fin n) (Fin n) S →ₗ[S] Matrix (Fin n) (Fin n) S :=
    LinearMap.id - x • splitAsaiMap (Matrix.diagonal α) (Matrix.diagonal β)
  let block : Fin n × Fin n → (Fin 1 → S) →ₗ[S] (Fin 1 → S) := fun p ↦
    Matrix.mulVecLin (Matrix.of ![![1 - α p.1 * β p.2 * x]])
  have hconj :
      (matrixEntryLineEquiv S n : Matrix (Fin n) (Fin n) S →ₗ[S] _) ∘ₗ f ∘ₗ
          ((matrixEntryLineEquiv S n).symm : _ →ₗ[S] Matrix (Fin n) (Fin n) S) =
        LinearMap.piMap block := by
    apply LinearMap.ext
    intro g
    funext p u
    fin_cases u
    change f (Matrix.of fun i j ↦ g (i, j) 0) p.1 p.2 = block p (g p) 0
    simp only [f, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, splitAsaiMap_diagonal_apply, Matrix.of_apply]
    dsimp [block, Matrix.mulVecLin, Matrix.mulVec, dotProduct]
    simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero]
    ring
  rw [← LinearMap.det_conj f (matrixEntryLineEquiv S n), hconj, LinearMap.det_piMap,
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  dsimp [block]
  rw [det_mulVecLin_eq, Matrix.det_fin_one]
  rfl

/-- Local inert-place Asai inverse Euler polynomial in $R[X]$ defined directly via `LinearMap.det`
on $M_n(R[X])$. -/
noncomputable def inertAsaiInvEulerPoly {R : Type*} [CommRing R] {n : ℕ}
    (ε : AsaiSign) (α : Fin n → R) : R[X] :=
  LinearMap.det
    ((LinearMap.id : Matrix (Fin n) (Fin n) R[X] →ₗ[R[X]] Matrix (Fin n) (Fin n) R[X]) -
      (Polynomial.X : R[X]) • inertAsaiMap ε (Matrix.diagonal fun i ↦ Polynomial.C (α i)))

/-- Local split-place Asai / Rankin--Selberg inverse Euler polynomial in $R[X]$. -/
noncomputable def splitAsaiInvEulerPoly {R : Type*} [CommRing R] {n : ℕ}
    (α β : Fin n → R) : R[X] :=
  LinearMap.det
    ((LinearMap.id : Matrix (Fin n) (Fin n) R[X] →ₗ[R[X]] Matrix (Fin n) (Fin n) R[X]) -
      (Polynomial.X : R[X]) •
        splitAsaiMap (Matrix.diagonal fun i ↦ Polynomial.C (α i))
          (Matrix.diagonal fun j ↦ Polynomial.C (β j)))

/-- Explicit eigen-block product expansion of `inertAsaiInvEulerPoly ε α` in $R[X]$. -/
theorem inertAsaiInvEulerPoly_eq_prod {R : Type*} [CommRing R] {n : ℕ}
    (ε : AsaiSign) (α : Fin n → R) :
    inertAsaiInvEulerPoly ε α =
      (∏ i : Fin n, (1 - Polynomial.C (ε.zval R * α i) * Polynomial.X)) *
        ∏ p : UpperOffDiagIdx n,
          (1 - Polynomial.C (α p.1.1 * α p.1.2) * Polynomial.X ^ 2) := by
  rw [inertAsaiInvEulerPoly, det_one_sub_smul_inertAsaiMap_diagonal]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_mul, AsaiSign.map_zval Polynomial.C]
  · refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [map_mul]

/-- Explicit $n^2$-factor product expansion of `splitAsaiInvEulerPoly α β` in $R[X]$. -/
theorem splitAsaiInvEulerPoly_eq_prod {R : Type*} [CommRing R] {n : ℕ}
    (α β : Fin n → R) :
    splitAsaiInvEulerPoly α β =
      ∏ i : Fin n, ∏ j : Fin n, (1 - Polynomial.C (α i * β j) * Polynomial.X) := by
  rw [splitAsaiInvEulerPoly, det_one_sub_smul_splitAsaiMap_diagonal]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_mul]

private lemma prod_all_pairs_symm {M : Type*} [CommMonoid M] {n : ℕ}
    (F : Fin n → Fin n → M) (hcomm : ∀ i j, F i j = F j i) :
    (∏ i : Fin n, ∏ j : Fin n, F i j) =
      (∏ i : Fin n, F i i) * ∏ p : UpperOffDiagIdx n, F p.1.1 p.1.2 ^ 2 := by
  let S_diag : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 = p.2
  let S_lt : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let S_gt : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hdisj1 : Disjoint S_diag S_lt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2
    exact ne_of_lt hp2.2 hp1.2
  have hdisj2 : Disjoint (S_diag ∪ S_lt) S_gt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp2
    rcases Finset.mem_union.mp hp1 with h1 | h2
    · rw [Finset.mem_filter] at h1
      exact ne_of_gt hp2.2 h1.2
    · rw [Finset.mem_filter] at h2
      exact lt_asymm h2.2 hp2.2
  have huniv : (Finset.univ : Finset (Fin n × Fin n)) = (S_diag ∪ S_lt) ∪ S_gt := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
      S_diag, S_lt, S_gt]
    rcases lt_trichotomy p.1 p.2 with hlt | hEq | hgt
    · exact Or.inl (Or.inr hlt)
    · exact Or.inl (Or.inl hEq)
    · exact Or.inr hgt
  rw [← Fintype.prod_prod_type (fun p : Fin n × Fin n ↦ F p.1 p.2)]
  change (∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)), F p.1 p.2) = _
  rw [huniv, Finset.prod_union hdisj2, Finset.prod_union hdisj1]
  have hdiag : (∏ p ∈ S_diag, F p.1 p.2) = ∏ i : Fin n, F i i := by
    refine Finset.prod_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ hEq
      rw [Finset.mem_filter] at hp₁ hp₂
      exact Prod.ext hEq (by rw [← hp₁.2, ← hp₂.2, hEq])
    · intro i _
      exact ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [← hp.2]
  have hlt_eq : (∏ p ∈ S_lt, F p.1 p.2) = ∏ p : UpperOffDiagIdx n, F p.1.1 p.1.2 :=
    Finset.prod_subtype S_lt (fun p ↦ by simp [S_lt]) (fun p : Fin n × Fin n ↦ F p.1 p.2)
  have hgt_eq : (∏ p ∈ S_gt, F p.1 p.2) = ∏ p ∈ S_lt, F p.1 p.2 := by
    refine Finset.prod_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, hp.2⟩
    · intro p₁ _ p₂ _ hEq
      exact Prod.ext (Prod.mk.inj hEq).2 (Prod.mk.inj hEq).1
    · intro q hq
      rw [Finset.mem_filter] at hq
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2⟩, rfl⟩
    · intro p _
      exact hcomm p.1 p.2
  rw [hdiag, hgt_eq, hlt_eq, mul_assoc, ← Finset.prod_mul_distrib]
  congr 2
  funext p
  rw [← sq]

/-- Block-decomposed product formula for $\det(I - X T_+(\alpha)) \cdot \det(I - X T_-(\alpha))$. -/
theorem inertAsaiInvEulerPoly_pos_mul_neg_blocks {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → R) :
    inertAsaiInvEulerPoly .pos α * inertAsaiInvEulerPoly .neg α =
      (∏ i : Fin n,
          (1 - Polynomial.C (α i) * Polynomial.X) *
            (1 + Polynomial.C (α i) * Polynomial.X)) *
        ∏ p : UpperOffDiagIdx n,
          (1 - Polynomial.C (α p.1.1 * α p.1.2) * Polynomial.X ^ 2) ^ 2 := by
  rw [inertAsaiInvEulerPoly_eq_prod .pos α, inertAsaiInvEulerPoly_eq_prod .neg α]
  simp only [AsaiSign.zval_pos, one_mul, AsaiSign.zval_neg, neg_one_mul, map_neg]
  have hneg_add : ∀ i : Fin n,
      1 - -Polynomial.C (α i) * Polynomial.X = 1 + Polynomial.C (α i) * Polynomial.X :=
    fun _ ↦ by ring
  simp_rw [hneg_add]
  calc
    ((∏ i : Fin n, (1 - Polynomial.C (α i) * Polynomial.X)) *
        ∏ p : UpperOffDiagIdx n, (1 - Polynomial.C (α p.1.1 * α p.1.2) * Polynomial.X ^ 2)) *
      ((∏ i : Fin n, (1 + Polynomial.C (α i) * Polynomial.X)) *
        ∏ p : UpperOffDiagIdx n, (1 - Polynomial.C (α p.1.1 * α p.1.2) * Polynomial.X ^ 2))
      = ((∏ i : Fin n, (1 - Polynomial.C (α i) * Polynomial.X)) *
          (∏ i : Fin n, (1 + Polynomial.C (α i) * Polynomial.X))) *
        ((∏ p : UpperOffDiagIdx n, (1 - Polynomial.C (α p.1.1 * α p.1.2) * Polynomial.X ^ 2)) *
          ∏ p : UpperOffDiagIdx n,
            (1 - Polynomial.C (α p.1.1 * α p.1.2) * Polynomial.X ^ 2)) := by ring
    _ = _ := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          congr 2
          funext p
          rw [← sq]

/-- **Exact Algebraic Euler-Factor Factorization Identity** (Goldberg 1994 and Mok 2015, Ch. 2):
$\det(I - X T_+(\alpha)) \cdot \det(I - X T_-(\alpha)) =
\prod_{i, j} (1 - \alpha_i \alpha_j X^2)$. -/
theorem inertAsaiInvEulerPoly_pos_mul_neg {R : Type*} [CommRing R] {n : ℕ} (α : Fin n → R) :
    inertAsaiInvEulerPoly .pos α * inertAsaiInvEulerPoly .neg α =
      ∏ i : Fin n, ∏ j : Fin n, (1 - Polynomial.C (α i * α j) * Polynomial.X ^ 2) := by
  rw [inertAsaiInvEulerPoly_pos_mul_neg_blocks]
  rw [prod_all_pairs_symm (fun i j ↦ 1 - Polynomial.C (α i * α j) * Polynomial.X ^ 2)]
  · congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_mul]
    ring
  · intro i j
    rw [mul_comm (α i) (α j)]

/-- Inert-place base-change identity matching $X_w = X_v^2$ at residue-degree-$2$ inert places. -/
theorem inertAsaiInvEulerPoly_pos_mul_neg_eq_split_comp_sq {R : Type*} [CommRing R] {n : ℕ}
    (α : Fin n → R) :
    inertAsaiInvEulerPoly .pos α * inertAsaiInvEulerPoly .neg α =
      (splitAsaiInvEulerPoly α α).comp (Polynomial.X ^ 2) := by
  rw [inertAsaiInvEulerPoly_pos_mul_neg, splitAsaiInvEulerPoly_eq_prod]
  simp [Polynomial.prod_comp]

/-- Split-place symmetry $P_v(X, \alpha, \beta) = P_v(X, \beta, \alpha)$. -/
theorem splitAsaiInvEulerPoly_comm {R : Type*} [CommRing R] {n : ℕ} (α β : Fin n → R) :
    splitAsaiInvEulerPoly α β = splitAsaiInvEulerPoly β α := by
  rw [splitAsaiInvEulerPoly_eq_prod, splitAsaiInvEulerPoly_eq_prod, Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_comm (α i) (β j)]

/-- Unramified split-place twist invariance when $c_1 c_2 = 1$. -/
theorem splitAsaiInvEulerPoly_smul_of_mul_eq_one {R : Type*} [CommRing R] {n : ℕ}
    {c₁ c₂ : R} (hc : c₁ * c₂ = 1) (α β : Fin n → R) :
    splitAsaiInvEulerPoly (c₁ • α) (c₂ • β) = splitAsaiInvEulerPoly α β := by
  rw [splitAsaiInvEulerPoly_eq_prod, splitAsaiInvEulerPoly_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  have hmul : (c₁ • α) i * (c₂ • β) j = α i * β j := by
    dsimp
    calc
      (c₁ * α i) * (c₂ * β j) = (c₁ * c₂) * (α i * β j) := by ring
      _ = α i * β j := by rw [hc, one_mul]
  rw [hmul]

/-- Unramified inert-place twist: negating $\alpha \mapsto -\alpha$ swaps `pos` and `neg`. -/
theorem inertAsaiInvEulerPoly_neg_tuple {R : Type*} [CommRing R] {n : ℕ}
    (ε : AsaiSign) (α : Fin n → R) :
    inertAsaiInvEulerPoly ε (-α) = inertAsaiInvEulerPoly ε.opp α := by
  rw [inertAsaiInvEulerPoly_eq_prod, inertAsaiInvEulerPoly_eq_prod]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [AsaiSign.zval_opp]
  · refine Finset.prod_congr rfl fun _ _ ↦ ?_
    simp

/-- Split-place conjugate-self-dual divisibility: if $\alpha_i \beta_i = 1$ for all $i$,
$(1 - X)^n$ divides `splitAsaiInvEulerPoly α β`. -/
theorem one_sub_X_pow_dvd_splitAsaiInvEulerPoly_of_mul_eq_one {R : Type*} [CommRing R] {n : ℕ}
    {α β : Fin n → R} (hpair : ∀ i : Fin n, α i * β i = 1) :
    (1 - Polynomial.X) ^ n ∣ splitAsaiInvEulerPoly α β := by
  rw [splitAsaiInvEulerPoly_eq_prod]
  refine ⟨∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (1 - Polynomial.C (α i * β j) * Polynomial.X),
    ?_⟩
  have hfactor : ∀ i : Fin n,
      (∏ j : Fin n, (1 - Polynomial.C (α i * β j) * Polynomial.X)) =
        (1 - Polynomial.X) *
          ∏ j ∈ Finset.univ.erase i, (1 - Polynomial.C (α i * β j) * Polynomial.X) := by
    intro i
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hpair i, map_one, one_mul]
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Unitary complex split-place corollary: if $\|\alpha_i\| = 1$, then $(1 - X)^n$ divides
`splitAsaiInvEulerPoly α (star α)`. -/
theorem one_sub_X_pow_dvd_splitAsaiInvEulerPoly_star {n : ℕ}
    {α : Fin n → ℂ} (hunit : ∀ i : Fin n, ‖α i‖ = 1) :
    (1 - Polynomial.X) ^ n ∣ splitAsaiInvEulerPoly α (star α) := by
  apply one_sub_X_pow_dvd_splitAsaiInvEulerPoly_of_mul_eq_one
  intro i
  change α i * star (α i) = 1
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit i, one_pow,
    Complex.ofReal_one]

/-- Explicit $\mathrm{GL}_1$ inert Asai Euler polynomial $1 - \varepsilon a X$. -/
theorem inertAsaiInvEulerPoly_fin_one {R : Type*} [CommRing R] (ε : AsaiSign) (a : R) :
    inertAsaiInvEulerPoly ε ![a] = 1 - Polynomial.C (ε.zval R * a) * Polynomial.X := by
  rw [inertAsaiInvEulerPoly_eq_prod]
  have hempty : IsEmpty (UpperOffDiagIdx 1) := ⟨fun p ↦ by
    have h1 := p.1.1.isLt
    have h2 := p.1.2.isLt
    have hlt : (p.1.1 : ℕ) < (p.1.2 : ℕ) := p.2
    omega⟩
  rw [Fin.prod_univ_one, Fintype.prod_empty, mul_one]
  rfl

/-- Explicit $\mathrm{GL}_2$ inert Asai Euler polynomial
$(1 - \varepsilon a X)(1 - \varepsilon b X)(1 - a b X^2)$ (Goldberg 1994, Section 3). -/
theorem inertAsaiInvEulerPoly_fin_two {R : Type*} [CommRing R] (ε : AsaiSign) (a b : R) :
    inertAsaiInvEulerPoly ε ![a, b] =
      (1 - Polynomial.C (ε.zval R * a) * Polynomial.X) *
        (1 - Polynomial.C (ε.zval R * b) * Polynomial.X) *
        (1 - Polynomial.C (a * b) * Polynomial.X ^ 2) := by
  rw [inertAsaiInvEulerPoly_eq_prod, Fin.prod_univ_two]
  have huniv : (Finset.univ : Finset (UpperOffDiagIdx 2)) =
      {⟨((0 : Fin 2), (1 : Fin 2)), by decide⟩} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    rcases p with ⟨⟨i, j⟩, hij⟩
    fin_cases i
    · fin_cases j
      · exact absurd hij (lt_irrefl _)
      · rfl
    · fin_cases j
      · exact absurd hij (by decide)
      · exact absurd hij (lt_irrefl _)
  rw [huniv, Finset.prod_singleton]
  rfl

/-- Classical $\mathrm{GL}_2$ trace-determinant expansion $1 - \varepsilon t X + \varepsilon d t X^3
- d^2 X^4$ for $t = a + b$ and $d = a b$. -/
theorem inertAsaiInvEulerPoly_fin_two_trace_det {R : Type*} [CommRing R]
    (ε : AsaiSign) (a b : R) :
    inertAsaiInvEulerPoly ε ![a, b] =
      1 - Polynomial.C (ε.zval R * (a + b)) * Polynomial.X +
        Polynomial.C (ε.zval R * (a * b) * (a + b)) * Polynomial.X ^ 3 -
        Polynomial.C ((a * b) ^ 2) * Polynomial.X ^ 4 := by
  rw [inertAsaiInvEulerPoly_fin_two]
  cases ε with
  | pos =>
    simp only [AsaiSign.zval_pos, one_mul, map_mul, map_add, map_pow]
    ring
  | neg =>
    simp only [AsaiSign.zval_neg, neg_one_mul, map_neg, map_mul, map_add, map_pow]
    ring

end SatakeFactorization

/-! ### 4. Complex Laurent Pole-Order Calculus and Simple-Pole Dichotomy -/

section MeromorphicPoleCalculus

/-- `f : ℂ → ℂ` is holomorphic (complex differentiable) and nonvanishing at `s₀ : ℂ`. -/
def IsHolomorphicNonzeroAt (f : ℂ → ℂ) (s₀ : ℂ) : Prop :=
  DifferentiableAt ℂ f s₀ ∧ f s₀ ≠ 0

/-- Characterization of `IsHolomorphicNonzeroAt f s₀`. -/
@[scoped simp] theorem isHolomorphicNonzeroAt_iff {f : ℂ → ℂ} {s₀ : ℂ} :
    IsHolomorphicNonzeroAt f s₀ ↔ DifferentiableAt ℂ f s₀ ∧ f s₀ ≠ 0 := by rfl

/-- `f : ℂ → ℂ` has a simple pole at `s₀` with nonzero residue `c : ℂ`. -/
def HasResidueAt (f : ℂ → ℂ) (s₀ c : ℂ) : Prop :=
  c ≠ 0 ∧ Filter.Tendsto (fun s : ℂ ↦ (s - s₀) * f s) (nhdsWithin s₀ {s₀}ᶜ) (nhds c)

/-- Characterization of `HasResidueAt f s₀ c`. -/
theorem hasResidueAt_iff {f : ℂ → ℂ} {s₀ c : ℂ} :
    HasResidueAt f s₀ c ↔
      c ≠ 0 ∧ Filter.Tendsto (fun s : ℂ ↦ (s - s₀) * f s) (nhdsWithin s₀ {s₀}ᶜ) (nhds c) := by rfl

/-- `f : ℂ → ℂ` has a simple pole at `s₀ : ℂ`. -/
def HasSimplePoleAt (f : ℂ → ℂ) (s₀ : ℂ) : Prop := ∃ c : ℂ, HasResidueAt f s₀ c

/-- Characterization of `HasSimplePoleAt f s₀`. -/
theorem hasSimplePoleAt_iff {f : ℂ → ℂ} {s₀ : ℂ} :
    HasSimplePoleAt f s₀ ↔ ∃ c : ℂ, HasResidueAt f s₀ c := by rfl

/-- `f : ℂ → ℂ` has Laurent pole order `k : ℕ` at `s₀` with nonzero leading coefficient `c`. -/
def HasLeadingPoleCoeffAt (f : ℂ → ℂ) (s₀ : ℂ) (k : ℕ) (c : ℂ) : Prop :=
  c ≠ 0 ∧ Filter.Tendsto (fun s : ℂ ↦ (s - s₀) ^ k * f s) (nhdsWithin s₀ {s₀}ᶜ) (nhds c)

/-- Characterization of `HasLeadingPoleCoeffAt f s₀ k c`. -/
theorem hasLeadingPoleCoeffAt_iff {f : ℂ → ℂ} {s₀ : ℂ} {k : ℕ} {c : ℂ} :
    HasLeadingPoleCoeffAt f s₀ k c ↔
      c ≠ 0 ∧ Filter.Tendsto (fun s : ℂ ↦ (s - s₀) ^ k * f s) (nhdsWithin s₀ {s₀}ᶜ) (nhds c) := by
  rfl

/-- `f : ℂ → ℂ` has exact Laurent pole order `k : ℕ` at `s₀`. -/
def HasPoleOrderAt (f : ℂ → ℂ) (s₀ : ℂ) (k : ℕ) : Prop :=
  ∃ c : ℂ, HasLeadingPoleCoeffAt f s₀ k c

/-- Characterization of `HasPoleOrderAt f s₀ k`. -/
theorem hasPoleOrderAt_iff {f : ℂ → ℂ} {s₀ : ℂ} {k : ℕ} :
    HasPoleOrderAt f s₀ k ↔ ∃ c : ℂ, HasLeadingPoleCoeffAt f s₀ k c := by rfl

/-- Shahidi boundary regularity at `s₀`: holomorphic-nonvanishing or simple pole at `s₀`. -/
def HasAtMostSimplePoleAt (f : ℂ → ℂ) (s₀ : ℂ) : Prop :=
  IsHolomorphicNonzeroAt f s₀ ∨ HasSimplePoleAt f s₀

/-- Characterization of `HasAtMostSimplePoleAt f s₀`. -/
theorem hasAtMostSimplePoleAt_iff {f : ℂ → ℂ} {s₀ : ℂ} :
    HasAtMostSimplePoleAt f s₀ ↔ IsHolomorphicNonzeroAt f s₀ ∨ HasSimplePoleAt f s₀ := by rfl

/-- Extracted simple-pole residue $\mathrm{Res}_{s = s_0} f(s) := \lim_{s \to s_0, s \ne s_0}
(s - s_0) f(s)$. -/
noncomputable def simplePoleResidue (f : ℂ → ℂ) (s₀ : ℂ) : ℂ :=
  limUnder (nhdsWithin s₀ {s₀}ᶜ) (fun s : ℂ ↦ (s - s₀) * f s)

/-- Order-`1` leading polar coefficient agrees with `HasResidueAt`. -/
theorem hasLeadingPoleCoeffAt_one_iff {f : ℂ → ℂ} {s₀ c : ℂ} :
    HasLeadingPoleCoeffAt f s₀ 1 c ↔ HasResidueAt f s₀ c := by
  simp [HasLeadingPoleCoeffAt, HasResidueAt]

/-- Pole order `1` agrees with `HasSimplePoleAt`. -/
theorem hasPoleOrderAt_one_iff {f : ℂ → ℂ} {s₀ : ℂ} :
    HasPoleOrderAt f s₀ 1 ↔ HasSimplePoleAt f s₀ := by
  simp [HasPoleOrderAt, HasSimplePoleAt, hasLeadingPoleCoeffAt_one_iff]

/-- Congruence of `HasLeadingPoleCoeffAt` under eventual equality on `nhdsWithin s₀ {s₀}ᶜ`. -/
theorem HasLeadingPoleCoeffAt.congr_nhdsWithin {f₁ f₂ : ℂ → ℂ} {s₀ : ℂ} {k : ℕ} {c : ℂ}
    (hf : HasLeadingPoleCoeffAt f₁ s₀ k c) (hEq : f₁ =ᶠ[nhdsWithin s₀ {s₀}ᶜ] f₂) :
    HasLeadingPoleCoeffAt f₂ s₀ k c := by
  refine ⟨hf.1, hf.2.congr' ?_⟩
  filter_upwards [hEq] with s hs
  rw [hs]

/-- Congruence of `HasPoleOrderAt` under eventual equality on `nhdsWithin s₀ {s₀}ᶜ`. -/
theorem HasPoleOrderAt.congr_nhdsWithin {f₁ f₂ : ℂ → ℂ} {s₀ : ℂ} {k : ℕ}
    (hf : HasPoleOrderAt f₁ s₀ k) (hEq : f₁ =ᶠ[nhdsWithin s₀ {s₀}ᶜ] f₂) :
    HasPoleOrderAt f₂ s₀ k := by
  rcases hf with ⟨c, hc⟩
  exact ⟨c, hc.congr_nhdsWithin hEq⟩

/-- Congruence of `HasResidueAt` under eventual equality on `nhdsWithin s₀ {s₀}ᶜ`. -/
theorem HasResidueAt.congr_nhdsWithin {f₁ f₂ : ℂ → ℂ} {s₀ c : ℂ}
    (hf : HasResidueAt f₁ s₀ c) (hEq : f₁ =ᶠ[nhdsWithin s₀ {s₀}ᶜ] f₂) :
    HasResidueAt f₂ s₀ c :=
  hasLeadingPoleCoeffAt_one_iff.mp ((hasLeadingPoleCoeffAt_one_iff.mpr hf).congr_nhdsWithin hEq)

/-- Uniqueness of the leading polar coefficient for a fixed pole order `k`. -/
theorem HasLeadingPoleCoeffAt.unique {f : ℂ → ℂ} {s₀ : ℂ} {k : ℕ} {c₁ c₂ : ℂ}
    (h₁ : HasLeadingPoleCoeffAt f s₀ k c₁) (h₂ : HasLeadingPoleCoeffAt f s₀ k c₂) :
    c₁ = c₂ := tendsto_nhds_unique h₁.2 h₂.2

/-- Uniqueness of the simple-pole residue at `s₀`. -/
theorem HasResidueAt.unique {f : ℂ → ℂ} {s₀ c₁ c₂ : ℂ}
    (h₁ : HasResidueAt f s₀ c₁) (h₂ : HasResidueAt f s₀ c₂) :
    c₁ = c₂ := tendsto_nhds_unique h₁.2 h₂.2

/-- `HasResidueAt f s₀ c` identifies `simplePoleResidue f s₀` with `c`. -/
theorem HasResidueAt.simplePoleResidue_eq {f : ℂ → ℂ} {s₀ c : ℂ} (h : HasResidueAt f s₀ c) :
    simplePoleResidue f s₀ = c := h.2.limUnder_eq

/-- If `HasSimplePoleAt f s₀`, then `f` has residue `simplePoleResidue f s₀` at `s₀`. -/
theorem HasSimplePoleAt.hasResidueAt_simplePoleResidue {f : ℂ → ℂ} {s₀ : ℂ}
    (h : HasSimplePoleAt f s₀) : HasResidueAt f s₀ (simplePoleResidue f s₀) := by
  rcases h with ⟨c, hc⟩
  rw [hc.simplePoleResidue_eq]
  exact hc

/-- **Uniqueness of Laurent Pole Order**: `HasPoleOrderAt f s₀ k₁` and `k₂` imply `k₁ = k₂`. -/
theorem HasPoleOrderAt.unique {f : ℂ → ℂ} {s₀ : ℂ} {k₁ k₂ : ℕ}
    (h₁ : HasPoleOrderAt f s₀ k₁) (h₂ : HasPoleOrderAt f s₀ k₂) : k₁ = k₂ := by
  have hnot_lt : ∀ {a b : ℕ}, HasPoleOrderAt f s₀ a → HasPoleOrderAt f s₀ b → ¬ a < b := by
    intro a b ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hab
    let d : ℕ := b - a
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hab
    have hab_eq : d + a = b := Nat.sub_add_cancel (Nat.le_of_lt hab)
    have hsub_zero : Filter.Tendsto (fun s : ℂ ↦ (s - s₀) ^ d) (nhdsWithin s₀ {s₀}ᶜ) (nhds 0) := by
      have hcont : ContinuousAt (fun s : ℂ ↦ (s - s₀) ^ d) s₀ := by fun_prop
      have hval : (s₀ - s₀) ^ d = (0 : ℂ) := by rw [sub_self, zero_pow (Nat.ne_of_gt hd_pos)]
      rw [← hval]
      exact hcont.continuousWithinAt
    have hprod := hsub_zero.mul hc₁.2
    rw [zero_mul] at hprod
    have hEq : (fun s : ℂ ↦ (s - s₀) ^ d * ((s - s₀) ^ a * f s)) =
        fun s : ℂ ↦ (s - s₀) ^ b * f s := by
      funext s
      rw [← hab_eq, pow_add, mul_assoc]
    rw [hEq] at hprod
    exact hc₂.1 (tendsto_nhds_unique hc₂.2 hprod)
  rcases lt_trichotomy k₁ k₂ with hlt | hEq | hgt
  · exact absurd hlt (hnot_lt h₁ h₂)
  · exact hEq
  · exact absurd hgt (hnot_lt h₂ h₁)

/-- `IsHolomorphicNonzeroAt f s₀` gives leading polar coefficient `f s₀` at order `0`. -/
theorem IsHolomorphicNonzeroAt.hasLeadingPoleCoeffAt_zero {f : ℂ → ℂ} {s₀ : ℂ}
    (hf : IsHolomorphicNonzeroAt f s₀) : HasLeadingPoleCoeffAt f s₀ 0 (f s₀) := by
  refine ⟨hf.2, ?_⟩
  have hlim : Filter.Tendsto f (nhdsWithin s₀ {s₀}ᶜ) (nhds (f s₀)) :=
    hf.1.continuousAt.continuousWithinAt
  simpa only [pow_zero, one_mul] using hlim

/-- `IsHolomorphicNonzeroAt f s₀` gives Laurent pole order `0` at `s₀`. -/
theorem IsHolomorphicNonzeroAt.hasPoleOrderAt_zero {f : ℂ → ℂ} {s₀ : ℂ}
    (hf : IsHolomorphicNonzeroAt f s₀) : HasPoleOrderAt f s₀ 0 :=
  ⟨f s₀, hf.hasLeadingPoleCoeffAt_zero⟩

/-- Mutual exclusivity of `IsHolomorphicNonzeroAt` and any positive-order pole. -/
theorem IsHolomorphicNonzeroAt.not_hasPoleOrderAt_of_pos {f : ℂ → ℂ} {s₀ : ℂ} {k : ℕ}
    (hf : IsHolomorphicNonzeroAt f s₀) (hk : 0 < k) : ¬ HasPoleOrderAt f s₀ k := fun hpole ↦ by
  have hEq : 0 = k := hf.hasPoleOrderAt_zero.unique hpole
  omega

/-- Mutual exclusivity of `IsHolomorphicNonzeroAt f s₀` and `HasSimplePoleAt f s₀`. -/
theorem IsHolomorphicNonzeroAt.not_hasSimplePoleAt {f : ℂ → ℂ} {s₀ : ℂ}
    (hf : IsHolomorphicNonzeroAt f s₀) : ¬ HasSimplePoleAt f s₀ := by
  rw [← hasPoleOrderAt_one_iff]
  exact hf.not_hasPoleOrderAt_of_pos Nat.zero_lt_one

/-- Pointwise multiplication preserves `IsHolomorphicNonzeroAt`. -/
theorem IsHolomorphicNonzeroAt.mul {f g : ℂ → ℂ} {s₀ : ℂ}
    (hf : IsHolomorphicNonzeroAt f s₀) (hg : IsHolomorphicNonzeroAt g s₀) :
    IsHolomorphicNonzeroAt (f * g) s₀ := ⟨hf.1.mul hg.1, mul_ne_zero hf.2 hg.2⟩

/-- Pointwise natural-number power preserves `IsHolomorphicNonzeroAt`. -/
theorem IsHolomorphicNonzeroAt.pow {f : ℂ → ℂ} {s₀ : ℂ}
    (hf : IsHolomorphicNonzeroAt f s₀) (m : ℕ) :
    IsHolomorphicNonzeroAt (fun s ↦ f s ^ m) s₀ := ⟨hf.1.pow m, pow_ne_zero m hf.2⟩

/-- Finite products over any `Finset` preserve `IsHolomorphicNonzeroAt`. -/
theorem IsHolomorphicNonzeroAt.finset_prod {ι : Type*} (I : Finset ι)
    {F : ι → ℂ → ℂ} {s₀ : ℂ} (hF : ∀ i ∈ I, IsHolomorphicNonzeroAt (F i) s₀) :
    IsHolomorphicNonzeroAt (fun s ↦ ∏ i ∈ I, F i s) s₀ := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨differentiableAt_const 1, by simp⟩
  | @insert a J ha ih =>
    have hprod := (hF a (Finset.mem_insert_self a J)).mul
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    exact ⟨by simpa [Finset.prod_insert ha, Pi.mul_def] using hprod.1,
      by simpa [Finset.prod_insert ha] using hprod.2⟩

/-- **Multiplicativity of Leading Laurent Polar Coefficients**. -/
theorem HasLeadingPoleCoeffAt.mul {f g : ℂ → ℂ} {s₀ : ℂ} {k m : ℕ} {c₁ c₂ : ℂ}
    (hf : HasLeadingPoleCoeffAt f s₀ k c₁) (hg : HasLeadingPoleCoeffAt g s₀ m c₂) :
    HasLeadingPoleCoeffAt (f * g) s₀ (k + m) (c₁ * c₂) := by
  refine ⟨mul_ne_zero hf.1 hg.1, (hf.2.mul hg.2).congr fun s ↦ ?_⟩
  dsimp
  rw [pow_add]
  ring

/-- **Multiplicative Pole-Order Additivity**: `HasPoleOrderAt (f * g) s₀ (k + m)`. -/
theorem HasPoleOrderAt.mul {f g : ℂ → ℂ} {s₀ : ℂ} {k m : ℕ}
    (hf : HasPoleOrderAt f s₀ k) (hg : HasPoleOrderAt g s₀ m) :
    HasPoleOrderAt (f * g) s₀ (k + m) := by
  rcases hf with ⟨c₁, hc₁⟩
  rcases hg with ⟨c₂, hc₂⟩
  exact ⟨c₁ * c₂, hc₁.mul hc₂⟩

/-- Leading polar coefficient of a natural-number power `f ^ m`. -/
theorem HasLeadingPoleCoeffAt.pow {f : ℂ → ℂ} {s₀ : ℂ} {k : ℕ} {c : ℂ}
    (hf : HasLeadingPoleCoeffAt f s₀ k c) (m : ℕ) :
    HasLeadingPoleCoeffAt (fun s ↦ f s ^ m) s₀ (m * k) (c ^ m) := by
  induction m with
  | zero => exact ⟨one_ne_zero, by simp⟩
  | succ m ih =>
    have hmul := hf.mul ih
    have hEq : (f * fun s ↦ f s ^ m) = fun s ↦ f s ^ (m + 1) := by
      funext s
      dsimp
      rw [pow_succ']
    rw [hEq, Nat.add_comm k (m * k), ← Nat.succ_mul] at hmul
    rw [pow_succ']
    exact hmul

/-- Pole-order multiplication under natural-number powers: `HasPoleOrderAt (f ^ m) s₀ (m * k)`. -/
theorem HasPoleOrderAt.pow {f : ℂ → ℂ} {s₀ : ℂ} {k : ℕ}
    (hf : HasPoleOrderAt f s₀ k) (m : ℕ) :
    HasPoleOrderAt (fun s ↦ f s ^ m) s₀ (m * k) := by
  rcases hf with ⟨c, hc⟩
  exact ⟨c ^ m, hc.pow m⟩

/-- Finite-product leading polar coefficient formula over any `Finset`. -/
theorem HasLeadingPoleCoeffAt.finset_prod {ι : Type*} (I : Finset ι)
    {F : ι → ℂ → ℂ} {s₀ : ℂ} {k : ι → ℕ} {c : ι → ℂ}
    (hF : ∀ i ∈ I, HasLeadingPoleCoeffAt (F i) s₀ (k i) (c i)) :
    HasLeadingPoleCoeffAt (fun s ↦ ∏ i ∈ I, F i s) s₀ (∑ i ∈ I, k i) (∏ i ∈ I, c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨one_ne_zero, by simp⟩
  | @insert a J ha ih =>
    have hmul := (hF a (Finset.mem_insert_self a J)).mul
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    rw [← Finset.sum_insert ha, ← Finset.prod_insert ha] at hmul
    refine ⟨hmul.1, hmul.2.congr fun s ↦ ?_⟩
    dsimp
    rw [Finset.prod_insert ha]

/-- **Finite-Product Pole-Order Additivity**: Laurent pole order sums across finite products. -/
theorem HasPoleOrderAt.finset_prod {ι : Type*} (I : Finset ι)
    {F : ι → ℂ → ℂ} {s₀ : ℂ} {k : ι → ℕ} (hF : ∀ i ∈ I, HasPoleOrderAt (F i) s₀ (k i)) :
    HasPoleOrderAt (fun s ↦ ∏ i ∈ I, F i s) s₀ (∑ i ∈ I, k i) := by
  choose c hc using fun (i : { x // x ∈ I }) ↦ hF i.1 i.2
  classical
  let c' : ι → ℂ := fun i ↦ if hi : i ∈ I then c ⟨i, hi⟩ else 1
  refine ⟨∏ i ∈ I, c' i, HasLeadingPoleCoeffAt.finset_prod I fun i hi ↦ ?_⟩
  simpa [c', hi] using hc ⟨i, hi⟩

/-- Simple-pole times holomorphic-nonvanishing gives residue `c * g s₀`. -/
theorem HasResidueAt.mul_isHolomorphicNonzeroAt {f g : ℂ → ℂ} {s₀ c : ℂ}
    (hf : HasResidueAt f s₀ c) (hg : IsHolomorphicNonzeroAt g s₀) :
    HasResidueAt (f * g) s₀ (c * g s₀) := by
  rw [← hasLeadingPoleCoeffAt_one_iff] at hf ⊢
  simpa using hf.mul hg.hasLeadingPoleCoeffAt_zero

/-- Holomorphic-nonvanishing times simple-pole gives residue `f s₀ * c`. -/
theorem IsHolomorphicNonzeroAt.mul_hasResidueAt {f g : ℂ → ℂ} {s₀ c : ℂ}
    (hf : IsHolomorphicNonzeroAt f s₀) (hg : HasResidueAt g s₀ c) :
    HasResidueAt (f * g) s₀ (f s₀ * c) := by
  rw [← hasLeadingPoleCoeffAt_one_iff] at hg ⊢
  simpa using hf.hasLeadingPoleCoeffAt_zero.mul hg

/-- **Asai Simple-Pole Dichotomy Theorem** (Goldberg 1994 and Mok 2015, Section 2.2):
uniquely one sign $\varepsilon$ has a simple pole at $s = 1$, the opposite sign is holomorphic and
nonvanishing at $1$, and $\mathrm{Res}_{s=1} L_{\mathrm{RS}} =
(\mathrm{Res}_{s=1} L_{\mathrm{As}^\varepsilon}) \cdot L_{\mathrm{As}^{-\varepsilon}}(1) \ne 0$. -/
theorem asai_simple_pole_dichotomy {L_RS : ℂ → ℂ} {L_As : AsaiSign → ℂ → ℂ}
    (hfact : L_RS =ᶠ[nhdsWithin 1 {(1 : ℂ)}ᶜ] (L_As .pos * L_As .neg))
    (hpole : HasSimplePoleAt L_RS 1)
    (hreg : ∀ ε : AsaiSign, HasAtMostSimplePoleAt (L_As ε) 1) :
    ∃! ε : AsaiSign,
      HasSimplePoleAt (L_As ε) 1 ∧
        IsHolomorphicNonzeroAt (L_As ε.opp) 1 ∧
        simplePoleResidue L_RS 1 = simplePoleResidue (L_As ε) 1 * L_As ε.opp 1 := by
  have hpole_ord : HasPoleOrderAt L_RS 1 1 := hasPoleOrderAt_one_iff.mpr hpole
  rcases hreg .pos with hpos_hol | hpos_pole
  · rcases hreg .neg with hneg_hol | hneg_pole
    · exfalso
      have h0 := hpos_hol.hasPoleOrderAt_zero.mul hneg_hol.hasPoleOrderAt_zero
      exact Nat.zero_ne_one ((h0.congr_nhdsWithin hfact.symm).unique hpole_ord)
    · refine ⟨.neg, ⟨hneg_pole, hpos_hol, ?_⟩, ?_⟩
      · have hres_RS := (hpos_hol.mul_hasResidueAt
          hneg_pole.hasResidueAt_simplePoleResidue).congr_nhdsWithin hfact.symm
        rw [hres_RS.simplePoleResidue_eq, AsaiSign.opp_neg, mul_comm]
      · intro ε' hε'
        cases ε' with
        | pos => exact absurd hε'.1 hpos_hol.not_hasSimplePoleAt
        | neg => rfl
  · rcases hreg .neg with hneg_hol | hneg_pole
    · refine ⟨.pos, ⟨hpos_pole, hneg_hol, ?_⟩, ?_⟩
      · have hres_RS := (hpos_pole.hasResidueAt_simplePoleResidue.mul_isHolomorphicNonzeroAt
          hneg_hol).congr_nhdsWithin hfact.symm
        rw [hres_RS.simplePoleResidue_eq, AsaiSign.opp_pos]
      · intro ε' hε'
        cases ε' with
        | pos => rfl
        | neg => exact absurd hε'.1 hneg_hol.not_hasSimplePoleAt
    · exfalso
      have h2 := (hasPoleOrderAt_one_iff.mpr hpos_pole).mul (hasPoleOrderAt_one_iff.mpr hneg_pole)
      have hEq : 2 = 1 := (h2.congr_nhdsWithin hfact.symm).unique hpole_ord
      omega

/-- Exclusive-or corollary for simple poles at $s = 1$. -/
theorem asai_simple_pole_pos_iff_not_neg {L_RS : ℂ → ℂ} {L_As : AsaiSign → ℂ → ℂ}
    (hfact : L_RS =ᶠ[nhdsWithin 1 {(1 : ℂ)}ᶜ] (L_As .pos * L_As .neg))
    (hpole : HasSimplePoleAt L_RS 1)
    (hreg : ∀ ε : AsaiSign, HasAtMostSimplePoleAt (L_As ε) 1) :
    HasSimplePoleAt (L_As .pos) 1 ↔ ¬ HasSimplePoleAt (L_As .neg) 1 := by
  obtain ⟨ε, ⟨hε_pole, hε_opp_hol, _⟩, _⟩ := asai_simple_pole_dichotomy hfact hpole hreg
  cases ε with
  | pos => exact ⟨fun _ ↦ hε_opp_hol.not_hasSimplePoleAt, fun _ ↦ hε_pole⟩
  | neg =>
    exact ⟨fun hp ↦ absurd hp hε_opp_hol.not_hasSimplePoleAt, fun hnp ↦ absurd hε_pole hnp⟩

/-- Opposite-sign holomorphy characterization at $s = 1$. -/
theorem asai_simple_pole_iff_opp_holomorphicNonzero {L_RS : ℂ → ℂ} {L_As : AsaiSign → ℂ → ℂ}
    (hfact : L_RS =ᶠ[nhdsWithin 1 {(1 : ℂ)}ᶜ] (L_As .pos * L_As .neg))
    (hpole : HasSimplePoleAt L_RS 1)
    (hreg : ∀ ε : AsaiSign, HasAtMostSimplePoleAt (L_As ε) 1) (ε : AsaiSign) :
    HasSimplePoleAt (L_As ε) 1 ↔ IsHolomorphicNonzeroAt (L_As ε.opp) 1 := by
  obtain ⟨ε₀, ⟨hε₀_pole, hε₀_opp_hol, _⟩, _⟩ := asai_simple_pole_dichotomy hfact hpole hreg
  by_cases hEq : ε = ε₀
  · subst hEq
    exact ⟨fun _ ↦ hε₀_opp_hol, fun _ ↦ hε₀_pole⟩
  · have hEq' : ε = ε₀.opp := AsaiSign.ne_iff_eq_opp.mp hEq
    subst hEq'
    rw [AsaiSign.opp_opp]
    exact ⟨fun hp ↦ absurd hp hε₀_opp_hol.not_hasSimplePoleAt,
      fun hh ↦ absurd hε₀_pole hh.not_hasSimplePoleAt⟩

/-- **Non-Conjugate-Self-Dual Holomorphy Theorem**: if $L_{\mathrm{RS}}$ is holomorphic and
nonvanishing at $s = 1$, then both $L_{\mathrm{As}^+}$ and $L_{\mathrm{As}^-}$ are holomorphic
and nonvanishing at $s = 1$. -/
theorem asai_holomorphic_both_of_rankinSelberg_holomorphic {L_RS : ℂ → ℂ}
    {L_As : AsaiSign → ℂ → ℂ}
    (hfact : L_RS =ᶠ[nhdsWithin 1 {(1 : ℂ)}ᶜ] (L_As .pos * L_As .neg))
    (hhol : IsHolomorphicNonzeroAt L_RS 1)
    (hreg : ∀ ε : AsaiSign, HasAtMostSimplePoleAt (L_As ε) 1) :
    ∀ ε : AsaiSign, IsHolomorphicNonzeroAt (L_As ε) 1 ∧ ¬ HasSimplePoleAt (L_As ε) 1 := by
  have hRS0 : HasPoleOrderAt L_RS 1 0 := hhol.hasPoleOrderAt_zero
  have hboth : IsHolomorphicNonzeroAt (L_As .pos) 1 ∧ IsHolomorphicNonzeroAt (L_As .neg) 1 := by
    rcases hreg .pos with hpos_hol | hpos_pole
    · rcases hreg .neg with hneg_hol | hneg_pole
      · exact ⟨hpos_hol, hneg_hol⟩
      · exfalso
        have h1 := hpos_hol.hasPoleOrderAt_zero.mul (hasPoleOrderAt_one_iff.mpr hneg_pole)
        exact Nat.zero_ne_one (hRS0.unique (h1.congr_nhdsWithin hfact.symm))
    · rcases hreg .neg with hneg_hol | hneg_pole
      · exfalso
        have h1 := (hasPoleOrderAt_one_iff.mpr hpos_pole).mul hneg_hol.hasPoleOrderAt_zero
        exact Nat.zero_ne_one (hRS0.unique (h1.congr_nhdsWithin hfact.symm))
      · exfalso
        have h2 := (hasPoleOrderAt_one_iff.mpr hpos_pole).mul (hasPoleOrderAt_one_iff.mpr hneg_pole)
        have hEq : 0 = 2 := hRS0.unique (h2.congr_nhdsWithin hfact.symm)
        omega
  intro ε
  cases ε with
  | pos => exact ⟨hboth.1, hboth.1.not_hasSimplePoleAt⟩
  | neg => exact ⟨hboth.2, hboth.2.not_hasSimplePoleAt⟩

end MeromorphicPoleCalculus

/-! ### 5. Concrete Ground Producers and Sharpness Counterexamples on `ℂ → ℂ` -/

section GroundProducersAndSharpness

/-- Canonical simple-pole polar kernel `s ↦ c * (s - s₀)⁻¹` has residue `c` at `s₀` when `c ≠ 0`. -/
theorem hasResidueAt_const_mul_sub_inv {s₀ c : ℂ} (hc : c ≠ 0) :
    HasResidueAt (fun s : ℂ ↦ c * (s - s₀)⁻¹) s₀ c := by
  refine ⟨hc, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsub : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
  calc
    c = c * 1 := (mul_one c).symm
    _ = c * ((s - s₀) * (s - s₀)⁻¹) := by rw [mul_inv_cancel₀ hsub]
    _ = (s - s₀) * (c * (s - s₀)⁻¹) := by ring

/-- Canonical order-`k` polar kernel `s ↦ c * ((s - s₀) ^ k)⁻¹` has leading coefficient `c`. -/
theorem hasLeadingPoleCoeffAt_const_mul_pow_inv {s₀ c : ℂ} (k : ℕ) (hc : c ≠ 0) :
    HasLeadingPoleCoeffAt (fun s : ℂ ↦ c * ((s - s₀) ^ k)⁻¹) s₀ k c := by
  refine ⟨hc, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hpow : (s - s₀) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hs)
  calc
    c = c * 1 := (mul_one c).symm
    _ = c * ((s - s₀) ^ k * ((s - s₀) ^ k)⁻¹) := by rw [mul_inv_cancel₀ hpow]
    _ = (s - s₀) ^ k * (c * ((s - s₀) ^ k)⁻¹) := by ring

/-- Shifted inverse linear factor `s ↦ (s + a)⁻¹` is holomorphic and nonvanishing at `1` when
`1 + a ≠ 0`. -/
theorem isHolomorphicNonzeroAt_add_inv_one {a : ℂ} (ha : (1 : ℂ) + a ≠ 0) :
    IsHolomorphicNonzeroAt (fun s : ℂ ↦ (s + a)⁻¹) 1 :=
  ⟨(differentiableAt_id.add (differentiableAt_const a)).inv ha, inv_ne_zero ha⟩

/-- Rational $\mathrm{GL}_1$ untwisted Asai pair $L_{\mathrm{As}^+}(s) = (s - 1)^{-1}$ and
$L_{\mathrm{As}^-}(s) = (s + 1)^{-1}$. -/
noncomputable def gl1UntwistedAsaiL : AsaiSign → ℂ → ℂ
  | .pos => fun s ↦ (s - 1)⁻¹
  | .neg => fun s ↦ (s + 1)⁻¹

/-- Evaluation of `gl1UntwistedAsaiL .pos` at `s`. -/
@[scoped simp] theorem gl1UntwistedAsaiL_pos_apply (s : ℂ) :
    gl1UntwistedAsaiL .pos s = (s - 1)⁻¹ := by rfl

/-- Evaluation of `gl1UntwistedAsaiL .neg` at `s`. -/
@[scoped simp] theorem gl1UntwistedAsaiL_neg_apply (s : ℂ) :
    gl1UntwistedAsaiL .neg s = (s + 1)⁻¹ := by rfl

/-- Rational $\mathrm{GL}_1$ untwisted Rankin--Selberg function $(s^2 - 1)^{-1}$. -/
noncomputable def gl1UntwistedRankinSelbergL : ℂ → ℂ := fun s ↦ (s ^ 2 - 1)⁻¹

/-- **Ground Producer 1 (Rational $\mathrm{GL}_1$ Untwisted Pair, $\varepsilon = \mathrm{pos}$)**.
-/
theorem exists_gl1_untwisted_pos_pole_dichotomy :
    gl1UntwistedRankinSelbergL =ᶠ[nhdsWithin 1 {(1 : ℂ)}ᶜ]
        (gl1UntwistedAsaiL .pos * gl1UntwistedAsaiL .neg) ∧
      HasSimplePoleAt gl1UntwistedRankinSelbergL 1 ∧
      (∀ ε : AsaiSign, HasAtMostSimplePoleAt (gl1UntwistedAsaiL ε) 1) ∧
      HasResidueAt (gl1UntwistedAsaiL .pos) 1 1 ∧
      IsHolomorphicNonzeroAt (gl1UntwistedAsaiL .neg) 1 ∧
      simplePoleResidue gl1UntwistedRankinSelbergL 1 = (2 : ℂ)⁻¹ := by
  have hfact : gl1UntwistedRankinSelbergL =ᶠ[nhdsWithin 1 {(1 : ℂ)}ᶜ]
      (gl1UntwistedAsaiL .pos * gl1UntwistedAsaiL .neg) := by
    filter_upwards [self_mem_nhdsWithin] with s _
    dsimp [gl1UntwistedRankinSelbergL, gl1UntwistedAsaiL]
    rw [← mul_inv]
    congr 1
    ring
  have hpos_res : HasResidueAt (gl1UntwistedAsaiL .pos) 1 1 := by
    simpa [gl1UntwistedAsaiL] using hasResidueAt_const_mul_sub_inv (s₀ := 1) one_ne_zero
  have hneg_hol : IsHolomorphicNonzeroAt (gl1UntwistedAsaiL .neg) 1 :=
    isHolomorphicNonzeroAt_add_inv_one (by norm_num)
  have hprod_res := hpos_res.mul_isHolomorphicNonzeroAt hneg_hol
  have hEq : (1 : ℂ) * gl1UntwistedAsaiL .neg 1 = (2 : ℂ)⁻¹ := by
    dsimp [gl1UntwistedAsaiL]
    norm_num
  rw [hEq] at hprod_res
  have hRS_res := hprod_res.congr_nhdsWithin hfact.symm
  refine ⟨hfact, ⟨(2 : ℂ)⁻¹, hRS_res⟩, ?_, hpos_res, hneg_hol, hRS_res.simplePoleResidue_eq⟩
  intro ε
  cases ε with
  | pos => exact Or.inr ⟨1, hpos_res⟩
  | neg => exact Or.inl hneg_hol

/-- Transcendental $\mathrm{GL}_1$ twisted Euler Asai pair $(1 \pm e^{1 - s})^{-1}$. -/
noncomputable def gl1TwistedEulerAsaiL : AsaiSign → ℂ → ℂ
  | .pos => fun s ↦ (1 + Complex.exp (1 - s))⁻¹
  | .neg => fun s ↦ (1 - Complex.exp (1 - s))⁻¹

/-- Evaluation of `gl1TwistedEulerAsaiL .pos` at `s`. -/
@[scoped simp] theorem gl1TwistedEulerAsaiL_pos_apply (s : ℂ) :
    gl1TwistedEulerAsaiL .pos s = (1 + Complex.exp (1 - s))⁻¹ := by rfl

/-- Evaluation of `gl1TwistedEulerAsaiL .neg` at `s`. -/
@[scoped simp] theorem gl1TwistedEulerAsaiL_neg_apply (s : ℂ) :
    gl1TwistedEulerAsaiL .neg s = (1 - Complex.exp (1 - s))⁻¹ := by rfl

/-- Transcendental $\mathrm{GL}_1$ twisted Rankin--Selberg function $(1 - e^{2(1 - s)})^{-1}$. -/
noncomputable def gl1TwistedEulerRankinSelbergL : ℂ → ℂ :=
  fun s ↦ (1 - Complex.exp (2 * (1 - s)))⁻¹

/-- **Ground Producer 2 (Transcendental Exponential Euler Pair, $\varepsilon = \mathrm{neg}$)**. -/
theorem exists_gl1_twisted_euler_neg_pole_dichotomy :
    gl1TwistedEulerRankinSelbergL =ᶠ[nhdsWithin 1 {(1 : ℂ)}ᶜ]
        (gl1TwistedEulerAsaiL .pos * gl1TwistedEulerAsaiL .neg) ∧
      HasSimplePoleAt gl1TwistedEulerRankinSelbergL 1 ∧
      (∀ ε : AsaiSign, HasAtMostSimplePoleAt (gl1TwistedEulerAsaiL ε) 1) ∧
      IsHolomorphicNonzeroAt (gl1TwistedEulerAsaiL .pos) 1 ∧
      HasResidueAt (gl1TwistedEulerAsaiL .neg) 1 1 ∧
      HasLeadingPoleCoeffAt (gl1TwistedEulerAsaiL .neg) 1 1 1 ∧
      HasPoleOrderAt (gl1TwistedEulerAsaiL .neg) 1 1 ∧
      simplePoleResidue gl1TwistedEulerRankinSelbergL 1 = (2 : ℂ)⁻¹ := by
  have hfact : gl1TwistedEulerRankinSelbergL =ᶠ[nhdsWithin 1 {(1 : ℂ)}ᶜ]
      (gl1TwistedEulerAsaiL .pos * gl1TwistedEulerAsaiL .neg) := by
    filter_upwards [self_mem_nhdsWithin] with s _
    dsimp [gl1TwistedEulerRankinSelbergL, gl1TwistedEulerAsaiL]
    rw [← mul_inv]
    congr 1
    have hexp : Complex.exp (2 * (1 - s)) = Complex.exp (1 - s) ^ 2 := by
      rw [sq, ← Complex.exp_add]
      ring_nf
    rw [hexp]
    ring
  have hpos_hol : IsHolomorphicNonzeroAt (gl1TwistedEulerAsaiL .pos) 1 := by
    have hval : (1 : ℂ) + Complex.exp (1 - 1) ≠ 0 := by
      rw [sub_self, Complex.exp_zero]
      norm_num
    have hdiff : DifferentiableAt ℂ (fun s : ℂ ↦ 1 + Complex.exp (1 - s)) 1 := by fun_prop
    exact ⟨hdiff.inv hval, inv_ne_zero hval⟩
  have hneg_res : HasResidueAt (gl1TwistedEulerAsaiL .neg) 1 1 := by
    refine ⟨one_ne_zero, ?_⟩
    let denom : ℂ → ℂ := fun s ↦ 1 - Complex.exp (1 - s)
    have hderiv_sub : HasDerivAt (fun s : ℂ ↦ 1 - s) (-1) 1 :=
      (hasDerivAt_id (1 : ℂ)).const_sub (1 : ℂ)
    have hderiv_exp := (Complex.hasDerivAt_exp (1 - (1 : ℂ))).comp (1 : ℂ) hderiv_sub
    have hderiv_denom_raw := hderiv_exp.const_sub (1 : ℂ)
    have hval1 : -(Complex.exp (1 - (1 : ℂ)) * (-1)) = 1 := by
      rw [sub_self, Complex.exp_zero]
      ring
    have hderiv_denom : HasDerivAt denom 1 1 := by
      rw [hval1] at hderiv_denom_raw
      exact hderiv_denom_raw
    have hslope := hderiv_denom.tendsto_slope.congr fun s ↦ slope_def_field denom 1 s
    have hdenom1 : denom 1 = 0 := by simp [denom]
    rw [hdenom1] at hslope
    have hinv := hslope.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr fun s ↦ ?_
    dsimp [denom, gl1TwistedEulerAsaiL]
    rw [sub_zero, inv_div, div_eq_mul_inv]
  have hprod_res := hpos_hol.mul_hasResidueAt hneg_res
  have hval_pos : gl1TwistedEulerAsaiL .pos 1 * 1 = (2 : ℂ)⁻¹ := by
    simp [gl1TwistedEulerAsaiL]
    norm_num
  rw [hval_pos] at hprod_res
  have hRS_res := hprod_res.congr_nhdsWithin hfact.symm
  have hneg_lead : HasLeadingPoleCoeffAt (gl1TwistedEulerAsaiL .neg) 1 1 1 :=
    hasLeadingPoleCoeffAt_one_iff.mpr hneg_res
  have hneg_ord : HasPoleOrderAt (gl1TwistedEulerAsaiL .neg) 1 1 := ⟨1, hneg_lead⟩
  refine ⟨hfact, ⟨(2 : ℂ)⁻¹, hRS_res⟩, ?_, hpos_hol, hneg_res, hneg_lead, hneg_ord,
    hRS_res.simplePoleResidue_eq⟩
  intro ε
  cases ε with
  | pos => exact Or.inl hpos_hol
  | neg => exact Or.inr ⟨1, hneg_res⟩

/-- **Sharpness Witness 1 (Non-Conjugate-Self-Dual Holomorphic Pair)**. -/
theorem exists_non_conjugate_selfDual_holomorphic_pair :
    ∃ (L_RS : ℂ → ℂ) (L_As : AsaiSign → ℂ → ℂ),
      L_RS =ᶠ[nhdsWithin 1 {(1 : ℂ)}ᶜ] (L_As .pos * L_As .neg) ∧
        IsHolomorphicNonzeroAt L_RS 1 ∧
        (∀ ε : AsaiSign, HasAtMostSimplePoleAt (L_As ε) 1) ∧
        ∀ ε : AsaiSign, ¬ HasSimplePoleAt (L_As ε) 1 := by
  let L_As : AsaiSign → ℂ → ℂ := fun ε ↦
    match ε with
    | .pos => fun s ↦ (s + 1)⁻¹
    | .neg => fun s ↦ (s + 2)⁻¹
  let L_RS : ℂ → ℂ := L_As .pos * L_As .neg
  have hpos : IsHolomorphicNonzeroAt (L_As .pos) 1 :=
    isHolomorphicNonzeroAt_add_inv_one (by norm_num)
  have hneg : IsHolomorphicNonzeroAt (L_As .neg) 1 :=
    isHolomorphicNonzeroAt_add_inv_one (by norm_num)
  have hRS : IsHolomorphicNonzeroAt L_RS 1 := hpos.mul hneg
  have hreg : ∀ ε : AsaiSign, HasAtMostSimplePoleAt (L_As ε) 1 := fun ε ↦ by
    cases ε with | pos => exact Or.inl hpos | neg => exact Or.inl hneg
  refine ⟨L_RS, L_As, Filter.EventuallyEq.rfl, hRS, hreg, fun ε ↦ ?_⟩
  exact (asai_holomorphic_both_of_rankinSelberg_holomorphic Filter.EventuallyEq.rfl hRS hreg ε).2

/-- **Sharpness Witness 2 (Failure of Simple-Pole Dichotomy Without Shahidi Regularity)**:
$L_{\mathrm{As}^+}(s) = ((s - 1)^2)^{-1}$ and $L_{\mathrm{As}^-}(s) = s - 1$ multiply to
$(s - 1)^{-1}$ on $\{1\}^c$, yet neither factor has a simple pole at $s = 1$. -/
theorem exists_double_pole_zero_violating_shahidi_dichotomy :
    ∃ (L_RS : ℂ → ℂ) (L_As : AsaiSign → ℂ → ℂ),
      L_RS =ᶠ[nhdsWithin 1 {(1 : ℂ)}ᶜ] (L_As .pos * L_As .neg) ∧
        HasSimplePoleAt L_RS 1 ∧
        HasLeadingPoleCoeffAt (L_As .pos) 1 2 1 ∧
        HasPoleOrderAt (L_As .pos) 1 2 ∧
        DifferentiableAt ℂ (L_As .neg) 1 ∧
        L_As .neg 1 = 0 ∧
        ∀ ε : AsaiSign, ¬ HasSimplePoleAt (L_As ε) 1 := by
  let L_As : AsaiSign → ℂ → ℂ := fun ε ↦
    match ε with
    | .pos => fun s ↦ ((s - 1) ^ 2)⁻¹
    | .neg => fun s ↦ s - 1
  let L_RS : ℂ → ℂ := fun s ↦ (s - 1)⁻¹
  have hfact : L_RS =ᶠ[nhdsWithin 1 {(1 : ℂ)}ᶜ] (L_As .pos * L_As .neg) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    dsimp [L_RS, L_As]
    rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ hsub, mul_one]
  have hRS_pole : HasSimplePoleAt L_RS 1 :=
    ⟨1, by simpa [L_RS] using hasResidueAt_const_mul_sub_inv (s₀ := 1) one_ne_zero⟩
  have hpos_lead2 : HasLeadingPoleCoeffAt (L_As .pos) 1 2 1 := by
    simpa [L_As] using hasLeadingPoleCoeffAt_const_mul_pow_inv (s₀ := 1) 2 one_ne_zero
  have hpos_ord2 : HasPoleOrderAt (L_As .pos) 1 2 := ⟨1, hpos_lead2⟩
  refine ⟨L_RS, L_As, hfact, hRS_pole, hpos_lead2, hpos_ord2,
    differentiableAt_id.sub (differentiableAt_const 1), sub_self 1, fun ε ↦ ?_⟩
  cases ε with
  | pos =>
    intro hpos_simple
    have hEq : 2 = 1 := hpos_ord2.unique (hasPoleOrderAt_one_iff.mpr hpos_simple)
    omega
  | neg =>
    intro ⟨c, hc_ne, hc_lim⟩
    have hcont : ContinuousAt (fun s : ℂ ↦ (s - 1) * L_As .neg s) 1 := by
      dsimp [L_As]
      fun_prop
    have hzero_lim :
        Filter.Tendsto (fun s : ℂ ↦ (s - 1) * L_As .neg s) (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds 0) := by
      have hval : (1 - (1 : ℂ)) * L_As .neg 1 = 0 := by simp [L_As]
      rw [← hval]
      exact hcont.continuousWithinAt
    exact hc_ne (tendsto_nhds_unique hc_lim hzero_lim)

end GroundProducersAndSharpness

end AutomorphicForm

end
