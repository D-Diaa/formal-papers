module

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Cochain
public import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# NS-Lie Algebras, Twisted $\mathcal{O}$-Operators on Lie Algebras, and Trace Maps

This module develops the binary theory of NS-Lie algebras, Lie trace linear forms, and
$2$-cocycle-twisted $\mathcal{O}$-operators on Lie algebras over an arbitrary commutative ring `R`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NSLieAlgebra`: an `R`-module `A` equipped with an `R`-bilinear operation
  `mul : A →ₗ[R] A →ₗ[R] A` ($\{\cdot, \cdot\}$) and an alternating `R`-bilinear operation
  `alt : A [⋀^Fin 2]→ₗ[R] A` ($[\![\cdot, \cdot]\!]$) satisfying the two NS-Lie identities.
* `PaperLib.NSLieAlgebra.altOp`: pointwise evaluation `N.altOp x y = N.alt ![x, y]`.
* `PaperLib.NSLieAlgebra.subBracket`: the subadjacent bracket
  $[x, y]_* = \{x, y\} - \{y, x\} + [\![x, y]\!]$.
* `PaperLib.NSLieAlgebra.SubAdjacent`: type wrapper equipping `A` with the subadjacent Lie
  algebra structure (`PaperLib.NSLieAlgebra.SubAdjacent.instLieRing`,
  `PaperLib.NSLieAlgebra.SubAdjacent.instLieAlgebra`).
* `PaperLib.LieAlgebra.IsTraceMap`: an `R`-linear form $\tau : L \to R$ on a Lie algebra `L`
  vanishing on all Lie brackets $\tau([x, y]) = 0$.
* `PaperLib.LieModule.IsTwistedOOperator`: a linear map $T : V \to L$ twisted by a
  Chevalley–Eilenberg $2$-cocycle $\Theta \in Z^2_{\mathrm{CE}}(L; V)$ satisfying
  $[T u, T v] = T(\rho(T u) v - \rho(T v) u + \Theta(T u, T v))$.
* `PaperLib.LieModule.IsTwistedOOperator.nsLieAlgebra`: the canonical NS-Lie algebra structure on
  `V` induced by a $\Theta$-twisted $\mathcal{O}$-operator `T`.

## Main results

* `PaperLib.NSLieAlgebra.mul_subBracket`, `PaperLib.NSLieAlgebra.subBracket_self`,
  `PaperLib.NSLieAlgebra.subBracket_swap`, `PaperLib.NSLieAlgebra.subBracket_jacobi`:
  Lie ring and Lie algebra identities for the subadjacent bracket of an NS-Lie algebra.
* `PaperLib.LieAlgebra.isTraceMap_iff`, `PaperLib.LieAlgebra.isTraceMap_zero`:
  characterization of trace maps and the zero trace map.
* `PaperLib.LieModule.isTwistedOOperator_iff`, `PaperLib.LieModule.twoCocycle_cyclic`:
  characterization of twisted $\mathcal{O}$-operators and cyclic Chevalley–Eilenberg $2$-cocycle
  identity.
* `PaperLib.LieModule.IsTwistedOOperator.map_subBracket`: every $\Theta$-twisted
  $\mathcal{O}$-operator `T` preserves the subadjacent Lie bracket $T([u, v]_*) = [T u, T v]$.

## References

* A. Das, *Twisted Rota–Baxter operators and Reynolds operators on Lie algebras and NS-Lie
  algebras*, J. Math. Phys. 62 (2021), `doi:10.1063/5.0051142`.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer-Verlag,
  New York, 1972, `doi:10.1007/978-1-4612-6398-2`.
* V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., Cambridge University Press, Cambridge,
  1990, `doi:10.1017/cbo9780511626234`.
-/

public section

namespace PaperLib

universe u v w

/-! ### 1. NS-Lie Algebras -/

/-- An NS-Lie algebra over a commutative ring $R$: an $R$-module $A$ equipped with an $R$-bilinear
operation `mul` ($\{\cdot, \cdot\}$) and an alternating $R$-bilinear operation `alt`
($[\![\cdot, \cdot]\!]$) satisfying the two NS-Lie identities (Das 2021):
1. $\{\{x, y\}, z\} - \{x, \{y, z\}\} - \{\{y, x\}, z\} + \{y, \{x, z\}\}
   + \{[\![x, y]\!], z\} = 0$,
2. $[\![x, [y, z]_*]\!] + [\![y, [z, x]_*]\!] + [\![z, [x, y]_*]\!]
   + \{x, [\![y, z]\!]\} + \{y, [\![z, x]\!]\} + \{z, [\![x, y]\!]\} = 0$,
where $[x, y]_* = \{x, y\} - \{y, x\} + [\![x, y]\!]$. -/
@[ext]
structure NSLieAlgebra (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A] where
  /-- The first bilinear operation $\{x, y\}$. -/
  mul : A →ₗ[R] A →ₗ[R] A
  /-- The alternating bilinear operation $[\![x, y]\!]$. -/
  alt : A [⋀^Fin 2]→ₗ[R] A
  /-- First NS-Lie identity. -/
  ns_one' : ∀ x y z : A,
    mul (mul x y) z - mul x (mul y z) - mul (mul y x) z + mul y (mul x z) +
      mul (alt ![x, y]) z = 0
  /-- Second NS-Lie identity. -/
  ns_two' : ∀ x y z : A,
    alt ![x, mul y z - mul z y + alt ![y, z]] +
    alt ![y, mul z x - mul x z + alt ![z, x]] +
    alt ![z, mul x y - mul y x + alt ![x, y]] +
    mul x (alt ![y, z]) + mul y (alt ![z, x]) + mul z (alt ![x, y]) = 0

namespace NSLieAlgebra

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- Pointwise evaluation of the alternating bracket `N.altOp x y = N.alt ![x, y]`. -/
def altOp (N : NSLieAlgebra R A) (x y : A) : A :=
  N.alt ![x, y]

/-- Definitional unfolding of `PaperLib.NSLieAlgebra.altOp`. -/
theorem altOp_def (N : NSLieAlgebra R A) (x y : A) :
    N.altOp x y = N.alt ![x, y] := by rfl

@[simp, grind =]
theorem alt_vecCons (N : NSLieAlgebra R A) (x y : A) :
    N.alt ![x, y] = N.altOp x y := by rfl

@[simp, grind =]
theorem altOp_self (N : NSLieAlgebra R A) (x : A) : N.altOp x x = 0 :=
  N.alt.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)

@[simp, grind =]
theorem altOp_add_left (N : NSLieAlgebra R A) (x₁ x₂ y : A) :
    N.altOp (x₁ + x₂) y = N.altOp x₁ y + N.altOp x₂ y := by
  have h := N.alt.map_update_add ![x₁, y] 0 x₁ x₂
  have h0 : Function.update ![x₁, y] (0 : Fin 2) (x₁ + x₂) = ![x₁ + x₂, y] := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x₁, y] (0 : Fin 2) x₁ = ![x₁, y] := by
    ext i; fin_cases i <;> rfl
  have h2 : Function.update ![x₁, y] (0 : Fin 2) x₂ = ![x₂, y] := by
    ext i; fin_cases i <;> rfl
  rw [h0, h1, h2] at h
  exact h

@[simp, grind =]
theorem altOp_add_right (N : NSLieAlgebra R A) (x y₁ y₂ : A) :
    N.altOp x (y₁ + y₂) = N.altOp x y₁ + N.altOp x y₂ := by
  have h := N.alt.map_update_add ![x, y₁] 1 y₁ y₂
  have h0 : Function.update ![x, y₁] (1 : Fin 2) (y₁ + y₂) = ![x, y₁ + y₂] := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y₁] (1 : Fin 2) y₁ = ![x, y₁] := by
    ext i; fin_cases i <;> rfl
  have h2 : Function.update ![x, y₁] (1 : Fin 2) y₂ = ![x, y₂] := by
    ext i; fin_cases i <;> rfl
  rw [h0, h1, h2] at h
  exact h

@[simp, grind =]
theorem altOp_smul_left (N : NSLieAlgebra R A) (r : R) (x y : A) :
    N.altOp (r • x) y = r • N.altOp x y := by
  have h := N.alt.map_update_smul ![x, y] 0 r x
  have h0 : Function.update ![x, y] (0 : Fin 2) (r • x) = ![r • x, y] := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y] (0 : Fin 2) x = ![x, y] := by
    ext i; fin_cases i <;> rfl
  rw [h0, h1] at h
  exact h

@[simp, grind =]
theorem altOp_smul_right (N : NSLieAlgebra R A) (r : R) (x y : A) :
    N.altOp x (r • y) = r • N.altOp x y := by
  have h := N.alt.map_update_smul ![x, y] 1 r y
  have h0 : Function.update ![x, y] (1 : Fin 2) (r • y) = ![x, r • y] := by
    ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, y] (1 : Fin 2) y = ![x, y] := by
    ext i; fin_cases i <;> rfl
  rw [h0, h1] at h
  exact h

@[simp, grind =]
theorem altOp_zero_left (N : NSLieAlgebra R A) (y : A) : N.altOp 0 y = 0 := by
  simpa [zero_smul] using N.altOp_smul_left 0 0 y

@[simp, grind =]
theorem altOp_zero_right (N : NSLieAlgebra R A) (x : A) : N.altOp x 0 = 0 := by
  simpa [zero_smul] using N.altOp_smul_right 0 x 0

@[simp, grind =]
theorem altOp_neg_left (N : NSLieAlgebra R A) (x y : A) : N.altOp (-x) y = -N.altOp x y := by
  simpa using N.altOp_smul_left (-1) x y

@[simp, grind =]
theorem altOp_neg_right (N : NSLieAlgebra R A) (x y : A) : N.altOp x (-y) = -N.altOp x y := by
  simpa using N.altOp_smul_right (-1) x y

@[simp, grind =]
theorem altOp_sub_left (N : NSLieAlgebra R A) (x₁ x₂ y : A) :
    N.altOp (x₁ - x₂) y = N.altOp x₁ y - N.altOp x₂ y := by
  simp [sub_eq_add_neg]

@[simp, grind =]
theorem altOp_sub_right (N : NSLieAlgebra R A) (x y₁ y₂ : A) :
    N.altOp x (y₁ - y₂) = N.altOp x y₁ - N.altOp x y₂ := by
  simp [sub_eq_add_neg]

/-- Skew-symmetry of the alternating operation: $[\![y, x]\!] = -[\![x, y]\!]$. -/
theorem altOp_swap (N : NSLieAlgebra R A) (x y : A) : N.altOp y x = -N.altOp x y := by
  have h : N.altOp (x + y) (x + y) = 0 := N.altOp_self (x + y)
  rw [altOp_add_left, altOp_add_right, altOp_add_right, altOp_self, altOp_self, zero_add,
    add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The subadjacent bracket $[x, y]_* = \{x, y\} - \{y, x\} + [\![x, y]\!]$ of an NS-Lie algebra. -/
def subBracket (N : NSLieAlgebra R A) (x y : A) : A :=
  N.mul x y - N.mul y x + N.altOp x y

/-- Definitional unfolding of `PaperLib.NSLieAlgebra.subBracket`. -/
theorem subBracket_def (N : NSLieAlgebra R A) (x y : A) :
    N.subBracket x y = N.mul x y - N.mul y x + N.altOp x y := by rfl

/-- First NS-Lie identity in terms of `subBracket`:
$\{[x, y]_*, z\} = \{x, \{y, z\}\} - \{y, \{x, z\}\}$. -/
theorem mul_subBracket (N : NSLieAlgebra R A) (x y z : A) :
    N.mul (N.subBracket x y) z = N.mul x (N.mul y z) - N.mul y (N.mul x z) := by
  have h := N.ns_one' x y z
  rw [alt_vecCons] at h
  rw [subBracket_def, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  exact eq_of_sub_eq_zero (by rw [← h]; abel)

/-- Second NS-Lie identity in terms of `subBracket`. -/
theorem ns_two (N : NSLieAlgebra R A) (x y z : A) :
    N.altOp x (N.subBracket y z) + N.altOp y (N.subBracket z x) + N.altOp z (N.subBracket x y) +
      N.mul x (N.altOp y z) + N.mul y (N.altOp z x) + N.mul z (N.altOp x y) = 0 :=
  N.ns_two' x y z

@[simp, grind =]
theorem subBracket_self (N : NSLieAlgebra R A) (x : A) : N.subBracket x x = 0 := by
  simp [subBracket_def]

theorem subBracket_swap (N : NSLieAlgebra R A) (x y : A) :
    N.subBracket y x = -N.subBracket x y := by
  rw [subBracket_def, subBracket_def, altOp_swap]
  abel

/-- The subadjacent bracket satisfies the Jacobi identity, making `(A, [·, ·]_*)` a Lie algebra. -/
theorem subBracket_jacobi (N : NSLieAlgebra R A) (x y z : A) :
    N.subBracket x (N.subBracket y z) =
      N.subBracket (N.subBracket x y) z + N.subBracket y (N.subBracket x z) := by
  have h1 := N.mul_subBracket x y z
  have h2 := N.mul_subBracket y z x
  have h4 := N.ns_two x y z
  have ha_zx : N.altOp x z = -N.altOp z x := N.altOp_swap z x
  apply eq_of_sub_eq_zero
  simp only [subBracket_def, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  have hL1 : N.mul (N.mul y z - N.mul z y + N.altOp y z) x =
      N.mul y (N.mul z x) - N.mul z (N.mul y x) := h2
  have hL2 : N.mul (N.mul x y - N.mul y x + N.altOp x y) z =
      N.mul x (N.mul y z) - N.mul y (N.mul x z) := h1
  have hL3 : N.mul (N.mul x z - N.mul z x + N.altOp x z) y =
      N.mul x (N.mul z y) - N.mul z (N.mul x y) := by
    simpa [subBracket_def] using N.mul_subBracket x z y
  have ha1 : N.altOp (N.mul x y - N.mul y x + N.altOp x y) z =
      -N.altOp z (N.mul x y - N.mul y x + N.altOp x y) := N.altOp_swap _ _
  have ha2 : N.altOp y (N.mul x z - N.mul z x + N.altOp x z) =
      -N.altOp y (N.mul z x - N.mul x z + N.altOp z x) := by
    have : N.mul x z - N.mul z x + N.altOp x z = -(N.mul z x - N.mul x z + N.altOp z x) := by
      rw [ha_zx]; abel
    rw [this, altOp_neg_right]
  rw [show N.mul (N.mul y z) x - N.mul (N.mul z y) x + N.mul (N.altOp y z) x =
        N.mul (N.mul y z - N.mul z y + N.altOp y z) x by
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]]
  rw [show N.mul (N.mul x y) z - N.mul (N.mul y x) z + N.mul (N.altOp x y) z =
        N.mul (N.mul x y - N.mul y x + N.altOp x y) z by
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]]
  rw [show N.mul (N.mul x z) y - N.mul (N.mul z x) y + N.mul (N.altOp x z) y =
        N.mul (N.mul x z - N.mul z x + N.altOp x z) y by
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]]
  rw [hL1, hL2, hL3, ha1, ha2, ha_zx, map_neg]
  have hgoal :
      N.mul x (N.mul y z) - N.mul x (N.mul z y) + N.mul x (N.altOp y z) -
        (N.mul y (N.mul z x) - N.mul z (N.mul y x)) +
        N.altOp x (N.mul y z - N.mul z y + N.altOp y z) -
      (N.mul x (N.mul y z) - N.mul y (N.mul x z) -
        (N.mul z (N.mul x y) - N.mul z (N.mul y x) + N.mul z (N.altOp x y)) +
        -N.altOp z (N.mul x y - N.mul y x + N.altOp x y) +
      (N.mul y (N.mul x z) - N.mul y (N.mul z x) + -N.mul y (N.altOp z x) -
        (N.mul x (N.mul z y) - N.mul z (N.mul x y)) +
        -N.altOp y (N.mul z x - N.mul x z + N.altOp z x))) =
      N.altOp x (N.mul y z - N.mul z y + N.altOp y z) +
      N.altOp y (N.mul z x - N.mul x z + N.altOp z x) +
      N.altOp z (N.mul x y - N.mul y x + N.altOp x y) +
      N.mul x (N.altOp y z) + N.mul y (N.altOp z x) + N.mul z (N.altOp x y) := by abel
  rw [hgoal]
  exact h4

/-- Type wrapper equipping an NS-Lie algebra `N` with its subadjacent Lie algebra structure
$[x, y]_* = \{x, y\} - \{y, x\} + [\![x, y]\!]$. -/
@[ext]
structure SubAdjacent (N : NSLieAlgebra R A) where
  /-- The underlying element of $A$. -/
  val : A

namespace SubAdjacent

variable {N : NSLieAlgebra R A}

instance : Zero (SubAdjacent N) := ⟨⟨0⟩⟩

instance : Add (SubAdjacent N) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

instance : Neg (SubAdjacent N) := ⟨fun x ↦ ⟨-x.val⟩⟩

instance : Sub (SubAdjacent N) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

instance : SMul ℕ (SubAdjacent N) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance : SMul ℤ (SubAdjacent N) := ⟨fun n x ↦ ⟨n • x.val⟩⟩

instance : SMul R (SubAdjacent N) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

@[simp] theorem mk_val (x : SubAdjacent N) : SubAdjacent.mk x.val = x := rfl

@[simp] theorem val_zero : (0 : SubAdjacent N).val = 0 := rfl

@[simp] theorem val_add (x y : SubAdjacent N) : (x + y).val = x.val + y.val := rfl

@[simp] theorem val_neg (x : SubAdjacent N) : (-x).val = -x.val := rfl

@[simp] theorem val_sub (x y : SubAdjacent N) : (x - y).val = x.val - y.val := rfl

@[simp] theorem val_smul (r : R) (x : SubAdjacent N) : (r • x).val = r • x.val := rfl

instance : AddCommGroup (SubAdjacent N) where
  add_assoc _ _ _ := SubAdjacent.ext (add_assoc _ _ _)
  zero_add _ := SubAdjacent.ext (zero_add _)
  add_zero _ := SubAdjacent.ext (add_zero _)
  nsmul := (· • ·)
  nsmul_zero _ := SubAdjacent.ext (zero_smul ℕ _)
  nsmul_succ _ _ := SubAdjacent.ext (succ_nsmul _ _)
  zsmul := (· • ·)
  zsmul_zero' _ := SubAdjacent.ext (zero_smul ℤ _)
  zsmul_succ' n x := SubAdjacent.ext <| by
    change ((n + 1 : ℕ) : ℤ) • x.val = (n : ℤ) • x.val + x.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n x := SubAdjacent.ext <| by
    change (Int.negSucc n) • x.val = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel _ := SubAdjacent.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := SubAdjacent.ext (sub_eq_add_neg _ _)
  add_comm _ _ := SubAdjacent.ext (add_comm _ _)

instance : Module R (SubAdjacent N) where
  one_smul _ := SubAdjacent.ext (one_smul R _)
  mul_smul _ _ _ := SubAdjacent.ext (mul_smul _ _ _)
  smul_zero _ := SubAdjacent.ext (smul_zero _)
  smul_add _ _ _ := SubAdjacent.ext (smul_add _ _ _)
  add_smul _ _ _ := SubAdjacent.ext (add_smul _ _ _)
  zero_smul _ := SubAdjacent.ext (zero_smul R _)

instance : Bracket (SubAdjacent N) (SubAdjacent N) :=
  ⟨fun x y ↦ ⟨N.subBracket x.val y.val⟩⟩

@[simp, grind =]
theorem val_bracket (x y : SubAdjacent N) : ⁅x, y⁆.val = N.subBracket x.val y.val := rfl

instance instLieRing : LieRing (SubAdjacent N) where
  add_lie x y z := SubAdjacent.ext <| by
    simp only [val_bracket, val_add, subBracket_def, map_add, LinearMap.add_apply, altOp_add_left]
    abel
  lie_add x y z := SubAdjacent.ext <| by
    simp only [val_bracket, val_add, subBracket_def, map_add, LinearMap.add_apply, altOp_add_right]
    abel
  lie_self x := SubAdjacent.ext <| N.subBracket_self x.val
  leibniz_lie x y z := SubAdjacent.ext <| N.subBracket_jacobi x.val y.val z.val

instance instLieAlgebra : LieAlgebra R (SubAdjacent N) where
  lie_smul r x y := SubAdjacent.ext <| by
    simp only [val_bracket, val_smul, subBracket_def, map_smul, LinearMap.smul_apply,
      altOp_smul_right, smul_add, smul_sub]

end SubAdjacent

end NSLieAlgebra

/-! ### 2. Trace Maps on Lie Algebras -/

namespace LieAlgebra

variable {R : Type u} {L : Type v} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A linear form $\tau : L \to R$ on a Lie algebra $L$ is a *trace map* if it vanishes on all
Lie brackets: $\tau([x, y]) = 0$ for all $x, y \in L$. -/
def IsTraceMap (τ : L →ₗ[R] R) : Prop :=
  ∀ x y : L, τ ⁅x, y⁆ = 0

/-- Definitional unfolding of `PaperLib.LieAlgebra.IsTraceMap`. -/
theorem isTraceMap_def (τ : L →ₗ[R] R) :
    IsTraceMap τ = ∀ x y : L, τ ⁅x, y⁆ = 0 := by rfl

/-- Characterization of `PaperLib.LieAlgebra.IsTraceMap`. -/
theorem isTraceMap_iff {τ : L →ₗ[R] R} :
    IsTraceMap τ ↔ ∀ x y : L, τ ⁅x, y⁆ = 0 := by exact Iff.rfl

/-- The zero functional is a trace map on any Lie algebra. -/
theorem isTraceMap_zero : IsTraceMap (0 : L →ₗ[R] R) := by intro _ _; rfl

end LieAlgebra

/-! ### 3. Twisted $\mathcal{O}$-Operators on Lie Algebras and Induced NS-Lie Algebras -/

namespace LieModule

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [_root_.LieModule R L V]

/-- A linear map $T : V \to L$ is a $\Theta$-twisted $\mathcal{O}$-operator on the Lie algebra $L$
with respect to a representation $V$ and a Chevalley–Eilenberg $2$-cocycle
$\Theta \in Z^2_{\mathrm{CE}}(L; V)$ if
$[T u, T v] = T(T u \cdot v - T v \cdot u + \Theta(T u, T v))$ for all $u, v \in V$. -/
def IsTwistedOOperator (Θ : _root_.LieModule.Cohomology.twoCocycle R L V) (T : V →ₗ[R] L) :
    Prop :=
  ∀ u v : V, ⁅T u, T v⁆ = T (⁅T u, v⁆ - ⁅T v, u⁆ + Θ.1 (T u) (T v))

/-- Definitional unfolding of `PaperLib.LieModule.IsTwistedOOperator`. -/
theorem isTwistedOOperator_def (Θ : _root_.LieModule.Cohomology.twoCocycle R L V)
    (T : V →ₗ[R] L) :
    IsTwistedOOperator Θ T =
      ∀ u v : V, ⁅T u, T v⁆ = T (⁅T u, v⁆ - ⁅T v, u⁆ + Θ.1 (T u) (T v)) := by
  rfl

/-- Characterization of `PaperLib.LieModule.IsTwistedOOperator`. -/
theorem isTwistedOOperator_iff {Θ : _root_.LieModule.Cohomology.twoCocycle R L V}
    {T : V →ₗ[R] L} :
    IsTwistedOOperator Θ T ↔
      ∀ u v : V, ⁅T u, T v⁆ = T (⁅T u, v⁆ - ⁅T v, u⁆ + Θ.1 (T u) (T v)) := by
  exact Iff.rfl

/-- The cocycle identity of $\Theta \in Z^2_{\mathrm{CE}}(L; V)$ in cyclic form:
$\rho(x)\Theta(y, z) + \rho(y)\Theta(z, x) + \rho(z)\Theta(x, y)
  + \Theta(x, [y, z]) + \Theta(y, [z, x]) + \Theta(z, [x, y]) = 0$. -/
theorem twoCocycle_cyclic (Θ : _root_.LieModule.Cohomology.twoCocycle R L V) (x y z : L) :
    ⁅x, Θ.1 y z⁆ + ⁅y, Θ.1 z x⁆ + ⁅z, Θ.1 x y⁆ +
      Θ.1 x ⁅y, z⁆ + Θ.1 y ⁅z, x⁆ + Θ.1 z ⁅x, y⁆ = 0 := by
  have h := (_root_.LieModule.Cohomology.mem_twoCocycle_iff R L V Θ.1).mp Θ.2
  have hxyz : _root_.LieModule.Cohomology.d₂₃ R L V Θ.1 x y z = 0 := by
    rw [h]; rfl
  rw [_root_.LieModule.Cohomology.d₂₃_apply] at hxyz
  have hs1 : -Θ.1 x z = Θ.1 z x := _root_.LieModule.Cohomology.twoCochain_skew Θ.1 x z
  have hs2 : -Θ.1 ⁅x, y⁆ z = Θ.1 z ⁅x, y⁆ :=
    _root_.LieModule.Cohomology.twoCochain_skew Θ.1 ⁅x, y⁆ z
  have hs3 : -Θ.1 ⁅y, z⁆ x = Θ.1 x ⁅y, z⁆ :=
    _root_.LieModule.Cohomology.twoCochain_skew Θ.1 ⁅y, z⁆ x
  have hs4 : Θ.1 ⁅x, z⁆ y = Θ.1 y ⁅z, x⁆ := by
    rw [← lie_skew x z, map_neg, LinearMap.neg_apply,
      _root_.LieModule.Cohomology.twoCochain_skew Θ.1 ⁅z, x⁆ y]
  have hly : -⁅y, Θ.1 x z⁆ = ⁅y, Θ.1 z x⁆ := by rw [← hs1, lie_neg]
  rw [← hxyz, ← hly, ← hs2, ← hs3, ← hs4]
  abel

/-- Every $\Theta$-twisted $\mathcal{O}$-operator $T : V \to L$ on a Lie algebra $L$ induces an
NS-Lie algebra structure on $V$ with $\{u, v\} = \rho(T u) v$ and
$[\![u, v]\!] = \Theta(T u, T v)$. -/
def IsTwistedOOperator.nsLieAlgebra {Θ : _root_.LieModule.Cohomology.twoCocycle R L V}
    {T : V →ₗ[R] L} (hT : IsTwistedOOperator Θ T) : NSLieAlgebra R V where
  mul :=
    LinearMap.mk₂ R (fun u v ↦ ⁅T u, v⁆)
      (fun u₁ u₂ v ↦ by simp only [map_add, add_lie])
      (fun r u v ↦ by simp only [map_smul, smul_lie])
      (fun u v₁ v₂ ↦ by simp only [lie_add])
      (fun r u v ↦ by simp only [lie_smul])
  alt :=
    AlternatingMap.mk
      { toFun := fun f ↦ Θ.1 (T (f 0)) (T (f 1))
        map_update_add' := fun f i a b ↦ by
          fin_cases i <;> simp [Function.update]
        map_update_smul' := fun f i r a ↦ by
          fin_cases i <;> simp [Function.update] }
      (fun f i j hv hij ↦ by
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · change Θ.1 (T (f 0)) (T (f 1)) = 0
          have hv' : f 0 = f 1 := hv
          rw [hv']; exact _root_.LieModule.Cohomology.twoCochain_alt Θ.1 (T (f 1))
        · change Θ.1 (T (f 0)) (T (f 1)) = 0
          have hv' : f 1 = f 0 := hv
          rw [hv']; exact _root_.LieModule.Cohomology.twoCochain_alt Θ.1 (T (f 0))
        · exact (hij rfl).elim)
  ns_one' u v w := by
    simp only [LinearMap.mk₂_apply, AlternatingMap.coe_mk, MultilinearMap.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hmap : T (⁅T u, v⁆ - ⁅T v, u⁆ + Θ.1 (T u) (T v)) = ⁅T u, T v⁆ := (hT u v).symm
    have hsum : ⁅T ⁅T u, v⁆, w⁆ - ⁅T ⁅T v, u⁆, w⁆ + ⁅T (Θ.1 (T u) (T v)), w⁆ =
        ⁅T (⁅T u, v⁆ - ⁅T v, u⁆ + Θ.1 (T u) (T v)), w⁆ := by
      simp only [map_add, map_sub, add_lie, sub_lie]
    have hjac : ⁅⁅T u, T v⁆, w⁆ = ⁅T u, ⁅T v, w⁆⁆ - ⁅T v, ⁅T u, w⁆⁆ := by
      rw [leibniz_lie]; abel
    have hrearr :
        ⁅T ⁅T u, v⁆, w⁆ - ⁅T u, ⁅T v, w⁆⁆ - ⁅T ⁅T v, u⁆, w⁆ + ⁅T v, ⁅T u, w⁆⁆ +
          ⁅T (Θ.1 (T u) (T v)), w⁆ =
        (⁅T ⁅T u, v⁆, w⁆ - ⁅T ⁅T v, u⁆, w⁆ + ⁅T (Θ.1 (T u) (T v)), w⁆) -
          (⁅T u, ⁅T v, w⁆⁆ - ⁅T v, ⁅T u, w⁆⁆) := by abel
    rw [hrearr, hsum, hmap, hjac, sub_self]
  ns_two' u v w := by
    simp only [LinearMap.mk₂_apply, AlternatingMap.coe_mk, MultilinearMap.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [← hT v w, ← hT w u, ← hT u v]
    have hcyc := twoCocycle_cyclic Θ (T u) (T v) (T w)
    rw [← hcyc]
    abel

@[simp, grind =]
theorem IsTwistedOOperator.nsLieAlgebra_mul {Θ : _root_.LieModule.Cohomology.twoCocycle R L V}
    {T : V →ₗ[R] L} (hT : IsTwistedOOperator Θ T) (u v : V) :
    hT.nsLieAlgebra.mul u v = ⁅T u, v⁆ := by rfl

@[simp, grind =]
theorem IsTwistedOOperator.nsLieAlgebra_altOp {Θ : _root_.LieModule.Cohomology.twoCocycle R L V}
    {T : V →ₗ[R] L} (hT : IsTwistedOOperator Θ T) (u v : V) :
    hT.nsLieAlgebra.altOp u v = Θ.1 (T u) (T v) := by rfl

/-- `T` preserves the bracket from the induced NS-Lie subadjacent Lie algebra to `L`. -/
theorem IsTwistedOOperator.map_subBracket {Θ : _root_.LieModule.Cohomology.twoCocycle R L V}
    {T : V →ₗ[R] L} (hT : IsTwistedOOperator Θ T) (u v : V) :
    T (hT.nsLieAlgebra.subBracket u v) = ⁅T u, T v⁆ :=
  (hT u v).symm

end LieModule

end PaperLib
