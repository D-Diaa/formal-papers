module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.Span.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Anti-Dendriform Rings and Algebras

This module defines anti-dendriform rings and algebras over an arbitrary commutative ring `R`,
develops their total associative multiplication (`AntiDendriformTotal`), left/right multiplication
operators (`lSucc`, `rSucc`, `lPrec`, `rPrec`, `lDot`, `rDot`), anti-Zinbiel algebras
(`IsAntiZinbiel`), homomorphisms, equivalences, automorphism groups, subalgebras, two-sided
ideals, and quotient anti-dendriform algebras, and provides nontrivial positive and negative
witnesses.

## Main declarations

- `AntiDendriformRing`, `AntiDendriformModule`: anti-dendriform rings and `R`-algebras, together
  with `AntiDendriformRing.dot`, derived `(A1)` equalities, and `AntiDendriformRing.abelian` /
  `AntiDendriformModule.abelian`.
- `AntiDendriformModule.lSucc`, `AntiDendriformModule.rSucc`, `AntiDendriformModule.lPrec`,
  `AntiDendriformModule.rPrec`, `AntiDendriformModule.lDot`, `AntiDendriformModule.rDot`: bundled
  left and right multiplication operators into `Module.End R A`.
- `AntiDendriformTotal`, `AntiDendriformTotal.ofTotal`, `AntiDendriformTotal.instNonUnitalRing`:
  type synonym equipping an anti-dendriform ring or algebra with its associative total product
  `x · y = x ≻ y + x ≺ y`.
- `IsAntiZinbiel`: predicate for anti-Zinbiel rings (`x ≻ y = y ≺ x`), implying commutativity of
  the total product.
- `LinearMap.IsAntiDendriformHom`, `LinearEquiv.IsAntiDendriformEquiv`, `AntiDendriform.Aut`,
  `Submodule.IsAntiDendriformSubalgebra`, `Submodule.IsAntiDendriformIdeal`,
  `Submodule.IsAntiDendriformIdeal.quotientAntiDendriformRing`, `Submodule.mkQ_isAntiDendriformHom`,
  `Submodule.IsAntiDendriformIdeal.quotient_unique`: morphism, automorphism subgroup, subalgebra,
  two-sided ideal, and quotient algebra APIs on canonical Mathlib carriers.
- `AntiDendriform.TruncatedCubic`, `AntiDendriform.QuadraticNilpotent`: nontrivial positive and
  negative witnesses separating abelian, anti-Zinbiel, non-anti-Zinbiel, subalgebra, and ideal
  properties over `ℚ`.
-/

@[expose] public section

/-- An anti-dendriform ring is an additive abelian group `A` equipped with bi-additive `prec` (`≺`)
and `succ` (`≻`) satisfying the signed anti-dendriform identities `(A1)` and `(A2)`. -/
class AntiDendriformRing (A : Type*) extends AddCommGroup A where
  /-- Left anti-dendriform operation `x ≺ y`. -/
  prec : A → A → A
  /-- Right anti-dendriform operation `x ≻ y`. -/
  succ : A → A → A
  /-- Left additivity of `prec`. -/
  add_prec (x y z : A) : prec (x + y) z = prec x z + prec y z
  /-- Right additivity of `prec`. -/
  prec_add (x y z : A) : prec x (y + z) = prec x y + prec x z
  /-- Left additivity of `succ`. -/
  add_succ (x y z : A) : succ (x + y) z = succ x z + succ y z
  /-- Right additivity of `succ`. -/
  succ_add (x y z : A) : succ x (y + z) = succ x y + succ x z
  /-- First relation of `(A1)`: `x ≻ (y ≻ z) = -((x ≺ y + x ≻ y) ≻ z)`. -/
  succ_succ (x y z : A) : succ x (succ y z) = -succ (prec x y + succ x y) z
  /-- Second relation of `(A1)`: `x ≻ (y ≻ z) = -(x ≺ (y ≺ z + y ≻ z))`. -/
  succ_eq_neg_prec_dot (x y z : A) : succ x (succ y z) = -prec x (prec y z + succ y z)
  /-- Third relation of `(A1)`: `x ≻ (y ≻ z) = (x ≺ y) ≺ z`. -/
  prec_prec (x y z : A) : succ x (succ y z) = prec (prec x y) z
  /-- Axiom `(A2)`: `(x ≻ y) ≺ z = x ≻ (y ≺ z)`. -/
  succ_prec (x y z : A) : prec (succ x y) z = succ x (prec y z)

/-- An anti-dendriform algebra over `R` is an anti-dendriform ring `A` with `R`-bilinear `prec`
and `succ`. -/
class AntiDendriformModule (R A : Type*) [CommRing R] [AntiDendriformRing A]
    extends Module R A where
  /-- Left `R`-linearity of `AntiDendriformRing.prec`. -/
  smul_prec (r : R) (x y : A) : AntiDendriformRing.prec (r • x) y = r • AntiDendriformRing.prec x y
  /-- Right `R`-linearity of `AntiDendriformRing.prec`. -/
  prec_smul (r : R) (x y : A) : AntiDendriformRing.prec x (r • y) = r • AntiDendriformRing.prec x y
  /-- Left `R`-linearity of `AntiDendriformRing.succ`. -/
  smul_succ (r : R) (x y : A) : AntiDendriformRing.succ (r • x) y = r • AntiDendriformRing.succ x y
  /-- Right `R`-linearity of `AntiDendriformRing.succ`. -/
  succ_smul (r : R) (x y : A) : AntiDendriformRing.succ x (r • y) = r • AntiDendriformRing.succ x y

namespace AntiDendriformRing

section Basic
variable {A : Type*} [AntiDendriformRing A]

/-- Total associative multiplication `x · y = x ≻ y + x ≺ y` on an anti-dendriform ring. -/
def dot (x y : A) : A := succ x y + prec x y

/-- Definitional formula for `AntiDendriformRing.dot`. -/
theorem dot_def (x y : A) : dot x y = succ x y + prec x y := rfl

/-- Left anti-dendriform multiplication `prec` with `0` on the left vanishes. -/
@[simp, grind =] theorem zero_prec (x : A) : prec 0 x = 0 :=
  (AddMonoidHom.mk' (fun y : A ↦ prec y x) fun y z ↦ add_prec y z x).map_zero

/-- Left anti-dendriform multiplication `prec` with `0` on the right vanishes. -/
@[simp, grind =] theorem prec_zero (x : A) : prec x 0 = 0 :=
  (AddMonoidHom.mk' (prec x) (prec_add x)).map_zero

/-- Right anti-dendriform multiplication `succ` with `0` on the left vanishes. -/
@[simp, grind =] theorem zero_succ (x : A) : succ 0 x = 0 :=
  (AddMonoidHom.mk' (fun y : A ↦ succ y x) fun y z ↦ add_succ y z x).map_zero

/-- Right anti-dendriform multiplication `succ` with `0` on the right vanishes. -/
@[simp, grind =] theorem succ_zero (x : A) : succ x 0 = 0 :=
  (AddMonoidHom.mk' (succ x) (succ_add x)).map_zero

/-- Negation pulls out of the left argument of `prec`. -/
@[simp, grind =] theorem neg_prec (x y : A) : prec (-x) y = -prec x y :=
  (AddMonoidHom.mk' (fun u : A ↦ prec u y) fun u v ↦ add_prec u v y).map_neg x

/-- Negation pulls out of the right argument of `prec`. -/
@[simp, grind =] theorem prec_neg (x y : A) : prec x (-y) = -prec x y :=
  (AddMonoidHom.mk' (prec x) (prec_add x)).map_neg y

/-- Negation pulls out of the left argument of `succ`. -/
@[simp, grind =] theorem neg_succ (x y : A) : succ (-x) y = -succ x y :=
  (AddMonoidHom.mk' (fun u : A ↦ succ u y) fun u v ↦ add_succ u v y).map_neg x

/-- Negation pulls out of the right argument of `succ`. -/
@[simp, grind =] theorem succ_neg (x y : A) : succ x (-y) = -succ x y :=
  (AddMonoidHom.mk' (succ x) (succ_add x)).map_neg y

/-- Subtraction distributes over the left argument of `prec`. -/
@[simp, grind =] theorem sub_prec (x y z : A) : prec (x - y) z = prec x z - prec y z :=
  eq_sub_of_add_eq (by rw [← add_prec, sub_add_cancel])

/-- Subtraction distributes over the right argument of `prec`. -/
@[simp, grind =] theorem prec_sub (x y z : A) : prec x (y - z) = prec x y - prec x z :=
  eq_sub_of_add_eq (by rw [← prec_add, sub_add_cancel])

/-- Subtraction distributes over the left argument of `succ`. -/
@[simp, grind =] theorem sub_succ (x y z : A) : succ (x - y) z = succ x z - succ y z :=
  eq_sub_of_add_eq (by rw [← add_succ, sub_add_cancel])

/-- Subtraction distributes over the right argument of `succ`. -/
@[simp, grind =] theorem succ_sub (x y z : A) : succ x (y - z) = succ x y - succ x z :=
  eq_sub_of_add_eq (by rw [← succ_add, sub_add_cancel])

/-- Total multiplication `dot` with `0` on the left vanishes. -/
@[simp, grind =] theorem zero_dot (x : A) : dot 0 x = 0 := by
  simp [dot_def]

/-- Total multiplication `dot` with `0` on the right vanishes. -/
@[simp, grind =] theorem dot_zero (x : A) : dot x 0 = 0 := by
  simp [dot_def]

/-- Left additivity of `dot`. -/
@[simp, grind =] theorem add_dot (x y z : A) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot_def, add_succ, add_prec]; abel

/-- Right additivity of `dot`. -/
@[simp, grind =] theorem dot_add (x y z : A) : dot x (y + z) = dot x y + dot x z := by
  simp only [dot_def, succ_add, prec_add]; abel

/-- Negation pulls out of the left argument of `dot`. -/
@[simp, grind =] theorem neg_dot (x y : A) : dot (-x) y = -dot x y := by
  simp only [dot_def, neg_succ, neg_prec]; abel

/-- Negation pulls out of the right argument of `dot`. -/
@[simp, grind =] theorem dot_neg (x y : A) : dot x (-y) = -dot x y := by
  simp only [dot_def, succ_neg, prec_neg]; abel

/-- Subtraction distributes over the left argument of `dot`. -/
@[simp, grind =] theorem sub_dot (x y z : A) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot_def, sub_succ, sub_prec]; abel

/-- Subtraction distributes over the right argument of `dot`. -/
@[simp, grind =] theorem dot_sub (x y z : A) : dot x (y - z) = dot x y - dot x z := by
  simp only [dot_def, succ_sub, prec_sub]; abel

/-- Natural-number scalar multiplication pulls out of the left argument of `prec`. -/
@[simp] theorem natSmul_prec (n : ℕ) (x y : A) : prec (n • x) y = n • prec x y :=
  (AddMonoidHom.mk' (fun u : A ↦ prec u y) fun u v ↦ add_prec u v y).map_nsmul n x

/-- Natural-number scalar multiplication pulls out of the right argument of `prec`. -/
@[simp] theorem prec_natSmul (n : ℕ) (x y : A) : prec x (n • y) = n • prec x y :=
  (AddMonoidHom.mk' (prec x) (prec_add x)).map_nsmul n y

/-- Natural-number scalar multiplication pulls out of the left argument of `succ`. -/
@[simp] theorem natSmul_succ (n : ℕ) (x y : A) : succ (n • x) y = n • succ x y :=
  (AddMonoidHom.mk' (fun u : A ↦ succ u y) fun u v ↦ add_succ u v y).map_nsmul n x

/-- Natural-number scalar multiplication pulls out of the right argument of `succ`. -/
@[simp] theorem succ_natSmul (n : ℕ) (x y : A) : succ x (n • y) = n • succ x y :=
  (AddMonoidHom.mk' (succ x) (succ_add x)).map_nsmul n y

/-- Natural-number scalar multiplication pulls out of the left argument of `dot`. -/
@[simp] theorem natSmul_dot (n : ℕ) (x y : A) : dot (n • x) y = n • dot x y := by
  simp [dot_def, smul_add]

/-- Natural-number scalar multiplication pulls out of the right argument of `dot`. -/
@[simp] theorem dot_natSmul (n : ℕ) (x y : A) : dot x (n • y) = n • dot x y := by
  simp [dot_def, smul_add]

/-- Integer scalar multiplication pulls out of the left argument of `prec`. -/
theorem intSmul_prec (k : ℤ) (x y : A) : prec (k • x) y = k • prec x y :=
  (AddMonoidHom.mk' (fun u : A ↦ prec u y) fun u v ↦ add_prec u v y).map_zsmul k x

/-- Integer scalar multiplication pulls out of the right argument of `prec`. -/
theorem prec_intSmul (k : ℤ) (x y : A) : prec x (k • y) = k • prec x y :=
  (AddMonoidHom.mk' (prec x) (prec_add x)).map_zsmul k y

/-- Integer scalar multiplication pulls out of the left argument of `succ`. -/
theorem intSmul_succ (k : ℤ) (x y : A) : succ (k • x) y = k • succ x y :=
  (AddMonoidHom.mk' (fun u : A ↦ succ u y) fun u v ↦ add_succ u v y).map_zsmul k x

/-- Integer scalar multiplication pulls out of the right argument of `succ`. -/
theorem succ_intSmul (k : ℤ) (x y : A) : succ x (k • y) = k • succ x y :=
  (AddMonoidHom.mk' (succ x) (succ_add x)).map_zsmul k y

/-- Integer scalar multiplication pulls out of the left argument of `dot`. -/
theorem intSmul_dot (k : ℤ) (x y : A) : dot (k • x) y = k • dot x y := by
  simp [dot_def, intSmul_succ, intSmul_prec, smul_add]

/-- Integer scalar multiplication pulls out of the right argument of `dot`. -/
theorem dot_intSmul (k : ℤ) (x y : A) : dot x (k • y) = k • dot x y := by
  simp [dot_def, succ_intSmul, prec_intSmul, smul_add]

/-! ### Derived forms of `(A1)` and associativity of `dot` -/

/-- `(A1)` relating `x ≻ (y ≻ z)` to `-(x · y) ≻ z`. -/
theorem succ_succ_eq_neg_succ_dot (x y z : A) : succ x (succ y z) = -succ (dot x y) z := by
  rw [dot_def, add_comm, succ_succ]

/-- `(A1)` relating `(x · y) ≻ z` to `-(x ≻ (y ≻ z))`. -/
theorem succ_dot (x y z : A) : succ (dot x y) z = -succ x (succ y z) := by
  rw [succ_succ_eq_neg_succ_dot, neg_neg]

/-- `(A1)` relating `x ≻ (y ≻ z)` to `-x ≺ (y · z)`. -/
theorem succ_succ_eq_neg_prec_dot (x y z : A) : succ x (succ y z) = -prec x (dot y z) := by
  rw [dot_def, add_comm, succ_eq_neg_prec_dot]

/-- `(A1)` relating `x ≺ (y · z)` to `-(x ≻ (y ≻ z))`. -/
theorem prec_dot (x y z : A) : prec x (dot y z) = -succ x (succ y z) := by
  rw [succ_succ_eq_neg_prec_dot, neg_neg]

/-- `(A1)` relating `(x ≺ y) ≺ z` to `x ≻ (y ≻ z)`. -/
theorem prec_prec_eq_succ_succ (x y z : A) : prec (prec x y) z = succ x (succ y z) :=
  (prec_prec x y z).symm

/-- `(A1)` relating `(x · y) ≻ z` to `x ≺ (y · z)`. -/
theorem succ_dot_eq_prec_dot (x y z : A) : succ (dot x y) z = prec x (dot y z) := by
  rw [succ_dot, prec_dot]

/-- `(A1)` relating `(x · y) ≻ z` to `-((x ≺ y) ≺ z)`. -/
theorem succ_dot_eq_neg_prec_prec (x y z : A) : succ (dot x y) z = -prec (prec x y) z := by
  rw [succ_dot, prec_prec]

/-- `(A1)` relating `x ≺ (y · z)` to `-((x ≺ y) ≺ z)`. -/
theorem prec_dot_eq_neg_prec_prec (x y z : A) : prec x (dot y z) = -prec (prec x y) z := by
  rw [prec_dot, prec_prec]

/-- `(A1)` relating `(x ≺ y) ≺ z` to `-((x · y) ≻ z)`. -/
theorem prec_prec_eq_neg_succ_dot (x y z : A) : prec (prec x y) z = -succ (dot x y) z := by
  rw [prec_prec_eq_succ_succ, succ_succ_eq_neg_succ_dot]

/-- `(A1)` relating `(x ≺ y) ≺ z` to `-(x ≺ (y · z))`. -/
theorem prec_prec_eq_neg_prec_dot (x y z : A) : prec (prec x y) z = -prec x (dot y z) := by
  rw [prec_prec_eq_succ_succ, succ_succ_eq_neg_prec_dot]

/-- Left-associated triple total product equals `x ≻ (y ≺ z)`. -/
theorem dot_mul_left_eq_succ_prec (x y z : A) : dot (dot x y) z = succ x (prec y z) := by
  rw [dot_def (dot x y) z, succ_dot, dot_def x y, add_prec, succ_prec, ← prec_prec]
  abel

/-- Right-associated triple total product equals `x ≻ (y ≺ z)`. -/
theorem dot_mul_right_eq_succ_prec (x y z : A) : dot x (dot y z) = succ x (prec y z) := by
  rw [dot_def x (dot y z), prec_dot, dot_def y z, succ_add]
  abel

/-- Associativity of the total product `dot` on any anti-dendriform ring. -/
theorem dot_assoc (x y z : A) : dot (dot x y) z = dot x (dot y z) := by
  rw [dot_mul_left_eq_succ_prec, dot_mul_right_eq_succ_prec]

end Basic

/-- The abelian (zero) anti-dendriform ring on any `AddCommGroup A`, with `x ≺ y = 0` and
`x ≻ y = 0`. -/
@[instance_reducible]
def abelian (A : Type*) [AddCommGroup A] : AntiDendriformRing A where
  prec _ _ := 0
  succ _ _ := 0
  add_prec _ _ _ := (add_zero 0).symm
  prec_add _ _ _ := (add_zero 0).symm
  add_succ _ _ _ := (add_zero 0).symm
  succ_add _ _ _ := (add_zero 0).symm
  succ_succ _ _ _ := neg_zero.symm
  succ_eq_neg_prec_dot _ _ _ := neg_zero.symm
  prec_prec _ _ _ := rfl
  succ_prec _ _ _ := rfl

/-- In the abelian anti-dendriform ring on `A`, `prec` is identically zero. -/
theorem abelian_prec {A : Type*} [AddCommGroup A] (x y : A) :
    @prec A (abelian A) x y = 0 := rfl

/-- In the abelian anti-dendriform ring on `A`, `succ` is identically zero. -/
theorem abelian_succ {A : Type*} [AddCommGroup A] (x y : A) :
    @succ A (abelian A) x y = 0 := rfl

/-- In the abelian anti-dendriform ring on `A`, `dot` is identically zero. -/
theorem abelian_dot {A : Type*} [AddCommGroup A] (x y : A) :
    @dot A (abelian A) x y = 0 := zero_add 0

end AntiDendriformRing

namespace AntiDendriformModule

section Basic
variable {R A : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]

/-- Left `R`-linearity of `AntiDendriformRing.dot`. -/
@[simp, grind =] theorem smul_dot (r : R) (x y : A) :
    AntiDendriformRing.dot (r • x) y = r • AntiDendriformRing.dot x y := by
  simp only [AntiDendriformRing.dot_def, smul_succ, smul_prec, smul_add]

/-- Right `R`-linearity of `AntiDendriformRing.dot`. -/
@[simp, grind =] theorem dot_smul (r : R) (x y : A) :
    AntiDendriformRing.dot x (r • y) = r • AntiDendriformRing.dot x y := by
  simp only [AntiDendriformRing.dot_def, succ_smul, prec_smul, smul_add]

/-- Every anti-dendriform ring is canonically an anti-dendriform `ℤ`-algebra. -/
instance instAntiDendriformModuleInt {B : Type*} [AntiDendriformRing B] :
    AntiDendriformModule ℤ B where
  smul_prec := AntiDendriformRing.intSmul_prec
  prec_smul := AntiDendriformRing.prec_intSmul
  smul_succ := AntiDendriformRing.intSmul_succ
  succ_smul := AntiDendriformRing.succ_intSmul

end Basic

/-- The abelian (zero) anti-dendriform `R`-algebra on any `R`-module `A`. -/
@[instance_reducible]
def abelian (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :
    @AntiDendriformModule R A _ (AntiDendriformRing.abelian A) :=
  let _ := AntiDendriformRing.abelian A
  { toModule := inferInstance
    smul_prec := fun _ _ _ ↦ (smul_zero _).symm
    prec_smul := fun _ _ _ ↦ (smul_zero _).symm
    smul_succ := fun _ _ _ ↦ (smul_zero _).symm
    succ_smul := fun _ _ _ ↦ (smul_zero _).symm }

section Operators
variable (R : Type*) {A : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]

/-- Left `succ` multiplication operator `x ↦ (y ↦ x ≻ y)` as an `R`-linear map into
`Module.End R A`. -/
def lSucc : A →ₗ[R] Module.End R A :=
  LinearMap.mk₂ R AntiDendriformRing.succ AntiDendriformRing.add_succ
    smul_succ AntiDendriformRing.succ_add succ_smul

/-- Definitional formula for `AntiDendriformModule.lSucc`. -/
theorem lSucc_def :
    lSucc R (A := A) = LinearMap.mk₂ R AntiDendriformRing.succ AntiDendriformRing.add_succ
      smul_succ AntiDendriformRing.succ_add succ_smul := rfl

/-- Applying `lSucc R x` to `y` computes `x ≻ y`. -/
@[simp, grind =] theorem lSucc_apply (x y : A) :
    lSucc R x y = AntiDendriformRing.succ x y := rfl

/-- Right `succ` multiplication operator `x ↦ (y ↦ y ≻ x)` as an `R`-linear map into
`Module.End R A`. -/
def rSucc : A →ₗ[R] Module.End R A :=
  LinearMap.mk₂ R (fun x y ↦ AntiDendriformRing.succ y x)
    (fun _ _ _ ↦ AntiDendriformRing.succ_add _ _ _) (fun _ _ _ ↦ succ_smul _ _ _)
    (fun _ _ _ ↦ AntiDendriformRing.add_succ _ _ _) (fun _ _ _ ↦ smul_succ _ _ _)

/-- Definitional formula for `AntiDendriformModule.rSucc`. -/
theorem rSucc_def :
    rSucc R (A := A) = LinearMap.mk₂ R (fun x y ↦ AntiDendriformRing.succ y x)
      (fun _ _ _ ↦ AntiDendriformRing.succ_add _ _ _) (fun _ _ _ ↦ succ_smul _ _ _)
      (fun _ _ _ ↦ AntiDendriformRing.add_succ _ _ _) (fun _ _ _ ↦ smul_succ _ _ _) := rfl

/-- Applying `rSucc R x` to `y` computes `y ≻ x`. -/
@[simp, grind =] theorem rSucc_apply (x y : A) :
    rSucc R x y = AntiDendriformRing.succ y x := rfl

/-- Left `prec` multiplication operator `x ↦ (y ↦ x ≺ y)` as an `R`-linear map into
`Module.End R A`. -/
def lPrec : A →ₗ[R] Module.End R A :=
  LinearMap.mk₂ R AntiDendriformRing.prec AntiDendriformRing.add_prec
    smul_prec AntiDendriformRing.prec_add prec_smul

/-- Definitional formula for `AntiDendriformModule.lPrec`. -/
theorem lPrec_def :
    lPrec R (A := A) = LinearMap.mk₂ R AntiDendriformRing.prec AntiDendriformRing.add_prec
      smul_prec AntiDendriformRing.prec_add prec_smul := rfl

/-- Applying `lPrec R x` to `y` computes `x ≺ y`. -/
@[simp, grind =] theorem lPrec_apply (x y : A) :
    lPrec R x y = AntiDendriformRing.prec x y := rfl

/-- Right `prec` multiplication operator `x ↦ (y ↦ y ≺ x)` as an `R`-linear map into
`Module.End R A`. -/
def rPrec : A →ₗ[R] Module.End R A :=
  LinearMap.mk₂ R (fun x y ↦ AntiDendriformRing.prec y x)
    (fun _ _ _ ↦ AntiDendriformRing.prec_add _ _ _) (fun _ _ _ ↦ prec_smul _ _ _)
    (fun _ _ _ ↦ AntiDendriformRing.add_prec _ _ _) (fun _ _ _ ↦ smul_prec _ _ _)

/-- Definitional formula for `AntiDendriformModule.rPrec`. -/
theorem rPrec_def :
    rPrec R (A := A) = LinearMap.mk₂ R (fun x y ↦ AntiDendriformRing.prec y x)
      (fun _ _ _ ↦ AntiDendriformRing.prec_add _ _ _) (fun _ _ _ ↦ prec_smul _ _ _)
      (fun _ _ _ ↦ AntiDendriformRing.add_prec _ _ _) (fun _ _ _ ↦ smul_prec _ _ _) := rfl

/-- Applying `rPrec R x` to `y` computes `y ≺ x`. -/
@[simp, grind =] theorem rPrec_apply (x y : A) :
    rPrec R x y = AntiDendriformRing.prec y x := rfl

/-- Left total multiplication operator `x ↦ (y ↦ x · y)` as an `R`-linear map into
`Module.End R A`. -/
def lDot : A →ₗ[R] Module.End R A :=
  LinearMap.mk₂ R AntiDendriformRing.dot AntiDendriformRing.add_dot
    smul_dot AntiDendriformRing.dot_add dot_smul

/-- Definitional formula for `AntiDendriformModule.lDot`. -/
theorem lDot_def :
    lDot R (A := A) = LinearMap.mk₂ R AntiDendriformRing.dot AntiDendriformRing.add_dot
      smul_dot AntiDendriformRing.dot_add dot_smul := rfl

/-- Applying `lDot R x` to `y` computes `x · y`. -/
@[simp, grind =] theorem lDot_apply (x y : A) :
    lDot R x y = AntiDendriformRing.dot x y := rfl

/-- Right total multiplication operator `x ↦ (y ↦ y · x)` as an `R`-linear map into
`Module.End R A`. -/
def rDot : A →ₗ[R] Module.End R A :=
  LinearMap.mk₂ R (fun x y ↦ AntiDendriformRing.dot y x)
    (fun _ _ _ ↦ AntiDendriformRing.dot_add _ _ _) (fun _ _ _ ↦ dot_smul _ _ _)
    (fun _ _ _ ↦ AntiDendriformRing.add_dot _ _ _) (fun _ _ _ ↦ smul_dot _ _ _)

/-- Definitional formula for `AntiDendriformModule.rDot`. -/
theorem rDot_def :
    rDot R (A := A) = LinearMap.mk₂ R (fun x y ↦ AntiDendriformRing.dot y x)
      (fun _ _ _ ↦ AntiDendriformRing.dot_add _ _ _) (fun _ _ _ ↦ dot_smul _ _ _)
      (fun _ _ _ ↦ AntiDendriformRing.add_dot _ _ _) (fun _ _ _ ↦ smul_dot _ _ _) := rfl

/-- Applying `rDot R x` to `y` computes `y · x`. -/
@[simp, grind =] theorem rDot_apply (x y : A) :
    rDot R x y = AntiDendriformRing.dot y x := rfl

/-- Sum decomposition `lDot = lSucc + lPrec`. -/
theorem lDot_eq_lSucc_add_lPrec : lDot R (A := A) = lSucc R + lPrec R := by
  ext x y; exact AntiDendriformRing.dot_def x y

/-- Sum decomposition `rDot = rSucc + rPrec`. -/
theorem rDot_eq_rSucc_add_rPrec : rDot R (A := A) = rSucc R + rPrec R := by
  ext x y; exact AntiDendriformRing.dot_def y x

/-- Regular representation identity `(R1)`: `L_≻(x) ∘ L_≻(y) = -L_≻(x · y)`. -/
theorem lSucc_comp_lSucc (x y : A) :
    (lSucc R x).comp (lSucc R y) = -lSucc R (AntiDendriformRing.dot x y) := by
  ext z; exact AntiDendriformRing.succ_succ_eq_neg_succ_dot x y z

/-- Regular representation identity `(R1)`: `L_≺(x) ∘ L_·(y) = L_≻(x · y)`. -/
theorem lPrec_comp_lDot (x y : A) :
    (lPrec R x).comp (lDot R y) = lSucc R (AntiDendriformRing.dot x y) := by
  ext z; simp [AntiDendriformRing.prec_dot, AntiDendriformRing.succ_dot]

/-- Regular representation identity `(R2)`: `R_≻(x ≻ y) = -R_≻(y) ∘ R_·(x)`. -/
theorem rSucc_succ (x y : A) :
    rSucc R (AntiDendriformRing.succ x y) = -(rSucc R y).comp (rDot R x) := by
  ext z; simp [AntiDendriformRing.succ_dot]

/-- Regular representation identity `(R2)`: `R_≺(y) ∘ R_≺(x) = -R_≺(x · y)`. -/
theorem rPrec_comp_rPrec (x y : A) :
    (rPrec R y).comp (rPrec R x) = -rPrec R (AntiDendriformRing.dot x y) := by
  ext z; simp [AntiDendriformRing.prec_prec_eq_neg_prec_dot]

/-- Regular representation identity `(R3)`: `L_≻(x) ∘ R_≻(y) = -R_≻(y) ∘ L_·(x)`. -/
theorem lSucc_comp_rSucc (x y : A) :
    (lSucc R x).comp (rSucc R y) = -(rSucc R y).comp (lDot R x) := by
  ext z; simp [AntiDendriformRing.succ_succ_eq_neg_succ_dot]

/-- Regular representation identity `(R3)`: `L_≺(x) ∘ R_·(y) = -R_≺(y) ∘ L_≺(x)`. -/
theorem lPrec_comp_rDot (x y : A) :
    (lPrec R x).comp (rDot R y) = -(rPrec R y).comp (lPrec R x) := by
  ext z; simp [AntiDendriformRing.prec_dot_eq_neg_prec_prec]

/-- Regular representation identity `(R4)`: `L_≺(x ≻ y) = L_≻(x) ∘ L_≺(y)`. -/
theorem lPrec_succ (x y : A) :
    lPrec R (AntiDendriformRing.succ x y) = (lSucc R x).comp (lPrec R y) := by
  ext z; exact AntiDendriformRing.succ_prec x y z

/-- Regular representation identity `(R5)`: `R_≺(y) ∘ R_≻(x) = R_≻(x ≺ y)`. -/
theorem rPrec_comp_rSucc (x y : A) :
    (rPrec R y).comp (rSucc R x) = rSucc R (AntiDendriformRing.prec x y) := by
  ext z; exact AntiDendriformRing.succ_prec z x y

/-- Regular representation identity `(R6)`: `R_≺(y) ∘ L_≻(x) = L_≻(x) ∘ R_≺(y)`. -/
theorem rPrec_comp_lSucc (x y : A) :
    (rPrec R y).comp (lSucc R x) = (lSucc R x).comp (rPrec R y) := by
  ext z; exact AntiDendriformRing.succ_prec x z y

/-- Total multiplication operators commute: `R_·(y) ∘ L_·(x) = L_·(x) ∘ R_·(y)`. -/
theorem rDot_comp_lDot (x y : A) :
    (rDot R y).comp (lDot R x) = (lDot R x).comp (rDot R y) := by
  ext z; exact AntiDendriformRing.dot_assoc x z y

/-- Left total multiplication is multiplicative: `L_·(x · y) = L_·(x) ∘ L_·(y)`. -/
theorem lDot_dot (x y : A) :
    lDot R (AntiDendriformRing.dot x y) = (lDot R x).comp (lDot R y) := by
  ext z; exact AntiDendriformRing.dot_assoc x y z

/-- Right total multiplication is anti-multiplicative: `R_·(x · y) = R_·(y) ∘ R_·(x)`. -/
theorem rDot_dot (x y : A) :
    rDot R (AntiDendriformRing.dot x y) = (rDot R y).comp (rDot R x) := by
  ext z; exact (AntiDendriformRing.dot_assoc z x y).symm

end Operators
end AntiDendriformModule

/-- Type synonym equipping an anti-dendriform ring or algebra `A` with its associative total
product `x * y = x ≻ y + x ≺ y`. -/
def AntiDendriformTotal (A : Type*) : Type _ := A

namespace AntiDendriformTotal

/-- Canonical equivalence between `A` and `AntiDendriformTotal A`. -/
def ofTotal {A : Type*} : A ≃ AntiDendriformTotal A := Equiv.refl A

section Ring
variable {A : Type*} [AntiDendriformRing A]

/-- Additive group structure on `AntiDendriformTotal A` inherited from `A`. -/
instance instAddCommGroup : AddCommGroup (AntiDendriformTotal A) :=
  inferInstanceAs (AddCommGroup A)

/-- Total anti-dendriform product `x * y = x ≻ y + x ≺ y`. -/
instance instMul : Mul (AntiDendriformTotal A) where
  mul x y := ofTotal (AntiDendriformRing.dot (ofTotal.symm x) (ofTotal.symm y))

/-- The equivalence `ofTotal.symm` sends `0` to `0`. -/
@[simp, grind =] theorem symm_zero : ofTotal.symm (0 : AntiDendriformTotal A) = 0 := rfl

/-- The equivalence `ofTotal.symm` preserves addition. -/
@[simp, grind =] theorem symm_add (x y : AntiDendriformTotal A) :
    ofTotal.symm (x + y) = ofTotal.symm x + ofTotal.symm y := rfl

/-- The equivalence `ofTotal.symm` preserves negation. -/
@[simp, grind =] theorem symm_neg (x : AntiDendriformTotal A) :
    ofTotal.symm (-x) = -ofTotal.symm x := rfl

/-- The equivalence `ofTotal.symm` preserves subtraction. -/
@[simp, grind =] theorem symm_sub (x y : AntiDendriformTotal A) :
    ofTotal.symm (x - y) = ofTotal.symm x - ofTotal.symm y := rfl

/-- Formula for the total anti-dendriform product under `ofTotal.symm`. -/
@[simp, grind =] theorem symm_mul (x y : AntiDendriformTotal A) :
    ofTotal.symm (x * y) = AntiDendriformRing.dot (ofTotal.symm x) (ofTotal.symm y) := rfl

/-- `ofTotal` sends `AntiDendriformRing.dot x y` to multiplication in `AntiDendriformTotal A`. -/
@[simp, grind =] theorem ofTotal_dot (x y : A) :
    ofTotal (AntiDendriformRing.dot x y) = ofTotal x * ofTotal y := rfl

/-- The total product `x · y = x ≻ y + x ≺ y` equips `AntiDendriformTotal A` with a
`NonUnitalRing` structure. -/
instance instNonUnitalRing : NonUnitalRing (AntiDendriformTotal A) where
  left_distrib x y z := ofTotal.symm.injective <| by simp
  right_distrib x y z := ofTotal.symm.injective <| by simp
  zero_mul x := ofTotal.symm.injective <| by simp
  mul_zero x := ofTotal.symm.injective <| by simp
  mul_assoc x y z := ofTotal.symm.injective <| by
    simp only [symm_mul, AntiDendriformRing.dot_assoc]

variable {R : Type*} [CommRing R] [AntiDendriformModule R A]

/-- `R`-module structure on `AntiDendriformTotal A` inherited from `A`. -/
instance instModule : Module R (AntiDendriformTotal A) := inferInstanceAs (Module R A)

/-- The equivalence `ofTotal.symm` preserves scalar multiplication. -/
@[simp, grind =] theorem symm_smul (r : R) (x : AntiDendriformTotal A) :
    ofTotal.symm (r • x) = r • ofTotal.symm x := rfl

/-- Left scalar-multiplication compatibility for `AntiDendriformTotal A`. -/
instance instIsScalarTower : IsScalarTower R (AntiDendriformTotal A) (AntiDendriformTotal A) :=
  ⟨fun r x y ↦ ofTotal.symm.injective <| by simp⟩

/-- Right scalar-multiplication compatibility for `AntiDendriformTotal A`. -/
instance instSMulCommClass : SMulCommClass R (AntiDendriformTotal A) (AntiDendriformTotal A) :=
  ⟨fun r x y ↦ ofTotal.symm.injective <| by simp⟩

end Ring
end AntiDendriformTotal

/-! ### Anti-Zinbiel rings -/

section AntiZinbiel

/-- An anti-dendriform ring `A` is *anti-Zinbiel* if `x ≻ y = y ≺ x` for all `x, y : A`. -/
def IsAntiZinbiel (A : Type*) [AntiDendriformRing A] : Prop :=
  ∀ x y : A, AntiDendriformRing.succ x y = AntiDendriformRing.prec y x

/-- Definitional formula for `IsAntiZinbiel`. -/
theorem isAntiZinbiel_def (A : Type*) [AntiDendriformRing A] :
    IsAntiZinbiel A =
      (∀ x y : A, AntiDendriformRing.succ x y = AntiDendriformRing.prec y x) := rfl

/-- Characterization of `IsAntiZinbiel`. -/
@[simp, grind =] theorem isAntiZinbiel_iff (A : Type*) [AntiDendriformRing A] :
    IsAntiZinbiel A ↔ ∀ x y : A, AntiDendriformRing.succ x y = AntiDendriformRing.prec y x :=
  Iff.rfl

/-- In an anti-Zinbiel ring, the total product `dot` is commutative. -/
theorem dot_comm_of_isAntiZinbiel {A : Type*} [AntiDendriformRing A]
    (h : IsAntiZinbiel A) (x y : A) :
    AntiDendriformRing.dot x y = AntiDendriformRing.dot y x := by
  simp only [AntiDendriformRing.dot_def, h x y, h y x, add_comm]

/-- In an anti-Zinbiel ring, `x ≻ (z ≻ y) = z ≻ (x ≻ y)` for all `x, y, z`. -/
theorem succ_succ_comm_of_isAntiZinbiel {A : Type*} [AntiDendriformRing A]
    (h : IsAntiZinbiel A) (x y z : A) :
    AntiDendriformRing.succ x (AntiDendriformRing.succ z y) =
      AntiDendriformRing.succ z (AntiDendriformRing.succ x y) := by
  rw [h z y, ← AntiDendriformRing.succ_prec, ← h z (AntiDendriformRing.succ x y)]

end AntiZinbiel

/-! ### Homomorphisms, equivalences, and automorphism groups -/

namespace LinearMap
variable {R A B C : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]
  [AntiDendriformRing B] [AntiDendriformModule R B]
  [AntiDendriformRing C] [AntiDendriformModule R C]

/-- An `R`-linear map `f : A →ₗ[R] B` between anti-dendriform algebras is an anti-dendriform
homomorphism if it preserves both `succ` and `prec`. -/
def IsAntiDendriformHom (f : A →ₗ[R] B) : Prop :=
  (∀ x y : A, f (AntiDendriformRing.succ x y) = AntiDendriformRing.succ (f x) (f y)) ∧
  (∀ x y : A, f (AntiDendriformRing.prec x y) = AntiDendriformRing.prec (f x) (f y))

/-- Definitional formula for `LinearMap.IsAntiDendriformHom`. -/
theorem isAntiDendriformHom_def (f : A →ₗ[R] B) :
    f.IsAntiDendriformHom =
      ((∀ x y : A, f (AntiDendriformRing.succ x y) = AntiDendriformRing.succ (f x) (f y)) ∧
      (∀ x y : A, f (AntiDendriformRing.prec x y) = AntiDendriformRing.prec (f x) (f y))) := rfl

/-- Characterization of `LinearMap.IsAntiDendriformHom`. -/
@[simp, grind =] theorem isAntiDendriformHom_iff (f : A →ₗ[R] B) :
    f.IsAntiDendriformHom ↔
      (∀ x y : A, f (AntiDendriformRing.succ x y) = AntiDendriformRing.succ (f x) (f y)) ∧
      (∀ x y : A, f (AntiDendriformRing.prec x y) = AntiDendriformRing.prec (f x) (f y)) :=
  Iff.rfl

/-- An anti-dendriform homomorphism preserves `succ`. -/
theorem IsAntiDendriformHom.map_succ {f : A →ₗ[R] B} (hf : f.IsAntiDendriformHom) (x y : A) :
    f (AntiDendriformRing.succ x y) = AntiDendriformRing.succ (f x) (f y) :=
  hf.1 x y

/-- An anti-dendriform homomorphism preserves `prec`. -/
theorem IsAntiDendriformHom.map_prec {f : A →ₗ[R] B} (hf : f.IsAntiDendriformHom) (x y : A) :
    f (AntiDendriformRing.prec x y) = AntiDendriformRing.prec (f x) (f y) :=
  hf.2 x y

/-- An anti-dendriform homomorphism preserves the total product `dot`. -/
theorem IsAntiDendriformHom.map_dot {f : A →ₗ[R] B} (hf : f.IsAntiDendriformHom) (x y : A) :
    f (AntiDendriformRing.dot x y) = AntiDendriformRing.dot (f x) (f y) := by
  simp only [AntiDendriformRing.dot_def, map_add, hf.1, hf.2]

/-- The identity linear map is an anti-dendriform homomorphism. -/
theorem isAntiDendriformHom_id : (LinearMap.id : A →ₗ[R] A).IsAntiDendriformHom :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The composition of two anti-dendriform homomorphisms is an anti-dendriform homomorphism. -/
theorem IsAntiDendriformHom.comp {g : B →ₗ[R] C} {f : A →ₗ[R] B}
    (hg : g.IsAntiDendriformHom) (hf : f.IsAntiDendriformHom) :
    (g.comp f).IsAntiDendriformHom :=
  ⟨fun x y ↦ by simp [hf.1, hg.1], fun x y ↦ by simp [hf.2, hg.2]⟩

end LinearMap

namespace LinearEquiv
variable {R A B C : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]
  [AntiDendriformRing B] [AntiDendriformModule R B]
  [AntiDendriformRing C] [AntiDendriformModule R C]

/-- A linear equivalence `e : A ≃ₗ[R] B` is an anti-dendriform algebra isomorphism if its
underlying linear map is an anti-dendriform homomorphism. -/
def IsAntiDendriformEquiv (e : A ≃ₗ[R] B) : Prop :=
  e.toLinearMap.IsAntiDendriformHom

/-- Definitional formula for `LinearEquiv.IsAntiDendriformEquiv`. -/
theorem isAntiDendriformEquiv_def (e : A ≃ₗ[R] B) :
    e.IsAntiDendriformEquiv = e.toLinearMap.IsAntiDendriformHom := rfl

/-- Characterization of `LinearEquiv.IsAntiDendriformEquiv`. -/
@[simp, grind =] theorem isAntiDendriformEquiv_iff (e : A ≃ₗ[R] B) :
    e.IsAntiDendriformEquiv ↔
      (∀ x y : A, e (AntiDendriformRing.succ x y) = AntiDendriformRing.succ (e x) (e y)) ∧
      (∀ x y : A, e (AntiDendriformRing.prec x y) = AntiDendriformRing.prec (e x) (e y)) :=
  Iff.rfl

/-- An anti-dendriform isomorphism preserves `succ`. -/
theorem IsAntiDendriformEquiv.map_succ {e : A ≃ₗ[R] B} (he : e.IsAntiDendriformEquiv) (x y : A) :
    e (AntiDendriformRing.succ x y) = AntiDendriformRing.succ (e x) (e y) :=
  he.1 x y

/-- An anti-dendriform isomorphism preserves `prec`. -/
theorem IsAntiDendriformEquiv.map_prec {e : A ≃ₗ[R] B} (he : e.IsAntiDendriformEquiv) (x y : A) :
    e (AntiDendriformRing.prec x y) = AntiDendriformRing.prec (e x) (e y) :=
  he.2 x y

/-- An anti-dendriform isomorphism preserves the total product `dot`. -/
theorem IsAntiDendriformEquiv.map_dot {e : A ≃ₗ[R] B} (he : e.IsAntiDendriformEquiv) (x y : A) :
    e (AntiDendriformRing.dot x y) = AntiDendriformRing.dot (e x) (e y) :=
  LinearMap.IsAntiDendriformHom.map_dot he x y

/-- The identity linear equivalence is an anti-dendriform isomorphism. -/
theorem isAntiDendriformEquiv_refl : (LinearEquiv.refl R A).IsAntiDendriformEquiv :=
  LinearMap.isAntiDendriformHom_id

/-- The inverse of an anti-dendriform isomorphism is an anti-dendriform isomorphism. -/
theorem IsAntiDendriformEquiv.symm {e : A ≃ₗ[R] B} (he : e.IsAntiDendriformEquiv) :
    e.symm.IsAntiDendriformEquiv := by
  refine ⟨fun x y ↦ e.injective ?_, fun x y ↦ e.injective ?_⟩
  · simpa using (he.map_succ (e.symm x) (e.symm y)).symm
  · simpa using (he.map_prec (e.symm x) (e.symm y)).symm

/-- The composition of two anti-dendriform isomorphisms is an anti-dendriform isomorphism. -/
theorem IsAntiDendriformEquiv.trans {e₁ : A ≃ₗ[R] B} {e₂ : B ≃ₗ[R] C}
    (he₁ : e₁.IsAntiDendriformEquiv) (he₂ : e₂.IsAntiDendriformEquiv) :
    (e₁.trans e₂).IsAntiDendriformEquiv :=
  he₂.comp he₁

end LinearEquiv

namespace AntiDendriform

/-- The automorphism group of an anti-dendriform `R`-algebra `A`, realized as a subgroup of
`A ≃ₗ[R] A`. -/
def Aut (R A : Type*) [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A] :
    Subgroup (A ≃ₗ[R] A) where
  carrier := {e | e.IsAntiDendriformEquiv}
  mul_mem' he₁ he₂ := he₂.trans he₁
  one_mem' := LinearEquiv.isAntiDendriformEquiv_refl
  inv_mem' he := he.symm

/-- Definitional carrier formula for `AntiDendriform.Aut`. -/
theorem Aut_def (R A : Type*) [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A] :
    (Aut R A : Set (A ≃ₗ[R] A)) = {e | e.IsAntiDendriformEquiv} := rfl

/-- Membership criterion for `AntiDendriform.Aut`. -/
@[simp, grind =] theorem mem_Aut_iff {R A : Type*} [CommRing R] [AntiDendriformRing A]
    [AntiDendriformModule R A] {e : A ≃ₗ[R] A} :
    e ∈ Aut R A ↔ e.IsAntiDendriformEquiv :=
  Iff.rfl

end AntiDendriform

/-! ### Subalgebras and ideals -/

namespace Submodule
section Subalgebra
variable {R A : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]

/-- An `R`-submodule `S` of an anti-dendriform algebra `A` is an anti-dendriform subalgebra if it
is closed under both `succ` and `prec`. -/
def IsAntiDendriformSubalgebra (S : Submodule R A) : Prop :=
  (∀ ⦃x y : A⦄, x ∈ S → y ∈ S → AntiDendriformRing.succ x y ∈ S) ∧
  (∀ ⦃x y : A⦄, x ∈ S → y ∈ S → AntiDendriformRing.prec x y ∈ S)

/-- Definitional formula for `Submodule.IsAntiDendriformSubalgebra`. -/
theorem isAntiDendriformSubalgebra_def (S : Submodule R A) :
    S.IsAntiDendriformSubalgebra =
      ((∀ ⦃x y : A⦄, x ∈ S → y ∈ S → AntiDendriformRing.succ x y ∈ S) ∧
      (∀ ⦃x y : A⦄, x ∈ S → y ∈ S → AntiDendriformRing.prec x y ∈ S)) := rfl

/-- Characterization of `Submodule.IsAntiDendriformSubalgebra`. -/
@[simp, grind =] theorem isAntiDendriformSubalgebra_iff (S : Submodule R A) :
    S.IsAntiDendriformSubalgebra ↔
      (∀ ⦃x y : A⦄, x ∈ S → y ∈ S → AntiDendriformRing.succ x y ∈ S) ∧
      (∀ ⦃x y : A⦄, x ∈ S → y ∈ S → AntiDendriformRing.prec x y ∈ S) :=
  Iff.rfl

/-- An anti-dendriform subalgebra is closed under `succ`. -/
theorem IsAntiDendriformSubalgebra.succ_mem {S : Submodule R A}
    (hS : S.IsAntiDendriformSubalgebra) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    AntiDendriformRing.succ x y ∈ S :=
  hS.1 hx hy

/-- An anti-dendriform subalgebra is closed under `prec`. -/
theorem IsAntiDendriformSubalgebra.prec_mem {S : Submodule R A}
    (hS : S.IsAntiDendriformSubalgebra) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    AntiDendriformRing.prec x y ∈ S :=
  hS.2 hx hy

/-- An anti-dendriform subalgebra is closed under the total product `dot`. -/
theorem IsAntiDendriformSubalgebra.dot_mem {S : Submodule R A}
    (hS : S.IsAntiDendriformSubalgebra) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    AntiDendriformRing.dot x y ∈ S :=
  AntiDendriformRing.dot_def x y ▸ S.add_mem (hS.1 hx hy) (hS.2 hx hy)

/-- The zero submodule `⊥` is an anti-dendriform subalgebra. -/
theorem isAntiDendriformSubalgebra_bot : (⊥ : Submodule R A).IsAntiDendriformSubalgebra :=
  ⟨fun _ _ hx _ ↦ by
     rw [(Submodule.mem_bot R).mp hx, AntiDendriformRing.zero_succ]; exact zero_mem _,
   fun _ _ hx _ ↦ by
     rw [(Submodule.mem_bot R).mp hx, AntiDendriformRing.zero_prec]; exact zero_mem _⟩

/-- The full submodule `⊤` is an anti-dendriform subalgebra. -/
theorem isAntiDendriformSubalgebra_top : (⊤ : Submodule R A).IsAntiDendriformSubalgebra :=
  ⟨fun _ _ _ _ ↦ mem_top, fun _ _ _ _ ↦ mem_top⟩

/-- The intersection of two anti-dendriform subalgebras is an anti-dendriform subalgebra. -/
theorem IsAntiDendriformSubalgebra.inf {S₁ S₂ : Submodule R A}
    (h₁ : S₁.IsAntiDendriformSubalgebra) (h₂ : S₂.IsAntiDendriformSubalgebra) :
    (S₁ ⊓ S₂).IsAntiDendriformSubalgebra :=
  ⟨fun _ _ hx hy ↦ ⟨h₁.1 hx.1 hy.1, h₂.1 hx.2 hy.2⟩,
   fun _ _ hx hy ↦ ⟨h₁.2 hx.1 hy.1, h₂.2 hx.2 hy.2⟩⟩

/-- Induced `AntiDendriformRing` structure on an anti-dendriform subalgebra `S`. -/
@[implicit_reducible]
def IsAntiDendriformSubalgebra.toAntiDendriformRing {S : Submodule R A}
    (hS : S.IsAntiDendriformSubalgebra) : AntiDendriformRing S where
  prec x y := ⟨AntiDendriformRing.prec x.1 y.1, hS.2 x.2 y.2⟩
  succ x y := ⟨AntiDendriformRing.succ x.1 y.1, hS.1 x.2 y.2⟩
  add_prec x y z := Subtype.ext (AntiDendriformRing.add_prec x.1 y.1 z.1)
  prec_add x y z := Subtype.ext (AntiDendriformRing.prec_add x.1 y.1 z.1)
  add_succ x y z := Subtype.ext (AntiDendriformRing.add_succ x.1 y.1 z.1)
  succ_add x y z := Subtype.ext (AntiDendriformRing.succ_add x.1 y.1 z.1)
  succ_succ x y z := Subtype.ext (AntiDendriformRing.succ_succ x.1 y.1 z.1)
  succ_eq_neg_prec_dot x y z := Subtype.ext (AntiDendriformRing.succ_eq_neg_prec_dot x.1 y.1 z.1)
  prec_prec x y z := Subtype.ext (AntiDendriformRing.prec_prec x.1 y.1 z.1)
  succ_prec x y z := Subtype.ext (AntiDendriformRing.succ_prec x.1 y.1 z.1)

/-- Coercion of `prec` on an anti-dendriform subalgebra `S`. -/
@[simp] theorem IsAntiDendriformSubalgebra.coe_prec {S : Submodule R A}
    (hS : S.IsAntiDendriformSubalgebra) (x y : S) :
    (@AntiDendriformRing.prec S hS.toAntiDendriformRing x y : A) =
      AntiDendriformRing.prec (x : A) (y : A) := rfl

/-- Coercion of `succ` on an anti-dendriform subalgebra `S`. -/
@[simp] theorem IsAntiDendriformSubalgebra.coe_succ {S : Submodule R A}
    (hS : S.IsAntiDendriformSubalgebra) (x y : S) :
    (@AntiDendriformRing.succ S hS.toAntiDendriformRing x y : A) =
      AntiDendriformRing.succ (x : A) (y : A) := rfl

/-- Coercion of `dot` on an anti-dendriform subalgebra `S`. -/
@[simp] theorem IsAntiDendriformSubalgebra.coe_dot {S : Submodule R A}
    (hS : S.IsAntiDendriformSubalgebra) (x y : S) :
    (@AntiDendriformRing.dot S hS.toAntiDendriformRing x y : A) =
      AntiDendriformRing.dot (x : A) (y : A) := rfl

/-- Induced `AntiDendriformModule` structure on an anti-dendriform subalgebra `S`. -/
@[implicit_reducible]
def IsAntiDendriformSubalgebra.toAntiDendriformModule {S : Submodule R A}
    (hS : S.IsAntiDendriformSubalgebra) :
    @AntiDendriformModule R S _ hS.toAntiDendriformRing :=
  let _ := hS.toAntiDendriformRing
  { smul_prec := fun r x y ↦ Subtype.ext (AntiDendriformModule.smul_prec r x.1 y.1)
    prec_smul := fun r x y ↦ Subtype.ext (AntiDendriformModule.prec_smul r x.1 y.1)
    smul_succ := fun r x y ↦ Subtype.ext (AntiDendriformModule.smul_succ r x.1 y.1)
    succ_smul := fun r x y ↦ Subtype.ext (AntiDendriformModule.succ_smul r x.1 y.1) }

end Subalgebra

section Ideal
variable {R A : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]

/-- An `R`-submodule `I` of an anti-dendriform algebra `A` is a two-sided anti-dendriform ideal
if it absorbs `succ` and `prec` multiplication from both the left and the right. -/
def IsAntiDendriformIdeal (I : Submodule R A) : Prop :=
  (∀ ⦃a x : A⦄, a ∈ I → AntiDendriformRing.succ a x ∈ I) ∧
  (∀ ⦃x a : A⦄, a ∈ I → AntiDendriformRing.succ x a ∈ I) ∧
  (∀ ⦃a x : A⦄, a ∈ I → AntiDendriformRing.prec a x ∈ I) ∧
  (∀ ⦃x a : A⦄, a ∈ I → AntiDendriformRing.prec x a ∈ I)

/-- Definitional formula for `Submodule.IsAntiDendriformIdeal`. -/
theorem isAntiDendriformIdeal_def (I : Submodule R A) :
    I.IsAntiDendriformIdeal =
      ((∀ ⦃a x : A⦄, a ∈ I → AntiDendriformRing.succ a x ∈ I) ∧
      (∀ ⦃x a : A⦄, a ∈ I → AntiDendriformRing.succ x a ∈ I) ∧
      (∀ ⦃a x : A⦄, a ∈ I → AntiDendriformRing.prec a x ∈ I) ∧
      (∀ ⦃x a : A⦄, a ∈ I → AntiDendriformRing.prec x a ∈ I)) := rfl

/-- Characterization of `Submodule.IsAntiDendriformIdeal`. -/
@[simp, grind =] theorem isAntiDendriformIdeal_iff (I : Submodule R A) :
    I.IsAntiDendriformIdeal ↔
      (∀ ⦃a x : A⦄, a ∈ I → AntiDendriformRing.succ a x ∈ I) ∧
      (∀ ⦃x a : A⦄, a ∈ I → AntiDendriformRing.succ x a ∈ I) ∧
      (∀ ⦃a x : A⦄, a ∈ I → AntiDendriformRing.prec a x ∈ I) ∧
      (∀ ⦃x a : A⦄, a ∈ I → AntiDendriformRing.prec x a ∈ I) :=
  Iff.rfl

/-- An anti-dendriform ideal is closed under right `succ` multiplication by arbitrary elements. -/
theorem IsAntiDendriformIdeal.succ_mem_left {I : Submodule R A} (hI : I.IsAntiDendriformIdeal)
    {a x : A} (ha : a ∈ I) : AntiDendriformRing.succ a x ∈ I :=
  hI.1 ha

/-- An anti-dendriform ideal is closed under left `succ` multiplication by arbitrary elements. -/
theorem IsAntiDendriformIdeal.succ_mem_right {I : Submodule R A} (hI : I.IsAntiDendriformIdeal)
    {x a : A} (ha : a ∈ I) : AntiDendriformRing.succ x a ∈ I :=
  hI.2.1 ha

/-- An anti-dendriform ideal is closed under right `prec` multiplication by arbitrary elements. -/
theorem IsAntiDendriformIdeal.prec_mem_left {I : Submodule R A} (hI : I.IsAntiDendriformIdeal)
    {a x : A} (ha : a ∈ I) : AntiDendriformRing.prec a x ∈ I :=
  hI.2.2.1 ha

/-- An anti-dendriform ideal is closed under left `prec` multiplication by arbitrary elements. -/
theorem IsAntiDendriformIdeal.prec_mem_right {I : Submodule R A} (hI : I.IsAntiDendriformIdeal)
    {x a : A} (ha : a ∈ I) : AntiDendriformRing.prec x a ∈ I :=
  hI.2.2.2 ha

/-- An anti-dendriform ideal is closed under right `dot` multiplication by arbitrary elements. -/
theorem IsAntiDendriformIdeal.dot_mem_left {I : Submodule R A} (hI : I.IsAntiDendriformIdeal)
    {a x : A} (ha : a ∈ I) : AntiDendriformRing.dot a x ∈ I :=
  AntiDendriformRing.dot_def a x ▸ I.add_mem (hI.succ_mem_left ha) (hI.prec_mem_left ha)

/-- An anti-dendriform ideal is closed under left `dot` multiplication by arbitrary elements. -/
theorem IsAntiDendriformIdeal.dot_mem_right {I : Submodule R A} (hI : I.IsAntiDendriformIdeal)
    {x a : A} (ha : a ∈ I) : AntiDendriformRing.dot x a ∈ I :=
  AntiDendriformRing.dot_def x a ▸ I.add_mem (hI.succ_mem_right ha) (hI.prec_mem_right ha)

/-- Every anti-dendriform ideal is an anti-dendriform subalgebra. -/
theorem IsAntiDendriformIdeal.isAntiDendriformSubalgebra {I : Submodule R A}
    (hI : I.IsAntiDendriformIdeal) : I.IsAntiDendriformSubalgebra :=
  ⟨fun _ _ hx _ ↦ hI.succ_mem_left hx, fun _ _ hx _ ↦ hI.prec_mem_left hx⟩

/-- The zero submodule `⊥` is an anti-dendriform ideal. -/
theorem isAntiDendriformIdeal_bot : (⊥ : Submodule R A).IsAntiDendriformIdeal :=
  ⟨fun _ _ ha ↦ by rw [(Submodule.mem_bot R).mp ha, AntiDendriformRing.zero_succ]; exact zero_mem _,
   fun _ _ ha ↦ by rw [(Submodule.mem_bot R).mp ha, AntiDendriformRing.succ_zero]; exact zero_mem _,
   fun _ _ ha ↦ by rw [(Submodule.mem_bot R).mp ha, AntiDendriformRing.zero_prec]; exact zero_mem _,
   fun _ _ ha ↦ by rw [(Submodule.mem_bot R).mp ha, AntiDendriformRing.prec_zero]; exact zero_mem _⟩

/-- The full submodule `⊤` is an anti-dendriform ideal. -/
theorem isAntiDendriformIdeal_top : (⊤ : Submodule R A).IsAntiDendriformIdeal :=
  ⟨fun _ _ _ ↦ mem_top, fun _ _ _ ↦ mem_top, fun _ _ _ ↦ mem_top, fun _ _ _ ↦ mem_top⟩

/-- The intersection of two anti-dendriform ideals is an anti-dendriform ideal. -/
theorem IsAntiDendriformIdeal.inf {I₁ I₂ : Submodule R A}
    (h₁ : I₁.IsAntiDendriformIdeal) (h₂ : I₂.IsAntiDendriformIdeal) :
    (I₁ ⊓ I₂).IsAntiDendriformIdeal :=
  ⟨fun _ _ ha ↦ ⟨h₁.1 ha.1, h₂.1 ha.2⟩,
   fun _ _ ha ↦ ⟨h₁.2.1 ha.1, h₂.2.1 ha.2⟩,
   fun _ _ ha ↦ ⟨h₁.2.2.1 ha.1, h₂.2.2.1 ha.2⟩,
   fun _ _ ha ↦ ⟨h₁.2.2.2 ha.1, h₂.2.2.2 ha.2⟩⟩

/-- Well-defined `succ` operation induced on the quotient `A ⧸ I` by a two-sided anti-dendriform
ideal `I`. -/
def IsAntiDendriformIdeal.quotSucc {I : Submodule R A} (hI : I.IsAntiDendriformIdeal)
    (u v : A ⧸ I) : A ⧸ I :=
  @Quotient.liftOn₂ A A (A ⧸ I) I.quotientRel I.quotientRel u v
    (fun x y ↦ Submodule.Quotient.mk (AntiDendriformRing.succ x y))
    (fun x₁ y₁ x₂ y₂ hx hy ↦ by
      have hx' : x₁ - x₂ ∈ I := I.quotientRel_def.mp hx
      have hy' : y₁ - y₂ ∈ I := I.quotientRel_def.mp hy
      change (Submodule.Quotient.mk (AntiDendriformRing.succ x₁ y₁) : A ⧸ I) =
        Submodule.Quotient.mk (AntiDendriformRing.succ x₂ y₂)
      rw [Submodule.Quotient.eq]
      have hsub : AntiDendriformRing.succ x₁ y₁ - AntiDendriformRing.succ x₂ y₂ =
          AntiDendriformRing.succ (x₁ - x₂) y₁ + AntiDendriformRing.succ x₂ (y₁ - y₂) := by
        simp [AntiDendriformRing.sub_succ, AntiDendriformRing.succ_sub]
      rw [hsub]
      exact I.add_mem (hI.succ_mem_left hx') (hI.succ_mem_right hy'))

/-- Well-defined `prec` operation induced on the quotient `A ⧸ I` by a two-sided anti-dendriform
ideal `I`. -/
def IsAntiDendriformIdeal.quotPrec {I : Submodule R A} (hI : I.IsAntiDendriformIdeal)
    (u v : A ⧸ I) : A ⧸ I :=
  @Quotient.liftOn₂ A A (A ⧸ I) I.quotientRel I.quotientRel u v
    (fun x y ↦ Submodule.Quotient.mk (AntiDendriformRing.prec x y))
    (fun x₁ y₁ x₂ y₂ hx hy ↦ by
      have hx' : x₁ - x₂ ∈ I := I.quotientRel_def.mp hx
      have hy' : y₁ - y₂ ∈ I := I.quotientRel_def.mp hy
      change (Submodule.Quotient.mk (AntiDendriformRing.prec x₁ y₁) : A ⧸ I) =
        Submodule.Quotient.mk (AntiDendriformRing.prec x₂ y₂)
      rw [Submodule.Quotient.eq]
      have hsub : AntiDendriformRing.prec x₁ y₁ - AntiDendriformRing.prec x₂ y₂ =
          AntiDendriformRing.prec (x₁ - x₂) y₁ + AntiDendriformRing.prec x₂ (y₁ - y₂) := by
        simp [AntiDendriformRing.sub_prec, AntiDendriformRing.prec_sub]
      rw [hsub]
      exact I.add_mem (hI.prec_mem_left hx') (hI.prec_mem_right hy'))

/-- Action of `IsAntiDendriformIdeal.quotSucc` on quotient classes. -/
@[simp]
theorem IsAntiDendriformIdeal.quotSucc_mk {I : Submodule R A} (hI : I.IsAntiDendriformIdeal)
    (x y : A) :
    hI.quotSucc (Quotient.mk x) (Quotient.mk y) = Quotient.mk (AntiDendriformRing.succ x y) := rfl

/-- Action of `IsAntiDendriformIdeal.quotPrec` on quotient classes. -/
@[simp]
theorem IsAntiDendriformIdeal.quotPrec_mk {I : Submodule R A} (hI : I.IsAntiDendriformIdeal)
    (x y : A) :
    hI.quotPrec (Quotient.mk x) (Quotient.mk y) = Quotient.mk (AntiDendriformRing.prec x y) := rfl

/-- Two-variable induction on quotient classes in `A ⧸ I`. -/
theorem quotient_ind2 {I : Submodule R A} {P : (A ⧸ I) → (A ⧸ I) → Prop}
    (h : ∀ x y : A, P (Quotient.mk x) (Quotient.mk y)) (u v : A ⧸ I) : P u v := by
  rcases Quotient.mk_surjective (p := I) u with ⟨x, rfl⟩
  rcases Quotient.mk_surjective (p := I) v with ⟨y, rfl⟩
  exact h x y

/-- Three-variable induction on quotient classes in `A ⧸ I`. -/
theorem quotient_ind3 {I : Submodule R A} {P : (A ⧸ I) → (A ⧸ I) → (A ⧸ I) → Prop}
    (h : ∀ x y z : A, P (Quotient.mk x) (Quotient.mk y) (Quotient.mk z))
    (u v w : A ⧸ I) : P u v w := by
  rcases Quotient.mk_surjective (p := I) u with ⟨x, rfl⟩
  rcases Quotient.mk_surjective (p := I) v with ⟨y, rfl⟩
  rcases Quotient.mk_surjective (p := I) w with ⟨z, rfl⟩
  exact h x y z

/-- Quotient anti-dendriform ring structure on `A ⧸ I` for a two-sided anti-dendriform
ideal `I`. -/
@[instance_reducible]
def IsAntiDendriformIdeal.quotientAntiDendriformRing {I : Submodule R A}
    (hI : I.IsAntiDendriformIdeal) : AntiDendriformRing (A ⧸ I) where
  toAddCommGroup := inferInstanceAs (AddCommGroup (A ⧸ I))
  prec := hI.quotPrec
  succ := hI.quotSucc
  add_prec := quotient_ind3 fun x y z ↦ by
    simp [← Quotient.mk_add, AntiDendriformRing.add_prec]
  prec_add := quotient_ind3 fun x y z ↦ by
    simp [← Quotient.mk_add, AntiDendriformRing.prec_add]
  add_succ := quotient_ind3 fun x y z ↦ by
    simp [← Quotient.mk_add, AntiDendriformRing.add_succ]
  succ_add := quotient_ind3 fun x y z ↦ by
    simp [← Quotient.mk_add, AntiDendriformRing.succ_add]
  succ_succ := quotient_ind3 fun x y z ↦ by
    simp [← Quotient.mk_add, ← Quotient.mk_neg, AntiDendriformRing.succ_succ]
  succ_eq_neg_prec_dot := quotient_ind3 fun x y z ↦ by
    simp [← Quotient.mk_add, ← Quotient.mk_neg, AntiDendriformRing.succ_eq_neg_prec_dot]
  prec_prec := quotient_ind3 fun x y z ↦ by
    simp [AntiDendriformRing.prec_prec]
  succ_prec := quotient_ind3 fun x y z ↦ by
    simp [AntiDendriformRing.succ_prec]

/-- Quotient anti-dendriform ring instance on `A ⧸ I` when `I.IsAntiDendriformIdeal` holds as a
`Fact`. -/
instance instQuotientAntiDendriformRing {I : Submodule R A}
    [hI : Fact I.IsAntiDendriformIdeal] : AntiDendriformRing (A ⧸ I) :=
  IsAntiDendriformIdeal.quotientAntiDendriformRing hI.out

/-- Quotient anti-dendriform `R`-algebra instance on `A ⧸ I` when `I.IsAntiDendriformIdeal` holds
as a `Fact`. -/
instance instQuotientAntiDendriformModule {I : Submodule R A}
    [hI : Fact I.IsAntiDendriformIdeal] : AntiDendriformModule R (A ⧸ I) where
  toModule := inferInstanceAs (Module R (A ⧸ I))
  smul_prec r := quotient_ind2 fun x y ↦ by
    change IsAntiDendriformIdeal.quotPrec hI.out (r • Quotient.mk x) (Quotient.mk y) =
      r • IsAntiDendriformIdeal.quotPrec hI.out (Quotient.mk x) (Quotient.mk y)
    simp [← Quotient.mk_smul, AntiDendriformModule.smul_prec]
  prec_smul r := quotient_ind2 fun x y ↦ by
    change IsAntiDendriformIdeal.quotPrec hI.out (Quotient.mk x) (r • Quotient.mk y) =
      r • IsAntiDendriformIdeal.quotPrec hI.out (Quotient.mk x) (Quotient.mk y)
    simp [← Quotient.mk_smul, AntiDendriformModule.prec_smul]
  smul_succ r := quotient_ind2 fun x y ↦ by
    change IsAntiDendriformIdeal.quotSucc hI.out (r • Quotient.mk x) (Quotient.mk y) =
      r • IsAntiDendriformIdeal.quotSucc hI.out (Quotient.mk x) (Quotient.mk y)
    simp [← Quotient.mk_smul, AntiDendriformModule.smul_succ]
  succ_smul r := quotient_ind2 fun x y ↦ by
    change IsAntiDendriformIdeal.quotSucc hI.out (Quotient.mk x) (r • Quotient.mk y) =
      r • IsAntiDendriformIdeal.quotSucc hI.out (Quotient.mk x) (Quotient.mk y)
    simp [← Quotient.mk_smul, AntiDendriformModule.succ_smul]

/-- Formula for `succ` in the quotient anti-dendriform algebra `A ⧸ I`. -/
@[simp]
theorem quotient_succ_mk {I : Submodule R A} [Fact I.IsAntiDendriformIdeal] (x y : A) :
    AntiDendriformRing.succ (Quotient.mk x : A ⧸ I) (Quotient.mk y) =
      Quotient.mk (AntiDendriformRing.succ x y) := rfl

/-- Formula for `prec` in the quotient anti-dendriform algebra `A ⧸ I`. -/
@[simp]
theorem quotient_prec_mk {I : Submodule R A} [Fact I.IsAntiDendriformIdeal] (x y : A) :
    AntiDendriformRing.prec (Quotient.mk x : A ⧸ I) (Quotient.mk y) =
      Quotient.mk (AntiDendriformRing.prec x y) := rfl

/-- The canonical quotient map `I.mkQ : A →ₗ[R] A ⧸ I` is an anti-dendriform algebra
homomorphism. -/
theorem mkQ_isAntiDendriformHom {I : Submodule R A} [Fact I.IsAntiDendriformIdeal] :
    I.mkQ.IsAntiDendriformHom :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Uniqueness of the quotient anti-dendriform operations making `I.mkQ` a homomorphism. -/
theorem IsAntiDendriformIdeal.quotient_unique {I : Submodule R A} (hI : I.IsAntiDendriformIdeal)
    {succ' prec' : (A ⧸ I) → (A ⧸ I) → (A ⧸ I)}
    (hs : ∀ x y, succ' (I.mkQ x) (I.mkQ y) = I.mkQ (AntiDendriformRing.succ x y))
    (hp : ∀ x y, prec' (I.mkQ x) (I.mkQ y) = I.mkQ (AntiDendriformRing.prec x y)) :
    succ' = hI.quotSucc ∧ prec' = hI.quotPrec :=
  ⟨funext fun u ↦ funext fun v ↦
     quotient_ind2 (P := fun a b ↦ succ' a b = hI.quotSucc a b) (fun x y ↦ hs x y) u v,
   funext fun u ↦ funext fun v ↦
     quotient_ind2 (P := fun a b ↦ prec' a b = hI.quotPrec a b) (fun x y ↦ hp x y) u v⟩

end Ideal
end Submodule

namespace LinearMap
variable {R A B : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]
  [AntiDendriformRing B] [AntiDendriformModule R B]

/-- The range of an anti-dendriform homomorphism is an anti-dendriform subalgebra. -/
theorem isAntiDendriformSubalgebra_range {f : A →ₗ[R] B} (hf : f.IsAntiDendriformHom) :
    (LinearMap.range f).IsAntiDendriformSubalgebra := by
  refine ⟨?_, ?_⟩
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨AntiDendriformRing.succ x y, hf.1 x y⟩
  · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨AntiDendriformRing.prec x y, hf.2 x y⟩

/-- The kernel of an anti-dendriform homomorphism is a two-sided anti-dendriform ideal. -/
theorem ker_isAntiDendriformIdeal {f : A →ₗ[R] B} (hf : f.IsAntiDendriformHom) :
    (LinearMap.ker f).IsAntiDendriformIdeal := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a x ha
    rw [mem_ker] at ha ⊢
    rw [hf.1, ha, AntiDendriformRing.zero_succ]
  · intro x a ha
    rw [mem_ker] at ha ⊢
    rw [hf.1, ha, AntiDendriformRing.succ_zero]
  · intro a x ha
    rw [mem_ker] at ha ⊢
    rw [hf.2, ha, AntiDendriformRing.zero_prec]
  · intro x a ha
    rw [mem_ker] at ha ⊢
    rw [hf.2, ha, AntiDendriformRing.prec_zero]

/-- The kernel of an anti-dendriform homomorphism is an anti-dendriform subalgebra. -/
theorem isAntiDendriformSubalgebra_ker {f : A →ₗ[R] B} (hf : f.IsAntiDendriformHom) :
    (LinearMap.ker f).IsAntiDendriformSubalgebra :=
  (ker_isAntiDendriformIdeal hf).isAntiDendriformSubalgebra

end LinearMap

/-! ### Nontrivial positive and negative witnesses -/

namespace AntiDendriform

/-- Three-dimensional anti-dendriform `ℚ`-algebra on `Fin 3 → ℚ` modeling `tℚ[t]/(t⁴)` with
`e₀ ≻ e₀ = (1/2)e₁`, `e₀ ≺ e₀ = (1/2)e₁`, `e₀ ≻ e₁ = 2e₂`, `e₀ ≺ e₁ = -e₂`, `e₁ ≻ e₀ = -e₂`, and
`e₁ ≺ e₀ = 2e₂`. -/
def TruncatedCubic : Type := Fin 3 → ℚ

namespace TruncatedCubic

/-- Extensionality lemma for `TruncatedCubic`. -/
@[ext] theorem ext {x y : TruncatedCubic} (h : ∀ i : Fin 3, x i = y i) : x = y :=
  funext h

/-- Additive group structure on `TruncatedCubic` inherited from `Fin 3 → ℚ`. -/
instance instAddCommGroup : AddCommGroup TruncatedCubic :=
  inferInstanceAs (AddCommGroup (Fin 3 → ℚ))

/-- `ℚ`-module structure on `TruncatedCubic` inherited from `Fin 3 → ℚ`. -/
instance instModule : Module ℚ TruncatedCubic :=
  inferInstanceAs (Module ℚ (Fin 3 → ℚ))

/-- `TruncatedCubic` is nontrivial. -/
instance instNontrivial : Nontrivial TruncatedCubic :=
  inferInstanceAs (Nontrivial (Fin 3 → ℚ))

@[simp] theorem zero_apply (i : Fin 3) : (0 : TruncatedCubic) i = 0 := rfl

@[simp] theorem add_apply (x y : TruncatedCubic) (i : Fin 3) : (x + y) i = x i + y i := rfl

@[simp] theorem neg_apply (x : TruncatedCubic) (i : Fin 3) : (-x) i = -x i := rfl

@[simp] theorem sub_apply (x y : TruncatedCubic) (i : Fin 3) : (x - y) i = x i - y i := rfl

@[simp] theorem smul_apply (r : ℚ) (x : TruncatedCubic) (i : Fin 3) : (r • x) i = r * x i := rfl

/-- Explicit `succ` operation on `TruncatedCubic`. -/
def succOp (x y : TruncatedCubic) : TruncatedCubic
  | 0 => 0
  | 1 => (1 / 2 : ℚ) * x 0 * y 0
  | 2 => 2 * x 0 * y 1 - x 1 * y 0

/-- Explicit `prec` operation on `TruncatedCubic`. -/
def precOp (x y : TruncatedCubic) : TruncatedCubic
  | 0 => 0
  | 1 => (1 / 2 : ℚ) * x 0 * y 0
  | 2 => -x 0 * y 1 + 2 * x 1 * y 0

/-- `AntiDendriformRing` instance on `TruncatedCubic`. -/
instance instAntiDendriformRing : AntiDendriformRing TruncatedCubic where
  toAddCommGroup := instAddCommGroup
  prec := precOp
  succ := succOp
  add_prec x y z := by ext i; fin_cases i <;> simp [precOp] <;> ring
  prec_add x y z := by ext i; fin_cases i <;> simp [precOp] <;> ring
  add_succ x y z := by ext i; fin_cases i <;> simp [succOp] <;> ring
  succ_add x y z := by ext i; fin_cases i <;> simp [succOp] <;> ring
  succ_succ x y z := by
    ext i; change succOp x (succOp y z) i = (-succOp (precOp x y + succOp x y) z) i
    fin_cases i <;> simp only [succOp, precOp, add_apply, neg_apply] <;> ring
  succ_eq_neg_prec_dot x y z := by
    ext i; change succOp x (succOp y z) i = (-precOp x (precOp y z + succOp y z)) i
    fin_cases i <;> simp only [succOp, precOp, add_apply, neg_apply] <;> ring
  prec_prec x y z := by
    ext i; fin_cases i <;> simp only [succOp, precOp] <;> ring
  succ_prec x y z := by
    ext i; fin_cases i <;> simp only [succOp, precOp] <;> ring

/-- `AntiDendriformModule ℚ` instance on `TruncatedCubic`. -/
instance instAntiDendriformModule : AntiDendriformModule ℚ TruncatedCubic where
  toModule := instModule
  smul_prec r x y := by
    ext i; change precOp (r • x) y i = (r • precOp x y) i
    fin_cases i <;> simp [precOp] <;> ring
  prec_smul r x y := by
    ext i; change precOp x (r • y) i = (r • precOp x y) i
    fin_cases i <;> simp [precOp] <;> ring
  smul_succ r x y := by
    ext i; change succOp (r • x) y i = (r • succOp x y) i
    fin_cases i <;> simp [succOp] <;> ring
  succ_smul r x y := by
    ext i; change succOp x (r • y) i = (r • succOp x y) i
    fin_cases i <;> simp [succOp] <;> ring

private lemma succ_eq_succOp (x y : TruncatedCubic) :
    AntiDendriformRing.succ x y = succOp x y := rfl

private lemma prec_eq_precOp (x y : TruncatedCubic) :
    AntiDendriformRing.prec x y = precOp x y := rfl

/-- First standard basis vector `e₀` of `TruncatedCubic`. -/
def e₀ : TruncatedCubic := fun i ↦ if i = 0 then 1 else 0

/-- Second standard basis vector `e₁` of `TruncatedCubic`. -/
def e₁ : TruncatedCubic := fun i ↦ if i = 1 then 1 else 0

/-- Third standard basis vector `e₂` of `TruncatedCubic`. -/
def e₂ : TruncatedCubic := fun i ↦ if i = 2 then 1 else 0

@[simp] theorem e₀_apply (i : Fin 3) : e₀ i = if i = 0 then 1 else 0 := rfl

@[simp] theorem e₁_apply (i : Fin 3) : e₁ i = if i = 1 then 1 else 0 := rfl

@[simp] theorem e₂_apply (i : Fin 3) : e₂ i = if i = 2 then 1 else 0 := rfl

/-- `TruncatedCubic` is non-abelian and non-2-nilpotent:
`e₀ · e₀ = e₁` and `(e₀ · e₀) · e₀ = e₂`. -/
theorem dot_e₀_e₀_ne_zero :
    AntiDendriformRing.dot e₀ e₀ = e₁ ∧
      AntiDendriformRing.dot (AntiDendriformRing.dot e₀ e₀) e₀ = e₂ ∧
      e₁ ≠ 0 ∧ e₂ ≠ 0 := by
  have h1 : AntiDendriformRing.dot e₀ e₀ = e₁ := by
    rw [AntiDendriformRing.dot_def, succ_eq_succOp, prec_eq_precOp]
    ext i; fin_cases i <;> simp [succOp, precOp]; norm_num
  have h2 : AntiDendriformRing.dot e₁ e₀ = e₂ := by
    rw [AntiDendriformRing.dot_def, succ_eq_succOp, prec_eq_precOp]
    ext i; fin_cases i <;> simp [succOp, precOp]; norm_num
  refine ⟨h1, by rw [h1, h2], ?_, ?_⟩
  · intro h; have := congrFun h 1; simp at this
  · intro h; have := congrFun h 2; simp at this

/-- `succ` and `prec` are distinct operations on `TruncatedCubic`: `e₀ ≻ e₁ ≠ e₀ ≺ e₁`. -/
theorem succ_ne_prec :
    AntiDendriformRing.succ e₀ e₁ ≠ AntiDendriformRing.prec e₀ e₁ := by
  intro h
  rw [succ_eq_succOp, prec_eq_precOp] at h
  have h2 := congrFun h 2
  simp [succOp, precOp] at h2
  norm_num at h2

/-- Positive `[Nontrivial]` witness for `IsAntiZinbiel`: `TruncatedCubic` is anti-Zinbiel. -/
theorem isAntiZinbiel : IsAntiZinbiel TruncatedCubic := by
  intro x y
  rw [succ_eq_succOp, prec_eq_precOp]
  ext i; fin_cases i <;> simp [succOp, precOp] <;> ring

/-- Separation witness: `ℚ ∙ e₁` is an anti-dendriform subalgebra of `TruncatedCubic` that is not
an anti-dendriform ideal. -/
theorem span_e₁_subalgebra_not_ideal :
    (Submodule.span ℚ {e₁}).IsAntiDendriformSubalgebra ∧
      ¬ (Submodule.span ℚ {e₁}).IsAntiDendriformIdeal := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x y hx hy
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
    have h0 : AntiDendriformRing.succ e₁ e₁ = 0 := by
      rw [succ_eq_succOp]; ext i; fin_cases i <;> simp [succOp]
    simp only [AntiDendriformModule.smul_succ, AntiDendriformModule.succ_smul, h0, smul_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨b, rfl⟩
    have h0 : AntiDendriformRing.prec e₁ e₁ = 0 := by
      rw [prec_eq_precOp]; ext i; fin_cases i <;> simp [precOp]
    simp only [AntiDendriformModule.smul_prec, AntiDendriformModule.prec_smul, h0, smul_zero]
    exact Submodule.zero_mem _
  · intro hI
    have hmem : AntiDendriformRing.succ e₀ e₁ ∈ Submodule.span ℚ {e₁} :=
      hI.succ_mem_right (Submodule.subset_span (Set.mem_singleton e₁))
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    rw [succ_eq_succOp] at hc
    have h2 := congrFun hc 2
    simp [succOp] at h2

/-- Nontrivial proper ideal witness: `ℚ ∙ e₂` is a two-sided anti-dendriform ideal of
`TruncatedCubic`. -/
theorem span_e₂_isAntiDendriformIdeal :
    (Submodule.span ℚ {e₂}).IsAntiDendriformIdeal := by
  have hs_left : ∀ x : TruncatedCubic, AntiDendriformRing.succ e₂ x = 0 := fun x ↦ by
    rw [succ_eq_succOp]; ext i; fin_cases i <;> simp [succOp]
  have hs_right : ∀ x : TruncatedCubic, AntiDendriformRing.succ x e₂ = 0 := fun x ↦ by
    rw [succ_eq_succOp]; ext i; fin_cases i <;> simp [succOp]
  have hp_left : ∀ x : TruncatedCubic, AntiDendriformRing.prec e₂ x = 0 := fun x ↦ by
    rw [prec_eq_precOp]; ext i; fin_cases i <;> simp [precOp]
  have hp_right : ∀ x : TruncatedCubic, AntiDendriformRing.prec x e₂ = 0 := fun x ↦ by
    rw [prec_eq_precOp]; ext i; fin_cases i <;> simp [precOp]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro u v hu <;>
    rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
  · simp [AntiDendriformModule.smul_succ, hs_left]
  · simp [AntiDendriformModule.succ_smul, hs_right]
  · simp [AntiDendriformModule.smul_prec, hp_left]
  · simp [AntiDendriformModule.prec_smul, hp_right]

end TruncatedCubic

/-- Two-dimensional non-anti-Zinbiel anti-dendriform `ℚ`-algebra on `Fin 2 → ℚ` with
`(x ≻ y) 0 = 0`, `(x ≻ y) 1 = x 0 * y 0`, and `x ≺ y = 0`. -/
def QuadraticNilpotent : Type := Fin 2 → ℚ

namespace QuadraticNilpotent

/-- Extensionality lemma for `QuadraticNilpotent`. -/
@[ext] theorem ext {x y : QuadraticNilpotent} (h : ∀ i : Fin 2, x i = y i) : x = y :=
  funext h

/-- Additive group structure on `QuadraticNilpotent` inherited from `Fin 2 → ℚ`. -/
instance instAddCommGroup : AddCommGroup QuadraticNilpotent :=
  inferInstanceAs (AddCommGroup (Fin 2 → ℚ))

/-- `ℚ`-module structure on `QuadraticNilpotent` inherited from `Fin 2 → ℚ`. -/
instance instModule : Module ℚ QuadraticNilpotent :=
  inferInstanceAs (Module ℚ (Fin 2 → ℚ))

/-- `QuadraticNilpotent` is nontrivial. -/
instance instNontrivial : Nontrivial QuadraticNilpotent :=
  inferInstanceAs (Nontrivial (Fin 2 → ℚ))

@[simp] theorem zero_apply (i : Fin 2) : (0 : QuadraticNilpotent) i = 0 := rfl

@[simp] theorem add_apply (x y : QuadraticNilpotent) (i : Fin 2) : (x + y) i = x i + y i := rfl

@[simp] theorem neg_apply (x : QuadraticNilpotent) (i : Fin 2) : (-x) i = -x i := rfl

@[simp] theorem sub_apply (x y : QuadraticNilpotent) (i : Fin 2) : (x - y) i = x i - y i := rfl

@[simp] theorem smul_apply (r : ℚ) (x : QuadraticNilpotent) (i : Fin 2) : (r • x) i = r * x i := rfl

/-- Explicit `succ` operation on `QuadraticNilpotent`. -/
def succOp (x y : QuadraticNilpotent) : QuadraticNilpotent
  | 0 => 0
  | 1 => x 0 * y 0

/-- First standard basis vector `e₀` of `QuadraticNilpotent`. -/
def e₀ : QuadraticNilpotent := fun i ↦ if i = 0 then 1 else 0

@[simp] theorem e₀_apply (i : Fin 2) : e₀ i = if i = 0 then 1 else 0 := rfl

/-- `AntiDendriformRing` instance on `QuadraticNilpotent`. -/
instance instAntiDendriformRing : AntiDendriformRing QuadraticNilpotent where
  toAddCommGroup := instAddCommGroup
  prec _ _ := 0
  succ := succOp
  add_prec _ _ _ := (add_zero 0).symm
  prec_add _ _ _ := (add_zero 0).symm
  add_succ x y z := by ext i; fin_cases i <;> simp [succOp]; ring
  succ_add x y z := by ext i; fin_cases i <;> simp [succOp]; ring
  succ_succ x y z := by
    ext i; change succOp x (succOp y z) i = (-succOp (0 + succOp x y) z) i
    fin_cases i <;> simp [succOp]
  succ_eq_neg_prec_dot x y z := by
    ext i; change succOp x (succOp y z) i = 0
    fin_cases i <;> simp [succOp]
  prec_prec x y z := by
    ext i; change succOp x (succOp y z) i = 0
    fin_cases i <;> simp [succOp]
  succ_prec _ _ _ := by
    ext i; change 0 = succOp _ 0 i
    fin_cases i <;> simp [succOp]

/-- `AntiDendriformModule ℚ` instance on `QuadraticNilpotent`. -/
instance instAntiDendriformModule : AntiDendriformModule ℚ QuadraticNilpotent where
  toModule := instModule
  smul_prec _ _ _ := (smul_zero _).symm
  prec_smul _ _ _ := (smul_zero _).symm
  smul_succ r x y := by
    ext i; change succOp (r • x) y i = (r • succOp x y) i
    fin_cases i; all_goals simp only [succOp, smul_apply]; ring
  succ_smul r x y := by
    ext i; change succOp x (r • y) i = (r • succOp x y) i
    fin_cases i; all_goals simp only [succOp, smul_apply]; ring

private lemma succ_eq_succOp (x y : QuadraticNilpotent) :
    AntiDendriformRing.succ x y = succOp x y := rfl

private lemma prec_eq_zero (x y : QuadraticNilpotent) :
    AntiDendriformRing.prec x y = 0 := rfl

/-- Negative `[Nontrivial]` witness for `IsAntiZinbiel`: `QuadraticNilpotent` is non-abelian and
not anti-Zinbiel. -/
theorem not_isAntiZinbiel :
    AntiDendriformRing.dot e₀ e₀ ≠ 0 ∧ ¬ IsAntiZinbiel QuadraticNilpotent := by
  refine ⟨?_, ?_⟩
  · intro h
    rw [AntiDendriformRing.dot_def, succ_eq_succOp, prec_eq_zero] at h
    have h1 := congrFun h 1
    simp [succOp] at h1
  · intro h
    have h0 := congrFun (h e₀ e₀) 1
    rw [succ_eq_succOp, prec_eq_zero] at h0
    simp [succOp] at h0

/-- Negative `[Nontrivial]` witness for `LinearMap.IsAntiDendriformHom`: `-LinearMap.id` on
`QuadraticNilpotent` is not an anti-dendriform homomorphism. -/
theorem neg_id_not_isAntiDendriformHom :
    ¬ (-LinearMap.id : QuadraticNilpotent →ₗ[ℚ] QuadraticNilpotent).IsAntiDendriformHom := by
  intro hf
  have h := hf.map_succ e₀ e₀
  rw [succ_eq_succOp, succ_eq_succOp] at h
  have h1 := congrFun h 1
  simp [succOp] at h1
  norm_num at h1

/-- Negative `[Nontrivial]` witness for `Submodule.IsAntiDendriformSubalgebra`: `ℚ ∙ e₀` is
not closed under `succ` in `QuadraticNilpotent`. -/
theorem span_e₀_not_isAntiDendriformSubalgebra :
    ¬ (Submodule.span ℚ {e₀}).IsAntiDendriformSubalgebra := by
  intro hS
  have hmem := hS.succ_mem (Submodule.subset_span (Set.mem_singleton e₀))
    (Submodule.subset_span (Set.mem_singleton e₀))
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  rw [succ_eq_succOp] at hc
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp [succOp] at h0 h1

end QuadraticNilpotent

/-- Negative witness: standard multiplication on `ℚ` does not split as an anti-dendriform ring
with `x ≻ y = x * y` and `x ≺ y = 0` (nor with `x ≻ y = 0` and `x ≺ y = x * y`). -/
theorem not_antiDendriformRing_rat_mul_zero :
    (¬ ∃ inst : AntiDendriformRing ℚ,
      inst.toAddCommGroup = (inferInstance : AddCommGroup ℚ) ∧
      (∀ x y : ℚ, @AntiDendriformRing.succ ℚ inst x y = x * y) ∧
      (∀ x y : ℚ, @AntiDendriformRing.prec ℚ inst x y = 0)) ∧
    (¬ ∃ inst : AntiDendriformRing ℚ,
      inst.toAddCommGroup = (inferInstance : AddCommGroup ℚ) ∧
      (∀ x y : ℚ, @AntiDendriformRing.succ ℚ inst x y = 0) ∧
      (∀ x y : ℚ, @AntiDendriformRing.prec ℚ inst x y = x * y)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨inst, hgrp, hs, hp⟩
    have h := @AntiDendriformRing.succ_succ ℚ inst 1 1 1
    simp only [hs, hp] at h
    cases inst with
    | mk prec succ add_prec prec_add add_succ succ_add succ_succ
        succ_eq_neg_prec_dot prec_prec succ_prec =>
      dsimp at hgrp
      subst hgrp
      norm_num at h
  · rintro ⟨inst, -, hs, hp⟩
    have h := @AntiDendriformRing.prec_prec ℚ inst 1 1 1
    simp only [hs, hp] at h
    norm_num at h

end AntiDendriform
