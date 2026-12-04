module

public import PaperLib.Algebra.SkewBrace.Opposite

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-!
# Skew Right Braces, Opposite Braces, Bi-Skew Braces, and Morphisms

This module formalizes **skew right braces** $(A, +, \cdot)$—sets equipped with (not necessarily
abelian) groups $(A, +)$ and $(A, \cdot)$ satisfying
$(a + b) \cdot c = a \cdot c - c + b \cdot c$—together with:

- Basic arithmetic identities (`zero_mul`, `one_eq_zero`, `mul_zero`, `neg_mul`, `sub_mul`) and
  the $\gamma$-anti-action $\gamma_b(a) = a \cdot b - b$ (`SkewRightBrace.gammaFun`,
  `SkewRightBrace.gammaAddAut`, `SkewRightBrace.gammaHom : Aᵐᵒᵖ →* Multiplicative (AddAut A)`).
- The involutive **skew opposite** `SkewOpposite A` reversing both $+$ and $\cdot$, transferring
  between `SkewRightBrace` and `SkewLeftBrace`, transferring `BiSkewBrace` and
  `SkewRightBrace.IsBiSkewBrace`, identifying `SkewLeftBrace.lambdaFun` with
  `SkewRightBrace.gammaFun`, and giving the additive isomorphism
  `SkewRightBrace.toSkewLeftBraceOpposite : A ≃+ SkewLeftBrace.Opposite (SkewOpposite A)`.
- Trivial skew right braces (`SkewRightBrace.IsTrivial`, `TrivialSkewRightBrace`) on arbitrary
  additive groups, and **bi-skew braces** (`SkewRightBrace.IsBiSkewBrace`) via the
  operation-swapping wrapper `SkewRightBrace.SwappedOps`.
- Bundled homomorphisms (`SkewRightBraceHom`) and isomorphisms (`SkewRightBraceEquiv`).
- Finite nontrivial separation witnesses on $\mathbb{Z}/4\mathbb{Z}$ (cyclic addition of order $4$,
  $C_2 \times C_2$ multiplication, non-trivial bi-skew brace) and $\mathbb{Z}/27\mathbb{Z}$
  (skew right brace failing bi-skewness).

## Main declarations

- `SkewBrace.SkewRightBrace`, `SkewBrace.SkewRightBrace.zero_mul`,
  `SkewBrace.SkewRightBrace.one_eq_zero`, `SkewBrace.SkewRightBrace.mul_zero`,
  `SkewBrace.SkewRightBrace.neg_mul`, `SkewBrace.SkewRightBrace.sub_mul`.
- `SkewBrace.SkewRightBrace.gammaFun`, `SkewBrace.SkewRightBrace.mul_eq_gammaFun_add`,
  `SkewBrace.SkewRightBrace.gammaFun_add`, `SkewBrace.SkewRightBrace.gammaFun_zero`,
  `SkewBrace.SkewRightBrace.gammaFun_one`, `SkewBrace.SkewRightBrace.gammaFun_mul`,
  `SkewBrace.SkewRightBrace.add_eq_gammaFun_inv_mul`,
  `SkewBrace.SkewRightBrace.gammaAddAut`, `SkewBrace.SkewRightBrace.gammaAddAut_mul`,
  `SkewBrace.SkewRightBrace.gammaHom`.
- `SkewBrace.SkewOpposite`, `SkewBrace.SkewOpposite.instSkewLeftBrace`,
  `SkewBrace.SkewOpposite.instSkewRightBrace`, `SkewBrace.SkewOpposite.instBiSkewBrace`,
  `SkewBrace.SkewOpposite.instIsBiSkewBrace`, `SkewBrace.SkewOpposite.unop_lambdaFun`,
  `SkewBrace.SkewOpposite.lambdaFun_of`, `SkewBrace.SkewOpposite.unop_gammaFun`,
  `SkewBrace.SkewOpposite.gammaFun_of`,
  `SkewBrace.SkewRightBrace.toSkewLeftBraceOpposite`.
- `SkewBrace.SkewRightBrace.IsTrivial`,
  `SkewBrace.SkewRightBrace.isTrivial_iff_gammaFun_eq_id`,
  `SkewBrace.TrivialSkewRightBrace`.
- `SkewBrace.SkewRightBrace.IsBiSkewBrace`, `SkewBrace.SkewRightBrace.SwappedOps`,
  `SkewBrace.SkewRightBrace.isBiSkewBrace_iff_add_mul_swappedOps`,
  `SkewBrace.SkewRightBrace.isBiSkewBrace_iff_skewRightBrace_swappedOps`,
  `SkewBrace.SkewRightBrace.isBiSkewBrace_iff_biSkewBrace_skewOpposite`,
  `SkewBrace.SkewRightBrace.isBiSkewBrace_skewOpposite_of_biSkewBrace`,
  `SkewBrace.SkewRightBrace.isBiSkewBrace_of_biSkewBrace_skewOpposite`,
  `SkewBrace.SkewRightBrace.IsTrivial.isBiSkewBrace`.
- `SkewBrace.SkewRightBraceHom`, `SkewBrace.SkewRightBraceEquiv`.
- `SkewBrace.SkewRightBrace.exists_nonabelian_trivial_skewRightBrace`,
  `SkewBrace.SkewRightBrace.exists_nontrivial_isTrivial`,
  `SkewBrace.SkewRightBrace.exists_nontrivial_not_isTrivial_isBiSkewBrace`,
  `SkewBrace.SkewRightBrace.exists_nontrivial_not_isBiSkewBrace`.
-/

public section

namespace SkewBrace

section SkewRightBraceDefs

/-- A **skew right brace** is a type $A$ equipped with (not necessarily abelian) groups $(A, +)$
and $(A, \cdot)$ satisfying $(a + b) \cdot c = a \cdot c - c + b \cdot c$ for all $a, b, c \in A$.
-/
class SkewRightBrace (A : Type*) extends AddGroup A, Group A where
  /-- Skew right distributivity law $(a + b) \cdot c = a \cdot c - c + b \cdot c$. -/
  add_mul : ∀ a b c : A, (a + b) * c = a * c - c + b * c

namespace SkewRightBrace

variable {A : Type*} [SkewRightBrace A]

/-- In any skew right brace $A$, $0 \cdot a = a$. -/
@[simp, grind =]
theorem zero_mul (a : A) : 0 * a = a := by
  have h := add_mul (0 : A) 0 a
  rw [add_zero] at h
  exact eq_of_sub_eq_zero (add_right_cancel (b := 0 * a) (by rw [zero_add, ← h])).symm

/-- In any skew right brace $A$, $1 = 0$. -/
@[simp, grind =]
theorem one_eq_zero : (1 : A) = 0 := by
  have h := zero_mul (1 : A); rw [mul_one] at h; exact h.symm

/-- In any skew right brace $A$, $a \cdot 0 = a$. -/
@[simp, grind =]
theorem mul_zero (a : A) : a * 0 = a := by rw [← one_eq_zero, mul_one]

/-- In any skew right brace $A$, $(-a) \cdot b = b - a \cdot b + b$. -/
theorem neg_mul (a b : A) : (-a) * b = b - a * b + b := by
  have h := add_mul a (-a) b
  rw [add_neg_cancel, zero_mul] at h
  have h1 : (-a) * b = -(a * b - b) + b := eq_neg_add_of_add_eq h.symm
  rw [h1, neg_sub, sub_eq_add_neg, add_assoc]

/-- In any skew right brace $A$, $(a - b) \cdot c = a \cdot c - b \cdot c + c$. -/
theorem sub_mul (a b c : A) : (a - b) * c = a * c - b * c + c := by
  rw [sub_eq_add_neg, add_mul, neg_mul]
  simp only [sub_eq_add_neg, add_assoc, neg_add_cancel_left]

/-- For a skew right brace $A$ and $b \in A$, `gammaFun b` is $a \mapsto a \cdot b - b$. -/
def gammaFun (b a : A) : A := a * b - b

/-- Definitional equality for `SkewRightBrace.gammaFun`. -/
theorem gammaFun_def (b : A) : gammaFun b = fun a ↦ a * b - b := by rfl

/-- Evaluation of `SkewRightBrace.gammaFun`. -/
@[simp, grind =] theorem gammaFun_apply (b a : A) : gammaFun b a = a * b - b := by rfl

/-- In any skew right brace $A$, $a \cdot b = \gamma_b(a) + b$. -/
theorem mul_eq_gammaFun_add (a b : A) : a * b = gammaFun b a + b :=
  (sub_add_cancel (a * b) b).symm

/-- Additivity of `gammaFun b`: $\gamma_b(a_1 + a_2) = \gamma_b(a_1) + \gamma_b(a_2)$. -/
@[grind =]
theorem gammaFun_add (b a₁ a₂ : A) : gammaFun b (a₁ + a₂) = gammaFun b a₁ + gammaFun b a₂ := by
  simp only [gammaFun_apply, add_mul, sub_eq_add_neg, add_assoc]

/-- `gammaFun 0` is the identity map. -/
@[grind =]
theorem gammaFun_zero (a : A) : gammaFun 0 a = a := by rw [gammaFun_apply, mul_zero, sub_zero]

/-- `gammaFun 1` is the identity map. -/
@[grind =]
theorem gammaFun_one (a : A) : gammaFun 1 a = a := by rw [one_eq_zero, gammaFun_zero]

/-- `gammaFun b` maps $0$ to $0$. -/
@[grind =] theorem gammaFun_zero_right (b : A) : gammaFun b 0 = 0 := by
  rw [gammaFun_apply, zero_mul, sub_self]

/-- Anti-homomorphism law for `gammaFun`: $\gamma_{b \cdot c}(a) = \gamma_c(\gamma_b(a))$. -/
@[grind =]
theorem gammaFun_mul (b c a : A) : gammaFun (b * c) a = gammaFun c (gammaFun b a) := by
  have h1 : (a * b) * c = gammaFun c (gammaFun b a) + b * c := by
    calc (a * b) * c = (gammaFun b a + b) * c := by rw [← mul_eq_gammaFun_add a b]
      _ = gammaFun b a * c - c + b * c := add_mul (gammaFun b a) b c
      _ = gammaFun c (gammaFun b a) + b * c := by rw [gammaFun_apply (b := c)]
  rw [gammaFun_apply, ← mul_assoc, h1, add_sub_cancel_right]

/-- In any skew right brace $A$, $a + b = \gamma_{b^{-1}}(a) \cdot b$. -/
theorem add_eq_gammaFun_inv_mul (a b : A) : a + b = gammaFun b⁻¹ a * b := by
  rw [mul_eq_gammaFun_add, ← gammaFun_mul, inv_mul_cancel, gammaFun_one]

/-- The additive automorphism `gammaAddAut b : AddAut A` sending $a \mapsto a \cdot b - b$. -/
def gammaAddAut (b : A) : AddAut A where
  toFun := gammaFun b
  invFun := gammaFun b⁻¹
  left_inv a := by rw [← gammaFun_mul, mul_inv_cancel, gammaFun_one]
  right_inv a := by rw [← gammaFun_mul, inv_mul_cancel, gammaFun_one]
  map_add' := gammaFun_add b

/-- Definitional equality for `SkewRightBrace.gammaAddAut`. -/
theorem gammaAddAut_def (b : A) :
    gammaAddAut b =
      { toFun := gammaFun b, invFun := gammaFun b⁻¹
        left_inv := fun a ↦ by rw [← gammaFun_mul, mul_inv_cancel, gammaFun_one]
        right_inv := fun a ↦ by rw [← gammaFun_mul, inv_mul_cancel, gammaFun_one]
        map_add' := gammaFun_add b } := by rfl

/-- Evaluation of `SkewRightBrace.gammaAddAut`. -/
@[simp, grind =] theorem gammaAddAut_apply (b a : A) : gammaAddAut b a = a * b - b := by rfl

/-- Evaluation of `(SkewRightBrace.gammaAddAut b).symm`. -/
@[simp, grind =]
theorem gammaAddAut_symm_apply (b a : A) : (gammaAddAut b).symm a = a * b⁻¹ - b⁻¹ := by rfl

/-- Evaluating `gammaAddAut` at $1$ yields `0` in `AddAut A`. -/
@[grind =] theorem gammaAddAut_one : gammaAddAut (1 : A) = 0 := by ext a; exact gammaFun_one a

/-- Anti-homomorphism law for `gammaAddAut` in `AddAut A` (whose $+$ is composition):
`gammaAddAut (b * c) = gammaAddAut c + gammaAddAut b`. -/
@[grind =]
theorem gammaAddAut_mul (b c : A) : gammaAddAut (b * c) = gammaAddAut c + gammaAddAut b := by
  ext a; exact gammaFun_mul b c a

/-- Pointwise form of `gammaAddAut_mul`. -/
theorem gammaAddAut_mul_apply (b c a : A) :
    gammaAddAut (b * c) a = gammaAddAut c (gammaAddAut b a) := gammaFun_mul b c a

/-- The group homomorphism `gammaHom : Aᵐᵒᵖ →* Multiplicative (AddAut A)` sending
`MulOpposite.op b` to `Multiplicative.ofAdd (gammaAddAut b)`. -/
def gammaHom : Aᵐᵒᵖ →* Multiplicative (AddAut A) where
  toFun b := Multiplicative.ofAdd (gammaAddAut b.unop)
  map_one' := Multiplicative.toAdd.injective gammaAddAut_one
  map_mul' b c := Multiplicative.toAdd.injective (gammaAddAut_mul c.unop b.unop)

/-- Definitional equality for `SkewRightBrace.gammaHom`. -/
theorem gammaHom_def (b : Aᵐᵒᵖ) :
    gammaHom b = Multiplicative.ofAdd (gammaAddAut b.unop) := by rfl

/-- Extracting the underlying `AddAut` of `gammaHom b` yields `gammaAddAut b.unop`. -/
@[grind =]
theorem toAdd_gammaHom (b : Aᵐᵒᵖ) : (gammaHom b).toAdd = gammaAddAut b.unop := by rfl

/-- Evaluating `gammaHom` on `MulOpposite.op b` yields `gammaAddAut b`. -/
@[grind =]
theorem toAdd_gammaHom_op (b : A) : (gammaHom (MulOpposite.op b)).toAdd = gammaAddAut b := by rfl

/-- Evaluation of `(SkewRightBrace.gammaHom b).toAdd`. -/
@[simp, grind =]
theorem gammaHom_apply (b : Aᵐᵒᵖ) (a : A) : (gammaHom b).toAdd a = a * b.unop - b.unop := by rfl

end SkewRightBrace

end SkewRightBraceDefs

section SkewOppositeSection

/-- The **skew opposite** wrapper `SkewOpposite A` reversing both addition and multiplication:
$(x + y).\mathrm{unop} = y.\mathrm{unop} + x.\mathrm{unop}$ and
$(x \cdot y).\mathrm{unop} = y.\mathrm{unop} \cdot x.\mathrm{unop}$. -/
structure SkewOpposite (A : Type*) where
  /-- Wrap an element of $A$ into `SkewOpposite` $A$. -/
  of ::
  /-- Extract the underlying element of $A$ from `SkewOpposite` $A$. -/
  unop : A
  deriving DecidableEq

namespace SkewOpposite

variable {A : Type*}

/-- Extensionality for `SkewOpposite` $A$. -/
@[ext]
theorem ext {x y : SkewOpposite A} (h : x.unop = y.unop) : x = y := by
  cases x; cases y; cases h; rfl

variable (A) in
/-- Equivalence between `SkewOpposite` $A$ and $A$. -/
def equiv : SkewOpposite A ≃ A := ⟨unop, of, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (A) in
/-- Definitional equality for `SkewOpposite.equiv`. -/
theorem equiv_def : equiv A = ⟨unop, of, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

/-- Evaluating `SkewOpposite.equiv A` returns the underlying element. -/
@[simp, grind =] theorem equiv_apply (x : SkewOpposite A) : equiv A x = x.unop := by rfl

/-- Evaluating `(SkewOpposite.equiv A).symm` wraps an element into `SkewOpposite A`. -/
@[simp, grind =] theorem equiv_symm_apply (a : A) : (equiv A).symm a = of a := by rfl

/-- Unwrapping `SkewOpposite.of a` returns `a`. -/
@[simp] theorem unop_of (a : A) : (of a).unop = a := rfl

/-- Wrapping `x.unop` recovers `x`. -/
@[simp] theorem of_unop (x : SkewOpposite A) : of x.unop = x := rfl

/-- Reversed additive group structure on `SkewOpposite` $A$. -/
instance instAddGroup [AddGroup A] : AddGroup (SkewOpposite A) where
  zero := of 0; add x y := of (y.unop + x.unop); neg x := of (-x.unop)
  sub x y := of (-y.unop + x.unop); nsmul n x := of (n • x.unop); zsmul n x := of (n • x.unop)
  add_assoc x y z := ext (add_assoc z.unop y.unop x.unop).symm
  zero_add x := ext (add_zero x.unop); add_zero x := ext (zero_add x.unop)
  neg_add_cancel x := ext (add_neg_cancel x.unop); sub_eq_add_neg _ _ := rfl
  nsmul_zero x := ext (zero_nsmul x.unop); nsmul_succ n x := ext (succ_nsmul' x.unop n)
  zsmul_zero' x := ext (zero_zsmul x.unop)
  zsmul_succ' n x := ext (by
    change (n.succ : ℤ) • x.unop = x.unop + (n : ℤ) • x.unop
    rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_comm (n : ℤ) 1, add_zsmul,
      one_zsmul])
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.unop)

/-- Reversed multiplicative group structure on `SkewOpposite` $A$. -/
instance instGroup [Group A] : Group (SkewOpposite A) where
  one := of 1; mul x y := of (y.unop * x.unop); inv x := of x.unop⁻¹
  mul_assoc x y z := ext (mul_assoc z.unop y.unop x.unop).symm
  one_mul x := ext (mul_one x.unop); mul_one x := ext (one_mul x.unop)
  inv_mul_cancel x := ext (mul_inv_cancel x.unop)

/-- Unwrapping `0` in `SkewOpposite A` yields `0`. -/
@[simp, grind =] theorem unop_zero [AddGroup A] : (0 : SkewOpposite A).unop = 0 := rfl

/-- Unwrapping `1` in `SkewOpposite A` yields `1`. -/
@[grind =] theorem unop_one [Group A] : (1 : SkewOpposite A).unop = 1 := rfl

/-- Unwrapping `x + y` in `SkewOpposite A` yields `y.unop + x.unop`. -/
@[simp, grind =]
theorem unop_add [AddGroup A] (x y : SkewOpposite A) : (x + y).unop = y.unop + x.unop := rfl

/-- Unwrapping `-x` in `SkewOpposite A` yields `-x.unop`. -/
@[simp, grind =] theorem unop_neg [AddGroup A] (x : SkewOpposite A) : (-x).unop = -x.unop := rfl

/-- Unwrapping `x - y` in `SkewOpposite A` yields `-y.unop + x.unop`. -/
@[simp, grind =]
theorem unop_sub [AddGroup A] (x y : SkewOpposite A) : (x - y).unop = -y.unop + x.unop := rfl

/-- Unwrapping `x * y` in `SkewOpposite A` yields `y.unop * x.unop`. -/
@[simp, grind =]
theorem unop_mul [Group A] (x y : SkewOpposite A) : (x * y).unop = y.unop * x.unop := rfl

/-- Unwrapping `x⁻¹` in `SkewOpposite A` yields `x.unop⁻¹`. -/
@[simp, grind =] theorem unop_inv [Group A] (x : SkewOpposite A) : x⁻¹.unop = x.unop⁻¹ := rfl

/-- Wrapping `0` into `SkewOpposite A` equals `0`. -/
@[simp, grind =] theorem of_zero [AddGroup A] : (of (0 : A) : SkewOpposite A) = 0 := rfl

/-- Wrapping `1` into `SkewOpposite A` equals `1`. -/
@[grind =] theorem of_one [Group A] : (of (1 : A) : SkewOpposite A) = 1 := rfl

/-- Addition of wrapped elements in `SkewOpposite A` reverses order. -/
@[simp, grind =] theorem of_add [AddGroup A] (a b : A) : of a + of b = of (b + a) := rfl

/-- Negation of a wrapped element in `SkewOpposite A`. -/
@[simp, grind =] theorem of_neg [AddGroup A] (a : A) : -of a = of (-a) := rfl

/-- Subtraction of wrapped elements in `SkewOpposite A`. -/
@[simp, grind =] theorem of_sub [AddGroup A] (a b : A) : of a - of b = of (-b + a) := rfl

/-- Multiplication of wrapped elements in `SkewOpposite A` reverses order. -/
@[simp, grind =] theorem of_mul [Group A] (a b : A) : of a * of b = of (b * a) := rfl

/-- Multiplicative inversion of a wrapped element in `SkewOpposite A`. -/
@[simp, grind =] theorem of_inv [Group A] (a : A) : (of a)⁻¹ = of a⁻¹ := rfl

/-- The skew opposite of any skew right brace is a skew left brace. -/
instance instSkewLeftBrace [SkewRightBrace A] : SkewLeftBrace (SkewOpposite A) where
  mul_add x y z := ext (by
    simp only [unop_mul, unop_add, unop_sub]
    rw [SkewRightBrace.add_mul z.unop y.unop x.unop, sub_eq_add_neg, add_assoc])

/-- The skew opposite of any skew left brace is a skew right brace. -/
instance instSkewRightBrace [SkewLeftBrace A] : SkewRightBrace (SkewOpposite A) where
  add_mul x y z := ext (by
    simp only [unop_mul, unop_add, unop_sub]
    rw [SkewLeftBrace.mul_add z.unop y.unop x.unop, sub_eq_add_neg, add_assoc])

/-- Under `SkewOpposite`, `SkewLeftBrace.lambdaFun` agrees with `SkewRightBrace.gammaFun`. -/
@[grind =]
theorem unop_lambdaFun [SkewRightBrace A] (x y : SkewOpposite A) :
    (SkewLeftBrace.lambdaFun x y).unop = SkewRightBrace.gammaFun x.unop y.unop := by
  rw [SkewLeftBrace.lambdaFun_apply, unop_add, unop_neg, unop_mul,
    SkewRightBrace.gammaFun_apply, sub_eq_add_neg]

/-- Evaluating `SkewLeftBrace.lambdaFun` on `SkewOpposite A` via `SkewRightBrace.gammaFun`. -/
@[grind =]
theorem lambdaFun_of [SkewRightBrace A] (b a : A) :
    SkewLeftBrace.lambdaFun (of b) (of a) = of (SkewRightBrace.gammaFun b a) :=
  ext (unop_lambdaFun (of b) (of a))

/-- Under `SkewOpposite`, `SkewRightBrace.gammaFun` agrees with `SkewLeftBrace.lambdaFun`. -/
@[grind =]
theorem unop_gammaFun [SkewLeftBrace A] (x y : SkewOpposite A) :
    (SkewRightBrace.gammaFun x y).unop = SkewLeftBrace.lambdaFun x.unop y.unop := by
  rw [SkewRightBrace.gammaFun_apply, unop_sub, unop_mul, SkewLeftBrace.lambdaFun_apply]

/-- Evaluating `SkewRightBrace.gammaFun` on `SkewOpposite A` via `SkewLeftBrace.lambdaFun`. -/
@[grind =]
theorem gammaFun_of [SkewLeftBrace A] (a b : A) :
    SkewRightBrace.gammaFun (of a) (of b) = of (SkewLeftBrace.lambdaFun a b) :=
  ext (unop_gammaFun (of a) (of b))

/-- If $A$ is nontrivial, then so is `SkewOpposite A`. -/
instance instNontrivial [Nontrivial A] : Nontrivial (SkewOpposite A) :=
  (equiv A).symm.injective.nontrivial

/-- If $A$ is a `Fintype`, then so is `SkewOpposite A`. -/
instance instFintype [Fintype A] : Fintype (SkewOpposite A) := Fintype.ofEquiv A (equiv A).symm

/-- If $A$ is finite, then so is `SkewOpposite A`. -/
instance instFinite [Finite A] : Finite (SkewOpposite A) := Finite.of_equiv A (equiv A).symm

end SkewOpposite

end SkewOppositeSection

section TrivialAndBiSkew

namespace SkewRightBrace

variable {A : Type*} [SkewRightBrace A]

variable (A) in
/-- A skew right brace $A$ is **trivial** if $a \cdot b = a + b$ for all $a, b \in A$. -/
class IsTrivial : Prop where
  /-- Coincidence of multiplication and addition: $a \cdot b = a + b$. -/
  mul_eq_add : ∀ a b : A, a * b = a + b

variable (A) in
/-- Logical characterization of `SkewRightBrace.IsTrivial`. -/
@[simp, grind =]
theorem isTrivial_iff : IsTrivial A ↔ ∀ a b : A, a * b = a + b :=
  ⟨fun h ↦ h.mul_eq_add, fun h ↦ ⟨h⟩⟩

/-- A skew right brace $A$ is trivial if and only if `gammaFun b = id` for all $b \in A$. -/
theorem isTrivial_iff_gammaFun_eq_id : IsTrivial A ↔ ∀ b : A, gammaFun b = id := by
  rw [isTrivial_iff]
  refine ⟨fun h b ↦ ?_, fun h a b ↦ ?_⟩
  · ext a; rw [gammaFun_apply, h a b, add_sub_cancel_right, id_eq]
  · have hb : gammaFun b a = a := congrFun (h b) a; rw [mul_eq_gammaFun_add, hb]

end SkewRightBrace

/-- Wrapper equipping an arbitrary (possibly non-abelian) additive group $A$ with the
**trivial skew right brace** structure $a \cdot b = a + b$. -/
structure TrivialSkewRightBrace (A : Type*) where
  /-- Wrap an element of $A$ into `TrivialSkewRightBrace` $A$. -/
  ofAdd ::
  /-- Extract the underlying element of $A$ from `TrivialSkewRightBrace` $A$. -/
  toAdd : A

namespace TrivialSkewRightBrace

variable {A : Type*}

/-- Extensionality for `TrivialSkewRightBrace` $A$. -/
@[ext]
theorem ext {x y : TrivialSkewRightBrace A} (h : x.toAdd = y.toAdd) : x = y := by
  cases x; cases y; cases h; rfl

variable (A) in
/-- Equivalence between `TrivialSkewRightBrace` $A$ and $A$. -/
def equiv : TrivialSkewRightBrace A ≃ A := ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (A) in
/-- Definitional equality for `TrivialSkewRightBrace.equiv`. -/
theorem equiv_def : equiv A = ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

/-- Evaluating `TrivialSkewRightBrace.equiv A` extracts `toAdd`. -/
@[simp, grind =] theorem equiv_apply (x : TrivialSkewRightBrace A) : equiv A x = x.toAdd := by rfl

/-- Evaluating `(TrivialSkewRightBrace.equiv A).symm` wraps an element via `ofAdd`. -/
@[simp, grind =] theorem equiv_symm_apply (a : A) : (equiv A).symm a = ofAdd a := by rfl

/-- Additive group structure on `TrivialSkewRightBrace` $A$ inherited from $A$. -/
instance instAddGroup [AddGroup A] : AddGroup (TrivialSkewRightBrace A) where
  zero := ofAdd 0; add x y := ofAdd (x.toAdd + y.toAdd); neg x := ofAdd (-x.toAdd)
  sub x y := ofAdd (x.toAdd - y.toAdd); nsmul n x := ofAdd (n • x.toAdd)
  zsmul n x := ofAdd (n • x.toAdd); add_assoc x y z := ext (add_assoc x.toAdd y.toAdd z.toAdd)
  zero_add x := ext (zero_add x.toAdd); add_zero x := ext (add_zero x.toAdd)
  neg_add_cancel x := ext (neg_add_cancel x.toAdd)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.toAdd y.toAdd)
  nsmul_zero x := ext (zero_nsmul x.toAdd); nsmul_succ n x := ext (succ_nsmul x.toAdd n)
  zsmul_zero' x := ext (zero_zsmul x.toAdd)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toAdd)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toAdd)

/-- Multiplicative group structure on `TrivialSkewRightBrace` $A$ where $x \cdot y = x + y$. -/
instance instGroup [AddGroup A] : Group (TrivialSkewRightBrace A) where
  one := ofAdd 0; mul x y := ofAdd (x.toAdd + y.toAdd); inv x := ofAdd (-x.toAdd)
  mul_assoc x y z := ext (add_assoc x.toAdd y.toAdd z.toAdd); one_mul x := ext (zero_add x.toAdd)
  mul_one x := ext (add_zero x.toAdd); inv_mul_cancel x := ext (neg_add_cancel x.toAdd)

/-- Extracting `toAdd` of `0` in `TrivialSkewRightBrace A` gives `0`. -/
@[simp, grind =] theorem toAdd_zero [AddGroup A] : (0 : TrivialSkewRightBrace A).toAdd = 0 := rfl

/-- Extracting `toAdd` of `1` in `TrivialSkewRightBrace A` gives `0`. -/
@[grind =] theorem toAdd_one [AddGroup A] : (1 : TrivialSkewRightBrace A).toAdd = 0 := rfl

/-- Extracting `toAdd` of `x + y` in `TrivialSkewRightBrace A`. -/
@[simp, grind =]
theorem toAdd_add [AddGroup A] (x y : TrivialSkewRightBrace A) :
    (x + y).toAdd = x.toAdd + y.toAdd := rfl

/-- Extracting `toAdd` of `-x` in `TrivialSkewRightBrace A`. -/
@[simp, grind =]
theorem toAdd_neg [AddGroup A] (x : TrivialSkewRightBrace A) : (-x).toAdd = -x.toAdd := rfl

/-- Extracting `toAdd` of `x - y` in `TrivialSkewRightBrace A`. -/
@[simp, grind =]
theorem toAdd_sub [AddGroup A] (x y : TrivialSkewRightBrace A) :
    (x - y).toAdd = x.toAdd - y.toAdd := rfl

/-- Extracting `toAdd` of `x * y` in `TrivialSkewRightBrace A`. -/
@[simp, grind =]
theorem toAdd_mul [AddGroup A] (x y : TrivialSkewRightBrace A) :
    (x * y).toAdd = x.toAdd + y.toAdd := rfl

/-- Extracting `toAdd` of `x⁻¹` in `TrivialSkewRightBrace A`. -/
@[simp, grind =]
theorem toAdd_inv [AddGroup A] (x : TrivialSkewRightBrace A) : x⁻¹.toAdd = -x.toAdd := rfl

/-- Any additive group $A$ becomes a trivial skew right brace under $a \cdot b = a + b$. -/
instance instSkewRightBrace [AddGroup A] : SkewRightBrace (TrivialSkewRightBrace A) where
  add_mul x y z := ext (by
    simp only [toAdd_mul, toAdd_add, toAdd_sub, add_assoc, add_sub_cancel_right])

/-- `TrivialSkewRightBrace` $A$ satisfies `SkewRightBrace.IsTrivial`. -/
instance instIsTrivial [AddGroup A] : SkewRightBrace.IsTrivial (TrivialSkewRightBrace A) :=
  ⟨fun _ _ ↦ ext rfl⟩

/-- If $A$ is nontrivial, then so is `TrivialSkewRightBrace A`. -/
instance instNontrivial [Nontrivial A] : Nontrivial (TrivialSkewRightBrace A) :=
  (equiv A).symm.injective.nontrivial

/-- If $A$ is a `Fintype`, then so is `TrivialSkewRightBrace A`. -/
instance instFintype [Fintype A] : Fintype (TrivialSkewRightBrace A) :=
  Fintype.ofEquiv A (equiv A).symm

/-- If $A$ is finite, then so is `TrivialSkewRightBrace A`. -/
instance instFinite [Finite A] : Finite (TrivialSkewRightBrace A) :=
  Finite.of_equiv A (equiv A).symm

end TrivialSkewRightBrace

namespace SkewRightBrace

variable {A : Type*} [SkewRightBrace A]

variable (A) in
/-- A skew right brace $A$ is a **bi-skew brace** (`SkewRightBrace.IsBiSkewBrace A`) if
$(a \cdot b) + c = (a + c) \cdot c^{-1} \cdot (b + c)$ for all $a, b, c \in A$. -/
class IsBiSkewBrace : Prop where
  /-- Dual skew right distributivity: $(a \cdot b) + c = (a + c) \cdot c^{-1} \cdot (b + c)$. -/
  mul_add_right : ∀ a b c : A, a * b + c = (a + c) * c⁻¹ * (b + c)

variable (A) in
/-- Logical characterization of `SkewRightBrace.IsBiSkewBrace`. -/
@[simp, grind =]
theorem isBiSkewBrace_iff :
    IsBiSkewBrace A ↔ ∀ a b c : A, a * b + c = (a + c) * c⁻¹ * (b + c) :=
  ⟨fun h ↦ h.mul_add_right, fun h ↦ ⟨h⟩⟩

/-- Wrapper `SkewRightBrace.SwappedOps A` swapping $+$ and $\cdot$ ($x +_s y = x \cdot y$ and
$x \cdot_s y = x + y$). -/
structure SwappedOps (A : Type*) where
  /-- Wrap an element of $A$ into `SwappedOps` $A$. -/
  of ::
  /-- Extract the underlying element of $A$ from `SwappedOps` $A$. -/
  val : A

namespace SwappedOps

variable {B : Type*}

/-- Extensionality for `SkewRightBrace.SwappedOps` $B$. -/
@[ext]
theorem ext {x y : SwappedOps B} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

variable (B) in
/-- Equivalence between `SwappedOps` $B$ and $B$. -/
def equiv : SwappedOps B ≃ B := ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (B) in
/-- Definitional equality for `SwappedOps.equiv`. -/
theorem equiv_def : equiv B = ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

/-- Evaluating `SwappedOps.equiv B` extracts `val`. -/
@[simp, grind =] theorem equiv_apply (x : SwappedOps B) : equiv B x = x.val := by rfl

/-- Evaluating `(SwappedOps.equiv B).symm` wraps an element via `of`. -/
@[simp, grind =] theorem equiv_symm_apply (b : B) : (equiv B).symm b = of b := by rfl

/-- Unwrapping `SwappedOps.of b` returns `b`. -/
@[simp] theorem val_of (b : B) : (of b).val = b := rfl

/-- Wrapping `x.val` recovers `x`. -/
@[simp] theorem of_val (x : SwappedOps B) : of x.val = x := rfl

/-- Additive group structure on `SwappedOps` $B$ given by multiplication in $B$. -/
instance instAddGroup [Group B] : AddGroup (SwappedOps B) where
  zero := of 1; add x y := of (x.val * y.val); neg x := of x.val⁻¹
  sub x y := of (x.val * y.val⁻¹); nsmul n x := of (x.val ^ n); zsmul n x := of (x.val ^ n)
  add_assoc x y z := ext (mul_assoc x.val y.val z.val)
  zero_add x := ext (one_mul x.val); add_zero x := ext (mul_one x.val)
  neg_add_cancel x := ext (inv_mul_cancel x.val); sub_eq_add_neg _ _ := rfl
  nsmul_zero x := ext (pow_zero x.val); nsmul_succ n x := ext (pow_succ x.val n)
  zsmul_zero' x := ext (zpow_zero x.val)
  zsmul_succ' n x := ext (by
    change x.val ^ (n.succ : ℤ) = x.val ^ (n : ℤ) * x.val
    rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, zpow_add_one])
  zsmul_neg' n x := ext (by
    change x.val ^ Int.negSucc n = (x.val ^ ((n.succ : ℕ) : ℤ))⁻¹
    rw [zpow_negSucc, zpow_natCast])

/-- Multiplicative group structure on `SwappedOps` $B$ given by addition in $B$. -/
instance instGroup [AddGroup B] : Group (SwappedOps B) where
  one := of 0; mul x y := of (x.val + y.val); inv x := of (-x.val)
  mul_assoc x y z := ext (add_assoc x.val y.val z.val)
  one_mul x := ext (zero_add x.val); mul_one x := ext (add_zero x.val)
  inv_mul_cancel x := ext (neg_add_cancel x.val)

/-- Extracting `val` of `0` in `SwappedOps B` gives `1`. -/
@[simp, grind =] theorem val_zero [Group B] : (0 : SwappedOps B).val = 1 := rfl

/-- Extracting `val` of `1` in `SwappedOps B` gives `0`. -/
@[grind =] theorem val_one [AddGroup B] : (1 : SwappedOps B).val = 0 := rfl

/-- Extracting `val` of `x + y` in `SwappedOps B` gives `x.val * y.val`. -/
@[simp, grind =]
theorem val_add [Group B] (x y : SwappedOps B) : (x + y).val = x.val * y.val := rfl

/-- Extracting `val` of `-x` in `SwappedOps B` gives `x.val⁻¹`. -/
@[simp, grind =] theorem val_neg [Group B] (x : SwappedOps B) : (-x).val = x.val⁻¹ := rfl

/-- Extracting `val` of `x - y` in `SwappedOps B` gives `x.val * y.val⁻¹`. -/
@[simp, grind =]
theorem val_sub [Group B] (x y : SwappedOps B) : (x - y).val = x.val * y.val⁻¹ := rfl

/-- Extracting `val` of `x * y` in `SwappedOps B` gives `x.val + y.val`. -/
@[simp, grind =]
theorem val_mul [AddGroup B] (x y : SwappedOps B) : (x * y).val = x.val + y.val := rfl

/-- Extracting `val` of `x⁻¹` in `SwappedOps B` gives `-x.val`. -/
@[simp, grind =] theorem val_inv [AddGroup B] (x : SwappedOps B) : x⁻¹.val = -x.val := rfl

/-- A bi-skew right brace $B$ induces a skew right brace structure on `SwappedOps` $B$. -/
instance instSkewRightBrace [SkewRightBrace B] [IsBiSkewBrace B] :
    SkewRightBrace (SwappedOps B) where
  add_mul x y z := ext (IsBiSkewBrace.mul_add_right x.val y.val z.val)

/-- Swapping the operations of a bi-skew right brace yields a bi-skew right brace. -/
instance instIsBiSkewBrace [SkewRightBrace B] [IsBiSkewBrace B] :
    IsBiSkewBrace (SwappedOps B) where
  mul_add_right x y z := ext (by
    simp only [val_add, val_mul, val_inv]
    rw [SkewRightBrace.add_mul x.val y.val z.val, sub_eq_add_neg])

/-- If $B$ is nontrivial, then so is `SwappedOps B`. -/
instance instNontrivial [Nontrivial B] : Nontrivial (SwappedOps B) :=
  (equiv B).symm.injective.nontrivial

/-- If $B$ is a `Fintype`, then so is `SwappedOps B`. -/
instance instFintype [Fintype B] : Fintype (SwappedOps B) := Fintype.ofEquiv B (equiv B).symm

/-- If $B$ is finite, then so is `SwappedOps B`. -/
instance instFinite [Finite B] : Finite (SwappedOps B) := Finite.of_equiv B (equiv B).symm

end SwappedOps

/-- `IsBiSkewBrace A` holds iff `SwappedOps A` satisfies the skew right distributivity law. -/
theorem isBiSkewBrace_iff_add_mul_swappedOps :
    IsBiSkewBrace A ↔ ∀ x y z : SwappedOps A, (x + y) * z = x * z - z + y * z := by
  rw [isBiSkewBrace_iff]
  refine ⟨fun h x y z ↦ SwappedOps.ext (h x.val y.val z.val), fun h a b c ↦ ?_⟩
  exact congrArg SwappedOps.val (h (SwappedOps.of a) (SwappedOps.of b) (SwappedOps.of c))

/-- `IsBiSkewBrace A` holds iff the swapped group structures on `SwappedOps A` form a
`SkewRightBrace`. -/
theorem isBiSkewBrace_iff_skewRightBrace_swappedOps :
    IsBiSkewBrace A ↔
      ∃ inst : SkewRightBrace (SwappedOps A),
        inst.toAddGroup = SwappedOps.instAddGroup ∧ inst.toGroup = SwappedOps.instGroup := by
  refine ⟨fun h ↦ ⟨@SwappedOps.instSkewRightBrace A _ h, rfl, rfl⟩, ?_⟩
  rintro ⟨inst, hAdd, hMul⟩
  refine isBiSkewBrace_iff_add_mul_swappedOps.mpr fun x y z ↦ ?_
  have hlaw := @SkewRightBrace.add_mul (SwappedOps A) inst x y z
  rw [hAdd, hMul] at hlaw
  exact hlaw

/-- Every trivial skew right brace is a bi-skew brace. -/
theorem IsTrivial.isBiSkewBrace (h : IsTrivial A) : IsBiSkewBrace A := by
  refine (isBiSkewBrace_iff A).mpr fun a b c ↦ ?_
  have hmul : ∀ x y : A, x * y = x + y := h.mul_eq_add
  have hinv : c⁻¹ = -c := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hmul c⁻¹ c, inv_mul_cancel, one_eq_zero]
  rw [hmul, hmul, hmul, hinv, add_neg_cancel_right, add_assoc]

/-- Typeclass instance witnessing that every trivial skew right brace is a bi-skew brace. -/
instance (priority := 100) IsTrivial.toIsBiSkewBrace [h : IsTrivial A] : IsBiSkewBrace A :=
  h.isBiSkewBrace

end SkewRightBrace

namespace SkewOpposite

/-- The skew opposite of a bi-skew right brace is a `BiSkewBrace` skew left brace. -/
instance instBiSkewBrace {A : Type*} [SkewRightBrace A] [SkewRightBrace.IsBiSkewBrace A] :
    BiSkewBrace (SkewOpposite A) where
  add_mul x y z := ext (by
    simp only [unop_add, unop_mul, unop_inv]
    rw [SkewRightBrace.IsBiSkewBrace.mul_add_right z.unop y.unop x.unop, mul_assoc])

/-- The skew opposite of any `BiSkewBrace` satisfies `SkewRightBrace.IsBiSkewBrace`. -/
instance instIsBiSkewBrace {A : Type*} [BiSkewBrace A] :
    SkewRightBrace.IsBiSkewBrace (SkewOpposite A) where
  mul_add_right x y z := ext (by
    simp only [unop_add, unop_mul, unop_inv]
    rw [BiSkewBrace.add_mul z.unop y.unop x.unop, mul_assoc])

end SkewOpposite

namespace SkewRightBrace

/-- Any `BiSkewBrace (SkewOpposite A)` extending `SkewOpposite.instSkewLeftBrace` witnesses
`SkewRightBrace.IsBiSkewBrace A`. -/
theorem isBiSkewBrace_of_biSkewBrace_skewOpposite {A : Type*} [SkewRightBrace A]
    (inst : BiSkewBrace (SkewOpposite A))
    (hinst : inst.toSkewLeftBrace = SkewOpposite.instSkewLeftBrace) :
    IsBiSkewBrace A := by
  cases inst with
  | @mk toSL hadd =>
    dsimp only at hinst
    subst hinst
    refine ⟨fun a b c ↦ ?_⟩
    have hlaw := congrArg SkewOpposite.unop
      (hadd (SkewOpposite.of c) (SkewOpposite.of b) (SkewOpposite.of a))
    simp only [SkewOpposite.unop_add, SkewOpposite.unop_mul, SkewOpposite.unop_inv,
      ← mul_assoc] at hlaw
    exact hlaw

/-- A skew right brace $A$ is bi-skew if and only if `SkewOpposite A` admits a `BiSkewBrace`
instance extending `SkewOpposite.instSkewLeftBrace`. -/
theorem isBiSkewBrace_iff_biSkewBrace_skewOpposite {A : Type*} [SkewRightBrace A] :
    IsBiSkewBrace A ↔
      ∃ inst : BiSkewBrace (SkewOpposite A),
        inst.toSkewLeftBrace = SkewOpposite.instSkewLeftBrace :=
  ⟨fun h ↦ ⟨@SkewOpposite.instBiSkewBrace A _ h, rfl⟩,
    fun ⟨inst, hinst⟩ ↦ isBiSkewBrace_of_biSkewBrace_skewOpposite inst hinst⟩

/-- The skew opposite of any `BiSkewBrace` satisfies `SkewRightBrace.IsBiSkewBrace`. -/
theorem isBiSkewBrace_skewOpposite_of_biSkewBrace {A : Type*} [BiSkewBrace A] :
    IsBiSkewBrace (SkewOpposite A) :=
  SkewOpposite.instIsBiSkewBrace

/-- For any skew left brace $A$, `SkewOpposite A` satisfies `SkewRightBrace.IsBiSkewBrace` if and
only if $A$ admits a `BiSkewBrace` structure extending the given `SkewLeftBrace A` instance. -/
theorem isBiSkewBrace_skewOpposite_iff_biSkewBrace {A : Type*} [instSL : SkewLeftBrace A] :
    IsBiSkewBrace (SkewOpposite A) ↔
      ∃ inst : BiSkewBrace A, inst.toSkewLeftBrace = instSL := by
  refine ⟨fun h ↦ ⟨⟨fun a b c ↦ ?_⟩, rfl⟩, ?_⟩
  · have hlaw := congrArg SkewOpposite.unop
      (h.mul_add_right (SkewOpposite.of c) (SkewOpposite.of b) (SkewOpposite.of a))
    simp only [SkewOpposite.unop_add, SkewOpposite.unop_mul, SkewOpposite.unop_inv,
      ← mul_assoc] at hlaw
    exact hlaw
  · rintro ⟨inst, hinst⟩
    cases inst with
    | @mk toSL hadd =>
      dsimp only at hinst
      subst hinst
      exact @SkewOpposite.instIsBiSkewBrace A (@BiSkewBrace.mk A toSL hadd)

/-- Canonical additive group isomorphism $A \simeq_+ (A^{\mathrm{op}})^{\mathrm{op}}$ from a skew
right brace $A$ to `SkewLeftBrace.Opposite (SkewOpposite A)`, reversing multiplication. -/
def toSkewLeftBraceOpposite {A : Type*} [SkewRightBrace A] :
    A ≃+ SkewLeftBrace.Opposite (SkewOpposite A) where
  toFun a := SkewLeftBrace.Opposite.op (SkewOpposite.of a)
  invFun x := x.unop.unop
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

section ToSkewLeftBraceOppositeAPI

variable {A : Type*} [SkewRightBrace A]

variable (A) in
/-- Definitional equality for `SkewRightBrace.toSkewLeftBraceOpposite`. -/
theorem toSkewLeftBraceOpposite_def :
    (toSkewLeftBraceOpposite : A ≃+ SkewLeftBrace.Opposite (SkewOpposite A)) =
      { toFun := fun a ↦ SkewLeftBrace.Opposite.op (SkewOpposite.of a)
        invFun := fun x ↦ x.unop.unop
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl } := by
  rfl

/-- Applying `SkewRightBrace.toSkewLeftBraceOpposite` wraps into `Opposite.op ∘ SkewOpposite.of`.
-/
@[grind =]
theorem toSkewLeftBraceOpposite_apply (a : A) :
    toSkewLeftBraceOpposite a = SkewLeftBrace.Opposite.op (SkewOpposite.of a) := by rfl

/-- Applying `(SkewRightBrace.toSkewLeftBraceOpposite).symm` unwraps twice. -/
@[simp, grind =]
theorem toSkewLeftBraceOpposite_symm_apply
    (x : SkewLeftBrace.Opposite (SkewOpposite A)) :
    (toSkewLeftBraceOpposite : A ≃+ SkewLeftBrace.Opposite (SkewOpposite A)).symm x =
      x.unop.unop := by rfl

/-- `SkewRightBrace.toSkewLeftBraceOpposite` is a multiplicative anti-homomorphism. -/
@[simp, grind =]
theorem toSkewLeftBraceOpposite_mul (a b : A) :
    toSkewLeftBraceOpposite (a * b) =
      toSkewLeftBraceOpposite b * toSkewLeftBraceOpposite a := by rfl

/-- `SkewRightBrace.toSkewLeftBraceOpposite` preserves multiplicative inverses. -/
@[simp, grind =]
theorem toSkewLeftBraceOpposite_inv (a : A) :
    toSkewLeftBraceOpposite a⁻¹ = (toSkewLeftBraceOpposite a)⁻¹ := by rfl

/-- Relationship between `SkewRightBrace.gammaFun` on $A$ and `SkewLeftBrace.lambdaFun` on
`SkewLeftBrace.Opposite (SkewOpposite A)`: they agree up to additive conjugation by
`toSkewLeftBraceOpposite b`. -/
@[grind =]
theorem toSkewLeftBraceOpposite_gammaFun (b a : A) :
    toSkewLeftBraceOpposite (gammaFun b a) =
      toSkewLeftBraceOpposite b +
        SkewLeftBrace.lambdaFun (toSkewLeftBraceOpposite b) (toSkewLeftBraceOpposite a) -
      toSkewLeftBraceOpposite b := by
  apply SkewLeftBrace.Opposite.ext
  apply SkewOpposite.ext
  rw [SkewLeftBrace.Opposite.unop_sub, SkewLeftBrace.Opposite.unop_add,
    SkewLeftBrace.Opposite.lambdaFun_eq]
  simp only [toSkewLeftBraceOpposite_apply, SkewLeftBrace.Opposite.unop_op]
  rw [sub_add_cancel, SkewOpposite.unop_add, SkewOpposite.unop_neg, SkewOpposite.unop_mul,
    SkewOpposite.unop_of, SkewOpposite.unop_of, gammaFun_apply, sub_eq_add_neg]

/-- Evaluation of `SkewLeftBrace.lambdaFun` on `SkewLeftBrace.Opposite (SkewOpposite A)` in
terms of `SkewRightBrace.gammaFun`. -/
theorem lambdaFun_toSkewLeftBraceOpposite (b a : A) :
    SkewLeftBrace.lambdaFun (toSkewLeftBraceOpposite b) (toSkewLeftBraceOpposite a) =
      -(toSkewLeftBraceOpposite b) + toSkewLeftBraceOpposite (gammaFun b a) +
        toSkewLeftBraceOpposite b := by
  simp only [toSkewLeftBraceOpposite_gammaFun, sub_eq_add_neg, add_assoc, neg_add_cancel,
    add_zero, neg_add_cancel_left]

/-- When addition on $A$ is commutative, `toSkewLeftBraceOpposite` intertwines
`SkewRightBrace.gammaFun` directly with `SkewLeftBrace.lambdaFun`. -/
theorem toSkewLeftBraceOpposite_gammaFun_of_addComm (hcomm : ∀ x y : A, x + y = y + x)
    (b a : A) :
    toSkewLeftBraceOpposite (gammaFun b a) =
      SkewLeftBrace.lambdaFun (toSkewLeftBraceOpposite b) (toSkewLeftBraceOpposite a) := by
  apply SkewLeftBrace.Opposite.ext
  apply SkewOpposite.ext
  rw [SkewLeftBrace.Opposite.lambdaFun_eq]
  simp only [toSkewLeftBraceOpposite_apply, SkewLeftBrace.Opposite.unop_op]
  rw [SkewOpposite.unop_sub, SkewOpposite.unop_mul, SkewOpposite.unop_of,
    SkewOpposite.unop_of, gammaFun_apply, hcomm (-b) (a * b), sub_eq_add_neg]

end ToSkewLeftBraceOppositeAPI

end SkewRightBrace

end TrivialAndBiSkew

section SkewRightBraceMorphisms

/-- A bundled **skew right brace homomorphism** $A \to B$ preserving both $+$ and $\cdot$. -/
@[ext]
structure SkewRightBraceHom (A B : Type*) [SkewRightBrace A] [SkewRightBrace B] extends
    A →+ B, A →* B

/-- Reinterpret a `SkewRightBraceHom` as an `AddMonoidHom`. -/
add_decl_doc SkewRightBraceHom.toAddMonoidHom

/-- Reinterpret a `SkewRightBraceHom` as a `MonoidHom`. -/
add_decl_doc SkewRightBraceHom.toMonoidHom

namespace SkewRightBraceHom

variable {A B C D : Type*} [SkewRightBrace A] [SkewRightBrace B] [SkewRightBrace C]
  [SkewRightBrace D]

/-- `SkewRightBraceHom A B` is a bundled function type from $A$ to $B$. -/
instance instFunLike : FunLike (SkewRightBraceHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- Every `SkewRightBraceHom A B` is an additive monoid homomorphism. -/
instance instAddMonoidHomClass : AddMonoidHomClass (SkewRightBraceHom A B) A B where
  map_add f := f.map_add'; map_zero f := f.map_zero'

/-- Every `SkewRightBraceHom A B` is a multiplicative monoid homomorphism. -/
instance instMonoidHomClass : MonoidHomClass (SkewRightBraceHom A B) A B where
  map_mul f := f.map_mul'; map_one f := f.map_one'

/-- Coercing a `SkewRightBraceHom` to `AddMonoidHom` and applying agrees with direct
application. -/
@[simp, grind =]
theorem toAddMonoidHom_apply (f : SkewRightBraceHom A B) (x : A) :
    f.toAddMonoidHom x = f x := by rfl

/-- Coercing a `SkewRightBraceHom` to `MonoidHom` and applying agrees with direct
application. -/
@[simp, grind =]
theorem toMonoidHom_apply (f : SkewRightBraceHom A B) (x : A) :
    f.toMonoidHom x = f x := by rfl

/-- Every skew right brace homomorphism intertwines `SkewRightBrace.gammaFun`. -/
@[grind =]
theorem map_gammaFun (f : SkewRightBraceHom A B) (b a : A) :
    f (SkewRightBrace.gammaFun b a) = SkewRightBrace.gammaFun (f b) (f a) := by
  rw [SkewRightBrace.gammaFun_apply, SkewRightBrace.gammaFun_apply, map_sub, map_mul]

variable (A) in
/-- The identity homomorphism of a skew right brace $A$. -/
def id : SkewRightBraceHom A A where
  toFun a := a; map_zero' := rfl; map_add' _ _ := rfl; map_one' := rfl; map_mul' _ _ := rfl

variable (A) in
/-- Definitional equality for `SkewRightBraceHom.id`. -/
theorem id_def :
    SkewRightBraceHom.id A =
      { toFun := fun a ↦ a
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl } := by
  rfl

/-- Evaluation of `SkewRightBraceHom.id`. -/
@[simp, grind =] theorem id_apply (a : A) : SkewRightBraceHom.id A a = a := by rfl

/-- Composition of skew right brace homomorphisms $g : B \to C$ and $f : A \to B$. -/
def comp (g : SkewRightBraceHom B C) (f : SkewRightBraceHom A B) : SkewRightBraceHom A C where
  toFun a := g (f a)
  map_zero' := by rw [map_zero, map_zero]
  map_add' a b := by rw [map_add, map_add]
  map_one' := by rw [map_one, map_one]
  map_mul' a b := by rw [map_mul, map_mul]

/-- Definitional equality for `SkewRightBraceHom.comp`. -/
theorem comp_def (g : SkewRightBraceHom B C) (f : SkewRightBraceHom A B) :
    g.comp f =
      { toFun := fun a ↦ g (f a)
        map_zero' := by rw [map_zero, map_zero]
        map_add' := fun a b ↦ by rw [map_add, map_add]
        map_one' := by rw [map_one, map_one]
        map_mul' := fun a b ↦ by rw [map_mul, map_mul] } := by
  rfl

/-- Evaluation of a composite skew right brace homomorphism. -/
@[simp, grind =]
theorem comp_apply (g : SkewRightBraceHom B C) (f : SkewRightBraceHom A B) (a : A) :
    (g.comp f) a = g (f a) := by rfl

/-- Right identity law for composition of skew right brace homomorphisms. -/
@[simp, grind =]
theorem comp_id (f : SkewRightBraceHom A B) : f.comp (SkewRightBraceHom.id A) = f :=
  DFunLike.ext _ _ fun _ ↦ by rfl

/-- Left identity law for composition of skew right brace homomorphisms. -/
@[simp, grind =]
theorem id_comp (f : SkewRightBraceHom A B) : (SkewRightBraceHom.id B).comp f = f :=
  DFunLike.ext _ _ fun _ ↦ by rfl

/-- Associativity of composition of skew right brace homomorphisms. -/
theorem comp_assoc (h : SkewRightBraceHom C D) (g : SkewRightBraceHom B C)
    (f : SkewRightBraceHom A B) : h.comp (g.comp f) = (h.comp g).comp f :=
  DFunLike.ext _ _ fun _ ↦ by rfl

/-- The underlying `AddMonoidHom` of a composite is the composite of the underlying
`AddMonoidHom`s. -/
@[simp, grind =]
theorem toAddMonoidHom_comp (g : SkewRightBraceHom B C) (f : SkewRightBraceHom A B) :
    (g.comp f).toAddMonoidHom = g.toAddMonoidHom.comp f.toAddMonoidHom := by rfl

/-- The underlying `MonoidHom` of a composite is the composite of the underlying
`MonoidHom`s. -/
@[simp, grind =]
theorem toMonoidHom_comp (g : SkewRightBraceHom B C) (f : SkewRightBraceHom A B) :
    (g.comp f).toMonoidHom = g.toMonoidHom.comp f.toMonoidHom := by rfl

end SkewRightBraceHom

/-- A bundled **skew right brace isomorphism** $A \simeq B$ preserving both $+$ and $\cdot$. -/
structure SkewRightBraceEquiv (A B : Type*) [SkewRightBrace A] [SkewRightBrace B] extends
    A ≃+ B, A ≃* B

/-- Reinterpret a `SkewRightBraceEquiv` as an `AddEquiv`. -/
add_decl_doc SkewRightBraceEquiv.toAddEquiv

/-- Reinterpret a `SkewRightBraceEquiv` as a `MulEquiv`. -/
add_decl_doc SkewRightBraceEquiv.toMulEquiv

namespace SkewRightBraceEquiv

variable {A B C : Type*} [SkewRightBrace A] [SkewRightBrace B] [SkewRightBrace C]

/-- `EquivLike` instance for skew right brace isomorphisms. -/
instance instEquivLike : EquivLike (SkewRightBraceEquiv A B) A B where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact AddEquiv.ext (congr_fun h₁)

/-- Every `SkewRightBraceEquiv` is an additive equivalence. -/
instance instAddEquivClass : AddEquivClass (SkewRightBraceEquiv A B) A B where
  map_add e := e.map_add'

/-- Every `SkewRightBraceEquiv` is a multiplicative equivalence. -/
instance instMulEquivClass : MulEquivClass (SkewRightBraceEquiv A B) A B where
  map_mul e := e.map_mul'

/-- Extensionality for skew right brace isomorphisms. -/
@[ext]
theorem ext {e₁ e₂ : SkewRightBraceEquiv A B} (h : ∀ a : A, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercing a `SkewRightBraceEquiv` to `AddEquiv` and applying agrees with direct
application. -/
@[simp, grind =]
theorem toAddEquiv_apply (e : SkewRightBraceEquiv A B) (a : A) : e.toAddEquiv a = e a := by rfl

/-- Coercing a `SkewRightBraceEquiv` to `MulEquiv` and applying agrees with direct
application. -/
@[simp, grind =]
theorem toMulEquiv_apply (e : SkewRightBraceEquiv A B) (a : A) : e.toMulEquiv a = e a := by rfl

/-- Underlying `SkewRightBraceHom` of a skew right brace isomorphism. -/
def toSkewRightBraceHom (e : SkewRightBraceEquiv A B) : SkewRightBraceHom A B where
  toFun := e; map_zero' := _root_.map_zero e; map_add' := _root_.map_add e
  map_one' := _root_.map_one e; map_mul' := _root_.map_mul e

/-- Definitional equality for `SkewRightBraceEquiv.toSkewRightBraceHom`. -/
theorem toSkewRightBraceHom_def (e : SkewRightBraceEquiv A B) :
    e.toSkewRightBraceHom =
      { toFun := e
        map_zero' := _root_.map_zero e
        map_add' := _root_.map_add e
        map_one' := _root_.map_one e
        map_mul' := _root_.map_mul e } := by
  rfl

/-- Applying `SkewRightBraceEquiv.toSkewRightBraceHom` agrees with direct application. -/
@[simp, grind =]
theorem toSkewRightBraceHom_apply (e : SkewRightBraceEquiv A B) (a : A) :
    e.toSkewRightBraceHom a = e a := by rfl

/-- Every skew right brace isomorphism intertwines `SkewRightBrace.gammaFun`. -/
@[grind =]
theorem map_gammaFun (e : SkewRightBraceEquiv A B) (b a : A) :
    e (SkewRightBrace.gammaFun b a) = SkewRightBrace.gammaFun (e b) (e a) :=
  e.toSkewRightBraceHom.map_gammaFun b a

variable (A) in
/-- Identity skew right brace isomorphism on $A$. -/
def refl : SkewRightBraceEquiv A A where toAddEquiv := AddEquiv.refl A; map_mul' _ _ := rfl

variable (A) in
/-- Definitional equality for `SkewRightBraceEquiv.refl`. -/
theorem refl_def :
    SkewRightBraceEquiv.refl A =
      { toAddEquiv := AddEquiv.refl A
        map_mul' := fun _ _ ↦ rfl } := by
  rfl

/-- Evaluation of `SkewRightBraceEquiv.refl`. -/
@[simp, grind =] theorem refl_apply (a : A) : SkewRightBraceEquiv.refl A a = a := by rfl

/-- Inverse of a skew right brace isomorphism $e : A \simeq B$. -/
def symm (e : SkewRightBraceEquiv A B) : SkewRightBraceEquiv B A where
  toAddEquiv := e.toAddEquiv.symm; map_mul' := e.toMulEquiv.symm.map_mul'

/-- Definitional equality for `SkewRightBraceEquiv.symm`. -/
theorem symm_def (e : SkewRightBraceEquiv A B) :
    e.symm =
      { toAddEquiv := e.toAddEquiv.symm
        map_mul' := e.toMulEquiv.symm.map_mul' } := by
  rfl

/-- Applying the inverse of `e.toAddEquiv` agrees with `e.symm`. -/
@[simp, grind =]
theorem toAddEquiv_symm_apply (e : SkewRightBraceEquiv A B) (b : B) :
    e.toAddEquiv.symm b = e.symm b := by rfl

/-- Applying the inverse of `e.toMulEquiv` agrees with `e.symm`. -/
@[grind =]
theorem toMulEquiv_symm_apply (e : SkewRightBraceEquiv A B) (b : B) :
    e.toMulEquiv.symm b = e.symm b := by rfl

/-- Applying a `SkewRightBraceEquiv` after its inverse yields the identity. -/
@[simp, grind =]
theorem apply_symm_apply (e : SkewRightBraceEquiv A B) (b : B) : e (e.symm b) = b :=
  e.toAddEquiv.apply_symm_apply b

/-- Applying the inverse of a `SkewRightBraceEquiv` after the equivalence yields the identity. -/
@[simp, grind =]
theorem symm_apply_apply (e : SkewRightBraceEquiv A B) (a : A) : e.symm (e a) = a :=
  e.toAddEquiv.symm_apply_apply a

/-- Double inverse of a `SkewRightBraceEquiv` recovers the original isomorphism. -/
@[simp, grind =]
theorem symm_symm (e : SkewRightBraceEquiv A B) : e.symm.symm = e := ext fun _ ↦ by rfl

/-- Composition of skew right brace isomorphisms $e_1 : A \simeq B$ and $e_2 : B \simeq C$. -/
def trans (e₁ : SkewRightBraceEquiv A B) (e₂ : SkewRightBraceEquiv B C) :
    SkewRightBraceEquiv A C where
  toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
  map_mul' := (e₁.toMulEquiv.trans e₂.toMulEquiv).map_mul'

/-- Definitional equality for `SkewRightBraceEquiv.trans`. -/
theorem trans_def (e₁ : SkewRightBraceEquiv A B) (e₂ : SkewRightBraceEquiv B C) :
    e₁.trans e₂ =
      { toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
        map_mul' := (e₁.toMulEquiv.trans e₂.toMulEquiv).map_mul' } := by
  rfl

/-- Evaluation of a composite skew right brace isomorphism. -/
@[simp, grind =]
theorem trans_apply (e₁ : SkewRightBraceEquiv A B) (e₂ : SkewRightBraceEquiv B C) (a : A) :
    (e₁.trans e₂) a = e₂ (e₁ a) := by rfl

/-- Evaluation of the inverse of a composite skew right brace isomorphism. -/
@[simp, grind =]
theorem trans_symm_apply (e₁ : SkewRightBraceEquiv A B) (e₂ : SkewRightBraceEquiv B C) (c : C) :
    (e₁.trans e₂).symm c = e₁.symm (e₂.symm c) := by rfl

/-- Construct a `SkewRightBraceEquiv` from a bijective `SkewRightBraceHom`. -/
noncomputable def ofBijective (f : SkewRightBraceHom A B) (hf : Function.Bijective f) :
    SkewRightBraceEquiv A B where
  toAddEquiv := AddEquiv.ofBijective f.toAddMonoidHom hf; map_mul' := f.map_mul'

/-- Definitional equality for `SkewRightBraceEquiv.ofBijective`. -/
theorem ofBijective_def (f : SkewRightBraceHom A B) (hf : Function.Bijective f) :
    ofBijective f hf =
      { toAddEquiv := AddEquiv.ofBijective f.toAddMonoidHom hf
        map_mul' := f.map_mul' } := by
  rfl

/-- Evaluation of `SkewRightBraceEquiv.ofBijective`. -/
@[simp, grind =]
theorem ofBijective_apply (f : SkewRightBraceHom A B) (hf : Function.Bijective f) (a : A) :
    ofBijective f hf a = f a := by rfl

end SkewRightBraceEquiv

end SkewRightBraceMorphisms

section SkewRightBraceWitnesses

/-- Concrete nontrivial non-trivial-brace bi-skew right brace of order $4$ on
$\mathbb{Z}/4\mathbb{Z}$ with cyclic addition modulo $4$ and multiplication
$a \cdot b = (1 + 2 (b \bmod 2)) a + b$ (isomorphic to $C_2 \times C_2$). -/
private structure ZMod4BiSkewBrace where
  /-- Construct an element of `ZMod4BiSkewBrace` from `ZMod 4`. -/
  mk ::
  /-- Underlying residue in `ZMod 4`. -/
  val : ZMod 4
  deriving DecidableEq

namespace ZMod4BiSkewBrace

private theorem ext {x y : ZMod4BiSkewBrace} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private instance instFintype : Fintype ZMod4BiSkewBrace :=
  Fintype.ofEquiv (ZMod 4) ⟨mk, val, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance instNontrivial : Nontrivial ZMod4BiSkewBrace := ⟨⟨mk 0, mk 1, by decide⟩⟩

private instance instAddGroup : AddGroup ZMod4BiSkewBrace where
  zero := mk 0; add x y := mk (x.val + y.val); neg x := mk (-x.val); sub x y := mk (x.val - y.val)
  nsmul n x := mk (n • x.val); zsmul n x := mk (n • x.val)
  add_assoc := (by decide); zero_add := (by decide); add_zero := (by decide)
  neg_add_cancel := (by decide); sub_eq_add_neg := (by decide)
  nsmul_zero x := ext (zero_nsmul x.val); nsmul_succ n x := ext (succ_nsmul x.val n)
  zsmul_zero' x := ext (zero_zsmul x.val)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)

private instance instGroup : Group ZMod4BiSkewBrace where
  one := mk 0
  mul x y := mk ((1 + 2 * ((y.val.val % 2 : ℕ) : ZMod 4)) * x.val + y.val)
  inv x := x
  mul_assoc := (by decide); one_mul := (by decide); mul_one := (by decide)
  inv_mul_cancel := (by decide)

private instance instSkewRightBrace : SkewRightBrace ZMod4BiSkewBrace where add_mul := by decide

private theorem not_isTrivial : ¬ SkewRightBrace.IsTrivial ZMod4BiSkewBrace := by
  intro h; have h1 := h.mul_eq_add (mk 1) (mk 1); revert h1; decide

private instance instIsBiSkewBrace : SkewRightBrace.IsBiSkewBrace ZMod4BiSkewBrace := ⟨by decide⟩

end ZMod4BiSkewBrace

/-- Finite nontrivial skew right brace of order $27$ on $\mathbb{Z}/27\mathbb{Z}$ with addition
modulo $27$ and $a \cdot b = a + b + 3 a b$, which fails to be a bi-skew brace. -/
private structure ZMod27SkewRightBrace where
  /-- Construct an element of `ZMod27SkewRightBrace` from `ZMod 27`. -/
  mk ::
  /-- Underlying residue in `ZMod 27`. -/
  val : ZMod 27
  deriving DecidableEq

namespace ZMod27SkewRightBrace

private theorem ext {x y : ZMod27SkewRightBrace} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

private instance instFintype : Fintype ZMod27SkewRightBrace :=
  Fintype.ofEquiv (ZMod 27) ⟨mk, val, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance instNontrivial : Nontrivial ZMod27SkewRightBrace := ⟨⟨mk 0, mk 1, by decide⟩⟩

private instance instAddGroup : AddGroup ZMod27SkewRightBrace where
  zero := mk 0; add x y := mk (x.val + y.val); neg x := mk (-x.val); sub x y := mk (x.val - y.val)
  nsmul n x := mk (n • x.val); zsmul n x := mk (n • x.val)
  add_assoc x y z := ext (add_assoc x.val y.val z.val)
  zero_add x := ext (zero_add x.val); add_zero x := ext (add_zero x.val)
  neg_add_cancel x := ext (neg_add_cancel x.val)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.val y.val)
  nsmul_zero x := ext (zero_nsmul x.val); nsmul_succ n x := ext (succ_nsmul x.val n)
  zsmul_zero' x := ext (zero_zsmul x.val)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)

private instance instGroup : Group ZMod27SkewRightBrace where
  one := mk 0
  mul x y := mk (x.val + y.val + 3 * x.val * y.val)
  inv x := mk (-x.val + 3 * x.val ^ 2 - 9 * x.val ^ 3)
  mul_assoc x y z := ext (by
    change (x.val + y.val + 3 * x.val * y.val) + z.val +
        3 * (x.val + y.val + 3 * x.val * y.val) * z.val =
      x.val + (y.val + z.val + 3 * y.val * z.val) +
        3 * x.val * (y.val + z.val + 3 * y.val * z.val)
    ring)
  one_mul x := ext (by change 0 + x.val + 3 * 0 * x.val = x.val; ring)
  mul_one x := ext (by change x.val + 0 + 3 * x.val * 0 = x.val; ring)
  inv_mul_cancel x := ext (by
    change (-x.val + 3 * x.val ^ 2 - 9 * x.val ^ 3) + x.val +
        3 * (-x.val + 3 * x.val ^ 2 - 9 * x.val ^ 3) * x.val = 0
    have h27 : (27 : ZMod 27) = 0 := by decide
    calc (-x.val + 3 * x.val ^ 2 - 9 * x.val ^ 3) + x.val +
          3 * (-x.val + 3 * x.val ^ 2 - 9 * x.val ^ 3) * x.val
        = -(27 : ZMod 27) * x.val ^ 4 := by ring
      _ = 0 := by rw [h27, neg_zero, zero_mul])

private instance instSkewRightBrace : SkewRightBrace ZMod27SkewRightBrace where
  add_mul x y z := ext (by
    change (x.val + y.val) + z.val + 3 * (x.val + y.val) * z.val =
      (x.val + z.val + 3 * x.val * z.val) - z.val + (y.val + z.val + 3 * y.val * z.val)
    ring)

private theorem val_add (a b : ZMod27SkewRightBrace) : (a + b).val = a.val + b.val := rfl

private theorem val_mul (a b : ZMod27SkewRightBrace) :
    (a * b).val = a.val + b.val + 3 * a.val * b.val := rfl

private theorem val_inv (a : ZMod27SkewRightBrace) :
    a⁻¹.val = -a.val + 3 * a.val ^ 2 - 9 * a.val ^ 3 := rfl

private theorem not_isBiSkewBrace : ¬ SkewRightBrace.IsBiSkewBrace ZMod27SkewRightBrace := by
  intro h
  have h1 := congrArg val (h.mul_add_right (mk 1) (mk 1) (mk 1))
  simp only [val_add, val_mul, val_inv] at h1
  revert h1; decide

end ZMod27SkewRightBrace

namespace SkewRightBrace

/-- Witness of a trivial skew right brace with non-abelian additive group. -/
theorem exists_nonabelian_trivial_skewRightBrace :
    ∃ (A : Type) (inst : SkewRightBrace A),
      Nontrivial A ∧ @IsTrivial A inst ∧ ∃ x y : A, x + y ≠ y + x := by
  refine ⟨TrivialSkewRightBrace (Additive (Equiv.Perm (Fin 3))), inferInstance, inferInstance,
    inferInstance, ?_⟩
  let s1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨TrivialSkewRightBrace.ofAdd (Additive.ofMul s1),
    TrivialSkewRightBrace.ofAdd (Additive.ofMul s2), ?_⟩
  intro h
  have h0 : (s1 * s2) 0 = (s2 * s1) 0 :=
    congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0)
      (Additive.ofMul.injective (congrArg TrivialSkewRightBrace.toAdd h))
  revert h0; decide

/-- Positive non-vacuity witness: a nontrivial trivial skew right brace. -/
theorem exists_nontrivial_isTrivial :
    ∃ (A : Type) (inst : SkewRightBrace A), Nontrivial A ∧ @IsTrivial A inst :=
  ⟨TrivialSkewRightBrace (Additive (Equiv.Perm (Fin 3))), inferInstance, inferInstance,
    inferInstance⟩

/-- Positive separation witness: a finite nontrivial non-trivial-brace bi-skew brace
on `ZMod 4`. -/
theorem exists_nontrivial_not_isTrivial_isBiSkewBrace :
    ∃ (A : Type) (inst : SkewRightBrace A),
      Finite A ∧ Nontrivial A ∧ ¬ @IsTrivial A inst ∧ @IsBiSkewBrace A inst :=
  ⟨ZMod4BiSkewBrace, inferInstance, inferInstance, inferInstance,
    ZMod4BiSkewBrace.not_isTrivial, ZMod4BiSkewBrace.instIsBiSkewBrace⟩

/-- Negative separation witness: a finite nontrivial skew right brace on `ZMod 27`
not satisfying `SkewRightBrace.IsBiSkewBrace`. -/
theorem exists_nontrivial_not_isBiSkewBrace :
    ∃ (A : Type) (inst : SkewRightBrace A),
      Finite A ∧ Nontrivial A ∧ ¬ @IsBiSkewBrace A inst :=
  ⟨ZMod27SkewRightBrace, inferInstance, inferInstance, inferInstance,
    ZMod27SkewRightBrace.not_isBiSkewBrace⟩

end SkewRightBrace

end SkewRightBraceWitnesses

end SkewBrace
