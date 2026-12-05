module

public import PaperLib.Algebra.YangBaxter.SkewBrace

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Near Braces, Right Distributivity, and Skew Left Brace Retracts

This module develops **near braces** $(B, +, \cdot)$—sets equipped with two (not necessarily
abelian) group structures $(B, +)$ and $(B, \cdot)$ satisfying the near-brace left
distributivity law $a \cdot (b + c) = a \cdot b - a \cdot 0 + a \cdot c$—following
Doikou--Rybołowicz. Unlike skew left braces, near braces do not enforce $0 = 1$.

## Main definitions

- `PaperLib.NearBrace`: near-brace typeclass combining `AddGroup` and `Group` via left
  distributivity $a \cdot (b + c) = a \cdot b - a \cdot 0 + a \cdot c$.
- `PaperLib.NearBrace.IsAbelian`, `PaperLib.NearBrace.IsAbelian.toAddCommGroup`,
  `PaperLib.NearBrace.IsSingular`: abelian and singular near-brace predicates.
- `PaperLib.NearBrace.IsRightDistribAt`: elementwise right distributivity predicate.
- `PaperLib.SkewLeftBrace.toNearBrace`, `PaperLib.NearBrace.toSkewLeftBraceOfOneEqZero`,
  `PaperLib.NearBrace.RetractSkewBrace`: bridges between skew left braces and near braces,
  including the $1$-retract skew left brace $(B, +_1, \cdot)$ with $a +_1 b = a - 1 + b$.
- `PaperLib.NearBraceHom`, `PaperLib.NearBraceEquiv`: bundled homomorphisms and isomorphisms
  of near braces.
- `PaperLib.TrivialNearBrace`: trivial near brace associated to a central element
  $\kappa \in Z(G)$ of a multiplicative group $G$.

## Main results

- `PaperLib.NearBrace.mul_add_iff_mul_sub_add`, `PaperLib.NearBrace.mul_neg`,
  `PaperLib.NearBrace.mul_sub_add`, `PaperLib.NearBrace.mul_sub`: ternary distributivity
  characterization and negation/subtraction identities.
- `PaperLib.NearBrace.IsSingular.add_one_eq_one_add`: centrality of $1$ in $(B, +)$ for
  singular near braces.
- `PaperLib.NearBrace.isRightDistribAt_iff_mul_sub_add`,
  `PaperLib.NearBrace.isRightDistribAt_one`, `PaperLib.NearBrace.IsRightDistribAt.mul`,
  `PaperLib.NearBrace.IsRightDistribAt.inv`: ternary characterization and multiplicative
  subgroup closure of right-distributive elements.
- `PaperLib.NearBrace.RetractSkewBrace.instSkewLeftBrace`,
  `PaperLib.NearBrace.RetractSkewBrace.sub_add_eq_val`: the $1$-retract skew left brace
  structure and preservation of the ternary near-truss operation.
- `PaperLib.TrivialNearBrace.instNearBrace`, `PaperLib.TrivialNearBrace.isSingular`,
  `PaperLib.TrivialNearBrace.zero_ne_one_of_ne_one`: trivial near-brace structure,
  singularity, and separation of $0$ and $1$.
- `PaperLib.NearBrace.exists_nontrivial_nearBrace_zero_ne_one`,
  `PaperLib.NearBrace.exists_nontrivial_isSingular`,
  `PaperLib.NearBrace.exists_nontrivial_not_isSingular`: nontrivial positive and negative
  separation witnesses.

## References

- A. Doikou and B. Rybołowicz, *Near braces and $p$-deformed braided groups*,
  Bull. Lond. Math. Soc. 56 (2024), no. 1, 124–139.
- L. Guarnieri and L. Vendramin, *Skew braces and the Yang--Baxter equation*,
  Math. Comp. 86 (2017), no. 307, 2519–2534.
- W. Rump, *Braces, radical rings, and the quantum Yang--Baxter equation*,
  J. Algebra 307 (2007), no. 1, 153–170.
- J.-H. Lu, M. Yan, and Y.-C. Zhu, *On the set-theoretical Yang--Baxter equation*,
  Duke Math. J. 104 (2000), no. 1, 1–18.
- G. Pilz, *Near-Rings: The Theory and its Applications*, North-Holland (1977).
- C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer-Verlag (1995).
-/

public section

namespace PaperLib

section NearBraceDefs

/-- A **near brace** is a type $B$ equipped with a (not necessarily abelian) additive group
structure $(B, +)$ and a multiplicative group structure $(B, \cdot)$ satisfying the near-brace
left distributivity law $a \cdot (b + c) = a \cdot b - a \cdot 0 + a \cdot c$ for all
$a, b, c \in B$. -/
class NearBrace (B : Type*) [AddGroup B] [Group B] : Prop where
  /-- Near-brace left distributivity law $a \cdot (b + c) = a \cdot b - a \cdot 0 + a \cdot c$. -/
  mul_add : ∀ a b c : B, a * (b + c) = a * b - a * 0 + a * c

namespace NearBrace

section BasicIdentities

private theorem mul_neg_of_mul_add {B : Type*} [AddGroup B] [Mul B]
    (hmul : ∀ a b c : B, a * (b + c) = a * b - a * 0 + a * c) (a b : B) :
    a * (-b) = a * 0 - a * b + a * 0 := by
  have h := hmul a b (-b)
  rw [add_neg_cancel] at h
  have h1 : a * b + (-(a * 0) + a * (-b)) = a * 0 := by
    simpa only [sub_eq_add_neg, add_assoc] using h.symm
  have h2 : -(a * 0) + a * (-b) = -(a * b) + a * 0 := eq_neg_add_of_add_eq h1
  rw [← add_neg_cancel_left (a * 0) (a * (-b)), h2, sub_eq_add_neg, add_assoc]

private theorem mul_sub_add_of_mul_add {B : Type*} [AddGroup B] [Mul B]
    (hmul : ∀ a b c : B, a * (b + c) = a * b - a * 0 + a * c) (a b c d : B) :
    a * (b - c + d) = a * b - a * c + a * d := by
  rw [hmul, sub_eq_add_neg b c, hmul a b (-c), mul_neg_of_mul_add hmul]
  simp only [sub_eq_add_neg, add_assoc, neg_add_cancel_left, add_neg_cancel_left]

/-- Near-brace left distributivity $a \cdot (b + c) = a \cdot b - a \cdot 0 + a \cdot c$ is
equivalent to the ternary distributivity condition
$a \cdot (b - c + d) = a \cdot b - a \cdot c + a \cdot d$ for all $a, b, c, d \in B$. -/
theorem mul_add_iff_mul_sub_add {B : Type*} [AddGroup B] [Mul B] :
    (∀ a b c : B, a * (b + c) = a * b - a * 0 + a * c) ↔
      (∀ a b c d : B, a * (b - c + d) = a * b - a * c + a * d) := by
  refine ⟨mul_sub_add_of_mul_add, fun h a b c ↦ ?_⟩
  have h0 := h a b 0 c
  rwa [sub_zero] at h0

variable {B : Type*} [AddGroup B] [Group B] [NearBrace B]

/-- In any near brace $B$, $a \cdot (-b) = a \cdot 0 - a \cdot b + a \cdot 0$ for all
$a, b \in B$. -/
theorem mul_neg (a b : B) : a * (-b) = a * 0 - a * b + a * 0 :=
  mul_neg_of_mul_add mul_add a b

/-- In any near brace $B$, $a \cdot (b - c + d) = a \cdot b - a \cdot c + a \cdot d$ for all
$a, b, c, d \in B$. -/
theorem mul_sub_add (a b c d : B) : a * (b - c + d) = a * b - a * c + a * d :=
  mul_sub_add_of_mul_add mul_add a b c d

/-- In any near brace $B$, $a \cdot (b - c) = a \cdot b - a \cdot c + a \cdot 0$ for all
$a, b, c \in B$. -/
theorem mul_sub (a b c : B) : a * (b - c) = a * b - a * c + a * 0 := by
  have h := mul_sub_add a b c 0
  rwa [add_zero] at h

end BasicIdentities

section Predicates

section Abelian

variable {B : Type*} [AddGroup B]

variable (B) in
/-- A near brace $B$ is **abelian** if its additive group operation is commutative, i.e.,
$a + b = b + a$ for all $a, b \in B$. -/
@[expose]
def IsAbelian : Prop := ∀ a b : B, a + b = b + a

variable (B) in
/-- Definitional equality for `NearBrace.IsAbelian`. -/
theorem isAbelian_def : IsAbelian B = (∀ a b : B, a + b = b + a) := by rfl

@[grind =]
theorem isAbelian_iff : IsAbelian B ↔ ∀ a b : B, a + b = b + a := by exact Iff.rfl

/-- An abelian near brace inherits a commutative additive group structure `AddCommGroup` $B$. -/
@[expose, instance_reducible]
def IsAbelian.toAddCommGroup (h : IsAbelian B) : AddCommGroup B :=
  { (inferInstance : AddGroup B) with add_comm := h }

end Abelian

section Singular

variable {B : Type*} [AddGroup B] [Group B]

variable (B) in
/-- A near brace $B$ is **singular** if $a - a \cdot 0 = 1$ and $-(a \cdot 0) + a = 1$ for all
$a \in B$. -/
@[expose]
def IsSingular : Prop := ∀ a : B, a - a * 0 = 1 ∧ -(a * 0) + a = 1

variable (B) in
/-- Definitional equality for `NearBrace.IsSingular`. -/
theorem isSingular_def :
    IsSingular B = (∀ a : B, a - a * 0 = 1 ∧ -(a * 0) + a = 1) := by rfl

@[grind =]
theorem isSingular_iff :
    IsSingular B ↔ ∀ a : B, a - a * 0 = 1 ∧ -(a * 0) + a = 1 := by exact Iff.rfl

/-- In any singular near brace $B$, the multiplicative identity $1$ commutes additively with every
element: $a + 1 = 1 + a$ for all $a \in B$. -/
theorem IsSingular.add_one_eq_one_add (h : IsSingular B) (a : B) :
    a + 1 = 1 + a := by
  obtain ⟨hL, hR⟩ := h a
  have h1 : a = 1 + a * 0 := eq_add_of_sub_eq hL
  have h2 : a = a * 0 + 1 := eq_add_of_neg_add_eq hR
  calc
    a + 1 = (1 + a * 0) + 1 := by rw [← h1]
    _ = 1 + (a * 0 + 1) := add_assoc 1 (a * 0) 1
    _ = 1 + a := by rw [← h2]

end Singular

end Predicates

section RightDistrib

variable (B : Type*) [AddGroup B] [Group B]

/-- An element $h$ of a near brace $B$ satisfies **right distributivity** (`IsRightDistribAt B h`)
if $(a + b) \cdot h = a \cdot h - 0 \cdot h + b \cdot h$ for all $a, b \in B$. -/
@[expose]
def IsRightDistribAt (h : B) : Prop := ∀ a b : B, (a + b) * h = a * h - 0 * h + b * h

/-- Definitional equality for `NearBrace.IsRightDistribAt`. -/
theorem isRightDistribAt_def (h : B) :
    IsRightDistribAt B h = (∀ a b : B, (a + b) * h = a * h - 0 * h + b * h) := by rfl

@[grind =]
theorem isRightDistribAt_iff (h : B) :
    IsRightDistribAt B h ↔ ∀ a b : B, (a + b) * h = a * h - 0 * h + b * h := by exact Iff.rfl

variable {B}

private theorem neg_mul_of_isRightDistribAt {h : B} (hh : IsRightDistribAt B h) (b : B) :
    (-b) * h = 0 * h - b * h + 0 * h := by
  have hb := hh b (-b)
  rw [add_neg_cancel] at hb
  have h1 : b * h + (-(0 * h) + (-b) * h) = 0 * h := by
    simpa only [sub_eq_add_neg, add_assoc] using hb.symm
  have h2 : -(0 * h) + (-b) * h = -(b * h) + 0 * h := eq_neg_add_of_add_eq h1
  rw [← add_neg_cancel_left (0 * h) ((-b) * h), h2, sub_eq_add_neg, add_assoc]

/-- Right distributivity at $h \in B$ is equivalent to the ternary identity
$(a - b + c) \cdot h = a \cdot h - b \cdot h + c \cdot h$ for all $a, b, c \in B$. -/
theorem isRightDistribAt_iff_mul_sub_add (h : B) :
    IsRightDistribAt B h ↔ ∀ a b c : B, (a - b + c) * h = a * h - b * h + c * h := by
  constructor
  · intro hh a b c
    rw [hh, sub_eq_add_neg a b, hh a (-b), neg_mul_of_isRightDistribAt hh]
    simp only [sub_eq_add_neg, add_assoc, neg_add_cancel_left, add_neg_cancel_left]
  · intro hh a b
    have h0 := hh a 0 b
    rwa [sub_zero] at h0

/-- The multiplicative identity $1 \in B$ always satisfies right distributivity. -/
theorem isRightDistribAt_one : IsRightDistribAt B 1 := by
  intro a b
  rw [mul_one, mul_one, mul_one, mul_one, sub_zero]

/-- Elements satisfying right distributivity are closed under multiplication. -/
theorem IsRightDistribAt.mul {x y : B} (hx : IsRightDistribAt B x) (hy : IsRightDistribAt B y) :
    IsRightDistribAt B (x * y) := by
  intro a b
  rw [← mul_assoc, hx a b, (isRightDistribAt_iff_mul_sub_add y).mp hy]
  simp only [mul_assoc]

/-- Elements satisfying right distributivity are closed under multiplicative inversion. -/
theorem IsRightDistribAt.inv {x : B} (hx : IsRightDistribAt B x) :
    IsRightDistribAt B x⁻¹ := by
  intro a b
  apply mul_right_cancel (b := x)
  rw [mul_assoc, inv_mul_cancel, mul_one, (isRightDistribAt_iff_mul_sub_add x).mp hx]
  simp only [mul_assoc, inv_mul_cancel, mul_one, sub_zero]

end RightDistrib

end NearBrace

end NearBraceDefs

section SkewBraceBridges

namespace SkewLeftBrace

/-- Every skew left brace $A$ is canonically a near brace with the same additive and
multiplicative group structures. -/
instance (priority := 100) toNearBrace {A : Type*} [_root_.SkewLeftBrace A] : NearBrace A where
  mul_add a b c := by
    rw [_root_.SkewLeftBrace.mul_zero, _root_.SkewLeftBrace.mul_add]

end SkewLeftBrace

namespace NearBrace

/-- Any near brace $B$ in which $1 = 0$ is a skew left brace with the same operations. -/
@[expose, instance_reducible]
def toSkewLeftBraceOfOneEqZero {B : Type*} [AddGroup B] [Group B] [NearBrace B] (h : (1 : B) = 0) :
    _root_.SkewLeftBrace B where
  mul_add a b c := by
    rw [NearBrace.mul_add, ← h, mul_one]

/-- The $1$-**retract skew left brace** associated to a near brace $B$, carrying the shifted
addition $x +_1 y = x - 1 + y$ (with additive identity $1$) and the original multiplication
$x \cdot y$. -/
structure RetractSkewBrace (B : Type*) where
  /-- Wrap an element of $B$ into `NearBrace.RetractSkewBrace` $B$. -/
  of ::
  /-- Extract the underlying element of $B$ from `NearBrace.RetractSkewBrace` $B$. -/
  val : B

namespace RetractSkewBrace

variable {B : Type*}

/-- Extensionality for `NearBrace.RetractSkewBrace` $B$. -/
@[ext]
theorem ext {x y : RetractSkewBrace B} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

variable (B) in
/-- Equivalence between `NearBrace.RetractSkewBrace` $B$ and the underlying type $B$. -/
def equiv : RetractSkewBrace B ≃ B := ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (B) in
/-- Definitional equality for `NearBrace.RetractSkewBrace.equiv`. -/
theorem equiv_def : equiv B = ⟨val, of, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

@[simp, grind =]
theorem equiv_apply (x : RetractSkewBrace B) : equiv B x = x.val := by rfl

@[simp, grind =]
theorem equiv_symm_apply (b : B) : (equiv B).symm b = of b := by rfl

/-- Additive group structure on `NearBrace.RetractSkewBrace` $B$ with $0 = 1_B$,
$x +_1 y = x - 1 + y$, and $-_1 x = 1 - x + 1$. -/
instance instAddGroup [AddGroup B] [One B] : AddGroup (RetractSkewBrace B) where
  zero := of 1
  add x y := of (x.val - 1 + y.val)
  neg x := of (1 - x.val + 1)
  sub x y := of (x.val - y.val + 1)
  nsmul n x := of (1 + (n : ℤ) • (-1 + x.val))
  zsmul n x := of (1 + n • (-1 + x.val))
  add_assoc x y z := ext (by
    change (x.val - 1 + y.val) - 1 + z.val = x.val - 1 + (y.val - 1 + z.val)
    simp only [sub_eq_add_neg, add_assoc])
  zero_add x := ext (by
    change 1 - 1 + x.val = x.val
    rw [sub_self, zero_add])
  add_zero x := ext (by
    change x.val - 1 + 1 = x.val
    rw [sub_add_cancel])
  neg_add_cancel x := ext (by
    change (1 - x.val + 1) - 1 + x.val = 1
    simp only [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero, neg_add_cancel, add_zero])
  sub_eq_add_neg x y := ext (by
    change x.val - y.val + 1 = x.val - 1 + (1 - y.val + 1)
    simp only [sub_eq_add_neg, add_assoc, neg_add_cancel_left])
  nsmul_zero x := ext (by
    change 1 + ((0 : ℕ) : ℤ) • (-1 + x.val) = 1
    simp only [Nat.cast_zero, zero_zsmul, add_zero])
  nsmul_succ n x := ext (by
    change 1 + ((n + 1 : ℕ) : ℤ) • (-1 + x.val) =
      (1 + (n : ℤ) • (-1 + x.val)) - 1 + x.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul, sub_eq_add_neg, add_assoc,
      add_assoc 1 ((n : ℤ) • (-1 + x.val)) (-1 + x.val)])
  zsmul_zero' x := ext (by
    change 1 + (0 : ℤ) • (-1 + x.val) = 1
    simp only [zero_zsmul, add_zero])
  zsmul_succ' n x := ext (by
    change 1 + ((n + 1 : ℕ) : ℤ) • (-1 + x.val) =
      (1 + (n : ℤ) • (-1 + x.val)) - 1 + x.val
    rw [SubNegMonoid.zsmul_succ', sub_eq_add_neg, add_assoc, add_assoc 1])
  zsmul_neg' n x := ext (by
    change 1 + (Int.negSucc n) • (-1 + x.val) =
      1 - (1 + ((n + 1 : ℕ) : ℤ) • (-1 + x.val)) + 1
    rw [SubNegMonoid.zsmul_neg', Nat.succ_eq_add_one, sub_eq_add_neg, neg_add_rev]
    simp only [add_assoc, neg_add_cancel, add_zero])

/-- Multiplicative group structure on `NearBrace.RetractSkewBrace` $B$ inherited from
$(B, \cdot)$. -/
instance instGroup [Group B] : Group (RetractSkewBrace B) where
  one := of 1
  mul x y := of (x.val * y.val)
  inv x := of x.val⁻¹
  mul_assoc x y z := ext (mul_assoc x.val y.val z.val)
  one_mul x := ext (one_mul x.val)
  mul_one x := ext (mul_one x.val)
  inv_mul_cancel x := ext (inv_mul_cancel x.val)

@[simp, grind =]
theorem val_zero [AddGroup B] [One B] : (0 : RetractSkewBrace B).val = 1 := by rfl

@[grind =]
theorem val_one [Group B] : (1 : RetractSkewBrace B).val = 1 := by rfl

@[simp, grind =]
theorem val_add [AddGroup B] [One B] (x y : RetractSkewBrace B) :
    (x + y).val = x.val - 1 + y.val := by rfl

@[simp, grind =]
theorem val_neg [AddGroup B] [One B] (x : RetractSkewBrace B) :
    (-x).val = 1 - x.val + 1 := by rfl

@[simp, grind =]
theorem val_sub [AddGroup B] [One B] (x y : RetractSkewBrace B) :
    (x - y).val = x.val - y.val + 1 := by rfl

@[simp, grind =]
theorem val_mul [Group B] (x y : RetractSkewBrace B) :
    (x * y).val = x.val * y.val := by rfl

@[simp, grind =]
theorem val_inv [Group B] (x : RetractSkewBrace B) :
    x⁻¹.val = x.val⁻¹ := by rfl

/-- For every near brace $B$, the $1$-retract `NearBrace.RetractSkewBrace` $B$ is a skew left
brace. -/
instance instSkewLeftBrace [AddGroup B] [Group B] [NearBrace B] :
    _root_.SkewLeftBrace (RetractSkewBrace B) where
  mul_add x y z := ext (by
    rw [val_mul, val_add, val_add, val_sub, val_mul, val_mul, NearBrace.mul_sub_add, mul_one]
    simp only [sub_eq_add_neg, add_assoc, add_neg_cancel_left])

/-- Ternary near-truss preservation on `NearBrace.RetractSkewBrace` $B$:
$(x - y + z).\mathrm{val} = x.\mathrm{val} - y.\mathrm{val} + z.\mathrm{val}$. -/
theorem val_sub_add [AddGroup B] [One B] (x y z : RetractSkewBrace B) :
    (x - y + z).val = x.val - y.val + z.val := by
  rw [val_add, val_sub]
  simp only [sub_eq_add_neg, add_assoc, add_neg_cancel_left]

/-- Ternary near-truss isomorphism between a near brace $B$ and its $1$-retract skew left brace
`NearBrace.RetractSkewBrace` $B$:
$a - b + c = (\mathrm{of}\,a - \mathrm{of}\,b + \mathrm{of}\,c).\mathrm{val}$. -/
theorem sub_add_eq_val [AddGroup B] [One B] (a b c : B) :
    a - b + c = (of a - of b + of c).val :=
  (val_sub_add (of a) (of b) (of c)).symm

/-- If $B$ is nontrivial, then `NearBrace.RetractSkewBrace` $B$ is nontrivial. -/
instance instNontrivial [Nontrivial B] : Nontrivial (RetractSkewBrace B) :=
  (equiv B).symm.injective.nontrivial

/-- If $B$ carries a `Fintype` structure, then so does `NearBrace.RetractSkewBrace` $B$. -/
instance instFintype [Fintype B] : Fintype (RetractSkewBrace B) :=
  Fintype.ofEquiv B (equiv B).symm

/-- If $B$ is finite, then `NearBrace.RetractSkewBrace` $B$ is finite. -/
instance instFinite [Finite B] : Finite (RetractSkewBrace B) :=
  Finite.of_equiv B (equiv B).symm

end RetractSkewBrace

end NearBrace

end SkewBraceBridges

section NearBraceMorphisms

/-- A bundled **near brace homomorphism** between near braces $B$ and $C$ is a map that is
simultaneously an additive monoid homomorphism $(B, +) \to (C, +)$ and a multiplicative monoid
homomorphism $(B, \cdot) \to (C, \cdot)$. -/
@[ext]
structure NearBraceHom (B C : Type*) [AddGroup B] [Group B] [NearBrace B]
    [AddGroup C] [Group C] [NearBrace C] extends B →+ C, B →* C

/-- Reinterpret a `NearBraceHom` as an `AddMonoidHom`. -/
add_decl_doc NearBraceHom.toAddMonoidHom

/-- Reinterpret a `NearBraceHom` as a `MonoidHom`. -/
add_decl_doc NearBraceHom.toMonoidHom

namespace NearBraceHom

variable {B C D E : Type*} [AddGroup B] [Group B] [NearBrace B]
  [AddGroup C] [Group C] [NearBrace C] [AddGroup D] [Group D] [NearBrace D]
  [AddGroup E] [Group E] [NearBrace E]

/-- `NearBraceHom` $B$ $C$ is a bundled function type from $B$ to $C$. -/
instance instFunLike : FunLike (NearBraceHom B C) B C where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- Every `NearBraceHom` $B$ $C$ is an additive monoid homomorphism. -/
instance instAddMonoidHomClass : AddMonoidHomClass (NearBraceHom B C) B C where
  map_add f := f.map_add'
  map_zero f := f.map_zero'

/-- Every `NearBraceHom` $B$ $C$ is a multiplicative monoid homomorphism. -/
instance instMonoidHomClass : MonoidHomClass (NearBraceHom B C) B C where
  map_mul f := f.map_mul'
  map_one f := f.map_one'

@[simp, grind =]
theorem toAddMonoidHom_apply (f : NearBraceHom B C) (x : B) : f.toAddMonoidHom x = f x := by rfl

@[simp, grind =]
theorem toMonoidHom_apply (f : NearBraceHom B C) (x : B) : f.toMonoidHom x = f x := by rfl

variable (B) in
/-- The identity homomorphism of a near brace $B$. -/
def id : NearBraceHom B B where
  toFun b := b
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

variable (B) in
/-- Definitional equality for `NearBraceHom.id`. -/
theorem id_def :
    NearBraceHom.id B =
      { toFun := fun b ↦ b
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl } := by
  rfl

@[simp, grind =]
theorem id_apply (b : B) : NearBraceHom.id B b = b := by rfl

/-- Composition of near brace homomorphisms $g : C \to D$ and $f : B \to C$. -/
def comp (g : NearBraceHom C D) (f : NearBraceHom B C) : NearBraceHom B D where
  toFun b := g (f b)
  map_zero' := by rw [map_zero, map_zero]
  map_add' a b := by rw [map_add, map_add]
  map_one' := by rw [map_one, map_one]
  map_mul' a b := by rw [map_mul, map_mul]

/-- Definitional equality for `NearBraceHom.comp`. -/
theorem comp_def (g : NearBraceHom C D) (f : NearBraceHom B C) :
    g.comp f =
      { toFun := fun b ↦ g (f b)
        map_zero' := by rw [map_zero, map_zero]
        map_add' := fun a b ↦ by rw [map_add, map_add]
        map_one' := by rw [map_one, map_one]
        map_mul' := fun a b ↦ by rw [map_mul, map_mul] } := by
  rfl

@[simp, grind =]
theorem comp_apply (g : NearBraceHom C D) (f : NearBraceHom B C) (b : B) :
    (g.comp f) b = g (f b) := by rfl

@[simp, grind =]
theorem comp_id (f : NearBraceHom B C) : f.comp (NearBraceHom.id B) = f := by
  exact DFunLike.ext _ _ fun _ ↦ rfl

@[simp, grind =]
theorem id_comp (f : NearBraceHom B C) : (NearBraceHom.id C).comp f = f := by
  exact DFunLike.ext _ _ fun _ ↦ rfl

/-- Associativity of composition of near brace homomorphisms. -/
theorem comp_assoc (h : NearBraceHom D E) (g : NearBraceHom C D) (f : NearBraceHom B C) :
    h.comp (g.comp f) = (h.comp g).comp f := by
  exact DFunLike.ext _ _ fun _ ↦ rfl

end NearBraceHom

/-- A bundled **near brace isomorphism** between near braces $B$ and $C$ is a bijection that is
simultaneously an additive group isomorphism $(B, +) \simeq_+ (C, +)$ and a multiplicative group
isomorphism $(B, \cdot) \simeq_* (C, \cdot)$. -/
structure NearBraceEquiv (B C : Type*) [AddGroup B] [Group B] [NearBrace B]
    [AddGroup C] [Group C] [NearBrace C] extends B ≃+ C, B ≃* C

/-- Reinterpret a `NearBraceEquiv` as an `AddEquiv`. -/
add_decl_doc NearBraceEquiv.toAddEquiv

/-- Reinterpret a `NearBraceEquiv` as a `MulEquiv`. -/
add_decl_doc NearBraceEquiv.toMulEquiv

namespace NearBraceEquiv

variable {B C D : Type*} [AddGroup B] [Group B] [NearBrace B]
  [AddGroup C] [Group C] [NearBrace C] [AddGroup D] [Group D] [NearBrace D]

/-- `EquivLike` instance for near brace isomorphisms. -/
instance instEquivLike : EquivLike (NearBraceEquiv B C) B C where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁
    cases e₂
    congr
    exact AddEquiv.ext (congr_fun h₁)

/-- Every `NearBraceEquiv` is an additive equivalence. -/
instance instAddEquivClass : AddEquivClass (NearBraceEquiv B C) B C where
  map_add e := e.map_add'

/-- Every `NearBraceEquiv` is a multiplicative equivalence. -/
instance instMulEquivClass : MulEquivClass (NearBraceEquiv B C) B C where
  map_mul e := e.map_mul'

/-- Extensionality for near brace isomorphisms. -/
@[ext]
theorem ext {e₁ e₂ : NearBraceEquiv B C} (h : ∀ b : B, e₁ b = e₂ b) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =]
theorem toAddEquiv_apply (e : NearBraceEquiv B C) (b : B) : e.toAddEquiv b = e b := by rfl

@[simp, grind =]
theorem toMulEquiv_apply (e : NearBraceEquiv B C) (b : B) : e.toMulEquiv b = e b := by rfl

/-- Underlying `NearBraceHom` of a near brace isomorphism. -/
def toNearBraceHom (e : NearBraceEquiv B C) : NearBraceHom B C where
  toFun := e
  map_zero' := map_zero e
  map_add' := map_add e
  map_one' := map_one e
  map_mul' := map_mul e

/-- Definitional equality for `NearBraceEquiv.toNearBraceHom`. -/
theorem toNearBraceHom_def (e : NearBraceEquiv B C) :
    e.toNearBraceHom =
      { toFun := e
        map_zero' := map_zero e
        map_add' := map_add e
        map_one' := map_one e
        map_mul' := map_mul e } := by
  rfl

@[simp, grind =]
theorem toNearBraceHom_apply (e : NearBraceEquiv B C) (b : B) :
    e.toNearBraceHom b = e b := by rfl

variable (B) in
/-- Identity near brace isomorphism on $B$. -/
def refl : NearBraceEquiv B B where
  toAddEquiv := AddEquiv.refl B
  map_mul' _ _ := rfl

variable (B) in
/-- Definitional equality for `NearBraceEquiv.refl`. -/
theorem refl_def :
    NearBraceEquiv.refl B =
      { toAddEquiv := AddEquiv.refl B
        map_mul' := fun _ _ ↦ rfl } := by
  rfl

@[simp, grind =]
theorem refl_apply (b : B) : NearBraceEquiv.refl B b = b := by rfl

/-- Inverse of a near brace isomorphism $e : B \simeq C$. -/
def symm (e : NearBraceEquiv B C) : NearBraceEquiv C B where
  toAddEquiv := e.toAddEquiv.symm
  map_mul' := e.toMulEquiv.symm.map_mul'

/-- Definitional equality for `NearBraceEquiv.symm`. -/
theorem symm_def (e : NearBraceEquiv B C) :
    e.symm =
      { toAddEquiv := e.toAddEquiv.symm
        map_mul' := e.toMulEquiv.symm.map_mul' } := by
  rfl

@[simp, grind =]
theorem toAddEquiv_symm_apply (e : NearBraceEquiv B C) (c : C) :
    e.toAddEquiv.symm c = e.symm c := by rfl

@[grind =]
theorem toMulEquiv_symm_apply (e : NearBraceEquiv B C) (c : C) :
    e.toMulEquiv.symm c = e.symm c := by rfl

@[simp, grind =]
theorem apply_symm_apply (e : NearBraceEquiv B C) (c : C) : e (e.symm c) = c := by
  exact e.toAddEquiv.apply_symm_apply c

@[simp, grind =]
theorem symm_apply_apply (e : NearBraceEquiv B C) (b : B) : e.symm (e b) = b := by
  exact e.toAddEquiv.symm_apply_apply b

@[simp, grind =]
theorem symm_symm (e : NearBraceEquiv B C) : e.symm.symm = e := by
  exact ext fun _ ↦ rfl

/-- Composition of near brace isomorphisms $e_1 : B \simeq C$ and $e_2 : C \simeq D$. -/
def trans (e₁ : NearBraceEquiv B C) (e₂ : NearBraceEquiv C D) : NearBraceEquiv B D where
  toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
  map_mul' := (e₁.toMulEquiv.trans e₂.toMulEquiv).map_mul'

/-- Definitional equality for `NearBraceEquiv.trans`. -/
theorem trans_def (e₁ : NearBraceEquiv B C) (e₂ : NearBraceEquiv C D) :
    e₁.trans e₂ =
      { toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
        map_mul' := (e₁.toMulEquiv.trans e₂.toMulEquiv).map_mul' } := by
  rfl

@[simp, grind =]
theorem trans_apply (e₁ : NearBraceEquiv B C) (e₂ : NearBraceEquiv C D) (b : B) :
    (e₁.trans e₂) b = e₂ (e₁ b) := by rfl

@[simp, grind =]
theorem trans_symm_apply (e₁ : NearBraceEquiv B C) (e₂ : NearBraceEquiv C D) (d : D) :
    (e₁.trans e₂).symm d = e₁.symm (e₂.symm d) := by rfl

end NearBraceEquiv

end NearBraceMorphisms

section TrivialNearBraceSection

/-- Type wrapper equipping a multiplicative group $G$ and a central element
$\kappa \in Z(G)$ (`Subgroup.center G`) with the **trivial near brace** structure in which
$a + b = a \cdot \kappa^{-1} \cdot b$, $0 = \kappa$, $-a = \kappa \cdot a^{-1} \cdot \kappa$,
and multiplication is inherited from $G$. -/
structure TrivialNearBrace (G : Type*) [Group G] (κ : Subgroup.center G) where
  /-- Wrap an element of $G$ into `TrivialNearBrace` $G$ $\kappa$. -/
  ofMul ::
  /-- Extract the underlying element of $G$ from `TrivialNearBrace` $G$ $\kappa$. -/
  toMul : G

namespace TrivialNearBrace

variable {G : Type*} [Group G] {κ : Subgroup.center G}

/-- Extensionality for `TrivialNearBrace` $G$ $\kappa$. -/
@[ext]
theorem ext {x y : TrivialNearBrace G κ} (h : x.toMul = y.toMul) : x = y := by
  cases x
  cases y
  cases h
  rfl

variable (G κ) in
/-- Equivalence between `TrivialNearBrace` $G$ $\kappa$ and the underlying group $G$. -/
def equiv : TrivialNearBrace G κ ≃ G := ⟨toMul, ofMul, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (G κ) in
/-- Definitional equality for `TrivialNearBrace.equiv`. -/
theorem equiv_def : equiv G κ = ⟨toMul, ofMul, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

@[simp, grind =]
theorem equiv_apply (x : TrivialNearBrace G κ) : equiv G κ x = x.toMul := by rfl

@[simp, grind =]
theorem equiv_symm_apply (g : G) : (equiv G κ).symm g = ofMul g := by rfl

/-- Additive group structure on `TrivialNearBrace` $G$ $\kappa$ with $0 = \kappa$,
$a + b = a \cdot \kappa^{-1} \cdot b$, and $-a = \kappa \cdot a^{-1} \cdot \kappa$. -/
instance instAddGroup : AddGroup (TrivialNearBrace G κ) where
  zero := ofMul κ.1
  add x y := ofMul (x.toMul * κ.1⁻¹ * y.toMul)
  neg x := ofMul (κ.1 * x.toMul⁻¹ * κ.1)
  sub x y := ofMul (x.toMul * y.toMul⁻¹ * κ.1)
  nsmul n x := ofMul (κ.1 * (κ.1⁻¹ * x.toMul) ^ n)
  zsmul n x := ofMul (κ.1 * (κ.1⁻¹ * x.toMul) ^ n)
  add_assoc x y z := ext (by
    change x.toMul * κ.1⁻¹ * y.toMul * κ.1⁻¹ * z.toMul =
      x.toMul * κ.1⁻¹ * (y.toMul * κ.1⁻¹ * z.toMul)
    simp only [mul_assoc])
  zero_add x := ext (by
    change κ.1 * κ.1⁻¹ * x.toMul = x.toMul
    simp only [mul_inv_cancel, one_mul])
  add_zero x := ext (by
    change x.toMul * κ.1⁻¹ * κ.1 = x.toMul
    simp only [mul_assoc, inv_mul_cancel, mul_one])
  neg_add_cancel x := ext (by
    change κ.1 * x.toMul⁻¹ * κ.1 * κ.1⁻¹ * x.toMul = κ.1
    simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one])
  sub_eq_add_neg x y := ext (by
    change x.toMul * y.toMul⁻¹ * κ.1 = x.toMul * κ.1⁻¹ * (κ.1 * y.toMul⁻¹ * κ.1)
    simp only [mul_assoc, inv_mul_cancel_left])
  nsmul_zero x := ext (by
    change κ.1 * (κ.1⁻¹ * x.toMul) ^ 0 = κ.1
    simp only [pow_zero, mul_one])
  nsmul_succ n x := ext (by
    change κ.1 * (κ.1⁻¹ * x.toMul) ^ (n + 1) =
      (κ.1 * (κ.1⁻¹ * x.toMul) ^ n) * κ.1⁻¹ * x.toMul
    rw [pow_succ, mul_assoc, mul_assoc])
  zsmul_zero' x := ext (by
    change κ.1 * (κ.1⁻¹ * x.toMul) ^ (0 : ℤ) = κ.1
    simp only [zpow_zero, mul_one])
  zsmul_succ' n x := ext (by
    change κ.1 * (κ.1⁻¹ * x.toMul) ^ ((n + 1 : ℕ) : ℤ) =
      (κ.1 * (κ.1⁻¹ * x.toMul) ^ (n : ℤ)) * κ.1⁻¹ * x.toMul
    rw [zpow_natCast, zpow_natCast, pow_succ, mul_assoc, mul_assoc])
  zsmul_neg' n x := ext (by
    change κ.1 * (κ.1⁻¹ * x.toMul) ^ (Int.negSucc n) =
      κ.1 * (κ.1 * (κ.1⁻¹ * x.toMul) ^ ((n + 1 : ℕ) : ℤ))⁻¹ * κ.1
    rw [zpow_negSucc, zpow_natCast, mul_inv_rev, mul_assoc]
    simp only [mul_assoc, inv_mul_cancel, mul_one])

/-- Multiplicative group structure on `TrivialNearBrace` $G$ $\kappa$ inherited from $G$. -/
instance instGroup : Group (TrivialNearBrace G κ) where
  one := ofMul 1
  mul x y := ofMul (x.toMul * y.toMul)
  inv x := ofMul x.toMul⁻¹
  mul_assoc x y z := ext (mul_assoc x.toMul y.toMul z.toMul)
  one_mul x := ext (one_mul x.toMul)
  mul_one x := ext (mul_one x.toMul)
  inv_mul_cancel x := ext (inv_mul_cancel x.toMul)

@[simp, grind =]
theorem toMul_zero : (0 : TrivialNearBrace G κ).toMul = κ.1 := by rfl

@[simp, grind =]
theorem toMul_one : (1 : TrivialNearBrace G κ).toMul = 1 := by rfl

@[simp, grind =]
theorem toMul_add (x y : TrivialNearBrace G κ) :
    (x + y).toMul = x.toMul * κ.1⁻¹ * y.toMul := by rfl

@[simp, grind =]
theorem toMul_neg (x : TrivialNearBrace G κ) : (-x).toMul = κ.1 * x.toMul⁻¹ * κ.1 := by rfl

@[simp, grind =]
theorem toMul_sub (x y : TrivialNearBrace G κ) :
    (x - y).toMul = x.toMul * y.toMul⁻¹ * κ.1 := by rfl

@[simp, grind =]
theorem toMul_mul (x y : TrivialNearBrace G κ) : (x * y).toMul = x.toMul * y.toMul := by rfl

@[simp, grind =]
theorem toMul_inv (x : TrivialNearBrace G κ) : x⁻¹.toMul = x.toMul⁻¹ := by rfl

/-- Any multiplicative group $G$ and central element $\kappa \in Z(G)$ form a near brace under
$a + b = a \cdot \kappa^{-1} \cdot b$. -/
instance instNearBrace : NearBrace (TrivialNearBrace G κ) where
  mul_add a b c := ext (by
    simp only [toMul_mul, toMul_add, toMul_sub, toMul_zero, mul_inv_rev, mul_assoc,
      mul_inv_cancel_left, inv_mul_cancel_left])

/-- Every trivial near brace `TrivialNearBrace` $G$ $\kappa$ is singular. -/
theorem isSingular : NearBrace.IsSingular (TrivialNearBrace G κ) := by
  intro a
  have hκ : a.toMul⁻¹ * κ.1 = κ.1 * a.toMul⁻¹ :=
    Subgroup.mem_center_iff.mp κ.2 a.toMul⁻¹
  constructor <;> apply ext
  · simp only [toMul_sub, toMul_mul, toMul_zero, toMul_one, mul_inv_rev, mul_assoc]
    rw [hκ, ← mul_assoc κ.1⁻¹ κ.1 a.toMul⁻¹, inv_mul_cancel, one_mul, mul_inv_cancel]
  · simp only [toMul_add, toMul_neg, toMul_mul, toMul_zero, toMul_one, mul_inv_rev, mul_assoc,
      mul_inv_cancel_left, inv_mul_cancel]

/-- If $\kappa \ne 1$ in $G$, then $0 \ne 1$ in `TrivialNearBrace` $G$ $\kappa$. -/
theorem zero_ne_one_of_ne_one (hκ : κ.1 ≠ 1) : (0 : TrivialNearBrace G κ) ≠ 1 := by
  intro h
  exact hκ (by simpa only [toMul_zero, toMul_one] using congrArg toMul h)

/-- If $G$ is nontrivial, then `TrivialNearBrace` $G$ $\kappa$ is nontrivial. -/
instance instNontrivial [Nontrivial G] : Nontrivial (TrivialNearBrace G κ) :=
  (equiv G κ).symm.injective.nontrivial

/-- If $G$ carries a `Fintype` structure, then so does `TrivialNearBrace` $G$ $\kappa$. -/
instance instFintype [Fintype G] : Fintype (TrivialNearBrace G κ) :=
  Fintype.ofEquiv G (equiv G κ).symm

/-- If $G$ is finite, then `TrivialNearBrace` $G$ $\kappa$ is finite. -/
instance instFinite [Finite G] : Finite (TrivialNearBrace G κ) :=
  Finite.of_equiv G (equiv G κ).symm

end TrivialNearBrace

end TrivialNearBraceSection

section NearBraceWitnesses

private abbrev OddRat : Type :=
  { q : ℚ // ∃ m n : ℤ, Odd m ∧ Odd n ∧ q = (m : ℚ) / n }

private theorem odd_ne_zero {k : ℤ} (hk : Odd k) : (k : ℚ) ≠ 0 := by
  rcases hk with ⟨m, rfl⟩
  exact_mod_cast (by omega : (2 * m + 1 : ℤ) ≠ 0)

private theorem odd_add_odd_add_odd {a b c : ℤ} (ha : Odd a) (hb : Odd b) (hc : Odd c) :
    Odd (a + b + c) :=
  (ha.add_odd hb).add_odd hc

private theorem odd_sub_odd_sub_odd {a b c : ℤ} (ha : Odd a) (hb : Odd b) (hc : Odd c) :
    Odd (a - b - c) :=
  (ha.sub_odd hb).sub_odd hc

private def oddRatZsmul (n : ℤ) (x : OddRat) : OddRat :=
  ⟨-1 + (n : ℚ) * (x.1 + 1), by
    rcases x.2 with ⟨m, d, hm, hd, hx⟩
    refine ⟨-d + n * (m + d), d, ?_, hd, ?_⟩
    · rcases hm with ⟨k, rfl⟩
      rcases hd with ⟨l, rfl⟩
      refine ⟨-l + n * (k + l + 1) - 1, ?_⟩
      ring
    · have hd' : (d : ℚ) ≠ 0 := odd_ne_zero hd
      rw [hx]
      push_cast
      field_simp⟩

private instance instAddGroupOddRat : AddGroup OddRat where
  zero := ⟨-1, -1, 1, ⟨-1, rfl⟩, ⟨0, rfl⟩, by norm_num⟩
  add x y := ⟨x.1 + 1 + y.1, by
    rcases x.2 with ⟨m₁, n₁, hm₁, hn₁, hx⟩
    rcases y.2 with ⟨m₂, n₂, hm₂, hn₂, hy⟩
    refine ⟨m₁ * n₂ + n₁ * n₂ + m₂ * n₁, n₁ * n₂,
      odd_add_odd_add_odd (hm₁.mul hn₂) (hn₁.mul hn₂) (hm₂.mul hn₁), hn₁.mul hn₂, ?_⟩
    have hn₁' : (n₁ : ℚ) ≠ 0 := odd_ne_zero hn₁
    have hn₂' : (n₂ : ℚ) ≠ 0 := odd_ne_zero hn₂
    rw [hx, hy]
    push_cast
    field_simp⟩
  neg x := ⟨-2 - x.1, by
    rcases x.2 with ⟨m, n, hm, hn, hx⟩
    refine ⟨-2 * n - m, n, ?_, hn, ?_⟩
    · rcases hm with ⟨k, rfl⟩
      refine ⟨-n - k - 1, ?_⟩
      ring
    · have hn' : (n : ℚ) ≠ 0 := odd_ne_zero hn
      rw [hx]
      push_cast
      field_simp⟩
  sub x y := ⟨x.1 - 1 - y.1, by
    rcases x.2 with ⟨m₁, n₁, hm₁, hn₁, hx⟩
    rcases y.2 with ⟨m₂, n₂, hm₂, hn₂, hy⟩
    refine ⟨m₁ * n₂ - n₁ * n₂ - m₂ * n₁, n₁ * n₂,
      odd_sub_odd_sub_odd (hm₁.mul hn₂) (hn₁.mul hn₂) (hm₂.mul hn₁), hn₁.mul hn₂, ?_⟩
    have hn₁' : (n₁ : ℚ) ≠ 0 := odd_ne_zero hn₁
    have hn₂' : (n₂ : ℚ) ≠ 0 := odd_ne_zero hn₂
    rw [hx, hy]
    push_cast
    field_simp⟩
  nsmul n x := oddRatZsmul n x
  zsmul n x := oddRatZsmul n x
  add_assoc x y z := Subtype.ext (by
    change (x.1 + 1 + y.1) + 1 + z.1 = x.1 + 1 + (y.1 + 1 + z.1)
    ring)
  zero_add x := Subtype.ext (by
    change -1 + 1 + x.1 = x.1
    ring)
  add_zero x := Subtype.ext (by
    change x.1 + 1 + -1 = x.1
    ring)
  neg_add_cancel x := Subtype.ext (by
    change (-2 - x.1) + 1 + x.1 = -1
    ring)
  sub_eq_add_neg x y := Subtype.ext (by
    change x.1 - 1 - y.1 = x.1 + 1 + (-2 - y.1)
    ring)
  nsmul_zero x := Subtype.ext (by
    change -1 + ((0 : ℕ) : ℚ) * (x.1 + 1) = -1
    ring)
  nsmul_succ n x := Subtype.ext (by
    change -1 + ((n + 1 : ℕ) : ℚ) * (x.1 + 1) = (-1 + (n : ℚ) * (x.1 + 1)) + 1 + x.1
    push_cast
    ring)
  zsmul_zero' x := Subtype.ext (by
    change -1 + ((0 : ℤ) : ℚ) * (x.1 + 1) = -1
    ring)
  zsmul_succ' n x := Subtype.ext (by
    change -1 + (((n + 1 : ℕ) : ℤ) : ℚ) * (x.1 + 1) = (-1 + ((n : ℤ) : ℚ) * (x.1 + 1)) + 1 + x.1
    push_cast
    ring)
  zsmul_neg' n x := Subtype.ext (by
    change -1 + ((Int.negSucc n : ℤ) : ℚ) * (x.1 + 1) =
      -2 - (-1 + (((n + 1 : ℕ) : ℤ) : ℚ) * (x.1 + 1))
    rw [Int.negSucc_eq]
    push_cast
    ring)

private instance instGroupOddRat : Group OddRat where
  one := ⟨1, 1, 1, ⟨0, rfl⟩, ⟨0, rfl⟩, by norm_num⟩
  mul x y := ⟨x.1 * y.1, by
    rcases x.2 with ⟨m₁, n₁, hm₁, hn₁, hx⟩
    rcases y.2 with ⟨m₂, n₂, hm₂, hn₂, hy⟩
    refine ⟨m₁ * m₂, n₁ * n₂, hm₁.mul hm₂, hn₁.mul hn₂, ?_⟩
    rw [hx, hy]
    push_cast
    ring⟩
  inv x := ⟨x.1⁻¹, by
    rcases x.2 with ⟨m, n, hm, hn, hx⟩
    refine ⟨n, m, hn, hm, ?_⟩
    rw [hx, inv_div]⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  one_mul x := Subtype.ext (one_mul x.1)
  mul_one x := Subtype.ext (mul_one x.1)
  inv_mul_cancel x := Subtype.ext (by
    rcases x.2 with ⟨m, n, hm, hn, hx⟩
    have hne : x.1 ≠ 0 := by
      rw [hx]
      exact div_ne_zero (odd_ne_zero hm) (odd_ne_zero hn)
    exact inv_mul_cancel₀ hne)

private theorem oddRat_val_zero : (0 : OddRat).1 = -1 := rfl

private theorem oddRat_val_one : (1 : OddRat).1 = 1 := rfl

private theorem oddRat_val_add (x y : OddRat) : (x + y).1 = x.1 + 1 + y.1 := rfl

private theorem oddRat_val_sub (x y : OddRat) : (x - y).1 = x.1 - 1 - y.1 := rfl

private theorem oddRat_val_mul (x y : OddRat) : (x * y).1 = x.1 * y.1 := rfl

private instance instNearBraceOddRat : NearBrace OddRat where
  mul_add a b c := Subtype.ext (by
    simp only [oddRat_val_mul, oddRat_val_add, oddRat_val_sub, oddRat_val_zero]
    ring)

namespace NearBrace

/-- Positive witness of a nontrivial near brace with $0 \ne 1$, constructed via
`TrivialNearBrace` on $\mathbb{Z}/2\mathbb{Z}$ with nontrivial central element. -/
theorem exists_nontrivial_nearBrace_zero_ne_one :
    ∃ (B : Type) (instAdd : AddGroup B) (instMul : Group B),
      @NearBrace B instAdd instMul ∧ Nontrivial B ∧
        @Zero.zero B instAdd.toZero ≠ @One.one B instMul.toOne := by
  let κ : Subgroup.center (Multiplicative (ZMod 2)) :=
    ⟨Multiplicative.ofAdd (1 : ZMod 2), Subgroup.mem_center_iff.mpr fun g ↦ mul_comm g _⟩
  refine ⟨TrivialNearBrace (Multiplicative (ZMod 2)) κ, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_⟩
  have hne : (0 : TrivialNearBrace (Multiplicative (ZMod 2)) κ) ≠ 1 := by
    apply TrivialNearBrace.zero_ne_one_of_ne_one
    intro h
    have h1 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective h
    revert h1
    decide
  intro h
  exact hne h

/-- Positive non-vacuity witness: there exists a nontrivial singular near brace
(`NearBrace.IsSingular`). -/
theorem exists_nontrivial_isSingular :
    ∃ (B : Type) (instAdd : AddGroup B) (instMul : Group B),
      @NearBrace B instAdd instMul ∧ Nontrivial B ∧ @IsSingular B instAdd instMul := by
  let κ : Subgroup.center (Multiplicative (ZMod 2)) :=
    ⟨Multiplicative.ofAdd (1 : ZMod 2), Subgroup.mem_center_iff.mpr fun g ↦ mul_comm g _⟩
  exact ⟨TrivialNearBrace (Multiplicative (ZMod 2)) κ, inferInstance, inferInstance,
    inferInstance, inferInstance, TrivialNearBrace.isSingular⟩

/-- Negative separation witness: there exists a nontrivial near brace not satisfying
`NearBrace.IsSingular`, realized on odd-numerator/odd-denominator rationals with shifted
addition $a + b = a +_{\mathbb{Q}} 1 +_{\mathbb{Q}} b$ and usual rational multiplication. -/
theorem exists_nontrivial_not_isSingular :
    ∃ (B : Type) (instAdd : AddGroup B) (instMul : Group B),
      @NearBrace B instAdd instMul ∧ Nontrivial B ∧ ¬ @IsSingular B instAdd instMul := by
  refine ⟨OddRat, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · refine ⟨⟨(0 : OddRat), (1 : OddRat), ?_⟩⟩
    intro h
    have hq : (0 : OddRat).1 = (1 : OddRat).1 := congrArg Subtype.val h
    rw [oddRat_val_zero, oddRat_val_one] at hq
    norm_num at hq
  · intro hsing
    have h0 := (hsing (0 : OddRat)).1
    have hq : ((0 : OddRat) - (0 : OddRat) * 0).1 = (1 : OddRat).1 :=
      congrArg Subtype.val h0
    simp only [oddRat_val_sub, oddRat_val_mul, oddRat_val_zero, oddRat_val_one] at hq
    norm_num at hq

end NearBrace

end NearBraceWitnesses

end PaperLib
