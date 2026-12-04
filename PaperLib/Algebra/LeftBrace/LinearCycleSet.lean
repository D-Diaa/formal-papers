module

public import PaperLib.Algebra.LeftBrace.CycleSetBridge

import Mathlib.Algebra.Group.Ext
import Mathlib.Tactic.Abel

/-!
# Linear Cycle Sets, Rump's Left Brace Equivalence, and Ideal Structure

This module develops Wolfgang Rump's theory of **linear cycle sets** (also called cycle modules
over $\mathbb{Z}$), following Rump (2005, *Adv. Math.* 193, 40--55; 2007, *J. Algebra* 307,
153--170). A linear cycle set is an additive abelian group $(H, +)$ equipped with bijective
additive left translations $m \mapsto h \cdot m$ satisfying the right-compatibility law
$(h + l) \cdot m = (h \cdot l) \cdot (h \cdot m)$.

Every linear cycle set has an explicit computable left-translation inverse
$(h \cdot {-})^{-1}(m) = (-(h \cdot h)) \cdot m$, satisfies Rump's cycle identity by commutativity
of $+$, and carries an explicit computable inverse $y \mapsto -((-y) \cdot (-y))$ to its squaring
map $h \mapsto h \cdot h$, making every linear cycle set of arbitrary cardinality canonically a
non-degenerate cycle set. Setting $h * l \coloneqq h + (-(h \cdot h)) \cdot l$ establishes Rump's
constructive bijection between linear cycle set structures and left brace structures sharing the
same underlying additive group. We further develop trivial linear cycle sets, bundled morphisms
and equivalences, ideals, central ideals, the socle, the center, their correspondence with left
brace ideals and socles, and concrete separation witnesses on $\mathbb{Z}/4\mathbb{Z}$.

## Main declarations

- `LeftBrace.LinearCycleSet`, `LeftBrace.LinearCycleSet.ext`,
  `LeftBrace.LinearCycleSet.lcdotAddEquiv`, `LeftBrace.LinearCycleSet.cycle_eq`,
  `LeftBrace.LinearCycleSet.instCycleSet`, `LeftBrace.LinearCycleSet.sqMapPerm`,
  `LeftBrace.LinearCycleSet.instIsNondegenerate`,
  `LeftBrace.LinearCycleSet.toNondegenerateCycleSet`: linear cycle sets, explicit translation and
  squaring inverses, and canonical non-degenerate cycle set structure under standard Lean axioms.
- `LeftBrace.LinearCycleSet.braceMul`, `LeftBrace.LinearCycleSet.braceInv`,
  `LeftBrace.LinearCycleSet.toLeftBrace`, `LeftBrace.toLinearCycleSet`,
  `LeftBrace.toLinearCycleSet_toLeftBrace`,
  `LeftBrace.LinearCycleSet.toLeftBrace_toLinearCycleSet`,
  `LeftBrace.LinearCycleSet.equivLeftBrace`: Rump's constructive equivalence between linear cycle
  sets and left braces.
- `LeftBrace.LinearCycleSet.IsTrivial`, `LeftBrace.TrivialLinearCycleSet`,
  `LeftBrace.LinearCycleSetHom`, `LeftBrace.LinearCycleSetEquiv`,
  `LeftBrace.LinearCycleSetEquiv.ofBijective`: trivial linear cycle sets, bundled homomorphisms,
  kernels, ranges, and isomorphisms.
- `LeftBrace.LinearCycleSet.IsIdeal`, `LeftBrace.LinearCycleSet.IsCentralIdeal`,
  `LeftBrace.LinearCycleSet.socle`, `LeftBrace.LinearCycleSet.center`,
  `LeftBrace.LinearCycleSet.instIsIdealSocle`,
  `LeftBrace.LinearCycleSet.instIsCentralIdealCenter`,
  `LeftBrace.LinearCycleSet.le_center_of_isCentralIdeal`: ideals, central ideals, socle, and
  center of a linear cycle set, together with concrete witnesses on `ZMod4LeftBrace`.
-/

public section

namespace LeftBrace

open YangBaxter (CycleSet NondegenerateCycleSet CycleSetHom CycleSetEquiv)

/-! ### Linear cycle sets and fundamental identities -/

/-- A **linear cycle set** (Rump 2005, 2007) is an additive commutative group $(H, +)$ equipped
with a binary operation $h \cdot l$ (`lcdot h l`) such that every left translation
$m \mapsto l \cdot m$ is bijective, distributes over addition
($h \cdot (l + m) = h \cdot l + h \cdot m$), and satisfies the right-compatibility identity
$(h + l) \cdot m = (h \cdot l) \cdot (h \cdot m)$. -/
class LinearCycleSet (H : Type*) extends AddCommGroup H where
  /-- The cycle-set binary operation $h \cdot l$ on $H$. -/
  lcdot : H → H → H
  /-- Every left translation $m \mapsto l \cdot m$ is bijective. -/
  bijective_lcdot : ∀ l : H, Function.Bijective (lcdot l)
  /-- Left translations distribute over addition: $h \cdot (l + m) = h \cdot l + h \cdot m$. -/
  lcdot_add : ∀ h l m : H, lcdot h (l + m) = lcdot h l + lcdot h m
  /-- Right compatibility with addition: $(h + l) \cdot m = (h \cdot l) \cdot (h \cdot m)$. -/
  add_lcdot : ∀ h l m : H, lcdot (h + l) m = lcdot (lcdot h l) (lcdot h m)

namespace LinearCycleSet

/-- Two `LinearCycleSet` structures on $H$ coincide if and only if their additions and `lcdot`
operations agree pointwise. -/
@[ext]
theorem ext {H : Type*} {c₁ c₂ : LinearCycleSet H}
    (h_add : ∀ x y : H, c₁.toAddCommGroup.add x y = c₂.toAddCommGroup.add x y)
    (h_lcdot : ∀ x y : H, @LinearCycleSet.lcdot H c₁ x y = @LinearCycleSet.lcdot H c₂ x y) :
    c₁ = c₂ := by
  have hgrp : c₁.toAddCommGroup = c₂.toAddCommGroup :=
    AddCommGroup.ext (funext fun x ↦ funext fun y ↦ h_add x y)
  rcases c₁ with @⟨g₁, lcdot₁, _, _, _⟩
  rcases c₂ with @⟨g₂, lcdot₂, _, _, _⟩
  dsimp only at hgrp h_lcdot
  subst hgrp
  congr
  exact funext fun x ↦ funext (h_lcdot x)

section BasicIdentities

variable {H : Type*} [LinearCycleSet H]

/-- Every left translation in a linear cycle set fixes $0$: $h \cdot 0 = 0$. -/
@[simp, grind =]
theorem lcdot_zero (h : H) : lcdot h 0 = 0 :=
  (AddMonoidHom.mk' (lcdot h) (lcdot_add h)).map_zero

/-- Left translation by $0$ in a linear cycle set is the identity: $0 \cdot m = m$. -/
@[simp, grind =]
theorem zero_lcdot (m : H) : lcdot 0 m = m := by
  have h0 := add_lcdot (0 : H) 0 m
  rw [zero_add, lcdot_zero] at h0
  exact (bijective_lcdot 0).injective h0.symm

/-- Left translation commutes with negation: $h \cdot (-l) = -(h \cdot l)$. -/
@[simp, grind =]
theorem lcdot_neg (h l : H) : lcdot h (-l) = -lcdot h l :=
  (AddMonoidHom.mk' (lcdot h) (lcdot_add h)).map_neg l

/-- Left translation distributes over subtraction: $h \cdot (l - m) = h \cdot l - h \cdot m$. -/
@[simp, grind =]
theorem lcdot_sub (h l m : H) : lcdot h (l - m) = lcdot h l - lcdot h m :=
  (AddMonoidHom.mk' (lcdot h) (lcdot_add h)).map_sub l m

/-- Left translation commutes with $\mathbb{N}$-scalar multiplication. -/
@[simp, grind =]
theorem lcdot_nsmul (h : H) (n : ℕ) (l : H) : lcdot h (n • l) = n • lcdot h l :=
  map_nsmul (AddMonoidHom.mk' (lcdot h) (lcdot_add h)) n l

/-- Left translation commutes with $\mathbb{Z}$-scalar multiplication. -/
@[simp, grind =]
theorem lcdot_zsmul (h : H) (n : ℤ) (l : H) : lcdot h (n • l) = n • lcdot h l :=
  map_zsmul (AddMonoidHom.mk' (lcdot h) (lcdot_add h)) n l

/-- Explicit left inverse of $m \mapsto h \cdot m$: $(-(h \cdot h)) \cdot (h \cdot m) = m$. -/
@[simp, grind =]
theorem lcdot_neg_lcdot_self (h m : H) : lcdot (-lcdot h h) (lcdot h m) = m := by
  calc
    lcdot (-lcdot h h) (lcdot h m) = lcdot (lcdot h (-h)) (lcdot h m) := by rw [lcdot_neg]
    _ = lcdot (h + -h) m := (add_lcdot h (-h) m).symm
    _ = m := by rw [add_neg_cancel, zero_lcdot]

/-- Explicit right inverse of $m \mapsto h \cdot m$: $h \cdot ((-(h \cdot h)) \cdot y) = y$. -/
@[simp, grind =]
theorem lcdot_lcdot_neg_lcdot_self (h y : H) : lcdot h (lcdot (-lcdot h h) y) = y := by
  obtain ⟨m, rfl⟩ := (bijective_lcdot h).surjective y
  rw [lcdot_neg_lcdot_self]

/-- The additive group automorphism $m \mapsto h \cdot m$ of $H$, with explicit inverse
$y \mapsto (-(h \cdot h)) \cdot y$. -/
@[expose] def lcdotAddEquiv (h : H) : H ≃+ H where
  toFun := lcdot h
  invFun := lcdot (-lcdot h h)
  left_inv := lcdot_neg_lcdot_self h
  right_inv := lcdot_lcdot_neg_lcdot_self h
  map_add' := lcdot_add h

/-- Definitional equality for `LeftBrace.LinearCycleSet.lcdotAddEquiv`. -/
theorem lcdotAddEquiv_def (h : H) :
    lcdotAddEquiv h =
      { toFun := lcdot h
        invFun := lcdot (-lcdot h h)
        left_inv := lcdot_neg_lcdot_self h
        right_inv := lcdot_lcdot_neg_lcdot_self h
        map_add' := lcdot_add h } := rfl

/-- Applying `lcdotAddEquiv h` evaluates `lcdot h`. -/
@[simp, grind =]
theorem lcdotAddEquiv_apply (h l : H) : lcdotAddEquiv h l = lcdot h l := rfl

/-- Applying `(lcdotAddEquiv h).symm` evaluates `lcdot (-lcdot h h)`. -/
@[simp, grind =]
theorem lcdotAddEquiv_symm_apply (h l : H) :
    (lcdotAddEquiv h).symm l = lcdot (-lcdot h h) l := rfl

/-- At $0$, `lcdotAddEquiv` is the identity additive automorphism. -/
@[simp, grind =]
theorem lcdotAddEquiv_zero : lcdotAddEquiv (0 : H) = AddEquiv.refl H :=
  AddEquiv.ext zero_lcdot

/-- Rump's cycle identity $(h \cdot l) \cdot (h \cdot m) = (l \cdot h) \cdot (l \cdot m)$ in any
linear cycle set, deduced from `add_lcdot` and commutativity of addition. -/
theorem cycle_eq (h l m : H) :
    lcdot (lcdot h l) (lcdot h m) = lcdot (lcdot l h) (lcdot l m) := by
  rw [← add_lcdot, add_comm, add_lcdot]

/-- Every linear cycle set is canonically a `YangBaxter.CycleSet` via
$\sigma_h(l) = h \cdot l$. -/
instance instCycleSet : CycleSet H where
  sigma h := (lcdotAddEquiv h).toEquiv
  cycle_eq := cycle_eq

/-- Evaluation of `CycleSet.sigma` on a linear cycle set. -/
@[simp, grind =]
theorem sigma_apply (h l : H) : CycleSet.sigma h l = lcdot h l := rfl

/-- Evaluation of `(CycleSet.sigma h).symm` on a linear cycle set. -/
@[simp, grind =]
theorem sigma_symm_apply (h l : H) :
    (CycleSet.sigma h).symm l = lcdot (-lcdot h h) l := rfl

/-- On a linear cycle set, `CycleSet.sqMap` is $h \mapsto h \cdot h$. -/
@[grind =]
theorem sqMap_eq (h : H) : CycleSet.sqMap H h = lcdot h h := rfl

/-! ### Rump's Left Brace Construction and Non-Degeneracy -/

/-- Rump's circle multiplication $h * l = h + (-(h \cdot h)) \cdot l$ induced by a linear cycle
set $H$. -/
@[expose] def braceMul (h l : H) : H := h + lcdot (-lcdot h h) l

/-- Definitional equality for `LeftBrace.LinearCycleSet.braceMul`. -/
theorem braceMul_def : braceMul = fun h l : H ↦ h + lcdot (-lcdot h h) l := rfl

/-- Evaluation of `braceMul`. -/
@[simp, grind =]
theorem braceMul_apply (h l : H) : braceMul h l = h + lcdot (-lcdot h h) l := rfl

/-- Multiplicative inverse $h^{\circ -1} = -(h \cdot h)$ for Rump's circle operation
`braceMul`. -/
@[expose] def braceInv (h : H) : H := -lcdot h h

/-- Definitional equality for `LeftBrace.LinearCycleSet.braceInv`. -/
theorem braceInv_def : braceInv = fun h : H ↦ -lcdot h h := rfl

/-- Evaluation of `braceInv`. -/
@[simp, grind =]
theorem braceInv_apply (h : H) : braceInv h = -lcdot h h := rfl

/-- Left translations convert `braceMul` into reversed composition:
$(h * l) \cdot m = l \cdot (h \cdot m)$. -/
theorem lcdot_braceMul (h l m : H) : lcdot (braceMul h l) m = lcdot l (lcdot h m) := by
  calc
    lcdot (braceMul h l) m = lcdot (h + lcdot (-lcdot h h) l) m := rfl
    _ = lcdot (lcdot h (lcdot (-lcdot h h) l)) (lcdot h m) := add_lcdot _ _ _
    _ = lcdot l (lcdot h m) := by rw [lcdot_lcdot_neg_lcdot_self]

private lemma lcdot_neg_self_braceMul (h l m : H) :
    lcdot (-lcdot (braceMul h l) (braceMul h l)) m =
      lcdot (-lcdot h h) (lcdot (-lcdot l l) m) := by
  apply (bijective_lcdot (braceMul h l)).injective
  rw [lcdot_lcdot_neg_lcdot_self, lcdot_braceMul, lcdot_lcdot_neg_lcdot_self,
    lcdot_lcdot_neg_lcdot_self]

/-- Associativity of Rump's circle multiplication `braceMul`. -/
theorem braceMul_assoc (h l m : H) :
    braceMul (braceMul h l) m = braceMul h (braceMul l m) := by
  calc
    braceMul (braceMul h l) m
      = braceMul h l + lcdot (-lcdot (braceMul h l) (braceMul h l)) m := rfl
    _ = (h + lcdot (-lcdot h h) l) + lcdot (-lcdot h h) (lcdot (-lcdot l l) m) := by
      rw [lcdot_neg_self_braceMul, braceMul_apply]
    _ = h + lcdot (-lcdot h h) (l + lcdot (-lcdot l l) m) := by
      rw [add_assoc, ← lcdot_add]
    _ = braceMul h (braceMul l m) := rfl

/-- Left identity law $0 * l = l$ for `braceMul`. -/
@[grind =]
theorem zero_braceMul (l : H) : braceMul 0 l = l := by
  simp

/-- Right identity law $h * 0 = h$ for `braceMul`. -/
@[grind =]
theorem braceMul_zero (h : H) : braceMul h 0 = h := by
  simp

/-- Right inverse law $h * (-(h \cdot h)) = 0$ for `braceMul`. -/
@[grind =]
theorem braceMul_braceInv_cancel (h : H) : braceMul h (braceInv h) = 0 := by
  have hcancel := lcdot_neg_lcdot_self h (-h)
  rw [lcdot_neg] at hcancel
  simp only [braceMul_apply, braceInv_apply, hcancel, add_neg_cancel]

/-- `braceInv` ($h \mapsto -(h \cdot h)$) is an involution on every linear cycle set. -/
@[grind =]
theorem braceInv_braceInv (h : H) : braceInv (braceInv h) = h := by
  calc
    braceInv (braceInv h) = braceMul 0 (braceInv (braceInv h)) := (zero_braceMul _).symm
    _ = braceMul (braceMul h (braceInv h)) (braceInv (braceInv h)) := by
      rw [braceMul_braceInv_cancel]
    _ = braceMul h (braceMul (braceInv h) (braceInv (braceInv h))) := braceMul_assoc _ _ _
    _ = braceMul h 0 := by rw [braceMul_braceInv_cancel]
    _ = h := braceMul_zero h

/-- Left inverse law $(-(h \cdot h)) * h = 0$ for `braceMul`. -/
@[grind =]
theorem braceInv_braceMul_cancel (h : H) : braceMul (braceInv h) h = 0 := by
  have h1 := braceMul_braceInv_cancel (braceInv h)
  rwa [braceInv_braceInv] at h1

/-- Left brace compatibility $h * (l + m) + h = h * l + h * m$ for `braceMul`. -/
theorem braceMul_add_add_self (h l m : H) :
    braceMul h (l + m) + h = braceMul h l + braceMul h m := by
  simp only [braceMul_apply, lcdot_add]
  abel

variable (H) in
/-- Explicit computable permutation packaging the squaring map $h \mapsto h \cdot h$ of a linear
cycle set $H$, with inverse $y \mapsto -((-y) \cdot (-y))$. -/
@[expose] def sqMapPerm : Equiv.Perm H where
  toFun := CycleSet.sqMap H
  invFun y := -lcdot (-y) (-y)
  left_inv h := by
    have hi := braceInv_braceInv h
    simp only [braceInv_apply] at hi
    exact hi
  right_inv y := by
    have hi := braceInv_braceInv (-y)
    simp only [braceInv_apply] at hi
    change CycleSet.sqMap H (-lcdot (-y) (-y)) = y
    rw [sqMap_eq]
    calc
      lcdot (-lcdot (-y) (-y)) (-lcdot (-y) (-y))
        = -(-lcdot (-lcdot (-y) (-y)) (-lcdot (-y) (-y))) := (neg_neg _).symm
      _ = -(-y) := congrArg Neg.neg hi
      _ = y := neg_neg y

variable (H) in
/-- Definitional equality for `LeftBrace.LinearCycleSet.sqMapPerm`. -/
theorem sqMapPerm_def :
    sqMapPerm H =
      { toFun := CycleSet.sqMap H
        invFun := fun y ↦ -lcdot (-y) (-y)
        left_inv := (sqMapPerm H).left_inv
        right_inv := (sqMapPerm H).right_inv } := rfl

/-- Evaluation of `sqMapPerm` on a linear cycle set. -/
@[simp, grind =]
theorem sqMapPerm_apply (h : H) : sqMapPerm H h = lcdot h h := rfl

/-- Evaluation of `(sqMapPerm H).symm` on a linear cycle set. -/
@[simp, grind =]
theorem sqMapPerm_symm_apply (y : H) : (sqMapPerm H).symm y = -lcdot (-y) (-y) := rfl

/-- Every linear cycle set (of arbitrary cardinality) is non-degenerate as a cycle set. -/
instance instIsNondegenerate : CycleSet.IsNondegenerate H where
  bijective_sqMap := (sqMapPerm H).bijective

variable (H) in
/-- Bundled canonical `NondegenerateCycleSet` associated to a linear cycle set $H$. -/
@[expose] def toNondegenerateCycleSet : NondegenerateCycleSet H where
  toCycleSet := instCycleSet
  bijective_sqMap := (sqMapPerm H).bijective

variable (H) in
/-- Definitional equality for `LeftBrace.LinearCycleSet.toNondegenerateCycleSet`. -/
theorem toNondegenerateCycleSet_def :
    toNondegenerateCycleSet H =
      { toCycleSet := instCycleSet, bijective_sqMap := (sqMapPerm H).bijective } := rfl

variable (H) in
/-- Rump's canonical `LeftBrace` structure on a linear cycle set $H$, sharing $(H, +)$ and
equipping $H$ with multiplication $h * l = h + (-(h \cdot h)) \cdot l$, identity $0$, and inverse
$-(h \cdot h)$. -/
@[instance_reducible, expose] def toLeftBrace : LeftBrace H where
  toAddCommGroup := inferInstance
  one := 0
  mul := braceMul
  inv := braceInv
  mul_assoc := braceMul_assoc
  one_mul := zero_braceMul
  mul_one := braceMul_zero
  inv_mul_cancel := braceInv_braceMul_cancel
  mul_add_add_self := braceMul_add_add_self

/-- Multiplication in `LinearCycleSet.toLeftBrace H` is `braceMul`. -/
theorem toLeftBrace_mul (h l : H) :
    (toLeftBrace H).toGroup.mul h l = h + lcdot (-lcdot h h) l := rfl

/-- Multiplicative identity in `LinearCycleSet.toLeftBrace H` is $0$. -/
theorem toLeftBrace_one :
    (toLeftBrace H).toGroup.one = (0 : H) := rfl

/-- Multiplicative inverse in `LinearCycleSet.toLeftBrace H` is $-(h \cdot h)$. -/
theorem toLeftBrace_inv (h : H) :
    (toLeftBrace H).toGroup.inv h = -lcdot h h := rfl

/-- The $\lambda$-action of `LinearCycleSet.toLeftBrace H` is
$\lambda_h(l) = (-(h \cdot h)) \cdot l$. -/
theorem toLeftBrace_lambda_apply (h l : H) :
    @LeftBrace.lambda H (toLeftBrace H) h l = lcdot (-lcdot h h) l := by
  change -h + braceMul h l = lcdot (-lcdot h h) l
  rw [braceMul_apply, neg_add_cancel_left]

/-- Rump's permutation $\sigma_h(l)$ of `LinearCycleSet.toLeftBrace H` recovers $h \cdot l$. -/
theorem toLeftBrace_sigmaPerm_apply (h l : H) :
    @LeftBrace.sigmaPerm H (toLeftBrace H) h l = lcdot h l := by
  change @LeftBrace.lambda H (toLeftBrace H) (braceInv h) l = lcdot h l
  rw [toLeftBrace_lambda_apply]
  have hi := braceInv_braceInv h
  simp only [braceInv_apply] at hi ⊢
  rw [hi]

end BasicIdentities

end LinearCycleSet


/-- Rump's canonical `LeftBrace.LinearCycleSet` structure on any left brace $A$, sharing $(A, +)$
and setting $a \cdot b = \sigma_a(b) = \lambda_{a^{-1}}(b)$. -/
@[instance_reducible, expose] def toLinearCycleSet (A : Type*) [LeftBrace A] :
    LeftBrace.LinearCycleSet A where
  toAddCommGroup := inferInstance
  lcdot a b := sigmaPerm a b
  bijective_lcdot a := (sigmaPerm a).bijective
  lcdot_add a b c := map_add (lambda a⁻¹) b c
  add_lcdot a b c := by
    simp only [sigmaPerm_apply]
    have hab : a + b = a * lambda a⁻¹ b := add_eq_mul_lambda_inv a b
    have hinv : (a + b)⁻¹ = (lambda a⁻¹ b)⁻¹ * a⁻¹ := by rw [hab, mul_inv_rev]
    rw [hinv, lambda_mul_apply]

/-- Evaluation of `lcdot` in `LeftBrace.toLinearCycleSet A`. -/
@[simp, grind =]
theorem toLinearCycleSet_lcdot {A : Type*} [LeftBrace A] (a b : A) :
    @LeftBrace.LinearCycleSet.lcdot A (toLinearCycleSet A) a b = lambda a⁻¹ b := rfl

/-- Converting a linear cycle set $H$ to a left brace and back recovers the original
`LinearCycleSet` structure. -/
@[simp]
theorem toLinearCycleSet_toLeftBrace (H : Type*) [inst : LeftBrace.LinearCycleSet H] :
    @toLinearCycleSet H (LeftBrace.LinearCycleSet.toLeftBrace H) = inst := by
  refine LeftBrace.LinearCycleSet.ext (fun _ _ ↦ rfl) fun h l ↦ ?_
  exact @LeftBrace.LinearCycleSet.toLeftBrace_sigmaPerm_apply H inst h l


namespace LinearCycleSet

/-- Converting a left brace $A$ to a linear cycle set and back recovers the original `LeftBrace`
structure. -/
@[simp]
theorem toLeftBrace_toLinearCycleSet (A : Type*) [inst : LeftBrace A] :
    @toLeftBrace A (LeftBrace.toLinearCycleSet A) = inst := by
  generalize hlb : @toLeftBrace A (LeftBrace.toLinearCycleSet A) = lb
  have hgrp : lb.toGroup = inst.toGroup := @Group.ext A lb.toGroup inst.toGroup
    (funext fun a ↦ funext fun b ↦ by
      subst hlb
      change (@toLeftBrace A (LeftBrace.toLinearCycleSet A)).toGroup.mul a b = a * b
      rw [@toLeftBrace_mul A (LeftBrace.toLinearCycleSet A) a b,
        LeftBrace.toLinearCycleSet_lcdot, LeftBrace.toLinearCycleSet_lcdot]
      have hsq : LeftBrace.lambda a⁻¹ a = -a⁻¹ := LeftBrace.sqMap_eq_neg_inv a
      rw [hsq, neg_neg, inv_inv, ← LeftBrace.mul_eq_add_lambda])
  have hadd : lb.toAddCommGroup = inst.toAddCommGroup := by
    subst hlb
    rfl
  rcases lb with @⟨g_add₁, g_mul₁, _⟩
  rcases inst with @⟨g_add₂, g_mul₂, _⟩
  dsimp only at hadd hgrp
  subst hadd hgrp
  rfl

/-- Rump's canonical bijection between `LinearCycleSet` structures and `LeftBrace` structures on a
type $H$. -/
def equivLeftBrace (H : Type*) : LinearCycleSet H ≃ LeftBrace H where
  toFun := fun inst ↦ @toLeftBrace H inst
  invFun := fun inst ↦ @LeftBrace.toLinearCycleSet H inst
  left_inv := fun inst ↦ @LeftBrace.toLinearCycleSet_toLeftBrace H inst
  right_inv := fun inst ↦ @toLeftBrace_toLinearCycleSet H inst

/-- Definitional equality for `LeftBrace.LinearCycleSet.equivLeftBrace`. -/
theorem equivLeftBrace_def (H : Type*) :
    equivLeftBrace H =
      { toFun := fun inst ↦ @toLeftBrace H inst
        invFun := fun inst ↦ @LeftBrace.toLinearCycleSet H inst
        left_inv := fun inst ↦ @LeftBrace.toLinearCycleSet_toLeftBrace H inst
        right_inv := fun inst ↦ @toLeftBrace_toLinearCycleSet H inst } := by rfl

/-- Applying `equivLeftBrace` constructs `LinearCycleSet.toLeftBrace`. -/
@[simp, grind =]
theorem equivLeftBrace_apply {H : Type*} (inst : LinearCycleSet H) :
    equivLeftBrace H inst = @toLeftBrace H inst := by rfl

/-- Applying `(equivLeftBrace H).symm` constructs `LeftBrace.toLinearCycleSet`. -/
@[simp, grind =]
theorem equivLeftBrace_symm_apply {H : Type*} (inst : LeftBrace H) :
    (equivLeftBrace H).symm inst = @LeftBrace.toLinearCycleSet H inst := by rfl

/-! ### Trivial linear cycle sets -/

/-- A linear cycle set $H$ is **trivial** if every left translation is the identity:
$h \cdot l = l$ for all $h, l \in H$. -/
def IsTrivial (H : Type*) [LinearCycleSet H] : Prop := ∀ h l : H, lcdot h l = l

/-- Definitional equality for `LeftBrace.LinearCycleSet.IsTrivial`. -/
theorem isTrivial_def (H : Type*) [LinearCycleSet H] :
    IsTrivial H = (∀ h l : H, lcdot h l = l) := by rfl

/-- Unfolding characterization of `LeftBrace.LinearCycleSet.IsTrivial`. -/
@[simp, grind =]
theorem isTrivial_iff {H : Type*} [LinearCycleSet H] :
    IsTrivial H ↔ ∀ h l : H, lcdot h l = l := Iff.rfl

/-- `LinearCycleSet.toLeftBrace H` is a trivial left brace if and only if $H$ is a trivial linear
cycle set. -/
theorem isTrivial_toLeftBrace_iff (H : Type*) [LinearCycleSet H] :
    @LeftBrace.IsTrivial H (toLeftBrace H) ↔ IsTrivial H := by
  rw [@LeftBrace.isTrivial_iff_forall_sigma_eq H (toLeftBrace H), isTrivial_iff]
  refine forall_congr' fun h ↦ forall_congr' fun l ↦ ?_
  change @LeftBrace.sigmaPerm H (toLeftBrace H) h l = l ↔ lcdot h l = l
  rw [toLeftBrace_sigmaPerm_apply]

end LinearCycleSet


/-- `LeftBrace.toLinearCycleSet A` is a trivial linear cycle set if and only if $A$ is a trivial
left brace. -/
theorem isTrivial_toLinearCycleSet_iff (A : Type*) [LeftBrace A] :
    @LeftBrace.LinearCycleSet.IsTrivial A (toLinearCycleSet A) ↔ IsTrivial A := by
  rw [← @LeftBrace.LinearCycleSet.isTrivial_toLeftBrace_iff A (toLinearCycleSet A),
    LeftBrace.LinearCycleSet.toLeftBrace_toLinearCycleSet]


/-- Type wrapper equipping an additive commutative group $G$ with the **trivial linear cycle set**
structure in which $h \cdot l = l$ for all $h, l$. -/
structure TrivialLinearCycleSet (G : Type*) where
  /-- Wrap an element of $G$ into `TrivialLinearCycleSet G`. -/
  ofAdd ::
  /-- Extract the underlying element of $G$ from `TrivialLinearCycleSet G`. -/
  toAdd : G

namespace TrivialLinearCycleSet

variable {G : Type*}

/-- Extensionality for `TrivialLinearCycleSet G`. -/
@[ext]
theorem ext {x y : TrivialLinearCycleSet G} (h : x.toAdd = y.toAdd) : x = y := by
  cases x
  cases y
  exact congrArg ofAdd h

/-- Extracting `toAdd` after `ofAdd` is the identity. -/
@[simp]
theorem toAdd_ofAdd (g : G) : (ofAdd g).toAdd = g := rfl

/-- Wrapping `toAdd` in `ofAdd` recovers the element. -/
@[simp]
theorem ofAdd_toAdd (x : TrivialLinearCycleSet G) : ofAdd x.toAdd = x := rfl

variable (G) in
/-- Canonical equivalence between `TrivialLinearCycleSet G` and $G$. -/
@[expose] def equiv : TrivialLinearCycleSet G ≃ G :=
  ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (G) in
/-- Definitional equality for `LeftBrace.TrivialLinearCycleSet.equiv`. -/
theorem equiv_def : equiv G = ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluation of `TrivialLinearCycleSet.equiv`. -/
@[simp, grind =]
theorem equiv_apply (x : TrivialLinearCycleSet G) : equiv G x = x.toAdd := rfl

/-- Evaluation of `(TrivialLinearCycleSet.equiv G).symm`. -/
@[simp, grind =]
theorem equiv_symm_apply (g : G) : (equiv G).symm g = ofAdd g := rfl

/-- Additive commutative group structure on `TrivialLinearCycleSet G` inherited from $G$. -/
instance instAddCommGroup [AddCommGroup G] : AddCommGroup (TrivialLinearCycleSet G) where
  zero := ofAdd 0
  add x y := ofAdd (x.toAdd + y.toAdd)
  neg x := ofAdd (-x.toAdd)
  sub x y := ofAdd (x.toAdd - y.toAdd)
  nsmul n x := ofAdd (n • x.toAdd)
  zsmul n x := ofAdd (n • x.toAdd)
  add_assoc x y z := ext (add_assoc x.toAdd y.toAdd z.toAdd)
  zero_add x := ext (zero_add x.toAdd)
  add_zero x := ext (add_zero x.toAdd)
  neg_add_cancel x := ext (neg_add_cancel x.toAdd)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.toAdd y.toAdd)
  nsmul_zero x := ext (zero_nsmul x.toAdd)
  nsmul_succ n x := ext (succ_nsmul x.toAdd n)
  zsmul_zero' x := ext (zero_zsmul x.toAdd)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toAdd)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toAdd)
  add_comm x y := ext (add_comm x.toAdd y.toAdd)

/-- Underlying value of $0$ in `TrivialLinearCycleSet G`. -/
@[simp, grind =]
theorem toAdd_zero [AddCommGroup G] : (0 : TrivialLinearCycleSet G).toAdd = 0 := rfl

/-- Underlying value of a sum in `TrivialLinearCycleSet G`. -/
@[simp, grind =]
theorem toAdd_add [AddCommGroup G] (x y : TrivialLinearCycleSet G) :
    (x + y).toAdd = x.toAdd + y.toAdd := rfl

/-- Underlying value of a negation in `TrivialLinearCycleSet G`. -/
@[simp, grind =]
theorem toAdd_neg [AddCommGroup G] (x : TrivialLinearCycleSet G) : (-x).toAdd = -x.toAdd := rfl

/-- Underlying value of a difference in `TrivialLinearCycleSet G`. -/
@[simp, grind =]
theorem toAdd_sub [AddCommGroup G] (x y : TrivialLinearCycleSet G) :
    (x - y).toAdd = x.toAdd - y.toAdd := rfl

/-- Underlying value of an $\mathbb{N}$-multiple in `TrivialLinearCycleSet G`. -/
@[simp, grind =]
theorem toAdd_nsmul [AddCommGroup G] (n : ℕ) (x : TrivialLinearCycleSet G) :
    (n • x).toAdd = n • x.toAdd := rfl

/-- Underlying value of a $\mathbb{Z}$-multiple in `TrivialLinearCycleSet G`. -/
@[simp, grind =]
theorem toAdd_zsmul [AddCommGroup G] (n : ℤ) (x : TrivialLinearCycleSet G) :
    (n • x).toAdd = n • x.toAdd := rfl

variable (G) in
/-- Additive group isomorphism between `TrivialLinearCycleSet G` and $G$. -/
@[expose] def addEquiv [AddCommGroup G] : TrivialLinearCycleSet G ≃+ G where
  toEquiv := equiv G
  map_add' _ _ := rfl

variable (G) in
/-- Definitional equality for `LeftBrace.TrivialLinearCycleSet.addEquiv`. -/
theorem addEquiv_def [AddCommGroup G] :
    addEquiv G = { toEquiv := equiv G, map_add' := fun _ _ ↦ rfl } := rfl

/-- Evaluation of `TrivialLinearCycleSet.addEquiv`. -/
@[simp, grind =]
theorem addEquiv_apply [AddCommGroup G] (x : TrivialLinearCycleSet G) :
    addEquiv G x = x.toAdd := rfl

/-- Evaluation of `(TrivialLinearCycleSet.addEquiv G).symm`. -/
@[simp, grind =]
theorem addEquiv_symm_apply [AddCommGroup G] (g : G) :
    (addEquiv G).symm g = ofAdd g := rfl

/-- Canonical trivial `LinearCycleSet` instance on `TrivialLinearCycleSet G` with
$x \cdot y = y$. -/
instance instLinearCycleSet [AddCommGroup G] :
    LinearCycleSet (TrivialLinearCycleSet G) where
  lcdot _ y := y
  bijective_lcdot _ := Function.bijective_id
  lcdot_add _ _ _ := rfl
  add_lcdot _ _ _ := rfl

/-- On `TrivialLinearCycleSet G`, every left translation acts as the identity. -/
@[simp, grind =]
theorem lcdot_eq [AddCommGroup G] (x y : TrivialLinearCycleSet G) :
    LinearCycleSet.lcdot x y = y := rfl

/-- `TrivialLinearCycleSet G` satisfies `LinearCycleSet.IsTrivial`. -/
theorem isTrivial [AddCommGroup G] : LinearCycleSet.IsTrivial (TrivialLinearCycleSet G) :=
  fun _ _ ↦ rfl

/-- `Nontrivial` instance on `TrivialLinearCycleSet G`. -/
instance instNontrivial [Nontrivial G] : Nontrivial (TrivialLinearCycleSet G) :=
  (equiv G).symm.injective.nontrivial

/-- `Fintype` instance on `TrivialLinearCycleSet G`. -/
instance instFintype [Fintype G] : Fintype (TrivialLinearCycleSet G) :=
  Fintype.ofEquiv G (equiv G).symm

/-- `Finite` instance on `TrivialLinearCycleSet G`. -/
instance instFinite [Finite G] : Finite (TrivialLinearCycleSet G) :=
  Finite.of_equiv G (equiv G).symm

/-- `DecidableEq` instance on `TrivialLinearCycleSet G`. -/
instance instDecidableEq [DecidableEq G] : DecidableEq (TrivialLinearCycleSet G) :=
  (equiv G).decidableEq

end TrivialLinearCycleSet

/-! ### Morphisms and equivalences of linear cycle sets -/

/-- A bundled **homomorphism of linear cycle sets** $f : H \to K$ is an additive group
homomorphism preserving the linear cycle-set operation: $f(h \cdot l) = f(h) \cdot f(l)$. -/
structure LinearCycleSetHom (H K : Type*) [LinearCycleSet H] [LinearCycleSet K]
    extends H →+ K where
  /-- Preservation of the linear cycle-set operation: $f(h \cdot l) = f(h) \cdot f(l)$. -/
  map_lcdot' : ∀ h l : H,
    toFun (LinearCycleSet.lcdot h l) = LinearCycleSet.lcdot (toFun h) (toFun l)

/-- Reinterpret a `LinearCycleSetHom` as an `AddMonoidHom`. -/
add_decl_doc LinearCycleSetHom.toAddMonoidHom

namespace LinearCycleSetHom

variable {H K L M : Type*}
  [LinearCycleSet H] [LinearCycleSet K] [LinearCycleSet L] [LinearCycleSet M]

/-- `FunLike` instance for homomorphisms of linear cycle sets. -/
instance instFunLike : FunLike (LinearCycleSetHom H K) H K where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact DFunLike.coe_injective h

/-- Every `LinearCycleSetHom` is an additive monoid homomorphism. -/
instance instAddMonoidHomClass : AddMonoidHomClass (LinearCycleSetHom H K) H K where
  map_add f := f.map_add'
  map_zero f := f.map_zero'

/-- Extensionality for `LinearCycleSetHom`. -/
@[ext]
theorem ext {f g : LinearCycleSetHom H K} (h : ∀ x : H, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercing `f.toAddMonoidHom` agrees with direct evaluation of `f`. -/
@[simp, grind =]
theorem toAddMonoidHom_apply (f : LinearCycleSetHom H K) (x : H) :
    f.toAddMonoidHom x = f x := rfl

/-- Every homomorphism of linear cycle sets intertwines `lcdot`. -/
@[simp, grind =]
theorem map_lcdot (f : LinearCycleSetHom H K) (h l : H) :
    f (LinearCycleSet.lcdot h l) = LinearCycleSet.lcdot (f h) (f l) :=
  f.map_lcdot' h l

/-- Every homomorphism of linear cycle sets intertwines inverse left translations. -/
@[grind =]
theorem map_lcdotAddEquiv_symm (f : LinearCycleSetHom H K) (h l : H) :
    f ((LinearCycleSet.lcdotAddEquiv h).symm l) =
      (LinearCycleSet.lcdotAddEquiv (f h)).symm (f l) := by
  simp [map_neg]

/-- Underlying `CycleSetHom` of a homomorphism of linear cycle sets. -/
@[expose] def toCycleSetHom (f : LinearCycleSetHom H K) : CycleSetHom H K where
  toFun := f
  map_sigma' := f.map_lcdot

/-- Definitional equality for `LeftBrace.LinearCycleSetHom.toCycleSetHom`. -/
theorem toCycleSetHom_def (f : LinearCycleSetHom H K) :
    f.toCycleSetHom = ⟨f, f.map_lcdot⟩ := rfl

/-- Evaluation of `f.toCycleSetHom`. -/
@[simp, grind =]
theorem toCycleSetHom_apply (f : LinearCycleSetHom H K) (x : H) :
    f.toCycleSetHom x = f x := rfl

variable (H) in
/-- Identity homomorphism on a linear cycle set $H$. -/
@[expose] def id : LinearCycleSetHom H H where
  toAddMonoidHom := AddMonoidHom.id H
  map_lcdot' _ _ := rfl

variable (H) in
/-- Definitional equality for `LeftBrace.LinearCycleSetHom.id`. -/
theorem id_def :
    LinearCycleSetHom.id H =
      { toAddMonoidHom := AddMonoidHom.id H, map_lcdot' := fun _ _ ↦ rfl } :=
  rfl

/-- Evaluation of `LinearCycleSetHom.id`. -/
@[simp, grind =]
theorem id_apply (x : H) : LinearCycleSetHom.id H x = x := rfl

/-- Composition of linear cycle set homomorphisms. -/
@[expose] def comp (g : LinearCycleSetHom K L) (f : LinearCycleSetHom H K) :
    LinearCycleSetHom H L where
  toAddMonoidHom := g.toAddMonoidHom.comp f.toAddMonoidHom
  map_lcdot' h l := by
    change g (f (LinearCycleSet.lcdot h l)) = LinearCycleSet.lcdot (g (f h)) (g (f l))
    rw [f.map_lcdot, g.map_lcdot]

/-- Definitional equality for `LeftBrace.LinearCycleSetHom.comp`. -/
theorem comp_def (g : LinearCycleSetHom K L) (f : LinearCycleSetHom H K) :
    g.comp f =
      { toAddMonoidHom := g.toAddMonoidHom.comp f.toAddMonoidHom
        map_lcdot' := (g.comp f).map_lcdot' } := rfl

/-- Evaluation of a composite linear cycle set homomorphism. -/
@[simp, grind =]
theorem comp_apply (g : LinearCycleSetHom K L) (f : LinearCycleSetHom H K) (x : H) :
    (g.comp f) x = g (f x) := rfl

/-- Right identity law for composition of linear cycle set homomorphisms. -/
@[simp, grind =]
theorem comp_id (f : LinearCycleSetHom H K) : f.comp (LinearCycleSetHom.id H) = f :=
  ext fun _ ↦ rfl

/-- Left identity law for composition of linear cycle set homomorphisms. -/
@[simp, grind =]
theorem id_comp (f : LinearCycleSetHom H K) : (LinearCycleSetHom.id K).comp f = f :=
  ext fun _ ↦ rfl

/-- Associativity of composition of linear cycle set homomorphisms. -/
theorem comp_assoc (h : LinearCycleSetHom L M) (g : LinearCycleSetHom K L)
    (f : LinearCycleSetHom H K) :
    h.comp (g.comp f) = (h.comp g).comp f :=
  ext fun _ ↦ rfl

/-- Additive kernel `{x : H | f x = 0}` of a linear cycle set homomorphism. -/
def ker (f : LinearCycleSetHom H K) : AddSubgroup H := f.toAddMonoidHom.ker

/-- Definitional equality for `LeftBrace.LinearCycleSetHom.ker`. -/
theorem ker_def (f : LinearCycleSetHom H K) : f.ker = f.toAddMonoidHom.ker := by rfl

/-- Membership in `f.ker` holds if and only if $f(x) = 0$. -/
@[simp, grind =]
theorem mem_ker (f : LinearCycleSetHom H K) {x : H} : x ∈ f.ker ↔ f x = 0 := Iff.rfl

/-- Additive range of a linear cycle set homomorphism. -/
def range (f : LinearCycleSetHom H K) : AddSubgroup K := f.toAddMonoidHom.range

/-- Definitional equality for `LeftBrace.LinearCycleSetHom.range`. -/
theorem range_def (f : LinearCycleSetHom H K) : f.range = f.toAddMonoidHom.range := by rfl

/-- Membership in `f.range` holds if and only if $y$ lies in the image of $f$. -/
@[simp, grind =]
theorem mem_range (f : LinearCycleSetHom H K) {y : K} : y ∈ f.range ↔ ∃ x : H, f x = y := Iff.rfl

/-- Rump's functorial conversion of a `LinearCycleSetHom H K` into a `LeftBraceHom` between
`LinearCycleSet.toLeftBrace H` and `LinearCycleSet.toLeftBrace K`. -/
@[expose] def toLeftBraceHom (f : LinearCycleSetHom H K) :
    @LeftBraceHom H K (LinearCycleSet.toLeftBrace H) (LinearCycleSet.toLeftBrace K) :=
  let _ : LeftBrace H := LinearCycleSet.toLeftBrace H
  let _ : LeftBrace K := LinearCycleSet.toLeftBrace K
  { toFun := f
    map_zero' := map_zero f
    map_add' := map_add f
    map_one' := map_zero f
    map_mul' := fun h l ↦ by
      change f (h + LinearCycleSet.lcdot (-LinearCycleSet.lcdot h h) l) =
        f h + LinearCycleSet.lcdot (-LinearCycleSet.lcdot (f h) (f h)) (f l)
      rw [map_add, f.map_lcdot, map_neg, f.map_lcdot] }

end LinearCycleSetHom


/-- Rump's functorial conversion of a `LeftBraceHom A B` into a `LeftBrace.LinearCycleSetHom`
between `toLinearCycleSet A` and `toLinearCycleSet B`. -/
@[expose] def homToLinearCycleSetHom {A B : Type*} [LeftBrace A] [LeftBrace B]
    (f : LeftBraceHom A B) :
    @LeftBrace.LinearCycleSetHom A B (toLinearCycleSet A) (toLinearCycleSet B) :=
  let _ : LeftBrace.LinearCycleSet A := toLinearCycleSet A
  let _ : LeftBrace.LinearCycleSet B := toLinearCycleSet B
  { toAddMonoidHom := f.toAddMonoidHom
    map_lcdot' := fun a b ↦ by
      change f (lambda a⁻¹ b) = lambda (f a)⁻¹ (f b)
      rw [f.map_lambda, map_inv] }


/-- A bundled **isomorphism (equivalence) of linear cycle sets** $e : H \simeq K$ is an additive
group isomorphism preserving the linear cycle-set operation: $e(h \cdot l) = e(h) \cdot e(l)$. -/
structure LinearCycleSetEquiv (H K : Type*) [LinearCycleSet H] [LinearCycleSet K]
    extends H ≃+ K where
  /-- Preservation of the linear cycle-set operation: $e(h \cdot l) = e(h) \cdot e(l)$. -/
  map_lcdot' : ∀ h l : H,
    toFun (LinearCycleSet.lcdot h l) = LinearCycleSet.lcdot (toFun h) (toFun l)

/-- Reinterpret a `LinearCycleSetEquiv` as an `AddEquiv`. -/
add_decl_doc LinearCycleSetEquiv.toAddEquiv

namespace LinearCycleSetEquiv

variable {H K L : Type*} [LinearCycleSet H] [LinearCycleSet K] [LinearCycleSet L]

/-- `EquivLike` instance for equivalences of linear cycle sets. -/
instance instEquivLike : EquivLike (LinearCycleSetEquiv H K) H K where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁
    cases e₂
    congr
    exact AddEquiv.ext (congr_fun h₁)

/-- Every `LinearCycleSetEquiv` is an additive group equivalence. -/
instance instAddEquivClass : AddEquivClass (LinearCycleSetEquiv H K) H K where
  map_add e := e.map_add'

/-- Extensionality for `LinearCycleSetEquiv`. -/
@[ext]
theorem ext {e₁ e₂ : LinearCycleSetEquiv H K} (h : ∀ x : H, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Coercing `e.toAddEquiv` agrees with direct evaluation of `e`. -/
@[simp, grind =]
theorem toAddEquiv_apply (e : LinearCycleSetEquiv H K) (x : H) : e.toAddEquiv x = e x := rfl

/-- Every equivalence of linear cycle sets intertwines `lcdot`. -/
@[simp, grind =]
theorem map_lcdot (e : LinearCycleSetEquiv H K) (h l : H) :
    e (LinearCycleSet.lcdot h l) = LinearCycleSet.lcdot (e h) (e l) :=
  e.map_lcdot' h l

/-- Underlying `LinearCycleSetHom` of a linear cycle set equivalence. -/
@[expose] def toLinearCycleSetHom (e : LinearCycleSetEquiv H K) : LinearCycleSetHom H K where
  toAddMonoidHom := e.toAddEquiv.toAddMonoidHom
  map_lcdot' := e.map_lcdot

/-- Definitional equality for `LeftBrace.LinearCycleSetEquiv.toLinearCycleSetHom`. -/
theorem toLinearCycleSetHom_def (e : LinearCycleSetEquiv H K) :
    e.toLinearCycleSetHom =
      { toAddMonoidHom := e.toAddEquiv.toAddMonoidHom, map_lcdot' := e.map_lcdot } := rfl

/-- Evaluation of `e.toLinearCycleSetHom`. -/
@[simp, grind =]
theorem toLinearCycleSetHom_apply (e : LinearCycleSetEquiv H K) (x : H) :
    e.toLinearCycleSetHom x = e x := rfl

/-- Underlying `CycleSetEquiv` of a linear cycle set equivalence. -/
@[expose] def toCycleSetEquiv (e : LinearCycleSetEquiv H K) : CycleSetEquiv H K where
  toEquiv := e.toAddEquiv.toEquiv
  map_sigma' := e.map_lcdot

/-- Definitional equality for `LeftBrace.LinearCycleSetEquiv.toCycleSetEquiv`. -/
theorem toCycleSetEquiv_def (e : LinearCycleSetEquiv H K) :
    e.toCycleSetEquiv = ⟨e.toAddEquiv.toEquiv, e.map_lcdot⟩ := rfl

/-- Evaluation of `e.toCycleSetEquiv`. -/
@[simp, grind =]
theorem toCycleSetEquiv_apply (e : LinearCycleSetEquiv H K) (x : H) :
    e.toCycleSetEquiv x = e x := rfl

/-- Evaluation of `e.toCycleSetEquiv.symm`. -/
@[simp, grind =]
theorem toCycleSetEquiv_symm_apply (e : LinearCycleSetEquiv H K) (y : K) :
    e.toCycleSetEquiv.symm y = e.symm y := rfl

variable (H) in
/-- Identity equivalence of a linear cycle set $H$. -/
@[expose] def refl : LinearCycleSetEquiv H H where
  toAddEquiv := AddEquiv.refl H
  map_lcdot' _ _ := rfl

variable (H) in
/-- Definitional equality for `LeftBrace.LinearCycleSetEquiv.refl`. -/
theorem refl_def :
    LinearCycleSetEquiv.refl H =
      { toAddEquiv := AddEquiv.refl H, map_lcdot' := fun _ _ ↦ rfl } := rfl

/-- Evaluation of `LinearCycleSetEquiv.refl`. -/
@[simp, grind =]
theorem refl_apply (x : H) : LinearCycleSetEquiv.refl H x = x := rfl

/-- Inverse of a linear cycle set equivalence. -/
@[expose] def symm (e : LinearCycleSetEquiv H K) : LinearCycleSetEquiv K H where
  toAddEquiv := e.toAddEquiv.symm
  map_lcdot' x y := e.toAddEquiv.injective (by
    change e (e.toAddEquiv.symm (LinearCycleSet.lcdot x y)) =
      e (LinearCycleSet.lcdot (e.toAddEquiv.symm x) (e.toAddEquiv.symm y))
    rw [e.map_lcdot]
    exact (e.toAddEquiv.apply_symm_apply _).trans
      (congrArg₂ LinearCycleSet.lcdot
        (e.toAddEquiv.apply_symm_apply x).symm (e.toAddEquiv.apply_symm_apply y).symm))

/-- Definitional equality for `LeftBrace.LinearCycleSetEquiv.symm`. -/
theorem symm_def (e : LinearCycleSetEquiv H K) :
    e.symm = ⟨e.toAddEquiv.symm, e.symm.map_lcdot'⟩ := rfl

/-- Applying `e.toAddEquiv.symm` agrees with `e.symm`. -/
@[simp, grind =]
theorem toAddEquiv_symm_apply (e : LinearCycleSetEquiv H K) (y : K) :
    e.toAddEquiv.symm y = e.symm y := rfl

/-- Applying `e` after `e.symm` yields the identity. -/
@[simp, grind =]
theorem apply_symm_apply (e : LinearCycleSetEquiv H K) (y : K) : e (e.symm y) = y :=
  e.toAddEquiv.apply_symm_apply y

/-- Applying `e.symm` after `e` yields the identity. -/
@[simp, grind =]
theorem symm_apply_apply (e : LinearCycleSetEquiv H K) (x : H) : e.symm (e x) = x :=
  e.toAddEquiv.symm_apply_apply x

/-- Double inverse of a `LinearCycleSetEquiv` recovers the original equivalence. -/
@[simp, grind =]
theorem symm_symm (e : LinearCycleSetEquiv H K) : e.symm.symm = e := by
  ext x
  rfl

/-- Composition of equivalences of linear cycle sets. -/
@[expose] def trans (e₁ : LinearCycleSetEquiv H K) (e₂ : LinearCycleSetEquiv K L) :
    LinearCycleSetEquiv H L where
  toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
  map_lcdot' h l := by
    change e₂ (e₁ (LinearCycleSet.lcdot h l)) = LinearCycleSet.lcdot (e₂ (e₁ h)) (e₂ (e₁ l))
    rw [e₁.map_lcdot, e₂.map_lcdot]

/-- Definitional equality for `LeftBrace.LinearCycleSetEquiv.trans`. -/
theorem trans_def (e₁ : LinearCycleSetEquiv H K) (e₂ : LinearCycleSetEquiv K L) :
    e₁.trans e₂ =
      { toAddEquiv := e₁.toAddEquiv.trans e₂.toAddEquiv
        map_lcdot' := (e₁.trans e₂).map_lcdot' } := rfl

/-- Evaluation of a composite linear cycle set equivalence. -/
@[simp, grind =]
theorem trans_apply (e₁ : LinearCycleSetEquiv H K) (e₂ : LinearCycleSetEquiv K L) (x : H) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Evaluation of the inverse of a composite linear cycle set equivalence. -/
@[simp, grind =]
theorem trans_symm_apply (e₁ : LinearCycleSetEquiv H K) (e₂ : LinearCycleSetEquiv K L) (z : L) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

/-- Upgrade a bijective `LinearCycleSetHom` to a `LinearCycleSetEquiv`. -/
noncomputable def ofBijective (f : LinearCycleSetHom H K) (hf : Function.Bijective f) :
    LinearCycleSetEquiv H K where
  toAddEquiv := AddEquiv.ofBijective f.toAddMonoidHom hf
  map_lcdot' := f.map_lcdot

/-- Definitional equality for `LeftBrace.LinearCycleSetEquiv.ofBijective`. -/
theorem ofBijective_def (f : LinearCycleSetHom H K) (hf : Function.Bijective f) :
    ofBijective f hf =
      { toAddEquiv := AddEquiv.ofBijective f.toAddMonoidHom hf,
        map_lcdot' := f.map_lcdot } := by rfl

/-- Evaluation of `LinearCycleSetEquiv.ofBijective`. -/
@[simp, grind =]
theorem ofBijective_apply (f : LinearCycleSetHom H K) (hf : Function.Bijective f) (x : H) :
    ofBijective f hf x = f x := by rfl

end LinearCycleSetEquiv

/-! ### Ideals, central ideals, socle, and center -/

namespace LinearCycleSet

section IdealsAndCenter

variable {H : Type*} [LinearCycleSet H]

/-- An additive subgroup $I \le H$ of a linear cycle set is an **ideal** (Rump 2007) if it is
invariant under all left translations ($y \in I \implies h \cdot y \in I$) and acts trivially on
the left modulo $I$ ($y \in I \implies y \cdot h - h \in I$). -/
class IsIdeal (I : AddSubgroup H) : Prop where
  /-- Left-translation invariance: $y \in I \implies h \cdot y \in I$. -/
  lcdot_mem : ∀ h : H, ∀ {y : H}, y ∈ I → lcdot h y ∈ I
  /-- Trivial left action modulo $I$: $y \in I \implies y \cdot h - h \in I$. -/
  lcdot_sub_mem : ∀ {y : H}, y ∈ I → ∀ h : H, lcdot y h - h ∈ I

/-- Unfolding characterization of `LeftBrace.LinearCycleSet.IsIdeal`. -/
theorem isIdeal_iff {I : AddSubgroup H} :
    IsIdeal I ↔
      (∀ h : H, ∀ {y : H}, y ∈ I → lcdot h y ∈ I) ∧
        (∀ {y : H}, y ∈ I → ∀ h : H, lcdot y h - h ∈ I) :=
  ⟨fun hI ↦ ⟨hI.lcdot_mem, hI.lcdot_sub_mem⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- The zero subgroup $\bot \le H$ is an ideal of $H$. -/
instance instIsIdealBot : IsIdeal (⊥ : AddSubgroup H) where
  lcdot_mem h {y} hy := by
    rw [AddSubgroup.mem_bot] at hy ⊢
    rw [hy, lcdot_zero]
  lcdot_sub_mem {y} hy h := by
    rw [AddSubgroup.mem_bot] at hy ⊢
    rw [hy, zero_lcdot, sub_self]

/-- The whole group $\top \le H$ is an ideal of $H$. -/
instance instIsIdealTop : IsIdeal (⊤ : AddSubgroup H) where
  lcdot_mem _ {_} _ := AddSubgroup.mem_top _
  lcdot_sub_mem {_} _ _ := AddSubgroup.mem_top _

end IdealsAndCenter

end LinearCycleSet

namespace LinearCycleSetHom

/-- The kernel of any linear cycle set homomorphism $f : H \to K$ is an ideal of $H$. -/
instance instIsIdealKer {H K : Type*} [LinearCycleSet H] [LinearCycleSet K]
    (f : LinearCycleSetHom H K) : LinearCycleSet.IsIdeal f.ker where
  lcdot_mem h {y} hy := by
    rw [mem_ker] at hy ⊢
    rw [f.map_lcdot, hy, LinearCycleSet.lcdot_zero]
  lcdot_sub_mem {y} hy h := by
    rw [mem_ker] at hy ⊢
    rw [map_sub, f.map_lcdot, hy, LinearCycleSet.zero_lcdot, sub_self]

end LinearCycleSetHom

namespace LinearCycleSet

section SocleAndCenter

variable {H : Type*} [LinearCycleSet H]

/-- An additive subgroup $I \le H$ of a linear cycle set is a **central ideal** if elements of $I$
act trivially on the left ($y \in I \implies y \cdot h = h$) and are fixed by all left
translations ($y \in I \implies h \cdot y = y$). -/
class IsCentralIdeal (I : AddSubgroup H) : Prop where
  /-- Trivial left action by elements of $I$: $y \in I \implies y \cdot h = h$. -/
  lcdot_left_eq : ∀ {y : H}, y ∈ I → ∀ h : H, lcdot y h = h
  /-- Trivial action of $H$ on elements of $I$: $y \in I \implies h \cdot y = y$. -/
  lcdot_right_eq : ∀ h : H, ∀ {y : H}, y ∈ I → lcdot h y = y

/-- Unfolding characterization of `LeftBrace.LinearCycleSet.IsCentralIdeal`. -/
theorem isCentralIdeal_iff {I : AddSubgroup H} :
    IsCentralIdeal I ↔
      (∀ {y : H}, y ∈ I → ∀ h : H, lcdot y h = h) ∧
        (∀ h : H, ∀ {y : H}, y ∈ I → lcdot h y = y) :=
  ⟨fun hI ↦ ⟨hI.lcdot_left_eq, hI.lcdot_right_eq⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- Every central ideal of a linear cycle set is in particular an ideal. -/
instance IsCentralIdeal.toIsIdeal (I : AddSubgroup H) [hI : IsCentralIdeal I] : IsIdeal I where
  lcdot_mem h {y} hy := by
    rw [hI.lcdot_right_eq h hy]
    exact hy
  lcdot_sub_mem {y} hy h := by
    rw [hI.lcdot_left_eq hy h, sub_self]
    exact I.zero_mem

/-- The zero subgroup $\bot \le H$ is a central ideal of $H$. -/
instance instIsCentralIdealBot : IsCentralIdeal (⊥ : AddSubgroup H) where
  lcdot_left_eq {y} hy h := by
    rw [AddSubgroup.mem_bot] at hy
    rw [hy, zero_lcdot]
  lcdot_right_eq h {y} hy := by
    rw [AddSubgroup.mem_bot] at hy
    rw [hy, lcdot_zero]

variable (H) in
/-- The **socle** $\mathrm{Soc}(H) = \{y \in H \mid \forall h \in H,\; y \cdot h = h\}$ of a
linear cycle set $H$, as an additive subgroup of $H$. -/
@[expose] def socle : AddSubgroup H where
  carrier := {y : H | ∀ h : H, lcdot y h = h}
  zero_mem' := zero_lcdot
  add_mem' {y₁ y₂} hy₁ hy₂ h := by
    rw [add_lcdot, hy₁ y₂, hy₁ h, hy₂ h]
  neg_mem' {y} hy h := by
    have h0 : lcdot (y + -y) h = h := by rw [add_neg_cancel, zero_lcdot]
    rw [add_lcdot, hy (-y), hy h] at h0
    exact h0

variable (H) in
/-- Definitional equality for `LeftBrace.LinearCycleSet.socle`. -/
theorem socle_def :
    socle H =
      { carrier := {y : H | ∀ h : H, lcdot y h = h}
        zero_mem' := zero_lcdot
        add_mem' := (socle H).add_mem'
        neg_mem' := (socle H).neg_mem' } := rfl

/-- Membership characterization for `LinearCycleSet.socle`. -/
@[simp, grind =]
theorem mem_socle_iff {y : H} : y ∈ socle H ↔ ∀ h : H, lcdot y h = h := Iff.rfl

/-- Rump's theorem that the socle $\mathrm{Soc}(H)$ of any linear cycle set is an ideal of $H$. -/
instance instIsIdealSocle : IsIdeal (socle H) where
  lcdot_mem h {y} hy m := by
    let m' : H := (lcdotAddEquiv h).symm m
    have hm' : lcdot h m' = m := (lcdotAddEquiv h).apply_symm_apply m
    calc
      lcdot (lcdot h y) m = lcdot (lcdot h y) (lcdot h m') := by rw [hm']
      _ = lcdot (h + y) m' := (add_lcdot h y m').symm
      _ = lcdot (y + h) m' := by rw [add_comm]
      _ = lcdot (lcdot y h) (lcdot y m') := add_lcdot y h m'
      _ = lcdot h m' := by rw [hy h, hy m']
      _ = m := hm'
  lcdot_sub_mem {y} hy h := by
    rw [hy h, sub_self]
    exact (socle H).zero_mem

/-- A linear cycle set $H$ is trivial if and only if $\mathrm{Soc}(H) = \top$. -/
theorem isTrivial_iff_socle_eq_top : IsTrivial H ↔ socle H = ⊤ := by
  rw [isTrivial_iff, AddSubgroup.eq_top_iff']
  exact Iff.rfl

variable (H) in
/-- The **center** $\zeta(H) = \{y \in \mathrm{Soc}(H) \mid \forall h \in H,\; h \cdot y = y\}$ of
a linear cycle set $H$, consisting of elements that act trivially on the left and are fixed on the
right. -/
@[expose] def center : AddSubgroup H where
  carrier := {y : H | y ∈ socle H ∧ ∀ h : H, lcdot h y = y}
  zero_mem' := ⟨(socle H).zero_mem, lcdot_zero⟩
  add_mem' {y₁ y₂} hy₁ hy₂ :=
    ⟨(socle H).add_mem hy₁.1 hy₂.1, fun h ↦ by rw [lcdot_add, hy₁.2 h, hy₂.2 h]⟩
  neg_mem' {y} hy :=
    ⟨(socle H).neg_mem hy.1, fun h ↦ by rw [lcdot_neg, hy.2 h]⟩

variable (H) in
/-- Definitional equality for `LeftBrace.LinearCycleSet.center`. -/
theorem center_def :
    center H =
      { carrier := {y : H | y ∈ socle H ∧ ∀ h : H, lcdot h y = y}
        zero_mem' := (center H).zero_mem'
        add_mem' := (center H).add_mem'
        neg_mem' := (center H).neg_mem' } := rfl

/-- Membership characterization for `LinearCycleSet.center`. -/
@[simp, grind =]
theorem mem_center_iff {y : H} :
    y ∈ center H ↔ (∀ h : H, lcdot y h = h) ∧ ∀ h : H, lcdot h y = y := Iff.rfl

/-- The center $\zeta(H)$ is contained in the socle $\mathrm{Soc}(H)$. -/
theorem center_le_socle : center H ≤ socle H :=
  fun _ hy ↦ hy.1

/-- The center $\zeta(H)$ of any linear cycle set is a central ideal. -/
instance instIsCentralIdealCenter : IsCentralIdeal (center H) where
  lcdot_left_eq hy := hy.1
  lcdot_right_eq h _ hy := hy.2 h

/-- Every central ideal of $H$ is contained in $\zeta(H)$, so $\zeta(H)$ is the largest central
ideal of $H$. -/
theorem le_center_of_isCentralIdeal (I : AddSubgroup H) [hI : IsCentralIdeal I] :
    I ≤ center H :=
  fun _ hy ↦ ⟨hI.lcdot_left_eq hy, fun h ↦ hI.lcdot_right_eq h hy⟩

/-- A linear cycle set $H$ is trivial if and only if $\zeta(H) = \top$. -/
theorem isTrivial_iff_center_eq_top : IsTrivial H ↔ center H = ⊤ := by
  rw [isTrivial_iff, AddSubgroup.eq_top_iff']
  refine ⟨fun h y ↦ ⟨h y, fun x ↦ h x y⟩, fun h x y ↦ (h x).1 y⟩

end SocleAndCenter

end LinearCycleSet


/-- On any left brace $A$, the socle of `LeftBrace.toLinearCycleSet A` coincides with the additive
subgroup underlying `LeftBrace.socle A`. -/
theorem socle_toLinearCycleSet (A : Type*) [LeftBrace A] :
    @LeftBrace.LinearCycleSet.socle A (toLinearCycleSet A) =
      IsLeftIdeal.toAddSubgroup (socle A) := by
  ext y
  rw [@LeftBrace.LinearCycleSet.mem_socle_iff A (toLinearCycleSet A), mem_toAddSubgroup_iff,
    mem_socle_iff_lambda_apply]
  refine ⟨fun hy h ↦ ?_, fun hy h ↦ ?_⟩
  · have h1 := hy (lambda y h)
    simp only [toLinearCycleSet_lcdot] at h1
    rw [← lambda_mul_apply, inv_mul_cancel, lambda_one_apply] at h1
    exact h1.symm
  · simp only [toLinearCycleSet_lcdot]
    apply (lambdaAddEquiv y).injective
    change lambda y (lambda y⁻¹ h) = lambda y h
    rw [← lambda_mul_apply, mul_inv_cancel, lambda_one_apply, hy h]

/-- Every left brace ideal $I \le A$ induces a linear cycle set ideal
`IsLeftIdeal.toAddSubgroup I` in `LeftBrace.toLinearCycleSet A`. -/
theorem isIdeal_toAddSubgroup_toLinearCycleSet {A : Type*} [LeftBrace A]
    (I : Subgroup A) [IsIdeal I] :
    @LeftBrace.LinearCycleSet.IsIdeal A (toLinearCycleSet A)
      (IsLeftIdeal.toAddSubgroup I) := by
  refine @LeftBrace.LinearCycleSet.IsIdeal.mk A (toLinearCycleSet A)
    (IsLeftIdeal.toAddSubgroup I) (fun h {y} hy ↦ ?_) (fun {y} hy h ↦ ?_)
  · rw [mem_toAddSubgroup_iff] at hy ⊢
    exact IsLeftIdeal.lambda_mem h⁻¹ hy
  · rw [mem_toAddSubgroup_iff] at hy ⊢
    exact (IsLeftIdeal.isIdeal_iff_lambda_sub_mem I).mp inferInstance y⁻¹ (inv_mem hy) h


namespace LinearCycleSet

/-- Every linear cycle set ideal $I \le H$ is invariant under the $\lambda$-action of
`LinearCycleSet.toLeftBrace H`. -/
theorem IsIdeal.lambda_mem_toLeftBrace {H : Type*} [LinearCycleSet H]
    (I : AddSubgroup H) [hI : IsIdeal I] (a : H) {x : H} (hx : x ∈ I) :
    @LeftBrace.lambda H (toLeftBrace H) a x ∈ I := by
  rw [toLeftBrace_lambda_apply]
  exact hI.lcdot_mem (-lcdot a a) hx

/-- Every linear cycle set ideal $I \le H$ forms a `LeftBrace.IsIdeal` as a subgroup of
`LinearCycleSet.toLeftBrace H`. -/
theorem isIdeal_toLeftBrace {H : Type*} [LinearCycleSet H] (I : AddSubgroup H) [hI : IsIdeal I] :
    @LeftBrace.IsIdeal H (toLeftBrace H)
      (@LeftBrace.toSubgroupOfLambdaInvariant H (toLeftBrace H) I
        fun a _ hx ↦ IsIdeal.lambda_mem_toLeftBrace I a hx) := by
  refine @LeftBrace.isIdeal_toSubgroupOfLambdaInvariant H (toLeftBrace H) I _ fun u hu a ↦ ?_
  rw [toLeftBrace_lambda_apply]
  exact hI.lcdot_sub_mem (I.neg_mem (hI.lcdot_mem u hu)) a

/-- Concrete non-triviality witness: the linear cycle set associated to `ZMod4LeftBrace` is not
trivial ($1 \cdot 1 = 3 \ne 1$ in $\mathbb{Z}/4\mathbb{Z}$). -/
theorem not_isTrivial_zmod4LeftBrace :
    ¬ @IsTrivial ZMod4LeftBrace (LeftBrace.toLinearCycleSet ZMod4LeftBrace) := by
  rw [LeftBrace.isTrivial_toLinearCycleSet_iff]
  exact ZMod4LeftBrace.not_isTrivial

/-- Positive non-vacuity witness: there exists a nontrivial linear cycle set satisfying
`LinearCycleSet.IsTrivial`. -/
theorem exists_nontrivial_isTrivial :
    ∃ (H : Type) (inst : LinearCycleSet H), Nontrivial H ∧ @IsTrivial H inst :=
  ⟨TrivialLinearCycleSet ℤ, inferInstance, inferInstance, TrivialLinearCycleSet.isTrivial⟩

/-- Negative separation witness: there exists a nontrivial linear cycle set not satisfying
`LinearCycleSet.IsTrivial`. -/
theorem exists_nontrivial_not_isTrivial :
    ∃ (H : Type) (inst : LinearCycleSet H), Nontrivial H ∧ ¬ @IsTrivial H inst :=
  ⟨ZMod4LeftBrace, LeftBrace.toLinearCycleSet ZMod4LeftBrace, inferInstance,
    not_isTrivial_zmod4LeftBrace⟩

end LinearCycleSet

end LeftBrace
