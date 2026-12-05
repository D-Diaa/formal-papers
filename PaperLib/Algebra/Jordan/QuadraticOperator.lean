module

public import PaperLib.Algebra.NonAssociative.Jordan.Basic
public import PaperLib.Algebra.NonAssociative.Jordan.Peirce
public import PaperLib.Algebra.NonAssociative.Jordan.SpinFactor

import Mathlib.Tactic.LinearCombination

/-!
# Quadratic Operators, Macdonald's Fundamental Formula, and Jordan Inverses

Operator calculus of commutative Jordan algebras over commutative rings (Jacobson, McCrimmon):

1. **Polarized quadratic and triple multiplication operators**: over `[CommRing R]` and
   `[NonUnitalNonAssocCommRing J]` (without `Invertible (2 : R)` or `IsCommJordan J`), we define
   `CommJordan.polarizedQuadOp` ($U_{x, z} = U_{x+z} - U_x - U_z$), `CommJordan.tripleMulOp`
   ($V_{x, y} = L_{x \circ y} + [L_x, L_y]$), their `R`-bilinear bundlings
   `polarizedQuadOpBilin` and `tripleMulOpBilin`, and unital specializations.
2. **Commutation and polarized operator identities**: over commutative Jordan `R`-algebras we
   prove $L_x U_x = U_x L_x$, $U_x(x) = x \circ (x \circ x)$, and $V_{x, y} \pm V_{y, x}$ without
   `Invertible (2 : R)`, and with `Invertible (2 : R)` we prove anticommutator/commutator
   shifting, $U_{x \circ x} = U_x^2$, and symmetric composition laws (valid in characteristic `3`).
3. **Macdonald's fundamental formula**: with `Invertible (2 : R)`, we prove $U_{U_x(y)} =
   U_x U_y U_x$, $U_{U_x(y), U_x(z)} = U_x U_{y, z} U_x$, and triple-product composition laws.
4. **Operator characterization and algebra of Jordan inverses**: over unital commutative Jordan
   `R`-algebras with `Invertible (2 : R)`, we prove `List.TFAE` between `IsJordanInvertible R x`,
   `IsUnit (quadOp R x)`, surjectivity of `quadOp R x`, and $1 \in \mathrm{range}(U_x)$,
   uniqueness and `IsJordanInvertible.inv`, operator inverse and commutation laws, symmetry,
   `quadOp` and unit-scalar closure, and witnesses on `SpinFactor (dotBilin R)`.

## Main declarations

- `CommJordan.polarizedQuadOp`, `CommJordan.polarizedQuadOpBilin`, `CommJordan.tripleMulOp`,
  `CommJordan.tripleMulOpBilin`
- `CommJordan.commute_mulLeft_quadOp`, `CommJordan.quadOp_mul_self`,
  `CommJordan.quadOp_mul_mulLeft_add_mulLeft_mul_quadOp`,
  `CommJordan.two_smul_polarizedQuadOp_mul_mulLeft_mul_quadOp_add`,
  `CommJordan.two_smul_tripleMulOp_mul_quadOp`
- `CommJordan.quadOp_quadOp`, `CommJordan.polarizedQuadOp_quadOp`, `CommJordan.triple_quadOp_quadOp`
- `CommJordan.isJordanInvertible_tfae`, `CommJordan.IsJordanInverse.unique`,
  `CommJordan.IsJordanInvertible.inv`, `CommJordan.isJordanInvertible_quadOp_iff`
-/

public section

namespace CommJordan

open PaperLib.CommJordan
open scoped PaperLib.CommJordan

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Polarized quadratic operators and triple multiplication operators -/

section PolarizedDefs

variable (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J]

/-- The polarized quadratic operator $U_{x, z} \coloneqq U_{x + z} - U_x - U_z \in
\mathrm{End}_R(J)$ on a commutative nonassociative `R`-algebra `J`. -/
def polarizedQuadOp (x z : J) : Module.End R J := quadOp R (x + z) - quadOp R x - quadOp R z

/-- Operator polarization definition of `CommJordan.polarizedQuadOp`. -/
theorem polarizedQuadOp_def (x z : J) :
    polarizedQuadOp R x z = quadOp R (x + z) - quadOp R x - quadOp R z := by rfl

/-- Evaluation of `CommJordan.polarizedQuadOp` recovers the Jordan triple product. -/
@[simp, grind =] theorem polarizedQuadOp_apply (x z y : J) :
    polarizedQuadOp R x z y = triple R x y z := quadOp_add_sub_quadOp_apply R x y z

/-- Expression of `CommJordan.polarizedQuadOp` in terms of left multiplications:
$U_{x, z} = 2(L_x L_z + L_z L_x - L_{x \circ z})$. -/
theorem polarizedQuadOp_eq_mulLeft (x z : J) :
    polarizedQuadOp R x z = (2 : R) • (LinearMap.mulLeft R x * LinearMap.mulLeft R z +
      LinearMap.mulLeft R z * LinearMap.mulLeft R x - LinearMap.mulLeft R (x * z)) := by
  ext y
  simp only [polarizedQuadOp_apply, triple_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, _root_.mul_apply_eq_comp, LinearMap.mulLeft_apply]
  rw [mul_comm x (z * y), mul_comm z (x * y)]; module

/-- Symmetry $U_{x, z} = U_{z, x}$ of the polarized quadratic operator. -/
theorem polarizedQuadOp_comm (x z : J) : polarizedQuadOp R x z = polarizedQuadOp R z x := by
  ext y; rw [polarizedQuadOp_apply, polarizedQuadOp_apply, triple_comm]

/-- Diagonal specialization $U_{x, x} = 2 U_x$ of the polarized quadratic operator. -/
theorem polarizedQuadOp_self (x : J) : polarizedQuadOp R x x = (2 : R) • quadOp R x := by
  ext y; simp only [polarizedQuadOp_apply, triple_apply, LinearMap.smul_apply, quadOp_apply]
  rw [mul_comm (x * y) x]; module

/-- Left vanishing $U_{0, z} = 0$ of `CommJordan.polarizedQuadOp`. -/
@[simp] theorem polarizedQuadOp_zero_left (z : J) : polarizedQuadOp R 0 z = 0 := by
  rw [polarizedQuadOp_def, zero_add, quadOp_zero, sub_zero, sub_self]

/-- Right vanishing $U_{x, 0} = 0$ of `CommJordan.polarizedQuadOp`. -/
@[simp] theorem polarizedQuadOp_zero_right (x : J) : polarizedQuadOp R x 0 = 0 := by
  rw [polarizedQuadOp_def, add_zero, sub_self, quadOp_zero, sub_zero]

/-- Left negation $U_{-x, z} = -U_{x, z}$ of `CommJordan.polarizedQuadOp`. -/
@[simp] theorem polarizedQuadOp_neg_left (x z : J) :
    polarizedQuadOp R (-x) z = -polarizedQuadOp R x z := by
  ext y; simp only [polarizedQuadOp_apply, triple_apply, LinearMap.neg_apply, neg_mul, mul_neg]
  module

/-- Right negation $U_{x, -z} = -U_{x, z}$ of `CommJordan.polarizedQuadOp`. -/
@[simp] theorem polarizedQuadOp_neg_right (x z : J) :
    polarizedQuadOp R x (-z) = -polarizedQuadOp R x z := by
  rw [polarizedQuadOp_comm R x (-z), polarizedQuadOp_neg_left, polarizedQuadOp_comm]

/-- Left additivity $U_{x_1 + x_2, z} = U_{x_1, z} + U_{x_2, z}$ of `polarizedQuadOp`. -/
theorem polarizedQuadOp_add_left (x₁ x₂ z : J) :
    polarizedQuadOp R (x₁ + x₂) z = polarizedQuadOp R x₁ z + polarizedQuadOp R x₂ z := by
  ext y; simp only [polarizedQuadOp_apply, triple_apply, LinearMap.add_apply, add_mul, mul_add]
  module

/-- Right additivity $U_{x, z_1 + z_2} = U_{x, z_1} + U_{x, z_2}$ of `polarizedQuadOp`. -/
theorem polarizedQuadOp_add_right (x z₁ z₂ : J) :
    polarizedQuadOp R x (z₁ + z₂) = polarizedQuadOp R x z₁ + polarizedQuadOp R x z₂ := by
  rw [polarizedQuadOp_comm, polarizedQuadOp_add_left, polarizedQuadOp_comm R z₁,
    polarizedQuadOp_comm R z₂]

private lemma polarizedQuadOp_sub_left (x₁ x₂ z : J) :
    polarizedQuadOp R (x₁ - x₂) z = polarizedQuadOp R x₁ z - polarizedQuadOp R x₂ z := by
  rw [sub_eq_add_neg, polarizedQuadOp_add_left, polarizedQuadOp_neg_left, ← sub_eq_add_neg]

private lemma polarizedQuadOp_sub_right (x z₁ z₂ : J) :
    polarizedQuadOp R x (z₁ - z₂) = polarizedQuadOp R x z₁ - polarizedQuadOp R x z₂ := by
  rw [sub_eq_add_neg, polarizedQuadOp_add_right, polarizedQuadOp_neg_right, ← sub_eq_add_neg]

/-- Left `R`-linearity $U_{r x, z} = r U_{x, z}$ of `polarizedQuadOp`. -/
theorem polarizedQuadOp_smul_left (r : R) (x z : J) :
    polarizedQuadOp R (r • x) z = r • polarizedQuadOp R x z := by
  have : IsScalarTower R J J := ⟨fun r x y ↦ by
    simp only [smul_eq_mul]; rw [mul_comm, mul_smul_comm, mul_comm]⟩
  ext y
  simp only [polarizedQuadOp_apply, triple_apply, LinearMap.smul_apply, smul_mul_assoc,
    mul_smul_comm]; module

/-- Right `R`-linearity $U_{x, r z} = r U_{x, z}$ of `polarizedQuadOp`. -/
theorem polarizedQuadOp_smul_right (r : R) (x z : J) :
    polarizedQuadOp R x (r • z) = r • polarizedQuadOp R x z := by
  rw [polarizedQuadOp_comm, polarizedQuadOp_smul_left, polarizedQuadOp_comm]

private lemma quadOp_add (x z : J) :
    quadOp R (x + z) = quadOp R x + polarizedQuadOp R x z + quadOp R z := by
  rw [polarizedQuadOp_def]; abel

private lemma quadOp_sub (x z : J) :
    quadOp R (x - z) = quadOp R x - polarizedQuadOp R x z + quadOp R z := by
  rw [sub_eq_add_neg, quadOp_add, polarizedQuadOp_neg_right, quadOp_neg, sub_eq_add_neg]

/-- Bundled `R`-bilinear polarized quadratic operator $(x, z) \mapsto U_{x, z}$. -/
def polarizedQuadOpBilin : J →ₗ[R] J →ₗ[R] Module.End R J :=
  LinearMap.mk₂ R (polarizedQuadOp R) (polarizedQuadOp_add_left R) (polarizedQuadOp_smul_left R)
    (polarizedQuadOp_add_right R) (polarizedQuadOp_smul_right R)

/-- Evaluation of `CommJordan.polarizedQuadOpBilin` recovers `CommJordan.polarizedQuadOp`. -/
@[simp, grind =] theorem polarizedQuadOpBilin_apply (x z : J) :
    polarizedQuadOpBilin R x z = polarizedQuadOp R x z := by rfl

/-- The triple multiplication operator $V_{x, y} \coloneqq L_{x \circ y} + [L_x, L_y] \in
\mathrm{End}_R(J)$ on a commutative nonassociative `R`-algebra `J`. -/
def tripleMulOp (x y : J) : Module.End R J :=
  LinearMap.mulLeft R (x * y) + ⁅LinearMap.mulLeft R x, LinearMap.mulLeft R y⁆

/-- Operator definition of `CommJordan.tripleMulOp`. -/
theorem tripleMulOp_def (x y : J) :
    tripleMulOp R x y =
      LinearMap.mulLeft R (x * y) + ⁅LinearMap.mulLeft R x, LinearMap.mulLeft R y⁆ := by rfl

/-- Pointwise evaluation of `CommJordan.tripleMulOp` on an element `z : J`. -/
@[simp, grind =] theorem tripleMulOp_apply (x y z : J) :
    tripleMulOp R x y z = x * y * z + (x * (y * z) - y * (x * z)) := by
  rw [tripleMulOp_def]
  simp only [LinearMap.add_apply, Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    LinearMap.mulLeft_apply]

/-- Symmetric-form evaluation $V_{x, y}(z) = (x \circ y) \circ z + (z \circ y) \circ x -
(x \circ z) \circ y$. -/
theorem tripleMulOp_apply_eq (x y z : J) :
    tripleMulOp R x y z = x * y * z + z * y * x - x * z * y := by
  rw [tripleMulOp_apply, mul_comm z y, mul_comm (y * z) x, mul_comm (x * z) y, add_sub_assoc]

/-- Scaling relation $2 V_{x, y}(z) = \{x, y, z\}$ between `tripleMulOp` and `triple`. -/
theorem two_smul_tripleMulOp_apply (x y z : J) :
    (2 : R) • tripleMulOp R x y z = triple R x y z := by rw [tripleMulOp_apply_eq, triple_apply]

/-- Scaling relation $2 V_{x, y}(z) = U_{x, z}(y)$ between `tripleMulOp` and `polarizedQuadOp`. -/
theorem two_smul_tripleMulOp_eq_polarizedQuadOp (x y z : J) :
    (2 : R) • tripleMulOp R x y z = polarizedQuadOp R x z y := by
  rw [two_smul_tripleMulOp_apply, polarizedQuadOp_apply]

/-- Left vanishing $V_{0, y} = 0$ of `CommJordan.tripleMulOp`. -/
@[simp] theorem tripleMulOp_zero_left (y : J) : tripleMulOp R 0 y = 0 := by ext z; simp

/-- Right vanishing $V_{x, 0} = 0$ of `CommJordan.tripleMulOp`. -/
@[simp] theorem tripleMulOp_zero_right (x : J) : tripleMulOp R x 0 = 0 := by ext z; simp

/-- Left negation $V_{-x, y} = -V_{x, y}$ of `CommJordan.tripleMulOp`. -/
@[simp] theorem tripleMulOp_neg_left (x y : J) : tripleMulOp R (-x) y = -tripleMulOp R x y := by
  ext z; simp only [tripleMulOp_apply, LinearMap.neg_apply, neg_mul, mul_neg]; abel

/-- Right negation $V_{x, -y} = -V_{x, y}$ of `CommJordan.tripleMulOp`. -/
@[simp] theorem tripleMulOp_neg_right (x y : J) : tripleMulOp R x (-y) = -tripleMulOp R x y := by
  ext z; simp only [tripleMulOp_apply, LinearMap.neg_apply, neg_mul, mul_neg]; abel

/-- Left additivity $V_{x_1 + x_2, y} = V_{x_1, y} + V_{x_2, y}$ of `tripleMulOp`. -/
theorem tripleMulOp_add_left (x₁ x₂ y : J) :
    tripleMulOp R (x₁ + x₂) y = tripleMulOp R x₁ y + tripleMulOp R x₂ y := by
  ext z; simp only [tripleMulOp_apply, LinearMap.add_apply, add_mul, mul_add]; abel

/-- Right additivity $V_{x, y_1 + y_2} = V_{x, y_1} + V_{x, y_2}$ of `tripleMulOp`. -/
theorem tripleMulOp_add_right (x y₁ y₂ : J) :
    tripleMulOp R x (y₁ + y₂) = tripleMulOp R x y₁ + tripleMulOp R x y₂ := by
  ext z; simp only [tripleMulOp_apply, LinearMap.add_apply, add_mul, mul_add]; abel

/-- Left `R`-linearity $V_{r x, y} = r V_{x, y}$ of `tripleMulOp`. -/
theorem tripleMulOp_smul_left (r : R) (x y : J) :
    tripleMulOp R (r • x) y = r • tripleMulOp R x y := by
  have : IsScalarTower R J J := ⟨fun r x y ↦ by
    simp only [smul_eq_mul]; rw [mul_comm, mul_smul_comm, mul_comm]⟩
  ext z; simp only [tripleMulOp_apply, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm]
  module

/-- Right `R`-linearity $V_{x, r y} = r V_{x, y}$ of `tripleMulOp`. -/
theorem tripleMulOp_smul_right (r : R) (x y : J) :
    tripleMulOp R x (r • y) = r • tripleMulOp R x y := by
  have : IsScalarTower R J J := ⟨fun r x y ↦ by
    simp only [smul_eq_mul]; rw [mul_comm, mul_smul_comm, mul_comm]⟩
  ext z; simp only [tripleMulOp_apply, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm]
  module

/-- Outer symmetry $V_{x, y}(z) = V_{z, y}(x)$ of `tripleMulOp`. -/
theorem tripleMulOp_comm_apply (x y z : J) : tripleMulOp R x y z = tripleMulOp R z y x := by
  simp only [tripleMulOp_apply_eq, mul_comm z x]; abel

/-- Diagonal evaluation $V_{x, y}(x) = U_x(y)$ of `tripleMulOp`. -/
@[simp high] theorem tripleMulOp_self_right (x y : J) : tripleMulOp R x y x = quadOp R x y := by
  rw [tripleMulOp_apply, quadOp_apply, mul_comm (x * y) x, mul_comm y x, mul_comm y (x * x)]
  module

/-- Evaluation $U_x(x) = x \circ (x \circ x)$ of the quadratic operator on its own generator. -/
theorem quadOp_self (x : J) : quadOp R x x = x * (x * x) := by
  rw [quadOp_apply, mul_comm (x * x) x]; module

/-- Antisymmetrization $V_{x, y} - V_{y, x} = 2 [L_x, L_y]$ of `tripleMulOp`. -/
theorem tripleMulOp_sub_swap (x y : J) :
    tripleMulOp R x y - tripleMulOp R y x =
      (2 : R) • ⁅(LinearMap.mulLeft R x : Module.End R J), LinearMap.mulLeft R y⁆ := by
  rw [tripleMulOp_def, tripleMulOp_def, mul_comm y x,
    ← lie_skew (LinearMap.mulLeft R x) (LinearMap.mulLeft R y)]; module

/-- Symmetrization $V_{x, y} + V_{y, x} = 2 L_{x \circ y}$ of `tripleMulOp`. -/
theorem tripleMulOp_add_swap (x y : J) :
    tripleMulOp R x y + tripleMulOp R y x = (2 : R) • LinearMap.mulLeft R (x * y) := by
  rw [tripleMulOp_def, tripleMulOp_def, mul_comm y x,
    ← lie_skew (LinearMap.mulLeft R x) (LinearMap.mulLeft R y)]; module

/-- Bundled `R`-bilinear triple multiplication operator $(x, y) \mapsto V_{x, y}$. -/
def tripleMulOpBilin : J →ₗ[R] J →ₗ[R] Module.End R J :=
  LinearMap.mk₂ R (tripleMulOp R) (tripleMulOp_add_left R) (tripleMulOp_smul_left R)
    (tripleMulOp_add_right R) (tripleMulOp_smul_right R)

/-- Evaluation of `CommJordan.tripleMulOpBilin` recovers `CommJordan.tripleMulOp`. -/
@[simp, grind =]
theorem tripleMulOpBilin_apply (x y : J) : tripleMulOpBilin R x y = tripleMulOp R x y := by rfl

end PolarizedDefs

section UnitalSpecializations

variable (R : Type*) {J : Type*} [CommRing R] [NonAssocCommRing J]
  [Module R J] [SMulCommClass R J J]

/-- Evaluation $U_x(1) = x \circ x$ of the quadratic operator on the identity element. -/
@[simp high] theorem quadOp_apply_one (x : J) : quadOp R x 1 = x * x := by
  rw [quadOp_apply, mul_one, mul_one]; module

/-- Right unit specialization $V_{x, 1} = L_x$ of `CommJordan.tripleMulOp`. -/
@[simp] theorem tripleMulOp_one_right (x : J) : tripleMulOp R x 1 = LinearMap.mulLeft R x := by
  ext z; simp [tripleMulOp_apply]

/-- Left unit specialization $V_{1, x} = L_x$ of `CommJordan.tripleMulOp`. -/
@[simp] theorem tripleMulOp_one_left (x : J) : tripleMulOp R 1 x = LinearMap.mulLeft R x := by
  ext z; simp only [tripleMulOp_apply, one_mul, LinearMap.mulLeft_apply]; abel

/-- Right unit specialization $U_{x, 1} = 2 L_x$ of `CommJordan.polarizedQuadOp`. -/
@[simp] theorem polarizedQuadOp_one_right (x : J) :
    polarizedQuadOp R x 1 = (2 : R) • LinearMap.mulLeft R x := by
  ext y
  simp only [polarizedQuadOp_apply, triple_apply, mul_one, one_mul, LinearMap.smul_apply,
    LinearMap.mulLeft_apply]
  rw [mul_comm y x]; module

/-- Left unit specialization $U_{1, x} = 2 L_x$ of `CommJordan.polarizedQuadOp`. -/
@[simp] theorem polarizedQuadOp_one_left (x : J) :
    polarizedQuadOp R 1 x = (2 : R) • LinearMap.mulLeft R x := by
  rw [polarizedQuadOp_comm, polarizedQuadOp_one_right]

end UnitalSpecializations

/-! ### 2. Commutation and polarized operator identities -/

section CommuteWithoutHalf

variable (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J]

private lemma commute_mulLeft_mul_self (x : J) :
    Commute (LinearMap.mulLeft R x) (LinearMap.mulLeft R (x * x)) := by
  ext y; exact (IsJordan.lmul_lmul_comm_lmul x y).symm

/-- Left multiplication $L_x$ commutes with the quadratic operator $U_x$ in any commutative
Jordan `R`-algebra (without assuming `2` is invertible). -/
theorem commute_mulLeft_quadOp (x : J) : Commute (LinearMap.mulLeft R x) (quadOp R x) := by
  rw [quadOp_def]
  exact
    (((Commute.refl (LinearMap.mulLeft R x)).mul_right (Commute.refl _)).smul_right 2).sub_right
      (commute_mulLeft_mul_self R x)

/-- Operator commutation $L_x U_x = U_x L_x$. -/
theorem mulLeft_mul_quadOp (x : J) :
    LinearMap.mulLeft R x * quadOp R x = quadOp R x * LinearMap.mulLeft R x :=
  (commute_mulLeft_quadOp R x).eq

/-- Operator commutation $U_x L_x = L_x U_x$. -/
theorem quadOp_mul_mulLeft (x : J) :
    quadOp R x * LinearMap.mulLeft R x = LinearMap.mulLeft R x * quadOp R x :=
  (commute_mulLeft_quadOp R x).eq.symm

end CommuteWithoutHalf

section OperatorIdentities

private lemma mulLeft_smul_eq (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
    [Module R J] [SMulCommClass R J J] (r : R) (x : J) :
    LinearMap.mulLeft R (r • x) = r • LinearMap.mulLeft R x := by
  ext y
  simp only [LinearMap.mulLeft_apply, LinearMap.smul_apply]
  rw [mul_comm, mul_smul_comm, mul_comm]

variable (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)]

/-- Anticommutator shifting $U_x L_y + L_y U_x = U_{x, x \circ y}$ in $\mathrm{End}_R(J)$. -/
theorem quadOp_mul_mulLeft_add_mulLeft_mul_quadOp (x y : J) :
    quadOp R x * LinearMap.mulLeft R y + LinearMap.mulLeft R y * quadOp R x =
      polarizedQuadOp R x (x * y) := by
  have h5 := mulLeft_mul_mul R x y x
  have hcyc := lie_mulLeft_add_cyclic R x x y
  rw [mul_comm (x * y) x, mul_comm y x] at h5
  rw [mul_comm y x] at hcyc
  rw [quadOp_def, polarizedQuadOp_eq_mulLeft]
  simp only [Ring.lie_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc] at h5 hcyc ⊢
  linear_combination (norm := module) (2 : R) • h5 - hcyc

/-- Polarized anticommutator shifting
$U_{x, z} L_y + L_y U_{x, z} = U_{x, z \circ y} + U_{z, x \circ y}$. -/
theorem polarizedQuadOp_mul_mulLeft_add_mulLeft_mul_polarizedQuadOp (x z y : J) :
    polarizedQuadOp R x z * LinearMap.mulLeft R y +
        LinearMap.mulLeft R y * polarizedQuadOp R x z =
      polarizedQuadOp R x (z * y) + polarizedQuadOp R z (x * y) := by
  have hxz := quadOp_mul_mulLeft_add_mulLeft_mul_quadOp R (x + z) y
  have hx := quadOp_mul_mulLeft_add_mulLeft_mul_quadOp R x y
  have hz := quadOp_mul_mulLeft_add_mulLeft_mul_quadOp R z y
  rw [add_mul, polarizedQuadOp_add_left, polarizedQuadOp_add_right, polarizedQuadOp_add_right]
    at hxz
  rw [polarizedQuadOp_def]; simp only [sub_mul, mul_sub]
  linear_combination (norm := abel) hxz - hx - hz

/-- Commutator shifting $[L_y, U_x] = [U_{x, y}, L_x]$ in $\mathrm{End}_R(J)$. -/
theorem lie_mulLeft_quadOp (x y : J) :
    ⁅LinearMap.mulLeft R y, quadOp R x⁆ = ⁅polarizedQuadOp R x y, LinearMap.mulLeft R x⁆ := by
  have hcyc := lie_mulLeft_add_cyclic R x x y
  rw [mul_comm y x] at hcyc
  rw [quadOp_def, polarizedQuadOp_eq_mulLeft]
  simp only [Ring.lie_def, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    mul_assoc] at hcyc ⊢
  linear_combination (norm := module) -hcyc

/-- Square composition law $U_{x \circ x} = U_x^2$ in $\mathrm{End}_R(J)$. -/
theorem quadOp_mul_self (x : J) : quadOp R (x * x) = quadOp R x * quadOp R x := by
  have hc := (commute_mulLeft_mul_self R x).eq
  have hc2 : LinearMap.mulLeft R x * (LinearMap.mulLeft R (x * x) * LinearMap.mulLeft R x) =
      LinearMap.mulLeft R (x * x) * (LinearMap.mulLeft R x * LinearMap.mulLeft R x) := by
    rw [← mul_assoc, hc, mul_assoc]
  have h2 := mulLeft_mul_mul R x x (x * x)
  rw [mul_comm x (x * x), mulLeft_mul_mul R x x x] at h2
  rw [quadOp_def (R := R) (x * x), quadOp_def (R := R) x]
  simp only [sub_mul, mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc] at h2 ⊢
  rw [hc2] at h2; rw [hc, hc2]
  linear_combination (norm := module) -h2

/-- Symmetric product $U_x U_{x, y} + U_{x, y} U_x = 2 U_{x \circ x, x \circ y}$. -/
theorem quadOp_mul_polarizedQuadOp_add_polarizedQuadOp_mul_quadOp (x y : J) :
    quadOp R x * polarizedQuadOp R x y + polarizedQuadOp R x y * quadOp R x =
      (2 : R) • polarizedQuadOp R (x * x) (x * y) := by
  have hcomm := quadOp_mul_mulLeft R x
  have hxy := quadOp_mul_mulLeft_add_mulLeft_mul_quadOp R x y
  have hxxy := quadOp_mul_mulLeft_add_mulLeft_mul_quadOp R x (x * y)
  have hpol := polarizedQuadOp_mul_mulLeft_add_mulLeft_mul_polarizedQuadOp R x (x * y) x
  rw [mul_comm (x * y) x, polarizedQuadOp_comm R (x * y) (x * x)] at hpol
  have h1 : quadOp R x * (LinearMap.mulLeft R x * LinearMap.mulLeft R y) =
      LinearMap.mulLeft R x * (quadOp R x * LinearMap.mulLeft R y) := by
    rw [← mul_assoc, hcomm, mul_assoc]
  have hkey : quadOp R x * polarizedQuadOp R x y + polarizedQuadOp R x y * quadOp R x =
      (2 : R) • (LinearMap.mulLeft R x * (quadOp R x * LinearMap.mulLeft R y +
          LinearMap.mulLeft R y * quadOp R x) +
        (quadOp R x * LinearMap.mulLeft R y +
          LinearMap.mulLeft R y * quadOp R x) * LinearMap.mulLeft R x) -
      (2 : R) • (quadOp R x * LinearMap.mulLeft R (x * y) +
        LinearMap.mulLeft R (x * y) * quadOp R x) := by
    rw [polarizedQuadOp_eq_mulLeft]
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [h1, show LinearMap.mulLeft R y * (LinearMap.mulLeft R x * quadOp R x) =
      LinearMap.mulLeft R y * (quadOp R x * LinearMap.mulLeft R x) by rw [hcomm]]; module
  rw [hkey, hxy, hxxy, add_comm (LinearMap.mulLeft R x * _), hpol]; module

/-- Symmetric quadratic operator sum
$U_x U_y + U_y U_x + 4 L_y U_x L_y = 4 U_{x \circ y} + U_{x, U_y(x)}$. -/
theorem quadOp_mul_quadOp_add (x y : J) :
    quadOp R x * quadOp R y + quadOp R y * quadOp R x +
        (4 : R) • (LinearMap.mulLeft R y * quadOp R x * LinearMap.mulLeft R y) =
      (4 : R) • quadOp R (x * y) + polarizedQuadOp R x (quadOp R y x) := by
  have h1 := polarizedQuadOp_mul_mulLeft_add_mulLeft_mul_polarizedQuadOp R x (x * y) y
  rw [← quadOp_mul_mulLeft_add_mulLeft_mul_quadOp R x y, polarizedQuadOp_self,
    mul_comm (x * y) y, mul_comm x y] at h1
  have h2 := quadOp_mul_mulLeft_add_mulLeft_mul_quadOp R x (y * y)
  rw [mul_comm x (y * y)] at h2
  rw [quadOp_apply R y x, polarizedQuadOp_sub_right, polarizedQuadOp_smul_right, mul_comm x y,
    quadOp_def R y]
  simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc] at h1 ⊢
  linear_combination (norm := module) (2 : R) • h1 - h2

/-- Sandwiching left multiplication by $U_x$: $2 U_x L_w U_x = U_{x \circ x, U_x(w)}$. -/
theorem two_smul_quadOp_mul_mulLeft_mul_quadOp (x w : J) :
    (2 : R) • (quadOp R x * LinearMap.mulLeft R w * quadOp R x) =
      polarizedQuadOp R (x * x) (quadOp R x w) := by
  have hl := congrArg (quadOp R x * ·) (quadOp_mul_mulLeft_add_mulLeft_mul_quadOp R x w)
  have hr := congrArg (· * quadOp R x) (quadOp_mul_mulLeft_add_mulLeft_mul_quadOp R x w)
  have hxx := quadOp_mul_mulLeft_add_mulLeft_mul_quadOp R (x * x) w; rw [quadOp_mul_self] at hxx
  have hpol := quadOp_mul_polarizedQuadOp_add_polarizedQuadOp_mul_quadOp R x (x * w)
  rw [quadOp_apply R x w, polarizedQuadOp_sub_right, polarizedQuadOp_smul_right]
  simp only [add_mul, mul_add, mul_assoc] at hl hr hxx ⊢
  linear_combination (norm := module) hl + hr - hxx + hpol

/-- Degree-$(2, 1)$ polarization of $U_x U_{x, v} + U_{x, v} U_x = 2 U_{x \circ x, x \circ v}$
valid in all characteristics $\ne 2$ (including characteristic `3`). -/
private lemma polarizedQuadOp_mul_polarizedQuadOp_add (x z v : J) :
    polarizedQuadOp R x z * polarizedQuadOp R x v +
        polarizedQuadOp R x v * polarizedQuadOp R x z +
        quadOp R x * polarizedQuadOp R z v + polarizedQuadOp R z v * quadOp R x =
      (2 : R) • polarizedQuadOp R (x * x) (z * v) +
        (4 : R) • polarizedQuadOp R (x * z) (x * v) := by
  apply (isUnit_of_invertible (2 : R)).smul_left_cancel.mp
  have hp := quadOp_mul_polarizedQuadOp_add_polarizedQuadOp_mul_quadOp R (z + x) v
  have hm := quadOp_mul_polarizedQuadOp_add_polarizedQuadOp_mul_quadOp R (z - x) v
  have hz := quadOp_mul_polarizedQuadOp_add_polarizedQuadOp_mul_quadOp R z v
  have hzx_add : (z + x) * (z + x) = z * z + (2 : R) • (x * z) + x * x := by
    simp only [add_mul, mul_add, mul_comm z x, two_smul]; abel
  have hzx_sub : (z - x) * (z - x) = z * z - (2 : R) • (x * z) + x * x := by
    simp only [sub_mul, mul_sub, mul_comm z x, two_smul]; abel
  rw [quadOp_add, polarizedQuadOp_comm R z x, polarizedQuadOp_add_left R z x v,
    hzx_add, add_mul z x v, polarizedQuadOp_add_left, polarizedQuadOp_add_left,
    polarizedQuadOp_smul_left, polarizedQuadOp_add_right, polarizedQuadOp_add_right,
    polarizedQuadOp_add_right] at hp
  rw [quadOp_sub, polarizedQuadOp_comm R z x, polarizedQuadOp_sub_left R z x v,
    hzx_sub, sub_mul z x v, polarizedQuadOp_add_left, polarizedQuadOp_sub_left,
    polarizedQuadOp_smul_left, polarizedQuadOp_sub_right, polarizedQuadOp_sub_right,
    polarizedQuadOp_sub_right] at hm
  simp only [add_mul, mul_add, sub_mul, mul_sub] at hp hm
  linear_combination (norm := module) hp + hm - (2 : R) • hz

/-- Polarized sandwich identity
$2(U_{x, z} L_w U_x + U_x L_w U_{x, z}) = 2 U_{x \circ z, U_x(w)} + U_{x \circ x, U_{x, z}(w)}$. -/
theorem two_smul_polarizedQuadOp_mul_mulLeft_mul_quadOp_add (x z w : J) :
    (2 : R) • (polarizedQuadOp R x z * LinearMap.mulLeft R w * quadOp R x +
        quadOp R x * LinearMap.mulLeft R w * polarizedQuadOp R x z) =
      (2 : R) • polarizedQuadOp R (x * z) (quadOp R x w) +
        polarizedQuadOp R (x * x) (polarizedQuadOp R x z w) := by
  have e1l := congrArg (polarizedQuadOp R x z * ·) (quadOp_mul_mulLeft_add_mulLeft_mul_quadOp R x w)
  have e1r := congrArg (· * polarizedQuadOp R x z) (quadOp_mul_mulLeft_add_mulLeft_mul_quadOp R x w)
  have h2 := polarizedQuadOp_mul_mulLeft_add_mulLeft_mul_polarizedQuadOp R x z w
  have e2l := congrArg (quadOp R x * ·) h2; have e2r := congrArg (· * quadOp R x) h2
  have hdeg := polarizedQuadOp_mul_polarizedQuadOp_add R x z (x * w)
  have hzw := quadOp_mul_polarizedQuadOp_add_polarizedQuadOp_mul_quadOp R x (z * w)
  have hxz := quadOp_mul_polarizedQuadOp_add_polarizedQuadOp_mul_quadOp R x z
  have hxz_l := congrArg (· * LinearMap.mulLeft R w) hxz
  have hxz_r := congrArg (LinearMap.mulLeft R w * ·) hxz
  have hshift := polarizedQuadOp_mul_mulLeft_add_mulLeft_mul_polarizedQuadOp R (x * x) (x * z) w
  rw [quadOp_apply R x w, polarizedQuadOp_sub_right, polarizedQuadOp_smul_right,
    polarizedQuadOp_apply R x z w, triple_apply, mul_comm (x * w) z, mul_comm (z * w) x,
    polarizedQuadOp_smul_right, polarizedQuadOp_sub_right, polarizedQuadOp_add_right]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
    at e1l e1r e2l e2r hxz_l hxz_r hshift ⊢
  linear_combination (norm := module) e1l + e1r + e2l + e2r - hxz_l - hxz_r -
    (2 : R) • hshift + hdeg + hzw

/-- Intertwining identity $V_{x, y} U_x = U_x V_{y, x}$ in $\mathrm{End}_R(J)$. -/
theorem tripleMulOp_mul_quadOp_eq_quadOp_mul_tripleMulOp (x y : J) :
    tripleMulOp R x y * quadOp R x = quadOp R x * tripleMulOp R y x := by
  have hcomm := quadOp_mul_mulLeft R x
  have hshift := quadOp_mul_mulLeft_add_mulLeft_mul_quadOp R x y
  have hlie := lie_mulLeft_quadOp R x (x * y)
  have h1 : LinearMap.mulLeft R x * (LinearMap.mulLeft R y * quadOp R x) +
      quadOp R x * (LinearMap.mulLeft R x * LinearMap.mulLeft R y) =
      LinearMap.mulLeft R x * polarizedQuadOp R x (x * y) := by
    rw [← mul_assoc (quadOp R x), hcomm, mul_assoc, ← mul_add, add_comm, hshift]
  have h2 : LinearMap.mulLeft R y * (LinearMap.mulLeft R x * quadOp R x) +
      quadOp R x * (LinearMap.mulLeft R y * LinearMap.mulLeft R x) =
      polarizedQuadOp R x (x * y) * LinearMap.mulLeft R x := by
    rw [← hcomm, ← mul_assoc, ← mul_assoc, ← add_mul, add_comm, hshift]
  rw [tripleMulOp_def, tripleMulOp_def, mul_comm y x]
  simp only [Ring.lie_def] at hlie ⊢
  simp only [add_mul, mul_add, sub_mul, mul_sub, mul_assoc]
  linear_combination (norm := abel) hlie + h1 - h2

/-- Composition identity $2 V_{x, y} U_x = U_{U_x(y), x}$ in $\mathrm{End}_R(J)$. -/
theorem two_smul_tripleMulOp_mul_quadOp (x y : J) :
    (2 : R) • (tripleMulOp R x y * quadOp R x) = polarizedQuadOp R (quadOp R x y) x := by
  set D : Module.End R J := ⁅LinearMap.mulLeft R x, LinearMap.mulLeft R y⁆
  have hDx_eq : D x = x * (x * y) - x * x * y := by
    simp only [D, Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
      LinearMap.mulLeft_apply, mul_comm y x, mul_comm y (x * x)]
  have hD_mulLeft : ∀ a : J, ⁅D, LinearMap.mulLeft R a⁆ = LinearMap.mulLeft R (D a) := fun a ↦ by
    simpa only [D, Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
      LinearMap.mulLeft_apply] using lie_lie_mulLeft R x y a
  have hDxx : D (x * x) = (2 : R) • (x * D x) := by
    have hev := DFunLike.congr_fun (hD_mulLeft x) x
    simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
      LinearMap.mulLeft_apply] at hev
    rw [mul_comm (D x) x] at hev; linear_combination (norm := module) hev
  have hD_quadOp : D * quadOp R x - quadOp R x * D = polarizedQuadOp R (D x) x := by
    have hl1 := hD_mulLeft x
    have hl2 := hD_mulLeft (x * x)
    rw [hDxx, mulLeft_smul_eq R] at hl2
    rw [quadOp_def, polarizedQuadOp_eq_mulLeft R (D x) x, mul_comm (D x) x]
    simp only [Ring.lie_def] at hl1 hl2
    have hl1_l := congrArg (· * LinearMap.mulLeft R x) hl1
    have hl1_r := congrArg (LinearMap.mulLeft R x * ·) hl1
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc] at hl1_l hl1_r hl2 ⊢
    linear_combination (norm := module) (2 : R) • hl1_l + (2 : R) • hl1_r - hl2
  have hsum : tripleMulOp R x y * quadOp R x + quadOp R x * tripleMulOp R y x =
      polarizedQuadOp R (quadOp R x y) x := by
    have hL := quadOp_mul_mulLeft_add_mulLeft_mul_quadOp R x (x * y)
    rw [polarizedQuadOp_comm R x (x * (x * y))] at hL
    have hrhs : polarizedQuadOp R (quadOp R x y) x =
        polarizedQuadOp R (x * (x * y)) x + polarizedQuadOp R (D x) x := by
      rw [hDx_eq, quadOp_apply,
        show (2 : R) • (x * (x * y)) - x * x * y = x * (x * y) + (x * (x * y) - x * x * y) by
          module,
        polarizedQuadOp_add_left]
    have hskew : ⁅(LinearMap.mulLeft R y : Module.End R J), LinearMap.mulLeft R x⁆ = -D := by
      simpa only [D] using (lie_skew (LinearMap.mulLeft R y) (LinearMap.mulLeft R x)).symm
    rw [hrhs, tripleMulOp_def R x y, tripleMulOp_def R y x, mul_comm y x, hskew]
    simp only [add_mul, mul_add, mul_neg]
    linear_combination (norm := abel) hL + hD_quadOp
  rw [← hsum, ← tripleMulOp_mul_quadOp_eq_quadOp_mul_tripleMulOp, two_smul]

/-- Composition identity $2 U_x V_{y, x} = U_{U_x(y), x}$ in $\mathrm{End}_R(J)$. -/
theorem two_smul_quadOp_mul_tripleMulOp (x y : J) :
    (2 : R) • (quadOp R x * tripleMulOp R y x) = polarizedQuadOp R (quadOp R x y) x := by
  rw [← tripleMulOp_mul_quadOp_eq_quadOp_mul_tripleMulOp, two_smul_tripleMulOp_mul_quadOp]

end OperatorIdentities

/-! ### 3. Macdonald's fundamental formula -/

section FundamentalFormula

variable (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)]

/-- Macdonald's fundamental composition formula $U_{U_x(y)} = U_x U_y U_x$ in
$\mathrm{End}_R(J)$. -/
theorem quadOp_quadOp (x y : J) :
    quadOp R (quadOp R x y) = quadOp R x * quadOp R y * quadOp R x := by
  apply (isUnit_of_invertible (2 : R)).smul_left_cancel.mp
  have hpol := two_smul_polarizedQuadOp_mul_mulLeft_mul_quadOp_add R x (x * y) y
  have hshift := quadOp_mul_mulLeft_add_mulLeft_mul_quadOp R x y
  have hyy := two_smul_quadOp_mul_mulLeft_mul_quadOp R x (y * y)
  have hmid_l := congrArg (LinearMap.mulLeft R y * ·) (two_smul_quadOp_mul_mulLeft_mul_quadOp R x y)
  have hmid_r := congrArg (· * LinearMap.mulLeft R y) (two_smul_quadOp_mul_mulLeft_mul_quadOp R x y)
  have hmid_shift :=
    polarizedQuadOp_mul_mulLeft_add_mulLeft_mul_polarizedQuadOp R (x * x) (quadOp R x y) y
  have heval : polarizedQuadOp R x (x * y) y = quadOp R x (y * y) + quadOp R x y * y := by
    simpa only [LinearMap.add_apply, _root_.mul_apply_eq_comp, LinearMap.mulLeft_apply,
      mul_comm y (quadOp R x y)] using DFunLike.congr_fun hshift.symm y
  have hdiag : (2 : R) • polarizedQuadOp R (x * (x * y)) (quadOp R x y) -
      polarizedQuadOp R (x * x * y) (quadOp R x y) = (2 : R) • quadOp R (quadOp R x y) := by
    rw [← polarizedQuadOp_smul_left, ← polarizedQuadOp_sub_left, ← quadOp_apply,
      polarizedQuadOp_self]
  rw [heval, polarizedQuadOp_add_right, ← hshift] at hpol
  rw [polarizedQuadOp_comm R (quadOp R x y) (x * x * y)] at hmid_shift
  rw [quadOp_def R y]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
    at hpol hmid_l hmid_r hmid_shift hyy ⊢
  linear_combination (norm := module) -hpol + hmid_l + hmid_r + hmid_shift + hyy - hdiag

/-- Elementwise Macdonald fundamental formula $U_{U_x(y)}(z) = U_x(U_y(U_x(z)))$. -/
theorem quadOp_quadOp_apply (x y z : J) :
    quadOp R (quadOp R x y) z = quadOp R x (quadOp R y (quadOp R x z)) := by
  simpa only [_root_.mul_apply_eq_comp] using DFunLike.congr_fun (quadOp_quadOp R x y) z

/-- Polarized fundamental formula $U_{U_x(y), U_x(z)} = U_x U_{y, z} U_x$ in $\mathrm{End}_R(J)$. -/
theorem polarizedQuadOp_quadOp (x y z : J) :
    polarizedQuadOp R (quadOp R x y) (quadOp R x z) =
      quadOp R x * polarizedQuadOp R y z * quadOp R x := by
  rw [polarizedQuadOp_def, ← map_add (quadOp R x) y z, quadOp_quadOp, quadOp_quadOp,
    quadOp_quadOp, polarizedQuadOp_def]; simp only [sub_mul, mul_sub]

/-- Elementwise triple-product formula $\{U_x(y), w, U_x(z)\} = U_x(\{y, U_x(w), z\})$. -/
theorem triple_quadOp_quadOp (x y z w : J) :
    triple R (quadOp R x y) w (quadOp R x z) = quadOp R x (triple R y (quadOp R x w) z) := by
  simpa only [polarizedQuadOp_apply, _root_.mul_apply_eq_comp] using
    DFunLike.congr_fun (polarizedQuadOp_quadOp R x y z) w

/-- Elementwise triple-multiplication formula $V_{U_x(y), w}(U_x(z)) = U_x(V_{y, U_x(w)}(z))$. -/
theorem tripleMulOp_quadOp_apply (x y z w : J) :
    tripleMulOp R (quadOp R x y) w (quadOp R x z) =
      quadOp R x (tripleMulOp R y (quadOp R x w) z) := by
  apply (isUnit_of_invertible (2 : R)).smul_left_cancel.mp
  rw [two_smul_tripleMulOp_apply, ← map_smul, two_smul_tripleMulOp_apply, triple_quadOp_quadOp]

end FundamentalFormula

/-! ### 4. Operator characterization and algebra of Jordan inverses -/

section JordanInverseWitnessAndScalar

variable {R J : Type*} [CommRing R] [NonAssocCommRing J] [Module R J] [SMulCommClass R J J]

/-- Chosen Jordan inverse of a Jordan-invertible element `x : J`. When `J` is a commutative Jordan
`R`-algebra with `Invertible (2 : R)`, this witness is unique by `IsJordanInverse.unique`. -/
noncomputable def IsJordanInvertible.inv {x : J} (hx : IsJordanInvertible R x) : J :=
  ((isJordanInvertible_iff R x).mp hx).choose

/-- Specification of `CommJordan.IsJordanInvertible.inv`: `hx.inv` is a Jordan inverse of `x`. -/
theorem IsJordanInvertible.isJordanInverse_inv {x : J} (hx : IsJordanInvertible R x) :
    IsJordanInverse R x hx.inv := ((isJordanInvertible_iff R x).mp hx).choose_spec

/-- Defining equation $U_x(x^{-1}) = x$ for `CommJordan.IsJordanInvertible.inv`. -/
theorem IsJordanInvertible.quadOp_inv {x : J} (hx : IsJordanInvertible R x) :
    quadOp R x hx.inv = x := ((isJordanInverse_iff R x hx.inv).mp hx.isJordanInverse_inv).1

/-- Defining equation $U_x(x^{-1} \circ x^{-1}) = 1$ for `CommJordan.IsJordanInvertible.inv`. -/
theorem IsJordanInvertible.quadOp_inv_mul_self {x : J} (hx : IsJordanInvertible R x) :
    quadOp R x (hx.inv * hx.inv) = 1 :=
  ((isJordanInverse_iff R x hx.inv).mp hx.isJordanInverse_inv).2

/-- Unit-scalar scaling of Jordan inverses: if `y` is a Jordan inverse of `x` and `u : Rˣ`, then
`u⁻¹ • y` is a Jordan inverse of `u • x`. -/
theorem IsJordanInverse.smul_unit (u : Rˣ) {x y : J} (h : IsJordanInverse R x y) :
    IsJordanInverse R ((u : R) • x) ((↑u⁻¹ : R) • y) := by
  obtain ⟨h1, h2⟩ := (isJordanInverse_iff R x y).mp h
  rw [isJordanInverse_iff]
  refine ⟨?_, ?_⟩
  · rw [quadOp_smul, LinearMap.smul_apply, map_smul, h1, smul_smul, sq, mul_assoc, u.mul_inv,
      mul_one]
  · have hyy : ((↑u⁻¹ : R) • y) * ((↑u⁻¹ : R) • y) = ((↑u⁻¹ : R) ^ 2) • (y * y) := by
      rw [mul_smul_comm, mul_comm ((↑u⁻¹ : R) • y) y, mul_smul_comm, smul_smul, sq]
    rw [hyy, quadOp_smul, LinearMap.smul_apply, map_smul, h2, smul_smul, ← mul_pow, u.mul_inv,
      one_pow, one_smul]

/-- Scaling by a unit `u : Rˣ` preserves Jordan invertibility. -/
theorem isJordanInvertible_smul_unit_iff (u : Rˣ) (x : J) :
    IsJordanInvertible R ((u : R) • x) ↔ IsJordanInvertible R x := by
  rw [isJordanInvertible_iff, isJordanInvertible_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨(u : R) • y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨(↑u⁻¹ : R) • y, hy.smul_unit u⟩⟩
  simpa only [inv_inv, smul_smul, u.inv_mul, one_smul] using hy.smul_unit u⁻¹

end JordanInverseWitnessAndScalar

section JordanInverseCharacterization

private lemma eq_inv_of_mul_mul_eq {M : Type*} [Monoid M] {u r a : M}
    (hl : r * u = 1) (hr : u * r = 1) (h : u * a * u = u) : a = r := by
  calc a = r * (u * a * u) * r := by
        rw [← mul_assoc, ← mul_assoc, hl, one_mul, mul_assoc, hr, mul_one]
    _ = r := by rw [h, hl, one_mul]

section ImplicitRing

variable {R J : Type*} [CommRing R] [NonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)]

private lemma IsJordanInverse.quadOp_mul_quadOp_both {x y : J} (h : IsJordanInverse R x y) :
    CommJordan.quadOp R x * CommJordan.quadOp R y = 1 ∧
      CommJordan.quadOp R y * CommJordan.quadOp R x = 1 := by
  obtain ⟨h1, h2⟩ := (isJordanInverse_iff R x y).mp h
  have hW'x : (CommJordan.quadOp R x * CommJordan.quadOp R (y * y)) * CommJordan.quadOp R x = 1 :=
    by rw [← quadOp_quadOp R x (y * y), h2, quadOp_one]
  have hxW : CommJordan.quadOp R x * (CommJordan.quadOp R (y * y) * CommJordan.quadOp R x) = 1 :=
    by simpa only [mul_assoc] using hW'x
  have hWx : (CommJordan.quadOp R (y * y) * CommJordan.quadOp R x) * CommJordan.quadOp R x = 1 :=
    left_inv_eq_right_inv hW'x hxW ▸ hW'x
  have hyW : CommJordan.quadOp R y = CommJordan.quadOp R (y * y) * CommJordan.quadOp R x :=
    eq_inv_of_mul_mul_eq hWx hxW (by rw [← quadOp_quadOp R x y, h1])
  exact ⟨by rwa [hyW], by rwa [hyW]⟩

/-- If `y` is a Jordan inverse of `x`, then $U_x U_y = \mathrm{id}_J$ in $\mathrm{End}_R(J)$. -/
theorem IsJordanInverse.quadOp_mul_quadOp {x y : J} (h : IsJordanInverse R x y) :
    CommJordan.quadOp R x * CommJordan.quadOp R y = 1 := h.quadOp_mul_quadOp_both.1

/-- If `y` is a Jordan inverse of `x`, then $U_y U_x = \mathrm{id}_J$ in $\mathrm{End}_R(J)$. -/
theorem IsJordanInverse.quadOp_mul_quadOp_symm {x y : J} (h : IsJordanInverse R x y) :
    CommJordan.quadOp R y * CommJordan.quadOp R x = 1 := h.quadOp_mul_quadOp_both.2

/-- Uniqueness of Jordan inverses in a unital commutative Jordan `R`-algebra with `Invertible 2`. -/
theorem IsJordanInverse.unique {x y₁ y₂ : J}
    (h₁ : IsJordanInverse R x y₁) (h₂ : IsJordanInverse R x y₂) : y₁ = y₂ := by
  have hx₁ := ((isJordanInverse_iff R x y₁).mp h₁).1
  have hx₂ := ((isJordanInverse_iff R x y₂).mp h₂).1
  calc
    y₁ = CommJordan.quadOp R y₁ (CommJordan.quadOp R x y₁) := by
      rw [← _root_.mul_apply_eq_comp, h₁.quadOp_mul_quadOp_symm, one_apply_eq_self]
    _ = y₂ := by
      rw [hx₁, ← hx₂, ← _root_.mul_apply_eq_comp, h₁.quadOp_mul_quadOp_symm, one_apply_eq_self]

/-- If `y` is a Jordan inverse of `x`, then $V_{x, y} = \mathrm{id}_J$ in $\mathrm{End}_R(J)$. -/
theorem IsJordanInverse.tripleMulOp_eq_one {x y : J} (h : IsJordanInverse R x y) :
    tripleMulOp R x y = 1 := by
  have hmul : tripleMulOp R x y * CommJordan.quadOp R x = CommJordan.quadOp R x :=
    (isUnit_of_invertible (2 : R)).smul_left_cancel.mp (by
      rw [two_smul_tripleMulOp_mul_quadOp, ((isJordanInverse_iff R x y).mp h).1,
        polarizedQuadOp_self])
  rw [← mul_one (tripleMulOp R x y), ← h.quadOp_mul_quadOp, ← mul_assoc, hmul, h.quadOp_mul_quadOp]

/-- If `y` is a Jordan inverse of `x`, then $x \circ y = 1$. -/
theorem IsJordanInverse.mul_eq_one {x y : J} (h : IsJordanInverse R x y) : x * y = 1 := by
  simpa only [tripleMulOp_apply, mul_one, mul_comm y x, sub_self, add_zero, one_apply_eq_self] using
    DFunLike.congr_fun h.tripleMulOp_eq_one 1

/-- If `y` is a Jordan inverse of `x`, then $y \circ x = 1$. -/
theorem IsJordanInverse.mul_comm_eq_one {x y : J} (h : IsJordanInverse R x y) : y * x = 1 := by
  rw [mul_comm, h.mul_eq_one]

/-- If `y` is a Jordan inverse of `x`, then $L_x$ and $L_y$ commute in $\mathrm{End}_R(J)$. -/
theorem IsJordanInverse.commute_mulLeft {x y : J} (h : IsJordanInverse R x y) :
    Commute (LinearMap.mulLeft R x) (LinearMap.mulLeft R y) := by
  have hv := h.tripleMulOp_eq_one
  have hm1 : LinearMap.mulLeft R (1 : J) = (1 : Module.End R J) := by ext z; simp
  rw [tripleMulOp_def, h.mul_eq_one, hm1, Ring.lie_def] at hv
  exact sub_eq_zero.mp (by linear_combination (norm := abel) hv)

/-- If `y` is a Jordan inverse of `x`, then $L_x$ commutes with $U_y$ in $\mathrm{End}_R(J)$. -/
theorem IsJordanInverse.commute_mulLeft_quadOp {x y : J} (h : IsJordanInverse R x y) :
    Commute (LinearMap.mulLeft R x) (CommJordan.quadOp R y) := by
  change LinearMap.mulLeft R x * CommJordan.quadOp R y =
    CommJordan.quadOp R y * LinearMap.mulLeft R x
  calc
    LinearMap.mulLeft R x * CommJordan.quadOp R y =
        CommJordan.quadOp R y * (CommJordan.quadOp R x * LinearMap.mulLeft R x) *
          CommJordan.quadOp R y := by rw [← mul_assoc, h.quadOp_mul_quadOp_symm, one_mul]
    _ = CommJordan.quadOp R y * LinearMap.mulLeft R x *
          (CommJordan.quadOp R x * CommJordan.quadOp R y) := by
      rw [quadOp_mul_mulLeft]; simp only [mul_assoc]
    _ = CommJordan.quadOp R y * LinearMap.mulLeft R x := by rw [h.quadOp_mul_quadOp, mul_one]

/-- Symmetry of Jordan inverses: if `y` is a Jordan inverse of `x`, then `x` is a Jordan inverse
of `y`. -/
theorem IsJordanInverse.symm {x y : J} (h : IsJordanInverse R x y) : IsJordanInverse R y x := by
  have hx := ((isJordanInverse_iff R x y).mp h).1
  rw [isJordanInverse_iff]
  refine ⟨?_, ?_⟩
  · rw [← hx, ← _root_.mul_apply_eq_comp, h.quadOp_mul_quadOp_symm, one_apply_eq_self]
  · rw [← quadOp_apply_one R x, ← _root_.mul_apply_eq_comp, h.quadOp_mul_quadOp_symm,
      one_apply_eq_self]

/-- Any Jordan inverse `y` of `x` coincides with `hx.inv`. -/
theorem IsJordanInvertible.inv_eq_of_isJordanInverse {x y : J}
    (hx : IsJordanInvertible R x) (hy : IsJordanInverse R x y) : hx.inv = y :=
  hx.isJordanInverse_inv.unique hy

/-- The Jordan inverse `hx.inv` of a Jordan-invertible element `x` is itself Jordan-invertible. -/
theorem IsJordanInvertible.isJordanInvertible_inv {x : J} (hx : IsJordanInvertible R x) :
    IsJordanInvertible R hx.inv :=
  (isJordanInvertible_iff R hx.inv).mpr ⟨x, hx.isJordanInverse_inv.symm⟩

/-- Every Jordan-invertible element admits a unique Jordan inverse. -/
theorem existsUnique_isJordanInverse_of_isJordanInvertible {x : J}
    (hx : IsJordanInvertible R x) : ∃! y : J, IsJordanInverse R x y :=
  ⟨hx.inv, hx.isJordanInverse_inv, fun _ hy ↦ (hx.inv_eq_of_isJordanInverse hy).symm⟩

/-- Double-inverse involution $(x^{-1})^{-1} = x$ for `CommJordan.IsJordanInvertible.inv`. -/
@[simp] theorem IsJordanInvertible.inv_inv {x : J} (hx : IsJordanInvertible R x) :
    hx.isJordanInvertible_inv.inv = x :=
  hx.isJordanInvertible_inv.inv_eq_of_isJordanInverse hx.isJordanInverse_inv.symm

/-- Right inverse multiplication identity $x \circ x^{-1} = 1$. -/
@[simp] theorem IsJordanInvertible.mul_inv {x : J} (hx : IsJordanInvertible R x) :
    x * hx.inv = 1 := hx.isJordanInverse_inv.mul_eq_one

/-- Left inverse multiplication identity $x^{-1} \circ x = 1$. -/
@[simp] theorem IsJordanInvertible.inv_mul {x : J} (hx : IsJordanInvertible R x) :
    hx.inv * x = 1 := hx.isJordanInverse_inv.mul_comm_eq_one

/-- Right operator inverse identity $U_x U_{x^{-1}} = 1$ in $\mathrm{End}_R(J)$. -/
@[simp] theorem IsJordanInvertible.quadOp_mul_quadOp_inv {x : J} (hx : IsJordanInvertible R x) :
    CommJordan.quadOp R x * CommJordan.quadOp R hx.inv = 1 :=
  hx.isJordanInverse_inv.quadOp_mul_quadOp

/-- Left operator inverse identity $U_{x^{-1}} U_x = 1$ in $\mathrm{End}_R(J)$. -/
@[simp] theorem IsJordanInvertible.quadOp_inv_mul_quadOp {x : J} (hx : IsJordanInvertible R x) :
    CommJordan.quadOp R hx.inv * CommJordan.quadOp R x = 1 :=
  hx.isJordanInverse_inv.quadOp_mul_quadOp_symm

/-- Quadratic-product closure of Jordan inverses: if `y` is the Jordan inverse of `x` and `w` is
the Jordan inverse of `z`, then $U_y(w)$ is the Jordan inverse of $U_x(z)$. -/
theorem IsJordanInverse.quadOp {x y z w : J}
    (hx : IsJordanInverse R x y) (hz : IsJordanInverse R z w) :
    IsJordanInverse R (CommJordan.quadOp R x z) (CommJordan.quadOp R y w) := by
  have hzw := ((isJordanInverse_iff R z w).mp hz).1
  rw [isJordanInverse_iff]
  refine ⟨?_, ?_⟩
  · rw [quadOp_quadOp_apply, ← _root_.mul_apply_eq_comp (CommJordan.quadOp R x)
      (CommJordan.quadOp R y), hx.quadOp_mul_quadOp, one_apply_eq_self, hzw]
  · have hop : CommJordan.quadOp R (CommJordan.quadOp R x z) *
        CommJordan.quadOp R (CommJordan.quadOp R y w) = 1 := by
      rw [quadOp_quadOp, quadOp_quadOp]
      calc
        CommJordan.quadOp R x * CommJordan.quadOp R z * CommJordan.quadOp R x *
            (CommJordan.quadOp R y * CommJordan.quadOp R w * CommJordan.quadOp R y) =
          CommJordan.quadOp R x * CommJordan.quadOp R z *
            (CommJordan.quadOp R x * CommJordan.quadOp R y) *
            CommJordan.quadOp R w * CommJordan.quadOp R y := by simp only [mul_assoc]
        _ = 1 := by
          rw [hx.quadOp_mul_quadOp, mul_one, mul_assoc (CommJordan.quadOp R x),
            hz.quadOp_mul_quadOp, mul_one, hx.quadOp_mul_quadOp]
    simpa only [_root_.mul_apply_eq_comp, quadOp_apply_one, one_apply_eq_self] using
      DFunLike.congr_fun hop 1

end ImplicitRing

section ExplicitRing

variable (R : Type*) {J : Type*} [CommRing R] [NonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)]

private lemma isUnit_quadOp_of_quadOp_eq_one {x z : J} (hz : quadOp R x z = 1) :
    IsUnit (quadOp R x) := by
  have h : quadOp R x * quadOp R z * quadOp R x = 1 := by
    rw [← quadOp_quadOp R x z, hz, quadOp_one]
  exact isUnit_iff_exists_and_exists.mpr ⟨⟨_, by simpa only [mul_assoc] using h⟩, ⟨_, h⟩⟩

private lemma isJordanInvertible_of_isUnit_quadOp {x : J} (hu : IsUnit (quadOp R x)) :
    IsJordanInvertible R x := by
  obtain ⟨u, hu_eq⟩ := hu
  let y : J := (↑u⁻¹ : Module.End R J) x
  have hy1 : quadOp R x y = x := by
    change quadOp R x ((↑u⁻¹ : Module.End R J) x) = x
    rw [← hu_eq, ← _root_.mul_apply_eq_comp, u.mul_inv, one_apply_eq_self]
  have hUy : quadOp R y = (↑u⁻¹ : Module.End R J) :=
    eq_inv_of_mul_mul_eq u.inv_mul u.mul_inv (by rw [hu_eq, ← quadOp_quadOp R x y, hy1])
  have hy2 : quadOp R x (y * y) = 1 := by
    rw [← quadOp_apply_one R y, ← _root_.mul_apply_eq_comp, ← hu_eq, hUy, u.mul_inv,
      one_apply_eq_self]
  exact (isJordanInvertible_iff R x).mpr ⟨y, (isJordanInverse_iff R x y).mpr ⟨hy1, hy2⟩⟩

/-- An element `x : J` is Jordan-invertible if and only if its quadratic operator $U_x$ is a unit
in $\mathrm{End}_R(J)$. -/
theorem isJordanInvertible_iff_isUnit_quadOp (x : J) :
    IsJordanInvertible R x ↔ IsUnit (quadOp R x) := by
  refine ⟨fun hx ↦ ?_, isJordanInvertible_of_isUnit_quadOp R⟩
  obtain ⟨y, hy⟩ := (isJordanInvertible_iff R x).mp hx
  exact isUnit_quadOp_of_quadOp_eq_one R (((isJordanInverse_iff R x y).mp hy).2)

/-- An element `x : J` is Jordan-invertible if and only if $1 \in \mathrm{range}(U_x)$. -/
theorem isJordanInvertible_iff_exists_quadOp_eq_one (x : J) :
    IsJordanInvertible R x ↔ ∃ z : J, quadOp R x z = 1 := by
  refine ⟨fun hx ↦ ?_, fun ⟨z, hz⟩ ↦ isJordanInvertible_of_isUnit_quadOp R
    (isUnit_quadOp_of_quadOp_eq_one R hz)⟩
  obtain ⟨y, hy⟩ := (isJordanInvertible_iff R x).mp hx
  exact ⟨y * y, ((isJordanInverse_iff R x y).mp hy).2⟩

/-- An element `x : J` is Jordan-invertible if and only if $U_x$ is surjective on `J`. -/
theorem isJordanInvertible_iff_surjective_quadOp (x : J) :
    IsJordanInvertible R x ↔ Function.Surjective (quadOp R x) :=
  ⟨fun hx ↦ ((Module.End.isUnit_iff (quadOp R x)).mp
    ((isJordanInvertible_iff_isUnit_quadOp R x).mp hx)).2,
    fun hsurj ↦ (isJordanInvertible_iff_exists_quadOp_eq_one R x).mpr (hsurj 1)⟩

/-- Four-way equivalence characterizing Jordan invertibility via operator invertibility,
surjectivity, and $1 \in \mathrm{range}(U_x)$. -/
theorem isJordanInvertible_tfae (x : J) :
    List.TFAE [IsJordanInvertible R x, IsUnit (quadOp R x),
      Function.Surjective (quadOp R x), ∃ z : J, quadOp R x z = 1] := by
  refine List.tfae_of_forall (b := IsJordanInvertible R x) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact (isJordanInvertible_iff_isUnit_quadOp R x).symm
  · exact (isJordanInvertible_iff_surjective_quadOp R x).symm
  · exact (isJordanInvertible_iff_exists_quadOp_eq_one R x).symm

/-- Symmetry of the `CommJordan.IsJordanInverse` relation. -/
theorem isJordanInverse_comm (x y : J) : IsJordanInverse R x y ↔ IsJordanInverse R y x :=
  ⟨IsJordanInverse.symm, IsJordanInverse.symm⟩

/-- For all `x, z : J`, $U_x(z)$ is Jordan-invertible if and only if both `x` and `z` are
Jordan-invertible. -/
theorem isJordanInvertible_quadOp_iff (x z : J) :
    IsJordanInvertible R (quadOp R x z) ↔
      IsJordanInvertible R x ∧ IsJordanInvertible R z := by
  refine ⟨fun hxz ↦ ?_, ?_⟩
  · have hu : IsUnit (quadOp R x * quadOp R z * quadOp R x) := by
      rw [← quadOp_quadOp R x z]
      exact (isJordanInvertible_iff_isUnit_quadOp R (quadOp R x z)).mp hxz
    obtain ⟨u, hu_eq⟩ := hu
    have hl : (↑u⁻¹ * quadOp R x * quadOp R z) * quadOp R x = 1 := by
      rw [mul_assoc, mul_assoc, ← mul_assoc (quadOp R x), ← hu_eq, u.inv_mul]
    have hr : quadOp R x * (quadOp R z * quadOp R x * ↑u⁻¹) = 1 := by
      rw [← mul_assoc, ← mul_assoc, ← hu_eq, u.mul_inv]
    obtain ⟨ux, hux_eq⟩ := isUnit_iff_exists_and_exists.mpr ⟨⟨_, hr⟩, ⟨_, hl⟩⟩
    have hz_eq : quadOp R z = ↑ux⁻¹ * (u : Module.End R J) * ↑ux⁻¹ := by
      rw [hu_eq, ← hux_eq, ← mul_assoc, ← mul_assoc, ux.inv_mul, one_mul, mul_assoc, ux.mul_inv,
        mul_one]
    exact ⟨(isJordanInvertible_iff_isUnit_quadOp R x).mpr ⟨ux, hux_eq⟩,
      (isJordanInvertible_iff_isUnit_quadOp R z).mpr
        (hz_eq ▸ (ux⁻¹.isUnit.mul u.isUnit).mul ux⁻¹.isUnit)⟩
  · rintro ⟨hx, hz⟩
    obtain ⟨y, hy⟩ := (isJordanInvertible_iff R x).mp hx
    obtain ⟨w, hw⟩ := (isJordanInvertible_iff R z).mp hz
    exact (isJordanInvertible_iff R (quadOp R x z)).mpr ⟨quadOp R y w, hy.quadOp hw⟩

end ExplicitRing

end JordanInverseCharacterization

/-! ### 5. Non-vacuity and separation witnesses on quadratic spin factors -/

section SpinFactorWitnesses

variable (R : Type*) [CommRing R] [Nontrivial R] [Invertible (2 : R)]

/-- Over any nontrivial commutative ring `R` in which `2` is invertible, `SpinFactor (dotBilin R)`
contains an active Jordan-invertible element `x = ⟨0, (1, 0)⟩` distinct from `1` whose quadratic
operator $U_x$ is a unit in `Module.End R (SpinFactor (dotBilin R))`. -/
theorem exists_ne_one_isJordanInvertible_spinFactor_dotBilin :
    ∃ x : SpinFactor (dotBilin R),
      x ≠ 1 ∧ IsJordanInvertible R x ∧ IsUnit (quadOp R x) := by
  let x : SpinFactor (dotBilin R) := ⟨0, (1, 0)⟩
  have hx1 : x ≠ 1 := fun h ↦
    zero_ne_one (by simpa only [SpinFactor.one_scalar, x] using congrArg SpinFactor.scalar h)
  have hx_inv : IsJordanInvertible R x := by
    rw [SpinFactor.isJordanInvertible_iff]
    simp only [dotBilin_apply, sq, mul_zero, mul_one, add_zero, zero_sub, x]
    exact isUnit_one.neg
  exact ⟨x, hx1, hx_inv, (isJordanInvertible_iff_isUnit_quadOp R x).mp hx_inv⟩

/-- Over any nontrivial commutative ring `R` in which `2` is invertible, `SpinFactor (dotBilin R)`
contains a nonzero element `x = ⟨1, (1, 0)⟩` that is not Jordan-invertible and whose quadratic
operator $U_x$ is not surjective. -/
theorem exists_ne_zero_not_surjective_quadOp_spinFactor_dotBilin :
    ∃ x : SpinFactor (dotBilin R),
      x ≠ 0 ∧ ¬ IsJordanInvertible R x ∧ ¬ Function.Surjective (quadOp R x) := by
  let x : SpinFactor (dotBilin R) := ⟨1, (1, 0)⟩
  have hx0 : x ≠ 0 := fun h ↦
    one_ne_zero (by simpa only [SpinFactor.zero_scalar, x] using congrArg SpinFactor.scalar h)
  have hx_ninv : ¬ IsJordanInvertible R x := by
    rw [SpinFactor.isJordanInvertible_iff]
    simp only [dotBilin_apply, sq, mul_one, mul_zero, add_zero, sub_self, x]
    exact not_isUnit_zero
  exact ⟨x, hx0, hx_ninv, mt (isJordanInvertible_iff_surjective_quadOp R x).mpr hx_ninv⟩

end SpinFactorWitnesses

end CommJordan
