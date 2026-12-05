module

public import PaperLib.Algebra.Jordan.QuadraticOperator

import PaperLib.Algebra.Jordan.Derivation
import Mathlib.Tactic.LinearCombination

/-!
# McCrimmon Homotopes, Isotopes, and Structure Symmetries of Jordan Algebras

Deformed operator products, homotopes, and unital isotopes of commutative Jordan algebras over
commutative rings, following M. Koecher and K. McCrimmon:

1. **McCrimmon $u$-homotope carrier**: over any commutative ring `R` and commutative
   nonassociative `R`-algebra `J` (without assuming `Invertible (2 : R)` or `IsCommJordan J`), we
   define `CommJordan.JordanHomotope R u` ($J^{(u)}$) with deformed multiplication
   $x \circ_u y = V_{x, u}(y) = (x \circ u) \circ y + (y \circ u) \circ x - (x \circ y) \circ u$,
   equipping $J^{(u)}$ with `NonUnitalNonAssocCommRing`, `Module R`, `SMulCommClass`,
   `IsScalarTower`, and `R`-linear equivalence `JordanHomotope.toJordanLinearEquiv`.
2. **Homotope operators, commutative Jordan identity, and transitivity**: when `IsCommJordan J`
   and `Invertible (2 : R)`, we prove $x \circ_u x = U_x(u)$, the operator composition laws
   $U^{(u)}_x = U_x U_u$, $U^{(u)}_{x, z} = U_{x, z} U_u$, and $V^{(u)}_{x, y} = V_{x, U_u(y)}$,
   deduce `IsCommJordan (JordanHomotope R u)`, and establish iterated homotope transitivity
   `JordanHomotope.iteratedHomotopeRingEquiv` ($(J^{(u)})^{(v)} \simeq J^{(U_u(v))}$) alongside
   `JordanHomotope.homotopeOneRingEquiv` ($J^{(1)} \simeq J$).
3. **Unital isotopes, invertibility, recovery of $J$, and structure symmetries**: for
   `hu : IsJordanInvertible R u` in a unital commutative Jordan `R`-algebra with
   `Invertible (2 : R)`, we define the unital `R`-algebra `CommJordan.JordanIsotope R hu` with
   multiplicative identity `hu.inv`, prove `isJordanInvertible_isotope_iff` with explicit
   inverse $U_{u^{-1}}(x^{-1})$, recover $J$ via `JordanHomotope.iteratedIsotopeRecoverRingEquiv`,
   and construct the structure homomorphism `quadOpHomotopeRingHom` ($U_w \colon J^{(U_w(u))} \to
   J^{(u)}$) and isomorphisms `quadOpHomotopeRingEquiv`, `quadOpIsotopeRingEquiv`, and
   `quadOpMulSelfIsotopeRingEquiv`, together with non-vacuity and separation witnesses on
   `SpinFactor (dotBilin R)`.

## Main declarations

- `CommJordan.JordanHomotope`, `CommJordan.JordanHomotope.ofJordan`,
  `CommJordan.JordanHomotope.toJordan`, `CommJordan.JordanHomotope.toJordanLinearEquiv`
- `CommJordan.JordanHomotope.quadOp_homotope_val`, `CommJordan.JordanHomotope.quadOp_homotope_eq`,
  `CommJordan.JordanHomotope.polarizedQuadOp_homotope_val`,
  `CommJordan.JordanHomotope.tripleMulOp_homotope_val`,
  `CommJordan.JordanHomotope.instIsCommJordan`
- `CommJordan.JordanHomotope.iteratedHomotopeRingEquiv`,
  `CommJordan.JordanHomotope.homotopeOneRingEquiv`,
  `CommJordan.JordanHomotope.iteratedIsotopeRecoverRingEquiv`
- `CommJordan.JordanIsotope`, `CommJordan.JordanIsotope.ofJordan`,
  `CommJordan.JordanIsotope.toJordan`, `CommJordan.isJordanInvertible_isotope_iff`,
  `CommJordan.quadOpHomotopeRingHom`, `CommJordan.quadOpHomotopeRingEquiv`,
  `CommJordan.quadOpIsotopeRingEquiv`, `CommJordan.quadOpMulSelfIsotopeRingEquiv`
-/

public section

namespace CommJordan

open PaperLib.CommJordan
open scoped PaperLib.CommJordan

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. McCrimmon $u$-homotope carrier and deformed algebra structure -/

/-- McCrimmon's $u$-homotope $J^{(u)}$ of an `R`-algebra `J` at an element `u : J`, carrying the
same underlying `R`-module as `J` with deformed multiplication $x \circ_u y = V_{x, u}(y)$. -/
@[ext]
structure JordanHomotope (R : Type*) {J : Type*} (u : J) where
  /-- Underlying element of `J`. -/
  val : J

namespace JordanHomotope

section CarrierEquiv

variable (R : Type*) {J : Type*} (u : J)

/-- Canonical bijection $J \simeq J^{(u)}$ wrapping an element of `J` in `JordanHomotope R u`. -/
def ofJordan : J ≃ JordanHomotope R u := ⟨fun x ↦ ⟨x⟩, fun x ↦ x.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical bijection $J^{(u)} \simeq J$ extracting the underlying element of `J`. -/
def toJordan : JordanHomotope R u ≃ J := (ofJordan R u).symm

/-- Underlying element of `ofJordan R u x`. -/
@[simp, grind =] theorem ofJordan_apply_val (x : J) : (ofJordan R u x).val = x := by rfl

/-- Evaluation of `toJordan R u` extracts the underlying element of `J`. -/
@[simp, grind =] theorem toJordan_apply (x : JordanHomotope R u) : toJordan R u x = x.val := by rfl

/-- The inverse of `ofJordan R u` is `toJordan R u`. -/
@[simp, grind =] theorem ofJordan_symm : (ofJordan R u).symm = toJordan R u := by rfl

/-- The inverse of `toJordan R u` is `ofJordan R u`. -/
@[simp, grind =] theorem toJordan_symm : (toJordan R u).symm = ofJordan R u := by rfl

/-- Inverse evaluation of `ofJordan` extracts the underlying element of `J`. -/
theorem ofJordan_symm_apply (x : JordanHomotope R u) : (ofJordan R u).symm x = x.val := by rfl

/-- Inverse evaluation of `toJordan` wraps an element of `J` in `JordanHomotope R u`. -/
theorem toJordan_symm_apply (x : J) : (toJordan R u).symm x = ofJordan R u x := by rfl

/-- Left-inverse identity for `toJordan` and `ofJordan`. -/
theorem toJordan_ofJordan (x : J) : toJordan R u (ofJordan R u x) = x := by rfl

/-- Right-inverse identity for `ofJordan` and `toJordan`. -/
theorem ofJordan_toJordan (x : JordanHomotope R u) :
    ofJordan R u (toJordan R u x) = x := by rfl

/-- Wrapping `x.val` recovers `x` in `JordanHomotope R u`. -/
@[simp] theorem ofJordan_val (x : JordanHomotope R u) : ofJordan R u x.val = x := by rfl

/-- Nontriviality of `J` transfers to `JordanHomotope R u`. -/
instance instNontrivial [Nontrivial J] : Nontrivial (JordanHomotope R u) :=
  (ofJordan R u).injective.nontrivial

end CarrierEquiv

section RingAndModule

variable {R J : Type*} {u : J}

/-- Zero element of `JordanHomotope R u`. -/
instance instZero [Zero J] : Zero (JordanHomotope R u) := ⟨⟨0⟩⟩

/-- Addition on `JordanHomotope R u`. -/
instance instAdd [Add J] : Add (JordanHomotope R u) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `JordanHomotope R u`. -/
instance instNeg [Neg J] : Neg (JordanHomotope R u) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `JordanHomotope R u`. -/
instance instSub [Sub J] : Sub (JordanHomotope R u) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Scalar multiplication on `JordanHomotope R u`. -/
instance instSMul {S : Type*} [SMul S J] : SMul S (JordanHomotope R u) := ⟨fun s x ↦ ⟨s • x.val⟩⟩

/-- Underlying element of `0 : JordanHomotope R u`. -/
@[simp, grind =] theorem zero_val [Zero J] : (0 : JordanHomotope R u).val = 0 := by rfl

/-- Underlying element of a sum in `JordanHomotope R u`. -/
@[simp, grind =] theorem add_val [Add J] (x y : JordanHomotope R u) :
    (x + y).val = x.val + y.val := by rfl

/-- Underlying element of a negation in `JordanHomotope R u`. -/
@[simp, grind =] theorem neg_val [Neg J] (x : JordanHomotope R u) : (-x).val = -x.val := by rfl

/-- Underlying element of a difference in `JordanHomotope R u`. -/
@[simp, grind =] theorem sub_val [Sub J] (x y : JordanHomotope R u) :
    (x - y).val = x.val - y.val := by rfl

/-- Underlying element of a scalar multiple in `JordanHomotope R u`. -/
@[simp, grind =] theorem smul_val {S : Type*} [SMul S J] (s : S) (x : JordanHomotope R u) :
    (s • x).val = s • x.val := by rfl

/-- `ofJordan R u` preserves `0`. -/
@[simp] theorem ofJordan_zero [Zero J] : ofJordan R u 0 = 0 := by rfl

/-- `ofJordan R u` preserves addition. -/
@[simp] theorem ofJordan_add [Add J] (x y : J) :
    ofJordan R u (x + y) = ofJordan R u x + ofJordan R u y := by rfl

/-- `ofJordan R u` preserves negation. -/
@[simp] theorem ofJordan_neg [Neg J] (x : J) : ofJordan R u (-x) = -ofJordan R u x := by rfl

/-- `ofJordan R u` preserves subtraction. -/
@[simp] theorem ofJordan_sub [Sub J] (x y : J) :
    ofJordan R u (x - y) = ofJordan R u x - ofJordan R u y := by rfl

/-- `ofJordan R u` preserves scalar multiplication. -/
@[simp] theorem ofJordan_smul {S : Type*} [SMul S J] (s : S) (x : J) :
    ofJordan R u (s • x) = s • ofJordan R u x := by rfl

/-- Additive abelian group structure on `JordanHomotope R u`. -/
instance instAddCommGroup [AddCommGroup J] : AddCommGroup (JordanHomotope R u) where
  add_assoc x y z := JordanHomotope.ext (add_assoc x.val y.val z.val)
  zero_add x := JordanHomotope.ext (zero_add x.val)
  add_zero x := JordanHomotope.ext (add_zero x.val)
  nsmul := (· • ·)
  nsmul_zero x := JordanHomotope.ext (zero_nsmul x.val)
  nsmul_succ n x := JordanHomotope.ext (succ_nsmul x.val n)
  zsmul := (· • ·)
  zsmul_zero' x := JordanHomotope.ext (SubNegMonoid.zsmul_zero' x.val)
  zsmul_succ' n x := JordanHomotope.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := JordanHomotope.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := JordanHomotope.ext (neg_add_cancel x.val)
  add_comm x y := JordanHomotope.ext (add_comm x.val y.val)
  sub_eq_add_neg x y := JordanHomotope.ext (sub_eq_add_neg x.val y.val)

/-- Module structure on `JordanHomotope R u`. -/
instance instModule {S : Type*} [Semiring S] [AddCommGroup J] [Module S J] :
    Module S (JordanHomotope R u) where
  one_smul x := JordanHomotope.ext (one_smul S x.val)
  mul_smul r s x := JordanHomotope.ext (mul_smul r s x.val)
  smul_zero r := JordanHomotope.ext (smul_zero r)
  smul_add r x y := JordanHomotope.ext (smul_add r x.val y.val)
  add_smul r s x := JordanHomotope.ext (add_smul r s x.val)
  zero_smul x := JordanHomotope.ext (zero_smul S x.val)

/-- Canonical `R`-linear equivalence $J^{(u)} \simeq_R J$ identifying the underlying `R`-module of
`JordanHomotope R u` with `J`. -/
def toJordanLinearEquiv (R : Type*) {J : Type*} [Semiring R] [AddCommGroup J] [Module R J]
    (u : J) : JordanHomotope R u ≃ₗ[R] J :=
  { toJordan R u with map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Forward evaluation of `toJordanLinearEquiv`. -/
@[simp, grind =] theorem toJordanLinearEquiv_apply {S : Type*} [Semiring S] [AddCommGroup J]
    [Module S J] (u : J) (x : JordanHomotope S u) : toJordanLinearEquiv S u x = x.val := by rfl

/-- Inverse evaluation of `toJordanLinearEquiv`. -/
@[simp, grind =] theorem toJordanLinearEquiv_symm_apply {S : Type*} [Semiring S] [AddCommGroup J]
    [Module S J] (u x : J) : (toJordanLinearEquiv S u).symm x = ofJordan S u x := by rfl

section DeformedMul

variable [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J] [SMulCommClass R J J]

/-- Deformed McCrimmon multiplication $x \circ_u y = V_{x, u}(y)$ on `JordanHomotope R u`. -/
instance instMul : Mul (JordanHomotope R u) := ⟨fun x y ↦ ⟨tripleMulOp R x.val u y.val⟩⟩

/-- Underlying element of the deformed product in `JordanHomotope R u`. -/
@[simp, grind =] theorem mul_val (x y : JordanHomotope R u) :
    (x * y).val = tripleMulOp R x.val u y.val := by rfl

/-- Expanded formula $(x \circ_u y).\mathrm{val} = (x \circ u) \circ y +
(y \circ u) \circ x - (x \circ y) \circ u$. -/
theorem mul_val_eq (x y : JordanHomotope R u) :
    (x * y).val = x.val * u * y.val + y.val * u * x.val - x.val * y.val * u :=
  tripleMulOp_apply_eq R x.val u y.val

/-- Non-unital commutative nonassociative ring structure on `JordanHomotope R u`. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (JordanHomotope R u) :=
  { instAddCommGroup with
    mul := (· * ·)
    left_distrib := fun x y z ↦ JordanHomotope.ext (map_add (tripleMulOp R x.val u) y.val z.val)
    right_distrib := fun x y z ↦ JordanHomotope.ext <| by
      rw [mul_val, add_val, tripleMulOp_add_left, LinearMap.add_apply]; rfl
    zero_mul := fun x ↦ JordanHomotope.ext <| by rw [mul_val, zero_val, tripleMulOp_zero_left]; rfl
    mul_zero := fun x ↦ JordanHomotope.ext (map_zero (tripleMulOp R x.val u))
    mul_comm := fun x y ↦ JordanHomotope.ext (tripleMulOp_comm_apply R x.val u y.val) }

/-- `R`-scalar multiplication commutes with multiplication on `JordanHomotope R u`. -/
instance instSMulCommClass : SMulCommClass R (JordanHomotope R u) (JordanHomotope R u) where
  smul_comm r x y := JordanHomotope.ext (map_smul (tripleMulOp R x.val u) r y.val).symm

/-- `R`-scalar multiplication forms a scalar tower on `JordanHomotope R u`. -/
instance instIsScalarTower : IsScalarTower R (JordanHomotope R u) (JordanHomotope R u) where
  smul_assoc r x y := JordanHomotope.ext <| by
    simp only [smul_eq_mul, mul_val, smul_val, tripleMulOp_smul_left, LinearMap.smul_apply]

/-- Scaling relation $2(x \circ_u y) = \{x, u, y\}$ in `JordanHomotope R u`. -/
theorem two_smul_mul_val (x y : JordanHomotope R u) :
    (2 : R) • (x * y).val = triple R x.val u y.val := two_smul_tripleMulOp_apply R x.val u y.val

/-- Left multiplication $L^{(u)}_x$ in `JordanHomotope R u` acts on `J` as $V_{x, u}$. -/
theorem mulLeft_homotope_apply (x y : JordanHomotope R u) :
    (LinearMap.mulLeft R x y).val = tripleMulOp R x.val u y.val := by rfl

/-- Square formula $(x \circ_u x).\mathrm{val} = U_x(u)$ in `JordanHomotope R u`. -/
@[simp high] theorem mul_self_val (x : JordanHomotope R u) : (x * x).val = quadOp R x.val u :=
  tripleMulOp_self_right R x.val u

end DeformedMul

end RingAndModule

/-! ### 2. Homotope operators, commutative Jordan identity, and transitivity -/

section HomotopeOperators

variable (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)]

private lemma tripleMulOp_quadOp_right_eq_left_priv (x u : J) :
    tripleMulOp R x (quadOp R u x) = tripleMulOp R (quadOp R x u) u := by
  have h := lie_tripleMulOp_tripleMulOp R x u x u
  rw [lie_self, tripleMulOp_self_right, tripleMulOp_self_right, eq_comm, sub_eq_zero] at h
  exact h.symm

private lemma homotope_quadOp_deg21_priv (u x z : J) :
    (2 : R) • (polarizedQuadOp R x z * tripleMulOp R u x + quadOp R x * tripleMulOp R u z) =
      polarizedQuadOp R (polarizedQuadOp R x z u) x + polarizedQuadOp R (quadOp R x u) z := by
  apply (isUnit_of_invertible (2 : R)).smul_left_cancel.mp
  have hp := two_smul_quadOp_mul_tripleMulOp R (z + x) u
  have hm := two_smul_quadOp_mul_tripleMulOp R (z - x) u
  have hz := two_smul_quadOp_mul_tripleMulOp R z u
  have hzx_add : quadOp R (z + x) = quadOp R z + polarizedQuadOp R x z + quadOp R x := by
    rw [polarizedQuadOp_comm, polarizedQuadOp_def]; abel
  have hzx_sub : quadOp R (z - x) = quadOp R z - polarizedQuadOp R x z + quadOp R x := by
    calc
      quadOp R (z - x) = polarizedQuadOp R z (-x) + quadOp R z + quadOp R (-x) := by
        rw [sub_eq_add_neg, polarizedQuadOp_def]; abel
      _ = quadOp R z - polarizedQuadOp R x z + quadOp R x := by
        rw [polarizedQuadOp_neg_right, polarizedQuadOp_comm, quadOp_neg]; abel
  rw [hzx_add, tripleMulOp_add_right, LinearMap.add_apply, LinearMap.add_apply,
    polarizedQuadOp_add_left, polarizedQuadOp_add_left, polarizedQuadOp_add_right,
    polarizedQuadOp_add_right, polarizedQuadOp_add_right] at hp
  rw [hzx_sub, show z - x = z + -x from sub_eq_add_neg z x, tripleMulOp_add_right,
    tripleMulOp_neg_right, LinearMap.add_apply, LinearMap.sub_apply, sub_eq_add_neg (quadOp R z u),
    polarizedQuadOp_add_left, polarizedQuadOp_add_left, polarizedQuadOp_neg_left,
    polarizedQuadOp_add_right, polarizedQuadOp_add_right, polarizedQuadOp_add_right,
    polarizedQuadOp_neg_right, polarizedQuadOp_neg_right, polarizedQuadOp_neg_right] at hm
  simp only [add_mul, mul_add, sub_mul, mul_neg] at hp hm
  linear_combination (norm := module) hp + hm - (2 : R) • hz

private lemma homotope_quadOp_formula_priv (u x : J) :
    (2 : R) • (tripleMulOp R x u * tripleMulOp R x u) - tripleMulOp R (quadOp R x u) u =
      quadOp R x * quadOp R u := by
  ext z
  apply (isUnit_of_invertible (2 : R)).smul_left_cancel.mp
  have hdeg := DFunLike.congr_fun (homotope_quadOp_deg21_priv R u x z) u
  simp only [LinearMap.smul_apply, LinearMap.add_apply, _root_.mul_apply_eq_comp,
    tripleMulOp_self_right, ← two_smul_tripleMulOp_eq_polarizedQuadOp] at hdeg
  have h2 : tripleMulOp R ((2 : R) • tripleMulOp R x u z) u x =
      (2 : R) • (tripleMulOp R x u (tripleMulOp R x u z)) := by
    rw [tripleMulOp_smul_left, LinearMap.smul_apply, tripleMulOp_comm_apply]
  have h3 : tripleMulOp R (quadOp R x u) u z = tripleMulOp R x (quadOp R u x) z :=
    DFunLike.congr_fun (tripleMulOp_quadOp_right_eq_left_priv R x u).symm z
  rw [h2, h3] at hdeg
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, _root_.mul_apply_eq_comp, h3]
  linear_combination (norm := module) -hdeg

/-- Quadratic operator of the $u$-homotope $J^{(u)}$: $U^{(u)}_x(y) = U_x(U_u(y))$. -/
theorem quadOp_homotope_val {u : J} (x y : JordanHomotope R u) :
    (quadOp R x y).val = quadOp R x.val (quadOp R u y.val) := by
  simpa only [quadOp_apply R x y, sub_val, smul_val, mul_self_val, mul_val, LinearMap.sub_apply,
    LinearMap.smul_apply, _root_.mul_apply_eq_comp] using
    DFunLike.congr_fun (homotope_quadOp_formula_priv R u x.val) y.val

/-- Operator form of $U^{(u)}_x = U_x U_u$ conjugated along `toJordanLinearEquiv`. -/
theorem quadOp_homotope_eq {u : J} (x : JordanHomotope R u) :
    (toJordanLinearEquiv R u).toLinearMap ∘ₗ quadOp R x ∘ₗ
      (toJordanLinearEquiv R u).symm.toLinearMap = quadOp R x.val * quadOp R u := by
  ext y; exact quadOp_homotope_val R x (ofJordan R u y)

/-- Polarized quadratic operator of $J^{(u)}$: $U^{(u)}_{x, z}(y) = U_{x, z}(U_u(y))$. -/
theorem polarizedQuadOp_homotope_val {u : J} (x z y : JordanHomotope R u) :
    (polarizedQuadOp R x z y).val = polarizedQuadOp R x.val z.val (quadOp R u y.val) := by
  rw [polarizedQuadOp_def, LinearMap.sub_apply, LinearMap.sub_apply, sub_val, sub_val,
    quadOp_homotope_val, quadOp_homotope_val, quadOp_homotope_val, add_val, polarizedQuadOp_def]
  rfl

/-- Operator form of $U^{(u)}_{x, z} = U_{x, z} U_u$ conjugated along `toJordanLinearEquiv`. -/
theorem polarizedQuadOp_homotope_eq {u : J} (x z : JordanHomotope R u) :
    (toJordanLinearEquiv R u).toLinearMap ∘ₗ polarizedQuadOp R x z ∘ₗ
      (toJordanLinearEquiv R u).symm.toLinearMap = polarizedQuadOp R x.val z.val * quadOp R u := by
  ext y; exact polarizedQuadOp_homotope_val R x z (ofJordan R u y)

/-- Triple product of $J^{(u)}$: $\{x, y, z\}^{(u)} = \{x, U_u(y), z\}$. -/
theorem triple_homotope_val {u : J} (x y z : JordanHomotope R u) :
    (triple R x y z).val = triple R x.val (quadOp R u y.val) z.val := by
  rw [← polarizedQuadOp_apply, polarizedQuadOp_homotope_val, polarizedQuadOp_apply]

/-- Triple multiplication operator of $J^{(u)}$: $V^{(u)}_{x, y}(z) = V_{x, U_u(y)}(z)$. -/
theorem tripleMulOp_homotope_val {u : J} (x y z : JordanHomotope R u) :
    (tripleMulOp R x y z).val = tripleMulOp R x.val (quadOp R u y.val) z.val := by
  apply (isUnit_of_invertible (2 : R)).smul_left_cancel.mp
  rw [← smul_val, two_smul_tripleMulOp_eq_polarizedQuadOp, polarizedQuadOp_homotope_val,
    two_smul_tripleMulOp_eq_polarizedQuadOp]

/-- Operator form of $V^{(u)}_{x, y} = V_{x, U_u(y)}$ conjugated along `toJordanLinearEquiv`. -/
theorem tripleMulOp_homotope_eq {u : J} (x y : JordanHomotope R u) :
    (toJordanLinearEquiv R u).toLinearMap ∘ₗ tripleMulOp R x y ∘ₗ
      (toJordanLinearEquiv R u).symm.toLinearMap = tripleMulOp R x.val (quadOp R u y.val) := by
  ext z; exact tripleMulOp_homotope_val R x y (ofJordan R u z)

/-- Every McCrimmon $u$-homotope $J^{(u)}$ of a commutative Jordan `R`-algebra with
`Invertible (2 : R)` is itself a commutative Jordan `R`-algebra. -/
instance instIsCommJordan {u : J} : IsCommJordan (JordanHomotope R u) where
  lmul_comm_rmul_rmul x y := JordanHomotope.ext <| by
    have hU := homotope_quadOp_formula_priv R u x.val
    have hVUx : Commute (tripleMulOp R x.val u) (quadOp R x.val * quadOp R u) := by
      change tripleMulOp R x.val u * (quadOp R x.val * quadOp R u) =
        (quadOp R x.val * quadOp R u) * tripleMulOp R x.val u
      rw [← mul_assoc, tripleMulOp_mul_quadOp_eq_quadOp_mul_tripleMulOp, mul_assoc,
        tripleMulOp_mul_quadOp_eq_quadOp_mul_tripleMulOp, mul_assoc]
    have hcomm : Commute (tripleMulOp R x.val u) (tripleMulOp R (quadOp R x.val u) u) := by
      have h2V : Commute (tripleMulOp R x.val u)
          ((2 : R) • (tripleMulOp R x.val u * tripleMulOp R x.val u)) :=
        ((Commute.refl (tripleMulOp R x.val u)).mul_right (Commute.refl _)).smul_right 2
      rw [← hU] at hVUx
      simpa only [sub_sub_cancel] using h2V.sub_right hVUx
    have hev := DFunLike.congr_fun hcomm.eq y.val
    simp only [_root_.mul_apply_eq_comp] at hev
    rw [mul_comm (x * y) (x * x), mul_comm y (x * x)]
    simpa only [mul_self_val, mul_val] using hev.symm

/-! #### Iterated homotope transitivity -/

/-- Elementwise transitivity $(J^{(u)})^{(v)} = J^{(U_u(v))}$: the deformed product of
`JordanHomotope R v` over `JordanHomotope R u` agrees with `JordanHomotope R (quadOp R u v)`. -/
theorem iteratedHomotope_mul_val {u v : J} (x y : JordanHomotope R (ofJordan R u v)) :
    (x * y).val.val = (ofJordan R (quadOp R u v) x.val.val *
      ofJordan R (quadOp R u v) y.val.val).val := by
  rw [mul_val, tripleMulOp_homotope_val, ofJordan_apply_val, mul_val, ofJordan_apply_val,
    ofJordan_apply_val]

/-- Canonical ring isomorphism $(J^{(u)})^{(v)} \simeq J^{(U_u(v))}$ witnessing transitivity of
McCrimmon homotopes, acting as the identity on underlying elements of `J`. -/
def iteratedHomotopeRingEquiv (u v : J) :
    JordanHomotope R (ofJordan R u v) ≃+* JordanHomotope R (quadOp R u v) :=
  ⟨⟨fun x ↦ ⟨x.val.val⟩, fun x ↦ ⟨⟨x.val⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun x y ↦ JordanHomotope.ext (iteratedHomotope_mul_val R x y), fun _ _ ↦ rfl⟩

/-- Underlying element of `iteratedHomotopeRingEquiv R u v x`. -/
@[simp, grind =] theorem iteratedHomotopeRingEquiv_apply_val (u v : J)
    (x : JordanHomotope R (ofJordan R u v)) :
    (iteratedHomotopeRingEquiv R u v x).val = x.val.val := by rfl

/-- Doubly unwrapped underlying element of `(iteratedHomotopeRingEquiv R u v).symm x`. -/
@[simp, grind =] theorem iteratedHomotopeRingEquiv_symm_apply_val (u v : J)
    (x : JordanHomotope R (quadOp R u v)) :
    ((iteratedHomotopeRingEquiv R u v).symm x).val.val = x.val := by rfl

/-- `R`-linearity of `CommJordan.JordanHomotope.iteratedHomotopeRingEquiv`. -/
@[simp] theorem iteratedHomotopeRingEquiv_map_smul (u v : J) (r : R)
    (x : JordanHomotope R (ofJordan R u v)) :
    iteratedHomotopeRingEquiv R u v (r • x) = r • iteratedHomotopeRingEquiv R u v x := by rfl

end HomotopeOperators

section HomotopeOne

variable (R : Type*) {J : Type*} [CommRing R] [NonAssocCommRing J]
  [Module R J] [SMulCommClass R J J]

/-- Transport of McCrimmon homotopes along an equality $u = u'$ of base elements. -/
def congrRingEquiv {u u' : J} (h : u = u') : JordanHomotope R u ≃+* JordanHomotope R u' :=
  ⟨⟨fun x ↦ ⟨x.val⟩, fun x ↦ ⟨x.val⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ JordanHomotope.ext (by subst h; rfl), fun _ _ ↦ rfl⟩

/-- Underlying element of `congrRingEquiv R h x`. -/
@[simp, grind =] theorem congrRingEquiv_apply_val {u u' : J} (h : u = u')
    (x : JordanHomotope R u) : (congrRingEquiv R h x).val = x.val := by rfl

/-- Underlying element of `(congrRingEquiv R h).symm x`. -/
@[simp, grind =] theorem congrRingEquiv_symm_apply_val {u u' : J} (h : u = u')
    (x : JordanHomotope R u') : ((congrRingEquiv R h).symm x).val = x.val := by rfl

/-- In a unital commutative nonassociative `R`-algebra `J`, the $1$-homotope $J^{(1)}$ coincides
identically with `J` ($x \circ_1 y = V_{x, 1}(y) = x \circ y$). -/
def homotopeOneRingEquiv : JordanHomotope R (1 : J) ≃+* J :=
  { toJordan R (1 : J) with
    map_mul' := fun x y ↦ by
      simp only [Equiv.toFun_as_coe, toJordan_apply, mul_val, tripleMulOp_one_right,
        LinearMap.mulLeft_apply]
    map_add' := fun _ _ ↦ rfl }

/-- Forward evaluation of `homotopeOneRingEquiv`. -/
@[simp, grind =] theorem homotopeOneRingEquiv_apply (x : JordanHomotope R (1 : J)) :
    homotopeOneRingEquiv R x = x.val := by rfl

/-- Inverse evaluation of `homotopeOneRingEquiv`. -/
@[simp, grind =] theorem homotopeOneRingEquiv_symm_apply (x : J) :
    (homotopeOneRingEquiv R).symm x = ofJordan R 1 x := by rfl

/-- `R`-linearity of `CommJordan.JordanHomotope.homotopeOneRingEquiv`. -/
theorem homotopeOneRingEquiv_map_smul (r : R) (x : JordanHomotope R (1 : J)) :
    homotopeOneRingEquiv R (r • x) = r • homotopeOneRingEquiv R x := by rfl

end HomotopeOne

section UnitalHomotopeLemmas

variable {R J : Type*} [CommRing R] [NonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)]

/-- If `v` is the Jordan inverse of `u` in `J`, then `ofJordan R u v` is a left multiplicative
identity in `JordanHomotope R u` ($v \circ_u x = x$). -/
theorem one_mul_of_isJordanInverse {u v : J} (hv : IsJordanInverse R u v)
    (x : JordanHomotope R u) : ofJordan R u v * x = x :=
  JordanHomotope.ext <| by
    rw [mul_val, ofJordan_apply_val, hv.symm.tripleMulOp_eq_one, one_apply_eq_self]

/-- If `v` is the Jordan inverse of `u` in `J`, then `ofJordan R u v` is a right multiplicative
identity in `JordanHomotope R u` ($x \circ_u v = x$). -/
theorem mul_one_of_isJordanInverse {u v : J} (hv : IsJordanInverse R u v)
    (x : JordanHomotope R u) : x * ofJordan R u v = x := by
  rw [mul_comm, one_mul_of_isJordanInverse hv]

/-- Recovery of the original Jordan algebra `J` as the $(u^{-1} \circ u^{-1})$-homotope of
$J^{(u)}$: $(J^{(u)})^{(u^{-1} \circ u^{-1})} \simeq J$. -/
noncomputable def iteratedIsotopeRecoverRingEquiv {u : J} (hu : IsJordanInvertible R u) :
    JordanHomotope R (ofJordan R u (hu.inv * hu.inv)) ≃+* J :=
  (iteratedHomotopeRingEquiv R u (hu.inv * hu.inv)).trans <|
    (congrRingEquiv R hu.quadOp_inv_mul_self).trans (homotopeOneRingEquiv R)

/-- Forward evaluation of `iteratedIsotopeRecoverRingEquiv`. -/
@[simp, grind =] theorem iteratedIsotopeRecoverRingEquiv_apply {u : J}
    (hu : IsJordanInvertible R u) (x : JordanHomotope R (ofJordan R u (hu.inv * hu.inv))) :
    iteratedIsotopeRecoverRingEquiv hu x = x.val.val := by rfl

/-- Doubly unwrapped inverse evaluation of `iteratedIsotopeRecoverRingEquiv`. -/
@[simp, grind =] theorem iteratedIsotopeRecoverRingEquiv_symm_apply {u : J}
    (hu : IsJordanInvertible R u) (x : J) :
    ((iteratedIsotopeRecoverRingEquiv hu).symm x).val.val = x := by rfl

/-- `R`-linearity of `CommJordan.JordanHomotope.iteratedIsotopeRecoverRingEquiv`. -/
theorem iteratedIsotopeRecoverRingEquiv_map_smul {u : J} (hu : IsJordanInvertible R u)
    (r : R) (x : JordanHomotope R (ofJordan R u (hu.inv * hu.inv))) :
    iteratedIsotopeRecoverRingEquiv hu (r • x) = r • iteratedIsotopeRecoverRingEquiv hu x := by rfl

end UnitalHomotopeLemmas

end JordanHomotope

/-! ### 3. Unital McCrimmon isotopes, invertibility, and structure symmetries -/

/-- The unital McCrimmon $u$-isotope $J^{(u)}$ attached to a Jordan-invertible element `u : J`
witnessed by `hu : IsJordanInvertible R u`, carrying a unital commutative Jordan `R`-algebra
structure with multiplicative identity `hu.inv`. -/
@[ext]
structure JordanIsotope (R : Type*) {J : Type*} [CommRing R] [NonAssocCommRing J]
    [Module R J] [SMulCommClass R J J] {u : J} (hu : IsJordanInvertible R u) where
  /-- Underlying element of `J`. -/
  val : J

namespace JordanIsotope

section CarrierAndRing

variable {R J : Type*} [CommRing R] [NonAssocCommRing J] [Module R J] [SMulCommClass R J J]
  {u : J} (hu : IsJordanInvertible R u)

/-- Canonical bijection $J \simeq J^{(u)}$ into `JordanIsotope R hu`. -/
def ofJordan : J ≃ JordanIsotope R hu := ⟨fun x ↦ ⟨x⟩, fun x ↦ x.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Canonical bijection $J^{(u)} \simeq J$ extracting the underlying element of `J`. -/
def toJordan : JordanIsotope R hu ≃ J := (ofJordan hu).symm

/-- Canonical bijection from `JordanIsotope R hu` onto `JordanHomotope R u`. -/
def toHomotope : JordanIsotope R hu ≃ JordanHomotope R u :=
  ⟨fun x ↦ ⟨x.val⟩, fun x ↦ ⟨x.val⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Underlying element of `ofJordan hu x`. -/
@[simp, grind =] theorem ofJordan_apply_val (x : J) : (ofJordan hu x).val = x := by rfl

/-- Evaluation of `toJordan hu` extracts the underlying element of `J`. -/
@[simp, grind =] theorem toJordan_apply (x : JordanIsotope R hu) : toJordan hu x = x.val := by rfl

/-- The inverse of `ofJordan hu` is `toJordan hu`. -/
@[simp, grind =] theorem ofJordan_symm : (ofJordan hu).symm = toJordan hu := by rfl

/-- The inverse of `toJordan hu` is `ofJordan hu`. -/
@[simp, grind =] theorem toJordan_symm : (toJordan hu).symm = ofJordan hu := by rfl

/-- Inverse evaluation of `ofJordan` extracts the underlying element of `J`. -/
theorem ofJordan_symm_apply (x : JordanIsotope R hu) : (ofJordan hu).symm x = x.val := by rfl

/-- Inverse evaluation of `toJordan` wraps an element of `J` in `JordanIsotope R hu`. -/
theorem toJordan_symm_apply (x : J) : (toJordan hu).symm x = ofJordan hu x := by rfl

/-- Left-inverse identity for `toJordan` and `ofJordan`. -/
theorem toJordan_ofJordan (x : J) : toJordan hu (ofJordan hu x) = x := by rfl

/-- Right-inverse identity for `ofJordan` and `toJordan`. -/
theorem ofJordan_toJordan (x : JordanIsotope R hu) :
    ofJordan hu (toJordan hu x) = x := by rfl

/-- Wrapping `x.val` recovers `x` in `JordanIsotope R hu`. -/
@[simp] theorem ofJordan_val (x : JordanIsotope R hu) : ofJordan hu x.val = x := by rfl

/-- Underlying element of `toHomotope hu x`. -/
@[simp, grind =] theorem toHomotope_apply_val (x : JordanIsotope R hu) :
    (toHomotope hu x).val = x.val := by rfl

/-- Underlying element of `(toHomotope hu).symm x`. -/
@[simp, grind =] theorem toHomotope_symm_apply_val (x : JordanHomotope R u) :
    ((toHomotope hu).symm x).val = x.val := by rfl

/-- Zero element of `JordanIsotope R hu`. -/
instance instZero : Zero (JordanIsotope R hu) := ⟨⟨0⟩⟩

/-- Multiplicative identity `hu.inv` ($u^{-1}$) of `JordanIsotope R hu`. -/
noncomputable instance instOne : One (JordanIsotope R hu) := ⟨⟨hu.inv⟩⟩

/-- Addition on `JordanIsotope R hu`. -/
instance instAdd : Add (JordanIsotope R hu) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `JordanIsotope R hu`. -/
instance instNeg : Neg (JordanIsotope R hu) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `JordanIsotope R hu`. -/
instance instSub : Sub (JordanIsotope R hu) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Scalar multiplication on `JordanIsotope R hu`. -/
instance instSMul {S : Type*} [SMul S J] : SMul S (JordanIsotope R hu) := ⟨fun s x ↦ ⟨s • x.val⟩⟩

/-- Deformed McCrimmon multiplication $x \circ_u y = V_{x, u}(y)$ on `JordanIsotope R hu`. -/
instance instMul : Mul (JordanIsotope R hu) := ⟨fun x y ↦ ⟨tripleMulOp R x.val u y.val⟩⟩

/-- Natural-number cast $n \cdot u^{-1}$ on `JordanIsotope R hu`. -/
noncomputable instance instNatCast : NatCast (JordanIsotope R hu) := ⟨fun n ↦ ⟨n • hu.inv⟩⟩

/-- Integer cast $z \cdot u^{-1}$ on `JordanIsotope R hu`. -/
noncomputable instance instIntCast : IntCast (JordanIsotope R hu) := ⟨fun z ↦ ⟨z • hu.inv⟩⟩

/-- Underlying element of `0 : JordanIsotope R hu`. -/
@[simp, grind =] theorem zero_val : (0 : JordanIsotope R hu).val = 0 := by rfl

/-- Underlying element of `1 : JordanIsotope R hu` is `hu.inv`. -/
@[simp, grind =] theorem one_val : (1 : JordanIsotope R hu).val = hu.inv := by rfl

/-- Underlying element of a sum in `JordanIsotope R hu`. -/
@[simp, grind =] theorem add_val (x y : JordanIsotope R hu) :
    (x + y).val = x.val + y.val := by rfl

/-- Underlying element of a negation in `JordanIsotope R hu`. -/
@[simp, grind =] theorem neg_val (x : JordanIsotope R hu) : (-x).val = -x.val := by rfl

/-- Underlying element of a difference in `JordanIsotope R hu`. -/
@[simp, grind =] theorem sub_val (x y : JordanIsotope R hu) :
    (x - y).val = x.val - y.val := by rfl

/-- Underlying element of a scalar multiple in `JordanIsotope R hu`. -/
@[simp, grind =] theorem smul_val {S : Type*} [SMul S J] (s : S) (x : JordanIsotope R hu) :
    (s • x).val = s • x.val := by rfl

/-- Underlying element of the deformed product in `JordanIsotope R hu`. -/
@[simp, grind =] theorem mul_val (x y : JordanIsotope R hu) :
    (x * y).val = tripleMulOp R x.val u y.val := by rfl

/-- Underlying element of a natural-number cast in `JordanIsotope R hu`. -/
@[simp, grind =] theorem natCast_val (n : ℕ) : (n : JordanIsotope R hu).val = n • hu.inv := by rfl

/-- Underlying element of an integer cast in `JordanIsotope R hu`. -/
@[simp, grind =] theorem intCast_val (z : ℤ) : (z : JordanIsotope R hu).val = z • hu.inv := by rfl

/-- Nontriviality transfers from `J` to `JordanIsotope R hu`. -/
instance instNontrivial [Nontrivial J] : Nontrivial (JordanIsotope R hu) :=
  (ofJordan hu).injective.nontrivial

/-- Additive abelian group structure on `JordanIsotope R hu`. -/
instance instAddCommGroup : AddCommGroup (JordanIsotope R hu) where
  add_assoc x y z := JordanIsotope.ext (add_assoc x.val y.val z.val)
  zero_add x := JordanIsotope.ext (zero_add x.val)
  add_zero x := JordanIsotope.ext (add_zero x.val)
  nsmul := (· • ·)
  nsmul_zero x := JordanIsotope.ext (zero_nsmul x.val)
  nsmul_succ n x := JordanIsotope.ext (succ_nsmul x.val n)
  zsmul := (· • ·)
  zsmul_zero' x := JordanIsotope.ext (SubNegMonoid.zsmul_zero' x.val)
  zsmul_succ' n x := JordanIsotope.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := JordanIsotope.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := JordanIsotope.ext (neg_add_cancel x.val)
  add_comm x y := JordanIsotope.ext (add_comm x.val y.val)
  sub_eq_add_neg x y := JordanIsotope.ext (sub_eq_add_neg x.val y.val)

/-- `R`-module structure on `JordanIsotope R hu`. -/
instance instModule : Module R (JordanIsotope R hu) where
  one_smul x := JordanIsotope.ext (one_smul R x.val)
  mul_smul r s x := JordanIsotope.ext (mul_smul r s x.val)
  smul_zero r := JordanIsotope.ext (smul_zero r)
  smul_add r x y := JordanIsotope.ext (smul_add r x.val y.val)
  add_smul r s x := JordanIsotope.ext (add_smul r s x.val)
  zero_smul x := JordanIsotope.ext (zero_smul R x.val)

/-- `R`-scalar multiplication commutes with multiplication on `JordanIsotope R hu`. -/
instance instSMulCommClass : SMulCommClass R (JordanIsotope R hu) (JordanIsotope R hu) where
  smul_comm r x y := JordanIsotope.ext (map_smul (tripleMulOp R x.val u) r y.val).symm

/-- `R`-scalar multiplication forms a scalar tower on `JordanIsotope R hu`. -/
instance instIsScalarTower : IsScalarTower R (JordanIsotope R hu) (JordanIsotope R hu) where
  smul_assoc r x y := JordanIsotope.ext <| by
    simp only [smul_eq_mul, mul_val, smul_val, tripleMulOp_smul_left, LinearMap.smul_apply]

/-- Square formula $(x \circ_u x).\mathrm{val} = U_x(u)$ in `JordanIsotope R hu`. -/
@[simp high] theorem mul_self_val (x : JordanIsotope R hu) : (x * x).val = quadOp R x.val u :=
  tripleMulOp_self_right R x.val u

/-- Non-unital ring isomorphism between `JordanIsotope R hu` and `JordanHomotope R u`. -/
def toHomotopeRingEquiv : JordanIsotope R hu ≃+* JordanHomotope R u :=
  { toHomotope hu with map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }

/-- Underlying element of `toHomotopeRingEquiv hu x`. -/
@[simp, grind =] theorem toHomotopeRingEquiv_apply_val (x : JordanIsotope R hu) :
    (toHomotopeRingEquiv hu x).val = x.val := by rfl

/-- Underlying element of `(toHomotopeRingEquiv hu).symm x`. -/
@[simp, grind =] theorem toHomotopeRingEquiv_symm_apply_val (x : JordanHomotope R u) :
    ((toHomotopeRingEquiv hu).symm x).val = x.val := by rfl

end CarrierAndRing

section UnitalCommJordan

variable {R J : Type*} [CommRing R] [NonAssocCommRing J] [Module R J] [SMulCommClass R J J]
  [IsCommJordan J] [Invertible (2 : R)] {u : J} {hu : IsJordanInvertible R u}

/-- Unital commutative nonassociative ring structure on `JordanIsotope R hu` with multiplicative
identity `hu.inv` ($u^{-1}$). -/
noncomputable instance instNonAssocCommRing : NonAssocCommRing (JordanIsotope R hu) :=
  { instAddCommGroup hu with
    one := 1
    mul := (· * ·)
    natCast := Nat.cast
    intCast := Int.cast
    left_distrib := fun x y z ↦ JordanIsotope.ext (map_add (tripleMulOp R x.val u) y.val z.val)
    right_distrib := fun x y z ↦ JordanIsotope.ext <| by
      rw [mul_val, add_val, tripleMulOp_add_left, LinearMap.add_apply]; rfl
    zero_mul := fun x ↦ JordanIsotope.ext <| by rw [mul_val, zero_val, tripleMulOp_zero_left]; rfl
    mul_zero := fun x ↦ JordanIsotope.ext (map_zero (tripleMulOp R x.val u))
    one_mul := fun x ↦ JordanIsotope.ext <| by
      rw [mul_val, one_val, hu.isJordanInverse_inv.symm.tripleMulOp_eq_one, one_apply_eq_self]
    mul_one := fun x ↦ JordanIsotope.ext <| by
      rw [mul_val, one_val, tripleMulOp_comm_apply,
        hu.isJordanInverse_inv.symm.tripleMulOp_eq_one, one_apply_eq_self]
    mul_comm := fun x y ↦ JordanIsotope.ext (tripleMulOp_comm_apply R x.val u y.val)
    natCast_zero := JordanIsotope.ext (zero_nsmul hu.inv)
    natCast_succ := fun n ↦ JordanIsotope.ext (succ_nsmul hu.inv n)
    intCast_ofNat := fun n ↦ JordanIsotope.ext (natCast_zsmul hu.inv n)
    intCast_negSucc := fun n ↦ JordanIsotope.ext (negSucc_zsmul hu.inv n) }

/-- Every unital McCrimmon $u$-isotope `JordanIsotope R hu` is a commutative Jordan `R`-algebra. -/
instance instIsCommJordan : IsCommJordan (JordanIsotope R hu) where
  lmul_comm_rmul_rmul x y := JordanIsotope.ext <|
    congrArg JordanHomotope.val
      (IsCommJordan.lmul_comm_rmul_rmul (⟨x.val⟩ : JordanHomotope R u) ⟨y.val⟩)

/-- Quadratic operator of the unital $u$-isotope: $(U^{(u)}_x(y)).\mathrm{val} = U_x(U_u(y))$. -/
theorem quadOp_isotope_val (x y : JordanIsotope R hu) :
    (quadOp R x y).val = quadOp R x.val (quadOp R u y.val) := by
  simpa only [quadOp_apply R x, quadOp_apply R (⟨x.val⟩ : JordanHomotope R u), sub_val, smul_val,
    mul_self_val, mul_val, JordanHomotope.sub_val, JordanHomotope.smul_val,
    JordanHomotope.mul_self_val, JordanHomotope.mul_val] using
    JordanHomotope.quadOp_homotope_val R (⟨x.val⟩ : JordanHomotope R u) ⟨y.val⟩

/-- Explicit Jordan inverse in `JordanIsotope R hu`: if `y` is the Jordan inverse of `x.val` in
`J`, then `⟨quadOp R hu.inv y⟩` ($U_{u^{-1}}(x^{-1})$) is the Jordan inverse of `x` in $J^{(u)}$. -/
theorem isJordanInverse_of_val (hu : IsJordanInvertible R u) {x : JordanIsotope R hu} {y : J}
    (hy : IsJordanInverse R x.val y) :
    IsJordanInverse R x (ofJordan hu (quadOp R hu.inv y)) := by
  have hy1 := ((isJordanInverse_iff R x.val y).mp hy).1
  rw [CommJordan.isJordanInverse_iff]
  have hUu : ∀ z : J, quadOp R u (quadOp R hu.inv z) = z := fun z ↦ by
    rw [← _root_.mul_apply_eq_comp, hu.quadOp_mul_quadOp_inv, one_apply_eq_self]
  refine ⟨JordanIsotope.ext ?_, JordanIsotope.ext ?_⟩
  · rw [quadOp_isotope_val, ofJordan_apply_val, hUu, hy1]
  · rw [quadOp_isotope_val, mul_self_val, ofJordan_apply_val, quadOp_quadOp_apply, hUu,
      show quadOp R hu.inv u = hu.inv from ((isJordanInverse_iff R hu.inv u).mp
        hu.isJordanInverse_inv.symm).1,
      ← _root_.mul_apply_eq_comp (quadOp R x.val) (quadOp R y), hy.quadOp_mul_quadOp,
      one_apply_eq_self, one_val]

end UnitalCommJordan

end JordanIsotope

/-- An element `x : JordanIsotope R hu` is Jordan-invertible in $J^{(u)}$ if and only if `x.val`
is Jordan-invertible in `J`. -/
theorem isJordanInvertible_isotope_iff {R J : Type*} [CommRing R] [NonAssocCommRing J]
    [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)] {u : J}
    {hu : IsJordanInvertible R u} (x : JordanIsotope R hu) :
    IsJordanInvertible R x ↔ IsJordanInvertible R x.val := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨w, hw⟩ := (isJordanInvertible_iff R x).mp hx
    have hw2 := ((isJordanInverse_iff R x w).mp hw).2
    have hinv : IsJordanInvertible R (quadOp R x.val (quadOp R u (w * w).val)) := by
      have hval := congrArg JordanIsotope.val hw2
      rw [JordanIsotope.quadOp_isotope_val, JordanIsotope.one_val] at hval
      rw [hval]
      exact hu.isJordanInvertible_inv
    exact ((isJordanInvertible_quadOp_iff R x.val _).mp hinv).1
  · obtain ⟨y, hy⟩ := (isJordanInvertible_iff R x.val).mp hx
    exact (isJordanInvertible_iff R x).mpr ⟨_, JordanIsotope.isJordanInverse_of_val hu hy⟩

/-! ### 4. Quadratic structure homomorphisms and isotope isomorphisms -/

section StructureMaps

variable (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)]

/-- McCrimmon's quadratic structure homomorphism $U_w \colon J^{(U_w(u))} \to J^{(u)}$ for any
elements `w, u : J` (without assuming unitality or invertibility), satisfying
$U_w(x \circ_{U_w(u)} y) = U_w(x) \circ_u U_w(y)$. -/
def quadOpHomotopeRingHom (w u : J) :
    JordanHomotope R (quadOp R w u) →ₙ+* JordanHomotope R u where
  toFun x := ⟨quadOp R w x.val⟩
  map_mul' x y := JordanHomotope.ext (tripleMulOp_quadOp_apply R w x.val y.val u).symm
  map_zero' := JordanHomotope.ext (map_zero (quadOp R w))
  map_add' x y := JordanHomotope.ext (map_add (quadOp R w) x.val y.val)

/-- Underlying element of `quadOpHomotopeRingHom R w u x`. -/
@[simp, grind =] theorem quadOpHomotopeRingHom_apply_val (w u : J)
    (x : JordanHomotope R (quadOp R w u)) :
    (quadOpHomotopeRingHom R w u x).val = quadOp R w x.val := by rfl

/-- `R`-linearity of `CommJordan.quadOpHomotopeRingHom`. -/
@[simp] theorem quadOpHomotopeRingHom_map_smul (w u : J) (r : R)
    (x : JordanHomotope R (quadOp R w u)) :
    quadOpHomotopeRingHom R w u (r • x) = r • quadOpHomotopeRingHom R w u x :=
  JordanHomotope.ext (map_smul (quadOp R w) r x.val)

end StructureMaps

section UnitalStructureIsomorphisms

variable {R J : Type*} [CommRing R] [NonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)]

/-- When `w : J` is Jordan-invertible, $U_w \colon J^{(U_w(u))} \xrightarrow{\sim} J^{(u)}$ is an
`R`-linear ring isomorphism of McCrimmon homotopes for every `u : J`, with inverse $U_{w^{-1}}$. -/
noncomputable def quadOpHomotopeRingEquiv {w : J} (hw : IsJordanInvertible R w) (u : J) :
    JordanHomotope R (quadOp R w u) ≃+* JordanHomotope R u where
  toFun := quadOpHomotopeRingHom R w u
  invFun x := ⟨quadOp R hw.inv x.val⟩
  left_inv x := JordanHomotope.ext <| by
    change quadOp R hw.inv (quadOp R w x.val) = x.val
    rw [← _root_.mul_apply_eq_comp, hw.quadOp_inv_mul_quadOp, one_apply_eq_self]
  right_inv x := JordanHomotope.ext <| by
    change quadOp R w (quadOp R hw.inv x.val) = x.val
    rw [← _root_.mul_apply_eq_comp, hw.quadOp_mul_quadOp_inv, one_apply_eq_self]
  map_mul' x y := map_mul (quadOpHomotopeRingHom R w u) x y
  map_add' x y := map_add (quadOpHomotopeRingHom R w u) x y

/-- Underlying element of `quadOpHomotopeRingEquiv hw u x`. -/
@[simp, grind =] theorem quadOpHomotopeRingEquiv_apply_val {w : J}
    (hw : IsJordanInvertible R w) (u : J) (x : JordanHomotope R (quadOp R w u)) :
    (quadOpHomotopeRingEquiv hw u x).val = quadOp R w x.val := by rfl

/-- Underlying element of `(quadOpHomotopeRingEquiv hw u).symm x`. -/
@[simp, grind =] theorem quadOpHomotopeRingEquiv_symm_apply_val {w : J}
    (hw : IsJordanInvertible R w) (u : J) (x : JordanHomotope R u) :
    ((quadOpHomotopeRingEquiv hw u).symm x).val = quadOp R hw.inv x.val := by rfl

/-- `R`-linearity of `CommJordan.quadOpHomotopeRingEquiv`. -/
@[simp] theorem quadOpHomotopeRingEquiv_map_smul {w : J} (hw : IsJordanInvertible R w) (u : J)
    (r : R) (x : JordanHomotope R (quadOp R w u)) :
    quadOpHomotopeRingEquiv hw u (r • x) = r • quadOpHomotopeRingEquiv hw u x :=
  JordanHomotope.ext (map_smul (quadOp R w) r x.val)

/-- Unital `R`-algebra isomorphism $U_w \colon J^{(U_w(u))} \xrightarrow{\sim} J^{(u)}$ between
McCrimmon isotopes when both `w` and `u` are Jordan-invertible, sending the identity
$U_{w^{-1}}(u^{-1})$ of $J^{(U_w(u))}$ to the identity $u^{-1}$ of $J^{(u)}$. -/
noncomputable def quadOpIsotopeRingEquiv {w u : J}
    (hw : IsJordanInvertible R w) (hu : IsJordanInvertible R u) :
    JordanIsotope R ((isJordanInvertible_quadOp_iff R w u).mpr ⟨hw, hu⟩) ≃+*
      JordanIsotope R hu where
  toFun x := ⟨quadOp R w x.val⟩
  invFun x := ⟨quadOp R hw.inv x.val⟩
  left_inv x := JordanIsotope.ext <| by
    dsimp; rw [← _root_.mul_apply_eq_comp, hw.quadOp_inv_mul_quadOp, one_apply_eq_self]
  right_inv x := JordanIsotope.ext <| by
    dsimp; rw [← _root_.mul_apply_eq_comp, hw.quadOp_mul_quadOp_inv, one_apply_eq_self]
  map_mul' x y := JordanIsotope.ext (tripleMulOp_quadOp_apply R w x.val y.val u).symm
  map_add' x y := JordanIsotope.ext (map_add (quadOp R w) x.val y.val)

/-- Underlying element of `quadOpIsotopeRingEquiv hw hu x`. -/
@[simp, grind =] theorem quadOpIsotopeRingEquiv_apply_val {w u : J}
    (hw : IsJordanInvertible R w) (hu : IsJordanInvertible R u)
    (x : JordanIsotope R ((isJordanInvertible_quadOp_iff R w u).mpr ⟨hw, hu⟩)) :
    (quadOpIsotopeRingEquiv hw hu x).val = quadOp R w x.val := by rfl

/-- Underlying element of `(quadOpIsotopeRingEquiv hw hu).symm x`. -/
@[simp, grind =] theorem quadOpIsotopeRingEquiv_symm_apply_val {w u : J}
    (hw : IsJordanInvertible R w) (hu : IsJordanInvertible R u) (x : JordanIsotope R hu) :
    ((quadOpIsotopeRingEquiv hw hu).symm x).val = quadOp R hw.inv x.val := by rfl

/-- `quadOpIsotopeRingEquiv` sends the identity $U_{w^{-1}}(u^{-1})$ of $J^{(U_w(u))}$ to
$u^{-1}$. -/
theorem quadOpIsotopeRingEquiv_map_one {w u : J}
    (hw : IsJordanInvertible R w) (hu : IsJordanInvertible R u) :
    quadOpIsotopeRingEquiv hw hu 1 = 1 := map_one (quadOpIsotopeRingEquiv hw hu)

/-- `R`-linearity of `CommJordan.quadOpIsotopeRingEquiv`. -/
@[simp] theorem quadOpIsotopeRingEquiv_map_smul {w u : J}
    (hw : IsJordanInvertible R w) (hu : IsJordanInvertible R u) (r : R)
    (x : JordanIsotope R ((isJordanInvertible_quadOp_iff R w u).mpr ⟨hw, hu⟩)) :
    quadOpIsotopeRingEquiv hw hu (r • x) = r • quadOpIsotopeRingEquiv hw hu x :=
  JordanIsotope.ext (map_smul (quadOp R w) r x.val)

/-- Square-element Jordan invertibility: if `w : J` is Jordan-invertible, then $w \circ w$ is
Jordan-invertible. -/
theorem IsJordanInvertible.mul_self {w : J} (hw : IsJordanInvertible R w) :
    IsJordanInvertible R (w * w) := by
  rw [← quadOp_apply_one R w]
  exact (isJordanInvertible_quadOp_iff R w 1).mpr ⟨hw, isJordanInvertible_one R⟩

/-- Unital `R`-algebra isomorphism $U_w \colon J^{(w \circ w)} \xrightarrow{\sim} J$ for any
Jordan-invertible element `w : J` (specializing $U_w \colon J^{(U_w(u))} \xrightarrow{\sim} J^{(u)}$
at $u = 1$). -/
noncomputable def quadOpMulSelfIsotopeRingEquiv {w : J} (hw : IsJordanInvertible R w) :
    JordanIsotope R hw.mul_self ≃+* J :=
  ((JordanIsotope.toHomotopeRingEquiv hw.mul_self).trans <|
    (JordanHomotope.congrRingEquiv R (quadOp_apply_one R w).symm).trans <|
      quadOpHomotopeRingEquiv hw 1).trans (JordanHomotope.homotopeOneRingEquiv R)

/-- Forward evaluation of `quadOpMulSelfIsotopeRingEquiv`. -/
@[simp, grind =] theorem quadOpMulSelfIsotopeRingEquiv_apply {w : J}
    (hw : IsJordanInvertible R w) (x : JordanIsotope R hw.mul_self) :
    quadOpMulSelfIsotopeRingEquiv hw x = quadOp R w x.val := by rfl

/-- Underlying element of `(quadOpMulSelfIsotopeRingEquiv hw).symm x`. -/
@[simp, grind =] theorem quadOpMulSelfIsotopeRingEquiv_symm_apply_val {w : J}
    (hw : IsJordanInvertible R w) (x : J) :
    ((quadOpMulSelfIsotopeRingEquiv hw).symm x).val = quadOp R hw.inv x := by rfl

/-- `R`-linearity of `CommJordan.quadOpMulSelfIsotopeRingEquiv`. -/
theorem quadOpMulSelfIsotopeRingEquiv_map_smul {w : J} (hw : IsJordanInvertible R w)
    (r : R) (x : JordanIsotope R hw.mul_self) :
    quadOpMulSelfIsotopeRingEquiv hw (r • x) = r • quadOpMulSelfIsotopeRingEquiv hw x :=
  map_smul (quadOp R w) r x.val

end UnitalStructureIsomorphisms

/-! ### 5. Non-vacuity and separation witnesses on quadratic spin factors -/

section SpinFactorWitnesses

/-- Over any nontrivial commutative ring `R` with `Invertible (2 : R)`, the Jordan-invertible
element `u = ⟨0, (1, 0)⟩` of `SpinFactor (dotBilin R)` yields a unital McCrimmon isotope
`JordanIsotope R hu` whose multiplicative identity `1` satisfies `(1 : JordanIsotope R hu).val ≠ 1`
in `SpinFactor (dotBilin R)` while `JordanIsotope R hu.mul_self ≃+* SpinFactor (dotBilin R)`. -/
theorem exists_isotope_shifted_one_spinFactor_dotBilin
    (R : Type*) [CommRing R] [Nontrivial R] [Invertible (2 : R)] :
    ∃ (u : SpinFactor (dotBilin R)) (hu : IsJordanInvertible R u),
      u ≠ 1 ∧ (1 : JordanIsotope R hu).val ≠ (1 : SpinFactor (dotBilin R)) ∧
        Nonempty (JordanIsotope R hu.mul_self ≃+* SpinFactor (dotBilin R)) := by
  let u : SpinFactor (dotBilin R) := ⟨0, (1, 0)⟩
  have hu : IsJordanInvertible R u := by
    rw [SpinFactor.isJordanInvertible_iff]
    simp only [dotBilin_apply, sq, mul_zero, mul_one, add_zero, zero_sub, u]
    exact isUnit_one.neg
  have hu_ne : u ≠ 1 := fun h ↦
    zero_ne_one (by simpa only [SpinFactor.one_scalar, u] using congrArg SpinFactor.scalar h)
  have hinv_eq : hu.inv = u := by
    apply hu.inv_eq_of_isJordanInverse
    rw [isJordanInverse_iff]
    have huu : u * u = 1 := by refine SpinFactor.ext ?_ (Prod.ext ?_ ?_) <;> simp [u]
    exact ⟨by rw [quadOp_self, huu, mul_one], by rw [huu, quadOp_apply_one, huu]⟩
  have hone_ne : (1 : JordanIsotope R hu).val ≠ (1 : SpinFactor (dotBilin R)) := by
    rw [JordanIsotope.one_val, hinv_eq]; exact hu_ne
  exact ⟨u, hu, hu_ne, hone_ne, ⟨quadOpMulSelfIsotopeRingEquiv hu⟩⟩

/-- Over any nontrivial commutative ring `R`, the nonzero non-invertible
element `u = ⟨1, (1, 0)⟩` of `SpinFactor (dotBilin R)` yields a degenerate McCrimmon homotope
`JordanHomotope R u` admitting a nonzero annihilator `a = ⟨1, (-1, 0)⟩` (`∀ y, a * y = 0`), hence
admitting no multiplicative identity (`¬ ∃ e, ∀ x, e * x = x`). -/
theorem exists_homotope_annihilator_no_identity_spinFactor_dotBilin
    (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ u : SpinFactor (dotBilin R),
      u ≠ 0 ∧ ¬ IsJordanInvertible R u ∧
        (∃ a : JordanHomotope R u, a ≠ 0 ∧ ∀ y : JordanHomotope R u, a * y = 0) ∧
        ¬ ∃ e : JordanHomotope R u, ∀ x : JordanHomotope R u, e * x = x := by
  let u : SpinFactor (dotBilin R) := ⟨1, (1, 0)⟩
  have hu0 : u ≠ 0 := fun h ↦
    one_ne_zero (by simpa only [SpinFactor.zero_scalar, u] using congrArg SpinFactor.scalar h)
  have hun : ¬ IsJordanInvertible R u := by
    rw [SpinFactor.isJordanInvertible_iff]
    simp only [dotBilin_apply, sq, mul_one, mul_zero, add_zero, sub_self, u]
    exact not_isUnit_zero
  let a : JordanHomotope R u := ⟨⟨1, (-1, 0)⟩⟩
  have ha0 : a ≠ 0 := fun h ↦
    one_ne_zero (by
      simpa only [JordanHomotope.zero_val, SpinFactor.zero_scalar, a] using
        congrArg (fun z : JordanHomotope R u ↦ z.val.scalar) h)
  have hann : ∀ y : JordanHomotope R u, a * y = 0 := fun y ↦ by
    apply JordanHomotope.ext
    rw [JordanHomotope.mul_val, JordanHomotope.zero_val, tripleMulOp_apply_eq]
    have hau : a.val * u = 0 := by refine SpinFactor.ext ?_ (Prod.ext ?_ ?_) <;> simp [a, u]
    rw [hau, zero_mul, zero_add, sub_eq_zero]
    refine SpinFactor.ext ?_ (Prod.ext ?_ ?_)
    · simp only [SpinFactor.mul_scalar, SpinFactor.mul_vec, dotBilin_apply, one_smul,
        Prod.smul_mk, Prod.fst_add, Prod.snd_add, smul_eq_mul, a, u]; ring
    · simp only [SpinFactor.mul_vec, SpinFactor.mul_scalar, dotBilin_apply, one_smul,
        Prod.smul_mk, Prod.fst_add, smul_eq_mul, a, u]; ring
    · simp only [SpinFactor.mul_vec, SpinFactor.mul_scalar, dotBilin_apply, one_smul,
        Prod.smul_mk, Prod.snd_add, smul_eq_mul, a, u]; ring
  have hnoe : ¬ ∃ e : JordanHomotope R u, ∀ x : JordanHomotope R u, e * x = x := by
    rintro ⟨e, he⟩; have hea := he a; rw [mul_comm, hann e] at hea; exact ha0 hea.symm
  exact ⟨u, hu0, hun, ⟨a, ha0, hann⟩, hnoe⟩

end SpinFactorWitnesses

end CommJordan
