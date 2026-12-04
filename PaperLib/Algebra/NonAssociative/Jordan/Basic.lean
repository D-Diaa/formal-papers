module

public import Mathlib.Algebra.Symmetrized
public import TauCeti.Algebra.Jordan.Derivation

import Mathlib.Tactic.LinearCombination

/-!
# Quadratic Operators, Polarized Identities, and Symmetrized Jordan Algebras

Foundational operator theory of commutative Jordan algebras over commutative rings:

1. **McCrimmon quadratic operator, Jordan triple product, and Jordan invertibility**: over any
   commutative ring `R` (without assuming `2` is invertible), we define `CommJordan.quadOp`
   ($U_x = 2 L_x^2 - L_{x^2}$), `CommJordan.triple` ($\{x, y, z\} = (U_{x+z} - U_x - U_z)(y)$),
   `CommJordan.IsJordanInverse`, and `CommJordan.IsJordanInvertible`.
2. **Polarized operator identities**: when `2` is invertible in `R`, we derive the cyclic
   operator commutator sum, the five-term formula for $L_{(x \circ z) \circ w}$, and the inner
   derivation bracket identity $[[L_x, L_y], L_z] = L_{[L_x, L_y](z)}$.
3. **Symmetrized associative algebras**: on `SymAlg A` ($A^{\mathrm{sym}}$), $U_x(y) = x y x$ in
   the associative product of `A`, and Jordan invertibility coincides with `IsUnit` in `A`.

## Main declarations

- `CommJordan.quadOp`, `CommJordan.triple`, `CommJordan.IsJordanInverse`,
  `CommJordan.IsJordanInvertible`
- `CommJordan.lie_mulLeft_add_cyclic`, `CommJordan.mulLeft_mul_mul`,
  `CommJordan.mul_mul_mul_apply`, `CommJordan.lie_lie_mulLeft`,
  `CommJordan.lie_jordanInnerDerivation_mulLeft`
- `CommJordan.unsym_quadOp`, `CommJordan.quadOp_sym`, `CommJordan.isJordanInverse_symAlg_iff`,
  `CommJordan.isJordanInvertible_symAlg_iff`
-/

public section

namespace CommJordan

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. McCrimmon quadratic representation, triple product, and Jordan invertibility -/

section QuadraticOperators

variable (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J]

/-- McCrimmon's quadratic operator $U_x = 2 L_x^2 - L_{x \circ x} \in \mathrm{End}_R(J)$ on a
commutative nonassociative `R`-algebra `J`. -/
def quadOp (x : J) : Module.End R J :=
  (2 : R) • (LinearMap.mulLeft R x * LinearMap.mulLeft R x) - LinearMap.mulLeft R (x * x)

/-- Operator definition of `CommJordan.quadOp`. -/
theorem quadOp_def (x : J) :
    quadOp R x =
      (2 : R) • (LinearMap.mulLeft R x * LinearMap.mulLeft R x) - LinearMap.mulLeft R (x * x) := by
  rfl

/-- Pointwise evaluation of `CommJordan.quadOp`: $U_x(y) = 2 (x \circ (x \circ y)) - (x \circ x)
\circ y$. -/
@[simp, grind =]
theorem quadOp_apply (x y : J) : quadOp R x y = (2 : R) • (x * (x * y)) - x * x * y := by rfl

/-- McCrimmon's quadratic operator at `0` vanishes. -/
@[simp] theorem quadOp_zero : quadOp R (0 : J) = 0 := LinearMap.ext fun y ↦ by simp

/-- McCrimmon's quadratic operator is even: $U_{-x} = U_x$. -/
@[simp] theorem quadOp_neg (x : J) : quadOp R (-x) = quadOp R x := LinearMap.ext fun y ↦ by simp

/-- Quadratic homogeneity $U_{r x} = r^2 U_x$ for scalar multiples. -/
theorem quadOp_smul (r : R) (x : J) : quadOp R (r • x) = (r ^ 2) • quadOp R x := by
  have : IsScalarTower R J J :=
    ⟨fun _ _ _ ↦ by simp only [smul_eq_mul]; rw [mul_comm, mul_smul_comm, mul_comm]⟩
  ext y; simp only [quadOp_apply, LinearMap.smul_apply, mul_smul_comm, smul_mul_assoc]; module

/-- The Jordan triple product $\{x, y, z\} \coloneqq (U_{x+z} - U_x - U_z)(y)$ on a commutative
nonassociative `R`-algebra `J`. -/
def triple (x y z : J) : J := (quadOp R (x + z) - quadOp R x - quadOp R z) y

/-- Polarization definition of `CommJordan.triple`. -/
theorem triple_def (x y z : J) :
    triple R x y z = (quadOp R (x + z) - quadOp R x - quadOp R z) y := by rfl

/-- Polarization of `CommJordan.quadOp` recovers `CommJordan.triple`. -/
theorem quadOp_add_sub_quadOp_apply (x y z : J) :
    (quadOp R (x + z) - quadOp R x - quadOp R z) y = triple R x y z := by rfl

/-- Expanded formula $\{x, y, z\} = 2((x \circ y) \circ z + (z \circ y) \circ x - (x \circ z)
\circ y)$ for the Jordan triple product. -/
@[simp, grind =]
theorem triple_apply (x y z : J) :
    triple R x y z = (2 : R) • (x * y * z + z * y * x - x * z * y) := by
  rw [triple_def]
  simp only [LinearMap.sub_apply, quadOp_apply, add_mul, mul_add]
  rw [mul_comm x (z * y), mul_comm z (x * y), mul_comm z x]
  module

/-- Outer symmetry $\{x, y, z\} = \{z, y, x\}$ of the Jordan triple product. -/
theorem triple_comm (x y z : J) : triple R x y z = triple R z y x := by
  simp only [triple_apply, mul_comm z x]; module

end QuadraticOperators

section UnitalInvertibility

variable (R : Type*) {J : Type*} [CommRing R] [NonAssocCommRing J]
  [Module R J] [SMulCommClass R J J]

/-- McCrimmon's quadratic operator at the multiplicative identity `1` is the identity map. -/
@[simp]
theorem quadOp_one : quadOp R (1 : J) = 1 := by
  ext y; simp only [quadOp_apply, one_mul, one_apply_eq_self]; module

/-- An element `y : J` is a Jordan inverse of `x : J` if $U_x(y) = x$ and $U_x(y \circ y) = 1$. -/
def IsJordanInverse (x y : J) : Prop := quadOp R x y = x ∧ quadOp R x (y * y) = 1

/-- Characterization of `CommJordan.IsJordanInverse` by the two quadratic operator equations. -/
@[simp, grind =]
theorem isJordanInverse_iff (x y : J) :
    IsJordanInverse R x y ↔ quadOp R x y = x ∧ quadOp R x (y * y) = 1 := by rfl

/-- An element `x : J` is Jordan-invertible if it admits a Jordan inverse in `J`. -/
def IsJordanInvertible (x : J) : Prop := ∃ y, IsJordanInverse R x y

/-- Characterization of `CommJordan.IsJordanInvertible` as existence of a Jordan inverse. -/
@[simp, grind =]
theorem isJordanInvertible_iff (x : J) :
    IsJordanInvertible R x ↔ ∃ y, IsJordanInverse R x y := by rfl

/-- The multiplicative identity `1 : J` is its own Jordan inverse. -/
theorem isJordanInverse_one : IsJordanInverse R (1 : J) 1 := by simp

/-- The multiplicative identity `1 : J` is Jordan-invertible. -/
theorem isJordanInvertible_one : IsJordanInvertible R (1 : J) := ⟨1, isJordanInverse_one R⟩

/-- In a nontrivial commutative unital nonassociative algebra, `0` has no Jordan inverse. -/
theorem not_isJordanInverse_zero [Nontrivial J] (y : J) : ¬ IsJordanInverse R (0 : J) y := by
  rintro ⟨-, h1⟩
  simp only [quadOp_zero, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

/-- In a nontrivial commutative unital nonassociative algebra, `0` is not Jordan-invertible. -/
theorem not_isJordanInvertible_zero [Nontrivial J] : ¬ IsJordanInvertible R (0 : J) :=
  fun ⟨y, hy⟩ ↦ not_isJordanInverse_zero R y hy

end UnitalInvertibility

/-! ### 2. Polarized operator identities in commutative Jordan algebras -/

section PolarizedIdentities

private lemma eq_zero_of_two_nsmul_eq_zero (R : Type*) {J : Type*} [CommRing R]
    [AddCommGroup J] [Module R J] [Invertible (2 : R)] {x : J} (hx : (2 : ℕ) • x = 0) : x = 0 := by
  simpa [← Nat.cast_smul_eq_nsmul R, smul_smul] using congrArg (⅟(2 : R) • ·) hx

variable (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)]

/-- Cyclic polarized commutator identity $[L_x, L_{y \circ z}] + [L_y, L_{z \circ x}] +
[L_z, L_{x \circ y}] = 0$ in $\mathrm{End}_R(J)$ when `2` is invertible in `R`. -/
theorem lie_mulLeft_add_cyclic (x y z : J) :
    ⁅(LinearMap.mulLeft R x : Module.End R J), LinearMap.mulLeft R (y * z)⁆ +
      ⁅LinearMap.mulLeft R y, LinearMap.mulLeft R (z * x)⁆ +
      ⁅LinearMap.mulLeft R z, LinearMap.mulLeft R (x * y)⁆ = 0 := by
  ext u
  have h : (2 : ℕ) •
      (x * (y * z * u) - y * z * (x * u) +
        (y * (z * x * u) - z * x * (y * u)) +
        (z * (x * y * u) - x * y * (z * u))) = 0 := by
    have h0 := DFunLike.congr_fun (two_nsmul_lie_lmul_lmul_add_add_eq_zero x y z) u
    simp only [Ring.lie_def] at h0
    exact h0
  simp only [LinearMap.add_apply, Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    LinearMap.mulLeft_apply, LinearMap.zero_apply]
  exact eq_zero_of_two_nsmul_eq_zero R h

end PolarizedIdentities

section PolarizedMulApply

/-- Elementwise five-term linearized Jordan identity for $((x \circ z) \circ w) \circ u$. -/
theorem mul_mul_mul_apply (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
    [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)] (x z w u : J) :
    x * z * w * u =
      x * z * (w * u) + x * w * (z * u) + z * w * (x * u) -
        x * (w * (z * u)) - z * (w * (x * u)) := by
  have h := DFunLike.congr_fun (lie_mulLeft_add_cyclic R x u z) w
  simp only [LinearMap.add_apply, Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    LinearMap.mulLeft_apply, LinearMap.zero_apply] at h
  have e₁ : x * (u * z * w) = x * (w * (z * u)) := by rw [mul_comm u z, mul_comm (z * u) w]
  have e₂ : u * z * (x * w) = x * w * (z * u) := by rw [mul_comm u z, mul_comm (z * u) (x * w)]
  have e₃ : u * (z * x * w) = x * z * w * u := by rw [mul_comm z x, mul_comm u (x * z * w)]
  have e₄ : z * x * (u * w) = x * z * (w * u) := by rw [mul_comm z x, mul_comm u w]
  have e₅ : z * (x * u * w) = z * (w * (x * u)) := by rw [mul_comm (x * u) w]
  have e₆ : x * u * (z * w) = z * w * (x * u) := by rw [mul_comm (x * u) (z * w)]
  rw [e₁, e₂, e₃, e₄, e₅, e₆] at h
  linear_combination (norm := abel) h

variable (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J] [Invertible (2 : R)]

/-- Five-term operator identity $L_{(x \circ z) \circ w} = L_{x \circ z} L_w + L_{x \circ w} L_z
+ L_{z \circ w} L_x - L_x L_w L_z - L_z L_w L_x$ in $\mathrm{End}_R(J)$. -/
theorem mulLeft_mul_mul (x z w : J) :
    (LinearMap.mulLeft R (x * z * w) : Module.End R J) =
      LinearMap.mulLeft R (x * z) * LinearMap.mulLeft R w +
        LinearMap.mulLeft R (x * w) * LinearMap.mulLeft R z +
        LinearMap.mulLeft R (z * w) * LinearMap.mulLeft R x -
        LinearMap.mulLeft R x * LinearMap.mulLeft R w * LinearMap.mulLeft R z -
        LinearMap.mulLeft R z * LinearMap.mulLeft R w * LinearMap.mulLeft R x := by
  ext u
  simpa only [LinearMap.sub_apply, LinearMap.add_apply, _root_.mul_apply_eq_comp,
    LinearMap.mulLeft_apply] using mul_mul_mul_apply R x z w u

/-- The commutator of an inner derivation $[L_x, L_y]$ with $L_z$ is left multiplication by
$[L_x, L_y](z) = x \circ (y \circ z) - y \circ (x \circ z)$. -/
theorem lie_lie_mulLeft (x y z : J) :
    ⁅⁅(LinearMap.mulLeft R x : Module.End R J), LinearMap.mulLeft R y⁆, LinearMap.mulLeft R z⁆ =
      LinearMap.mulLeft R (x * (y * z) - y * (x * z)) := by
  ext u
  have h₁ := mul_mul_mul_apply R y z x u
  have h₂ := mul_mul_mul_apply R x z y u
  simp only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp, LinearMap.mulLeft_apply,
    sub_mul, mul_sub]
  rw [mul_comm x (y * z), mul_comm y (x * z), h₁, h₂]
  simp only [mul_comm y x, mul_comm z x, mul_comm z y]
  abel

/-- Compatibility of `TauCeti.jordanInnerDerivation` with left multiplication operators:
$[[L_x, L_y], L_z] = L_{[L_x, L_y](z)}$. -/
theorem lie_jordanInnerDerivation_mulLeft [IsScalarTower R J J] (x y z : J) :
    ⁅(TauCeti.jordanInnerDerivation R x y : Module.End R J), LinearMap.mulLeft R z⁆ =
      LinearMap.mulLeft R ((TauCeti.jordanInnerDerivation R x y : Module.End R J) z) := by
  ext u
  have h := DFunLike.congr_fun (lie_lie_mulLeft R x y z) u
  simpa only [Ring.lie_def, LinearMap.sub_apply, _root_.mul_apply_eq_comp,
    TauCeti.jordanInnerDerivation_apply, LinearMap.mulLeft_apply] using h

end PolarizedMulApply

/-! ### 3. Symmetrized associative algebras -/

section Symmetrized

/-- The symmetrized algebra `Aˢʸᵐ` of an associative ring with `Invertible (2 : A)` is a
commutative nonassociative ring. -/
instance instNonAssocCommRingSymAlg {A : Type*} [Ring A] [Invertible (2 : A)] :
    NonAssocCommRing Aˢʸᵐ :=
  { (inferInstance : NonAssocRing Aˢʸᵐ) with mul_comm := SymAlg.mul_comm }

/-- Scalar multiplication commutes with symmetrized multiplication on `Aˢʸᵐ`. -/
instance instSMulCommClassSymAlg {R A : Type*} [Semiring R] [Ring A] [Invertible (2 : A)]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    SMulCommClass R Aˢʸᵐ Aˢʸᵐ where
  smul_comm r a b := SymAlg.unsym_injective <| by
    simp only [smul_eq_mul, SymAlg.unsym_mul, SymAlg.unsym_smul, mul_smul_comm, smul_mul_assoc,
      ← smul_add]

/-- Scalar multiplication forms a scalar tower with symmetrized multiplication on `Aˢʸᵐ`. -/
instance instIsScalarTowerSymAlg {R A : Type*} [Semiring R] [Ring A] [Invertible (2 : A)]
    [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] :
    IsScalarTower R Aˢʸᵐ Aˢʸᵐ where
  smul_assoc r a b := SymAlg.unsym_injective <| by
    simp only [smul_eq_mul, SymAlg.unsym_mul, SymAlg.unsym_smul, smul_mul_assoc, mul_smul_comm,
      ← smul_add]

variable (R : Type*) {A : Type*} [CommRing R] [Ring A] [Module R A]
  [SMulCommClass R A A] [IsScalarTower R A A] [Invertible (2 : A)]

/-- In the symmetrized Jordan algebra `Aˢʸᵐ`, McCrimmon's quadratic operator acts as
$U_x(y) = x y x$ in the underlying associative ring `A`. -/
theorem unsym_quadOp (x y : Aˢʸᵐ) :
    SymAlg.unsym (quadOp R x y) = SymAlg.unsym x * SymAlg.unsym y * SymAlg.unsym x := by
  set a := SymAlg.unsym x
  set b := SymAlg.unsym y
  have hcomm : a * ⅟(2 : A) = ⅟(2 : A) * a := by
    have h2 : Commute (2 : A) a := by
      rw [← one_add_one_eq_two]; exact (Commute.one_left a).add_left (Commute.one_left a)
    exact h2.invOf_left.eq.symm
  rw [quadOp_apply, SymAlg.unsym_sub, SymAlg.unsym_smul, two_smul, ← two_mul,
    SymAlg.unsym_mul, SymAlg.unsym_mul x y, SymAlg.unsym_mul (x * x) y, SymAlg.unsym_mul_self,
    ← mul_assoc (2 : A) (⅟(2 : A)), mul_invOf_self, one_mul, ← mul_assoc a (⅟(2 : A)), hcomm,
    mul_assoc (⅟(2 : A)) a, mul_assoc (⅟(2 : A)) (a * b + b * a) a, ← mul_add, ← mul_sub]
  have hinner :
      a * (a * b + b * a) + (a * b + b * a) * a - (a * a * b + b * (a * a)) =
        (2 : A) * (a * b * a) := by
    rw [two_mul]; simp only [mul_add, add_mul, mul_assoc]; abel
  rw [hinner, ← mul_assoc, invOf_mul_self, one_mul]

/-- Action of `CommJordan.quadOp` on `SymAlg.sym` elements: $U_a(b) = a b a$. -/
theorem quadOp_sym (a b : A) :
    quadOp R (SymAlg.sym a) (SymAlg.sym b) = SymAlg.sym (a * b * a) :=
  SymAlg.unsym_injective <| by
    rw [unsym_quadOp R, SymAlg.unsym_sym, SymAlg.unsym_sym, SymAlg.unsym_sym]

/-- In `Aˢʸᵐ`, `y` is a Jordan inverse of `x` if and only if `x` and `y` are two-sided
multiplicative inverses in the associative ring `A`. -/
theorem isJordanInverse_symAlg_iff (x y : Aˢʸᵐ) :
    IsJordanInverse R x y ↔
      SymAlg.unsym x * SymAlg.unsym y = 1 ∧ SymAlg.unsym y * SymAlg.unsym x = 1 := by
  rw [isJordanInverse_iff, ← SymAlg.unsym_inj (a := quadOp R x y),
    ← SymAlg.unsym_inj (a := quadOp R x (y * y)), unsym_quadOp R, unsym_quadOp R,
    SymAlg.unsym_mul_self, SymAlg.unsym_one]
  set a := SymAlg.unsym x
  set b := SymAlg.unsym y
  constructor
  · rintro ⟨h1, h2⟩
    have hl : (a * (b * b)) * a = 1 := h2
    have hr : a * (b * b * a) = 1 := by simpa only [mul_assoc] using h2
    refine ⟨?_, ?_⟩
    · calc
        a * b = a * b * (a * (b * b * a)) := by rw [hr, mul_one]
        _ = a * b * a * (b * b * a) := by rw [← mul_assoc]
        _ = a * (b * b * a) := by rw [h1]
        _ = 1 := hr
    · calc
        b * a = a * (b * b) * a * b * a := by rw [hl, one_mul]
        _ = a * (b * b) * (a * b * a) := by simp only [mul_assoc]
        _ = a * (b * b) * a := by rw [h1]
        _ = 1 := hl
  · rintro ⟨hab, hba⟩
    refine ⟨by rw [hab, one_mul], ?_⟩
    calc
      a * (b * b) * a = (a * b) * (b * a) := by simp only [mul_assoc]
      _ = 1 := by rw [hab, hba, mul_one]

/-- An element `x : Aˢʸᵐ` is Jordan-invertible if and only if `SymAlg.unsym x` is a unit in `A`. -/
theorem isJordanInvertible_symAlg_iff (x : Aˢʸᵐ) :
    IsJordanInvertible R x ↔ IsUnit (SymAlg.unsym x) := by
  rw [isJordanInvertible_iff]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨hab, hba⟩ := (isJordanInverse_symAlg_iff R x y).mp hy
    exact ⟨⟨SymAlg.unsym x, SymAlg.unsym y, hab, hba⟩, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨SymAlg.sym (↑u⁻¹ : A), (isJordanInverse_symAlg_iff R x _).mpr ?_⟩
    rw [SymAlg.unsym_sym, ← hu]
    exact ⟨u.mul_inv, u.inv_mul⟩

end Symmetrized

end CommJordan
