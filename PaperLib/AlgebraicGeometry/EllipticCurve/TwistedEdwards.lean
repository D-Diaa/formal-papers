module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Montgomery.Basic

/-!
# Twisted Edwards Curves, Associated Montgomery Models, and $j$-Invariants

This module formalizes twisted Edwards curves $E_{a,d} : a x^2 + y^2 = 1 + d x^2 y^2$ over
commutative rings and fields, their rational point carriers, origin $(0, 1)$, coordinate negation,
and two-torsion point $(0, -1)$, their associated monic Montgomery Weierstrass models
`TauCeti.Montgomery.model`, the two-sided inverse equivalence between elliptic twisted Edwards
parameters and elliptic Montgomery parameters, and the closed-form $j$-invariant formula together
with swap and scaling symmetries.

## Main declarations

- `TwistedEdwardsCurve`, `TwistedEdwardsCurve.edwardsCurve`, `TwistedEdwardsCurve.swap`,
  `TwistedEdwardsCurve.map`, `TwistedEdwardsCurve.baseChange`: twisted Edwards parameter pairs,
  untwisted Edwards curves, parameter transposition, and functorial base change.
- `TwistedEdwardsCurve.Equation`, `TwistedEdwardsCurve.Point`,
  `TwistedEdwardsCurve.twoTorsionPoint`, `TwistedEdwardsCurve.IsElliptic`: affine curve equation,
  rational point carrier with origin $(0, 1)$, coordinate negation, two-torsion point $(0, -1)$,
  and ellipticity mixin (`isElliptic_iff`, `isElliptic_iff_ne_zero`).
- `TwistedEdwardsCurve.montgomeryA`, `TwistedEdwardsCurve.montgomeryB`,
  `TwistedEdwardsCurve.toMontgomeryModel`, `TwistedEdwardsCurve.ofMontgomery`,
  `TwistedEdwardsCurve.ellipticEquivMontgomery`: associated monic Montgomery Weierstrass model,
  inverse construction, and two-sided parameter equivalence over arbitrary commutative rings.
- `TwistedEdwardsCurve.j_toMontgomeryModel`, `TwistedEdwardsCurve.j_toMontgomeryModel_swap`,
  `TwistedEdwardsCurve.j_toMontgomeryModel_scale`: explicit $j$-invariant formula over fields and
  its invariance under parameter transposition and nonzero scaling.
-/

public section

/-- A twisted Edwards curve $E_{a,d} : a x^2 + y^2 = 1 + d x^2 y^2$ over a type $R$, represented by
its parameters $(a, d) \in R \times R$. -/
@[ext]
structure TwistedEdwardsCurve (R : Type*) where
  /-- The quadratic $x^2$-coefficient $a$ of the twisted Edwards equation. -/
  a : R
  /-- The biquadratic $x^2 y^2$-coefficient $d$ of the twisted Edwards equation. -/
  d : R
  deriving DecidableEq

namespace TwistedEdwardsCurve

/-! ### Curves, base change, rational points, and ellipticity -/

section Basic

variable {R S T : Type*}

/-- Default inhabited instance on `TwistedEdwardsCurve R`. -/
instance instInhabited [Inhabited R] : Inhabited (TwistedEdwardsCurve R) := ⟨⟨default, default⟩⟩

/-- Parameter transposition $(a, d) \mapsto (d, a)$ on a twisted Edwards curve. -/
def swap (E : TwistedEdwardsCurve R) : TwistedEdwardsCurve R := ⟨E.d, E.a⟩

/-- Unfolding definition of `TwistedEdwardsCurve.swap`. -/
theorem swap_def (E : TwistedEdwardsCurve R) : E.swap = ⟨E.d, E.a⟩ := (rfl)

/-- The $a$-parameter of `E.swap` is `E.d`. -/
@[simp, grind =] theorem swap_a (E : TwistedEdwardsCurve R) : E.swap.a = E.d := (rfl)

/-- The $d$-parameter of `E.swap` is `E.a`. -/
@[simp, grind =] theorem swap_d (E : TwistedEdwardsCurve R) : E.swap.d = E.a := (rfl)

/-- Parameter transposition is involutive: `E.swap.swap = E`. -/
@[simp] theorem swap_swap (E : TwistedEdwardsCurve R) : E.swap.swap = E := (rfl)

/-- The untwisted Edwards curve $E_d := E_{1,d}$ with affine equation
$x^2 + y^2 = 1 + d x^2 y^2$. -/
def edwardsCurve [One R] (d : R) : TwistedEdwardsCurve R := ⟨1, d⟩

/-- Unfolding definition of `TwistedEdwardsCurve.edwardsCurve`. -/
theorem edwardsCurve_def [One R] (d : R) : edwardsCurve d = ⟨1, d⟩ := (rfl)

/-- The $a$-parameter of the untwisted Edwards curve $E_d$ is $1$. -/
@[simp, grind =] theorem edwardsCurve_a [One R] (d : R) : (edwardsCurve d).a = 1 := (rfl)

/-- The $d$-parameter of the untwisted Edwards curve $E_d$ is $d$. -/
@[simp, grind =] theorem edwardsCurve_d [One R] (d : R) : (edwardsCurve d).d = d := (rfl)

/-- Functorial map of a twisted Edwards curve along a ring homomorphism `f : R →+* S`. -/
def map [Semiring R] [Semiring S] (f : R →+* S) (E : TwistedEdwardsCurve R) :
    TwistedEdwardsCurve S :=
  ⟨f E.a, f E.d⟩

/-- Unfolding definition of `TwistedEdwardsCurve.map`. -/
theorem map_def [Semiring R] [Semiring S] (f : R →+* S) (E : TwistedEdwardsCurve R) :
    E.map f = ⟨f E.a, f E.d⟩ := (rfl)

/-- The $a$-parameter of `E.map f` is `f E.a`. -/
@[simp, grind =] theorem map_a [Semiring R] [Semiring S] (f : R →+* S) (E : TwistedEdwardsCurve R) :
    (E.map f).a = f E.a := (rfl)

/-- The $d$-parameter of `E.map f` is `f E.d`. -/
@[simp, grind =] theorem map_d [Semiring R] [Semiring S] (f : R →+* S) (E : TwistedEdwardsCurve R) :
    (E.map f).d = f E.d := (rfl)

/-- Mapping a twisted Edwards curve along the identity ring homomorphism fixes it. -/
@[simp] theorem map_id [Semiring R] (E : TwistedEdwardsCurve R) : E.map (RingHom.id R) = E := (rfl)

/-- Functoriality of `map` under composition of ring homomorphisms. -/
theorem map_map [Semiring R] [Semiring S] [Semiring T] (f : R →+* S) (g : S →+* T)
    (E : TwistedEdwardsCurve R) : (E.map f).map g = E.map (g.comp f) := (rfl)

/-- Mapping an untwisted Edwards curve $E_d$ along `f` yields $E_{f(d)}$. -/
@[simp] theorem map_edwardsCurve [Semiring R] [Semiring S] (f : R →+* S) (d : R) :
    (edwardsCurve d).map f = edwardsCurve (f d) := by ext <;> simp

/-- Mapping along an injective ring homomorphism is injective on twisted Edwards curves. -/
theorem map_injective [Semiring R] [Semiring S] {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (map f) := fun _ _ h ↦
  TwistedEdwardsCurve.ext (hf (by simpa using congrArg a h)) (hf (by simpa using congrArg d h))

/-- Base change of a twisted Edwards curve to an $R$-algebra $S$. -/
def baseChange [CommSemiring R] (S : Type*) [Semiring S] [Algebra R S]
    (E : TwistedEdwardsCurve R) : TwistedEdwardsCurve S :=
  E.map (algebraMap R S)

/-- Unfolding definition of `TwistedEdwardsCurve.baseChange`. -/
theorem baseChange_def [CommSemiring R] (S : Type*) [Semiring S] [Algebra R S]
    (E : TwistedEdwardsCurve R) : E.baseChange S = E.map (algebraMap R S) := (rfl)

/-- The $a$-parameter of `E.baseChange S` is `algebraMap R S E.a`. -/
@[simp, grind =] theorem baseChange_a [CommSemiring R] (S : Type*) [Semiring S] [Algebra R S]
    (E : TwistedEdwardsCurve R) : (E.baseChange S).a = algebraMap R S E.a := (rfl)

/-- The $d$-parameter of `E.baseChange S` is `algebraMap R S E.d`. -/
@[simp, grind =] theorem baseChange_d [CommSemiring R] (S : Type*) [Semiring S] [Algebra R S]
    (E : TwistedEdwardsCurve R) : (E.baseChange S).d = algebraMap R S E.d := (rfl)

/-- Base changing a twisted Edwards curve to its own base semiring fixes it. -/
@[simp]
theorem baseChange_self [CommSemiring R] (E : TwistedEdwardsCurve R) : E.baseChange R = E := (rfl)

/-- Base changing an untwisted Edwards curve $E_d$ to an $R$-algebra $S$ maps $d$ along
`algebraMap R S`. -/
@[simp] theorem baseChange_edwardsCurve [CommSemiring R] (S : Type*) [Semiring S] [Algebra R S]
    (d : R) :
    (edwardsCurve d).baseChange S = edwardsCurve (algebraMap R S d) := by ext <;> simp

/-- Mapping a base-changed twisted Edwards curve along an algebra homomorphism yields the base
change to the target algebra. -/
@[simp] theorem map_baseChange [CommSemiring R] {A : Type*} [CommSemiring A] [Algebra R A]
    {B : Type*} [Semiring B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    {C : Type*} [Semiring C] [Algebra R C] [Algebra A C] [IsScalarTower R A C]
    (g : B →ₐ[A] C) (E : TwistedEdwardsCurve R) :
    (E.baseChange B).map ↑g = E.baseChange C :=
  congrArg (fun f ↦ E.map f) (g.comp_algebraMap_of_tower R)

end Basic

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S] (E : TwistedEdwardsCurve R)

/-- The affine equation $a x^2 + y^2 = 1 + d x^2 y^2$ of a twisted Edwards curve over $R$. -/
def Equation (x y : R) : Prop := E.a * x ^ 2 + y ^ 2 = 1 + E.d * x ^ 2 * y ^ 2

/-- Unfolding characterization of `TwistedEdwardsCurve.Equation`. -/
@[simp, grind =] theorem equation_iff (x y : R) :
    E.Equation x y ↔ E.a * x ^ 2 + y ^ 2 = 1 + E.d * x ^ 2 * y ^ 2 := Iff.rfl

/-- The neutral origin $(0, 1)$ satisfies the twisted Edwards equation over every commutative
ring. -/
theorem equation_zero_one : E.Equation 0 1 := by rw [equation_iff]; ring

/-- The distinguished two-torsion point $(0, -1)$ satisfies the twisted Edwards equation over every
commutative ring. -/
theorem equation_zero_neg_one : E.Equation 0 (-1) := by rw [equation_iff]; ring

variable {E} in
/-- Negating the $x$-coordinate preserves the twisted Edwards equation. -/
theorem Equation.neg {x y : R} (h : E.Equation x y) : E.Equation (-x) y := by
  rw [equation_iff] at h ⊢; linear_combination h

variable {E} in
/-- Negating the $y$-coordinate preserves the twisted Edwards equation. -/
theorem Equation.neg_snd {x y : R} (h : E.Equation x y) : E.Equation x (-y) := by
  rw [equation_iff] at h ⊢; linear_combination h

/-- Negating the $x$-coordinate is an equivalence for the twisted Edwards equation. -/
theorem equation_neg_left (x y : R) : E.Equation (-x) y ↔ E.Equation x y :=
  ⟨fun h ↦ neg_neg x ▸ h.neg, Equation.neg⟩

/-- Negating the $y$-coordinate is an equivalence for the twisted Edwards equation. -/
theorem equation_neg_right (x y : R) : E.Equation x (-y) ↔ E.Equation x y :=
  ⟨fun h ↦ neg_neg y ▸ h.neg_snd, Equation.neg_snd⟩

variable {E} in
/-- Ring homomorphisms carry solutions of $E_{a,d}$ to solutions of $E_{f(a), f(d)}$. -/
theorem Equation.map (f : R →+* S) {x y : R} (h : E.Equation x y) :
    (E.map f).Equation (f x) (f y) := by
  rw [equation_iff, map_a, map_d]
  simpa [map_add, map_mul, map_pow] using congrArg f h

/-- Along an injective ring homomorphism `f`, `(f x, f y)` satisfies `E.map f` if and only if
`(x, y)` satisfies `E`. -/
theorem map_equation_iff {f : R →+* S} (hf : Function.Injective f) (x y : R) :
    (E.map f).Equation (f x) (f y) ↔ E.Equation x y := by
  refine ⟨fun h ↦ ?_, Equation.map f⟩
  rw [equation_iff, map_a, map_d] at h
  exact hf (by simpa [map_add, map_mul, map_pow] using h)

/-- The type of $R$-rational points
$E_{a,d}(R) = \{(x, y) \in R \times R : a x^2 + y^2 = 1 + d x^2 y^2\}$ of a twisted Edwards
curve. -/
abbrev Point : Type _ := {p : R × R // E.Equation p.1 p.2}

variable {E} in
/-- Two rational points of $E$ are equal if their $x$- and $y$-coordinates agree. -/
@[ext]
theorem Point.ext {P Q : E.Point} (hx : P.1.1 = Q.1.1) (hy : P.1.2 = Q.1.2) : P = Q :=
  Subtype.ext (Prod.ext hx hy)

variable {E} in
/-- Constructor for an $R$-rational point of $E$ from coordinates $(x, y)$ and a proof of
`E.Equation x y`. -/
def Point.mk {x y : R} (h : E.Equation x y) : E.Point := ⟨(x, y), h⟩

/-- The $x$-coordinate of `Point.mk h` is $x$. -/
@[simp] theorem Point.mk_fst {x y : R} (h : E.Equation x y) : (Point.mk h).1.1 = x := (rfl)

/-- The $y$-coordinate of `Point.mk h` is $y$. -/
@[simp] theorem Point.mk_snd {x y : R} (h : E.Equation x y) : (Point.mk h).1.2 = y := (rfl)

variable {E} in
/-- Every rational point of $E$ satisfies the twisted Edwards curve equation. -/
theorem Point.equation (P : E.Point) : E.Equation P.1.1 P.1.2 := P.2

/-- The distinguished neutral point $O = (0, 1) \in E_{a,d}(R)$. -/
instance instZeroPoint : Zero E.Point := ⟨⟨(0, 1), E.equation_zero_one⟩⟩

/-- Unfolding definition of the neutral point $O = (0, 1)$ in `E.Point`. -/
theorem zero_def : (0 : E.Point) = ⟨(0, 1), E.equation_zero_one⟩ := (rfl)

/-- The $x$-coordinate of the neutral point $O = (0, 1)$ is $0$. -/
@[simp] theorem zero_fst : (0 : E.Point).1.1 = 0 := (rfl)

/-- The $y$-coordinate of the neutral point $O = (0, 1)$ is $1$. -/
@[simp] theorem zero_snd : (0 : E.Point).1.2 = 1 := (rfl)

/-- Inhabited instance on `E.Point` with default neutral point $O = (0, 1)$. -/
instance instInhabitedPoint : Inhabited E.Point := ⟨0⟩

/-- Coordinate negation $-(x, y) := (-x, y)$ on $E_{a,d}(R)$. -/
instance instNegPoint : Neg E.Point := ⟨fun P ↦ ⟨(-P.1.1, P.1.2), P.2.neg⟩⟩

/-- Unfolding definition of coordinate negation $-(x, y) = (-x, y)$ on `E.Point`. -/
theorem neg_def (P : E.Point) : -P = ⟨(-P.1.1, P.1.2), P.2.neg⟩ := (rfl)

/-- Negating a point negates its $x$-coordinate. -/
@[simp, grind =] theorem neg_fst (P : E.Point) : (-P).1.1 = -P.1.1 := (rfl)

/-- Negating a point leaves its $y$-coordinate unchanged. -/
@[simp, grind =] theorem neg_snd (P : E.Point) : (-P).1.2 = P.1.2 := (rfl)

/-- Coordinate negation on $E_{a,d}(R)$ is involutive. -/
instance instInvolutiveNegPoint : InvolutiveNeg E.Point where
  neg_neg P := by ext <;> simp

/-- The neutral point $O = (0, 1)$ is fixed by coordinate negation. -/
@[simp] theorem neg_zero_point : -(0 : E.Point) = 0 := by ext <;> simp

/-- The distinguished two-torsion point $T_0 = (0, -1) \in E_{a,d}(R)$. -/
def twoTorsionPoint : E.Point := ⟨(0, -1), E.equation_zero_neg_one⟩

/-- Unfolding definition of the two-torsion point $T_0 = (0, -1)$ in `E.Point`. -/
theorem twoTorsionPoint_def : E.twoTorsionPoint = ⟨(0, -1), E.equation_zero_neg_one⟩ := (rfl)

/-- The $x$-coordinate of $T_0 = (0, -1)$ is $0$. -/
@[simp, grind =] theorem twoTorsionPoint_fst : E.twoTorsionPoint.1.1 = 0 := (rfl)

/-- The $y$-coordinate of $T_0 = (0, -1)$ is $-1$. -/
@[simp, grind =] theorem twoTorsionPoint_snd : E.twoTorsionPoint.1.2 = -1 := (rfl)

/-- The two-torsion point $T_0 = (0, -1)$ is fixed by coordinate negation. -/
@[simp] theorem neg_twoTorsionPoint : -E.twoTorsionPoint = E.twoTorsionPoint := by ext <;> simp

/-- Whenever $2$ is a unit in a nontrivial ring $R$, $(0, -1) \ne (0, 1)$ in $E_{a,d}(R)$. -/
theorem twoTorsionPoint_ne_zero (h2 : IsUnit (2 : R)) [Nontrivial R] :
    E.twoTorsionPoint ≠ 0 := fun h ↦ by
  have hy : (-1 : R) = 1 := congrArg (fun P : E.Point ↦ P.1.2) h
  exact h2.ne_zero (by linear_combination -hy)

/-- Functorial action of a ring homomorphism `f : R →+* S` on rational points of a twisted
Edwards curve. -/
def mapPoint (f : R →+* S) (P : E.Point) : (E.map f).Point := ⟨(f P.1.1, f P.1.2), P.2.map f⟩

/-- The $x$-coordinate of `E.mapPoint f P` is `f P.1.1`. -/
@[simp, grind =] theorem mapPoint_fst (f : R →+* S) (P : E.Point) :
    (E.mapPoint f P).1.1 = f P.1.1 := (rfl)

/-- The $y$-coordinate of `E.mapPoint f P` is `f P.1.2`. -/
@[simp, grind =] theorem mapPoint_snd (f : R →+* S) (P : E.Point) :
    (E.mapPoint f P).1.2 = f P.1.2 := (rfl)

/-- Mapping rational points along a ring homomorphism preserves the neutral point $O = (0, 1)$. -/
@[simp] theorem mapPoint_zero (f : R →+* S) : E.mapPoint f 0 = 0 := by ext <;> simp

/-- Mapping rational points along a ring homomorphism commutes with coordinate negation. -/
@[simp] theorem mapPoint_neg (f : R →+* S) (P : E.Point) :
    E.mapPoint f (-P) = -(E.mapPoint f P) := by ext <;> simp

/-- Mapping rational points along a ring homomorphism preserves the distinguished two-torsion
point $T_0 = (0, -1)$. -/
@[simp] theorem mapPoint_twoTorsionPoint (f : R →+* S) :
    E.mapPoint f E.twoTorsionPoint = (E.map f).twoTorsionPoint := by ext <;> simp

/-- Nonsingularity / ellipticity condition for a twisted Edwards curve over a commutative ring $R$:
$2$, $a$, $d$, and $a - d$ are all units in $R$. -/
protected class IsElliptic : Prop where
  /-- $2$ is a unit in $R$. -/
  isUnit_two : IsUnit (2 : R)
  /-- The coefficient $a$ is a unit in $R$. -/
  isUnit_a : IsUnit E.a
  /-- The coefficient $d$ is a unit in $R$. -/
  isUnit_d : IsUnit E.d
  /-- The difference $a - d$ is a unit in $R$. -/
  isUnit_sub : IsUnit (E.a - E.d)

/-- Unfolding characterization of `TwistedEdwardsCurve.IsElliptic`. -/
@[simp, grind =]
theorem isElliptic_iff :
    E.IsElliptic ↔ IsUnit (2 : R) ∧ IsUnit E.a ∧ IsUnit E.d ∧ IsUnit (E.a - E.d) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Parameter transposition $(a, d) \mapsto (d, a)$ preserves ellipticity. -/
instance instIsEllipticSwap [hE : E.IsElliptic] : E.swap.IsElliptic where
  isUnit_two := hE.isUnit_two
  isUnit_a := hE.isUnit_d
  isUnit_d := hE.isUnit_a
  isUnit_sub := (show E.d - E.a = -(E.a - E.d) by ring) ▸ hE.isUnit_sub.neg

/-- Ring homomorphisms preserve ellipticity of twisted Edwards curves. -/
instance instIsEllipticMap (f : R →+* S) [hE : E.IsElliptic] : (E.map f).IsElliptic where
  isUnit_two := (map_ofNat f 2) ▸ hE.isUnit_two.map f
  isUnit_a := hE.isUnit_a.map f
  isUnit_d := hE.isUnit_d.map f
  isUnit_sub := (map_sub f E.a E.d) ▸ hE.isUnit_sub.map f

/-- Algebra base change preserves ellipticity of twisted Edwards curves. -/
instance instIsEllipticBaseChange [Algebra R S] [E.IsElliptic] : (E.baseChange S).IsElliptic :=
  inferInstanceAs (E.map (algebraMap R S)).IsElliptic

end CommRing

section FieldElliptic

variable {K : Type*} [Field K] (E : TwistedEdwardsCurve K)

/-- Over a field $K$, a twisted Edwards curve $E_{a,d}$ is elliptic if and only if $2 \ne 0$,
$a \ne 0$, $d \ne 0$, and $a \ne d$. -/
theorem isElliptic_iff_ne_zero :
    E.IsElliptic ↔ (2 : K) ≠ 0 ∧ E.a ≠ 0 ∧ E.d ≠ 0 ∧ E.a ≠ E.d := by
  simp [isElliptic_iff, sub_ne_zero]

end FieldElliptic

/-! ### Associated Montgomery Weierstrass model and $j$-invariant -/

section MontgomeryModel

variable {R : Type*} [CommRing R] (E : TwistedEdwardsCurve R) [hE : E.IsElliptic]

/-- The Montgomery parameter $A(E_{a,d}) = 2(a + d)(a - d)^{-1} \in R$ of an elliptic twisted
Edwards curve over $R$. -/
noncomputable def montgomeryA : R := 2 * (E.a + E.d) * ↑hE.isUnit_sub.unit⁻¹

/-- The Montgomery parameter $B(E_{a,d}) = 4(a - d)^{-1} \in R$ of an elliptic twisted Edwards
curve over $R$. -/
noncomputable def montgomeryB : R := 4 * ↑hE.isUnit_sub.unit⁻¹

/-- Unfolding definition of `TwistedEdwardsCurve.montgomeryA`. -/
theorem montgomeryA_def : E.montgomeryA = 2 * (E.a + E.d) * ↑hE.isUnit_sub.unit⁻¹ := (rfl)

/-- Unfolding definition of `TwistedEdwardsCurve.montgomeryB`. -/
theorem montgomeryB_def : E.montgomeryB = 4 * ↑hE.isUnit_sub.unit⁻¹ := (rfl)

/-- Defining product relation $A(E_{a,d}) (a - d) = 2(a + d)$ in $R$. -/
theorem montgomeryA_mul_sub : E.montgomeryA * (E.a - E.d) = 2 * (E.a + E.d) := by
  rw [montgomeryA_def, mul_assoc, hE.isUnit_sub.val_inv_mul, mul_one]

/-- Defining product relation $B(E_{a,d}) (a - d) = 4$ in $R$. -/
theorem montgomeryB_mul_sub : E.montgomeryB * (E.a - E.d) = 4 := by
  rw [montgomeryB_def, mul_assoc, hE.isUnit_sub.val_inv_mul, mul_one]

/-- The Montgomery parameter $B(E_{a,d}) = 4(a - d)^{-1}$ of an elliptic twisted Edwards curve is a
unit in $R$. -/
theorem isUnit_montgomeryB : IsUnit E.montgomeryB := by
  rw [montgomeryB_def, show (4 : R) = 2 ^ 2 by norm_num]
  exact (hE.isUnit_two.pow 2).mul (Units.isUnit _)

/-- Identity $A(E_{a,d})^2 - 4 = 16 a d (a - d)^{-2}$ in $R$. -/
theorem montgomeryA_sq_sub_four :
    E.montgomeryA ^ 2 - 4 = 16 * E.a * E.d * (↑hE.isUnit_sub.unit⁻¹ : R) ^ 2 := by
  rw [montgomeryA_def]
  linear_combination 4 * ((E.a - E.d) * ↑hE.isUnit_sub.unit⁻¹ + 1) * hE.isUnit_sub.mul_val_inv

/-- The quantity $A(E_{a,d})^2 - 4$ of an elliptic twisted Edwards curve is a unit in $R$. -/
theorem isUnit_montgomeryA_sq_sub_four : IsUnit (E.montgomeryA ^ 2 - 4) := by
  rw [E.montgomeryA_sq_sub_four, show (16 : R) = 2 ^ 4 by norm_num]
  exact (((hE.isUnit_two.pow 4).mul hE.isUnit_a).mul hE.isUnit_d).mul ((Units.isUnit _).pow 2)

/-- The associated monic Montgomery Weierstrass curve
$M(E_{a,d}) : Y^2 = X^3 + A(E_{a,d}) B(E_{a,d}) X^2 + B(E_{a,d})^2 X$ of an elliptic twisted
Edwards curve over $R$. -/
noncomputable abbrev toMontgomeryModel : WeierstrassCurve R :=
  TauCeti.Montgomery.model E.montgomeryA E.montgomeryB

/-- Unfolding definition of `TwistedEdwardsCurve.toMontgomeryModel`. -/
theorem toMontgomeryModel_def :
    E.toMontgomeryModel = TauCeti.Montgomery.model E.montgomeryA E.montgomeryB := (rfl)

/-- The discriminant of $M(E_{a,d})$ is $2^{20} a d (a - d)^{-8}$. -/
theorem toMontgomeryModel_Δ :
    E.toMontgomeryModel.Δ = 2 ^ 20 * E.a * E.d * (↑hE.isUnit_sub.unit⁻¹ : R) ^ 8 := by
  rw [TauCeti.Montgomery.model_Δ, E.montgomeryA_sq_sub_four, montgomeryB_def]; ring

/-- The associated monic Montgomery Weierstrass curve of an elliptic twisted Edwards curve is
elliptic over $R$. -/
instance instIsEllipticToMontgomeryModel : E.toMontgomeryModel.IsElliptic :=
  (TauCeti.Montgomery.isElliptic_model_iff E.montgomeryA E.montgomeryB).mpr
    ⟨hE.isUnit_two, E.isUnit_montgomeryB, E.isUnit_montgomeryA_sq_sub_four⟩

/-- Inverse construction building a twisted Edwards curve $E_{a,d}$ with $a = (A + 2) B^{-1}$ and
$d = (A - 2) B^{-1}$ from Montgomery parameters $(A, B)$ with $B \in R^\times$. -/
noncomputable def ofMontgomery (A B : R) (hB : IsUnit B) : TwistedEdwardsCurve R where
  a := (A + 2) * ↑hB.unit⁻¹
  d := (A - 2) * ↑hB.unit⁻¹

/-- Unfolding definition of `TwistedEdwardsCurve.ofMontgomery`. -/
theorem ofMontgomery_def (A B : R) (hB : IsUnit B) :
    ofMontgomery A B hB = ⟨(A + 2) * ↑hB.unit⁻¹, (A - 2) * ↑hB.unit⁻¹⟩ := (rfl)

/-- The $a$-parameter of `ofMontgomery A B hB` is $(A + 2) B^{-1}$. -/
@[simp, grind =] theorem ofMontgomery_a (A B : R) (hB : IsUnit B) :
    (ofMontgomery A B hB).a = (A + 2) * ↑hB.unit⁻¹ := (rfl)

/-- The $d$-parameter of `ofMontgomery A B hB` is $(A - 2) B^{-1}$. -/
@[simp, grind =] theorem ofMontgomery_d (A B : R) (hB : IsUnit B) :
    (ofMontgomery A B hB).d = (A - 2) * ↑hB.unit⁻¹ := (rfl)

/-- For Montgomery parameters $(A, B)$ with $2, B, A^2 - 4 \in R^\times$, `ofMontgomery A B hB` is
an elliptic twisted Edwards curve over $R$. -/
theorem isElliptic_ofMontgomery {A B : R} (h2 : IsUnit (2 : R)) (hB : IsUnit B)
    (hA : IsUnit (A ^ 2 - 4)) : (ofMontgomery A B hB).IsElliptic := by
  have hu_prod : IsUnit ((ofMontgomery A B hB).a * (ofMontgomery A B hB).d) := by
    rw [show (ofMontgomery A B hB).a * (ofMontgomery A B hB).d =
        (A ^ 2 - 4) * (↑hB.unit⁻¹ : R) ^ 2 by simp only [ofMontgomery_a, ofMontgomery_d]; ring]
    exact hA.mul ((Units.isUnit _).pow 2)
  refine ⟨h2, isUnit_of_mul_isUnit_left hu_prod, isUnit_of_mul_isUnit_right hu_prod, ?_⟩
  rw [show (ofMontgomery A B hB).a - (ofMontgomery A B hB).d = 2 ^ 2 * ↑hB.unit⁻¹ by
      simp only [ofMontgomery_a, ofMontgomery_d]; ring]
  exact (h2.pow 2).mul (Units.isUnit _)

/-- Recovering an elliptic twisted Edwards curve $E$ from its Montgomery parameters
$(A(E), B(E))$. -/
@[simp] theorem ofMontgomery_montgomery :
    ofMontgomery E.montgomeryA E.montgomeryB E.isUnit_montgomeryB = E := by
  set u : R := ↑hE.isUnit_sub.unit⁻¹
  set v : R := ↑E.isUnit_montgomeryB.unit⁻¹
  have hB : E.montgomeryB * v = 1 := E.isUnit_montgomeryB.mul_val_inv
  have hsub : (E.a - E.d) * u = 1 := hE.isUnit_sub.mul_val_inv
  have hinv : (4 : R) * (u * v) = 1 := by rw [montgomeryB_def] at hB; linear_combination hB
  ext <;> simp only [ofMontgomery_a, ofMontgomery_d, montgomeryA_def]
  · change (2 * (E.a + E.d) * u + 2) * v = E.a
    linear_combination E.a * hinv - 2 * v * hsub
  · change (2 * (E.a + E.d) * u - 2) * v = E.d
    linear_combination E.d * hinv + 2 * v * hsub

private lemma four_mul_inv_ofMontgomery {A B : R} (hB : IsUnit B)
    (hE' : (ofMontgomery A B hB).IsElliptic) :
    4 * (↑hB.unit⁻¹ : R) * ↑hE'.isUnit_sub.unit⁻¹ = 1 := by
  set w : R := ↑hE'.isUnit_sub.unit⁻¹
  have h : ((ofMontgomery A B hB).a - (ofMontgomery A B hB).d) * w = 1 :=
    hE'.isUnit_sub.mul_val_inv
  simp only [ofMontgomery_a, ofMontgomery_d] at h; linear_combination h

/-- Recovering the Montgomery parameter $A$ from `ofMontgomery A B hB`. -/
theorem montgomeryA_ofMontgomery {A B : R} (h2 : IsUnit (2 : R)) (hB : IsUnit B)
    (hA : IsUnit (A ^ 2 - 4)) :
    let hE' : (ofMontgomery A B hB).IsElliptic := isElliptic_ofMontgomery h2 hB hA
    @montgomeryA R _ (ofMontgomery A B hB) hE' = A := by
  intro hE'
  have h1 := four_mul_inv_ofMontgomery hB hE'
  rw [montgomeryA_def]; simp only [ofMontgomery_a, ofMontgomery_d]
  set w : R := ↑hE'.isUnit_sub.unit⁻¹
  change 2 * ((A + 2) * ↑hB.unit⁻¹ + (A - 2) * ↑hB.unit⁻¹) * w = A
  linear_combination A * h1

/-- Recovering the Montgomery parameter $B$ from `ofMontgomery A B hB`. -/
theorem montgomeryB_ofMontgomery {A B : R} (h2 : IsUnit (2 : R)) (hB : IsUnit B)
    (hA : IsUnit (A ^ 2 - 4)) :
    let hE' : (ofMontgomery A B hB).IsElliptic := isElliptic_ofMontgomery h2 hB hA
    @montgomeryB R _ (ofMontgomery A B hB) hE' = B := by
  intro hE'
  have h1 := four_mul_inv_ofMontgomery hB hE'
  set w : R := ↑hE'.isUnit_sub.unit⁻¹
  rw [montgomeryB_def]; change 4 * w = B
  linear_combination B * h1 - 4 * w * hB.mul_val_inv

variable (R) in
/-- Two-sided bijection between elliptic twisted Edwards parameter pairs $(a, d)$ over $R$ and
elliptic Montgomery parameter pairs $(A, B)$ over $R$. -/
noncomputable def ellipticEquivMontgomery :
    {E : TwistedEdwardsCurve R // E.IsElliptic} ≃
      {p : R × R // (TauCeti.Montgomery.model p.1 p.2).IsElliptic} where
  toFun E :=
    let _ : E.1.IsElliptic := E.2
    ⟨(E.1.montgomeryA, E.1.montgomeryB), E.1.instIsEllipticToMontgomeryModel⟩
  invFun p :=
    have hp := (TauCeti.Montgomery.isElliptic_model_iff p.1.1 p.1.2).mp p.2
    ⟨ofMontgomery p.1.1 p.1.2 hp.2.1, isElliptic_ofMontgomery hp.1 hp.2.1 hp.2.2⟩
  left_inv E := by let _ : E.1.IsElliptic := E.2; exact Subtype.ext E.1.ofMontgomery_montgomery
  right_inv p := by
    have hp := (TauCeti.Montgomery.isElliptic_model_iff p.1.1 p.1.2).mp p.2
    exact Subtype.ext (Prod.ext (montgomeryA_ofMontgomery hp.1 hp.2.1 hp.2.2)
      (montgomeryB_ofMontgomery hp.1 hp.2.1 hp.2.2))

/-- The first coordinate of `ellipticEquivMontgomery R ⟨E, hE'⟩` is `E.montgomeryA`. -/
@[simp] theorem ellipticEquivMontgomery_apply_fst {E : TwistedEdwardsCurve R} (hE' : E.IsElliptic) :
    ((ellipticEquivMontgomery R ⟨E, hE'⟩).1).1 = @montgomeryA R _ E hE' := (rfl)

/-- The second coordinate of `ellipticEquivMontgomery R ⟨E, hE'⟩` is `E.montgomeryB`. -/
@[simp] theorem ellipticEquivMontgomery_apply_snd {E : TwistedEdwardsCurve R} (hE' : E.IsElliptic) :
    ((ellipticEquivMontgomery R ⟨E, hE'⟩).1).2 = @montgomeryB R _ E hE' := (rfl)

/-- The inverse equivalence `(ellipticEquivMontgomery R).symm` acts by `ofMontgomery`. -/
@[simp] theorem ellipticEquivMontgomery_symm_apply {A B : R}
    (hp : (TauCeti.Montgomery.model A B).IsElliptic) :
    ((ellipticEquivMontgomery R).symm ⟨(A, B), hp⟩).1 =
      ofMontgomery A B ((TauCeti.Montgomery.isElliptic_model_iff A B).mp hp).2.1 := (rfl)

end MontgomeryModel

section MontgomeryField

variable {K : Type*} [Field K] (E : TwistedEdwardsCurve K) [hE : E.IsElliptic]

/-- Over a field $K$, $A(E_{a,d}) = 2(a + d)/(a - d)$. -/
theorem montgomeryA_eq_div : E.montgomeryA = 2 * (E.a + E.d) / (E.a - E.d) :=
  (eq_div_iff hE.isUnit_sub.ne_zero).mpr E.montgomeryA_mul_sub

/-- Over a field $K$, $B(E_{a,d}) = 4/(a - d)$. -/
theorem montgomeryB_eq_div : E.montgomeryB = 4 / (E.a - E.d) :=
  (eq_div_iff hE.isUnit_sub.ne_zero).mpr E.montgomeryB_mul_sub

/-- Over a field $K$, the Montgomery parameter $B(E_{a,d})$ is nonzero. -/
theorem montgomeryB_ne_zero : E.montgomeryB ≠ 0 := E.isUnit_montgomeryB.ne_zero

/-- Over a field $K$, $4 \ne 0$ whenever $E$ is elliptic. -/
theorem four_ne_zero_of_elliptic (E : TwistedEdwardsCurve K) [hE : E.IsElliptic] :
    (4 : K) ≠ 0 := by
  rw [show (4 : K) = 2 * 2 by norm_num]
  exact mul_ne_zero hE.isUnit_two.ne_zero hE.isUnit_two.ne_zero

/-- Over a field $K$, $a = (A(E_{a,d}) + 2) / B(E_{a,d})$. -/
theorem montgomery_a_eq_div : E.a = (E.montgomeryA + 2) / E.montgomeryB := by
  have hsub : E.a - E.d ≠ 0 := hE.isUnit_sub.ne_zero
  have h4 : (4 : K) ≠ 0 := E.four_ne_zero_of_elliptic
  rw [E.montgomeryA_eq_div, E.montgomeryB_eq_div]; field_simp [hsub, h4]; ring

/-- Over a field $K$, $d = (A(E_{a,d}) - 2) / B(E_{a,d})$. -/
theorem montgomery_d_eq_div : E.d = (E.montgomeryA - 2) / E.montgomeryB := by
  have hsub : E.a - E.d ≠ 0 := hE.isUnit_sub.ne_zero
  have h4 : (4 : K) ≠ 0 := E.four_ne_zero_of_elliptic
  rw [E.montgomeryA_eq_div, E.montgomeryB_eq_div]; field_simp [hsub, h4]; ring

/-- Over a field $K$, the $j$-invariant of the associated Montgomery Weierstrass model $M(E_{a,d})$
is $16 (a^2 + 14 a d + d^2)^3 / (a d (a - d)^4)$. -/
theorem j_toMontgomeryModel :
    E.toMontgomeryModel.j =
      16 * (E.a ^ 2 + 14 * E.a * E.d + E.d ^ 2) ^ 3 / (E.a * E.d * (E.a - E.d) ^ 4) := by
  have ha : E.a ≠ 0 := hE.isUnit_a.ne_zero
  have hd : E.d ≠ 0 := hE.isUnit_d.ne_zero
  have hsub : E.a - E.d ≠ 0 := hE.isUnit_sub.ne_zero
  rw [WeierstrassCurve.j, Units.inv_mul_eq_iff_eq_mul, WeierstrassCurve.coe_Δ',
    TauCeti.Montgomery.model_Δ, TauCeti.Montgomery.model_c₄, E.montgomeryA_eq_div,
    E.montgomeryB_eq_div]
  field_simp [ha, hd, hsub]; ring

/-- Transposing $(a, d) \mapsto (d, a)$ preserves the $j$-invariant of the associated Montgomery
model. -/
theorem j_toMontgomeryModel_swap : E.swap.toMontgomeryModel.j = E.toMontgomeryModel.j := by
  rw [j_toMontgomeryModel, j_toMontgomeryModel, swap_a, swap_d,
    show (E.d - E.a) ^ 4 = (E.a - E.d) ^ 4 by ring,
    show E.d ^ 2 + 14 * E.d * E.a + E.a ^ 2 = E.a ^ 2 + 14 * E.a * E.d + E.d ^ 2 by ring,
    mul_comm E.d E.a]

/-- Simultaneous nonzero scaling $(a, d) \mapsto (c a, c d)$ preserves ellipticity over a field. -/
theorem isElliptic_scale {c : K} (hc : c ≠ 0) :
    (⟨c * E.a, c * E.d⟩ : TwistedEdwardsCurve K).IsElliptic := by
  rw [isElliptic_iff_ne_zero] at hE ⊢
  exact ⟨hE.1, mul_ne_zero hc hE.2.1, mul_ne_zero hc hE.2.2.1,
    fun h ↦ hE.2.2.2 (mul_left_cancel₀ hc h)⟩

/-- Simultaneous nonzero scaling $(a, d) \mapsto (c a, c d)$ preserves the $j$-invariant of the
associated Montgomery model. -/
theorem j_toMontgomeryModel_scale {c : K} (hc : c ≠ 0) :
    let hEc : (⟨c * E.a, c * E.d⟩ : TwistedEdwardsCurve K).IsElliptic := E.isElliptic_scale hc
    (@toMontgomeryModel K _ ⟨c * E.a, c * E.d⟩ hEc).j = E.toMontgomeryModel.j := by
  intro hEc
  rw [@j_toMontgomeryModel K _ ⟨c * E.a, c * E.d⟩ hEc, E.j_toMontgomeryModel]
  have ha : E.a ≠ 0 := hE.isUnit_a.ne_zero
  have hd : E.d ≠ 0 := hE.isUnit_d.ne_zero
  have hsub : E.a - E.d ≠ 0 := hE.isUnit_sub.ne_zero
  have hcsub : c * E.a - c * E.d ≠ 0 := by rw [← mul_sub]; exact mul_ne_zero hc hsub
  field_simp [hc, ha, hd, hsub, hcsub]

end MontgomeryField

section EllipticWitnesses

/-- The Edwards curve $E_{1, 4}$ over $\mathbb{Q}$ is elliptic. -/
instance instIsEllipticEdwardsFour : (edwardsCurve (4 : ℚ)).IsElliptic := by
  rw [isElliptic_iff_ne_zero]; norm_num

/-- Degenerate Edwards curve $E_{1, 1}$ over $\mathbb{Q}$ fails ellipticity because $a = d = 1$. -/
theorem not_isElliptic_edwardsOne : ¬ (edwardsCurve (1 : ℚ)).IsElliptic := by
  rw [isElliptic_iff_ne_zero]; simp

/-- Non-vacuity and non-tautology witnesses for `TwistedEdwardsCurve.IsElliptic` over `ℚ`. -/
theorem exists_isElliptic_and_exists_not_isElliptic_rat :
    (∃ E : TwistedEdwardsCurve ℚ, E.IsElliptic) ∧
      (∃ E : TwistedEdwardsCurve ℚ, ¬ E.IsElliptic) :=
  ⟨⟨edwardsCurve 4, inferInstance⟩, ⟨edwardsCurve 1, not_isElliptic_edwardsOne⟩⟩

end EllipticWitnesses

end TwistedEdwardsCurve

end
