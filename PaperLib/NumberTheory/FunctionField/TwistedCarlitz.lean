module

public import PaperLib.NumberTheory.FunctionField.CarlitzKummer
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Twisted Carlitz Modules and Mod-$N$ Galois Representations

Over a finite field $F$ of cardinality $q = \lvert F \rvert \ge 2$, let $A = F[T]$ and
$K = F(T)$ with algebraic closure $\overline{K}$. For $c \in K^\times$, the **twisted Carlitz
module** $\rho^c$ is the rank-$1$ Drinfeld $A$-module given by $\rho^c_T(x) = T x + c x^q$.
Following Hayes (1974), Rosen (2002, Ch. 12), and Gekeler (2016), we prove unconditionally under
standard Lean axioms:

1. **Twisted operators, action polynomials, and torsion**: `Carlitz.twistedGenEnd`,
   `Carlitz.twistedHom`, `Carlitz.twistedPoly` (composition, derivative, separability), the module
   tag `Carlitz.Twisted`, and torsion submodules `Carlitz.twistedTorsionSubmodule` /
   `Carlitz.twistedTorsion`.
2. **Geometric conjugation and Kummer invariance**: multiplication by
   $\alpha \in \overline{K}^\times$ with $c \alpha^{q - 1} = 1$ conjugates the Carlitz module to
   $\rho^c$ (`Carlitz.twistedHom_mul_eq_mul_carlitzHom`, `Carlitz.exists_twisted_conjugator`);
   scaling $c$ by $(K^\times)^{q - 1}$ preserves `Carlitz.twistedTorsionSubfield` and the image of
   `Carlitz.twistedGalToUnitsQuot`; every $c \in K^\times$ has a $(q - 1)$-power-free polynomial
   representative (`Carlitz.exists_poly_rep_kummerEquiv`).

## References

* D. R. Hayes, *Explicit class field theory for rational function fields*, Trans. Amer. Math. Soc.
  189 (1974), 77--91.
* M. Rosen, *Number Theory in Function Fields*, GTM 210, Springer, 2002, Chapter 12.
* E.-U. Gekeler, *On the arithmetic of Carlitz cyclotomic extensions*, J. Number Theory 163 (2016),
  40--61.
-/

public section

open Polynomial

namespace Carlitz

/-! ### 1. Twisted Carlitz Operators, Action Polynomials, and Conjugation -/

section TwistedOperator

variable {F : Type*} [Field F] [Finite F]

variable (F) in
/-- The twisted Carlitz generator $\rho^c_T(x) = T \cdot x + c \cdot x^{\lvert F \rvert}$
as an $F$-linear endomorphism of a commutative $F(T)$-algebra $B$. -/
noncomputable def twistedGenEnd (c : RatFunc F) (B : Type*) [CommRing B] [Algebra F B]
    [Algebra (RatFunc F) B] : Module.End F B where
  toFun x := algebraMap (RatFunc F) B RatFunc.X * x + algebraMap (RatFunc F) B c * x ^ Nat.card F
  map_add' x y := by
    let _ := Fintype.ofFinite F
    have hpow : (x + y) ^ Nat.card F = x ^ Nat.card F + y ^ Nat.card F := by
      simpa only [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
        map_add (FiniteField.frobeniusAlgHom F B) x y
    rw [mul_add, hpow, mul_add]; ring
  map_smul' r x := by
    let _ := Fintype.ofFinite F
    have hpow : (r • x) ^ Nat.card F = r • x ^ Nat.card F := by
      simpa only [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
        map_smul (FiniteField.frobeniusAlgHom F B) r x
    simp only [RingHom.id_apply, smul_add, Algebra.mul_smul_comm, hpow]

variable (F) in
/-- Explicit definitional unfolding of `Carlitz.twistedGenEnd`. -/
theorem twistedGenEnd_def (c : RatFunc F) (B : Type*) [CommRing B] [Algebra F B]
    [Algebra (RatFunc F) B] :
    (twistedGenEnd F c B : B → B) =
      fun x ↦ algebraMap (RatFunc F) B RatFunc.X * x +
        algebraMap (RatFunc F) B c * x ^ Nat.card F := by
  unfold twistedGenEnd; rfl

/-- Pointwise evaluation of `Carlitz.twistedGenEnd`. -/
@[simp, grind =] theorem twistedGenEnd_apply {B : Type*} [CommRing B] [Algebra F B]
    [Algebra (RatFunc F) B] (c : RatFunc F) (x : B) :
    twistedGenEnd F c B x =
      algebraMap (RatFunc F) B RatFunc.X * x + algebraMap (RatFunc F) B c * x ^ Nat.card F := by
  rw [twistedGenEnd_def]

variable (F) in
/-- The twisted Carlitz action $\rho^c_B : F[T] \to_{\mathrm{Alg}_F} \mathrm{End}_F(B)$,
sending $T$ to `Carlitz.twistedGenEnd F c B`. -/
noncomputable def twistedHom (c : RatFunc F) (B : Type*) [CommRing B] [Algebra F B]
    [Algebra (RatFunc F) B] : F[X] →ₐ[F] Module.End F B :=
  aeval (twistedGenEnd F c B)

variable (F) in
/-- Explicit definitional unfolding of `Carlitz.twistedHom`. -/
theorem twistedHom_def (c : RatFunc F) (B : Type*) [CommRing B] [Algebra F B]
    [Algebra (RatFunc F) B] :
    twistedHom F c B = aeval (twistedGenEnd F c B) := by
  unfold twistedHom; rfl

/-- `Carlitz.twistedHom` sends `C r` to scalar multiplication by `r`. -/
@[simp, grind =] theorem twistedHom_C {B : Type*} [CommRing B] [Algebra F B]
    [Algebra (RatFunc F) B] (c : RatFunc F) (r : F) :
    twistedHom F c B (C r) = algebraMap F (Module.End F B) r := by
  rw [twistedHom_def, aeval_C]

/-- `Carlitz.twistedHom` sends `X` to `Carlitz.twistedGenEnd`. -/
@[simp, grind =] theorem twistedHom_X {B : Type*} [CommRing B] [Algebra F B]
    [Algebra (RatFunc F) B] (c : RatFunc F) :
    twistedHom F c B X = twistedGenEnd F c B := by
  rw [twistedHom_def, aeval_X]

variable (F) in
/-- The $F$-linear twisted Carlitz $a$-torsion submodule $\ker(\rho^c_B(a)) \subseteq B$. -/
noncomputable def twistedTorsionSubmodule (c : RatFunc F) (B : Type*) [CommRing B] [Algebra F B]
    [Algebra (RatFunc F) B] (a : F[X]) : Submodule F B :=
  LinearMap.ker (twistedHom F c B a)

variable (F) in
/-- Explicit definitional unfolding of `Carlitz.twistedTorsionSubmodule`. -/
theorem twistedTorsionSubmodule_def (c : RatFunc F) (B : Type*) [CommRing B] [Algebra F B]
    [Algebra (RatFunc F) B] (a : F[X]) :
    twistedTorsionSubmodule F c B a = LinearMap.ker (twistedHom F c B a) := by
  unfold twistedTorsionSubmodule; rfl

/-- Membership characterization of `Carlitz.twistedTorsionSubmodule`. -/
@[simp, grind =] theorem mem_twistedTorsionSubmodule_iff {B : Type*} [CommRing B] [Algebra F B]
    [Algebra (RatFunc F) B] {c : RatFunc F} {a : F[X]} {x : B} :
    x ∈ twistedTorsionSubmodule F c B a ↔ twistedHom F c B a x = 0 := by
  rw [twistedTorsionSubmodule_def, LinearMap.mem_ker]

end TwistedOperator

section TwistedNaturality

variable {F B₁ B₂ : Type*} [Field F] [Finite F] [CommRing B₁] [CommRing B₂]
  [Algebra F B₁] [Algebra (RatFunc F) B₁] [IsScalarTower F (RatFunc F) B₁]
  [Algebra F B₂] [Algebra (RatFunc F) B₂] [IsScalarTower F (RatFunc F) B₂]

/-- Every $F(T)$-algebra homomorphism intertwines the twisted Carlitz operators. -/
theorem algHom_twistedHom (φ : B₁ →ₐ[RatFunc F] B₂) (c : RatFunc F) (a : F[X]) (x : B₁) :
    φ (twistedHom F c B₁ a x) = twistedHom F c B₂ a (φ x) := by
  induction a using Polynomial.induction_on generalizing x with
  | C r =>
    simp only [twistedHom_C, Module.algebraMap_end_apply]
    rw [← IsScalarTower.algebraMap_smul (RatFunc F) r x, AlgHom.map_smul_of_tower,
      IsScalarTower.algebraMap_smul]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n r ih =>
    have hmul : C r * X ^ (n + 1) = (C r * X ^ n) * X := by rw [pow_succ, mul_assoc]
    rw [hmul, map_mul (twistedHom F c B₁) (C r * X ^ n) X,
      map_mul (twistedHom F c B₂) (C r * X ^ n) X]
    change φ (twistedHom F c B₁ (C r * X ^ n) (twistedHom F c B₁ X x)) =
      twistedHom F c B₂ (C r * X ^ n) (twistedHom F c B₂ X (φ x))
    rw [ih, twistedHom_X, twistedHom_X, twistedGenEnd_apply, twistedGenEnd_apply,
      map_add φ, map_mul φ, map_mul φ, map_pow φ, AlgHom.commutes, AlgHom.commutes]

end TwistedNaturality

section TwistedPoly

variable {F : Type*} [Field F] [Finite F]

variable (F) in
/-- The twisted Carlitz action polynomial $\rho^c_a(X) \in F(T)[X]$. -/
noncomputable def twistedPoly (c : RatFunc F) (a : F[X]) : Polynomial (RatFunc F) :=
  twistedHom F c (Polynomial (RatFunc F)) a X

variable (F) in
/-- Explicit definitional unfolding of `Carlitz.twistedPoly`. -/
theorem twistedPoly_def (c : RatFunc F) (a : F[X]) :
    twistedPoly F c a = twistedHom F c (Polynomial (RatFunc F)) a X := by
  unfold twistedPoly; rfl

/-- The twisted Carlitz polynomial at $0$ is $0$. -/
@[simp] theorem twistedPoly_zero (c : RatFunc F) : twistedPoly F c 0 = 0 := by
  rw [twistedPoly_def, map_zero, LinearMap.zero_apply]

/-- The twisted Carlitz polynomial at $1$ is $X$. -/
@[simp] theorem twistedPoly_one (c : RatFunc F) : twistedPoly F c 1 = X := by
  rw [twistedPoly_def, map_one]; rfl

/-- The twisted Carlitz polynomial at `C r` is `C (algebraMap F (RatFunc F) r) * X`. -/
@[simp] theorem twistedPoly_C (c : RatFunc F) (r : F) :
    twistedPoly F c (C r) = C (algebraMap F (RatFunc F) r) * X := by
  rw [twistedPoly_def, twistedHom_C, Module.algebraMap_end_apply,
    ← IsScalarTower.algebraMap_smul (RatFunc F) r (X : Polynomial (RatFunc F)), smul_eq_C_mul]

/-- The twisted Carlitz polynomial at $T$ is $T X + c X^q$. -/
@[simp] theorem twistedPoly_X (c : RatFunc F) :
    twistedPoly F c X = C RatFunc.X * X + C c * X ^ Nat.card F := by
  rw [twistedPoly_def, twistedHom_X, twistedGenEnd_apply, Polynomial.algebraMap_eq]

/-- Universal evaluation of `Carlitz.twistedPoly` in any commutative $F(T)$-algebra $B$. -/
@[simp] theorem aeval_twistedPoly {B : Type*} [CommRing B] [Algebra F B]
    [Algebra (RatFunc F) B] [IsScalarTower F (RatFunc F) B]
    (c : RatFunc F) (a : F[X]) (b : B) :
    aeval b (twistedPoly F c a) = twistedHom F c B a b := by
  have h := algHom_twistedHom (F := F) (aeval b : Polynomial (RatFunc F) →ₐ[RatFunc F] B) c a X
  rwa [← twistedPoly_def, aeval_X] at h

/-- Additivity of $a \mapsto \rho^c_a(X)$. -/
theorem twistedPoly_add (c : RatFunc F) (a b : F[X]) :
    twistedPoly F c (a + b) = twistedPoly F c a + twistedPoly F c b := by
  rw [twistedPoly_def, map_add, LinearMap.add_apply, ← twistedPoly_def, ← twistedPoly_def]

/-- Symbolic composition: $\rho^c_a(\rho^c_b(X)) = \rho^c_{ab}(X)$. -/
theorem twistedPoly_comp (c : RatFunc F) (a b : F[X]) :
    (twistedPoly F c a).comp (twistedPoly F c b) = twistedPoly F c (a * b) := by
  rw [comp_eq_aeval, aeval_twistedPoly, twistedPoly_def, twistedPoly_def, map_mul]; rfl

private theorem natCard_cast_eq_zero_ratFunc : ((Nat.card F : ℕ) : RatFunc F) = 0 := by
  have hF : ((Nat.card F : ℕ) : F) = 0 := by
    let _ := Fintype.ofFinite F
    obtain ⟨n, _, hcard⟩ := FiniteField.card F (ringChar F)
    rw [Nat.card_eq_fintype_card, hcard, Nat.cast_pow, CharP.cast_eq_zero F (ringChar F),
      zero_pow n.ne_zero]
  simpa using congrArg (algebraMap F (RatFunc F)) hF

/-- Formal derivative of `Carlitz.twistedPoly`: $(\rho^c_a)'(X) = a \in F(T)[X]$. -/
theorem derivative_twistedPoly (c : RatFunc F) (a : F[X]) :
    derivative (twistedPoly F c a) = C (algebraMap F[X] (RatFunc F) a) := by
  induction a using Polynomial.induction_on with
  | C r =>
    rw [twistedPoly_C, derivative_C_mul, derivative_X, mul_one,
      IsScalarTower.algebraMap_apply F F[X] (RatFunc F) r, Polynomial.algebraMap_eq]
  | add p q hp hq => rw [twistedPoly_add, derivative_add, hp, hq, map_add, map_add]
  | monomial n r ih =>
    have hmul : C r * X ^ (n + 1) = (C r * X ^ n) * X := by rw [pow_succ, mul_assoc]
    rw [hmul, ← twistedPoly_comp, derivative_comp, ih, C_comp, twistedPoly_X, derivative_add,
      derivative_C_mul, derivative_X, mul_one, derivative_C_mul, derivative_X_pow,
      natCard_cast_eq_zero_ratFunc, map_zero, zero_mul, mul_zero, add_zero,
      ← RatFunc.algebraMap_X, ← C_mul, ← map_mul, mul_comm X]

/-- For nonzero $a \in F[T]$, `Carlitz.twistedPoly F c a` is nonzero. -/
theorem twistedPoly_ne_zero (c : RatFunc F) {a : F[X]} (ha : a ≠ 0) :
    twistedPoly F c a ≠ 0 := fun h0 ↦ by
  have hd := derivative_twistedPoly (F := F) c a
  rw [h0, derivative_zero] at hd
  exact ha (IsFractionRing.injective F[X] (RatFunc F)
    ((C_eq_zero.mp hd.symm).trans (map_zero _).symm))

/-- For nonzero $a \in F[T]$, `Carlitz.twistedPoly F c a` is separable over $F(T)$. -/
theorem separable_twistedPoly (c : RatFunc F) {a : F[X]} (ha : a ≠ 0) :
    (twistedPoly F c a).Separable := by
  rw [Polynomial.Separable, derivative_twistedPoly]
  have ha0 : algebraMap F[X] (RatFunc F) a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr ha
  exact ⟨0, C (algebraMap F[X] (RatFunc F) a)⁻¹, by
    rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ ha0, map_one]⟩

end TwistedPoly

section TwistedTypeTag

/-- Type wrapper equipping an $F(T)$-algebra $B$ with the twisted Carlitz $F[T]$-module structure
associated to $c \in F(T)$. -/
structure Twisted (F : Type*) [Field F] (c : RatFunc F) (B : Type*) where
  /-- Construct a `Carlitz.Twisted` element from its underlying element of $B$. -/
  toTwisted ::
  /-- Extract the underlying element of $B$. -/
  ofTwisted : B

/-- Underlying equivalence `Carlitz.Twisted F c B ≃ B`. -/
@[expose] def Twisted.equiv (F : Type*) [Field F] (c : RatFunc F) (B : Type*) :
    Twisted F c B ≃ B :=
  ⟨Twisted.ofTwisted, Twisted.toTwisted, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩

variable {F : Type*} [Field F] {c : RatFunc F} {B : Type*}

/-- Round-trip unpacking of `Carlitz.Twisted.toTwisted`. -/
@[simp] theorem Twisted.ofTwisted_toTwisted (x : B) :
    (Twisted.toTwisted x : Twisted F c B).ofTwisted = x := rfl

/-- Round-trip packing of `Carlitz.Twisted.ofTwisted`. -/
@[simp] theorem Twisted.toTwisted_ofTwisted (x : Twisted F c B) :
    Twisted.toTwisted x.ofTwisted = x := by cases x; rfl

/-- Extensionality for `Carlitz.Twisted`. -/
@[ext] theorem Twisted.ext {x y : Twisted F c B} (h : x.ofTwisted = y.ofTwisted) : x = y := by
  cases x; cases y; cases h; rfl

instance Twisted.instAddCommGroup [AddCommGroup B] : AddCommGroup (Twisted F c B) :=
  (Twisted.equiv F c B).addCommGroup

/-- Zero in `Carlitz.Twisted` unwraps to `0`. -/
@[simp] theorem Twisted.ofTwisted_zero [AddCommGroup B] : (0 : Twisted F c B).ofTwisted = 0 := rfl

/-- Addition in `Carlitz.Twisted` unwraps to addition in `B`. -/
@[simp] theorem Twisted.ofTwisted_add [AddCommGroup B] (x y : Twisted F c B) :
    (x + y).ofTwisted = x.ofTwisted + y.ofTwisted := rfl

instance Twisted.instModuleBase [AddCommGroup B] [Module F B] :
    Module F (Twisted F c B) :=
  (Twisted.equiv F c B).addEquiv.module F

section TwistedPolyModule

variable [Finite F] [CommRing B] [Algebra F B] [Algebra (RatFunc F) B]

noncomputable instance Twisted.instSMulPoly : SMul F[X] (Twisted F c B) where
  smul a x := Twisted.toTwisted (twistedHom F c B a x.ofTwisted)

/-- Unwrapping the twisted $F[T]$-action on `Carlitz.Twisted`. -/
@[simp] theorem Twisted.ofTwisted_smul (a : F[X]) (x : Twisted F c B) :
    (a • x).ofTwisted = twistedHom F c B a x.ofTwisted := rfl

noncomputable instance Twisted.instModulePoly : Module F[X] (Twisted F c B) where
  one_smul x := Twisted.ext (by rw [Twisted.ofTwisted_smul, map_one]; rfl)
  mul_smul a b x := Twisted.ext (by
    rw [Twisted.ofTwisted_smul, Twisted.ofTwisted_smul, Twisted.ofTwisted_smul, map_mul]; rfl)
  smul_zero a := Twisted.ext (by
    rw [Twisted.ofTwisted_smul, Twisted.ofTwisted_zero, map_zero])
  smul_add a x y := Twisted.ext (by
    rw [Twisted.ofTwisted_smul, Twisted.ofTwisted_add, map_add, Twisted.ofTwisted_add,
      Twisted.ofTwisted_smul, Twisted.ofTwisted_smul])
  add_smul a b x := Twisted.ext (by
    rw [Twisted.ofTwisted_smul, map_add, LinearMap.add_apply, Twisted.ofTwisted_add,
      Twisted.ofTwisted_smul, Twisted.ofTwisted_smul])
  zero_smul x := Twisted.ext (by
    rw [Twisted.ofTwisted_smul, map_zero, LinearMap.zero_apply, Twisted.ofTwisted_zero])

instance Twisted.instIsScalarTower : IsScalarTower F F[X] (Twisted F c B) where
  smul_assoc r a x := Twisted.ext <| by
    change twistedHom F c B (r • a) x.ofTwisted = r • twistedHom F c B a x.ofTwisted
    rw [map_smul, LinearMap.smul_apply]

variable (F c B) in
/-- The $F[T]$-module of $a$-torsion elements of the twisted Carlitz module $\rho^c$ over $B$. -/
noncomputable abbrev twistedTorsion (a : F[X]) : Submodule F[X] (Twisted F c B) :=
  Submodule.torsionBy F[X] (Twisted F c B) a

/-- Membership characterization of `Carlitz.twistedTorsion`. -/
@[grind =] theorem mem_twistedTorsion_iff {a : F[X]} {x : Twisted F c B} :
    x ∈ twistedTorsion F c B a ↔ twistedHom F c B a x.ofTwisted = 0 := by
  rw [Submodule.mem_torsionBy_iff]
  exact ⟨fun h ↦ by simpa using congrArg Twisted.ofTwisted h, fun h ↦ Twisted.ext h⟩

end TwistedPolyModule

end TwistedTypeTag

section Conjugation

variable {F B : Type*} [Field F] [Finite F] [CommRing B] [Algebra F B]
  [Algebra (RatFunc F) B]

private theorem twistedHom_mul_eq_mul_of_gen {c₁ c₂ : RatFunc F} {β : B}
    (hβ : algebraMap (RatFunc F) B c₁ * β ^ (Nat.card F - 1) = algebraMap (RatFunc F) B c₂)
    (a : F[X]) (x : B) :
    twistedHom F c₁ B a (β * x) = β * twistedHom F c₂ B a x := by
  have hq_eq : (Nat.card F - 1) + 1 = Nat.card F := Nat.sub_add_cancel Finite.card_pos
  have hX : ∀ y : B, twistedHom F c₁ B X (β * y) = β * twistedHom F c₂ B X y := fun y ↦ by
    rw [twistedHom_X, twistedHom_X, twistedGenEnd_apply, twistedGenEnd_apply,
      mul_pow, ← hq_eq, pow_succ]
    calc algebraMap (RatFunc F) B RatFunc.X * (β * y) +
          algebraMap (RatFunc F) B c₁ * (β ^ (Nat.card F - 1) * β * y ^ (Nat.card F - 1 + 1))
        = β * (algebraMap (RatFunc F) B RatFunc.X * y) +
            (algebraMap (RatFunc F) B c₁ * β ^ (Nat.card F - 1)) *
              (β * y ^ (Nat.card F - 1 + 1)) := by ring
      _ = β * (algebraMap (RatFunc F) B RatFunc.X * y +
            algebraMap (RatFunc F) B c₂ * y ^ (Nat.card F - 1 + 1)) := by rw [hβ]; ring
  induction a using Polynomial.induction_on generalizing x with
  | C r => simp only [twistedHom_C, Module.algebraMap_end_apply, Algebra.mul_smul_comm]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, mul_add]
  | monomial n r ih =>
    have hmul : C r * X ^ (n + 1) = (C r * X ^ n) * X := by rw [pow_succ, mul_assoc]
    rw [hmul, map_mul (twistedHom F c₁ B) (C r * X ^ n) X,
      map_mul (twistedHom F c₂ B) (C r * X ^ n) X]
    change twistedHom F c₁ B (C r * X ^ n) (twistedHom F c₁ B X (β * x)) =
      β * twistedHom F c₂ B (C r * X ^ n) (twistedHom F c₂ B X x)
    rw [hX, ih]

private theorem twistedHom_one_eq_carlitzHom [Algebra F[X] B]
    [IsScalarTower F[X] (RatFunc F) B] (a : F[X]) (x : B) :
    twistedHom F 1 B a x = carlitzHom F B a x := by
  induction a using Polynomial.induction_on generalizing x with
  | C r => simp only [twistedHom_C, carlitzHom_C]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n r ih =>
    have hmul : C r * X ^ (n + 1) = (C r * X ^ n) * X := by rw [pow_succ, mul_assoc]
    rw [hmul, map_mul (twistedHom F 1 B) (C r * X ^ n) X,
      map_mul (carlitzHom F B) (C r * X ^ n) X]
    change twistedHom F 1 B (C r * X ^ n) (twistedHom F 1 B X x) =
      carlitzHom F B (C r * X ^ n) (carlitzHom F B X x)
    rw [ih, twistedHom_X, twistedGenEnd_apply, carlitzHom_X_apply, map_one, one_mul,
      ← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply F[X] (RatFunc F) B X]

/-- **Geometric conjugation between untwisted and twisted Carlitz modules**: if $\alpha \in B$
satisfies $c \alpha^{q - 1} = 1$, then multiplication by $\alpha$ conjugates the Carlitz operator
to the twisted Carlitz operator $\rho^c$. -/
theorem twistedHom_mul_eq_mul_carlitzHom [Algebra F[X] B]
    [IsScalarTower F[X] (RatFunc F) B] {c : RatFunc F} {α : B}
    (hα : algebraMap (RatFunc F) B c * α ^ (Nat.card F - 1) = 1) (a : F[X]) (x : B) :
    twistedHom F c B a (α * x) = α * carlitzHom F B a x := by
  rw [← twistedHom_one_eq_carlitzHom]
  exact twistedHom_mul_eq_mul_of_gen (by simpa [map_one] using hα) a x

/-- **Kummer-equivalence conjugation**: if $c_1 = c_2 h^{q - 1}$ for $h \in F(T)^\times$, then
multiplication by $h^{-1}$ conjugates $\rho^{c_2}$ to $\rho^{c_1}$ over every $F(T)$-algebra $B$. -/
theorem twistedHom_mul_eq_mul_twistedHom {c₁ c₂ : RatFunc F} {h : (RatFunc F)ˣ}
    (hc : c₁ = c₂ * (h : RatFunc F) ^ (Nat.card F - 1)) (a : F[X]) (x : B) :
    twistedHom F c₁ B a (algebraMap (RatFunc F) B ((h⁻¹ : (RatFunc F)ˣ) : RatFunc F) * x) =
      algebraMap (RatFunc F) B ((h⁻¹ : (RatFunc F)ˣ) : RatFunc F) * twistedHom F c₂ B a x := by
  refine twistedHom_mul_eq_mul_of_gen ?_ a x
  rw [hc, map_mul, map_pow, mul_assoc, ← mul_pow, ← map_mul, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, map_one, one_pow, mul_one]

end Conjugation

/-! ### 2. Twisted Torsion Subfields and Mod-$N$ Galois Representations -/

section TwistedSubfieldAndRep

variable {F : Type*} [Field F]

private theorem isScalarTower_F_ratFunc_intermediateField
    (E : IntermediateField (RatFunc F) (AlgebraicClosure (RatFunc F))) :
    IsScalarTower F (RatFunc F) E :=
  IsScalarTower.of_algebraMap_smul fun r x ↦
    Subtype.ext (IsScalarTower.algebraMap_smul (RatFunc F) r x.1)

private theorem isScalarTower_poly_ratFunc_algClosure :
    IsScalarTower F[X] (RatFunc F) (AlgebraicClosure (RatFunc F)) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private theorem isScalarTower_F_poly_algClosure :
    IsScalarTower F F[X] (AlgebraicClosure (RatFunc F)) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private theorem isScalarTower_F_ratFunc_algClosure :
    IsScalarTower F (RatFunc F) (AlgebraicClosure (RatFunc F)) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private theorem algEquiv_eq_one_of_adjoin {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    {S : Set Kbar} {E : IntermediateField K Kbar} (hE : E = IntermediateField.adjoin K S)
    {σ : E ≃ₐ[K] E}
    (hfix : ∀ z (hz : z ∈ S), (σ ⟨z, hE ▸ IntermediateField.subset_adjoin K S hz⟩ : Kbar) = z) :
    σ = 1 := by
  ext x
  have hind : ∀ y (hy : y ∈ IntermediateField.adjoin K S), (σ ⟨y, hE ▸ hy⟩ : Kbar) = y := by
    intro y hy
    induction hy using IntermediateField.adjoin_induction with
    | mem z hz => exact hfix z hz
    | algebraMap r =>
      change (σ (algebraMap K E r) : Kbar) = algebraMap K Kbar r; rw [σ.commutes]; rfl
    | add u v hu hv ihu ihv =>
      change (σ (⟨u, hE ▸ hu⟩ + ⟨v, hE ▸ hv⟩) : Kbar) = u + v
      rw [map_add]; exact congrArg₂ (· + ·) ihu ihv
    | mul u v hu hv ihu ihv =>
      change (σ (⟨u, hE ▸ hu⟩ * ⟨v, hE ▸ hv⟩) : Kbar) = u * v
      rw [map_mul]; exact congrArg₂ (· * ·) ihu ihv
    | inv u hu ihu =>
      change (σ (⟨u, hE ▸ hu⟩⁻¹) : Kbar) = u⁻¹
      rw [map_inv₀]; exact congrArg Inv.inv ihu
  exact hind x.1 (hE ▸ x.2)

variable [Finite F]

/-- For every nonzero $c \in F(T)$, there exists $\alpha \in \overline{F(T)}^\times$ satisfying
$c \alpha^{\lvert F \rvert - 1} = 1$, conjugating the Carlitz module to $\rho^c$. -/
theorem exists_twisted_conjugator {c : RatFunc F} (hc : c ≠ 0) :
    ∃ α : AlgebraicClosure (RatFunc F),
      α ≠ 0 ∧
        algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) c * α ^ (Nat.card F - 1) = 1 := by
  let Kbar := AlgebraicClosure (RatFunc F)
  have hq1 : 1 ≤ Nat.card F - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have hc' : algebraMap (RatFunc F) Kbar c ≠ 0 :=
    (map_ne_zero_iff (algebraMap (RatFunc F) Kbar) (RingHom.injective _)).mpr hc
  let f : Kbar[X] := X ^ (Nat.card F - 1) - C (algebraMap (RatFunc F) Kbar c)⁻¹
  have hdeg : f.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Polynomial.monic_X_pow_sub_C _ (by omega)).ne_zero,
      Polynomial.natDegree_X_pow_sub_C]
    exact_mod_cast (by omega : Nat.card F - 1 ≠ 0)
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root f hdeg
  have hα_pow : α ^ (Nat.card F - 1) = (algebraMap (RatFunc F) Kbar c)⁻¹ := by
    rwa [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hα_root
  have hα0 : α ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow (by omega)] at hα_pow; exact inv_ne_zero hc' hα_pow.symm
  exact ⟨α, hα0, by rw [hα_pow, mul_inv_cancel₀ hc']⟩

variable (F) in
/-- The $N$-torsion field $K(\rho^c[N]) \subseteq \overline{F(T)}$ of the twisted Carlitz module
$\rho^c$, generated over $F(T)$ by all roots of $\rho^c_N(X)$ in `AlgebraicClosure (RatFunc F)`. -/
noncomputable def twistedTorsionSubfield (c : RatFunc F) (N : F[X]) :
    IntermediateField (RatFunc F) (AlgebraicClosure (RatFunc F)) :=
  IntermediateField.adjoin (RatFunc F)
    ((twistedPoly F c N).rootSet (AlgebraicClosure (RatFunc F)))

variable (F) in
/-- Explicit definitional unfolding of `Carlitz.twistedTorsionSubfield`. -/
theorem twistedTorsionSubfield_def (c : RatFunc F) (N : F[X]) :
    twistedTorsionSubfield F c N =
      IntermediateField.adjoin (RatFunc F)
        ((twistedPoly F c N).rootSet (AlgebraicClosure (RatFunc F))) := by
  unfold twistedTorsionSubfield; rfl

/-- For every $N \in F[T]$, `Carlitz.twistedTorsionSubfield F c N` is a splitting field of
$\rho^c_N$ over $F(T)$. -/
theorem twistedTorsionSubfield_isSplittingField (c : RatFunc F) (N : F[X]) :
    (twistedPoly F c N).IsSplittingField (RatFunc F) (twistedTorsionSubfield F c N) := by
  rw [twistedTorsionSubfield_def]
  exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

/-- For every $N \in F[T]$, `Carlitz.twistedTorsionSubfield F c N` is finite-dimensional over
$F(T)$. -/
theorem twistedTorsionSubfield_finiteDimensional (c : RatFunc F) (N : F[X]) :
    FiniteDimensional (RatFunc F) (twistedTorsionSubfield F c N) := by
  have := twistedTorsionSubfield_isSplittingField (F := F) c N
  exact Polynomial.IsSplittingField.finiteDimensional _ (twistedPoly F c N)

/-- For nonzero $N \in F[T]$, `Carlitz.twistedTorsionSubfield F c N` is Galois over $F(T)$. -/
theorem twistedTorsionSubfield_isGalois (c : RatFunc F) {N : F[X]} (hN : N ≠ 0) :
    IsGalois (RatFunc F) (twistedTorsionSubfield F c N) := by
  have := twistedTorsionSubfield_isSplittingField (F := F) c N
  have : Normal (RatFunc F) (twistedTorsionSubfield F c N) :=
    Normal.of_isSplittingField (twistedPoly F c N)
  have : Algebra.IsSeparable (RatFunc F) (twistedTorsionSubfield F c N) := by
    rw [twistedTorsionSubfield_def, IntermediateField.isSeparable_adjoin_iff_isSeparable]
    exact fun x hx ↦
      (separable_twistedPoly (F := F) c hN).of_dvd (minpoly.dvd (RatFunc F) x (mem_rootSet.mp hx).2)
  exact ⟨⟩

/-- Scaling the twist parameter $c$ by a $(q - 1)$-th power in $F(T)^\times$ does not change the
$N$-torsion field $K(\rho^c[N])$. -/
theorem twistedTorsionSubfield_eq_of_kummerEquiv {c₁ c₂ : RatFunc F} {h : (RatFunc F)ˣ}
    (hc : c₁ = c₂ * (h : RatFunc F) ^ (Nat.card F - 1)) {N : F[X]} (hN : N ≠ 0) :
    twistedTorsionSubfield F c₁ N = twistedTorsionSubfield F c₂ N := by
  have := isScalarTower_F_ratFunc_algClosure (F := F)
  let Kbar := AlgebraicClosure (RatFunc F)
  have hle : ∀ {d₁ d₂ : RatFunc F} (u : (RatFunc F)ˣ),
      d₁ = d₂ * (u : RatFunc F) ^ (Nat.card F - 1) →
      twistedTorsionSubfield F d₁ N ≤ twistedTorsionSubfield F d₂ N := by
    intro d₁ d₂ u hu
    rw [twistedTorsionSubfield_def, IntermediateField.adjoin_le_iff]
    intro x hx
    have hroot : twistedHom F d₁ Kbar N x = 0 := by
      simpa [aeval_twistedPoly] using (mem_rootSet.mp hx).2
    let y : Kbar := algebraMap (RatFunc F) Kbar (u : RatFunc F) * x
    have hx_eq : x = algebraMap (RatFunc F) Kbar ((u⁻¹ : (RatFunc F)ˣ) : RatFunc F) * y := by
      dsimp only [y]
      rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]
    have hy_root : twistedHom F d₂ Kbar N y = 0 := by
      have hconj := twistedHom_mul_eq_mul_twistedHom (F := F) (B := Kbar) hu N y
      rw [← hx_eq, hroot] at hconj
      exact (mul_eq_zero.mp hconj.symm).resolve_left
        ((map_ne_zero_iff (algebraMap (RatFunc F) Kbar) (RingHom.injective _)).mpr u⁻¹.ne_zero)
    rw [hx_eq]
    refine mul_mem (IntermediateField.algebraMap_mem _ _) ?_
    rw [twistedTorsionSubfield_def]
    apply IntermediateField.subset_adjoin
    rw [mem_rootSet_of_ne (twistedPoly_ne_zero (F := F) d₂ hN), aeval_twistedPoly]
    exact hy_root
  refine le_antisymm (hle h hc) (hle h⁻¹ ?_)
  rw [hc, mul_assoc, ← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow, mul_one]

/-- For any $\alpha \in \overline{F(T)}^\times$ with $c \alpha^{q - 1} = 1$, the twisted $N$-torsion
field lies inside the compositum $K(C[N]) \sqcup K(\alpha)$. -/
theorem twistedTorsionSubfield_le_sup_adjoin {c : RatFunc F} {α : AlgebraicClosure (RatFunc F)}
    (hα0 : α ≠ 0)
    (hα : algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) c * α ^ (Nat.card F - 1) = 1)
    {N : F[X]} (hN : N ≠ 0) :
    twistedTorsionSubfield F c N ≤
      cyclotomicSubfield F N ⊔ IntermediateField.adjoin (RatFunc F) ({α} : Set _) := by
  have := isScalarTower_poly_ratFunc_algClosure (F := F)
  have := isScalarTower_F_poly_algClosure (F := F)
  have := isScalarTower_F_ratFunc_algClosure (F := F)
  let Kbar := AlgebraicClosure (RatFunc F)
  let L := cyclotomicSubfield F N ⊔ IntermediateField.adjoin (RatFunc F) ({α} : Set Kbar)
  rw [twistedTorsionSubfield_def, IntermediateField.adjoin_le_iff]
  intro x hx
  have hroot : twistedHom F c Kbar N x = 0 := by
    simpa [aeval_twistedPoly] using (mem_rootSet.mp hx).2
  let y : Kbar := α⁻¹ * x
  have hxy : x = α * y := by dsimp only [y]; rw [mul_inv_cancel_left₀ hα0]
  have hy_root : carlitzHom F Kbar N y = 0 := by
    have hconj := twistedHom_mul_eq_mul_carlitzHom (F := F) (B := Kbar) hα N y
    rw [← hxy, hroot] at hconj
    exact (mul_eq_zero.mp hconj.symm).resolve_left hα0
  have hy_mem : y ∈ cyclotomicSubfield F N := by
    rw [cyclotomicSubfield_def]; apply IntermediateField.subset_adjoin
    rw [mem_rootSet_of_ne (carlitzPolyMap_ne_zero (IsFractionRing.injective F[X] (RatFunc F)) hN),
      carlitzPolyMap_def, aeval_map_algebraMap, aeval_carlitzPoly]
    exact hy_root
  rw [hxy]
  exact mul_mem
    ((le_sup_right : IntermediateField.adjoin (RatFunc F) ({α} : Set Kbar) ≤ L)
      (IntermediateField.subset_adjoin _ _ (Set.mem_singleton α)))
    ((le_sup_left : cyclotomicSubfield F N ≤ L) hy_mem)

private noncomputable def twistedTorsionAutMulEquivUnits {c : RatFunc F} (hc : c ≠ 0)
    {N : F[X]} (hN : N ≠ 0) :
    have := isScalarTower_F_ratFunc_intermediateField (F := F) (twistedTorsionSubfield F c N)
    (F[X] ⧸ Ideal.span {N})ˣ ≃*
      (twistedTorsion F c (twistedTorsionSubfield F c N) N ≃ₗ[F[X]]
        twistedTorsion F c (twistedTorsionSubfield F c N) N) := by
  have := isScalarTower_F_ratFunc_intermediateField (F := F) (twistedTorsionSubfield F c N)
  have := isScalarTower_F_poly_algClosure (F := F)
  have := isScalarTower_F_ratFunc_algClosure (F := F)
  have := isScalarTower_poly_ratFunc_algClosure (F := F)
  let L := twistedTorsionSubfield F c N
  let Kbar := AlgebraicClosure (RatFunc F)
  have hinj : Function.Injective (algebraMap F[X] Kbar) := by
    have hcomp : (algebraMap F[X] Kbar : F[X] → Kbar) =
        (algebraMap (RatFunc F) Kbar) ∘ (algebraMap F[X] (RatFunc F)) :=
      funext (IsScalarTower.algebraMap_apply F[X] (RatFunc F) Kbar)
    rw [hcomp]
    exact (RingHom.injective _).comp (IsFractionRing.injective F[X] (RatFunc F))
  let α : Kbar := (exists_twisted_conjugator hc).choose
  have hα0 : α ≠ 0 := (exists_twisted_conjugator hc).choose_spec.1
  have hα : algebraMap (RatFunc F) Kbar c * α ^ (Nat.card F - 1) = 1 :=
    (exists_twisted_conjugator hc).choose_spec.2
  let e2 : torsion F Kbar N ≃ₗ[F[X]] twistedTorsion F c Kbar N :=
    { toFun := fun x ↦ ⟨Twisted.toTwisted (α * x.1.ofCarlitz), by
        rw [mem_twistedTorsion_iff, Twisted.ofTwisted_toTwisted,
          twistedHom_mul_eq_mul_carlitzHom hα, mem_torsion_iff.mp x.2, mul_zero]⟩
      invFun := fun y ↦ ⟨toCarlitz (α⁻¹ * y.1.ofTwisted), by
        rw [mem_torsion_iff, ofCarlitz_toCarlitz]
        have hconj := twistedHom_mul_eq_mul_carlitzHom (F := F) (B := Kbar) hα N
          (α⁻¹ * y.1.ofTwisted)
        rw [mul_inv_cancel_left₀ hα0, mem_twistedTorsion_iff.mp y.2] at hconj
        exact (mul_eq_zero.mp hconj.symm).resolve_left hα0⟩
      left_inv := fun _ ↦ Subtype.ext (Carlitz.ext (by simp [inv_mul_cancel_left₀, hα0]))
      right_inv := fun _ ↦ Subtype.ext (Twisted.ext (by simp [mul_inv_cancel_left₀, hα0]))
      map_add' := fun _ _ ↦ Subtype.ext (Twisted.ext (by simp [mul_add]))
      map_smul' := fun a x ↦ Subtype.ext (Twisted.ext <| by
        change α * carlitzHom F Kbar a x.1.ofCarlitz = twistedHom F c Kbar a (α * x.1.ofCarlitz)
        exact (twistedHom_mul_eq_mul_carlitzHom hα a x.1.ofCarlitz).symm) }
  let e3 : twistedTorsion F c L N ≃ₗ[F[X]] twistedTorsion F c Kbar N :=
    LinearEquiv.ofBijective
      ({ toFun := fun x ↦ ⟨Twisted.toTwisted x.1.ofTwisted.1, by
          rw [mem_twistedTorsion_iff, Twisted.ofTwisted_toTwisted]
          exact (algHom_twistedHom (F := F) L.val c N x.1.ofTwisted).symm.trans
            (by rw [mem_twistedTorsion_iff.mp x.2, map_zero])⟩
         map_add' := fun _ _ ↦ Subtype.ext (Twisted.ext rfl)
         map_smul' := fun a x ↦ Subtype.ext (Twisted.ext <| by
          change L.val (twistedHom F c L a x.1.ofTwisted) = twistedHom F c Kbar a x.1.ofTwisted.1
          exact algHom_twistedHom (F := F) L.val c a x.1.ofTwisted) } :
        twistedTorsion F c L N →ₗ[F[X]] twistedTorsion F c Kbar N)
      ⟨fun _ _ h ↦ Subtype.ext (Twisted.ext (Subtype.ext
          (by simpa using congrArg (fun z ↦ z.1.ofTwisted) h))),
       fun y ↦ by
        have hy_mem : y.1.ofTwisted ∈ L := by
          change y.1.ofTwisted ∈ twistedTorsionSubfield F c N
          rw [twistedTorsionSubfield_def]; apply IntermediateField.subset_adjoin
          rw [mem_rootSet_of_ne (twistedPoly_ne_zero (F := F) c hN), aeval_twistedPoly]
          exact mem_twistedTorsion_iff.mp y.2
        refine ⟨⟨Twisted.toTwisted ⟨y.1.ofTwisted, hy_mem⟩, ?_⟩, Subtype.ext (Twisted.ext rfl)⟩
        rw [mem_twistedTorsion_iff, Twisted.ofTwisted_toTwisted]
        exact Subtype.ext ((algHom_twistedHom (F := F) L.val c N ⟨y.1.ofTwisted, hy_mem⟩).trans
          (mem_twistedTorsion_iff.mp y.2))⟩
  let eC : torsion F Kbar N ≃ₗ[F[X]] twistedTorsion F c L N := e2.trans e3.symm
  let eAut : (torsion F Kbar N ≃ₗ[F[X]] torsion F Kbar N) ≃*
      (twistedTorsion F c L N ≃ₗ[F[X]] twistedTorsion F c L N) :=
    { toFun := fun f ↦ eC.symm.trans (f.trans eC)
      invFun := fun g ↦ eC.trans (g.trans eC.symm)
      left_inv := fun _ ↦ LinearEquiv.ext fun _ ↦ by simp
      right_inv := fun _ ↦ LinearEquiv.ext fun _ ↦ by simp
      map_mul' := fun _ _ ↦ LinearEquiv.ext fun _ ↦ by simp }
  exact (torsionAutMulEquivUnits (F := F) (L := Kbar) hinj hN (IsAlgClosed.splits _)).trans eAut

private theorem twistedTorsionAutMulEquivUnits_mk_apply {c : RatFunc F} (hc : c ≠ 0)
    {N m : F[X]} (hN : N ≠ 0) {u : (F[X] ⧸ Ideal.span {N})ˣ}
    (hm : (u : F[X] ⧸ Ideal.span {N}) = Ideal.Quotient.mk (Ideal.span {N}) m)
    (x : have := isScalarTower_F_ratFunc_intermediateField (F := F) (twistedTorsionSubfield F c N);
      twistedTorsion F c (twistedTorsionSubfield F c N) N) :
    have := isScalarTower_F_ratFunc_intermediateField (F := F) (twistedTorsionSubfield F c N)
    (twistedTorsionAutMulEquivUnits (F := F) hc hN u x).1.ofTwisted =
      twistedHom F c (twistedTorsionSubfield F c N) m x.1.ofTwisted := by
  let _ := isScalarTower_F_ratFunc_intermediateField (F := F) (twistedTorsionSubfield F c N)
  dsimp only [twistedTorsionAutMulEquivUnits, MulEquiv.trans_apply]
  have h1 : ∀ y : torsion F (AlgebraicClosure (RatFunc F)) N,
      torsionAutOfUnits u y = m • y := fun y ↦ by
    change (u : F[X] ⧸ Ideal.span {N}) • y = m • y
    rw [hm, Submodule.torsionBy.mk_ideal_smul]
  simp only [torsionAutMulEquivUnits_apply, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    LinearEquiv.trans_apply, h1, map_smul, LinearEquiv.apply_symm_apply]
  rfl

private noncomputable def twistedGalActionOnTorsion {c : RatFunc F} {N : F[X]} :
    have := isScalarTower_F_ratFunc_intermediateField (F := F) (twistedTorsionSubfield F c N)
    (twistedTorsionSubfield F c N ≃ₐ[RatFunc F] twistedTorsionSubfield F c N) →*
      (twistedTorsion F c (twistedTorsionSubfield F c N) N ≃ₗ[F[X]]
        twistedTorsion F c (twistedTorsionSubfield F c N) N) := by
  have := isScalarTower_F_ratFunc_intermediateField (F := F) (twistedTorsionSubfield F c N)
  exact
    { toFun := fun σ ↦
        { toFun := fun x ↦ ⟨Twisted.toTwisted (σ x.1.ofTwisted), by
            rw [mem_twistedTorsion_iff, Twisted.ofTwisted_toTwisted]
            exact (algHom_twistedHom (F := F) σ.toAlgHom c N x.1.ofTwisted).symm.trans
              (by rw [mem_twistedTorsion_iff.mp x.2, map_zero])⟩
          invFun := fun x ↦ ⟨Twisted.toTwisted (σ.symm x.1.ofTwisted), by
            rw [mem_twistedTorsion_iff, Twisted.ofTwisted_toTwisted]
            exact (algHom_twistedHom (F := F) σ.symm.toAlgHom c N x.1.ofTwisted).symm.trans
              (by rw [mem_twistedTorsion_iff.mp x.2, map_zero])⟩
          left_inv := fun _ ↦ Subtype.ext (Twisted.ext (by simp))
          right_inv := fun _ ↦ Subtype.ext (Twisted.ext (by simp))
          map_add' := fun _ _ ↦ Subtype.ext (Twisted.ext (by simp))
          map_smul' := fun a x ↦ Subtype.ext (Twisted.ext <|
            algHom_twistedHom (F := F) σ.toAlgHom c a x.1.ofTwisted) }
      map_one' := LinearEquiv.ext fun _ ↦ Subtype.ext (Twisted.ext rfl)
      map_mul' := fun _ _ ↦ LinearEquiv.ext fun _ ↦ Subtype.ext (Twisted.ext rfl) }

variable (F) in
/-- **Mod-$N$ twisted Carlitz Galois representation**: for nonzero $c \in F(T)^\times$ and nonzero
$N \in F[T]$, the canonical group homomorphism
$\mathrm{Gal}(K(\rho^c[N])/K) \to^* (F[T]/(N))^\times$ recording the Galois action on
$\rho^c[N]$. -/
noncomputable def twistedGalToUnitsQuot {c : RatFunc F} (hc : c ≠ 0) {N : F[X]} (hN : N ≠ 0) :
    (twistedTorsionSubfield F c N ≃ₐ[RatFunc F] twistedTorsionSubfield F c N) →*
      (F[X] ⧸ Ideal.span {N})ˣ :=
  have := isScalarTower_F_ratFunc_intermediateField (F := F) (twistedTorsionSubfield F c N)
  (twistedTorsionAutMulEquivUnits (F := F) hc hN).symm.toMonoidHom.comp
    (twistedGalActionOnTorsion (F := F) (c := c) (N := N))

/-- Representative form of `Carlitz.twistedGalToUnitsQuot`: if `twistedGalToUnitsQuot F hc hN σ`
is the class of $m \in F[T]$, then $\sigma(x) = \rho^c_m(x)$ for every root $x$ of $\rho^c_N$
in `Carlitz.twistedTorsionSubfield F c N`. -/
theorem twistedGalToUnitsQuot_mk_apply {c : RatFunc F} (hc : c ≠ 0) {N m : F[X]} (hN : N ≠ 0)
    (σ : twistedTorsionSubfield F c N ≃ₐ[RatFunc F] twistedTorsionSubfield F c N)
    (hm : (twistedGalToUnitsQuot F hc hN σ : F[X] ⧸ Ideal.span {N}) =
      Ideal.Quotient.mk (Ideal.span {N}) m)
    {x : twistedTorsionSubfield F c N} (hx : aeval x (twistedPoly F c N) = 0) :
    σ x = aeval x (twistedPoly F c m) := by
  let _ := isScalarTower_F_ratFunc_intermediateField (F := F) (twistedTorsionSubfield F c N)
  rw [aeval_twistedPoly] at hx ⊢
  let xt : twistedTorsion F c (twistedTorsionSubfield F c N) N :=
    ⟨Twisted.toTwisted x, mem_twistedTorsion_iff.mpr hx⟩
  have h := congrArg (fun f ↦ (f xt).1.ofTwisted)
    ((twistedTorsionAutMulEquivUnits (F := F) hc hN).apply_symm_apply
      (twistedGalActionOnTorsion σ))
  exact h.symm.trans (twistedTorsionAutMulEquivUnits_mk_apply hc hN hm xt)

/-- Uniqueness characterization of `Carlitz.twistedGalToUnitsQuot`: if $\sigma$ acts on every
root of $\rho^c_N$ as $\rho^c_m$ where $m$ represents $u \in (F[T]/(N))^\times$, then
`twistedGalToUnitsQuot F hc hN σ = u`. -/
theorem twistedGalToUnitsQuot_eq_of_act {c : RatFunc F} (hc : c ≠ 0) {N m : F[X]}
    (hN : N ≠ 0) (σ : twistedTorsionSubfield F c N ≃ₐ[RatFunc F] twistedTorsionSubfield F c N)
    {u : (F[X] ⧸ Ideal.span {N})ˣ}
    (hm : (u : F[X] ⧸ Ideal.span {N}) = Ideal.Quotient.mk (Ideal.span {N}) m)
    (hact : ∀ x : twistedTorsionSubfield F c N,
      aeval x (twistedPoly F c N) = 0 → σ x = aeval x (twistedPoly F c m)) :
    twistedGalToUnitsQuot F hc hN σ = u := by
  let _ := isScalarTower_F_ratFunc_intermediateField (F := F) (twistedTorsionSubfield F c N)
  apply (twistedTorsionAutMulEquivUnits (F := F) hc hN).injective
  dsimp only [twistedGalToUnitsQuot, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [(twistedTorsionAutMulEquivUnits (F := F) hc hN).apply_symm_apply]
  apply LinearEquiv.ext; intro x; apply Subtype.ext; apply Twisted.ext
  have hx : aeval x.1.ofTwisted (twistedPoly F c N) = 0 := by
    rw [aeval_twistedPoly]; exact mem_twistedTorsion_iff.mp x.2
  have h1 := hact x.1.ofTwisted hx
  rw [aeval_twistedPoly] at h1
  exact h1.trans (twistedTorsionAutMulEquivUnits_mk_apply hc hN hm x).symm

/-- **Injectivity of the twisted Carlitz Galois representation**:
$\mathrm{Gal}(K(\rho^c[N])/K) \hookrightarrow (F[T]/(N))^\times$ is injective. -/
theorem twistedGalToUnitsQuot_injective {c : RatFunc F} (hc : c ≠ 0) {N : F[X]} (hN : N ≠ 0) :
    Function.Injective (twistedGalToUnitsQuot F hc hN) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  refine algEquiv_eq_one_of_adjoin (twistedTorsionSubfield_def F c N) fun z hz ↦ ?_
  let zL : twistedTorsionSubfield F c N :=
    ⟨z, twistedTorsionSubfield_def F c N ▸ IntermediateField.subset_adjoin _ _ hz⟩
  have htor : aeval zL (twistedPoly F c N) = 0 := Subtype.ext <|
    (aeval_algHom_apply (twistedTorsionSubfield F c N).val zL (twistedPoly F c N)).symm.trans
      (mem_rootSet.mp hz).2
  have h1 := twistedGalToUnitsQuot_mk_apply hc hN σ (m := 1) (by simp [hσ]) htor
  rw [twistedPoly_one, aeval_X] at h1
  exact congrArg Subtype.val h1

/-- Scaling $c \in F(T)^\times$ by a $(q - 1)$-th power in $F(T)^\times$ leaves the image of the
mod-$N$ twisted Galois representation invariant in $(F[T]/(N))^\times$. -/
theorem twistedGalToUnitsQuot_range_eq_of_kummerEquiv {c₁ c₂ : RatFunc F} (hc₁ : c₁ ≠ 0)
    (hc₂ : c₂ ≠ 0) {h : (RatFunc F)ˣ}
    (hc : c₁ = c₂ * (h : RatFunc F) ^ (Nat.card F - 1)) {N : F[X]} (hN : N ≠ 0) :
    (twistedGalToUnitsQuot F hc₁ hN).range = (twistedGalToUnitsQuot F hc₂ hN).range := by
  let e : twistedTorsionSubfield F c₁ N ≃ₐ[RatFunc F] twistedTorsionSubfield F c₂ N :=
    IntermediateField.equivOfEq (twistedTorsionSubfield_eq_of_kummerEquiv hc hN)
  let _ := isScalarTower_F_ratFunc_intermediateField (F := F) (twistedTorsionSubfield F c₁ N)
  let _ := isScalarTower_F_ratFunc_intermediateField (F := F) (twistedTorsionSubfield F c₂ N)
  have hcompat : ∀ σ : twistedTorsionSubfield F c₁ N ≃ₐ[RatFunc F] twistedTorsionSubfield F c₁ N,
      twistedGalToUnitsQuot F hc₁ hN σ =
        twistedGalToUnitsQuot F hc₂ hN ((e.symm.trans σ).trans e) := by
    intro σ
    let τ := (e.symm.trans σ).trans e
    obtain ⟨m, hm⟩ := Ideal.Quotient.mk_surjective
      (twistedGalToUnitsQuot F hc₂ hN τ : F[X] ⧸ Ideal.span {N})
    refine twistedGalToUnitsQuot_eq_of_act hc₁ hN σ hm.symm fun x hx ↦ ?_
    rw [aeval_twistedPoly] at hx ⊢
    let y : twistedTorsionSubfield F c₂ N :=
      algebraMap (RatFunc F) (twistedTorsionSubfield F c₂ N) (h : RatFunc F) * e x
    have hex : e x =
        algebraMap (RatFunc F) (twistedTorsionSubfield F c₂ N)
          ((h⁻¹ : (RatFunc F)ˣ) : RatFunc F) * y := by
      dsimp only [y]
      rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]
    have hy_tor : twistedHom F c₂ (twistedTorsionSubfield F c₂ N) N y = 0 := by
      have hconj := twistedHom_mul_eq_mul_twistedHom (F := F)
        (B := twistedTorsionSubfield F c₂ N) hc N y
      have h1 : e (twistedHom F c₁ (twistedTorsionSubfield F c₁ N) N x) =
          twistedHom F c₁ (twistedTorsionSubfield F c₂ N) N (e x) :=
        algHom_twistedHom (F := F) e.toAlgHom c₁ N x
      rw [hx, map_zero] at h1
      rw [← hex, ← h1] at hconj
      exact (mul_eq_zero.mp hconj.symm).resolve_left
        ((map_ne_zero_iff _ (RingHom.injective _)).mpr h⁻¹.ne_zero)
    have hτy : τ y = twistedHom F c₂ (twistedTorsionSubfield F c₂ N) m y := by
      simpa [aeval_twistedPoly] using
        twistedGalToUnitsQuot_mk_apply hc₂ hN τ hm.symm (by rwa [aeval_twistedPoly])
    have he_m : e (twistedHom F c₁ (twistedTorsionSubfield F c₁ N) m x) =
        twistedHom F c₁ (twistedTorsionSubfield F c₂ N) m (e x) :=
      algHom_twistedHom (F := F) e.toAlgHom c₁ m x
    apply e.injective
    rw [(show e (σ x) = τ (e x) by simp [τ]), he_m, hex, map_mul, AlgEquiv.commutes, hτy,
      twistedHom_mul_eq_mul_twistedHom (F := F) (B := twistedTorsionSubfield F c₂ N) hc m y]
  ext u
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨(e.symm.trans σ).trans e, hσ ▸ (hcompat σ).symm⟩,
    fun ⟨τ, hτ⟩ ↦ ⟨(e.trans τ).trans e.symm, ?_⟩⟩
  rw [hcompat, ← hτ]; exact congrArg _ (AlgEquiv.ext fun x ↦ by simp)

/-- **$(q - 1)$-power-free polynomial representative**: every $c \in F(T)^\times$ is equivalent
modulo $(F(T)^\times)^{q - 1}$ to a nonzero polynomial $\Delta \in F[T]$ satisfying
$v_Q(\Delta) < q - 1$ for every irreducible $Q \in F[T]$. -/
theorem exists_poly_rep_kummerEquiv (c : (RatFunc F)ˣ) :
    ∃ (Δ : F[X]) (h : (RatFunc F)ˣ),
      Δ ≠ 0 ∧
      (∀ Q : F[X], Irreducible Q → multiplicity Q Δ < Nat.card F - 1) ∧
      (c : RatFunc F) = algebraMap F[X] (RatFunc F) Δ * (h : RatFunc F) ^ (Nat.card F - 1) := by
  classical
  have hq1_pos : 0 < Nat.card F - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  obtain ⟨⟨p, q, hq_mem⟩, hcq⟩ := IsLocalization.surj (nonZeroDivisors F[X]) (c : RatFunc F)
  have hq0 : (q : F[X]) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq_mem
  have hqK0 : algebraMap F[X] (RatFunc F) (q : F[X]) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hq0
  have hp0 : p ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hcq; exact mul_ne_zero c.ne_zero hqK0 hcq
  let Δ₀ : F[X] := p * (q : F[X]) ^ (Nat.card F - 2)
  have hΔ₀ : Δ₀ ≠ 0 := mul_ne_zero hp0 (pow_ne_zero _ hq0)
  have hc_Δ₀ : (c : RatFunc F) = algebraMap F[X] (RatFunc F) Δ₀ *
      (algebraMap F[X] (RatFunc F) (q : F[X]))⁻¹ ^ (Nat.card F - 1) := by
    dsimp only [Δ₀]; rw [map_mul, map_pow, ← hcq, inv_pow]
    have hsub : 1 + (Nat.card F - 2) = Nat.card F - 1 := by omega
    calc (c : RatFunc F) = (c : RatFunc F) * (algebraMap F[X] (RatFunc F) (q : F[X]) ^
          (Nat.card F - 1) * (algebraMap F[X] (RatFunc F) (q : F[X]) ^ (Nat.card F - 1))⁻¹) := by
            rw [mul_inv_cancel₀ (pow_ne_zero _ hqK0), mul_one]
      _ = _ := by rw [← hsub, pow_add, pow_one]; ring
  let S := (UniqueFactorizationMonoid.normalizedFactors Δ₀).toFinset
  have hQ_props : ∀ Q ∈ S, Irreducible Q ∧ normalize Q = Q := fun Q hQ ↦
    ⟨UniqueFactorizationMonoid.irreducible_of_normalized_factor Q (Multiset.mem_toFinset.mp hQ),
      UniqueFactorizationMonoid.normalize_normalized_factor Q (Multiset.mem_toFinset.mp hQ)⟩
  obtain ⟨u, hu⟩ : Associated (∏ Q ∈ S, Q ^ multiplicity Q Δ₀) Δ₀ := by
    rw [Finset.prod_congr rfl fun Q hQ ↦ by
      rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors (hQ_props Q hQ).1,
        (hQ_props Q hQ).2], ← Finset.prod_multiset_count]
    exact UniqueFactorizationMonoid.prod_normalizedFactors hΔ₀
  obtain ⟨lc, _, hlc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hlc0 : lc ≠ 0 := fun h0 ↦ u.ne_zero (by rw [← hlc, h0, map_zero])
  have hΔ₀_eq : Δ₀ = C lc * ∏ Q ∈ S, Q ^ multiplicity Q Δ₀ := by
    conv_lhs => rw [← hu, ← hlc, mul_comm]
  let Δ : F[X] := C lc * ∏ Q ∈ S, Q ^ (multiplicity Q Δ₀ % (Nat.card F - 1))
  let g : F[X] := ∏ Q ∈ S, Q ^ (multiplicity Q Δ₀ / (Nat.card F - 1))
  have hprod_ne : (∏ P ∈ S, P ^ (multiplicity P Δ₀ % (Nat.card F - 1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun P hP ↦ pow_ne_zero _ (hQ_props P hP).1.ne_zero
  have hΔ_ne : Δ ≠ 0 := mul_ne_zero (C_ne_zero.mpr hlc0) hprod_ne
  have hg_ne : g ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun Q hQ ↦ pow_ne_zero _ (hQ_props Q hQ).1.ne_zero
  have hΔ₀_split : Δ₀ = Δ * g ^ (Nat.card F - 1) := by
    dsimp only [Δ, g]
    rw [← Finset.prod_pow, mul_assoc, ← Finset.prod_mul_distrib]
    conv_lhs => rw [hΔ₀_eq]
    congr 1; refine Finset.prod_congr rfl fun Q _ ↦ ?_
    rw [← pow_mul, ← pow_add, mul_comm (multiplicity Q Δ₀ / (Nat.card F - 1)), add_comm,
      Nat.div_add_mod]
  let h_unit : (RatFunc F)ˣ := Units.mk0
    (algebraMap F[X] (RatFunc F) g * (algebraMap F[X] (RatFunc F) (q : F[X]))⁻¹)
    (mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).mpr hg_ne)
      (inv_ne_zero hqK0))
  refine ⟨Δ, h_unit, hΔ_ne, ?_,
    by rw [hc_Δ₀, hΔ₀_split, map_mul, map_pow, mul_assoc, ← mul_pow]; rfl⟩
  have hnf_prod : ∀ (s : Finset F[X]) (f : F[X] → F[X]), (∀ P ∈ s, f P ≠ 0) →
      UniqueFactorizationMonoid.normalizedFactors (∏ P ∈ s, f P) =
        ∑ P ∈ s, UniqueFactorizationMonoid.normalizedFactors (f P) := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hne
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        UniqueFactorizationMonoid.normalizedFactors_mul (hne a (Finset.mem_insert_self a s))
          (Finset.prod_ne_zero_iff.mpr fun P hP ↦ hne P (Finset.mem_insert_of_mem hP)),
        ih (fun P hP ↦ hne P (Finset.mem_insert_of_mem hP))]
  intro Q hQi
  rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hQi]
  have hnf_Δ : UniqueFactorizationMonoid.normalizedFactors Δ =
      ∑ P ∈ S, UniqueFactorizationMonoid.normalizedFactors
        (P ^ (multiplicity P Δ₀ % (Nat.card F - 1))) := by
    dsimp only [Δ]
    rw [UniqueFactorizationMonoid.normalizedFactors_mul (C_ne_zero.mpr hlc0) hprod_ne,
      UniqueFactorizationMonoid.normalizedFactors_of_isUnit
        (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hlc0)), zero_add,
      hnf_prod S _ (fun P hP ↦ pow_ne_zero _ (hQ_props P hP).1.ne_zero)]
  rw [hnf_Δ, Multiset.count_sum']
  have hterm : ∀ P ∈ S,
      (UniqueFactorizationMonoid.normalizedFactors
        (P ^ (multiplicity P Δ₀ % (Nat.card F - 1)))).count (normalize Q) =
      if normalize Q = P then multiplicity P Δ₀ % (Nat.card F - 1) else 0 := fun P hP ↦ by
    rw [UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible (hQ_props P hP).1, (hQ_props P hP).2,
      Multiset.count_nsmul, Multiset.count_singleton]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  split_ifs
  · exact Nat.mod_lt _ hq1_pos
  · exact hq1_pos

end TwistedSubfieldAndRep

end Carlitz
