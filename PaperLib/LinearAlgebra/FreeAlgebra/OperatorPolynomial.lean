module

public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.Algebra.Star.StarPolynomial

import TauCeti.LinearAlgebra.FreeProduct.Basic

/-!
# Noncommutative Operator Polynomials and Star-Algebra Evaluations

This module constructs the conjugate-linear opposite $K$-algebra `ConjOp A` (together with its
functorial maps `ConjOp.map` and `ConjOp.mapEquiv`, canonical $*$-equivalences
`ConjOp.starRingEquiv` and `ConjOp.starAlgEquiv`, and compatibility
`ConjOp.starAlgEquiv_starPolynomial_eq` with `TauCeti.StarPolynomial`) as well as multivariable and
univariate noncommutative operator polynomial algebras $B\langle X_i : i \in I \rangle$
(`MvNoncommPoly`) and $B\langle X \rangle$ (`NoncommPoly`) over a not necessarily commutative base
$K$-algebra $B$. It establishes their universal lifting homomorphisms and bundled equivalences,
canonical bridges to `LinearAlgebra.FreeProduct` and `FreeAlgebra`, injectivity and genuine
non-commutativity witnesses, induction principles, and canonical conjugate-linear $*$-algebra
structures preserved under self-adjoint operator evaluations.

## Main declarations

- `ConjOp`, `ConjOp.op`, `ConjOp.unop`, `ConjOp.instAlgebra`, `ConjOp.instStarRing`,
  `ConjOp.instStarModule`, `ConjOp.map`, `ConjOp.mapEquiv`, `ConjOp.starRingEquiv`,
  `ConjOp.starAlgEquiv`, `ConjOp.starPolynomialSwapLift`, `ConjOp.starAlgEquiv_starPolynomial_eq`
- `MvNoncommPoly`, `MvNoncommPoly.mk`, `MvNoncommPoly.C`, `MvNoncommPoly.X`, `MvNoncommPoly.lift`,
  `MvNoncommPoly.liftEquiv`, `MvNoncommPoly.hom_ext`, `MvNoncommPoly.induction_on`,
  `MvNoncommPoly.subalgebra_eq_top`, `MvNoncommPoly.freeProductAlgEquiv`,
  `MvNoncommPoly.scalarAlgEquivFreeAlgebra`, `MvNoncommPoly.C_injective`,
  `MvNoncommPoly.X_injective`, `MvNoncommPoly.X_ne_zero`, `MvNoncommPoly.mul_X_ne_comm`
- `NoncommPoly`, `NoncommPoly.C`, `NoncommPoly.X`, `NoncommPoly.lift`, `NoncommPoly.liftEquiv`,
  `NoncommPoly.hom_ext`, `NoncommPoly.subalgebra_eq_top`, `NoncommPoly.C_injective`,
  `NoncommPoly.X_ne_zero`, `NoncommPoly.C_mul_X_ne_X_mul_C`
- `MvNoncommPoly.starCoeffHom`, `MvNoncommPoly.starConjHom`, `MvNoncommPoly.instStarRing`,
  `MvNoncommPoly.instStarModule`, `MvNoncommPoly.isSelfAdjoint_X`, `MvNoncommPoly.lift_star`,
  `MvNoncommPoly.liftStarAlgHom`, `MvNoncommPoly.liftStarAlgHomEquiv`,
  `MvNoncommPoly.starAlgHom_ext`, `NoncommPoly.isSelfAdjoint_X`, `NoncommPoly.lift_star`,
  `NoncommPoly.liftStarAlgHom`, `NoncommPoly.starAlgHom_ext`,
  `NoncommPoly.exists_ne_zero_isSelfAdjoint_matrix_int`,
  `NoncommPoly.exists_not_isSelfAdjoint_matrix_int`
-/

@[expose] public section

universe u

namespace Bool
/-- Canonical `Semiring` structure on `cond b α β` selecting `α` on `true` and `β` on `false`. -/
scoped instance instSemiringCond {α β : Type u} [Semiring α] [Semiring β] (b : Bool) :
    Semiring (cond b α β) :=
  match b with | true => ‹Semiring α› | false => ‹Semiring β›

/-- Canonical `Algebra R` structure on `cond b α β` selecting `α` on `true` and `β` on `false`. -/
scoped instance instAlgebraCond {R : Type*} {α β : Type u} [CommSemiring R]
    [Semiring α] [Semiring β] [Algebra R α] [Algebra R β] (b : Bool) : Algebra R (cond b α β) :=
  match b with | true => ‹Algebra R α› | false => ‹Algebra R β›
end Bool

section ConjugateOppositeAlgebra
/-- Conjugate-linear opposite algebra wrapper `Aᵐᵒᵖ` whose scalar action over a commutative
$*$-semiring $K$ is twisted by `starRingEnd K`, turning conjugate-linear anti-homomorphisms into
$K$-algebra homomorphisms. -/
def ConjOp (A : Type*) := Aᵐᵒᵖ

namespace ConjOp
/-- Wrap an element of $A$ into `ConjOp A`. -/
def op {A : Type*} (a : A) : ConjOp A := MulOpposite.op a

/-- Unwrap an element of `ConjOp A` to $A$. -/
def unop {A : Type*} (x : ConjOp A) : A := MulOpposite.unop x

lemma op_def {A : Type*} (a : A) : (op a : ConjOp A) = MulOpposite.op a := rfl

lemma unop_def {A : Type*} (x : ConjOp A) : unop x = MulOpposite.unop x := rfl

/-- Two elements of `ConjOp A` are equal if their unwrapped elements in $A$ are equal. -/
@[ext] lemma ext {A : Type*} {x y : ConjOp A} (h : unop x = unop y) : x = y :=
  MulOpposite.unop_injective h

@[simp, grind =] lemma unop_op {A : Type*} (a : A) : unop (op a : ConjOp A) = a := rfl

@[simp, grind =] lemma op_unop {A : Type*} (x : ConjOp A) : op (unop x) = x := rfl

/-- `Nontrivial` structure on `ConjOp A` inherited from `Aᵐᵒᵖ`. -/
instance instNontrivial {A : Type*} [Nontrivial A] : Nontrivial (ConjOp A) :=
  inferInstanceAs (Nontrivial Aᵐᵒᵖ)

/-- `Inhabited` structure on `ConjOp A` with default element `op 0` when $A$ has a zero. -/
instance instInhabited {A : Type*} [Zero A] : Inhabited (ConjOp A) := ⟨op 0⟩

/-- Semiring structure on `ConjOp A` inherited from the opposite semiring `Aᵐᵒᵖ`. -/
instance instSemiring {A : Type*} [Semiring A] : Semiring (ConjOp A) :=
  inferInstanceAs (Semiring Aᵐᵒᵖ)

/-- Ring structure on `ConjOp A` inherited from the opposite ring `Aᵐᵒᵖ`. -/
instance instRing {A : Type*} [Ring A] : Ring (ConjOp A) := inferInstanceAs (Ring Aᵐᵒᵖ)

@[simp, grind =] lemma unop_zero {A : Type*} [Semiring A] : unop (0 : ConjOp A) = 0 := rfl

@[simp, grind =] lemma unop_one {A : Type*} [Semiring A] : unop (1 : ConjOp A) = 1 := rfl

@[simp, grind =]
lemma unop_add {A : Type*} [Semiring A] (x y : ConjOp A) : unop (x + y) = unop x + unop y := rfl

@[simp, grind =]
lemma unop_mul {A : Type*} [Semiring A] (x y : ConjOp A) : unop (x * y) = unop y * unop x := rfl

@[simp, grind =] lemma op_zero {A : Type*} [Semiring A] : (op (0 : A) : ConjOp A) = 0 := rfl

@[simp, grind =] lemma op_one {A : Type*} [Semiring A] : (op (1 : A) : ConjOp A) = 1 := rfl

@[simp, grind =]
lemma op_add {A : Type*} [Semiring A] (a b : A) : (op (a + b) : ConjOp A) = op a + op b := rfl

@[simp, grind =]
lemma op_mul {A : Type*} [Semiring A] (a b : A) : (op (a * b) : ConjOp A) = op b * op a := rfl

@[simp, grind =] lemma unop_neg {A : Type*} [Ring A] (x : ConjOp A) : unop (-x) = -unop x := rfl

@[simp, grind =]
lemma unop_sub {A : Type*} [Ring A] (x y : ConjOp A) : unop (x - y) = unop x - unop y := rfl

@[simp, grind =] lemma op_neg {A : Type*} [Ring A] (a : A) : (op (-a) : ConjOp A) = -op a := rfl

@[simp, grind =]
lemma op_sub {A : Type*} [Ring A] (a b : A) : (op (a - b) : ConjOp A) = op a - op b := rfl

/-- `Star` operation on `ConjOp A` inherited from `Aᵐᵒᵖ`. -/
instance instStar {A : Type*} [Star A] : Star (ConjOp A) := inferInstanceAs (Star Aᵐᵒᵖ)

/-- `InvolutiveStar` structure on `ConjOp A` inherited from `Aᵐᵒᵖ`. -/
instance instInvolutiveStar {A : Type*} [InvolutiveStar A] : InvolutiveStar (ConjOp A) :=
  inferInstanceAs (InvolutiveStar Aᵐᵒᵖ)

/-- `StarRing` structure on `ConjOp A` inherited from `Aᵐᵒᵖ`. -/
instance instStarRing {A : Type*} [Semiring A] [StarRing A] : StarRing (ConjOp A) :=
  inferInstanceAs (StarRing Aᵐᵒᵖ)

@[simp, grind =]
lemma unop_star {A : Type*} [Star A] (x : ConjOp A) : unop (star x) = star (unop x) := rfl

@[simp, grind =]
lemma op_star {A : Type*} [Star A] (a : A) : (op (star a) : ConjOp A) = star (op a) := rfl

/-- Conjugate $K$-algebra structure on `ConjOp A` via `(algebraMap K Aᵐᵒᵖ).comp (starRingEnd K)`
and twisted scalar action `k • x := op (star k • unop x)`. -/
instance instAlgebra {K A : Type*} [CommSemiring K] [StarRing K] [Semiring A] [Algebra K A] :
    Algebra K (ConjOp A) where
  smul k x := op (star k • unop x)
  algebraMap := (algebraMap K Aᵐᵒᵖ).comp (starRingEnd K)
  commutes' k x := congr_arg op (Algebra.commutes (star k) (unop x)).symm
  smul_def' k x :=
    congr_arg op ((Algebra.smul_def (star k) (unop x)).trans (Algebra.commutes (star k) (unop x)))

@[simp, grind =]
lemma unop_smul {K A : Type*} [CommSemiring K] [StarRing K] [Semiring A] [Algebra K A]
    (k : K) (x : ConjOp A) : unop (k • x) = star k • unop x := rfl

@[simp]
lemma algebraMap_apply {K A : Type*} [CommSemiring K] [StarRing K] [Semiring A] [Algebra K A]
    (k : K) : algebraMap K (ConjOp A) k = op (algebraMap K A (star k)) := rfl

@[grind =]
lemma unop_algebraMap {K A : Type*} [CommSemiring K] [StarRing K] [Semiring A] [Algebra K A]
    (k : K) : unop (algebraMap K (ConjOp A) k) = algebraMap K A (star k) := rfl

/-- Conjugate-linear `StarModule K` structure on `ConjOp A` induced by `StarModule K A`. -/
instance instStarModule {K A : Type*} [CommSemiring K] [StarRing K] [Semiring A] [StarRing A]
    [Algebra K A] [StarModule K A] : StarModule K (ConjOp A) where
  star_smul k x := by ext; simp [star_smul]

section FunctorialMap
variable {K A₁ A₂ A₃ : Type*} [CommSemiring K] [StarRing K]
  [Semiring A₁] [Algebra K A₁] [Semiring A₂] [Algebra K A₂] [Semiring A₃] [Algebra K A₃]

/-- Functorial $K$-algebra homomorphism `ConjOp A₁ →ₐ[K] ConjOp A₂` induced by
$f : A_1 \to_{\mathrm{Alg}_K} A_2$. -/
def map (f : A₁ →ₐ[K] A₂) : ConjOp A₁ →ₐ[K] ConjOp A₂ where
  toFun x := op (f (unop x))
  map_one' := by simp
  map_mul' x y := by simp
  map_zero' := by simp
  map_add' x y := by simp
  commutes' k := by simp [AlgHom.commutes]

lemma map_def (f : A₁ →ₐ[K] A₂) (x : ConjOp A₁) : map f x = op (f (unop x)) := rfl

@[simp, grind =]
lemma unop_map (f : A₁ →ₐ[K] A₂) (x : ConjOp A₁) : unop (map f x) = f (unop x) := rfl

@[simp, grind =] lemma map_op (f : A₁ →ₐ[K] A₂) (a : A₁) : map f (op a) = op (f a) := rfl

/-- Functorial identity law for `ConjOp.map`. -/
@[simp] lemma map_id (A : Type*) [Semiring A] [Algebra K A] :
    map (AlgHom.id K A) = AlgHom.id K (ConjOp A) := by ext; rfl

/-- Functorial composition law for `ConjOp.map`. -/
lemma map_comp (g : A₂ →ₐ[K] A₃) (f : A₁ →ₐ[K] A₂) :
    map (g.comp f) = (map g).comp (map f) := by ext; rfl

/-- Functorial $K$-algebra isomorphism `ConjOp A₁ ≃ₐ[K] ConjOp A₂` induced by an algebra
isomorphism $e : A_1 \simeq_{\mathrm{Alg}_K} A_2$. -/
def mapEquiv (e : A₁ ≃ₐ[K] A₂) : ConjOp A₁ ≃ₐ[K] ConjOp A₂ :=
  AlgEquiv.ofAlgHom (map e.toAlgHom) (map e.symm.toAlgHom) (by ext x; simp) (by ext x; simp)

@[simp, grind =]
lemma mapEquiv_apply (e : A₁ ≃ₐ[K] A₂) (x : ConjOp A₁) : mapEquiv e x = op (e (unop x)) := rfl

@[simp, grind =]
lemma mapEquiv_symm_apply (e : A₁ ≃ₐ[K] A₂) (y : ConjOp A₂) :
    (mapEquiv e).symm y = op (e.symm (unop y)) := rfl
end FunctorialMap

section StarEquiv
/-- Canonical $*$-semiring isomorphism $A \simeq_{\star\mathrm{Ring}} \mathrm{ConjOp}(A)$ sending
$a \mapsto \mathrm{op}(a^*)$ for any $*$-semiring $A$. -/
def starRingEquiv (A : Type*) [Semiring A] [StarRing A] : A ≃⋆+* ConjOp A :=
  { _root_.starRingEquiv (R := A) with
    map_star' := fun _ ↦ rfl }

@[simp, grind =]
lemma starRingEquiv_apply {A : Type*} [Semiring A] [StarRing A] (a : A) :
    starRingEquiv A a = op (star a) := rfl

@[simp, grind =]
lemma starRingEquiv_symm_apply {A : Type*} [Semiring A] [StarRing A] (x : ConjOp A) :
    (starRingEquiv A).symm x = star (unop x) := rfl

/-- Canonical unital $*$-algebra isomorphism $A \simeq_{\star\mathrm{Alg}_K} \mathrm{ConjOp}(A)$
sending $a \mapsto \mathrm{op}(a^*)$ for any conjugate-linear $*$-algebra $A$ over $K$. -/
def starAlgEquiv (K A : Type*) [CommSemiring K] [StarRing K] [Semiring A] [StarRing A]
    [Algebra K A] [StarModule K A] : A ≃⋆ₐ[K] ConjOp A where
  toStarRingEquiv := starRingEquiv A
  map_smul' k a := by ext; exact star_smul k a

@[simp, grind =]
lemma starAlgEquiv_apply {K A : Type*} [CommSemiring K] [StarRing K] [Semiring A] [StarRing A]
    [Algebra K A] [StarModule K A] (a : A) : starAlgEquiv K A a = op (star a) := rfl

@[simp, grind =]
lemma starAlgEquiv_symm_apply {K A : Type*} [CommSemiring K] [StarRing K] [Semiring A] [StarRing A]
    [Algebra K A] [StarModule K A] (x : ConjOp A) :
    (starAlgEquiv K A).symm x = star (unop x) := rfl

/-- Universal generator-swapping $K$-algebra homomorphism from `FreeAlgebra K (Γ × Bool)` into
`ConjOp (TauCeti.StarPolynomial K Γ)` sending each letter `(i, b)` to the opposite of `(i, !b)`. -/
noncomputable def starPolynomialSwapLift (K Γ : Type*) [CommSemiring K] [StarRing K] :
    FreeAlgebra K (Γ × Bool) →ₐ[K] ConjOp (TauCeti.StarPolynomial K Γ) :=
  FreeAlgebra.lift K fun x ↦
    op ((TauCeti.StarPolynomial.toFreeAlgebra K Γ).symm (FreeAlgebra.ι K (x.1, !x.2)))

lemma starPolynomialSwapLift_def (K Γ : Type*) [CommSemiring K] [StarRing K] :
    starPolynomialSwapLift K Γ = FreeAlgebra.lift K fun x ↦
      op ((TauCeti.StarPolynomial.toFreeAlgebra K Γ).symm (FreeAlgebra.ι K (x.1, !x.2))) := rfl

/-- Action of `ConjOp.starPolynomialSwapLift K Γ` on a generator `FreeAlgebra.ι K (i, b)`: it maps
`(i, b)` to the opposite of the swapped generator `(i, !b)` in `TauCeti.StarPolynomial K Γ`. -/
lemma starPolynomialSwapLift_ι {K Γ : Type*} [CommSemiring K] [StarRing K] (i : Γ) (b : Bool) :
    starPolynomialSwapLift K Γ (FreeAlgebra.ι K (i, b)) =
      op ((TauCeti.StarPolynomial.toFreeAlgebra K Γ).symm (FreeAlgebra.ι K (i, !b))) :=
  FreeAlgebra.lift_ι_apply _ (i, b)

/-- Compatibility of `ConjOp.starAlgEquiv` on the free unital $*$-algebra
`TauCeti.StarPolynomial K Γ` with the universal generator-swapping lift out of
`FreeAlgebra K (Γ × Bool)`. -/
theorem starAlgEquiv_starPolynomial_eq (K Γ : Type*) [CommSemiring K] [StarRing K] :
    (starAlgEquiv K (TauCeti.StarPolynomial K Γ)).toAlgEquiv.toAlgHom =
      (starPolynomialSwapLift K Γ).comp (TauCeti.StarPolynomial.toFreeAlgebra K Γ).toAlgHom := by
  apply AlgHom.ext; intro p
  induction p with
  | algebraMap k => simp
  | X i => simp [starPolynomialSwapLift_ι, ← TauCeti.StarPolynomial.toFreeAlgebra_star_X]
  | star_X i => simp [starPolynomialSwapLift_ι, ← TauCeti.StarPolynomial.toFreeAlgebra_X]
  | mul p q hp hq => rw [map_mul, map_mul, hp, hq]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

@[simp, grind =]
lemma starPolynomialSwapLift_ι_false {K Γ : Type*} [CommSemiring K] [StarRing K] (i : Γ) :
    starPolynomialSwapLift K Γ (FreeAlgebra.ι K (i, false)) =
      op (star (TauCeti.StarPolynomial.X i)) := by
  simpa using AlgHom.congr_fun (starAlgEquiv_starPolynomial_eq K Γ).symm
    (TauCeti.StarPolynomial.X i)

@[simp, grind =]
lemma starPolynomialSwapLift_ι_true {K Γ : Type*} [CommSemiring K] [StarRing K] (i : Γ) :
    starPolynomialSwapLift K Γ (FreeAlgebra.ι K (i, true)) =
      op (TauCeti.StarPolynomial.X i) := by
  simpa using AlgHom.congr_fun (starAlgEquiv_starPolynomial_eq K Γ).symm
    (star (TauCeti.StarPolynomial.X i))
end StarEquiv
end ConjOp
end ConjugateOppositeAlgebra

section MultivariableGenerators
variable (K B I : Type*) [CommSemiring K] [Semiring B] [Algebra K B]

/-- Defining relation for the multivariable noncommutative operator polynomial algebra
$B\langle X_i : i \in I \rangle$ as a quotient of `FreeAlgebra K (B ⊕ I)`. -/
inductive MvNoncommPoly.Rel : FreeAlgebra K (B ⊕ I) → FreeAlgebra K (B ⊕ I) → Prop
  /-- Addition in $B$ is preserved. -/
  | add (b₁ b₂ : B) :
      Rel (FreeAlgebra.ι K (Sum.inl (b₁ + b₂)))
        (FreeAlgebra.ι K (Sum.inl b₁) + FreeAlgebra.ι K (Sum.inl b₂))
  /-- Multiplication in $B$ is preserved. -/
  | mul (b₁ b₂ : B) :
      Rel (FreeAlgebra.ι K (Sum.inl (b₁ * b₂)))
        (FreeAlgebra.ι K (Sum.inl b₁) * FreeAlgebra.ι K (Sum.inl b₂))
  /-- The unit of $B$ is identified with the algebra unit $1$. -/
  | one : Rel (FreeAlgebra.ι K (Sum.inl 1)) 1
  /-- The $K$-algebra structure of $B$ agrees with the $K$-algebra structure of `FreeAlgebra`. -/
  | algebraMap (k : K) :
      Rel (FreeAlgebra.ι K (Sum.inl (algebraMap K B k)))
        (algebraMap K (FreeAlgebra K (B ⊕ I)) k)

/-- The multivariable noncommutative operator polynomial algebra $B\langle X_i : i \in I \rangle$
in formal noncommuting variables $(X_i)_{i \in I}$ with coefficients in $B$. -/
def MvNoncommPoly : Type _ := RingQuot (MvNoncommPoly.Rel K B I)

namespace MvNoncommPoly
/-- Semiring structure on `MvNoncommPoly K B I` inherited from `RingQuot`. -/
instance instSemiring : Semiring (MvNoncommPoly K B I) :=
  inferInstanceAs (Semiring (RingQuot (Rel K B I)))

/-- $K$-algebra structure on `MvNoncommPoly K B I` inherited from `RingQuot`. -/
instance instAlgebra : Algebra K (MvNoncommPoly K B I) :=
  inferInstanceAs (Algebra K (RingQuot (Rel K B I)))

/-- `Inhabited` instance on `MvNoncommPoly K B I` with default element `0`. -/
instance instInhabited : Inhabited (MvNoncommPoly K B I) := ⟨0⟩

/-- Quotient projection from `FreeAlgebra K (B ⊕ I)` to `MvNoncommPoly K B I`. -/
def mk : FreeAlgebra K (B ⊕ I) →ₐ[K] MvNoncommPoly K B I := RingQuot.mkAlgHom K (Rel K B I)

lemma mk_def : mk K B I = RingQuot.mkAlgHom K (Rel K B I) := rfl

/-- The quotient projection `MvNoncommPoly.mk K B I` is surjective. -/
theorem mk_surjective : Function.Surjective (mk K B I) := RingQuot.mkAlgHom_surjective K (Rel K B I)

/-- Coefficient embedding $C : B \to_{\mathrm{Alg}_K} B\langle X_i : i \in I \rangle$. -/
def C : B →ₐ[K] MvNoncommPoly K B I where
  toFun b := mk K B I (FreeAlgebra.ι K (Sum.inl b))
  map_one' := (RingQuot.mkAlgHom_rel K Rel.one).trans (map_one _)
  map_mul' b₁ b₂ := (RingQuot.mkAlgHom_rel K (Rel.mul b₁ b₂)).trans (map_mul _ _ _)
  map_zero' := by
    rw [show (0 : B) = algebraMap K B 0 from (map_zero (algebraMap K B)).symm]
    exact (RingQuot.mkAlgHom_rel K (Rel.algebraMap 0)).trans (map_zero _)
  map_add' b₁ b₂ := (RingQuot.mkAlgHom_rel K (Rel.add b₁ b₂)).trans (map_add _ _ _)
  commutes' k := (RingQuot.mkAlgHom_rel K (Rel.algebraMap k)).trans ((mk K B I).commutes k)

lemma C_def (b : B) : C K B I b = mk K B I (FreeAlgebra.ι K (Sum.inl b)) := rfl
end MvNoncommPoly
end MultivariableGenerators

section MultivariableRing
variable (K B I : Type*) [CommSemiring K] [Ring B] [Algebra K B]

namespace MvNoncommPoly
/-- Ring structure on `MvNoncommPoly K B I` when the coefficient algebra $B$ is a ring. -/
instance instRing : Ring (MvNoncommPoly K B I) where
  toSemiring := instSemiring K B I
  neg p := C K B I (-1) * p
  sub p q := p + C K B I (-1) * q
  sub_eq_add_neg _ _ := rfl
  neg_add_cancel p := by
    calc C K B I (-1) * p + p = (C K B I (-1) + C K B I 1) * p := by rw [add_mul, map_one, one_mul]
      _ = C K B I (-1 + 1) * p := by rw [map_add]
      _ = 0 := by simp
  zsmul := fun z p ↦ match z with
    | Int.ofNat n => n • p
    | Int.negSucc n => C K B I (-1) * ((n + 1) • p)
  zsmul_zero' := zero_nsmul
  zsmul_succ' n p := succ_nsmul p n
  zsmul_neg' _ _ := rfl
  intCast := fun z ↦ match z with
    | Int.ofNat n => (n : MvNoncommPoly K B I)
    | Int.negSucc n => C K B I (-1) * ((n + 1 : ℕ) : MvNoncommPoly K B I)
  intCast_ofNat _ := rfl
  intCast_negSucc _ := rfl
end MvNoncommPoly
end MultivariableRing

private lemma endProd_noncomm_witness (K : Type*) [CommSemiring K] [Nontrivial K] :
    ∃ e₁ e₂ : Module.End K (K × K), e₁ * e₂ ≠ e₂ * e₁ := by
  refine ⟨(LinearMap.inl K K K).comp (LinearMap.fst K K K),
    (LinearMap.inl K K K).comp (LinearMap.snd K K K), fun h ↦ one_ne_zero (α := K) ?_⟩
  simpa only [mul_apply_eq_comp, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    LinearMap.inl_apply] using congr_arg (fun T : Module.End K (K × K) ↦ (T (0, 1)).1) h

section MultivariableLiftAndInduction
variable {K B I : Type*} [CommSemiring K] [Semiring B] [Algebra K B]

namespace MvNoncommPoly
variable (K B) in
/-- The $i$-th formal noncommutative indeterminate $X_i \in B\langle X_j : j \in I \rangle$. -/
def X (i : I) : MvNoncommPoly K B I := mk K B I (FreeAlgebra.ι K (Sum.inr i))

lemma X_def (i : I) : X K B i = mk K B I (FreeAlgebra.ι K (Sum.inr i)) := rfl

@[simp, grind =] lemma mk_iota_inl (b : B) : mk K B I (FreeAlgebra.ι K (Sum.inl b)) = C K B I b :=
  rfl

@[simp, grind =] lemma mk_iota_inr (i : I) : mk K B I (FreeAlgebra.ι K (Sum.inr i)) = X K B i :=
  rfl

/-- Universal property of `MvNoncommPoly K B I`: any $K$-algebra homomorphism $f_B : B \toₐ[K] A$
and family of elements $f_X : I \to A$ extend to a $K$-algebra homomorphism
`MvNoncommPoly K B I →ₐ[K] A`. -/
def lift {A : Type*} [Semiring A] [Algebra K A] (fB : B →ₐ[K] A) (fX : I → A) :
    MvNoncommPoly K B I →ₐ[K] A :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K (Sum.elim fB fX), by
      rintro _ _ (⟨b₁, b₂⟩ | ⟨b₁, b₂⟩ | ⟨⟩ | ⟨k⟩) <;>
        simp [map_add, map_mul, map_one, AlgHom.commutes]⟩

lemma lift_def {A : Type*} [Semiring A] [Algebra K A] (fB : B →ₐ[K] A) (fX : I → A) :
    (lift fB fX).comp (mk K B I) = FreeAlgebra.lift K (Sum.elim fB fX) := by
  ext y; exact RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

@[simp, grind =]
lemma lift_mk {A : Type*} [Semiring A] [Algebra K A] (fB : B →ₐ[K] A) (fX : I → A)
    (y : FreeAlgebra K (B ⊕ I)) :
    lift fB fX (mk K B I y) = FreeAlgebra.lift K (Sum.elim fB fX) y :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

@[simp, grind =]
lemma lift_C {A : Type*} [Semiring A] [Algebra K A] (fB : B →ₐ[K] A) (fX : I → A) (b : B) :
    lift fB fX (C K B I b) = fB b := by
  rw [C_def, lift_mk, FreeAlgebra.lift_ι_apply, Sum.elim_inl]

@[simp, grind =]
lemma lift_X {A : Type*} [Semiring A] [Algebra K A] (fB : B →ₐ[K] A) (fX : I → A) (i : I) :
    lift fB fX (X K B i) = fX i := by
  rw [X_def, lift_mk, FreeAlgebra.lift_ι_apply, Sum.elim_inr]

/-- Homomorphism extensionality for `MvNoncommPoly K B I`: two algebra homomorphisms out of
`MvNoncommPoly K B I` are equal if they agree on `C K B I b` for all $b \in B$ and on `X K B i` for
all $i \in I$. -/
@[ext]
theorem hom_ext {A : Type*} [Semiring A] [Algebra K A] {f g : MvNoncommPoly K B I →ₐ[K] A}
    (hB : ∀ b : B, f (C K B I b) = g (C K B I b))
    (hX : ∀ i : I, f (X K B i) = g (X K B i)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext s; rcases s with b | i
  · exact hB b
  · exact hX i

/-- Bundled universal property of `MvNoncommPoly K B I` identifying pairs `(fB, fX)` with
$K$-algebra homomorphisms `MvNoncommPoly K B I →ₐ[K] A`. -/
def liftEquiv {A : Type*} [Semiring A] [Algebra K A] :
    ((B →ₐ[K] A) × (I → A)) ≃ (MvNoncommPoly K B I →ₐ[K] A) where
  toFun p := lift p.1 p.2
  invFun f := (f.comp (C K B I), fun i ↦ f (X K B i))
  left_inv p :=
    Prod.ext (AlgHom.ext fun b ↦ lift_C p.1 p.2 b) (funext fun i ↦ lift_X p.1 p.2 i)
  right_inv f := hom_ext (fun b ↦ lift_C (f.comp (C K B I)) (fun i ↦ f (X K B i)) b)
    (fun i ↦ lift_X (f.comp (C K B I)) (fun j ↦ f (X K B j)) i)

@[simp, grind =]
lemma liftEquiv_apply {A : Type*} [Semiring A] [Algebra K A] (p : (B →ₐ[K] A) × (I → A)) :
    liftEquiv p = lift p.1 p.2 := rfl

@[simp, grind =]
lemma liftEquiv_symm_apply {A : Type*} [Semiring A] [Algebra K A]
    (f : MvNoncommPoly K B I →ₐ[K] A) :
    liftEquiv.symm f = (f.comp (C K B I), fun i ↦ f (X K B i)) := rfl

/-- Structural induction principle for `MvNoncommPoly K B I`: a property holding on all coefficient
images `C K B I b` and indeterminates `X K B i` and closed under addition and multiplication holds
everywhere on `MvNoncommPoly K B I`. -/
@[elab_as_elim]
theorem induction_on {motive : MvNoncommPoly K B I → Prop} (p : MvNoncommPoly K B I)
    (hC : ∀ b : B, motive (C K B I b)) (hX : ∀ i : I, motive (X K B i))
    (hadd : ∀ p q, motive p → motive q → motive (p + q))
    (hmul : ∀ p q, motive p → motive q → motive (p * q)) : motive p := by
  obtain ⟨y, rfl⟩ := mk_surjective K B I p
  induction y using FreeAlgebra.induction with
  | grade0 k =>
    have hk : mk K B I (algebraMap K _ k) = C K B I (algebraMap K B k) :=
      ((mk K B I).commutes k).trans ((C K B I).commutes k).symm
    rw [hk]; exact hC (algebraMap K B k)
  | grade1 s => rcases s with b | i; exacts [hC b, hX i]
  | add y₁ y₂ ih₁ ih₂ => rw [map_add]; exact hadd _ _ ih₁ ih₂
  | mul y₁ y₂ ih₁ ih₂ => rw [map_mul]; exact hmul _ _ ih₁ ih₂

/-- Subalgebra generation for `MvNoncommPoly K B I`: any $K$-subalgebra containing the coefficients
`C K B I b` and variables `X K B i` is the entire algebra $\top$. -/
theorem subalgebra_eq_top (S : Subalgebra K (MvNoncommPoly K B I)) (hB : ∀ b : B, C K B I b ∈ S)
    (hX : ∀ i : I, X K B i ∈ S) : S = ⊤ := by
  rw [eq_top_iff]; rintro p -
  exact induction_on p hB hX (fun _ _ hp hq ↦ S.add_mem hp hq) (fun _ _ hp hq ↦ S.mul_mem hp hq)

variable (K B I) in
/-- The coefficient embedding `MvNoncommPoly.C K B I : B →ₐ[K] MvNoncommPoly K B I` is injective,
since lifting the identity on $B$ and $0$ on $I$ provides a left inverse. -/
theorem C_injective : Function.Injective (C K B I) := by
  intro b₁ b₂ h
  simpa only [lift_C, AlgHom.id_apply] using
    congr_arg (lift (AlgHom.id K B) (fun _ : I ↦ (0 : B))) h

/-- Whenever the coefficient $K$-algebra $B$ is nontrivial, `MvNoncommPoly K B I` is nontrivial. -/
instance instNontrivial [Nontrivial B] : Nontrivial (MvNoncommPoly K B I) :=
  (C_injective K B I).nontrivial

variable (K B) in
/-- Over any nontrivial $K$-algebra $B$, every indeterminate `X K B i` in `MvNoncommPoly K B I` is
non-zero. -/
theorem X_ne_zero [Nontrivial B] (i : I) : X K B i ≠ 0 := by
  intro hX
  have h1 := congr_arg (lift (AlgHom.id K B) (fun _ : I ↦ (1 : B))) hX
  rw [lift_X, map_zero] at h1; exact one_ne_zero h1

variable (K B I) in
/-- Over any nontrivial $K$-algebra $B$, distinct indices map to distinct indeterminates in
`MvNoncommPoly K B I`. -/
theorem X_injective [Nontrivial B] : Function.Injective (X K B : I → MvNoncommPoly K B I) := by
  classical
  intro i j hij; by_contra hne
  have hlift := congr_arg (lift (AlgHom.id K B) (fun k : I ↦ if k = i then (1 : B) else 0)) hij
  simp only [lift_X, ↓reduceIte, Ne.symm hne] at hlift
  exact one_ne_zero hlift

variable (K) in
/-- Genuine non-commutativity witness: over any nontrivial commutative semiring $K$ and any two
distinct indices $i \ne j$ in $I$, the indeterminates $X_i$ and $X_j$ in `MvNoncommPoly K K I` do
not commute ($X_i X_j \ne X_j X_i$). -/
theorem mul_X_ne_comm [Nontrivial K] {i j : I} (hij : i ≠ j) :
    X K K i * X K K j ≠ X K K j * X K K i := by
  classical
  obtain ⟨e₁, e₂, hne⟩ := endProd_noncomm_witness K
  intro hcomm
  refine hne ?_
  simpa only [map_mul, lift_X, ↓reduceIte, hij.symm] using
    congr_arg (lift (Algebra.ofId K (Module.End K (K × K))) (fun k : I ↦ if k = i then e₁ else e₂))
      hcomm
end MvNoncommPoly
end MultivariableLiftAndInduction

section MultivariableBridges
namespace MvNoncommPoly
section FreeProductBridge
open scoped Bool
variable (K B I : Type u) [CommSemiring K] [Semiring B] [Algebra K B]

/-- Canonical $K$-algebra isomorphism identifying `MvNoncommPoly K B I` with the unital algebraic
free product $B *_{\mathrm{Alg}_K} K\langle I \rangle$ modeled via `LinearAlgebra.FreeProduct`. -/
@[no_expose]
noncomputable def freeProductAlgEquiv :
    MvNoncommPoly K B I ≃ₐ[K]
      LinearAlgebra.FreeProduct K (fun b : Bool ↦ cond b B (FreeAlgebra K I)) :=
  let F : Bool → Type u := fun b ↦ cond b B (FreeAlgebra K I)
  let toFunHom : MvNoncommPoly K B I →ₐ[K] LinearAlgebra.FreeProduct K F :=
    lift (LinearAlgebra.FreeProduct.ι K F true)
      (fun i ↦ LinearAlgebra.FreeProduct.ι K F false (FreeAlgebra.ι K i))
  let invMaps : {b : Bool} → F b →ₐ[K] MvNoncommPoly K B I :=
    fun {b} ↦ match b with | true => C K B I | false => FreeAlgebra.lift K (X K B)
  let invFunHom : LinearAlgebra.FreeProduct K F →ₐ[K] MvNoncommPoly K B I :=
    LinearAlgebra.FreeProduct.lift K F invMaps
  AlgEquiv.ofAlgHom toFunHom invFunHom
    (LinearAlgebra.FreeProduct.algHom_ext fun b x ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply, LinearAlgebra.FreeProduct.lift_ι_apply]
      cases b
      · change toFunHom (FreeAlgebra.lift K (X K B) x) = _
        induction x using FreeAlgebra.induction with
        | grade0 k =>
          rw [AlgHom.commutes, AlgHom.commutes]
          exact ((LinearAlgebra.FreeProduct.ι K F false).commutes k).symm
        | grade1 i => rw [FreeAlgebra.lift_ι_apply]; exact lift_X _ _ i
        | mul p q hp hq => rw [map_mul, map_mul, hp, hq, map_mul]
        | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
      · exact lift_C _ _ x)
    (hom_ext
      (fun b ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply]
        change invFunHom (toFunHom (C K B I b)) = C K B I b
        rw [lift_C, LinearAlgebra.FreeProduct.lift_ι_apply])
      (fun i ↦ by
        rw [AlgHom.comp_apply, AlgHom.id_apply]
        change invFunHom (toFunHom (X K B i)) = X K B i
        rw [lift_X, LinearAlgebra.FreeProduct.lift_ι_apply]
        exact FreeAlgebra.lift_ι_apply (X K B) i))

@[simp, grind =] lemma freeProductAlgEquiv_C (b : B) :
    freeProductAlgEquiv K B I (C K B I b) =
      LinearAlgebra.FreeProduct.ι K (fun c : Bool ↦ cond c B (FreeAlgebra K I)) true b :=
  lift_C _ _ b

@[simp, grind =] lemma freeProductAlgEquiv_X (i : I) :
    freeProductAlgEquiv K B I (X K B i) =
      LinearAlgebra.FreeProduct.ι K (fun c : Bool ↦ cond c B (FreeAlgebra K I)) false
        (FreeAlgebra.ι K i) := lift_X _ _ i

@[simp, grind =] lemma freeProductAlgEquiv_symm_ι_true (b : B) :
    (freeProductAlgEquiv K B I).symm
      (LinearAlgebra.FreeProduct.ι K (fun c : Bool ↦ cond c B (FreeAlgebra K I)) true b) =
        C K B I b :=
  (freeProductAlgEquiv K B I).symm_apply_eq.mpr (freeProductAlgEquiv_C K B I b).symm

@[simp, grind =] lemma freeProductAlgEquiv_symm_ι_false_ι (i : I) :
    (freeProductAlgEquiv K B I).symm
      (LinearAlgebra.FreeProduct.ι K (fun c : Bool ↦ cond c B (FreeAlgebra K I)) false
        (FreeAlgebra.ι K i)) = X K B i :=
  (freeProductAlgEquiv K B I).symm_apply_eq.mpr (freeProductAlgEquiv_X K B I i).symm
end FreeProductBridge

section ScalarBridge
variable (K I : Type*) [CommSemiring K]

/-- Canonical $K$-algebra isomorphism identifying `MvNoncommPoly K K I` with `FreeAlgebra K I` when
the coefficient algebra is the scalar semiring $K$ itself. -/
def scalarAlgEquivFreeAlgebra : MvNoncommPoly K K I ≃ₐ[K] FreeAlgebra K I :=
  AlgEquiv.ofAlgHom
    (lift (Algebra.ofId K (FreeAlgebra K I)) (FreeAlgebra.ι K))
    (FreeAlgebra.lift K (X K K))
    (FreeAlgebra.hom_ext <| funext fun i ↦ by simp)
    (hom_ext
      (fun k ↦ by
        have hk : C K K I k = algebraMap K (MvNoncommPoly K K I) k := (C K K I).commutes k
        rw [AlgHom.comp_apply, AlgHom.id_apply, hk, AlgHom.commutes, AlgHom.commutes])
      (fun i ↦ by simp))

lemma scalarAlgEquivFreeAlgebra_def :
    (scalarAlgEquivFreeAlgebra K I).toAlgHom =
      lift (Algebra.ofId K (FreeAlgebra K I)) (FreeAlgebra.ι K) := rfl

@[simp, grind =] lemma scalarAlgEquivFreeAlgebra_C (k : K) :
    scalarAlgEquivFreeAlgebra K I (C K K I k) = algebraMap K (FreeAlgebra K I) k := lift_C _ _ k

@[simp, grind =] lemma scalarAlgEquivFreeAlgebra_X (i : I) :
    scalarAlgEquivFreeAlgebra K I (X K K i) = FreeAlgebra.ι K i := lift_X _ _ i

@[simp, grind =] lemma scalarAlgEquivFreeAlgebra_symm_ι (i : I) :
    (scalarAlgEquivFreeAlgebra K I).symm (FreeAlgebra.ι K i) = X K K i :=
  FreeAlgebra.lift_ι_apply (X K K) i
end ScalarBridge
end MvNoncommPoly
end MultivariableBridges

section SingleVariableNoncommPoly
variable (K B : Type*) [CommSemiring K] [Semiring B] [Algebra K B]

/-- The single-variable noncommutative operator polynomial algebra $B\langle X \rangle$ with
coefficients in $B$. -/
abbrev NoncommPoly : Type _ := MvNoncommPoly K B Unit

namespace NoncommPoly
/-- Coefficient embedding $C : B \to_{\mathrm{Alg}_K} B\langle X \rangle$. -/
def C : B →ₐ[K] NoncommPoly K B := MvNoncommPoly.C K B Unit

/-- The formal indeterminate $X \in B\langle X \rangle$. -/
def X : NoncommPoly K B := MvNoncommPoly.X K B ()

lemma C_def : C K B = MvNoncommPoly.C K B Unit := rfl

lemma X_def : X K B = MvNoncommPoly.X K B () := rfl

variable {K B}

/-- Universal lift out of $B\langle X \rangle$: given $f_B : B \toₐ[K] A$ and $x \in A$, there is a
unique $K$-algebra homomorphism sending $b \mapsto f_B(b)$ and $X \mapsto x$. -/
def lift {A : Type*} [Semiring A] [Algebra K A] (fB : B →ₐ[K] A) (x : A) :
    NoncommPoly K B →ₐ[K] A :=
  MvNoncommPoly.lift fB (fun _ ↦ x)

lemma lift_def {A : Type*} [Semiring A] [Algebra K A] (fB : B →ₐ[K] A) (x : A) :
    lift fB x = MvNoncommPoly.lift fB (fun _ : Unit ↦ x) := rfl

@[simp, grind =] lemma lift_C {A : Type*} [Semiring A] [Algebra K A] (fB : B →ₐ[K] A) (x : A)
    (b : B) : lift fB x (C K B b) = fB b := MvNoncommPoly.lift_C fB (fun _ ↦ x) b

@[simp, grind =] lemma lift_X {A : Type*} [Semiring A] [Algebra K A] (fB : B →ₐ[K] A) (x : A) :
    lift fB x (X K B) = x := MvNoncommPoly.lift_X fB (fun _ ↦ x) ()

/-- Homomorphism extensionality for `NoncommPoly K B`. -/
@[ext]
theorem hom_ext {A : Type*} [Semiring A] [Algebra K A] {f g : NoncommPoly K B →ₐ[K] A}
    (hB : ∀ b : B, f (C K B b) = g (C K B b)) (hX : f (X K B) = g (X K B)) : f = g :=
  MvNoncommPoly.hom_ext hB (fun () ↦ hX)

/-- Bundled universal property of `NoncommPoly K B` identifying pairs `(fB, x)` with $K$-algebra
homomorphisms `NoncommPoly K B →ₐ[K] A`. -/
def liftEquiv {A : Type*} [Semiring A] [Algebra K A] :
    ((B →ₐ[K] A) × A) ≃ (NoncommPoly K B →ₐ[K] A) where
  toFun p := lift p.1 p.2
  invFun f := (f.comp (C K B), f (X K B))
  left_inv p := Prod.ext (AlgHom.ext fun b ↦ lift_C p.1 p.2 b) (lift_X p.1 p.2)
  right_inv f := hom_ext (fun b ↦ lift_C (f.comp (C K B)) (f (X K B)) b)
    (lift_X (f.comp (C K B)) (f (X K B)))

@[simp, grind =]
lemma liftEquiv_apply {A : Type*} [Semiring A] [Algebra K A] (p : (B →ₐ[K] A) × A) :
    liftEquiv p = lift p.1 p.2 := rfl

@[simp, grind =]
lemma liftEquiv_symm_apply {A : Type*} [Semiring A] [Algebra K A] (f : NoncommPoly K B →ₐ[K] A) :
    liftEquiv.symm f = (f.comp (C K B), f (X K B)) := rfl

/-- Subalgebra generation for `NoncommPoly K B`: any $K$-subalgebra containing all coefficients
`C K B b` and the indeterminate `X K B` equals $\top$. -/
theorem subalgebra_eq_top (S : Subalgebra K (NoncommPoly K B)) (hB : ∀ b : B, C K B b ∈ S)
    (hX : X K B ∈ S) : S = ⊤ :=
  MvNoncommPoly.subalgebra_eq_top S hB (fun () ↦ hX)

variable (K B) in
/-- The coefficient embedding `NoncommPoly.C K B : B →ₐ[K] NoncommPoly K B` is injective. -/
theorem C_injective : Function.Injective (C K B) := MvNoncommPoly.C_injective K B Unit

variable (K B) in
/-- Over any nontrivial $K$-algebra $B$, the indeterminate `X K B` in `NoncommPoly K B` is
non-zero. -/
theorem X_ne_zero [Nontrivial B] : X K B ≠ 0 := MvNoncommPoly.X_ne_zero K B ()

variable (K) in
/-- Genuine operator-coefficient non-commutativity witness: over any nontrivial commutative
semiring $K$, there exists a coefficient operator $b \in \mathrm{End}_K(K \times K)$ that does not
commute with the indeterminate $X$ in `NoncommPoly K (Module.End K (K × K))`. -/
theorem C_mul_X_ne_X_mul_C [Nontrivial K] :
    ∃ b : Module.End K (K × K),
      C K (Module.End K (K × K)) b * X K (Module.End K (K × K)) ≠
        X K (Module.End K (K × K)) * C K (Module.End K (K × K)) b := by
  obtain ⟨b, x, hne⟩ := endProd_noncomm_witness K
  refine ⟨b, fun hcomm ↦ hne ?_⟩
  simpa only [map_mul, lift_C, lift_X, AlgHom.id_apply] using
    congr_arg (lift (AlgHom.id K _) x) hcomm
end NoncommPoly
end SingleVariableNoncommPoly

section StarNoncommPoly
variable {K B I : Type*} [CommSemiring K] [Semiring B] [Algebra K B] [StarRing K] [StarRing B]
  [StarModule K B]

namespace MvNoncommPoly
/-- Coefficient star map $b \mapsto \mathrm{op}(C(b^*))$ as a $K$-algebra homomorphism
$B \to_{\mathrm{Alg}_K} \mathrm{ConjOp}(\mathrm{MvNoncommPoly}\ K\ B\ I)$. -/
def starCoeffHom : B →ₐ[K] ConjOp (MvNoncommPoly K B I) :=
  (ConjOp.map (C K B I)).comp (ConjOp.starAlgEquiv K B).toAlgEquiv.toAlgHom

lemma starCoeffHom_def :
    (starCoeffHom : B →ₐ[K] ConjOp (MvNoncommPoly K B I)) =
      (ConjOp.map (C K B I)).comp (ConjOp.starAlgEquiv K B).toAlgEquiv.toAlgHom := rfl

@[simp, grind =] lemma starCoeffHom_apply (b : B) :
    starCoeffHom (I := I) b = ConjOp.op (C K B I (star b)) := rfl

/-- The involution on `MvNoncommPoly K B I` bundled as a $K$-algebra homomorphism into
`ConjOp (MvNoncommPoly K B I)`. -/
def starConjHom : MvNoncommPoly K B I →ₐ[K] ConjOp (MvNoncommPoly K B I) :=
  lift starCoeffHom (fun i : I ↦ ConjOp.op (X K B i))

lemma starConjHom_def :
    (starConjHom : MvNoncommPoly K B I →ₐ[K] ConjOp (MvNoncommPoly K B I)) =
      lift starCoeffHom (fun i : I ↦ ConjOp.op (X K B i)) := rfl

@[simp, grind =] lemma starConjHom_C (b : B) :
    starConjHom (C K B I b) = ConjOp.op (C K B I (star b)) := lift_C _ _ b

@[simp, grind =] lemma starConjHom_X (i : I) :
    starConjHom (X K B i) = ConjOp.op (X K B i) := lift_X _ _ i

/-- Star operation on `MvNoncommPoly K B I` defined via `MvNoncommPoly.starConjHom`. -/
instance instStar : Star (MvNoncommPoly K B I) where
  star p := ConjOp.unop (starConjHom p)

lemma star_def (p : MvNoncommPoly K B I) : star p = ConjOp.unop (starConjHom p) := rfl

/-- Natural $*$-semiring structure on $B\langle X_i : i \in I \rangle$ with $X_i^* = X_i$ and
$(C(b))^* = C(b^*)$ for $b \in B$. -/
instance instStarRing : StarRing (MvNoncommPoly K B I) where
  star_involutive p := by
    rw [star_def, star_def]
    induction p using induction_on with
    | hC b => simp [star_star]
    | hX i => simp
    | hadd p q hp hq => simp [map_add, hp, hq]
    | hmul p q hp hq => simp [map_mul, hp, hq]
  star_mul p q := by rw [star_def, star_def, star_def, map_mul, ConjOp.unop_mul]
  star_add p q := by rw [star_def, star_def, star_def, map_add, ConjOp.unop_add]

/-- Natural conjugate-linear `StarModule K` structure on $B\langle X_i : i \in I \rangle$. -/
instance instStarModule : StarModule K (MvNoncommPoly K B I) where
  star_smul k p := by rw [star_def, star_def, map_smul, ConjOp.unop_smul]

@[simp, grind =] lemma star_C (b : B) : star (C K B I b) = C K B I (star b) := by
  rw [star_def, starConjHom_C, ConjOp.unop_op]

@[simp, grind =] lemma star_X (i : I) : star (X K B i) = X K B i := by
  rw [star_def, starConjHom_X, ConjOp.unop_op]

variable (K B) in
/-- Every indeterminate `X K B i` satisfies `IsSelfAdjoint` in `MvNoncommPoly K B I`. -/
lemma isSelfAdjoint_X (i : I) : IsSelfAdjoint (X K B i) := star_X i

/-- If $f_B : B \toₐ[K] A$ preserves `star` and each $f_X(i) \in A$ is self-adjoint, then
`MvNoncommPoly.lift fB fX` preserves `star`. -/
theorem lift_star {A : Type*} [Semiring A] [Algebra K A] [StarRing A] (fB : B →ₐ[K] A)
    (fX : I → A) (hfB : ∀ b : B, fB (star b) = star (fB b)) (hfX : ∀ i : I, star (fX i) = fX i)
    (p : MvNoncommPoly K B I) : lift fB fX (star p) = star (lift fB fX p) := by
  induction p using induction_on with
  | hC b => rw [star_C, lift_C, lift_C, hfB]
  | hX i => rw [star_X, lift_X, hfX]
  | hadd p q hp hq => rw [star_add, map_add, map_add, hp, hq, star_add]
  | hmul p q hp hq => rw [star_mul, map_mul, map_mul, hp, hq, star_mul]

/-- Universal $*$-algebra lift (`StarAlgHom`) out of `MvNoncommPoly K B I`: a $*$-algebra
homomorphism $f_B : B \to_{\star\mathrm{Alg}_K} A$ and a family of self-adjoint elements
$f_X : I \to A$ extend uniquely to $B\langle X_i : i \in I \rangle \to_{\star\mathrm{Alg}_K} A$. -/
def liftStarAlgHom {A : Type*} [Semiring A] [Algebra K A] [StarRing A]
    (fB : B →⋆ₐ[K] A) (fX : I → A) (hfX : ∀ i : I, IsSelfAdjoint (fX i)) :
    MvNoncommPoly K B I →⋆ₐ[K] A :=
  { lift fB.toAlgHom fX with
    map_star' p := lift_star fB.toAlgHom fX (fun b ↦ map_star fB b) (fun i ↦ (hfX i).star_eq) p }

lemma liftStarAlgHom_def {A : Type*} [Semiring A] [Algebra K A] [StarRing A]
    (fB : B →⋆ₐ[K] A) (fX : I → A) (hfX : ∀ i : I, IsSelfAdjoint (fX i))
    (p : MvNoncommPoly K B I) : liftStarAlgHom fB fX hfX p = lift fB.toAlgHom fX p := rfl

@[simp, grind =] lemma liftStarAlgHom_C {A : Type*} [Semiring A] [Algebra K A] [StarRing A]
    (fB : B →⋆ₐ[K] A) (fX : I → A) (hfX : ∀ i : I, IsSelfAdjoint (fX i)) (b : B) :
    liftStarAlgHom fB fX hfX (C K B I b) = fB b := lift_C fB.toAlgHom fX b

@[simp, grind =] lemma liftStarAlgHom_X {A : Type*} [Semiring A] [Algebra K A] [StarRing A]
    (fB : B →⋆ₐ[K] A) (fX : I → A) (hfX : ∀ i : I, IsSelfAdjoint (fX i)) (i : I) :
    liftStarAlgHom fB fX hfX (X K B i) = fX i := lift_X fB.toAlgHom fX i

/-- Extensionality for $*$-algebra homomorphisms (`StarAlgHom`) out of `MvNoncommPoly K B I`. -/
@[ext]
theorem starAlgHom_ext {A : Type*} [Semiring A] [Algebra K A] [StarRing A]
    {f g : MvNoncommPoly K B I →⋆ₐ[K] A}
    (hB : ∀ b : B, f (C K B I b) = g (C K B I b))
    (hX : ∀ i : I, f (X K B i) = g (X K B i)) : f = g := by
  have halg : f.toAlgHom = g.toAlgHom := hom_ext hB hX
  ext p; exact AlgHom.congr_fun halg p

/-- Bundled universal property of `MvNoncommPoly K B I` in the category of unital $*$-algebras,
identifying pairs `(fB, ⟨fX, hfX⟩)` with unital $*$-algebra homomorphisms
`MvNoncommPoly K B I →⋆ₐ[K] A`. -/
def liftStarAlgHomEquiv {A : Type*} [Semiring A] [Algebra K A] [StarRing A] :
    ((B →⋆ₐ[K] A) × {fX : I → A // ∀ i, IsSelfAdjoint (fX i)}) ≃
      (MvNoncommPoly K B I →⋆ₐ[K] A) where
  toFun p := liftStarAlgHom p.1 p.2.1 p.2.2
  invFun f :=
    (f.comp { C K B I with map_star' := fun b ↦ (star_C b).symm },
      ⟨fun i ↦ f (X K B i), fun i ↦ (isSelfAdjoint_X K B i).map f⟩)
  left_inv p :=
    Prod.ext (StarAlgHom.ext fun b ↦ liftStarAlgHom_C p.1 p.2.1 p.2.2 b)
      (Subtype.ext <| funext fun i ↦ liftStarAlgHom_X p.1 p.2.1 p.2.2 i)
  right_inv f := by
    let fB : B →⋆ₐ[K] A := f.comp { C K B I with map_star' := fun c ↦ (star_C c).symm }
    exact starAlgHom_ext (fun b ↦ liftStarAlgHom_C fB (fun i ↦ f (X K B i)) _ b)
      (fun i ↦ liftStarAlgHom_X fB (fun j ↦ f (X K B j)) _ i)

@[simp, grind =]
lemma liftStarAlgHomEquiv_apply {A : Type*} [Semiring A] [Algebra K A] [StarRing A]
    (p : (B →⋆ₐ[K] A) × {fX : I → A // ∀ i, IsSelfAdjoint (fX i)}) :
    liftStarAlgHomEquiv p = liftStarAlgHom p.1 p.2.1 p.2.2 := rfl

@[simp, grind =]
lemma liftStarAlgHomEquiv_symm_fst_apply {A : Type*} [Semiring A] [Algebra K A] [StarRing A]
    (f : MvNoncommPoly K B I →⋆ₐ[K] A) (b : B) :
    (liftStarAlgHomEquiv.symm f).1 b = f (C K B I b) := rfl

@[simp, grind =]
lemma liftStarAlgHomEquiv_symm_snd_coe {A : Type*} [Semiring A] [Algebra K A] [StarRing A]
    (f : MvNoncommPoly K B I →⋆ₐ[K] A) :
    ((liftStarAlgHomEquiv.symm f).2 : I → A) = fun i ↦ f (X K B i) := rfl
end MvNoncommPoly

namespace NoncommPoly
@[simp, grind =] lemma star_C (b : B) : star (C K B b) = C K B (star b) := MvNoncommPoly.star_C b

@[simp, grind =] lemma star_X : star (X K B) = X K B := MvNoncommPoly.star_X ()

variable (K B) in
/-- The indeterminate `X K B` in `NoncommPoly K B` satisfies `IsSelfAdjoint`. -/
lemma isSelfAdjoint_X : IsSelfAdjoint (X K B) := star_X

/-- If $f_B : B \toₐ[K] A$ preserves `star` and $x \in A$ is self-adjoint ($x^* = x$), then
`NoncommPoly.lift fB x` preserves `star`. -/
theorem lift_star {A : Type*} [Semiring A] [Algebra K A] [StarRing A] (fB : B →ₐ[K] A) (x : A)
    (hfB : ∀ b : B, fB (star b) = star (fB b)) (hx : star x = x) (p : NoncommPoly K B) :
    lift fB x (star p) = star (lift fB x p) :=
  MvNoncommPoly.lift_star fB (fun _ ↦ x) hfB (fun _ ↦ hx) p

/-- Universal $*$-algebra lift (`StarAlgHom`) out of `NoncommPoly K B`: a $*$-algebra homomorphism
$f_B : B \to_{\star\mathrm{Alg}_K} A$ and a self-adjoint element $x \in A$ extend uniquely to
$B\langle X \rangle \to_{\star\mathrm{Alg}_K} A$. -/
def liftStarAlgHom {A : Type*} [Semiring A] [Algebra K A] [StarRing A]
    (fB : B →⋆ₐ[K] A) (x : A) (hx : IsSelfAdjoint x) : NoncommPoly K B →⋆ₐ[K] A :=
  MvNoncommPoly.liftStarAlgHom fB (fun _ ↦ x) (fun _ ↦ hx)

lemma liftStarAlgHom_def {A : Type*} [Semiring A] [Algebra K A] [StarRing A]
    (fB : B →⋆ₐ[K] A) (x : A) (hx : IsSelfAdjoint x) :
    liftStarAlgHom fB x hx = MvNoncommPoly.liftStarAlgHom fB (fun _ ↦ x) (fun _ ↦ hx) := rfl

@[simp, grind =] lemma liftStarAlgHom_C {A : Type*} [Semiring A] [Algebra K A] [StarRing A]
    (fB : B →⋆ₐ[K] A) (x : A) (hx : IsSelfAdjoint x) (b : B) :
    liftStarAlgHom fB x hx (C K B b) = fB b :=
  MvNoncommPoly.liftStarAlgHom_C fB (fun _ ↦ x) (fun _ ↦ hx) b

@[simp, grind =] lemma liftStarAlgHom_X {A : Type*} [Semiring A] [Algebra K A] [StarRing A]
    (fB : B →⋆ₐ[K] A) (x : A) (hx : IsSelfAdjoint x) :
    liftStarAlgHom fB x hx (X K B) = x :=
  MvNoncommPoly.liftStarAlgHom_X fB (fun _ ↦ x) (fun _ ↦ hx) ()

/-- Extensionality for $*$-algebra homomorphisms (`StarAlgHom`) out of `NoncommPoly K B`. -/
@[ext]
theorem starAlgHom_ext {A : Type*} [Semiring A] [Algebra K A] [StarRing A]
    {f g : NoncommPoly K B →⋆ₐ[K] A}
    (hB : ∀ b : B, f (C K B b) = g (C K B b)) (hX : f (X K B) = g (X K B)) : f = g :=
  MvNoncommPoly.starAlgHom_ext hB (fun () ↦ hX)
end NoncommPoly
end StarNoncommPoly

section MatrixWitnesses
namespace NoncommPoly
private def upperTriangularWitness : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Domain-authentic positive witness on `NoncommPoly ℤ (Matrix (Fin 2) (Fin 2) ℤ)`: for the
non-self-adjoint elementary matrix $A = E_{01}$, the symmetrized operator polynomial
$C(A)\,X + X\,C(A^*)$ is both non-zero and self-adjoint. -/
theorem exists_ne_zero_isSelfAdjoint_matrix_int :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ,
      let M := Matrix (Fin 2) (Fin 2) ℤ
      let p : NoncommPoly ℤ M := C ℤ M A * X ℤ M + X ℤ M * C ℤ M (star A)
      p ≠ 0 ∧ IsSelfAdjoint p := by
  refine ⟨upperTriangularWitness, ?_, ?_⟩
  · intro hp
    have hev := congrFun (congrFun
      (congrArg (lift (AlgHom.id ℤ (Matrix (Fin 2) (Fin 2) ℤ)) 1) hp) 0) 1
    simp [upperTriangularWitness] at hev
  · rw [IsSelfAdjoint, star_add, star_mul, star_mul, star_X, star_C, star_C, star_star, add_comm]

/-- Domain-authentic negative witness on `NoncommPoly ℤ (Matrix (Fin 2) (Fin 2) ℤ)`: for the
elementary matrix $A = E_{01}$, the operator polynomial $C(A)\,X$ is not self-adjoint. -/
theorem exists_not_isSelfAdjoint_matrix_int :
    ∃ A : Matrix (Fin 2) (Fin 2) ℤ,
      ¬ IsSelfAdjoint (C ℤ (Matrix (Fin 2) (Fin 2) ℤ) A * X ℤ (Matrix (Fin 2) (Fin 2) ℤ)) := by
  refine ⟨upperTriangularWitness, fun h ↦ ?_⟩
  have hev := congrFun (congrFun
    (congrArg (liftStarAlgHom (StarAlgHom.id ℤ (Matrix (Fin 2) (Fin 2) ℤ)) 1
      (IsSelfAdjoint.one _)) h.star_eq) 1) 0
  simp [upperTriangularWitness] at hev
end NoncommPoly
end MatrixWitnesses
