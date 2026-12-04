module

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssoc.Novikov
public import PaperLib.Algebra.NonAssoc.NovikovPoisson
public import PaperLib.Algebra.NonAssociative.DeltaDerivation.Basic
public import PaperLib.Algebra.TransposedPoisson.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Derivative

/-!
# Transposed Novikov–Poisson Algebras, Equivalences, Half-Derivations, and Ideal Theory

Coordinate-free `R`-bilinear foundations for transposed Novikov–Poisson algebras over an arbitrary
commutative ring `R`, connecting them to canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`NovikovPoisson.IsCommAssocBilin`, `NovikovPoisson.IsLeftNovikovBilin`,
`NovikovPoisson.IsNovikovPoissonBilin`, `NovikovPoisson.tensorCdot`, `LeftNovikovRing`,
`LeftNovikovAlgebra`, `RightNovikovRing`, `RightNovikovAlgebra`, `NonUnitalCommRing`,
`LinearMap.IsTransposedPoissonBracket`, `NonAssocRing.IsCentroidMap`,
`NonAssocRing.IsDeltaDerivation`, `NonAssocAlgebra.annihilator`, `NonAssocAlgebra.squareSubmodule`,
`NonAssocAlgebra.IsTwoSidedIdealSubmodule`, `NonAssocAlgebra.IsSimple`, and `LaurentPolynomial`).

All definitions and theorems are proved under standard Lean axioms.

## Main declarations

- `NovikovPoisson.IsCommAssocBilin.nonUnitalCommRing`, `NovikovPoisson.isCommAssocBilin_mul`,
  `NovikovPoisson.IsLeftNovikovBilin.left_symm`,
  `NovikovPoisson.IsLeftNovikovBilin.leftNovikovRing`,
  `NovikovPoisson.IsLeftNovikovBilin.leftNovikovAlgebra`,
  `NovikovPoisson.isNovikovPoissonBilin_iff_sub_comm`: algebraic ring/algebra bridges on
  `LinearMap.BilinAlg` and alternative commutator-form characterization of Novikov–Poisson pairs.
- `TransposedNovikovPoisson.Equiv`: bundled `R`-linear equivalences preserving a pair of
  `R`-bilinear multiplications, with `EquivLike`, reflexivity, symmetry, and transitivity.
- `TransposedNovikovPoisson.IsRightNovikovBilin`,
  `TransposedNovikovPoisson.IsTransposedNovikovPoisson`,
  `TransposedNovikovPoisson.IsTrivialTransposedNovikovPoisson`,
  `TransposedNovikovPoisson.IsTransposedPoissonPair`,
  `TransposedNovikovPoisson.IsRightDiffNovikovPoisson`,
  `TransposedNovikovPoisson.IsDiffNovikovPoisson`,
  `TransposedNovikovPoisson.IsBilinCentroid`: core bilinear algebra predicates and bridges to
  `RightNovikovRing`, `RightNovikovAlgebra`, `LinearMap.IsTransposedPoissonBracket`, and
  `NonAssocRing.IsCentroidMap`.
- `TransposedNovikovPoisson.tensorLieBracket`, `TransposedNovikovPoisson.rightDiffMulOfDerivation`,
  `TransposedNovikovPoisson.laurentRightDiffMul`, `TransposedNovikovPoisson.laurentDot`,
  `TransposedNovikovPoisson.laurentNovikovBracket`,
  `TransposedNovikovPoisson.derivationNovikovBracket`,
  `TransposedNovikovPoisson.leftKantorProduct`, `TransposedNovikovPoisson.rescaleBilin`,
  `TransposedNovikovPoisson.deformCirc`: tensor-product, Laurent affinization, derivation-twisted,
  Kantor-product, rescaling, and linear deformation constructions.
- `TransposedNovikovPoisson.IsHalfDerivation`, `TransposedNovikovPoisson.IsTrivialHalfDerivation`,
  `TransposedNovikovPoisson.IsNontrivialHalfDerivation`: half-derivations and bridges to
  `NonAssocRing.IsDeltaDerivation` at `⅟2` and `2⁻¹`.
- `TransposedNovikovPoisson.leftAnnihilatorSubmodule`,
  `TransposedNovikovPoisson.rightAnnihilatorSubmodule`,
  `TransposedNovikovPoisson.annihilatorSubmodule`, `TransposedNovikovPoisson.IsIdealBilin`,
  `TransposedNovikovPoisson.bilinSquareSubmodule`, `TransposedNovikovPoisson.IsSimpleBilin`,
  `TransposedNovikovPoisson.IsTransposedNovikovPoissonIdeal`,
  `TransposedNovikovPoisson.IsSimpleTransposedNovikovPoisson`,
  `TransposedNovikovPoisson.IsTransposedQuasiIdeal`: subset annihilators, ideals, simplicity, and
  transposed quasi-ideals.
-/

public section

/-! ### 1. Bridges on `NovikovPoisson` bilinear predicates -/

namespace NovikovPoisson

section Bridges

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Canonical `NonUnitalCommRing` structure on `LinearMap.BilinAlg dot` induced by
`IsCommAssocBilin dot`. -/
@[expose, instance_reducible]
def IsCommAssocBilin.nonUnitalCommRing {dot : A →ₗ[R] A →ₗ[R] A} (h : IsCommAssocBilin dot) :
    NonUnitalCommRing (LinearMap.BilinAlg dot) where
  mul_assoc x y z := LinearMap.BilinAlg.ext (h.assoc x.val y.val z.val)
  mul_comm x y := LinearMap.BilinAlg.ext (h.comm x.val y.val)

/-- Every non-unital commutative `R`-algebra has a commutative associative multiplication map
`LinearMap.mul R C`. -/
theorem isCommAssocBilin_mul {C : Type*} [NonUnitalCommRing C] [Module R C]
    [IsScalarTower R C C] [SMulCommClass R C C] :
    IsCommAssocBilin (LinearMap.mul R C) :=
  ⟨fun x y ↦ mul_comm x y, fun x y z ↦ mul_assoc x y z⟩

/-- Left-symmetry of the associator for a left Novikov `R`-bilinear multiplication `circ`. -/
theorem IsLeftNovikovBilin.left_symm {circ : A →ₗ[R] A →ₗ[R] A} (h : IsLeftNovikovBilin circ)
    (x y z : A) :
    circ (circ x y) z - circ x (circ y z) = circ (circ y x) z - circ y (circ x z) :=
  h.assoc_symm x y z

/-- Canonical `LeftNovikovRing` instance on `LinearMap.BilinAlg circ` induced by
`IsLeftNovikovBilin circ`. -/
@[expose, instance_reducible]
def IsLeftNovikovBilin.leftNovikovRing {circ : A →ₗ[R] A →ₗ[R] A} (h : IsLeftNovikovBilin circ) :
    LeftNovikovRing (LinearMap.BilinAlg circ) :=
  instLeftNovikovRingBilinAlg h

/-- Canonical `LeftNovikovAlgebra` instance on `LinearMap.BilinAlg circ` induced by
`IsLeftNovikovBilin circ`. -/
@[expose, instance_reducible]
def IsLeftNovikovBilin.leftNovikovAlgebra {circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsLeftNovikovBilin circ) :
    @LeftNovikovAlgebra R (LinearMap.BilinAlg circ) _ h.leftNovikovRing :=
  instLeftNovikovAlgebraBilinAlg h

/-- Equivalence between `IsNovikovPoissonBilin dot circ` and its commutator-difference form
`dot (circ x y) z - dot (circ y x) z = circ x (dot y z) - circ y (dot x z)`. -/
theorem isNovikovPoissonBilin_iff_sub_comm {dot circ : A →ₗ[R] A →ₗ[R] A} :
    IsNovikovPoissonBilin dot circ ↔
      IsCommAssocBilin dot ∧ IsLeftNovikovBilin circ ∧
        (∀ x y z : A, circ (dot x y) z = dot x (circ y z)) ∧
        (∀ x y z : A, dot (circ x y) z - dot (circ y x) z =
          circ x (dot y z) - circ y (dot x z)) := by
  rw [isNovikovPoissonBilin_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact forall₃_congr fun _ _ _ ↦ sub_eq_sub_iff_sub_eq_sub

end Bridges

end NovikovPoisson

namespace TransposedNovikovPoisson

/-! ### 2. Bundled isomorphisms of bilinear-operation pairs -/

/-- Bundled `R`-linear isomorphism between pairs of `R`-bilinear operations `(dot₁, circ₁)` on `A`
and `(dot₂, circ₂)` on `B`. -/
@[ext]
structure Equiv {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (dot₁ circ₁ : A →ₗ[R] A →ₗ[R] A) (dot₂ circ₂ : B →ₗ[R] B →ₗ[R] B) extends A ≃ₗ[R] B where
  /-- Preservation of the first bilinear operation `dot`. -/
  map_dot' : ∀ x y : A, toFun (dot₁ x y) = dot₂ (toFun x) (toFun y)
  /-- Preservation of the second bilinear operation `circ`. -/
  map_circ' : ∀ x y : A, toFun (circ₁ x y) = circ₂ (toFun x) (toFun y)

namespace Equiv

section API

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  {dot₁ circ₁ : A →ₗ[R] A →ₗ[R] A} {dot₂ circ₂ : B →ₗ[R] B →ₗ[R] B}

/-- Canonical `EquivLike` instance for `TransposedNovikovPoisson.Equiv`. -/
instance instEquivLike :
    EquivLike (Equiv dot₁ circ₁ dot₂ circ₂) A B where
  coe f := f.toFun
  inv f := f.invFun
  left_inv f := f.left_inv
  right_inv f := f.right_inv
  coe_injective' f g h₁ _ := by
    cases f
    cases g
    congr
    exact LinearEquiv.coe_injective h₁

/-- Coercing the underlying `LinearEquiv` agrees with applying `TransposedNovikovPoisson.Equiv`. -/
@[simp, grind =]
theorem coe_toLinearEquiv (e : Equiv dot₁ circ₁ dot₂ circ₂) :
    (e.toLinearEquiv : A → B) = e :=
  rfl

/-- Function coercion of `TransposedNovikovPoisson.Equiv.mk` reduces to the underlying
`LinearEquiv`. -/
@[simp]
theorem coe_mk (f : A ≃ₗ[R] B)
    (hdot : ∀ x y : A, f (dot₁ x y) = dot₂ (f x) (f y))
    (hcirc : ∀ x y : A, f (circ₁ x y) = circ₂ (f x) (f y)) :
    (Equiv.mk f hdot hcirc : A → B) = f :=
  rfl

/-- A `TransposedNovikovPoisson.Equiv` preserves the first bilinear operation `dot`. -/
@[simp]
theorem map_dot (e : Equiv dot₁ circ₁ dot₂ circ₂) (x y : A) :
    e (dot₁ x y) = dot₂ (e x) (e y) :=
  e.map_dot' x y

/-- A `TransposedNovikovPoisson.Equiv` preserves the second bilinear operation `circ`. -/
@[simp]
theorem map_circ (e : Equiv dot₁ circ₁ dot₂ circ₂) (x y : A) :
    e (circ₁ x y) = circ₂ (e x) (e y) :=
  e.map_circ' x y

/-- A `TransposedNovikovPoisson.Equiv` preserves addition. -/
@[simp]
theorem map_add (e : Equiv dot₁ circ₁ dot₂ circ₂) (x y : A) :
    e (x + y) = e x + e y :=
  e.toLinearEquiv.map_add x y

/-- A `TransposedNovikovPoisson.Equiv` preserves scalar multiplication. -/
@[simp]
theorem map_smul (e : Equiv dot₁ circ₁ dot₂ circ₂) (r : R) (x : A) :
    e (r • x) = r • e x :=
  e.toLinearEquiv.map_smul r x

/-- A `TransposedNovikovPoisson.Equiv` preserves zero. -/
@[simp]
theorem map_zero (e : Equiv dot₁ circ₁ dot₂ circ₂) :
    e 0 = 0 :=
  e.toLinearEquiv.map_zero

/-- Reflexive isomorphism of a bilinear-operation pair `(dot, circ)`. -/
@[expose]
def refl (dot circ : A →ₗ[R] A →ₗ[R] A) :
    Equiv dot circ dot circ where
  __ := LinearEquiv.refl R A
  map_dot' _ _ := rfl
  map_circ' _ _ := rfl

/-- Applying the reflexive isomorphism `Equiv.refl` is the identity map. -/
@[simp]
theorem refl_apply (dot circ : A →ₗ[R] A →ₗ[R] A) (x : A) :
    refl dot circ x = x :=
  rfl

/-- Inverse of a `TransposedNovikovPoisson.Equiv`. -/
@[expose, symm]
def symm (e : Equiv dot₁ circ₁ dot₂ circ₂) :
    Equiv dot₂ circ₂ dot₁ circ₁ where
  __ := e.toLinearEquiv.symm
  map_dot' x y := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (dot₂ x y)) =
      e.toLinearEquiv (dot₁ (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [LinearEquiv.apply_symm_apply, coe_toLinearEquiv, e.map_dot, ← coe_toLinearEquiv,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])
  map_circ' x y := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (circ₂ x y)) =
      e.toLinearEquiv (circ₁ (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [LinearEquiv.apply_symm_apply, coe_toLinearEquiv, e.map_circ, ← coe_toLinearEquiv,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])

/-- Applying `e.symm` after `e` returns the original element. -/
@[simp]
theorem symm_apply_apply (e : Equiv dot₁ circ₁ dot₂ circ₂) (x : A) :
    e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

/-- Applying `e` after `e.symm` returns the original element. -/
@[simp]
theorem apply_symm_apply (e : Equiv dot₁ circ₁ dot₂ circ₂) (y : B) :
    e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- Composition of two `TransposedNovikovPoisson.Equiv` equivalences. -/
@[expose]
def trans {C : Type*} [AddCommGroup C] [Module R C]
    {dot₃ circ₃ : C →ₗ[R] C →ₗ[R] C}
    (e₁ : Equiv dot₁ circ₁ dot₂ circ₂)
    (e₂ : Equiv dot₂ circ₂ dot₃ circ₃) :
    Equiv dot₁ circ₁ dot₃ circ₃ where
  __ := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_dot' x y := by simp [coe_toLinearEquiv]
  map_circ' x y := by simp [coe_toLinearEquiv]

/-- Applying a composite equivalence `e₁.trans e₂` applies `e₂` after `e₁`. -/
@[simp]
theorem trans_apply {C : Type*} [AddCommGroup C] [Module R C]
    {dot₃ circ₃ : C →ₗ[R] C →ₗ[R] C}
    (e₁ : Equiv dot₁ circ₁ dot₂ circ₂)
    (e₂ : Equiv dot₂ circ₂ dot₃ circ₃) (x : A) :
    (e₁.trans e₂) x = e₂ (e₁ x) :=
  rfl

end API

end Equiv

/-! ### 3. Transposed Novikov–Poisson algebras and related structures -/

open scoped TensorProduct
open LaurentPolynomial

section RightNovikov

variable {R B : Type*} [CommRing R] [AddCommGroup B] [Module R B]

/-- An `R`-bilinear multiplication `diam` on `B` defines a right Novikov algebra if its opposite
operation `(a, b) ↦ diam b a` is a left Novikov algebra. -/
def IsRightNovikovBilin (diam : B →ₗ[R] B →ₗ[R] B) : Prop :=
  NovikovPoisson.IsLeftNovikovBilin diam.flip

/-- Definitional unfolding of `TransposedNovikovPoisson.IsRightNovikovBilin`. -/
theorem isRightNovikovBilin_def (diam : B →ₗ[R] B →ₗ[R] B) :
    IsRightNovikovBilin diam = NovikovPoisson.IsLeftNovikovBilin diam.flip :=
  by rfl

/-- Characterization of `IsRightNovikovBilin` by right-symmetry of the associator and
left-commutativity `a ⋄ (b ⋄ c) = b ⋄ (a ⋄ c)`. -/
theorem isRightNovikovBilin_iff {diam : B →ₗ[R] B →ₗ[R] B} :
    IsRightNovikovBilin diam ↔
      (∀ a b c : B, diam (diam a b) c - diam a (diam b c) =
        diam (diam a c) b - diam a (diam c b)) ∧
      (∀ a b c : B, diam a (diam b c) = diam b (diam a c)) := by
  rw [isRightNovikovBilin_def, NovikovPoisson.isLeftNovikovBilin_iff]
  constructor
  · rintro ⟨hrc, hs⟩
    refine ⟨fun a b c ↦ ?_, fun a b c ↦ by simpa only [LinearMap.flip_apply] using hrc c b a⟩
    have h1 := hs b c a
    simp only [LinearMap.flip_apply] at h1
    rw [← neg_inj]
    simp only [neg_sub]
    exact h1.symm
  · rintro ⟨hrs, hlc⟩
    refine ⟨fun x y z ↦ by simpa only [LinearMap.flip_apply] using hlc z y x, fun x y z ↦ ?_⟩
    have h1 := hrs z x y
    simp only [LinearMap.flip_apply]
    rw [← neg_inj]
    simp only [neg_sub]
    exact h1.symm

/-- Canonical `RightNovikovRing` instance on `LinearMap.BilinAlg diam`. -/
@[expose, instance_reducible]
def IsRightNovikovBilin.rightNovikovRing {diam : B →ₗ[R] B →ₗ[R] B}
    (h : IsRightNovikovBilin diam) :
    RightNovikovRing (LinearMap.BilinAlg diam) where
  assoc_symm' x y z := by
    obtain ⟨hrs, _⟩ := isRightNovikovBilin_iff.mp h
    ext
    simpa [associator_apply] using hrs x.val y.val z.val
  mul_left_comm' x y z := by
    obtain ⟨_, hlc⟩ := isRightNovikovBilin_iff.mp h
    exact LinearMap.BilinAlg.ext (hlc x.val y.val z.val)

/-- Canonical `RightNovikovAlgebra` instance on `LinearMap.BilinAlg diam`. -/
@[expose, instance_reducible]
def IsRightNovikovBilin.rightNovikovAlgebra {diam : B →ₗ[R] B →ₗ[R] B}
    (h : IsRightNovikovBilin diam) :
    @RightNovikovAlgebra R (LinearMap.BilinAlg diam) _ h.rightNovikovRing :=
  let _ := h.rightNovikovRing
  @RightNovikovAlgebra.mk R (LinearMap.BilinAlg diam) _ h.rightNovikovRing
    (@RightPreLieAlgebra.mk R _ (LinearMap.BilinAlg diam)
      h.rightNovikovRing.toRightPreLieRing _ _ _)

/-- Every `RightNovikovAlgebra R N` has a right Novikov multiplication map `LinearMap.mul R N`. -/
theorem isRightNovikovBilin_mul {N : Type*} [RightNovikovRing N] [RightNovikovAlgebra R N] :
    IsRightNovikovBilin (LinearMap.mul R N) := by
  rw [isRightNovikovBilin_iff]
  refine ⟨fun a b c ↦ ?_, fun a b c ↦ RightNovikovRing.mul_left_comm a b c⟩
  simpa [associator_apply] using RightPreLieRing.assoc_symm a b c

end RightNovikov

section CoreAlgebras

variable {R A B L : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup L] [Module R L]

/-- A pair `(dot, circ)` of `R`-bilinear maps on `A` forms a *transposed Novikov–Poisson algebra*
if `dot` is commutative associative, `circ` is left Novikov, and for all `x, y, z : A`,
`(x · y) ∘ z = (x · z) ∘ y` and `2 z · (x ∘ y) = (z · x) ∘ y + x ∘ (z · y)`. -/
def IsTransposedNovikovPoisson (dot circ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  NovikovPoisson.IsCommAssocBilin dot ∧ NovikovPoisson.IsLeftNovikovBilin circ ∧
    (∀ x y z : A, circ (dot x y) z = circ (dot x z) y) ∧
    (∀ x y z : A, (2 : ℕ) • dot z (circ x y) = circ (dot z x) y + circ x (dot z y))

/-- Definitional unfolding of `TransposedNovikovPoisson.IsTransposedNovikovPoisson`. -/
theorem isTransposedNovikovPoisson_def (dot circ : A →ₗ[R] A →ₗ[R] A) :
    IsTransposedNovikovPoisson dot circ =
      (NovikovPoisson.IsCommAssocBilin dot ∧ NovikovPoisson.IsLeftNovikovBilin circ ∧
        (∀ x y z : A, circ (dot x y) z = circ (dot x z) y) ∧
        (∀ x y z : A, (2 : ℕ) • dot z (circ x y) = circ (dot z x) y + circ x (dot z y))) :=
  by rfl

/-- Unfolding equivalence for `TransposedNovikovPoisson.IsTransposedNovikovPoisson`. -/
theorem isTransposedNovikovPoisson_iff {dot circ : A →ₗ[R] A →ₗ[R] A} :
    IsTransposedNovikovPoisson dot circ ↔
      NovikovPoisson.IsCommAssocBilin dot ∧ NovikovPoisson.IsLeftNovikovBilin circ ∧
        (∀ x y z : A, circ (dot x y) z = circ (dot x z) y) ∧
        (∀ x y z : A, (2 : ℕ) • dot z (circ x y) = circ (dot z x) y + circ x (dot z y)) :=
  Iff.rfl

/-- Projection to `NovikovPoisson.IsCommAssocBilin dot` from `IsTransposedNovikovPoisson`. -/
theorem IsTransposedNovikovPoisson.commAssoc {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot circ) : NovikovPoisson.IsCommAssocBilin dot :=
  h.1

/-- Projection to `NovikovPoisson.IsLeftNovikovBilin circ` from `IsTransposedNovikovPoisson`. -/
theorem IsTransposedNovikovPoisson.leftNovikov {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot circ) : NovikovPoisson.IsLeftNovikovBilin circ :=
  h.2.1

/-- Right-factor interchange `(x · y) ∘ z = (x · z) ∘ y` in a transposed Novikov–Poisson
algebra. -/
theorem IsTransposedNovikovPoisson.mul_circ_comm {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot circ) (x y z : A) :
    circ (dot x y) z = circ (dot x z) y :=
  h.2.2.1 x y z

/-- Transposed Leibniz identity `2 • (z · (x ∘ y)) = (z · x) ∘ y + x ∘ (z · y)` (with natural
scalar `2 : ℕ`) in a transposed Novikov–Poisson algebra. -/
theorem IsTransposedNovikovPoisson.two_nsmul_dot_circ {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot circ) (x y z : A) :
    (2 : ℕ) • dot z (circ x y) = circ (dot z x) y + circ x (dot z y) :=
  h.2.2.2 x y z

/-- Transposed Leibniz identity `(2 : R) • (z · (x ∘ y)) = (z · x) ∘ y + x ∘ (z · y)` in a
transposed Novikov–Poisson algebra. -/
theorem IsTransposedNovikovPoisson.two_smul_dot_circ {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot circ) (x y z : A) :
    (2 : R) • dot z (circ x y) = circ (dot z x) y + circ x (dot z y) := by
  have h2 : (2 : R) • dot z (circ x y) = ((2 : ℕ) : R) • dot z (circ x y) := by norm_num
  rw [h2, Nat.cast_smul_eq_nsmul]
  exact h.two_nsmul_dot_circ x y z

/-- When `2` is invertible in `R`, `z · (x ∘ y) = ⅟2 • ((z · x) ∘ y + x ∘ (z · y))`. -/
theorem IsTransposedNovikovPoisson.dot_circ_eq_invOf_two [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (x y z : A) :
    dot z (circ x y) = ⅟(2 : R) • (circ (dot z x) y + circ x (dot z y)) := by
  rw [← h.two_smul_dot_circ x y z, invOf_smul_smul]

/-- Transport of `IsTransposedNovikovPoisson` across a `TransposedNovikovPoisson.Equiv`. -/
theorem IsTransposedNovikovPoisson.of_equiv
    {dot₁ circ₁ : A →ₗ[R] A →ₗ[R] A} {dot₂ circ₂ : B →ₗ[R] B →ₗ[R] B}
    (h : IsTransposedNovikovPoisson dot₁ circ₁)
    (e : Equiv dot₁ circ₁ dot₂ circ₂) :
    IsTransposedNovikovPoisson dot₂ circ₂ := by
  have hsurj : Function.Surjective e := EquivLike.surjective e
  refine ⟨⟨fun x y ↦ ?_, fun x y z ↦ ?_⟩, ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩,
    fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj x; obtain ⟨y, rfl⟩ := hsurj y
    rw [← e.map_dot, h.commAssoc.comm, e.map_dot]
  · obtain ⟨x, rfl⟩ := hsurj x; obtain ⟨y, rfl⟩ := hsurj y; obtain ⟨z, rfl⟩ := hsurj z
    rw [← e.map_dot, ← e.map_dot, h.commAssoc.assoc, e.map_dot, e.map_dot]
  · obtain ⟨x, rfl⟩ := hsurj x; obtain ⟨y, rfl⟩ := hsurj y; obtain ⟨z, rfl⟩ := hsurj z
    rw [← e.map_circ, ← e.map_circ, h.leftNovikov.mul_right_comm, e.map_circ, e.map_circ]
  · obtain ⟨x, rfl⟩ := hsurj x; obtain ⟨y, rfl⟩ := hsurj y; obtain ⟨z, rfl⟩ := hsurj z
    have hsub : ∀ u v : A, e (u - v) = e u - e v := fun u v ↦
      e.toLinearEquiv.map_sub u v
    rw [← e.map_circ, ← e.map_circ, ← e.map_circ, ← e.map_circ, ← hsub,
      ← e.map_circ, ← e.map_circ, ← e.map_circ, ← e.map_circ, ← hsub,
      h.leftNovikov.assoc_symm]
  · obtain ⟨x, rfl⟩ := hsurj x; obtain ⟨y, rfl⟩ := hsurj y; obtain ⟨z, rfl⟩ := hsurj z
    rw [← e.map_dot, ← e.map_circ, h.mul_circ_comm, e.map_circ, e.map_dot]
  · obtain ⟨x, rfl⟩ := hsurj x; obtain ⟨y, rfl⟩ := hsurj y; obtain ⟨z, rfl⟩ := hsurj z
    have hnsmul : ∀ (n : ℕ) (u : A), e (n • u) = n • e u := fun n u ↦
      map_nsmul e.toLinearEquiv n u
    rw [← e.map_circ, ← e.map_dot, ← hnsmul, h.two_nsmul_dot_circ, e.map_add,
      e.map_circ, e.map_dot, e.map_circ, e.map_dot]

/-- Triviality (degeneracy) condition for a bilinear-operation pair `(dot, circ)` (intended to be
paired with `IsTransposedNovikovPoisson dot circ`, as in `IsSimpleTransposedNovikovPoisson`):
either `dot = 0` or `circ = 0`. -/
def IsTrivialTransposedNovikovPoisson (dot circ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  dot = 0 ∨ circ = 0

/-- Definitional unfolding of `TransposedNovikovPoisson.IsTrivialTransposedNovikovPoisson`. -/
theorem isTrivialTransposedNovikovPoisson_def (dot circ : A →ₗ[R] A →ₗ[R] A) :
    IsTrivialTransposedNovikovPoisson dot circ = (dot = 0 ∨ circ = 0) :=
  by rfl

/-- Unfolding equivalence for `TransposedNovikovPoisson.IsTrivialTransposedNovikovPoisson`. -/
@[simp, grind =]
theorem isTrivialTransposedNovikovPoisson_iff {dot circ : A →ₗ[R] A →ₗ[R] A} :
    IsTrivialTransposedNovikovPoisson dot circ ↔ dot = 0 ∨ circ = 0 :=
  Iff.rfl

/-- Any left Novikov multiplication `circ` paired with the zero product forms a transposed
Novikov–Poisson algebra. -/
theorem isTransposedNovikovPoisson_zero_left {circ : A →ₗ[R] A →ₗ[R] A}
    (h : NovikovPoisson.IsLeftNovikovBilin circ) :
    IsTransposedNovikovPoisson (0 : A →ₗ[R] A →ₗ[R] A) circ :=
  ⟨NovikovPoisson.isCommAssocBilin_zero, h, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Any commutative associative multiplication `dot` paired with the zero product forms a
transposed Novikov–Poisson algebra. -/
theorem isTransposedNovikovPoisson_zero_right {dot : A →ₗ[R] A →ₗ[R] A}
    (h : NovikovPoisson.IsCommAssocBilin dot) :
    IsTransposedNovikovPoisson dot (0 : A →ₗ[R] A →ₗ[R] A) :=
  ⟨h, NovikovPoisson.isLeftNovikovBilin_zero, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- A pair `(dot, bracket)` of `R`-bilinear maps on `L` forms a *transposed Poisson algebra* if
`dot` is commutative associative, `bracket` is a Lie bracket, and the transposed Leibniz identity
`2 z · [x, y] = [z · x, y] + [x, z · y]` holds. -/
def IsTransposedPoissonPair (dot bracket : L →ₗ[R] L →ₗ[R] L) : Prop :=
  NovikovPoisson.IsCommAssocBilin dot ∧ bracket.IsLieBracket ∧
    ∀ x y z : L, (2 : ℕ) • dot z (bracket x y) = bracket (dot z x) y + bracket x (dot z y)

/-- Definitional unfolding of `TransposedNovikovPoisson.IsTransposedPoissonPair`. -/
theorem isTransposedPoissonPair_def (dot bracket : L →ₗ[R] L →ₗ[R] L) :
    IsTransposedPoissonPair dot bracket =
      (NovikovPoisson.IsCommAssocBilin dot ∧ bracket.IsLieBracket ∧
        ∀ x y z : L, (2 : ℕ) • dot z (bracket x y) =
          bracket (dot z x) y + bracket x (dot z y)) :=
  by rfl

/-- Unfolding equivalence for `TransposedNovikovPoisson.IsTransposedPoissonPair`. -/
theorem isTransposedPoissonPair_iff {dot bracket : L →ₗ[R] L →ₗ[R] L} :
    IsTransposedPoissonPair dot bracket ↔
      NovikovPoisson.IsCommAssocBilin dot ∧ bracket.IsLieBracket ∧
        ∀ x y z : L, (2 : ℕ) • dot z (bracket x y) =
          bracket (dot z x) y + bracket x (dot z y) :=
  Iff.rfl

/-- Bridge to canonical `LinearMap.IsTransposedPoissonBracket` on any `NonUnitalCommRing`. -/
@[simp]
theorem isTransposedPoissonPair_mul_iff {C : Type*} [NonUnitalCommRing C] [Module R C]
    [IsScalarTower R C C] [SMulCommClass R C C] {B : C →ₗ[R] C →ₗ[R] C} :
    IsTransposedPoissonPair (LinearMap.mul R C) B ↔ B.IsTransposedPoissonBracket := by
  rw [isTransposedPoissonPair_iff, LinearMap.isTransposedPoissonBracket_iff,
    LinearMap.isTransposedLeibniz_iff]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨NovikovPoisson.isCommAssocBilin_mul, h1, h2⟩⟩

/-- Transport an `R`-bilinear map across `LinearMap.toBilinAlg dot`. -/
def bilinAlgTransport (dot op : L →ₗ[R] L →ₗ[R] L) :
    LinearMap.BilinAlg dot →ₗ[R] LinearMap.BilinAlg dot →ₗ[R] LinearMap.BilinAlg dot :=
  LinearMap.mk₂ R (fun x y ↦ LinearMap.toBilinAlg dot (op x.val y.val))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- Evaluation of `bilinAlgTransport` on underlying values. -/
@[simp]
theorem bilinAlgTransport_apply_val (dot op : L →ₗ[R] L →ₗ[R] L)
    (x y : LinearMap.BilinAlg dot) :
    (bilinAlgTransport dot op x y).val = op x.val y.val :=
  by rfl

/-- `IsTransposedPoissonPair dot bracket` holds iff the transported bracket on
`LinearMap.BilinAlg dot` satisfies `LinearMap.IsTransposedPoissonBracket`. -/
theorem isTransposedPoissonPair_iff_bilinAlg {dot bracket : L →ₗ[R] L →ₗ[R] L}
    (hdot : NovikovPoisson.IsCommAssocBilin dot) :
    IsTransposedPoissonPair dot bracket ↔
      @LinearMap.IsTransposedPoissonBracket R (LinearMap.BilinAlg dot) _
        hdot.nonUnitalCommRing _ (bilinAlgTransport dot bracket) := by
  let _ : NonUnitalCommRing (LinearMap.BilinAlg dot) := hdot.nonUnitalCommRing
  constructor
  · rintro ⟨_, ⟨hself, hjac⟩, htl⟩
    refine ⟨⟨fun x ↦ LinearMap.BilinAlg.ext (hself x.val), fun x y z ↦
      LinearMap.BilinAlg.ext (hjac x.val y.val z.val)⟩, fun x y z ↦
      LinearMap.BilinAlg.ext (htl x.val y.val z.val)⟩
  · rintro ⟨⟨hself, hjac⟩, htl⟩
    refine ⟨hdot, ⟨fun x ↦ congrArg LinearMap.BilinAlg.val (hself ⟨x⟩),
      fun x y z ↦ congrArg LinearMap.BilinAlg.val (hjac ⟨x⟩ ⟨y⟩ ⟨z⟩)⟩,
      fun x y z ↦ congrArg LinearMap.BilinAlg.val (htl ⟨x⟩ ⟨y⟩ ⟨z⟩)⟩

/-- A pair `(dot, diam)` of `R`-bilinear maps on `B` forms a *right differential Novikov–Poisson
algebra* if `dot` is commutative associative, `diam` is right Novikov,
`(a ⋄ b) · c = a ⋄ (b · c)`, and `(a · b) ⋄ c = (a ⋄ c) · b + a · (b ⋄ c)`. -/
def IsRightDiffNovikovPoisson (dot diam : B →ₗ[R] B →ₗ[R] B) : Prop :=
  NovikovPoisson.IsCommAssocBilin dot ∧ IsRightNovikovBilin diam ∧
    (∀ a b c : B, dot (diam a b) c = diam a (dot b c)) ∧
    (∀ a b c : B, diam (dot a b) c = dot (diam a c) b + dot a (diam b c))

/-- Definitional unfolding of `TransposedNovikovPoisson.IsRightDiffNovikovPoisson`. -/
theorem isRightDiffNovikovPoisson_def (dot diam : B →ₗ[R] B →ₗ[R] B) :
    IsRightDiffNovikovPoisson dot diam =
      (NovikovPoisson.IsCommAssocBilin dot ∧ IsRightNovikovBilin diam ∧
        (∀ a b c : B, dot (diam a b) c = diam a (dot b c)) ∧
        (∀ a b c : B, diam (dot a b) c = dot (diam a c) b + dot a (diam b c))) :=
  by rfl

/-- Unfolding equivalence for `TransposedNovikovPoisson.IsRightDiffNovikovPoisson`. -/
theorem isRightDiffNovikovPoisson_iff {dot diam : B →ₗ[R] B →ₗ[R] B} :
    IsRightDiffNovikovPoisson dot diam ↔
      NovikovPoisson.IsCommAssocBilin dot ∧ IsRightNovikovBilin diam ∧
        (∀ a b c : B, dot (diam a b) c = diam a (dot b c)) ∧
        (∀ a b c : B, diam (dot a b) c = dot (diam a c) b + dot a (diam b c)) :=
  Iff.rfl

/-- A pair `(dot, circ)` of `R`-bilinear maps on `A` forms a *differential Novikov–Poisson algebra*
if `(A, dot, circ.flip)` is a right differential Novikov–Poisson algebra. -/
def IsDiffNovikovPoisson (dot circ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  NovikovPoisson.IsCommAssocBilin dot ∧ NovikovPoisson.IsLeftNovikovBilin circ ∧
    (∀ a b c : A, dot (circ b a) c = circ (dot b c) a) ∧
    (∀ a b c : A, circ c (dot a b) = dot (circ c a) b + dot a (circ c b))

/-- Definitional unfolding of `TransposedNovikovPoisson.IsDiffNovikovPoisson`. -/
theorem isDiffNovikovPoisson_def (dot circ : A →ₗ[R] A →ₗ[R] A) :
    IsDiffNovikovPoisson dot circ =
      (NovikovPoisson.IsCommAssocBilin dot ∧ NovikovPoisson.IsLeftNovikovBilin circ ∧
        (∀ a b c : A, dot (circ b a) c = circ (dot b c) a) ∧
        (∀ a b c : A, circ c (dot a b) = dot (circ c a) b + dot a (circ c b))) :=
  by rfl

/-- Unfolding equivalence for `TransposedNovikovPoisson.IsDiffNovikovPoisson`. -/
theorem isDiffNovikovPoisson_iff {dot circ : A →ₗ[R] A →ₗ[R] A} :
    IsDiffNovikovPoisson dot circ ↔
      NovikovPoisson.IsCommAssocBilin dot ∧ NovikovPoisson.IsLeftNovikovBilin circ ∧
        (∀ a b c : A, dot (circ b a) c = circ (dot b c) a) ∧
        (∀ a b c : A, circ c (dot a b) = dot (circ c a) b + dot a (circ c b)) :=
  Iff.rfl

/-- Centroid predicate for an arbitrary `R`-bilinear multiplication `op` on `A`. -/
def IsBilinCentroid (op : A →ₗ[R] A →ₗ[R] A) (φ : A →ₗ[R] A) : Prop :=
  ∀ x y : A, φ (op x y) = op x (φ y) ∧ φ (op x y) = op (φ x) y

/-- Definitional unfolding of `TransposedNovikovPoisson.IsBilinCentroid`. -/
theorem isBilinCentroid_def (op : A →ₗ[R] A →ₗ[R] A) (φ : A →ₗ[R] A) :
    IsBilinCentroid op φ = (∀ x y : A, φ (op x y) = op x (φ y) ∧ φ (op x y) = op (φ x) y) :=
  by rfl

/-- Unfolding equivalence for `TransposedNovikovPoisson.IsBilinCentroid`. -/
theorem isBilinCentroid_iff {op : A →ₗ[R] A →ₗ[R] A} {φ : A →ₗ[R] A} :
    IsBilinCentroid op φ ↔ ∀ x y : A, φ (op x y) = op x (φ y) ∧ φ (op x y) = op (φ x) y :=
  Iff.rfl

/-- Bridge between `IsBilinCentroid` on `LinearMap.mul R C` and `NonAssocRing.IsCentroidMap`. -/
@[simp]
theorem isBilinCentroid_mul_iff {C : Type*} [NonUnitalNonAssocRing C] [Module R C]
    [IsScalarTower R C C] [SMulCommClass R C C] {φ : C →ₗ[R] C} :
    IsBilinCentroid (LinearMap.mul R C) φ ↔ NonAssocRing.IsCentroidMap φ := by
  simp [isBilinCentroid_iff, NonAssocRing.isCentroidMap_iff, and_comm]

end CoreAlgebras

/-! ### 4. Tensor-product operations, Laurent affinization, Kantor products, and deformations -/

section TensorAndConstructions

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Skew-symmetrized tensor bracket
`[x ⊗ a, y ⊗ b] = (x ∘ y) ⊗ (a ⋄ b) - (y ∘ x) ⊗ (b ⋄ a)` on `A ⊗[R] B`. -/
noncomputable def tensorLieBracket (circ : A →ₗ[R] A →ₗ[R] A) (diam : B →ₗ[R] B →ₗ[R] B) :
    (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) :=
  (NovikovPoisson.tensorCdot circ diam).commBracket

/-- Definitional unfolding of `TransposedNovikovPoisson.tensorLieBracket`. -/
theorem tensorLieBracket_def (circ : A →ₗ[R] A →ₗ[R] A) (diam : B →ₗ[R] B →ₗ[R] B) :
    tensorLieBracket circ diam = (NovikovPoisson.tensorCdot circ diam).commBracket :=
  by rfl

/-- Evaluation of `tensorLieBracket` on pure tensors. -/
@[simp]
theorem tensorLieBracket_tmul (circ : A →ₗ[R] A →ₗ[R] A) (diam : B →ₗ[R] B →ₗ[R] B)
    (x y : A) (a b : B) :
    tensorLieBracket circ diam (x ⊗ₜ[R] a) (y ⊗ₜ[R] b) =
      circ x y ⊗ₜ[R] diam a b - circ y x ⊗ₜ[R] diam b a :=
  by rfl

/-- Right Novikov multiplication `a ⋄ b = D(a) * b` induced by a derivation `D` on a commutative
`R`-algebra. -/
def rightDiffMulOfDerivation {C : Type*} [CommRing C] [Algebra R C] (D : Derivation R C C) :
    C →ₗ[R] C →ₗ[R] C :=
  (LinearMap.mul R C).comp D.toLinearMap

/-- Definitional unfolding of `TransposedNovikovPoisson.rightDiffMulOfDerivation`. -/
theorem rightDiffMulOfDerivation_def {C : Type*} [CommRing C] [Algebra R C]
    (D : Derivation R C C) :
    rightDiffMulOfDerivation D = (LinearMap.mul R C).comp D.toLinearMap :=
  by rfl

/-- Evaluation of `rightDiffMulOfDerivation`. -/
@[simp]
theorem rightDiffMulOfDerivation_apply {C : Type*} [CommRing C] [Algebra R C]
    (D : Derivation R C C) (a b : C) :
    rightDiffMulOfDerivation D a b = D a * b :=
  by rfl

variable (R) in
/-- Canonical right differential Novikov multiplication `f ⋄ g = (df/dt) * g` on `R[T;T⁻¹]`. -/
noncomputable def laurentRightDiffMul :
    R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] :=
  rightDiffMulOfDerivation (LaurentPolynomial.derivative' (R := R))

variable (R) in
/-- Definitional unfolding of `TransposedNovikovPoisson.laurentRightDiffMul`. -/
theorem laurentRightDiffMul_def :
    laurentRightDiffMul R =
      rightDiffMulOfDerivation (LaurentPolynomial.derivative' (R := R)) :=
  by rfl

/-- Evaluation of `laurentRightDiffMul` in terms of `LaurentPolynomial.derivative`. -/
@[simp]
theorem laurentRightDiffMul_apply (f g : R[T;T⁻¹]) :
    laurentRightDiffMul R f g = LaurentPolynomial.derivative f * g := by
  rw [laurentRightDiffMul_def, rightDiffMulOfDerivation_apply, LaurentPolynomial.derivative'_apply]

/-- Evaluation of `laurentRightDiffMul` on Laurent monomials `T m` and `T n`. -/
theorem laurentRightDiffMul_T (m n : ℤ) :
    laurentRightDiffMul R (T m) (T n) = m • (T (m + n - 1) : R[T;T⁻¹]) := by
  rw [laurentRightDiffMul_apply, LaurentPolynomial.derivative_T, mul_assoc, ← T_add,
    sub_add_eq_add_sub, zsmul_eq_mul]

/-- Affinized commutative multiplication `(x ⊗ f) · (y ⊗ g) = (x · y) ⊗ (f * g)` on
`A ⊗[R] R[T;T⁻¹]`. -/
noncomputable def laurentDot (dot : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] R[T;T⁻¹]) →ₗ[R] (A ⊗[R] R[T;T⁻¹]) →ₗ[R] (A ⊗[R] R[T;T⁻¹]) :=
  NovikovPoisson.tensorCdot dot (LinearMap.mul R R[T;T⁻¹])

/-- Definitional unfolding of `TransposedNovikovPoisson.laurentDot`. -/
theorem laurentDot_def (dot : A →ₗ[R] A →ₗ[R] A) :
    laurentDot dot = NovikovPoisson.tensorCdot dot (LinearMap.mul R R[T;T⁻¹]) :=
  by rfl

/-- Evaluation of `laurentDot` on pure tensors. -/
@[simp]
theorem laurentDot_tmul (dot : A →ₗ[R] A →ₗ[R] A) (x y : A) (f g : R[T;T⁻¹]) :
    laurentDot dot (x ⊗ₜ[R] f) (y ⊗ₜ[R] g) = dot x y ⊗ₜ[R] (f * g) :=
  by rfl

/-- Evaluation of `laurentDot` on Laurent monomials. -/
theorem laurentDot_tmul_T (dot : A →ₗ[R] A →ₗ[R] A) (x y : A) (m n : ℤ) :
    laurentDot dot (x ⊗ₜ[R] (T m : R[T;T⁻¹])) (y ⊗ₜ[R] T n) = dot x y ⊗ₜ[R] T (m + n) := by
  rw [laurentDot_tmul, T_add]

/-- Affinized Novikov bracket `[x t^m, y t^n] = (m • (x ∘ y) - n • (y ∘ x)) t^{m+n-1}` on
`A ⊗[R] R[T;T⁻¹]`. -/
noncomputable def laurentNovikovBracket (circ : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] R[T;T⁻¹]) →ₗ[R] (A ⊗[R] R[T;T⁻¹]) →ₗ[R] (A ⊗[R] R[T;T⁻¹]) :=
  tensorLieBracket circ (laurentRightDiffMul R)

/-- Definitional unfolding of `TransposedNovikovPoisson.laurentNovikovBracket`. -/
theorem laurentNovikovBracket_def (circ : A →ₗ[R] A →ₗ[R] A) :
    laurentNovikovBracket circ = tensorLieBracket circ (laurentRightDiffMul R) :=
  by rfl

/-- Evaluation of `laurentNovikovBracket` on Laurent monomials. -/
@[simp]
theorem laurentNovikovBracket_tmul_T (circ : A →ₗ[R] A →ₗ[R] A) (x y : A) (m n : ℤ) :
    laurentNovikovBracket circ (x ⊗ₜ[R] (T m : R[T;T⁻¹])) (y ⊗ₜ[R] T n) =
      (m • circ x y - n • circ y x) ⊗ₜ[R] T (m + n - 1) := by
  rw [laurentNovikovBracket_def, tensorLieBracket_tmul, laurentRightDiffMul_T,
    laurentRightDiffMul_T, add_comm n m, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
    ← TensorProduct.sub_tmul]

/-- Derivation-twisted Novikov commutator `[x, y]_D = D(x) ∘ y - D(y) ∘ x`. -/
def derivationNovikovBracket (circ : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) :
    A →ₗ[R] A →ₗ[R] A :=
  (circ.comp D).commBracket

/-- Definitional unfolding of `TransposedNovikovPoisson.derivationNovikovBracket`. -/
theorem derivationNovikovBracket_def (circ : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) :
    derivationNovikovBracket circ D = (circ.comp D).commBracket :=
  by rfl

/-- Evaluation of `derivationNovikovBracket`. -/
@[simp]
theorem derivationNovikovBracket_apply (circ : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) (x y : A) :
    derivationNovikovBracket circ D x y = circ (D x) y - circ (D y) x :=
  by rfl

/-- Left Kantor product
`[op₁, op₂]_u (x, y) = op₁ u (op₂ x y) - op₂ (op₁ u x) y - op₂ x (op₁ u y)` of two bilinear
operations at a fixed element `u : A`. -/
def leftKantorProduct (op₁ op₂ : A →ₗ[R] A →ₗ[R] A) (u : A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ op₁ u (op₂ x y) - op₂ (op₁ u x) y - op₂ x (op₁ u y))
    (fun _ _ _ ↦ by simp; abel)
    (fun _ _ _ ↦ by simp [smul_sub])
    (fun _ _ _ ↦ by simp; abel)
    (fun _ _ _ ↦ by simp [smul_sub])

/-- Definitional unfolding of `TransposedNovikovPoisson.leftKantorProduct`. -/
theorem leftKantorProduct_def (op₁ op₂ : A →ₗ[R] A →ₗ[R] A) (u : A) :
    leftKantorProduct op₁ op₂ u =
      LinearMap.mk₂ R (fun x y ↦ op₁ u (op₂ x y) - op₂ (op₁ u x) y - op₂ x (op₁ u y))
        (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp [smul_sub])
        (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp [smul_sub]) :=
  by rfl

/-- Evaluation of `leftKantorProduct`. -/
@[simp]
theorem leftKantorProduct_apply (op₁ op₂ : A →ₗ[R] A →ₗ[R] A) (u x y : A) :
    leftKantorProduct op₁ op₂ u x y = op₁ u (op₂ x y) - op₂ (op₁ u x) y - op₂ x (op₁ u y) :=
  by rfl

/-- Element-rescaled bilinear product `(x, y) ↦ dot p (op x y)` on `(A, dot)`. -/
def rescaleBilin (dot op : A →ₗ[R] A →ₗ[R] A) (p : A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ dot p (op x y))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- Definitional unfolding of `TransposedNovikovPoisson.rescaleBilin`. -/
theorem rescaleBilin_def (dot op : A →ₗ[R] A →ₗ[R] A) (p : A) :
    rescaleBilin dot op p = LinearMap.mk₂ R (fun x y ↦ dot p (op x y))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) :=
  by rfl

/-- Evaluation of `rescaleBilin`. -/
@[simp]
theorem rescaleBilin_apply (dot op : A →ₗ[R] A →ₗ[R] A) (p x y : A) :
    rescaleBilin dot op p x y = dot p (op x y) :=
  by rfl

/-- Linear deformation `x ∘_q y = x ∘ y + q · (x · y)` of `circ` by `dot` at `q : A`. -/
def deformCirc (dot circ : A →ₗ[R] A →ₗ[R] A) (q : A) : A →ₗ[R] A →ₗ[R] A :=
  circ + rescaleBilin dot dot q

/-- Definitional unfolding of `TransposedNovikovPoisson.deformCirc`. -/
theorem deformCirc_def (dot circ : A →ₗ[R] A →ₗ[R] A) (q : A) :
    deformCirc dot circ q = circ + rescaleBilin dot dot q :=
  by rfl

/-- Evaluation of `deformCirc`. -/
@[simp]
theorem deformCirc_apply (dot circ : A →ₗ[R] A →ₗ[R] A) (q x y : A) :
    deformCirc dot circ q x y = circ x y + dot q (dot x y) :=
  by rfl

end TensorAndConstructions

/-! ### 5. Half-derivations and subset annihilators -/

section HalfDerivations

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- An `R`-linear endomorphism `φ : A →ₗ[R] A` is a *half-derivation* of `(A, *)` if
`2 • φ(x * y) = φ(x) * y + x * φ(y)` for all `x, y : A`. -/
def IsHalfDerivation (φ : A →ₗ[R] A) : Prop :=
  ∀ x y : A, (2 : ℕ) • φ (x * y) = φ x * y + x * φ y

/-- Definitional unfolding of `TransposedNovikovPoisson.IsHalfDerivation`. -/
theorem isHalfDerivation_def (φ : A →ₗ[R] A) :
    IsHalfDerivation φ = ∀ x y : A, (2 : ℕ) • φ (x * y) = φ x * y + x * φ y :=
  by rfl

/-- Unfolding equivalence for `TransposedNovikovPoisson.IsHalfDerivation`. -/
theorem isHalfDerivation_iff {φ : A →ₗ[R] A} :
    IsHalfDerivation φ ↔ ∀ x y : A, (2 : ℕ) • φ (x * y) = φ x * y + x * φ y :=
  Iff.rfl

/-- Characterization of `IsHalfDerivation` using ring scalar multiplication by `(2 : R)`. -/
theorem isHalfDerivation_iff_two_smul {φ : A →ₗ[R] A} :
    IsHalfDerivation φ ↔ ∀ x y : A, (2 : R) • φ (x * y) = φ x * y + x * φ y := by
  have h2 : ((2 : ℕ) : R) = (2 : R) := by norm_num
  simp only [isHalfDerivation_iff, ← Nat.cast_smul_eq_nsmul R 2, h2]

/-- Bridge between `IsHalfDerivation` and canonical `NonAssocRing.IsDeltaDerivation` at `⅟2`. -/
theorem isHalfDerivation_iff_isDeltaDerivation_invOf [Invertible (2 : R)] {φ : A →ₗ[R] A} :
    IsHalfDerivation φ ↔ NonAssocRing.IsDeltaDerivation (⅟(2 : R)) φ := by
  rw [isHalfDerivation_iff_two_smul, NonAssocRing.isDeltaDerivation_iff]
  constructor
  · intro h x y
    rw [← h x y, invOf_smul_smul]
  · intro h x y
    rw [h x y, smul_invOf_smul]

/-- Bridge between `IsHalfDerivation` and `NonAssocRing.IsDeltaDerivation (2⁻¹ : k)` over a field
of characteristic not `2`. -/
theorem isHalfDerivation_iff_isDeltaDerivation_inv {k B : Type*} [Field k]
    [NonUnitalNonAssocRing B] [Module k B] (h2 : (2 : k) ≠ 0) {φ : B →ₗ[k] B} :
    IsHalfDerivation φ ↔ NonAssocRing.IsDeltaDerivation (2⁻¹ : k) φ := by
  let _ : Invertible (2 : k) := invertibleOfNonzero h2
  simpa [invOf_eq_inv] using isHalfDerivation_iff_isDeltaDerivation_invOf (R := k) (φ := φ)

/-- Triviality condition for an `R`-linear endomorphism `φ` (paired with `IsHalfDerivation φ` in
`IsNontrivialHalfDerivation`): `φ` is a scalar multiple `α • LinearMap.id` of the identity. -/
def IsTrivialHalfDerivation (φ : A →ₗ[R] A) : Prop :=
  ∃ α : R, φ = α • LinearMap.id

/-- Definitional unfolding of `TransposedNovikovPoisson.IsTrivialHalfDerivation`. -/
theorem isTrivialHalfDerivation_def (φ : A →ₗ[R] A) :
    IsTrivialHalfDerivation φ = (∃ α : R, φ = α • LinearMap.id) :=
  by rfl

/-- Unfolding equivalence for `TransposedNovikovPoisson.IsTrivialHalfDerivation`. -/
theorem isTrivialHalfDerivation_iff {φ : A →ₗ[R] A} :
    IsTrivialHalfDerivation φ ↔ ∃ α : R, φ = α • LinearMap.id :=
  Iff.rfl

/-- An endomorphism `φ` is a *nontrivial* half-derivation if it is a half-derivation and is not a
scalar multiple of the identity. -/
def IsNontrivialHalfDerivation (φ : A →ₗ[R] A) : Prop :=
  IsHalfDerivation φ ∧ ¬ IsTrivialHalfDerivation φ

/-- Definitional unfolding of `TransposedNovikovPoisson.IsNontrivialHalfDerivation`. -/
theorem isNontrivialHalfDerivation_def (φ : A →ₗ[R] A) :
    IsNontrivialHalfDerivation φ = (IsHalfDerivation φ ∧ ¬ IsTrivialHalfDerivation φ) :=
  by rfl

/-- Unfolding equivalence for `TransposedNovikovPoisson.IsNontrivialHalfDerivation`. -/
theorem isNontrivialHalfDerivation_iff {φ : A →ₗ[R] A} :
    IsNontrivialHalfDerivation φ ↔ IsHalfDerivation φ ∧ ¬ IsTrivialHalfDerivation φ :=
  Iff.rfl

end HalfDerivations

section Annihilators

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

variable (R) in
/-- Left annihilator submodule `{a ∈ A | ∀ s ∈ S, a * s = 0}` of a subset `S ⊆ A`. -/
def leftAnnihilatorSubmodule [IsScalarTower R A A] (S : Set A) : Submodule R A where
  carrier := {a : A | ∀ s ∈ S, a * s = 0}
  zero_mem' _ _ := zero_mul _
  add_mem' ha hb s hs := by rw [add_mul, ha s hs, hb s hs, add_zero]
  smul_mem' r a ha s hs := by rw [smul_mul_assoc, ha s hs, smul_zero]

/-- Membership criterion for `leftAnnihilatorSubmodule`. -/
@[simp]
theorem mem_leftAnnihilatorSubmodule_iff [IsScalarTower R A A] {S : Set A} {a : A} :
    a ∈ leftAnnihilatorSubmodule R S ↔ ∀ s ∈ S, a * s = 0 :=
  Iff.rfl

variable (R) in
/-- Right annihilator submodule `{a ∈ A | ∀ s ∈ S, s * a = 0}` of a subset `S ⊆ A`. -/
def rightAnnihilatorSubmodule [SMulCommClass R A A] (S : Set A) : Submodule R A where
  carrier := {a : A | ∀ s ∈ S, s * a = 0}
  zero_mem' _ _ := mul_zero _
  add_mem' ha hb s hs := by rw [mul_add, ha s hs, hb s hs, add_zero]
  smul_mem' r a ha s hs := by rw [mul_smul_comm, ha s hs, smul_zero]

/-- Membership criterion for `rightAnnihilatorSubmodule`. -/
@[simp]
theorem mem_rightAnnihilatorSubmodule_iff [SMulCommClass R A A] {S : Set A} {a : A} :
    a ∈ rightAnnihilatorSubmodule R S ↔ ∀ s ∈ S, s * a = 0 :=
  Iff.rfl

variable (R) in
/-- Two-sided annihilator submodule of a subset `S ⊆ A`, defined as the intersection of the left
and right annihilator submodules. -/
def annihilatorSubmodule [SMulCommClass R A A] [IsScalarTower R A A] (S : Set A) :
    Submodule R A :=
  leftAnnihilatorSubmodule R S ⊓ rightAnnihilatorSubmodule R S

/-- Definitional unfolding of `TransposedNovikovPoisson.annihilatorSubmodule`. -/
theorem annihilatorSubmodule_def [SMulCommClass R A A] [IsScalarTower R A A] (S : Set A) :
    annihilatorSubmodule R S =
      leftAnnihilatorSubmodule R S ⊓ rightAnnihilatorSubmodule R S :=
  by rfl

/-- Membership criterion for `annihilatorSubmodule`. -/
@[simp]
theorem mem_annihilatorSubmodule_iff [SMulCommClass R A A] [IsScalarTower R A A]
    {S : Set A} {a : A} :
    a ∈ annihilatorSubmodule R S ↔ (∀ s ∈ S, a * s = 0) ∧ (∀ s ∈ S, s * a = 0) :=
  Iff.rfl

/-- Bridge to canonical `NonAssocAlgebra.annihilator R A` when `S = Set.univ`. -/
@[simp]
theorem annihilatorSubmodule_univ [SMulCommClass R A A] [IsScalarTower R A A] :
    annihilatorSubmodule R (Set.univ : Set A) = NonAssocAlgebra.annihilator R A := by
  ext a
  simp [NonAssocAlgebra.mem_annihilator_iff, forall_and]

end Annihilators

/-! ### 6. Ideals, simplicity, and transposed quasi-ideals -/

section SimpleAndQuasiIdeals

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Two-sided ideal predicate for an `R`-bilinear multiplication `op` on `A`. -/
def IsIdealBilin (op : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) : Prop :=
  (∀ a : A, ∀ x ∈ I, op a x ∈ I) ∧ (∀ x ∈ I, ∀ a : A, op x a ∈ I)

/-- Definitional unfolding of `TransposedNovikovPoisson.IsIdealBilin`. -/
theorem isIdealBilin_def (op : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) :
    IsIdealBilin op I = ((∀ a : A, ∀ x ∈ I, op a x ∈ I) ∧ (∀ x ∈ I, ∀ a : A, op x a ∈ I)) :=
  by rfl

/-- Unfolding equivalence for `TransposedNovikovPoisson.IsIdealBilin`. -/
theorem isIdealBilin_iff {op : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A} :
    IsIdealBilin op I ↔ (∀ a : A, ∀ x ∈ I, op a x ∈ I) ∧ (∀ x ∈ I, ∀ a : A, op x a ∈ I) :=
  Iff.rfl

/-- Bridge between `IsIdealBilin` on `LinearMap.mul R N` and
`NonAssocAlgebra.IsTwoSidedIdealSubmodule`. -/
@[simp]
theorem isIdealBilin_mul_iff {N : Type*} [NonUnitalNonAssocRing N] [Module R N]
    [IsScalarTower R N N] [SMulCommClass R N N] {I : Submodule R N} :
    IsIdealBilin (LinearMap.mul R N) I ↔ NonAssocAlgebra.IsTwoSidedIdealSubmodule R I := by
  simp [isIdealBilin_iff, NonAssocAlgebra.isTwoSidedIdealSubmodule_iff,
    NonAssocAlgebra.isLeftIdealSubmodule_iff, NonAssocAlgebra.isRightIdealSubmodule_iff]

/-- Square submodule `Submodule.span R {z | ∃ x y, z = op x y}` of an `R`-bilinear operation
`op`. -/
def bilinSquareSubmodule (op : A →ₗ[R] A →ₗ[R] A) : Submodule R A :=
  Submodule.span R {z : A | ∃ x y : A, z = op x y}

/-- Definitional unfolding of `TransposedNovikovPoisson.bilinSquareSubmodule`. -/
theorem bilinSquareSubmodule_def (op : A →ₗ[R] A →ₗ[R] A) :
    bilinSquareSubmodule op = Submodule.span R {z : A | ∃ x y : A, z = op x y} :=
  by rfl

/-- Every product `op x y` lies in `bilinSquareSubmodule op`. -/
theorem apply_mem_bilinSquareSubmodule (op : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    op x y ∈ bilinSquareSubmodule op :=
  Submodule.subset_span ⟨x, y, rfl⟩

/-- Bridge between `bilinSquareSubmodule (LinearMap.mul R N)` and
`NonAssocAlgebra.squareSubmodule R N`. -/
@[simp]
theorem bilinSquareSubmodule_mul {N : Type*} [NonUnitalNonAssocRing N] [Module R N]
    [IsScalarTower R N N] [SMulCommClass R N N] :
    bilinSquareSubmodule (LinearMap.mul R N) = NonAssocAlgebra.squareSubmodule R N := by
  rw [bilinSquareSubmodule_def, NonAssocAlgebra.squareSubmodule_def,
    NonAssocAlgebra.mulSubmodule_def]
  congr 1
  ext z
  simp

/-- Simplicity of an `R`-bilinear operation `op`: nonzero multiplication and no ideals other than
`⊥` and `⊤`. -/
def IsSimpleBilin (op : A →ₗ[R] A →ₗ[R] A) : Prop :=
  op ≠ 0 ∧ ∀ I : Submodule R A, IsIdealBilin op I → I = ⊥ ∨ I = ⊤

/-- Definitional unfolding of `TransposedNovikovPoisson.IsSimpleBilin`. -/
theorem isSimpleBilin_def (op : A →ₗ[R] A →ₗ[R] A) :
    IsSimpleBilin op = (op ≠ 0 ∧ ∀ I : Submodule R A, IsIdealBilin op I → I = ⊥ ∨ I = ⊤) :=
  by rfl

/-- Unfolding equivalence for `TransposedNovikovPoisson.IsSimpleBilin`. -/
theorem isSimpleBilin_iff {op : A →ₗ[R] A →ₗ[R] A} :
    IsSimpleBilin op ↔ op ≠ 0 ∧ ∀ I : Submodule R A, IsIdealBilin op I → I = ⊥ ∨ I = ⊤ :=
  Iff.rfl

/-- Bridge between `IsSimpleBilin (LinearMap.mul R N)` and `NonAssocAlgebra.IsSimple R N`. -/
@[simp]
theorem isSimpleBilin_mul_iff {N : Type*} [NonUnitalNonAssocRing N] [Module R N]
    [IsScalarTower R N N] [SMulCommClass R N N] :
    IsSimpleBilin (LinearMap.mul R N) ↔ NonAssocAlgebra.IsSimple R N := by
  rw [isSimpleBilin_iff, NonAssocAlgebra.isSimple_iff]
  refine and_congr ?_ (forall_congr' fun I ↦ by rw [isIdealBilin_mul_iff])
  constructor
  · intro hne
    by_contra hz
    rw [NonAssocAlgebra.isNonZeroMul_iff] at hz
    push Not at hz
    apply hne
    ext x y
    exact hz x y
  · rintro ⟨x, y, hxy⟩ hzero
    exact hxy (by simpa using LinearMap.congr_fun (LinearMap.congr_fun hzero x) y)

/-- An *ideal* of a transposed Novikov–Poisson algebra `(A, dot, circ)` is an `R`-submodule `I`
that is a two-sided ideal of both `(A, dot)` and `(A, circ)`. -/
def IsTransposedNovikovPoissonIdeal (dot circ : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) : Prop :=
  IsIdealBilin dot I ∧ IsIdealBilin circ I

/-- Definitional unfolding of `TransposedNovikovPoisson.IsTransposedNovikovPoissonIdeal`. -/
theorem isTransposedNovikovPoissonIdeal_def (dot circ : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) :
    IsTransposedNovikovPoissonIdeal dot circ I = (IsIdealBilin dot I ∧ IsIdealBilin circ I) :=
  by rfl

/-- Unfolding equivalence for `TransposedNovikovPoisson.IsTransposedNovikovPoissonIdeal`. -/
theorem isTransposedNovikovPoissonIdeal_iff {dot circ : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A} :
    IsTransposedNovikovPoissonIdeal dot circ I ↔ IsIdealBilin dot I ∧ IsIdealBilin circ I :=
  Iff.rfl

/-- A transposed Novikov–Poisson algebra `(A, dot, circ)` is *simple* if it is a nontrivial
transposed Novikov–Poisson algebra (`dot ≠ 0` and `circ ≠ 0`) and its only ideals are `⊥` and
`⊤`. -/
def IsSimpleTransposedNovikovPoisson (dot circ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsTransposedNovikovPoisson dot circ ∧ ¬ IsTrivialTransposedNovikovPoisson dot circ ∧
    ∀ I : Submodule R A, IsTransposedNovikovPoissonIdeal dot circ I → I = ⊥ ∨ I = ⊤

/-- Definitional unfolding of `TransposedNovikovPoisson.IsSimpleTransposedNovikovPoisson`. -/
theorem isSimpleTransposedNovikovPoisson_def (dot circ : A →ₗ[R] A →ₗ[R] A) :
    IsSimpleTransposedNovikovPoisson dot circ =
      (IsTransposedNovikovPoisson dot circ ∧ ¬ IsTrivialTransposedNovikovPoisson dot circ ∧
        ∀ I : Submodule R A, IsTransposedNovikovPoissonIdeal dot circ I → I = ⊥ ∨ I = ⊤) :=
  by rfl

/-- Unfolding equivalence for `TransposedNovikovPoisson.IsSimpleTransposedNovikovPoisson`. -/
theorem isSimpleTransposedNovikovPoisson_iff {dot circ : A →ₗ[R] A →ₗ[R] A} :
    IsSimpleTransposedNovikovPoisson dot circ ↔
      IsTransposedNovikovPoisson dot circ ∧ ¬ IsTrivialTransposedNovikovPoisson dot circ ∧
        ∀ I : Submodule R A, IsTransposedNovikovPoissonIdeal dot circ I → I = ⊥ ∨ I = ⊤ :=
  Iff.rfl

/-- A *transposed quasi-ideal* of `(A, dot, circ)` is a proper nonzero submodule `I` (`I ≠ ⊥`,
`I ≠ ⊤`) that is an ideal of `(A, circ)` and satisfies `(A · I) ∘ A ⊆ I` and `A ∘ (A · I) ⊆ I`. -/
def IsTransposedQuasiIdeal (dot circ : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) : Prop :=
  I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsIdealBilin circ I ∧
    (∀ a : A, ∀ x ∈ I, ∀ b : A, circ (dot a x) b ∈ I) ∧
    (∀ b a : A, ∀ x ∈ I, circ b (dot a x) ∈ I)

/-- Definitional unfolding of `TransposedNovikovPoisson.IsTransposedQuasiIdeal`. -/
theorem isTransposedQuasiIdeal_def (dot circ : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) :
    IsTransposedQuasiIdeal dot circ I =
      (I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsIdealBilin circ I ∧
        (∀ a : A, ∀ x ∈ I, ∀ b : A, circ (dot a x) b ∈ I) ∧
        (∀ b a : A, ∀ x ∈ I, circ b (dot a x) ∈ I)) :=
  by rfl

/-- Unfolding equivalence for `TransposedNovikovPoisson.IsTransposedQuasiIdeal`. -/
theorem isTransposedQuasiIdeal_iff {dot circ : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A} :
    IsTransposedQuasiIdeal dot circ I ↔
      I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsIdealBilin circ I ∧
        (∀ a : A, ∀ x ∈ I, ∀ b : A, circ (dot a x) b ∈ I) ∧
        (∀ b a : A, ∀ x ∈ I, circ b (dot a x) ∈ I) :=
  Iff.rfl

end SimpleAndQuasiIdeals

end TransposedNovikovPoisson
