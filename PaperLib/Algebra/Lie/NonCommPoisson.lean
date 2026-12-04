/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import PaperLib.Geometry.Lie.ComplexProduct
public import TauCeti.Algebra.Lie.Derivation.Basic

import Mathlib.Tactic.Abel

/-!
# Non-Commutative Poisson Algebras, Algebraic Derivations, and Generalized Derivations

Coordinate-free theory of non-commutative Poisson algebras (`LinearMap.IsNonCommPoisson`) over a
commutative ring `F`, algebra derivations of arbitrary `F`-bilinear products
(`LinearMap.IsAlgDeriv`), right-adjoint operators (`LinearMap.rightAd`), Poisson morphisms and
equivalences (`LinearMap.IsNonCommPoissonHom`, `LinearMap.IsNonCommPoissonEquiv`), and
Leger–Lucks generalized derivation pairs `(μ, λ)` satisfying `λ([a, b]) = [λ(a), b] - [a, μ(b)]`
(`LinearMap.IsGenDerivPair`).

Using explicit `F`-bilinear maps `mul, brack : P →ₗ[F] P →ₗ[F] P` avoids `Bracket` typeclass
diamonds with `Ring.instBracket` and avoids commutativity or characteristic-`≠ 2` restrictions,
while bridging directly to `TauCeti.derivationLieAlgebra`, Mathlib `Derivation`, and
`LinearMap.IsPoissonBracket`.

## Main definitions

- `LinearMap.IsAlgDeriv`, `LinearMap.algDerivSubmodule`: algebra derivations for an arbitrary
  `F`-bilinear product and their `F`-submodule.
- `LinearMap.IsNonCommPoisson`: non-commutative Poisson structures `(mul, brack)`.
- `LinearMap.rightAd`: right-adjoint endomorphism `q ↦ (x ↦ brack x q)`.
- `LinearMap.IsNonCommPoissonHom`, `LinearMap.IsNonCommPoissonEquiv`: morphisms and equivalences
  of non-commutative Poisson algebras.
- `LinearMap.IsGenDerivPair`, `LinearMap.genDerivSubmodule`: Leger–Lucks generalized derivation
  pairs and their `F`-submodule.

## Main results

- `LinearMap.isAlgDeriv_iff_mem_derivationLieAlgebra`, `LinearMap.isAlgDeriv_iff_derivation`,
  `LinearMap.IsAlgDeriv.conj`: bridges to `TauCeti.derivationLieAlgebra` and `Derivation`, and
  conjugation invariance.
- `LinearMap.isNonCommPoisson_zero_bracket`,
  `LinearMap.isNonCommPoisson_commBracket_of_isAssociative`,
  `LinearMap.isNonCommPoisson_iff_isPoissonBracket`,
  `LinearMap.isNonCommPoissonHom_iff_isPoissonAlgHom`: zero/commutator non-commutative Poisson
  algebras and equivalence with commutative Poisson brackets and homomorphisms.
- `LinearMap.rightAd_eq_neg_of_isLieBracket`, `LinearMap.IsNonCommPoisson.isAlgDeriv_rightAd`,
  `LinearMap.IsNonCommPoisson.isAlgDeriv_left_apply`,
  `LinearMap.IsNonCommPoissonEquiv.conj_rightAd`, `LinearMap.IsNonCommPoissonEquiv.conj_leftMul`,
  `LinearMap.IsNonCommPoissonEquiv.conj_rightMul`: adjoint derivations and equivalence conjugation.
- `LinearMap.isGenDerivPair_neg_rightAd_rightAd`,
  `LinearMap.isGenDerivPair_sub_rightAd_add_rightAd_iff`, `LinearMap.IsGenDerivPair.conj`,
  `LinearMap.isGenDerivPair_lieBracket_iff`: inner adjoint pairs, shift invariance, conjugation,
  and Lie algebra bridge.
- `LinearMap.isNonCommPoisson_matrix_commBracket`,
  `LinearMap.not_isGenDerivPair_matrix_id_zero`: `2 × 2` rational matrix witnesses.

## References

- P. Xu, *"Noncommutative Poisson algebras"*, *Amer. J. Math.* 116 (1994), no. 1, 101–125.
- F. Kubo, *"Finite-dimensional non-commutative Poisson algebras"*, *J. Pure Appl. Algebra* 113
  (1996), no. 3, 307–314.
- G. F. Leger and E. M. Lucks, *"Generalized derivations of Lie algebras"*, *J. Algebra* 228
  (2000), no. 1, 165–203.

## Tags

non-commutative Poisson algebra, algebra derivation, generalized derivation, Lie algebra
-/

public section

namespace LinearMap

section AlgDeriv

variable {F A : Type*} [CommRing F] [AddCommGroup A] [Module F A]

/-- An `F`-linear endomorphism `d : Module.End F A` is an **algebra derivation** with respect to
an `F`-bilinear multiplication `mul : A →ₗ[F] A →ₗ[F] A` if `d (mul x y) = mul (d x) y +
mul x (d y)` for all `x, y : A`. -/
@[expose] def IsAlgDeriv (mul : A →ₗ[F] A →ₗ[F] A) (d : Module.End F A) : Prop :=
  ∀ x y : A, d (mul x y) = mul (d x) y + mul x (d y)

/-- Definitional unfolding of `LinearMap.IsAlgDeriv`. -/
theorem isAlgDeriv_def (mul : A →ₗ[F] A →ₗ[F] A) (d : Module.End F A) :
    IsAlgDeriv mul d = (∀ x y : A, d (mul x y) = mul (d x) y + mul x (d y)) := rfl

/-- Characterization of `LinearMap.IsAlgDeriv`. -/
theorem isAlgDeriv_iff {mul : A →ₗ[F] A →ₗ[F] A} {d : Module.End F A} :
    IsAlgDeriv mul d ↔ ∀ x y : A, d (mul x y) = mul (d x) y + mul x (d y) := Iff.rfl

/-- Applying an algebra derivation to a product expands by the Leibniz rule. -/
theorem IsAlgDeriv.map_mul {mul : A →ₗ[F] A →ₗ[F] A} {d : Module.End F A}
    (h : IsAlgDeriv mul d) (x y : A) : d (mul x y) = mul (d x) y + mul x (d y) :=
  h x y

/-- The zero endomorphism is an algebra derivation for any bilinear multiplication. -/
theorem isAlgDeriv_zero (mul : A →ₗ[F] A →ₗ[F] A) : IsAlgDeriv mul (0 : Module.End F A) :=
  fun _ _ ↦ by simp

/-- Sums of algebra derivations are algebra derivations. -/
theorem IsAlgDeriv.add {mul : A →ₗ[F] A →ₗ[F] A} {d₁ d₂ : Module.End F A}
    (h₁ : IsAlgDeriv mul d₁) (h₂ : IsAlgDeriv mul d₂) : IsAlgDeriv mul (d₁ + d₂) := fun x y ↦ by
  simp only [LinearMap.add_apply, h₁ x y, h₂ x y, map_add]
  abel

/-- Negations of algebra derivations are algebra derivations. -/
theorem IsAlgDeriv.neg {mul : A →ₗ[F] A →ₗ[F] A} {d : Module.End F A}
    (h : IsAlgDeriv mul d) : IsAlgDeriv mul (-d) := fun x y ↦ by
  simp only [LinearMap.neg_apply, h x y, map_neg]
  abel

/-- Differences of algebra derivations are algebra derivations. -/
theorem IsAlgDeriv.sub {mul : A →ₗ[F] A →ₗ[F] A} {d₁ d₂ : Module.End F A}
    (h₁ : IsAlgDeriv mul d₁) (h₂ : IsAlgDeriv mul d₂) : IsAlgDeriv mul (d₁ - d₂) := fun x y ↦ by
  simp only [LinearMap.sub_apply, h₁ x y, h₂ x y, map_sub]
  abel

/-- Scalar multiples of algebra derivations are algebra derivations. -/
theorem IsAlgDeriv.smul {mul : A →ₗ[F] A →ₗ[F] A} (c : F) {d : Module.End F A}
    (h : IsAlgDeriv mul d) : IsAlgDeriv mul (c • d) := fun x y ↦ by
  simp only [LinearMap.smul_apply, h x y, map_smul, smul_add]

variable (F A) in
/-- The `F`-submodule of algebra derivations of `(A, mul)`. -/
@[expose] def algDerivSubmodule (mul : A →ₗ[F] A →ₗ[F] A) : Submodule F (Module.End F A) where
  carrier := {d | IsAlgDeriv mul d}
  zero_mem' := isAlgDeriv_zero mul
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.smul c

variable (F A) in
/-- Definitional unfolding of `LinearMap.algDerivSubmodule`. -/
theorem algDerivSubmodule_def (mul : A →ₗ[F] A →ₗ[F] A) :
    algDerivSubmodule F A mul =
      { carrier := {d | IsAlgDeriv mul d}
        zero_mem' := isAlgDeriv_zero mul
        add_mem' := fun h₁ h₂ ↦ h₁.add h₂
        smul_mem' := fun c _ h ↦ h.smul c } := rfl

/-- Membership in `LinearMap.algDerivSubmodule` unfolds to `LinearMap.IsAlgDeriv`. -/
@[simp, grind =]
theorem mem_algDerivSubmodule_iff {mul : A →ₗ[F] A →ₗ[F] A} {d : Module.End F A} :
    d ∈ algDerivSubmodule F A mul ↔ IsAlgDeriv mul d := Iff.rfl

/-- Conjugation by a bilinear-product equivalence preserves `LinearMap.IsAlgDeriv`. -/
theorem IsAlgDeriv.conj {A' : Type*} [AddCommGroup A'] [Module F A']
    {mul : A →ₗ[F] A →ₗ[F] A} {mul' : A' →ₗ[F] A' →ₗ[F] A'}
    (ψ : A ≃ₗ[F] A') (hψ : ∀ x y : A, ψ (mul x y) = mul' (ψ x) (ψ y))
    {d : Module.End F A} (hd : IsAlgDeriv mul d) :
    IsAlgDeriv mul' (ψ.toLinearMap ∘ₗ d ∘ₗ ψ.symm.toLinearMap) := by
  intro x y
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hmul : mul' x y = ψ (mul (ψ.symm x) (ψ.symm y)) := by
    rw [hψ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [hmul, LinearEquiv.symm_apply_apply, hd, map_add, hψ, hψ,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Bridge between `LinearMap.IsAlgDeriv (LinearMap.mul F B)` and
`TauCeti.derivationLieAlgebra F B` on any non-unital non-associative `F`-algebra `B`. -/
theorem isAlgDeriv_iff_mem_derivationLieAlgebra {B : Type*} [NonUnitalNonAssocRing B] [Module F B]
    [SMulCommClass F B B] [IsScalarTower F B B] (d : Module.End F B) :
    IsAlgDeriv (LinearMap.mul F B) d ↔ d ∈ TauCeti.derivationLieAlgebra F B := by
  rw [isAlgDeriv_iff, TauCeti.mem_derivationLieAlgebra]
  rfl

/-- Bridge between `LinearMap.IsAlgDeriv (LinearMap.mul F B)` and Mathlib's `Derivation F B B`
for a commutative unital `F`-algebra `B`. -/
theorem isAlgDeriv_iff_derivation {B : Type*} [CommRing B] [Algebra F B] (d : Module.End F B) :
    IsAlgDeriv (LinearMap.mul F B) d ↔ ∃ D : Derivation F B B, D.toLinearMap = d := by
  rw [isAlgDeriv_iff_mem_derivationLieAlgebra]
  constructor
  · intro hd
    refine ⟨TauCeti.derivationEquivDerivationLieAlgebra.symm ⟨d, hd⟩, ?_⟩
    ext x
    exact TauCeti.derivationEquivDerivationLieAlgebra_symm_apply ⟨d, hd⟩ x
  · rintro ⟨D, rfl⟩
    rw [TauCeti.mem_derivationLieAlgebra]
    intro x y
    simp only [Derivation.coeFn_coe, D.leibniz x y, smul_eq_mul]
    ring

end AlgDeriv

section NonCommPoisson

variable {F P : Type*} [CommRing F] [AddCommGroup P] [Module F P]

/-- A pair `(mul, brack)` of `F`-bilinear maps on `P` makes `(P, mul, brack)` a
**non-commutative Poisson algebra** if `mul` is associative, `brack` is an alternating Lie
bracket, and the Leibniz rule `brack (mul x y) z = mul x (brack y z) + mul (brack x z) y` holds
for all `x, y, z : P`. -/
@[expose] def IsNonCommPoisson (mul brack : P →ₗ[F] P →ₗ[F] P) : Prop :=
  IsAssociative mul ∧ IsLieBracket brack ∧
    ∀ x y z : P, brack (mul x y) z = mul x (brack y z) + mul (brack x z) y

/-- Definitional unfolding of `LinearMap.IsNonCommPoisson`. -/
theorem isNonCommPoisson_def (mul brack : P →ₗ[F] P →ₗ[F] P) :
    IsNonCommPoisson mul brack =
      (IsAssociative mul ∧ IsLieBracket brack ∧
        ∀ x y z : P, brack (mul x y) z = mul x (brack y z) + mul (brack x z) y) := rfl

/-- Characterization of `LinearMap.IsNonCommPoisson`. -/
theorem isNonCommPoisson_iff {mul brack : P →ₗ[F] P →ₗ[F] P} :
    IsNonCommPoisson mul brack ↔
      IsAssociative mul ∧ IsLieBracket brack ∧
        ∀ x y z : P, brack (mul x y) z = mul x (brack y z) + mul (brack x z) y := Iff.rfl

/-- Associativity of the product in a non-commutative Poisson algebra. -/
theorem IsNonCommPoisson.isAssociative {mul brack : P →ₗ[F] P →ₗ[F] P}
    (h : IsNonCommPoisson mul brack) : IsAssociative mul := h.1

/-- Lie bracket axioms in a non-commutative Poisson algebra. -/
theorem IsNonCommPoisson.isLieBracket {mul brack : P →ₗ[F] P →ₗ[F] P}
    (h : IsNonCommPoisson mul brack) : IsLieBracket brack := h.2.1

/-- Right-argument Leibniz rule `[x · y, z] = x · [y, z] + [x, z] · y`. -/
theorem IsNonCommPoisson.leibniz {mul brack : P →ₗ[F] P →ₗ[F] P}
    (h : IsNonCommPoisson mul brack) (x y z : P) :
    brack (mul x y) z = mul x (brack y z) + mul (brack x z) y := h.2.2 x y z

/-- Skew-symmetry `brack x y = -brack y x` in a non-commutative Poisson algebra. -/
theorem IsNonCommPoisson.skew {mul brack : P →ₗ[F] P →ₗ[F] P}
    (h : IsNonCommPoisson mul brack) (x y : P) : brack x y = -brack y x :=
  h.isLieBracket.skew y x

/-- Left-argument Leibniz rule `[z, x · y] = x · [z, y] + [z, x] · y`. -/
theorem IsNonCommPoisson.leibniz_left_arg {mul brack : P →ₗ[F] P →ₗ[F] P}
    (h : IsNonCommPoisson mul brack) (z x y : P) :
    brack z (mul x y) = mul x (brack z y) + mul (brack z x) y := by
  rw [h.skew z (mul x y), h.leibniz x y z, h.skew y z, h.skew x z]
  simp only [map_neg, LinearMap.neg_apply, neg_add]
  abel

/-- Any associative `F`-bilinear algebra equipped with the zero bracket is a non-commutative
Poisson algebra. -/
theorem isNonCommPoisson_zero_bracket {mul : P →ₗ[F] P →ₗ[F] P} (hmul : IsAssociative mul) :
    IsNonCommPoisson mul (0 : P →ₗ[F] P →ₗ[F] P) :=
  ⟨hmul, ⟨fun _ ↦ rfl, fun _ _ _ ↦ by simp⟩, fun _ _ _ ↦ by simp⟩

/-- Any associative `F`-bilinear algebra equipped with its commutator bracket `commBracket mul`
is a non-commutative Poisson algebra. -/
theorem isNonCommPoisson_commBracket_of_isAssociative {mul : P →ₗ[F] P →ₗ[F] P}
    (hmul : IsAssociative mul) :
    IsNonCommPoisson mul (commBracket mul) := by
  refine ⟨hmul, (isLeftSymmetric_of_isAssociative hmul).isLieAdmissible.isLieBracket_commBracket,
    fun x y z ↦ ?_⟩
  simp only [commBracket_apply, map_sub, LinearMap.sub_apply, hmul x y z, hmul z x y, hmul x z y]
  abel

/-- Over a commutative `F`-algebra `R`, `LinearMap.IsNonCommPoisson (LinearMap.mul F R) B` is
equivalent to `LinearMap.IsPoissonBracket B`. -/
theorem isNonCommPoisson_iff_isPoissonBracket {R : Type*} [CommRing R] [Algebra F R]
    (B : R →ₗ[F] R →ₗ[F] R) :
    IsNonCommPoisson (LinearMap.mul F R) B ↔ B.IsPoissonBracket := by
  rw [isNonCommPoisson_iff, isPoissonBracket_iff]
  refine ⟨fun ⟨_, ⟨hself, hjac⟩, hleib⟩ ↦ ⟨hself, hjac, fun x y z ↦ ?_⟩,
    fun ⟨hself, hjac, hleib⟩ ↦ ⟨Associative.isAssociative_mul, ⟨hself, hjac⟩, fun x y z ↦ ?_⟩⟩
  · have hL := hleib y z x
    simp only [mul_apply'] at hL ⊢
    rw [bracket_skew_of_self hself (y * z) x, hL, bracket_skew_of_self hself x y,
      bracket_skew_of_self hself x z]
    ring
  · have hL := hleib z x y
    simp only [mul_apply'] at hL ⊢
    rw [bracket_skew_of_self hself z (x * y), hL, bracket_skew_of_self hself x z,
      bracket_skew_of_self hself y z]
    ring

end NonCommPoisson

section RightAdjoint

variable {F L P : Type*} [CommRing F] [AddCommGroup L] [Module F L]
  [AddCommGroup P] [Module F P]

/-- The right-adjoint endomorphism `rightAd brack q : x ↦ brack x q`, matching the
right-adjoint convention `ad_q(x) = [x, q]`. -/
@[expose] def rightAd (brack : L →ₗ[F] L →ₗ[F] L) (q : L) : Module.End F L := brack.flip q

/-- Definitional unfolding of `LinearMap.rightAd`. -/
theorem rightAd_def (brack : L →ₗ[F] L →ₗ[F] L) (q : L) :
    rightAd brack q = brack.flip q := rfl

/-- Evaluation of `LinearMap.rightAd`. -/
@[simp, grind =]
theorem rightAd_apply (brack : L →ₗ[F] L →ₗ[F] L) (q x : L) :
    rightAd brack q x = brack x q := rfl

/-- The right-adjoint operator at `0` is the zero endomorphism. -/
@[simp, grind =]
theorem rightAd_zero (brack : L →ₗ[F] L →ₗ[F] L) : rightAd brack 0 = 0 :=
  map_zero brack.flip

/-- Additivity of `LinearMap.rightAd` in the acting element. -/
theorem rightAd_add (brack : L →ₗ[F] L →ₗ[F] L) (q₁ q₂ : L) :
    rightAd brack (q₁ + q₂) = rightAd brack q₁ + rightAd brack q₂ :=
  map_add brack.flip q₁ q₂

/-- Negation compatibility of `LinearMap.rightAd` in the acting element. -/
theorem rightAd_neg (brack : L →ₗ[F] L →ₗ[F] L) (q : L) :
    rightAd brack (-q) = -rightAd brack q :=
  map_neg brack.flip q

/-- Subtraction compatibility of `LinearMap.rightAd` in the acting element. -/
theorem rightAd_sub (brack : L →ₗ[F] L →ₗ[F] L) (q₁ q₂ : L) :
    rightAd brack (q₁ - q₂) = rightAd brack q₁ - rightAd brack q₂ :=
  map_sub brack.flip q₁ q₂

/-- Scalar linearity of `LinearMap.rightAd` in the acting element. -/
theorem rightAd_smul (brack : L →ₗ[F] L →ₗ[F] L) (c : F) (q : L) :
    rightAd brack (c • q) = c • rightAd brack q :=
  map_smul brack.flip c q

/-- When `brack` is an alternating Lie bracket, `rightAd brack q = -brack q`. -/
theorem rightAd_eq_neg_of_isLieBracket {brack : L →ₗ[F] L →ₗ[F] L} (h : IsLieBracket brack)
    (q : L) : rightAd brack q = -brack q := by
  ext x
  exact h.skew q x

/-- In a non-commutative Poisson algebra, `rightAd brack z` (`x ↦ [x, z]`) is an algebra
derivation of `(P, mul)` for every `z : P`. -/
theorem IsNonCommPoisson.isAlgDeriv_rightAd {mul brack : P →ₗ[F] P →ₗ[F] P}
    (h : IsNonCommPoisson mul brack) (z : P) :
    IsAlgDeriv mul (rightAd brack z) := fun x y ↦ by
  simp only [rightAd_apply, h.leibniz x y z, add_comm]

/-- In a non-commutative Poisson algebra, `brack z` (`x ↦ [z, x]`) is an algebra derivation
of `(P, mul)` for every `z : P`. -/
theorem IsNonCommPoisson.isAlgDeriv_left_apply {mul brack : P →ₗ[F] P →ₗ[F] P}
    (h : IsNonCommPoisson mul brack) (z : P) :
    IsAlgDeriv mul (brack z) := fun x y ↦ by
  rw [h.leibniz_left_arg z x y, add_comm]

end RightAdjoint

section PoissonMorphisms

variable {F P₁ P₂ P₃ : Type*} [CommRing F]
  [AddCommGroup P₁] [Module F P₁] [AddCommGroup P₂] [Module F P₂]
  [AddCommGroup P₃] [Module F P₃]

/-- An `F`-linear map `φ : P₁ →ₗ[F] P₂` is a **morphism of non-commutative Poisson algebras**
if it preserves both `mul` and `brack`. -/
@[expose] def IsNonCommPoissonHom (mul₁ brack₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁)
    (mul₂ brack₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂) (φ : P₁ →ₗ[F] P₂) : Prop :=
  (∀ x y : P₁, φ (mul₁ x y) = mul₂ (φ x) (φ y)) ∧
    ∀ x y : P₁, φ (brack₁ x y) = brack₂ (φ x) (φ y)

/-- Definitional unfolding of `LinearMap.IsNonCommPoissonHom`. -/
theorem isNonCommPoissonHom_def (mul₁ brack₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁)
    (mul₂ brack₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂) (φ : P₁ →ₗ[F] P₂) :
    IsNonCommPoissonHom mul₁ brack₁ mul₂ brack₂ φ =
      ((∀ x y : P₁, φ (mul₁ x y) = mul₂ (φ x) (φ y)) ∧
        ∀ x y : P₁, φ (brack₁ x y) = brack₂ (φ x) (φ y)) := rfl

/-- Characterization of `LinearMap.IsNonCommPoissonHom`. -/
theorem isNonCommPoissonHom_iff {mul₁ brack₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁}
    {mul₂ brack₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {φ : P₁ →ₗ[F] P₂} :
    IsNonCommPoissonHom mul₁ brack₁ mul₂ brack₂ φ ↔
      (∀ x y : P₁, φ (mul₁ x y) = mul₂ (φ x) (φ y)) ∧
        ∀ x y : P₁, φ (brack₁ x y) = brack₂ (φ x) (φ y) := Iff.rfl

/-- A non-commutative Poisson morphism preserves the bilinear multiplication. -/
theorem IsNonCommPoissonHom.map_mul {mul₁ brack₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁}
    {mul₂ brack₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {φ : P₁ →ₗ[F] P₂}
    (hφ : IsNonCommPoissonHom mul₁ brack₁ mul₂ brack₂ φ) (x y : P₁) :
    φ (mul₁ x y) = mul₂ (φ x) (φ y) := hφ.1 x y

/-- A non-commutative Poisson morphism preserves the bilinear Lie bracket. -/
theorem IsNonCommPoissonHom.map_brack {mul₁ brack₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁}
    {mul₂ brack₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {φ : P₁ →ₗ[F] P₂}
    (hφ : IsNonCommPoissonHom mul₁ brack₁ mul₂ brack₂ φ) (x y : P₁) :
    φ (brack₁ x y) = brack₂ (φ x) (φ y) := hφ.2 x y

/-- The identity linear map is a non-commutative Poisson morphism. -/
theorem isNonCommPoissonHom_id (mul brack : P₁ →ₗ[F] P₁ →ₗ[F] P₁) :
    IsNonCommPoissonHom mul brack mul brack LinearMap.id :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Composition of non-commutative Poisson morphisms is a non-commutative Poisson morphism. -/
theorem IsNonCommPoissonHom.comp {mul₁ brack₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁}
    {mul₂ brack₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {mul₃ brack₃ : P₃ →ₗ[F] P₃ →ₗ[F] P₃}
    {ψ : P₂ →ₗ[F] P₃} {φ : P₁ →ₗ[F] P₂}
    (hψ : IsNonCommPoissonHom mul₂ brack₂ mul₃ brack₃ ψ)
    (hφ : IsNonCommPoissonHom mul₁ brack₁ mul₂ brack₂ φ) :
    IsNonCommPoissonHom mul₁ brack₁ mul₃ brack₃ (ψ.comp φ) :=
  ⟨fun x y ↦ by simp only [LinearMap.comp_apply, hφ.1 x y, hψ.1 (φ x) (φ y)],
   fun x y ↦ by simp only [LinearMap.comp_apply, hφ.2 x y, hψ.2 (φ x) (φ y)]⟩

/-- Over commutative `F`-algebras, `IsNonCommPoissonHom` for an algebra map coincides with
`LinearMap.IsPoissonAlgHom`. -/
theorem isNonCommPoissonHom_iff_isPoissonAlgHom {R₁ R₂ : Type*} [CommRing R₁] [Algebra F R₁]
    [CommRing R₂] [Algebra F R₂] {B₁ : R₁ →ₗ[F] R₁ →ₗ[F] R₁} {B₂ : R₂ →ₗ[F] R₂ →ₗ[F] R₂}
    (φ : R₁ →ₐ[F] R₂) :
    IsNonCommPoissonHom (LinearMap.mul F R₁) B₁ (LinearMap.mul F R₂) B₂ φ.toLinearMap ↔
      IsPoissonAlgHom B₁ B₂ φ := by
  rw [isNonCommPoissonHom_iff, isPoissonAlgHom_iff]
  exact and_iff_right fun x y ↦ map_mul φ x y

/-- An `F`-linear equivalence `ψ : P₁ ≃ₗ[F] P₂` is a **non-commutative Poisson isomorphism** if
it preserves both `mul` and `brack`. -/
@[expose] def IsNonCommPoissonEquiv (mul₁ brack₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁)
    (mul₂ brack₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂) (ψ : P₁ ≃ₗ[F] P₂) : Prop :=
  IsNonCommPoissonHom mul₁ brack₁ mul₂ brack₂ ψ.toLinearMap

/-- Definitional unfolding of `LinearMap.IsNonCommPoissonEquiv`. -/
theorem isNonCommPoissonEquiv_def (mul₁ brack₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁)
    (mul₂ brack₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂) (ψ : P₁ ≃ₗ[F] P₂) :
    IsNonCommPoissonEquiv mul₁ brack₁ mul₂ brack₂ ψ =
      IsNonCommPoissonHom mul₁ brack₁ mul₂ brack₂ ψ.toLinearMap := rfl

/-- Characterization of `LinearMap.IsNonCommPoissonEquiv`. -/
theorem isNonCommPoissonEquiv_iff {mul₁ brack₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁}
    {mul₂ brack₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {ψ : P₁ ≃ₗ[F] P₂} :
    IsNonCommPoissonEquiv mul₁ brack₁ mul₂ brack₂ ψ ↔
      (∀ x y : P₁, ψ (mul₁ x y) = mul₂ (ψ x) (ψ y)) ∧
        ∀ x y : P₁, ψ (brack₁ x y) = brack₂ (ψ x) (ψ y) := Iff.rfl

/-- The underlying linear map of a non-commutative Poisson isomorphism is a non-commutative
Poisson morphism. -/
theorem IsNonCommPoissonEquiv.isNonCommPoissonHom {mul₁ brack₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁}
    {mul₂ brack₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {ψ : P₁ ≃ₗ[F] P₂}
    (hψ : IsNonCommPoissonEquiv mul₁ brack₁ mul₂ brack₂ ψ) :
    IsNonCommPoissonHom mul₁ brack₁ mul₂ brack₂ ψ.toLinearMap := hψ

/-- A non-commutative Poisson isomorphism preserves the bilinear multiplication. -/
theorem IsNonCommPoissonEquiv.map_mul {mul₁ brack₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁}
    {mul₂ brack₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {ψ : P₁ ≃ₗ[F] P₂}
    (hψ : IsNonCommPoissonEquiv mul₁ brack₁ mul₂ brack₂ ψ) (x y : P₁) :
    ψ (mul₁ x y) = mul₂ (ψ x) (ψ y) := hψ.1 x y

/-- A non-commutative Poisson isomorphism preserves the bilinear Lie bracket. -/
theorem IsNonCommPoissonEquiv.map_brack {mul₁ brack₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁}
    {mul₂ brack₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {ψ : P₁ ≃ₗ[F] P₂}
    (hψ : IsNonCommPoissonEquiv mul₁ brack₁ mul₂ brack₂ ψ) (x y : P₁) :
    ψ (brack₁ x y) = brack₂ (ψ x) (ψ y) := hψ.2 x y

/-- The identity equivalence is a non-commutative Poisson isomorphism. -/
theorem isNonCommPoissonEquiv_refl (mul brack : P₁ →ₗ[F] P₁ →ₗ[F] P₁) :
    IsNonCommPoissonEquiv mul brack mul brack (LinearEquiv.refl F P₁) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The inverse of a non-commutative Poisson isomorphism is a non-commutative Poisson
isomorphism. -/
theorem IsNonCommPoissonEquiv.symm {mul₁ brack₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁}
    {mul₂ brack₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {ψ : P₁ ≃ₗ[F] P₂}
    (hψ : IsNonCommPoissonEquiv mul₁ brack₁ mul₂ brack₂ ψ) :
    IsNonCommPoissonEquiv mul₂ brack₂ mul₁ brack₁ ψ.symm := by
  refine ⟨fun x y ↦ ψ.injective ?_, fun x y ↦ ψ.injective ?_⟩
  · simp only [LinearEquiv.coe_coe, ψ.apply_symm_apply, hψ.map_mul]
  · simp only [LinearEquiv.coe_coe, ψ.apply_symm_apply, hψ.map_brack]

/-- Composition of non-commutative Poisson isomorphisms is a non-commutative Poisson
isomorphism. -/
theorem IsNonCommPoissonEquiv.trans {mul₁ brack₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁}
    {mul₂ brack₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {mul₃ brack₃ : P₃ →ₗ[F] P₃ →ₗ[F] P₃}
    {ψ₁ : P₁ ≃ₗ[F] P₂} {ψ₂ : P₂ ≃ₗ[F] P₃}
    (h₁ : IsNonCommPoissonEquiv mul₁ brack₁ mul₂ brack₂ ψ₁)
    (h₂ : IsNonCommPoissonEquiv mul₂ brack₂ mul₃ brack₃ ψ₂) :
    IsNonCommPoissonEquiv mul₁ brack₁ mul₃ brack₃ (ψ₁.trans ψ₂) :=
  h₂.comp h₁

/-- Conjugating `rightAd brack₁ q` by a non-commutative Poisson isomorphism `ψ` yields
`rightAd brack₂ (ψ q)`. -/
theorem IsNonCommPoissonEquiv.conj_rightAd {mul₁ brack₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁}
    {mul₂ brack₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {ψ : P₁ ≃ₗ[F] P₂}
    (hψ : IsNonCommPoissonEquiv mul₁ brack₁ mul₂ brack₂ ψ) (q : P₁) :
    ψ.toLinearMap ∘ₗ rightAd brack₁ q ∘ₗ ψ.symm.toLinearMap = rightAd brack₂ (ψ q) := by
  ext x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, rightAd_apply, hψ.map_brack,
    LinearEquiv.apply_symm_apply]

/-- Conjugating right multiplication `rightMul mul₁ q` by `ψ` yields `rightMul mul₂ (ψ q)`. -/
theorem IsNonCommPoissonEquiv.conj_rightMul {mul₁ brack₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁}
    {mul₂ brack₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {ψ : P₁ ≃ₗ[F] P₂}
    (hψ : IsNonCommPoissonEquiv mul₁ brack₁ mul₂ brack₂ ψ) (q : P₁) :
    ψ.toLinearMap ∘ₗ rightMul mul₁ q ∘ₗ ψ.symm.toLinearMap = rightMul mul₂ (ψ q) := by
  ext x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, rightMul_apply, hψ.map_mul,
    LinearEquiv.apply_symm_apply]

/-- Conjugating left multiplication `leftMul mul₁ q` by `ψ` yields `leftMul mul₂ (ψ q)`. -/
theorem IsNonCommPoissonEquiv.conj_leftMul {mul₁ brack₁ : P₁ →ₗ[F] P₁ →ₗ[F] P₁}
    {mul₂ brack₂ : P₂ →ₗ[F] P₂ →ₗ[F] P₂} {ψ : P₁ ≃ₗ[F] P₂}
    (hψ : IsNonCommPoissonEquiv mul₁ brack₁ mul₂ brack₂ ψ) (q : P₁) :
    ψ.toLinearMap ∘ₗ leftMul mul₁ q ∘ₗ ψ.symm.toLinearMap = leftMul mul₂ (ψ q) := by
  ext x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, leftMul_apply, hψ.map_mul,
    LinearEquiv.apply_symm_apply]

end PoissonMorphisms

section GeneralizedDerivations

variable {F L : Type*} [CommRing F] [AddCommGroup L] [Module F L]

/-- A pair `(μ, lam)` of `F`-linear endomorphisms on `(L, brack)` is a **generalized derivation
pair** (`IsGenDerivPair`) if `lam (brack a b) = brack (lam a) b - brack a (μ b)` for all
`a, b : L`. In terms of Leger–Lucks generalized derivations `(D, D', D'')` satisfying
`D'' (brack a b) = brack (D a) b + brack a (D' b)`, this is the slice `(lam, -μ, lam)` with
argument order `(μ, lam)` and a minus sign on the second bracket term. -/
@[expose] def IsGenDerivPair (brack : L →ₗ[F] L →ₗ[F] L) (μ lam : Module.End F L) : Prop :=
  ∀ a b : L, lam (brack a b) = brack (lam a) b - brack a (μ b)

/-- Definitional unfolding of `LinearMap.IsGenDerivPair`. -/
theorem isGenDerivPair_def (brack : L →ₗ[F] L →ₗ[F] L) (μ lam : Module.End F L) :
    IsGenDerivPair brack μ lam =
      (∀ a b : L, lam (brack a b) = brack (lam a) b - brack a (μ b)) := rfl

/-- Characterization of `LinearMap.IsGenDerivPair`. -/
theorem isGenDerivPair_iff {brack : L →ₗ[F] L →ₗ[F] L} {μ lam : Module.End F L} :
    IsGenDerivPair brack μ lam ↔
      ∀ a b : L, lam (brack a b) = brack (lam a) b - brack a (μ b) := Iff.rfl

/-- Applying the second component `lam` of a generalized derivation pair `(μ, lam)` to a bracket
expands as `lam (brack a b) = brack (lam a) b - brack a (μ b)`. -/
theorem IsGenDerivPair.map_brack {brack : L →ₗ[F] L →ₗ[F] L} {μ lam : Module.End F L}
    (h : IsGenDerivPair brack μ lam) (a b : L) :
    lam (brack a b) = brack (lam a) b - brack a (μ b) := h a b

/-- The zero pair `(0, 0)` is a generalized derivation pair for any bilinear bracket. -/
theorem isGenDerivPair_zero (brack : L →ₗ[F] L →ₗ[F] L) :
    IsGenDerivPair brack (0 : Module.End F L) (0 : Module.End F L) := fun _ _ ↦ by simp

/-- Sums of generalized derivation pairs are generalized derivation pairs. -/
theorem IsGenDerivPair.add {brack : L →ₗ[F] L →ₗ[F] L} {μ₁ lam₁ μ₂ lam₂ : Module.End F L}
    (h₁ : IsGenDerivPair brack μ₁ lam₁) (h₂ : IsGenDerivPair brack μ₂ lam₂) :
    IsGenDerivPair brack (μ₁ + μ₂) (lam₁ + lam₂) := fun a b ↦ by
  simp only [LinearMap.add_apply, h₁ a b, h₂ a b, map_add]
  abel

/-- Negations of generalized derivation pairs are generalized derivation pairs. -/
theorem IsGenDerivPair.neg {brack : L →ₗ[F] L →ₗ[F] L} {μ lam : Module.End F L}
    (h : IsGenDerivPair brack μ lam) : IsGenDerivPair brack (-μ) (-lam) := fun a b ↦ by
  simp only [LinearMap.neg_apply, h a b, map_neg]
  abel

/-- Differences of generalized derivation pairs are generalized derivation pairs. -/
theorem IsGenDerivPair.sub {brack : L →ₗ[F] L →ₗ[F] L} {μ₁ lam₁ μ₂ lam₂ : Module.End F L}
    (h₁ : IsGenDerivPair brack μ₁ lam₁) (h₂ : IsGenDerivPair brack μ₂ lam₂) :
    IsGenDerivPair brack (μ₁ - μ₂) (lam₁ - lam₂) := fun a b ↦ by
  simp only [LinearMap.sub_apply, h₁ a b, h₂ a b, map_sub]
  abel

/-- Scalar multiples of generalized derivation pairs are generalized derivation pairs. -/
theorem IsGenDerivPair.smul {brack : L →ₗ[F] L →ₗ[F] L} (c : F) {μ lam : Module.End F L}
    (h : IsGenDerivPair brack μ lam) : IsGenDerivPair brack (c • μ) (c • lam) := fun a b ↦ by
  simp only [LinearMap.smul_apply, h a b, map_smul, smul_sub]

variable (F L) in
/-- The `F`-submodule of generalized derivation pairs `(μ, λ)` in `End_F(L) × End_F(L)`. -/
@[expose] def genDerivSubmodule (brack : L →ₗ[F] L →ₗ[F] L) :
    Submodule F (Module.End F L × Module.End F L) where
  carrier := {p | IsGenDerivPair brack p.1 p.2}
  zero_mem' := isGenDerivPair_zero brack
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ h := h.smul c

variable (F L) in
/-- Definitional unfolding of `LinearMap.genDerivSubmodule`. -/
theorem genDerivSubmodule_def (brack : L →ₗ[F] L →ₗ[F] L) :
    genDerivSubmodule F L brack =
      { carrier := {p | IsGenDerivPair brack p.1 p.2}
        zero_mem' := isGenDerivPair_zero brack
        add_mem' := fun h₁ h₂ ↦ h₁.add h₂
        smul_mem' := fun c _ h ↦ h.smul c } := rfl

/-- Membership in `LinearMap.genDerivSubmodule` unfolds to `LinearMap.IsGenDerivPair`. -/
@[simp, grind =]
theorem mem_genDerivSubmodule_iff {brack : L →ₗ[F] L →ₗ[F] L}
    {p : Module.End F L × Module.End F L} :
    p ∈ genDerivSubmodule F L brack ↔ IsGenDerivPair brack p.1 p.2 := Iff.rfl

/-- For any alternating Lie bracket `brack` and `q : L`, `(-rightAd brack q, rightAd brack q)`
is a generalized derivation pair. -/
theorem isGenDerivPair_neg_rightAd_rightAd {brack : L →ₗ[F] L →ₗ[F] L}
    (h : IsLieBracket brack) (q : L) :
    IsGenDerivPair brack (-rightAd brack q) (rightAd brack q) := fun a b ↦ by
  simp only [LinearMap.neg_apply, rightAd_apply, map_neg, sub_neg_eq_add]
  have hjac := (isLieBracket_iff.mp h).2 a b q
  have h1 : brack q (brack a b) = -brack (brack a b) q := h.skew (brack a b) q
  have h2 : brack b (brack q a) = -brack (brack q a) b := h.skew (brack q a) b
  have h3 : brack q a = -brack a q := h.skew a q
  rw [h1, h2, h3] at hjac
  have h4 : brack a (brack b q) + brack (brack a q) b - brack (brack a b) q = 0 := by
    simpa only [map_neg, LinearMap.neg_apply, neg_neg, sub_eq_add_neg] using hjac
  rw [add_comm (brack (brack a q) b) (brack a (brack b q))]
  exact (sub_eq_zero.mp h4).symm

/-- Shifting a pair `(μ, λ)` by `(-rightAd brack q, +rightAd brack q)` preserves the
generalized derivation condition `LinearMap.IsGenDerivPair`. -/
theorem isGenDerivPair_sub_rightAd_add_rightAd_iff {brack : L →ₗ[F] L →ₗ[F] L}
    (h : IsLieBracket brack) (q : L) (μ lam : Module.End F L) :
    IsGenDerivPair brack (μ - rightAd brack q) (lam + rightAd brack q) ↔
      IsGenDerivPair brack μ lam := by
  constructor
  · intro hs
    have hshift := hs.sub (isGenDerivPair_neg_rightAd_rightAd h q)
    simpa only [sub_neg_eq_add, sub_add_cancel, add_sub_cancel_right] using hshift
  · intro hp
    have hshift := hp.add (isGenDerivPair_neg_rightAd_rightAd h q)
    simpa only [← sub_eq_add_neg] using hshift

/-- Conjugation by a Lie-bracket equivalence preserves `LinearMap.IsGenDerivPair`. -/
theorem IsGenDerivPair.conj {L' : Type*} [AddCommGroup L'] [Module F L']
    {brack : L →ₗ[F] L →ₗ[F] L} {brack' : L' →ₗ[F] L' →ₗ[F] L'}
    (ψ : L ≃ₗ[F] L') (hψ : ∀ a b : L, ψ (brack a b) = brack' (ψ a) (ψ b))
    {μ lam : Module.End F L} (hp : IsGenDerivPair brack μ lam) :
    IsGenDerivPair brack'
      (ψ.toLinearMap ∘ₗ μ ∘ₗ ψ.symm.toLinearMap)
      (ψ.toLinearMap ∘ₗ lam ∘ₗ ψ.symm.toLinearMap) := by
  intro a b
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hbr : brack' a b = ψ (brack (ψ.symm a) (ψ.symm b)) := by
    rw [hψ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  rw [hbr, LinearEquiv.symm_apply_apply, hp, map_sub, hψ, hψ,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Bridge to Mathlib's `[LieRing G] [LieAlgebra F G]` via `LieAlgebra.lieBracket F G`. -/
theorem isGenDerivPair_lieBracket_iff {G : Type*} [LieRing G] [LieAlgebra F G]
    (μ lam : Module.End F G) :
    IsGenDerivPair (LieAlgebra.lieBracket F G) μ lam ↔
      ∀ a b : G, lam ⁅a, b⁆ = ⁅lam a, b⁆ - ⁅a, μ b⁆ := by
  simp only [isGenDerivPair_iff, LieAlgebra.lieBracket_apply]

end GeneralizedDerivations

section Witnesses

/-- Positive witness: `Matrix (Fin 2) (Fin 2) ℚ` with matrix multiplication and its commutator
bracket is a non-commutative Poisson algebra. -/
theorem isNonCommPoisson_matrix_commBracket :
    IsNonCommPoisson
      (LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ))
      (commBracket (LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ))) :=
  isNonCommPoisson_commBracket_of_isAssociative Associative.isAssociative_mul

/-- Negative generalized-derivation witness on `Matrix (Fin 2) (Fin 2) ℚ`: `(id, 0)` fails
`IsGenDerivPair` for the matrix commutator bracket. -/
theorem not_isGenDerivPair_matrix_id_zero :
    ¬ IsGenDerivPair
      (commBracket (LinearMap.mul ℚ (Matrix (Fin 2) (Fin 2) ℚ)))
      LinearMap.id 0 := by
  intro h
  let e01 : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0
  let e10 : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then 1 else 0
  have he := h e01 e10
  simp only [LinearMap.zero_apply, LinearMap.id_apply, commBracket_apply, mul_apply'] at he
  have h00 := congrFun (congrFun he 0) 0
  norm_num [e01, e10, Matrix.mul_apply, Fin.sum_univ_two] at h00

end Witnesses

end LinearMap
