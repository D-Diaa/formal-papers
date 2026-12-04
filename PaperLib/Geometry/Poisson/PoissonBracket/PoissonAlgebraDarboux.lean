module

public import PaperLib.Geometry.LieGroupoidCourant.PoissonManifolds
public import PaperLib.Geometry.Manifold.PoissonManifold.LiePoisson
public import PaperLib.RingTheory.Poisson.Polynomial.Darboux
public import TauCeti.Geometry.Symplectic.Manifold.Darboux
public import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis

import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.LinearAlgebra.Dual.Basis

/-!
# Commutative Poisson Algebras, Lie--Poisson Duals, and Constant-Rank Darboux Normal Forms

This module develops foundational structures and theorems in Poisson geometry over commutative
algebras, finite-dimensional Lie algebra duals, skew-symmetric bivectors, and constant-rank
symplectic foliations:

1. **Commutative Poisson algebras, Hamiltonian derivations, and Casimir centers**:
   `PoissonAlgebra`, Poisson algebra morphisms (`PoissonAlgebra.Hom`), Poisson ideals and quotients,
   the Hamiltonian derivation map `hamiltonianDerivation : P →ₗ[R] Derivation R P P`, its Lie
   algebra homomorphism `hamiltonianDerivationLieHom : A.LieCarrier →ₗ⁅R⁆ Derivation R P P`
   induced by `[X_f, X_g] = X_{{f, g}}`, and the Casimir center subalgebra `casimirSubalgebra A`
   characterized by `f ∈ casimirSubalgebra A ↔ hamiltonianDerivation A f = 0`.
2. **Canonical Kirillov--Kostant--Souriau (Lie--Poisson) brackets on `𝔤*`**:
   the smooth Lie--Poisson algebra `liePoissonAlgebra L` on `C^∞(𝔤*, ℝ)`, the algebraic
   symmetric-algebra Lie--Poisson structure `symmetricLiePoissonAlgebra R L`, and
   `liePoissonBracket_dualLieAlgebra`, packaging pointwise equality with the Kirillov bilinear
   form, the Lie algebra embedding `L →ₗ⁅ℝ⁆ (liePoissonAlgebra L).LieCarrier` on linear
   coordinates, uniqueness on linear coordinates, characterization of central linear Casimirs,
   and nondegeneracy of the Kirillov--Kostant--Souriau symplectic form on `𝔤 / 𝔤^μ`.
3. **Skew-symmetric bivectors, characteristic foliation charts, and full-rank Darboux charts**:
   polynomial bivector Poisson algebras, algebraic block-Darboux decomposition of finite-dimensional
   alternating forms and skew-symmetric matrices into `fromBlocks (Matrix.J (Fin r) K) 0 0 0` via
   `TauCeti`'s symplectic basis theorem on a complement of the kernel,
   `regularPoisson_characteristicFoliation_chart` (even constant rank, pointwise cotangent
   block-Darboux basis, and Frobenius foliation chart flattening `characteristicDist` onto `W`),
   and `fullRank_poisson_darbouxChart` giving local Darboux charts in the full-rank symplectic
   case (`P.rankAt x₀ = Module.finrank ℝ E`).
4. **Non-degenerate positive and negative witnesses**:
   explicit constant-rank-`2` product Poisson manifold `ℝ² × ℝ` admitting nonconstant Casimirs
   (directly instantiating `regularPoisson_characteristicFoliation_chart`) vs. the non-regular
   `𝔰𝔬(3)*` Lie--Poisson manifold whose rank jumps between `0` and `2`.

## References

* C. Laurent-Gengoux, A. Pichereau, and P. Vanhaecke, *Poisson Structures*, Grundlehren der
  mathematischen Wissenschaften 347, Springer, 2012, DOI `10.1007/978-3-642-31090-4`.
* I. Vaisman, *Lectures on the Geometry of Poisson Manifolds*, Progress in Mathematics 118,
  Birkhäuser, 1994, DOI `10.1007/978-3-0348-8495-2`.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2008, DOI `10.1007/978-3-540-45330-7`.
* A. Weinstein, *The local structure of Poisson manifolds*, J. Differential Geom. 18 (1983),
  no. 3, 523--557, DOI `10.4310/jdg/1214437787`.
-/

public section

open scoped ContDiff Manifold Matrix Topology
open Bundle FiberBundle Manifold TauCeti

namespace PaperLib.Geometry.Poisson

/-! ### 1. Commutative Poisson algebras, morphisms, ideals, and Casimir subalgebras -/

section PoissonAlgebraCore

/-- A commutative Poisson algebra over a commutative ring `R`, pairing a commutative `R`-algebra
`P` with an `R`-bilinear Poisson bracket `bracket : P →ₗ[R] P →ₗ[R] P`. -/
@[ext]
structure PoissonAlgebra (R : Type*) (P : Type*) [CommRing R] [CommRing P] [Algebra R P] where
  /-- The underlying `R`-bilinear Poisson bracket. -/
  bracket : P →ₗ[R] P →ₗ[R] P
  /-- Skew-symmetry (`{f, f} = 0`), Jacobi identity, and Leibniz derivation property. -/
  isPoissonBracket : bracket.IsPoissonBracket

namespace PoissonAlgebra

/-- Construct a `PoissonAlgebra` from an `R`-bilinear map satisfying
`LinearMap.IsPoissonBracket`. -/
@[expose]
def ofIsPoissonBracket {R : Type*} {P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (B : P →ₗ[R] P →ₗ[R] P) (hB : B.IsPoissonBracket) :
    PoissonAlgebra R P where
  bracket := B
  isPoissonBracket := hB

@[simp, grind =]
theorem bracket_ofIsPoissonBracket {R : Type*} {P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (B : P →ₗ[R] P →ₗ[R] P) (hB : B.IsPoissonBracket) :
    (ofIsPoissonBracket B hB).bracket = B :=
  rfl

/-- The trivial (abelian / zero) Poisson algebra structure on any commutative `R`-algebra `P`. -/
@[expose]
def zero (R P : Type*) [CommRing R] [CommRing P] [Algebra R P] : PoissonAlgebra R P where
  bracket := 0
  isPoissonBracket := LinearMap.isPoissonBracket_zero

variable {R : Type*} {P : Type*} [CommRing R] [CommRing P] [Algebra R P]

@[simp, grind =]
theorem zero_bracket (f g : P) : (zero R P).bracket f g = 0 :=
  rfl

@[simp, grind =]
theorem bracket_self (A : PoissonAlgebra R P) (f : P) : A.bracket f f = 0 :=
  A.isPoissonBracket.apply_self f

theorem bracket_skew (A : PoissonAlgebra R P) (f g : P) : A.bracket f g = -A.bracket g f :=
  A.isPoissonBracket.skew f g

theorem bracket_jacobi (A : PoissonAlgebra R P) (f g h : P) :
    A.bracket f (A.bracket g h) + A.bracket g (A.bracket h f) +
      A.bracket h (A.bracket f g) = 0 :=
  A.isPoissonBracket.jacobi f g h

theorem bracket_jacobi_leibniz (A : PoissonAlgebra R P) (f g h : P) :
    A.bracket f (A.bracket g h) = A.bracket (A.bracket f g) h + A.bracket g (A.bracket f h) :=
  A.isPoissonBracket.leibniz_bracket f g h

@[simp]
theorem bracket_mul_right (A : PoissonAlgebra R P) (f g h : P) :
    A.bracket f (g * h) = A.bracket f g * h + g * A.bracket f h :=
  A.isPoissonBracket.leibniz_right f g h

@[simp]
theorem bracket_mul_left (A : PoissonAlgebra R P) (f g h : P) :
    A.bracket (f * g) h = f * A.bracket g h + A.bracket f h * g :=
  A.isPoissonBracket.leibniz_left f g h

@[simp]
theorem bracket_one_right (A : PoissonAlgebra R P) (f : P) : A.bracket f 1 = 0 :=
  A.isPoissonBracket.apply_one_right f

@[simp]
theorem bracket_one_left (A : PoissonAlgebra R P) (f : P) : A.bracket 1 f = 0 :=
  A.isPoissonBracket.apply_one_left f

@[simp]
theorem bracket_algebraMap_right (A : PoissonAlgebra R P) (f : P) (r : R) :
    A.bracket f (algebraMap R P r) = 0 :=
  A.isPoissonBracket.apply_algebraMap_right f r

@[simp]
theorem bracket_algebraMap_left (A : PoissonAlgebra R P) (r : R) (f : P) :
    A.bracket (algebraMap R P r) f = 0 :=
  A.isPoissonBracket.apply_algebraMap_left r f

/-- The underlying `R`-Lie algebra carrier of a `PoissonAlgebra R P`, avoiding any typeclass
diamond with `Ring.instBracket` on the commutative ring `P`. -/
abbrev LieCarrier (A : PoissonAlgebra R P) : Type _ :=
  A.isPoissonBracket.PoissonLieAlgebra

/-- Canonical `R`-linear isomorphism between `A.LieCarrier` and `P`. -/
noncomputable def lieCarrierEquiv (A : PoissonAlgebra R P) : A.LieCarrier ≃ₗ[R] P :=
  A.isPoissonBracket.poissonLieAlgebraEquiv

@[simp, grind =]
theorem lieCarrierEquiv_lie (A : PoissonAlgebra R P) (x y : A.LieCarrier) :
    A.lieCarrierEquiv ⁅x, y⁆ = A.bracket (A.lieCarrierEquiv x) (A.lieCarrierEquiv y) :=
  A.isPoissonBracket.poissonLieAlgebraEquiv_lie x y

@[simp, grind =]
theorem lie_lieCarrierEquiv_symm (A : PoissonAlgebra R P) (f g : P) :
    ⁅A.lieCarrierEquiv.symm f, A.lieCarrierEquiv.symm g⁆ =
      A.lieCarrierEquiv.symm (A.bracket f g) :=
  A.isPoissonBracket.lie_poissonLieAlgebraEquiv_symm f g

/-- A morphism of commutative `R`-Poisson algebras: an `R`-algebra homomorphism preserving the
Poisson bracket. -/
@[ext]
structure Hom {P₁ P₂ : Type*} [CommRing P₁] [Algebra R P₁] [CommRing P₂] [Algebra R P₂]
    (A₁ : PoissonAlgebra R P₁) (A₂ : PoissonAlgebra R P₂) where
  /-- Underlying `R`-algebra homomorphism. -/
  toAlgHom : P₁ →ₐ[R] P₂
  /-- Compatibility with the Poisson brackets. -/
  map_bracket' : ∀ f g : P₁, toAlgHom (A₁.bracket f g) = A₂.bracket (toAlgHom f) (toAlgHom g)

instance instFunLike {P₁ P₂ : Type*} [CommRing P₁] [Algebra R P₁] [CommRing P₂] [Algebra R P₂]
    (A₁ : PoissonAlgebra R P₁) (A₂ : PoissonAlgebra R P₂) :
    FunLike (A₁.Hom A₂) P₁ P₂ where
  coe φ := φ.toAlgHom
  coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)

@[simp, grind =]
theorem map_bracket {P₁ P₂ : Type*} [CommRing P₁] [Algebra R P₁] [CommRing P₂] [Algebra R P₂]
    {A₁ : PoissonAlgebra R P₁} {A₂ : PoissonAlgebra R P₂} (φ : A₁.Hom A₂) (f g : P₁) :
    φ (A₁.bracket f g) = A₂.bracket (φ f) (φ g) :=
  φ.map_bracket' f g

/-- Identity Poisson algebra morphism. -/
@[expose]
def Hom.id (A : PoissonAlgebra R P) : A.Hom A where
  toAlgHom := AlgHom.id R P
  map_bracket' _ _ := rfl

@[simp]
theorem Hom.id_apply (A : PoissonAlgebra R P) (f : P) : Hom.id A f = f :=
  rfl

/-- Composition of Poisson algebra morphisms. -/
@[expose]
def Hom.comp {P₁ P₂ P₃ : Type*} [CommRing P₁] [Algebra R P₁] [CommRing P₂] [Algebra R P₂]
    [CommRing P₃] [Algebra R P₃] {A₁ : PoissonAlgebra R P₁} {A₂ : PoissonAlgebra R P₂}
    {A₃ : PoissonAlgebra R P₃} (ψ : A₂.Hom A₃) (φ : A₁.Hom A₂) : A₁.Hom A₃ where
  toAlgHom := ψ.toAlgHom.comp φ.toAlgHom
  map_bracket' f g := by simp [φ.map_bracket', ψ.map_bracket']

@[simp]
theorem Hom.comp_apply {P₁ P₂ P₃ : Type*} [CommRing P₁] [Algebra R P₁] [CommRing P₂] [Algebra R P₂]
    [CommRing P₃] [Algebra R P₃] {A₁ : PoissonAlgebra R P₁} {A₂ : PoissonAlgebra R P₂}
    {A₃ : PoissonAlgebra R P₃} (ψ : A₂.Hom A₃) (φ : A₁.Hom A₂) (f : P₁) :
    (ψ.comp φ) f = ψ (φ f) :=
  rfl

/-- Lie algebra homomorphism on `LieCarrier` induced by a Poisson algebra morphism. -/
noncomputable def Hom.toLieHom {P₁ P₂ : Type*} [CommRing P₁] [Algebra R P₁]
    [CommRing P₂] [Algebra R P₂] {A₁ : PoissonAlgebra R P₁} {A₂ : PoissonAlgebra R P₂}
    (φ : A₁.Hom A₂) : A₁.LieCarrier →ₗ⁅R⁆ A₂.LieCarrier where
  toLinearMap := A₂.lieCarrierEquiv.symm.toLinearMap ∘ₗ
    (φ.toAlgHom.toLinearMap ∘ₗ A₁.lieCarrierEquiv.toLinearMap)
  map_lie' := by
    intro x y
    apply LinearMap.IsPoissonBracket.PoissonLieAlgebra.ext
    simp [φ.map_bracket']

/-- A Poisson ideal of `A : PoissonAlgebra R P`: a ring ideal closed under `{f, -}` for all
`f : P`. -/
def IsPoissonIdeal (A : PoissonAlgebra R P) (I : Ideal P) : Prop :=
  A.bracket.IsPoissonIdeal I

theorem isPoissonIdeal_def (A : PoissonAlgebra R P) (I : Ideal P) :
    A.IsPoissonIdeal I = (∀ f : P, ∀ g ∈ I, A.bracket f g ∈ I) :=
  A.bracket.isPoissonIdeal_def I

theorem isPoissonIdeal_iff (A : PoissonAlgebra R P) (I : Ideal P) :
    A.IsPoissonIdeal I ↔ ∀ f : P, ∀ g ∈ I, A.bracket f g ∈ I :=
  A.bracket.isPoissonIdeal_iff I

/-- Quotient Poisson algebra `P ⧸ I` modulo a Poisson ideal `I`. -/
noncomputable def quotient (A : PoissonAlgebra R P) (I : Ideal P) (hI : A.IsPoissonIdeal I) :
    PoissonAlgebra R (P ⧸ I) where
  bracket := A.isPoissonBracket.quotient I hI
  isPoissonBracket := A.isPoissonBracket.isPoissonBracket_quotient I hI

@[simp]
theorem quotient_bracket_mk (A : PoissonAlgebra R P) (I : Ideal P) (hI : A.IsPoissonIdeal I)
    (f g : P) :
    (A.quotient I hI).bracket (Ideal.Quotient.mk I f) (Ideal.Quotient.mk I g) =
      Ideal.Quotient.mk I (A.bracket f g) :=
  A.isPoissonBracket.quotient_mk_mk I hI f g

/-- Canonical quotient Poisson algebra homomorphism `A → A.quotient I hI`. -/
noncomputable def quotientMkHom (A : PoissonAlgebra R P) (I : Ideal P) (hI : A.IsPoissonIdeal I) :
    A.Hom (A.quotient I hI) where
  toAlgHom := Ideal.Quotient.mkₐ R I
  map_bracket' f g := (A.quotient_bracket_mk I hI f g).symm

end PoissonAlgebra

end PoissonAlgebraCore

/-! ### 2. Hamiltonian derivations, Lie algebra homomorphism, and Casimir subalgebra -/

section HamiltonianAndCasimir

variable {R : Type*} {P : Type*} [CommRing R] [CommRing P] [Algebra R P]

/-- The Hamiltonian derivation operator `X_f = {f, -} : P →ₗ[R] Derivation R P P` attached to
a commutative Poisson algebra `A`. -/
noncomputable def hamiltonianDerivation (A : PoissonAlgebra R P) :
    P →ₗ[R] Derivation R P P :=
  A.isPoissonBracket.hamiltonianDerivation

theorem hamiltonianDerivation_def (A : PoissonAlgebra R P) (f : P) :
    (hamiltonianDerivation A f).toLinearMap = A.bracket f :=
  A.isPoissonBracket.hamiltonianDerivation_def f

@[simp, grind =]
theorem hamiltonianDerivation_apply (A : PoissonAlgebra R P) (f g : P) :
    hamiltonianDerivation A f g = A.bracket f g :=
  A.isPoissonBracket.hamiltonianDerivation_apply f g

/-- Commutator identity `[X_f, X_g] = X_{{f, g}}` for Hamiltonian derivations. -/
theorem commutator_hamiltonianDerivation (A : PoissonAlgebra R P) (f g : P) :
    ⁅hamiltonianDerivation A f, hamiltonianDerivation A g⁆ =
      hamiltonianDerivation A (A.bracket f g) :=
  A.isPoissonBracket.commutator_hamiltonianDerivation f g

/-- **Hamiltonian Derivation Lie Homomorphism Theorem**: assigning `f ↦ X_f = {f, -}` defines
an `R`-Lie algebra homomorphism `A.LieCarrier →ₗ⁅R⁆ Derivation R P P`. -/
noncomputable def hamiltonianDerivationLieHom (A : PoissonAlgebra R P) :
    A.LieCarrier →ₗ⁅R⁆ Derivation R P P where
  toLinearMap := (hamiltonianDerivation A).comp A.lieCarrierEquiv.toLinearMap
  map_lie' := by
    intro x y
    simp [commutator_hamiltonianDerivation]

@[simp, grind =]
theorem hamiltonianDerivationLieHom_apply (A : PoissonAlgebra R P) (x : A.LieCarrier) (g : P) :
    hamiltonianDerivationLieHom A x g = A.bracket (A.lieCarrierEquiv x) g := by
  change (hamiltonianDerivation A) (A.lieCarrierEquiv x) g = _
  rw [hamiltonianDerivation_apply]

/-- **Hamiltonian Derivation Lie Homomorphism Identity**: `hamiltonianDerivationLieHom A` preserves
the Lie bracket, sending `⁅x, y⁆` to the derivation commutator
`⁅hamiltonianDerivationLieHom A x, hamiltonianDerivationLieHom A y⁆`. -/
theorem hamiltonianDerivation_lieHom (A : PoissonAlgebra R P) (x y : A.LieCarrier) :
    hamiltonianDerivationLieHom A ⁅x, y⁆ =
      ⁅hamiltonianDerivationLieHom A x, hamiltonianDerivationLieHom A y⁆ :=
  (hamiltonianDerivationLieHom A).map_lie x y

/-- Every Hamiltonian derivation is a Poisson derivation:
`X_f({g, h}) = {X_f(g), h} + {g, X_f(h)}`. -/
theorem hamiltonianDerivation_bracket (A : PoissonAlgebra R P) (f g h : P) :
    hamiltonianDerivation A f (A.bracket g h) =
      A.bracket (hamiltonianDerivation A f g) h + A.bracket g (hamiltonianDerivation A f h) := by
  simp only [hamiltonianDerivation_apply]
  exact A.bracket_jacobi_leibniz f g h

/-- The **Casimir center subalgebra** of `A`, consisting of elements `f : P` that Poisson-commute
with every element of `P`. -/
noncomputable def casimirSubalgebra (A : PoissonAlgebra R P) : Subalgebra R P :=
  A.isPoissonBracket.poissonCenter

theorem casimirSubalgebra_def (A : PoissonAlgebra R P) :
    (casimirSubalgebra A : Set P) = {f : P | ∀ g : P, A.bracket f g = 0} :=
  A.isPoissonBracket.poissonCenter_def

@[grind =]
theorem mem_casimirSubalgebra_iff (A : PoissonAlgebra R P) {f : P} :
    f ∈ casimirSubalgebra A ↔ ∀ g : P, A.bracket f g = 0 :=
  A.isPoissonBracket.mem_poissonCenter_iff

/-- An element `f : P` is a Casimir if and only if its Hamiltonian derivation `X_f` vanishes. -/
theorem mem_casimirSubalgebra_iff_hamiltonianDerivation_eq_zero (A : PoissonAlgebra R P) {f : P} :
    f ∈ casimirSubalgebra A ↔ hamiltonianDerivation A f = 0 :=
  A.isPoissonBracket.mem_poissonCenter_iff_hamiltonianDerivation_eq_zero

/-- The submodule underlying `casimirSubalgebra A` equals
`LinearMap.ker (hamiltonianDerivation A)`. -/
theorem casimirSubalgebra_toSubmodule_eq_ker (A : PoissonAlgebra R P) :
    (casimirSubalgebra A).toSubmodule = LinearMap.ker (hamiltonianDerivation A) :=
  A.isPoissonBracket.poissonCenter_toSubmodule_eq_ker

/-- Every Casimir element is annihilated by all Hamiltonian derivations (`X_g(f) = 0`), and the
Poisson bracket on `casimirSubalgebra A` vanishes identically. -/
theorem hamiltonianDerivation_eq_zero_of_mem_casimirSubalgebra (A : PoissonAlgebra R P)
    {f : P} (hf : f ∈ casimirSubalgebra A) (g : P) :
    hamiltonianDerivation A g f = 0 := by
  rw [hamiltonianDerivation_apply, A.bracket_skew, (mem_casimirSubalgebra_iff A).mp hf g, neg_zero]

end HamiltonianAndCasimir

/-! ### 3. Canonical Lie--Poisson brackets on `𝔤*` and symmetric algebras `S(𝔤)` -/

section LiePoissonDual

/-- Algebraic Lie--Poisson algebra structure on the symmetric algebra `SymmetricAlgebra R L`. -/
noncomputable def symmetricLiePoissonAlgebra (R L : Type*)
    [CommRing R] [LieRing L] [LieAlgebra R L] :
    PoissonAlgebra R (SymmetricAlgebra R L) where
  bracket := SymmetricAlgebra.liePoissonBracket R L
  isPoissonBracket := SymmetricAlgebra.isPoissonBracket_liePoissonBracket

@[simp, grind =]
theorem symmetricLiePoissonAlgebra_bracket_ι_ι (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] (x y : L) :
    (symmetricLiePoissonAlgebra R L).bracket (SymmetricAlgebra.ι R L x)
      (SymmetricAlgebra.ι R L y) = SymmetricAlgebra.ι R L ⁅x, y⁆ :=
  SymmetricAlgebra.liePoissonBracket_ι_ι x y

/-- Smooth Kirillov--Kostant--Souriau (Lie--Poisson) algebra structure on `C^∞(𝔤*, ℝ)` for a
finite-dimensional real normed Lie algebra `L`. -/
noncomputable def liePoissonAlgebra (L : Type*) [PaperLib.NormedLieRing L]
    [PaperLib.NormedLieAlgebra ℝ L] [FiniteDimensional ℝ L] :
    PoissonAlgebra ℝ (ContMDiffMap 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, ℝ) (L →L[ℝ] ℝ) ℝ (⊤ : ℕ∞)) where
  bracket := LieAlgebra.liePoissonBracket L
  isPoissonBracket := LieAlgebra.isPoissonBracket_liePoissonBracket L

@[simp, grind =]
theorem liePoissonAlgebra_bracket_apply (L : Type*) [PaperLib.NormedLieRing L]
    [PaperLib.NormedLieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (F G : ContMDiffMap 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, ℝ) (L →L[ℝ] ℝ) ℝ (⊤ : ℕ∞)) (μ : L →L[ℝ] ℝ) :
    (liePoissonAlgebra L).bracket F G μ = μ ⁅LieAlgebra.dualGrad F μ, LieAlgebra.dualGrad G μ⁆ :=
  LieAlgebra.liePoissonBracket_apply F G μ

/-- **Kirillov--Kostant--Souriau Lie--Poisson Theorem on `𝔤*`**: for any finite-dimensional real
normed Lie algebra `L`, the canonical linear coordinate map `x ↦ (μ ↦ μ x)` embeds `L` into
`(liePoissonAlgebra L).LieCarrier`, `{F, G}(μ)` coincides with the algebraic Kirillov form
`μ.toLinearMap.kirillovForm (dualGrad F μ) (dualGrad G μ)`, the bracket is uniquely determined
by `{ℓ_x, ℓ_y} = ℓ_{[x, y]}`, linear Casimirs correspond to `LieAlgebra.center ℝ L`,
and the induced KKS bilinear form `μ.toLinearMap.kksForm` on `L ⧸ (lieAnnihilator ℝ L μ)` is
alternating and nondegenerate. -/
theorem liePoissonBracket_dualLieAlgebra (L : Type*) [PaperLib.NormedLieRing L]
    [PaperLib.NormedLieAlgebra ℝ L] [FiniteDimensional ℝ L] :
    (∃ ι_Lie : L →ₗ⁅ℝ⁆ (liePoissonAlgebra L).LieCarrier,
      Function.Injective ι_Lie ∧
      ∀ x : L, (liePoissonAlgebra L).lieCarrierEquiv (ι_Lie x) = LieAlgebra.dualCoord x) ∧
    (∀ (F G : ContMDiffMap 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, ℝ) (L →L[ℝ] ℝ) ℝ (⊤ : ℕ∞)) (μ : L →L[ℝ] ℝ),
      (liePoissonAlgebra L).bracket F G μ =
        Module.Dual.kirillovForm μ.toLinearMap (LieAlgebra.dualGrad F μ)
          (LieAlgebra.dualGrad G μ)) ∧
    (∀ B' : ContMDiffMap 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, ℝ) (L →L[ℝ] ℝ) ℝ (⊤ : ℕ∞) →ₗ[ℝ]
        ContMDiffMap 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, ℝ) (L →L[ℝ] ℝ) ℝ (⊤ : ℕ∞) →ₗ[ℝ]
        ContMDiffMap 𝓘(ℝ, L →L[ℝ] ℝ) 𝓘(ℝ, ℝ) (L →L[ℝ] ℝ) ℝ (⊤ : ℕ∞),
      B'.IsPoissonBracket →
      (∀ x y : L, B' (LieAlgebra.dualCoord x) (LieAlgebra.dualCoord y) =
        LieAlgebra.dualCoord ⁅x, y⁆) →
      B' = (liePoissonAlgebra L).bracket) ∧
    (∀ x : L, LieAlgebra.dualCoord x ∈ casimirSubalgebra (liePoissonAlgebra L) ↔
      x ∈ LieAlgebra.center ℝ L) ∧
    (∀ μ : L →L[ℝ] ℝ,
      LinearMap.BilinForm.IsAlt (Module.Dual.kksForm μ.toLinearMap) ∧
      (Module.Dual.kksForm μ.toLinearMap).Nondegenerate) := by
  refine ⟨⟨LieAlgebra.dualCoordLieHom L, fun x y hxy ↦ ?_, fun x ↦ ?_⟩, ?_, ?_, ?_, ?_⟩
  · have h' := congrArg (liePoissonAlgebra L).lieCarrierEquiv hxy
    change (LieAlgebra.isPoissonBracket_liePoissonBracket L).poissonLieAlgebraEquiv
      (LieAlgebra.dualCoordLieHom L x) =
      (LieAlgebra.isPoissonBracket_liePoissonBracket L).poissonLieAlgebraEquiv
      (LieAlgebra.dualCoordLieHom L y) at h'
    rw [LieAlgebra.poissonLieAlgebraEquiv_dualCoordLieHom,
      LieAlgebra.poissonLieAlgebraEquiv_dualCoordLieHom] at h'
    exact LieAlgebra.dualCoord_injective h'
  · exact LieAlgebra.poissonLieAlgebraEquiv_dualCoordLieHom x
  · exact LieAlgebra.liePoissonBracket_eq_kirillovForm
  · exact fun B' hB' h ↦ LieAlgebra.eq_liePoissonBracket_of_dualCoord hB' h
  · exact fun x ↦ LieAlgebra.dualCoord_mem_poissonCenter_iff
  · exact fun μ ↦ ⟨Module.Dual.isAlt_kksForm μ.toLinearMap,
      Module.Dual.kksForm_nondegenerate μ.toLinearMap⟩

end LiePoissonDual

/-! ### 4. Skew-symmetric bivectors and constant-rank block-Darboux normal forms -/

section ConstantRankDarboux

/-- Polynomial Poisson algebra defined by a coordinate bivector `Π : σ → σ → MvPolynomial σ R`
satisfying skew-symmetry, diagonal vanishing, and the Schouten--Jacobi identity. -/
noncomputable def bivectorPoissonAlgebra {R σ : Type*} [CommRing R]
    (π_mat : σ → σ → MvPolynomial σ R)
    (hdiag : ∀ i : σ, π_mat i i = 0)
    (hskew : ∀ i j : σ, π_mat i j = -π_mat j i)
    (hjac : ∀ i j k : σ,
      MvPolynomial.polyBiderivation π_mat (MvPolynomial.X i) (π_mat j k) +
      MvPolynomial.polyBiderivation π_mat (MvPolynomial.X j) (π_mat k i) +
      MvPolynomial.polyBiderivation π_mat (MvPolynomial.X k) (π_mat i j) = 0) :
    PoissonAlgebra R (MvPolynomial σ R) where
  bracket := MvPolynomial.polyBiderivation π_mat
  isPoissonBracket :=
    (MvPolynomial.isPoissonBracket_polyBiderivation_iff π_mat).mpr ⟨hdiag, hskew, hjac⟩

/-- Canonical Darboux polynomial Poisson algebra `R[q_i, p_i]` with `{q_i, p_j} = δ_{ij}`. -/
noncomputable def darbouxPoissonAlgebra (R ι : Type*) [CommRing R] :
    PoissonAlgebra R (MvPolynomial (ι ⊕ ι) R) where
  bracket := MvPolynomial.darbouxBracket R ι
  isPoissonBracket := MvPolynomial.isPoissonBracket_darbouxBracket R ι

private theorem bilinForm_skew_of_isAlt {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} (hB : B.IsAlt) (x y : V) : B x y = -B y x := by
  have h0 : B (x + y) (x + y) = 0 := hB (x + y)
  simp only [map_add, LinearMap.add_apply, hB x, hB y, zero_add, add_zero] at h0
  exact eq_neg_of_add_eq_zero_right h0

/-- **Algebraic Block-Darboux Theorem for Alternating Bilinear Forms**: on any finite-dimensional
vector space `V` over a field `K`, every alternating bilinear form `B : LinearMap.BilinForm K V`
admits a basis `b : Module.Basis ((Fin r ⊕ Fin r) ⊕ Fin q) K V` (where `2 * r + q = finrank K V`
and `q = finrank K (LinearMap.ker B)`) in which the matrix of `B` is the block-Darboux form
`Matrix.fromBlocks (Matrix.J (Fin r) K) 0 0 0`. -/
theorem alternatingForm_blockDarboux_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (B : LinearMap.BilinForm K V) (hB : B.IsAlt) :
    ∃ (r q : ℕ) (b : Module.Basis ((Fin r ⊕ Fin r) ⊕ Fin q) K V),
      q = Module.finrank K (LinearMap.ker B) ∧
      2 * r + q = Module.finrank K V ∧
      LinearMap.BilinForm.toMatrix b B = Matrix.fromBlocks (Matrix.J (Fin r) K) 0 0 0 := by
  classical
  set K₀ : Submodule K V := LinearMap.ker B
  obtain ⟨S, hKS⟩ := Submodule.exists_isCompl K₀
  have hBS_alt : (B.restrict S).IsAlt := fun v ↦ hB v.1
  have hBS_nd : (B.restrict S).Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hvK : v.1 ∈ K₀ := by
      rw [LinearMap.mem_ker]
      ext w
      have hw : w ∈ K₀ ⊔ S := hKS.sup_eq_top.symm ▸ Submodule.mem_top
      obtain ⟨wK, hwK, wS, hwS, rfl⟩ := Submodule.mem_sup.mp hw
      have h1 : B v.1 wK = 0 := by
        have hskew := bilinForm_skew_of_isAlt hB v.1 wK
        have hker : B wK v.1 = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hwK) v.1
        rw [hker, neg_zero] at hskew
        exact hskew
      have h2 : B v.1 wS = 0 := by
        have := congrFun (congrArg DFunLike.coe hv) ⟨wS, hwS⟩
        simpa using this
      simp [map_add, h1, h2]
    have hv_bot : v.1 ∈ K₀ ⊓ S := ⟨hvK, v.2⟩
    rw [hKS.inf_eq_bot, Submodule.mem_bot] at hv_bot
    exact Subtype.ext hv_bot
  obtain ⟨r, bS, hbS⟩ := hBS_alt.exists_basis_toMatrix_eq_J hBS_nd
  set q : ℕ := Module.finrank K K₀
  let bK : Module.Basis (Fin q) K K₀ := Module.finBasis K K₀
  let bKS_eq : (S × K₀) ≃ₗ[K] V :=
    (Submodule.prodEquivOfIsCompl S K₀ hKS.symm : (S × K₀) ≃ₗ[K] V)
  let bSum : Module.Basis ((Fin r ⊕ Fin r) ⊕ Fin q) K (S × K₀) := bS.prod bK
  let b : Module.Basis ((Fin r ⊕ Fin r) ⊕ Fin q) K V := bSum.map bKS_eq
  have hb_inl : ∀ xS : Fin r ⊕ Fin r, b (Sum.inl xS) = (bS xS).1 := fun xS ↦ by
    simp [b, bSum, bKS_eq]
  have hb_inr : ∀ xK : Fin q, b (Sum.inr xK) = (bK xK).1 := fun xK ↦ by
    simp [b, bSum, bKS_eq]
  refine ⟨r, q, b, rfl, ?_, ?_⟩
  · have hfin : Module.finrank K S + Module.finrank K K₀ = Module.finrank K V := by
      simpa [add_comm] using Submodule.finrank_add_eq_of_isCompl hKS
    have hfinS : Module.finrank K S = 2 * r := by
      rw [Module.finrank_eq_card_basis bS, Fintype.card_sum, Fintype.card_fin, two_mul]
    omega
  · ext x y
    rw [LinearMap.BilinForm.toMatrix_apply]
    rcases x with xS | xK <;> rcases y with yS | yK
    · rw [hb_inl xS, hb_inl yS]
      have hxy : LinearMap.BilinForm.toMatrix bS (B.restrict S) xS yS =
          Matrix.J (Fin r) K xS yS :=
        congrFun (congrFun hbS xS) yS
      simpa [LinearMap.BilinForm.toMatrix_apply] using hxy
    · rw [hb_inl xS, hb_inr yK]
      have hskew := bilinForm_skew_of_isAlt hB (bS xS).1 (bK yK).1
      have hker : B (bK yK).1 (bS xS).1 = 0 :=
        LinearMap.congr_fun (LinearMap.mem_ker.mp (bK yK).2) (bS xS).1
      rw [hker, neg_zero] at hskew
      rw [hskew]
      simp
    · rw [hb_inr xK, hb_inl yS]
      have hker : B (bK xK).1 (bS yS).1 = 0 :=
        LinearMap.congr_fun (LinearMap.mem_ker.mp (bK xK).2) (bS yS).1
      rw [hker]
      simp
    · rw [hb_inr xK, hb_inr yK]
      have hker : B (bK xK).1 (bK yK).1 = 0 :=
        LinearMap.congr_fun (LinearMap.mem_ker.mp (bK xK).2) (bK yK).1
      rw [hker]
      simp

/-- Helper: whenever `2` is invertible in `K`, every skew-symmetric matrix `Aᵀ = -A` defines an
alternating bilinear form `Matrix.toBilin' A`. -/
private theorem isAlt_toBilin'_of_isSkewSymm {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] [Invertible (2 : K)] {A : Matrix n n K} (hA : Aᵀ = -A) :
    (Matrix.toBilin' A).IsAlt := by
  intro v
  rw [Matrix.toBilin'_apply]
  have h1 : (∑ i : n, ∑ j : n, v i * A i j * v j) =
      -(∑ i : n, ∑ j : n, v i * A i j * v j) := by
    rw [← Finset.sum_neg_distrib]
    conv_rhs =>
      arg 2; ext i; rw [← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : A j i = -A i j := by
      have := congrFun (congrFun hA i) j
      simpa using this
    rw [hij]
    ring
  have h2 : (2 : K) * (∑ i : n, ∑ j : n, v i * A i j * v j) = 0 := by
    calc (2 : K) * (∑ i : n, ∑ j : n, v i * A i j * v j)
        = (∑ i : n, ∑ j : n, v i * A i j * v j) +
          (∑ i : n, ∑ j : n, v i * A i j * v j) := two_mul _
      _ = 0 := by nth_rw 2 [h1]; exact add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left (Invertible.ne_zero (2 : K))

/-- **Skew-Symmetric Matrix Congruence to Block-Darboux Form**: over any field `K` in which `2` is
invertible (`char K ≠ 2`), every skew-symmetric matrix `A : Matrix n n K` (`Aᵀ = -A`) is congruent
via an invertible matrix `C` (`IsUnit C.det`) and index equivalence
`e : ((Fin r ⊕ Fin r) ⊕ Fin q) ≃ n` to
`Matrix.fromBlocks (Matrix.J (Fin r) K) 0 0 0` with `2 * r + q = Fintype.card n`. -/
theorem skewSymmMatrix_blockDarboux {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] [Invertible (2 : K)] (A : Matrix n n K) (hA : Aᵀ = -A) :
    ∃ (r q : ℕ) (e : ((Fin r ⊕ Fin r) ⊕ Fin q) ≃ n) (C : Matrix n n K),
      2 * r + q = Fintype.card n ∧
      IsUnit C.det ∧
      (C * A * Cᵀ).submatrix e e = Matrix.fromBlocks (Matrix.J (Fin r) K) 0 0 0 := by
  classical
  let B : LinearMap.BilinForm K (n → K) := Matrix.toBilin' A
  obtain ⟨r, q, b, _, hdim, hb⟩ :=
    alternatingForm_blockDarboux_basis B (isAlt_toBilin'_of_isSkewSymm hA)
  have h2rq : 2 * r + q = Fintype.card n := by
    simpa [Module.finrank_fintype_fun_eq_card] using hdim
  have hcard : Fintype.card ((Fin r ⊕ Fin r) ⊕ Fin q) = Fintype.card n := by
    simp [Fintype.card_sum, Fintype.card_fin]
    omega
  let b0 : Module.Basis n K (n → K) := Pi.basisFun K n
  let e : ((Fin r ⊕ Fin r) ⊕ Fin q) ≃ n := Fintype.equivOfCardEq hcard
  let b' : Module.Basis n K (n → K) := b.reindex e
  let C : Matrix n n K := (b0.toMatrix b')ᵀ
  have hC_unit : IsUnit C.det := by
    rw [Matrix.det_transpose, isUnit_iff_exists_inv]
    refine ⟨(b'.toMatrix b0).det, ?_⟩
    rw [← Matrix.det_mul, b0.toMatrix_mul_toMatrix b' b0, b0.toMatrix_self, Matrix.det_one]
  refine ⟨r, q, e, C, h2rq, hC_unit, ?_⟩
  ext x y
  rw [Matrix.submatrix_apply]
  have hC_apply : ∀ i j, C i j = b' i j := by
    intro i j
    simp [C, b0, Module.Basis.toMatrix_apply]
  have hentry : (C * A * Cᵀ) (e x) (e y) = B (b x) (b y) := by
    calc (C * A * Cᵀ) (e x) (e y)
        = ∑ k : n, (C * A) (e x) k * Cᵀ k (e y) := by rw [Matrix.mul_apply]
      _ = ∑ k : n, (∑ l : n, C (e x) l * A l k) * C (e y) k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ l : n, ∑ k : n, b x l * A l k * b y k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [hC_apply]
          rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply,
            Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      _ = B (b x) (b y) := (Matrix.toBilin'_apply A (b x) (b y)).symm
  rw [hentry, ← LinearMap.BilinForm.toMatrix_apply b B x y, hb]

private theorem altBilin_skew_sec {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
    {β : Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] ℝ,
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ⟯}
    (halt : ∀ (x : M) (v : TangentSpace I x), β x v v = 0)
    (x : M) (v w : TangentSpace I x) :
    β x w v = -β x v w := by
  have hsum := halt x (v + w)
  simp only [map_add, add_apply, halt, zero_add, add_zero] at hsum
  linarith

private noncomputable def smoothTwoFormOfAltBilin {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
    (β : Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] ℝ,
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ⟯)
    (halt : ∀ (x : M) (v : TangentSpace I x), β x v v = 0) :
    SmoothTwoForm I M :=
  ⟨fun x ↦ let ex := trivializationAt E (TangentSpace I) x
      ((2⁻¹ : ℝ) • TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ
        (((β x).toLinearMap₁₂.compl₁₂ (ex.symmₗ ℝ x) (ex.symmₗ ℝ x)).toContinuousBilinearMap)
      ).compContinuousLinearMap (ex.continuousLinearMapAt ℝ x),
    IsSmoothForm.mem_smoothBundleForms <|
      (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply (I := I) (n := ∞)).mpr
        fun x₀ w ↦ by
          let e₀ := trivializationAt E (TangentSpace I) x₀
          have hx₀ : x₀ ∈ e₀.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
          have htriv : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
              (fun y ↦ (((β y).toLinearMap₁₂.compl₁₂ (e₀.symmₗ ℝ y)
                (e₀.symmₗ ℝ y)).toContinuousBilinearMap)) e₀.baseSet :=
            e₀.contMDiffOn_compl₁₂_symmₗ (IB := I) (n := ∞) β.contMDiff.contMDiffOn
          have h₀ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
              (fun y ↦ (((β y).toLinearMap₁₂.compl₁₂ (e₀.symmₗ ℝ y)
                (e₀.symmₗ ℝ y)).toContinuousBilinearMap) (w 0) (w 1)) x₀ :=
            ContMDiffAt.clm_apply
              (ContMDiffAt.clm_apply
                (htriv.contMDiffAt (e₀.open_baseSet.mem_nhds hx₀))
                (contMDiffAt_const (c := w 0)))
              (contMDiffAt_const (c := w 1))
          refine h₀.congr_of_eventuallyEq ?_
          filter_upwards [e₀.open_baseSet.mem_nhds hx₀] with y _
          let ey := trivializationAt E (TangentSpace I) y
          have hy_ey : y ∈ ey.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) y
          change ((2⁻¹ : ℝ) • TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ
            (((β y).toLinearMap₁₂.compl₁₂ (ey.symmₗ ℝ y)
              (ey.symmₗ ℝ y)).toContinuousBilinearMap))
            (fun i ↦ ey.continuousLinearMapAt ℝ y (e₀.symmL ℝ y (w i))) =
            β y (e₀.symmL ℝ y (w 0)) (e₀.symmL ℝ y (w 1))
          simp only [ContinuousAlternatingMap.smul_apply,
            TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM_apply,
            LinearMap.toContinuousBilinearMap_apply, LinearMap.compl₁₂_apply,
            ContinuousLinearMap.toLinearMap₁₂_apply, LinearMap.comp_apply,
            ContinuousLinearMap.coeLMₛₗ_apply, ContinuousLinearMap.coe_coe,
            Fin.isValue, smul_eq_mul, Trivialization.continuousLinearMapAt_apply,
            ey.symmₗ_linearMapAt hy_ey]
          rw [altBilin_skew_sec halt]
          ring⟩

private theorem smoothTwoFormOfAltBilin_eval₂ {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
    (β : Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] ℝ,
      fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ⟯)
    (halt : ∀ (x : M) (v : TangentSpace I x), β x v v = 0)
    (x : M) (v w : TangentSpace I x) :
    (smoothTwoFormOfAltBilin β halt).eval₂ x v w = β x v w := by
  rw [SmoothBundleForm.eval₂_apply]
  let ex := trivializationAt E (TangentSpace I) x
  have hx : x ∈ ex.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  change ((2⁻¹ : ℝ) • TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM ℝ E ℝ
    (((β x).toLinearMap₁₂.compl₁₂ (ex.symmₗ ℝ x) (ex.symmₗ ℝ x)).toContinuousBilinearMap))
    (fun i ↦ ex.continuousLinearMapAt ℝ x (![v, w] i)) = β x v w
  simp only [ContinuousAlternatingMap.smul_apply,
    TauCeti.ContinuousAlternatingMap.alternatizeBilinCLM_apply,
    LinearMap.toContinuousBilinearMap_apply, LinearMap.compl₁₂_apply,
    ContinuousLinearMap.toLinearMap₁₂_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coeLMₛₗ_apply, ContinuousLinearMap.coe_coe,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    Trivialization.continuousLinearMapAt_apply, ex.symmₗ_linearMapAt hx]
  rw [altBilin_skew_sec halt]
  ring

/-- **Full-Rank Symplectic Poisson Darboux Chart Theorem**: on any Hausdorff boundaryless smooth
Poisson manifold `(M, P)` modeled on a finite-dimensional real vector space `E`, if `P` has full
symplectic rank at `x₀` (`P.rankAt x₀ = Module.finrank ℝ E`), then `P` admits local standard
Darboux coordinates `(q₁, …, q_n, p₁, …, p_n)` centered at `x₀` (`chart x₀ = 0`) pulling back
`stdSymplecticForm` to the Poisson bivector across `chart.source`:
`P.bivectorBilinAt x α γ = stdSymplecticForm (mvfderiv I chart x (P.bivector.sharp x γ))
(mvfderiv I chart x (P.bivector.sharp x α))`. -/
theorem fullRank_poisson_darbouxChart {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
    [T2Space M] [BoundarylessManifold I M]
    (P : Manifold.PoissonManifold I M) (x₀ : M)
    (hfull : P.rankAt x₀ = Module.finrank ℝ E) :
    ∃ (n : ℕ) (chart : PartialDiffeomorph I
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (⊤ : ℕ∞)),
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, ∀ α γ : TangentSpace I x →L[ℝ] ℝ,
        P.bivectorBilinAt x α γ =
          stdSymplecticForm
            (mvfderiv I chart x (P.bivector.sharp x γ))
            (mvfderiv I chart x (P.bivector.sharp x α)) := by
  classical
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hfull_nhds : ∀ᶠ x in 𝓝 x₀, P.rankAt x = Module.finrank ℝ E := by
    filter_upwards [P.eventually_rankAt_le x₀] with x hx
    have hle : P.rankAt x ≤ Module.finrank ℝ E := by
      rw [P.rankAt_def, ← TauCeti.finrank_tangentSpace (I := I) x]
      exact Submodule.finrank_le _
    omega
  obtain ⟨U, hU_sub, hU_open, hx₀_U⟩ := mem_nhds_iff.mp hfull_nhds
  let UO : TopologicalSpace.Opens M := ⟨U, hU_open⟩
  let PU : Manifold.PoissonManifold I UO := P.restrictOpens UO
  let x₀U : UO := ⟨x₀, hx₀_U⟩
  have : BoundarylessManifold I UO :=
    (TauCeti.isLocalDiffeomorph_subtype_val (I := I) (n := ∞) (U := UO)).boundarylessManifold
      (by simp)
  have hsurj : ∀ x : UO, Function.Surjective (PU.bivector.sharp x) := by
    intro x v
    have hcd : LinearMap.range (PU.bivector.sharp x).toLinearMap =
        PU.isPoissonBracket.characteristicDist x := by
      ext w
      rw [LinearMap.mem_range, PU.isPoissonBracket.mem_characteristicDist_iff]
      simp
    have hdim_cd : Module.finrank ℝ (PU.isPoissonBracket.characteristicDist x) =
        Module.finrank ℝ (TangentSpace I x) := by
      rw [← PU.rankAt_def x, P.rankAt_restrictOpens UO x, hU_sub x.2,
        TauCeti.finrank_tangentSpace x]
    have hrange_top : LinearMap.range (PU.bivector.sharp x).toLinearMap = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hcd, hdim_cd])
    exact LinearMap.range_eq_top.mp hrange_top v
  have hinv : ∀ x : UO, (PU.bivector.sharp x).IsInvertible := by
    intro x
    have hdim_eq : Module.finrank ℝ (TangentSpace I x →L[ℝ] ℝ) =
        Module.finrank ℝ (TangentSpace I x) := by
      let eqv : (TangentSpace I x →L[ℝ] ℝ) ≃ₗ[ℝ] (TangentSpace I x →ₗ[ℝ] ℝ) :=
        { toFun := ContinuousLinearMap.toLinearMap
          invFun := LinearMap.toContinuousLinearMap
          left_inv := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
          right_inv := fun _ ↦ LinearMap.ext fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      rw [eqv.finrank_eq, Subspace.dual_finrank_eq]
    have hinj : Function.Injective (PU.bivector.sharp x) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mpr (hsurj x)
    let linEquiv : (TangentSpace I x →L[ℝ] ℝ) ≃ₗ[ℝ] TangentSpace I x :=
      LinearEquiv.ofBijective (PU.bivector.sharp x).toLinearMap ⟨hinj, hsurj x⟩
    refine ⟨⟨linEquiv, (PU.bivector.sharp x).continuous,
      linEquiv.symm.toLinearMap.continuous_of_finiteDimensional⟩, ?_⟩
    ext α
    rfl
  have hsharp_apply_inv : ∀ (x : UO) (v : TangentSpace I x),
      PU.bivector.sharp x ((PU.bivector.sharp x).inverse v) = v := by
    intro x v
    obtain ⟨e, he⟩ := hinv x
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply v
  have hinv_apply_sharp : ∀ (x : UO) (α : TangentSpace I x →L[ℝ] ℝ),
      (PU.bivector.sharp x).inverse (PU.bivector.sharp x α) = α := by
    intro x α
    obtain ⟨e, he⟩ := hinv x
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.symm_apply_apply α
  let β : Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] ℝ,
      fun x : UO ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ⟯ :=
    ⟨fun x ↦ (PU.bivector.sharp x).inverse,
      PU.bivector.sharp.contMDiff.clm_bundle_inverse hinv⟩
  have halt : ∀ (x : UO) (v : TangentSpace I x), β x v v = 0 := by
    intro x v
    change ((PU.bivector.sharp x).inverse v) v = 0
    conv_lhs => rhs; rw [← hsharp_apply_inv x v]
    exact PU.bivector.apply_sharp_self x ((PU.bivector.sharp x).inverse v)
  let σ : SmoothTwoForm I UO := smoothTwoFormOfAltBilin β halt
  have hσ_eval : ∀ (x : UO) (u v : TangentSpace I x),
      σ.eval₂ x u v = ((PU.bivector.sharp x).inverse u) v :=
    fun x u v ↦ smoothTwoFormOfAltBilin_eval₂ β halt x u v
  have hσ_sharp : ∀ (x : UO) (α γ : TangentSpace I x →L[ℝ] ℝ),
      σ.eval₂ x (PU.bivector.sharp x γ) (PU.bivector.sharp x α) = PU.bivectorBilinAt x α γ := by
    intro x α γ
    rw [hσ_eval, hinv_apply_sharp, PU.bivectorBilinAt_apply, PU.bivector.sharp_skew,
      PU.bivector.sharp_skew x γ α, neg_neg]
  have hσ_nondeg : σ.IsNondegenerate := by
    rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft]
    intro x v hv
    have hinv0 : (PU.bivector.sharp x).inverse v = 0 := by
      ext w
      exact (hσ_eval x v w).symm.trans (hv w)
    calc v = PU.bivector.sharp x ((PU.bivector.sharp x).inverse v) := (hsharp_apply_inv x v).symm
      _ = PU.bivector.sharp x 0 := by rw [hinv0]
      _ = 0 := map_zero _
  have hσ_closed : σ.IsClosed := by
    rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
    intro x
    ext v
    obtain ⟨α, hα⟩ := hsurj x (v 0)
    obtain ⟨γ, hγ⟩ := hsurj x (v 1)
    obtain ⟨η, hη⟩ := hsurj x (v 2)
    obtain ⟨f, -, hdf⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) α
    obtain ⟨g, -, hdg⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) γ
    obtain ⟨h, -, hdh⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) η
    let X : Cₛ^∞⟮I; E, (TangentSpace I : UO → Type _)⟯ :=
      PU.hamiltonianVectorField f
    let Y : Cₛ^∞⟮I; E, (TangentSpace I : UO → Type _)⟯ :=
      PU.hamiltonianVectorField g
    let W : Cₛ^∞⟮I; E, (TangentSpace I : UO → Type _)⟯ :=
      PU.hamiltonianVectorField h
    have hXx : X x = v 0 := by
      simp only [X, PU.hamiltonianVectorField_apply, hdf, hα]
    have hYx : Y x = v 1 := by
      simp only [Y, PU.hamiltonianVectorField_apply, hdg, hγ]
    have hWx : W x = v 2 := by
      simp only [W, PU.hamiltonianVectorField_apply, hdh, hη]
    have hv_eq : v = ![X x, Y x, W x] := by
      ext i
      fin_cases i <;> simp [hXx, hYx, hWx]
    have hσ_ham : ∀ (a b : C^∞⟮I, UO; ℝ⟯) (y : UO),
        σ.1 y ![PU.hamiltonianVectorField a y, PU.hamiltonianVectorField b y] =
          PU.bracket b a y := by
      intro a b y
      rw [← SmoothBundleForm.eval₂_apply, PU.hamiltonianVectorField_apply,
        PU.hamiltonianVectorField_apply, hσ_sharp y (mvfderiv I b y) (mvfderiv I a y),
        PU.bivectorBilinAt_apply, ← PU.bracket_apply b a y]
    have hmd_X : MDifferentiableAt I I.tangent
        (fun y ↦ (X y : TangentBundle I UO)) x :=
      X.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hmd_Y : MDifferentiableAt I I.tangent
        (fun y ↦ (Y y : TangentBundle I UO)) x :=
      Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hmd_W : MDifferentiableAt I I.tangent
        (fun y ↦ (W y : TangentBundle I UO)) x :=
      W.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hderiv_br : ∀ (a b c : C^∞⟮I, UO; ℝ⟯),
        mvfderiv I (fun y ↦ PU.bracket c b y) x (PU.hamiltonianVectorField a x) =
          PU.bracket a (PU.bracket c b) x := by
      intro a b c
      rw [show (fun y ↦ PU.bracket c b y) = (PU.bracket c b : UO → ℝ) from rfl,
        PU.hamiltonianVectorField_apply, ← PU.bracket_apply a (PU.bracket c b) x]
    have hbr_term : ∀ (a b c : C^∞⟮I, UO; ℝ⟯),
        σ.1 x ![VectorField.mlieBracket I (PU.hamiltonianVectorField a)
          (PU.hamiltonianVectorField b) x, PU.hamiltonianVectorField c x] =
          PU.bracket c (PU.bracket a b) x := by
      intro a b c
      rw [PU.hamiltonianVectorField_def, PU.isPoissonBracket.mlieBracket_hamiltonianVectorField,
        ← PU.hamiltonianVectorField_def, hσ_ham (PU.bracket a b) c x]
    rw [hv_eq, SmoothForm.mextDeriv_apply_two (φ := σ) hmd_X hmd_Y hmd_W]
    simp_rw [show (fun y ↦ σ.1 y ![Y y, W y]) = fun y ↦ PU.bracket h g y from
      funext (hσ_ham g h)]
    simp_rw [show (fun y ↦ σ.1 y ![X y, W y]) = fun y ↦ PU.bracket h f y from
      funext (hσ_ham f h)]
    simp_rw [show (fun y ↦ σ.1 y ![X y, Y y]) = fun y ↦ PU.bracket g f y from
      funext (hσ_ham f g)]
    rw [hderiv_br f g h, hderiv_br g f h, hderiv_br h f g,
      hbr_term f g h, hbr_term f h g, hbr_term g h f]
    have hjac := congrArg (fun φ : C^∞⟮I, UO; ℝ⟯ ↦ φ x)
      (PU.isPoissonBracket.jacobi f g h)
    have hskew_f_hg : PU.bracket f (PU.bracket h g) x = -PU.bracket f (PU.bracket g h) x := by
      have h1 : PU.bracket h g = -PU.bracket g h := PU.isPoissonBracket.skew h g
      rw [h1, map_neg, ContMDiffMap.coe_neg, Pi.neg_apply]
    have hskew_g_hf : PU.bracket g (PU.bracket h f) x = -PU.bracket g (PU.bracket f h) x := by
      have h1 : PU.bracket h f = -PU.bracket f h := PU.isPoissonBracket.skew h f
      rw [h1, map_neg, ContMDiffMap.coe_neg, Pi.neg_apply]
    have hskew_h_gf : PU.bracket h (PU.bracket g f) x = -PU.bracket h (PU.bracket f g) x := by
      have h1 : PU.bracket g f = -PU.bracket f g := PU.isPoissonBracket.skew g f
      rw [h1, map_neg, ContMDiffMap.coe_neg, Pi.neg_apply]
    have hskew_h_fg : PU.bracket h (PU.bracket f g) x = -PU.bracket (PU.bracket f g) h x :=
      congrArg (fun φ : C^∞⟮I, UO; ℝ⟯ ↦ φ x)
        (PU.isPoissonBracket.skew h (PU.bracket f g))
    have hskew_g_fh : PU.bracket g (PU.bracket f h) x = -PU.bracket (PU.bracket f h) g x :=
      congrArg (fun φ : C^∞⟮I, UO; ℝ⟯ ↦ φ x)
        (PU.isPoissonBracket.skew g (PU.bracket f h))
    have hskew_f_gh : PU.bracket f (PU.bracket g h) x = -PU.bracket (PU.bracket g h) f x :=
      congrArg (fun φ : C^∞⟮I, UO; ℝ⟯ ↦ φ x)
        (PU.isPoissonBracket.skew f (PU.bracket g h))
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_zero, Pi.add_apply, Pi.zero_apply] at hjac
    rw [hskew_f_hg, hskew_g_hf, hskew_h_gf, hskew_h_fg, hskew_g_fh, hskew_f_gh]
    simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
    linarith
  obtain ⟨n, chartU, hx₀_chartU, hchartU0, hpullU⟩ :=
    (⟨hσ_closed, hσ_nondeg⟩ : σ.IsSymplectic).exists_standardDarbouxChart x₀U
  obtain ⟨chart, hx₀_chart, hsub_U, hchart_eq, htgt_sub, hsymm_eq⟩ :=
    PartialDiffeomorph.exists_ambient_of_opens chartU hx₀_chartU
  refine ⟨n, chart, hx₀_chart, hchart_eq.trans hchartU0, fun x hx α γ ↦ ?_⟩
  let xU : UO := ⟨x, hsub_U hx⟩
  have hxU_src : xU ∈ chartU.source := by
    have hz : chart x ∈ chartU.target := htgt_sub (chart.map_source hx)
    have hsub_eq : chartU.symm (chart x) = xU := Subtype.ext <| by
      rw [← hsymm_eq (chart x) (chart.map_source hx)]
      exact chart.left_inv hx
    rw [← hsub_eq]
    exact chartU.map_target hz
  have hchart_agree : ∀ y : UO, (y : M) ∈ chart.source → chart (y : M) = chartU y := by
    intro y hy
    have hz : chart (y : M) ∈ chartU.target := htgt_sub (chart.map_source hy)
    have hsub_eq : chartU.symm (chart (y : M)) = y := Subtype.ext <| by
      rw [← hsymm_eq (chart (y : M)) (chart.map_source hy)]
      exact chart.left_inv hy
    calc chart (y : M) = chartU (chartU.symm (chart (y : M))) := (chartU.right_inv hz).symm
      _ = chartU y := by rw [hsub_eq]
  let e := TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) xU
  let αU : TangentSpace I xU →L[ℝ] ℝ := α.comp e.toContinuousLinearMap
  let γU : TangentSpace I xU →L[ℝ] ℝ := γ.comp e.toContinuousLinearMap
  have he_symm_αU : αU.comp e.symm.toContinuousLinearMap = α := by
    ext v; simp [αU]
  have he_symm_γU : γU.comp e.symm.toContinuousLinearMap = γ := by
    ext v; simp [γU]
  have hbi_eq : P.bivectorBilinAt x α γ = PU.bivectorBilinAt xU αU γU := by
    rw [Manifold.PoissonManifold.bivectorBilinAt_apply,
      Manifold.PoissonManifold.bivectorBilinAt_apply, P.restrictOpens_sharp_apply UO xU αU,
      he_symm_αU]
    change γ (P.bivector.sharp x α) = γ (e (e.symm (P.bivector.sharp x α)))
    rw [e.apply_symm_apply]
  have hderiv_eq : ∀ v : TangentSpace I xU,
      mvfderiv I chartU xU v = mvfderiv I chart x (e v) := by
    intro v
    have hev : (chart ∘ (Subtype.val : UO → M)) =ᶠ[𝓝 xU] chartU := by
      filter_upwards [(chart.open_source.preimage continuous_subtype_val).mem_nhds hx] with y hy
      exact hchart_agree y hy
    have hmd_chart : MDifferentiableAt I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x :=
      (chart.contMDiffOn.contMDiffAt (chart.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    have hmd_val : MDifferentiableAt I I (Subtype.val : UO → M) xU :=
      (contMDiff_subtype_val (n := (1 : ℕ∞))).mdifferentiableAt one_ne_zero
    have hmf := congrArg (fun L ↦ L v) (hev.mfderiv_eq (I := I)
      (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
    have hcomp := mfderiv_comp_apply xU hmd_chart hmd_val v
    rw [TauCeti.Manifold.mfderiv_subtype_val] at hcomp
    have hcomp' : mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        (chart ∘ (Subtype.val : UO → M)) xU v =
        mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x (e v) :=
      hcomp
    change (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chartU xU v :
        EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =
      mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) chart x (e v)
    rw [← hcomp', hmf]
    rfl
  have hsharp_γ : mvfderiv I chart x (P.bivector.sharp x γ) =
      mvfderiv I chartU xU (PU.bivector.sharp xU γU) := by
    rw [P.restrictOpens_sharp_apply UO xU γU, he_symm_γU, hderiv_eq]
    change mvfderiv I chart x (P.bivector.sharp x γ) =
      mvfderiv I chart x (e (e.symm (P.bivector.sharp x γ)))
    rw [e.apply_symm_apply]
  have hsharp_α : mvfderiv I chart x (P.bivector.sharp x α) =
      mvfderiv I chartU xU (PU.bivector.sharp xU αU) := by
    rw [P.restrictOpens_sharp_apply UO xU αU, he_symm_αU, hderiv_eq]
    change mvfderiv I chart x (P.bivector.sharp x α) =
      mvfderiv I chart x (e (e.symm (P.bivector.sharp x α)))
    rw [e.apply_symm_apply]
  rw [hbi_eq, ← hσ_sharp xU αU γU, hsharp_γ, hsharp_α]
  exact hpullU xU hxU_src (PU.bivector.sharp xU γU) (PU.bivector.sharp xU αU)

/-- **Regular Poisson Characteristic Foliation Chart Theorem**: on a regular (constant-rank)
Hausdorff boundaryless Poisson manifold `(M, P)` modeled on a finite-dimensional real space `E`:
1. There exist `r, q ∈ ℕ` with `2 * r + q = Module.finrank ℝ E` such that `P.rankAt x = 2 * r`
   everywhere on `M`.
2. At any point `x₀ : M`, the cotangent bivector `P.bivectorBilinAt x₀` admits a cotangent basis
   in which its matrix is the block-Darboux matrix `Matrix.fromBlocks (Matrix.J (Fin r) ℝ) 0 0 0`.
3. Around any point `x₀ : M`, there exists a smooth Frobenius foliation chart flattening
   `characteristicDist` onto a `2 * r`-dimensional subspace `W ≤ E` with `q`-dimensional
   complement `Wc`. -/
theorem regularPoisson_characteristicFoliation_chart {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
    [T2Space M] [BoundarylessManifold I M]
    (P : Manifold.PoissonManifold I M) (hreg : P.IsRegularPoisson) (x₀ : M) :
    ∃ (r q : ℕ),
      (∀ x : M, P.rankAt x = 2 * r) ∧
      2 * r + q = Module.finrank ℝ E ∧
      (∃ b : Module.Basis ((Fin r ⊕ Fin r) ⊕ Fin q) ℝ (TangentSpace I x₀ →L[ℝ] ℝ),
        LinearMap.BilinForm.toMatrix b (P.bivectorBilinAt x₀) =
          Matrix.fromBlocks (Matrix.J (Fin r) ℝ) 0 0 0) ∧
      (∃ (e : OpenPartialHomeomorph M H) (W Wc : Submodule ℝ E),
        e ∈ IsManifold.maximalAtlas I (⊤ : ℕ∞) M ∧
        x₀ ∈ e.source ∧
        Module.finrank ℝ W = 2 * r ∧
        Module.finrank ℝ Wc = q ∧
        IsCompl W Wc ∧
        ∀ y ∈ e.source,
          (P.isPoissonBracket.characteristicDist y).map
            (mfderiv I 𝓘(ℝ, E) (I ∘ e) y).toLinearMap = W) := by
  classical
  rw [Manifold.PoissonManifold.isRegularPoisson_iff] at hreg
  obtain ⟨rk, hrk_all⟩ := hreg
  have hconst : ∀ x : M, P.rankAt x = P.rankAt x₀ :=
    fun x ↦ (hrk_all x).trans (hrk_all x₀).symm
  obtain ⟨r, hr_def⟩ := P.even_rankAt x₀
  have hr : ∀ x : M, P.rankAt x = 2 * r := fun x ↦ by
    rw [hconst x, hr_def, two_mul]
  obtain ⟨e, W, he_atlas, hx₀_src, hW_dim, he_flat⟩ :=
    P.exists_flatChart_characteristicDist hr x₀
  obtain ⟨Wc, hWWc⟩ := Submodule.exists_isCompl W
  have hdim_sum : Module.finrank ℝ W + Module.finrank ℝ Wc = Module.finrank ℝ E :=
    Submodule.finrank_add_eq_of_isCompl hWWc
  have hWc_dim : Module.finrank ℝ Wc = Module.finrank ℝ E - 2 * r := by omega
  obtain ⟨r', q', b, hq', hdim', hb⟩ :=
    alternatingForm_blockDarboux_basis (P.bivectorBilinAt x₀)
      (P.isAlt_bivectorBilinAt x₀)
  have hdual_dim : Module.finrank ℝ (TangentSpace I x₀ →L[ℝ] ℝ) =
      Module.finrank ℝ E := by
    let eqv : (TangentSpace I x₀ →L[ℝ] ℝ) ≃ₗ[ℝ] (TangentSpace I x₀ →ₗ[ℝ] ℝ) :=
      { toFun := ContinuousLinearMap.toLinearMap
        invFun := LinearMap.toContinuousLinearMap
        left_inv := fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
        right_inv := fun _ ↦ LinearMap.ext fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [eqv.finrank_eq, Subspace.dual_finrank_eq, TauCeti.finrank_tangentSpace x₀]
  have hker_dim : Module.finrank ℝ (LinearMap.ker (P.bivectorBilinAt x₀)) =
      Module.finrank ℝ E - 2 * r := by
    have hrk : Module.finrank ℝ (LinearMap.range (P.bivector.sharp x₀).toLinearMap) +
        Module.finrank ℝ (LinearMap.ker (P.bivector.sharp x₀).toLinearMap) =
        Module.finrank ℝ (TangentSpace I x₀ →L[ℝ] ℝ) :=
      LinearMap.finrank_range_add_finrank_ker (P.bivector.sharp x₀).toLinearMap
    have hrange_eq : Module.finrank ℝ (LinearMap.range (P.bivector.sharp x₀).toLinearMap) =
        P.rankAt x₀ := by
      rw [Manifold.PoissonManifold.rankAt_def]
      have hset : (LinearMap.range (P.bivector.sharp x₀).toLinearMap :
          Set (TangentSpace I x₀)) =
          (P.isPoissonBracket.characteristicDist x₀ : Set (TangentSpace I x₀)) := by
        ext v
        rw [SetLike.mem_coe, SetLike.mem_coe, LinearMap.mem_range,
          P.isPoissonBracket.mem_characteristicDist_iff]
        simp
      have hsub : LinearMap.range (P.bivector.sharp x₀).toLinearMap =
          P.isPoissonBracket.characteristicDist x₀ := SetLike.coe_injective hset
      rw [hsub]
    rw [P.ker_bivectorBilinAt x₀]
    rw [hrange_eq, hr x₀, hdual_dim] at hrk
    omega
  have hr_eq : r' = r := by
    rw [hdual_dim] at hdim'
    omega
  subst hr_eq
  refine ⟨r', q', hr, ?_, ⟨b, hb⟩,
    ⟨e, W, Wc, he_atlas, hx₀_src, hW_dim, ?_, hWWc, he_flat⟩⟩
  · omega
  · rw [hq', hker_dim, hWc_dim]

/-- **Constant-Rank Poisson Block-Darboux Normal Form Theorem**: on a regular (constant-rank)
Hausdorff boundaryless Poisson manifold `(M, P)` modeled on a finite-dimensional real vector
space `E` over a model with corners `I`:
1. There exist `r, q ∈ ℕ` with `2 * r + q = Module.finrank ℝ E` such that `P.rankAt x = 2 * r`
   everywhere on `M`, `P.bivectorBilinAt x₀` has block-Darboux matrix
   `Matrix.fromBlocks (Matrix.J (Fin r) ℝ) 0 0 0` in a cotangent basis at `x₀`, and there exists a
   smooth Frobenius foliation chart flattening `characteristicDist` onto a `2 * r`-dimensional
   subspace `W ≤ E` with `q`-dimensional complement `Wc` whose transverse projection differential
   annihilates `characteristicDist`.
2. When `P` has full symplectic rank (`P.rankAt x₀ = Module.finrank ℝ E`), `P` admits local
   standard Darboux coordinates `(q₁, …, q_n, p₁, …, p_n)` centered at `x₀` pulling back
   `stdSymplecticForm` to the Poisson bivector. -/
theorem constantRank_darboux_normalForm {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
    [T2Space M] [BoundarylessManifold I M]
    (P : Manifold.PoissonManifold I M) (hreg : P.IsRegularPoisson) (x₀ : M) :
    (∃ (r q : ℕ),
      (∀ x : M, P.rankAt x = 2 * r) ∧
      2 * r + q = Module.finrank ℝ E ∧
      (∃ b : Module.Basis ((Fin r ⊕ Fin r) ⊕ Fin q) ℝ (TangentSpace I x₀ →L[ℝ] ℝ),
        LinearMap.BilinForm.toMatrix b (P.bivectorBilinAt x₀) =
          Matrix.fromBlocks (Matrix.J (Fin r) ℝ) 0 0 0) ∧
      (∃ (e : OpenPartialHomeomorph M H) (W Wc : Submodule ℝ E),
        e ∈ IsManifold.maximalAtlas I (⊤ : ℕ∞) M ∧
        x₀ ∈ e.source ∧
        Module.finrank ℝ W = 2 * r ∧
        Module.finrank ℝ Wc = q ∧
        ∃ hcompl : IsCompl W Wc,
          (∀ y ∈ e.source,
            (P.isPoissonBracket.characteristicDist y).map
              (mfderiv I 𝓘(ℝ, E) (I ∘ e) y).toLinearMap = W) ∧
          (∀ y ∈ e.source, ∀ v ∈ P.isPoissonBracket.characteristicDist y,
            (Submodule.projection Wc W hcompl.symm)
              (mfderiv I 𝓘(ℝ, E) (I ∘ e) y v) = 0))) ∧
    (P.rankAt x₀ = Module.finrank ℝ E →
      ∃ (n : ℕ) (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
        M (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (⊤ : ℕ∞)),
        x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
        ∀ x ∈ chart.source, ∀ α γ : TangentSpace I x →L[ℝ] ℝ,
          P.bivectorBilinAt x α γ =
            stdSymplecticForm
              (mvfderiv I chart x (P.bivector.sharp x γ))
              (mvfderiv I chart x (P.bivector.sharp x α))) := by
  refine ⟨?_, fun hfull ↦ fullRank_poisson_darbouxChart P x₀ hfull⟩
  obtain ⟨r, q, hr, hdim, hb, e, W, Wc, he_atlas, hx₀_src, hW_dim, hWc_dim, hWWc, he_flat⟩ :=
    regularPoisson_characteristicFoliation_chart P hreg x₀
  refine ⟨r, q, hr, hdim, hb, e, W, Wc, he_atlas, hx₀_src, hW_dim, hWc_dim, hWWc, he_flat, ?_⟩
  intro y hy v hv
  have hvW : mfderiv I 𝓘(ℝ, E) (I ∘ e) y v ∈ W := by
    rw [← he_flat y hy]
    exact Submodule.mem_map_of_mem hv
  exact Submodule.projection_apply_of_mem_right hWWc.symm hvW

end ConstantRankDarboux

/-! ### 5. Positive regular Poisson witness vs. rank-jumping `𝔰𝔬(3)*` negative witness -/

section PoissonWitnesses

/-- **Positive Witness (Regular Constant-Rank-2 Product Poisson Manifold)**:
The product Poisson manifold `P = darbouxPoissonManifold.prod (0 : PoissonManifold 𝓘(ℝ, ℝ) ℝ)`
on `ℝ² × ℝ` has constant rank `2` everywhere (`P.IsRegularPoisson`) while possessing a nonconstant
global Casimir function `(x, z) ↦ z` whose Hamiltonian vector field vanishes everywhere. -/
theorem exists_regularPoisson_with_nonconstant_casimir :
    let P := Manifold.darbouxPoissonManifold.prod
      (0 : Manifold.PoissonManifold 𝓘(ℝ, ℝ) ℝ)
    P.IsRegularPoisson ∧
    (∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, P.rankAt p = 2) ∧
    (∃ f : ContMDiffMap (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
        (EuclideanSpace ℝ (Fin 2) × ℝ) ℝ (⊤ : ℕ∞),
      f ∈ P.isPoissonBracket.poissonCenter ∧
      f ∉ Set.range (algebraMap ℝ _)) := by
  intro P
  have hrank : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, P.rankAt p = 2 := by
    intro p
    rw [Manifold.PoissonManifold.rankAt_prod]
    have h1 : Manifold.darbouxPoissonManifold.rankAt p.1 = 2 :=
      Manifold.rankAt_darbouxPoissonManifold p.1
    have h2 : (0 : Manifold.PoissonManifold 𝓘(ℝ, ℝ) ℝ).rankAt p.2 = 0 := by
      rw [Manifold.PoissonManifold.rankAt_def]
      have hbot : (0 : Manifold.PoissonManifold 𝓘(ℝ, ℝ) ℝ).isPoissonBracket.characteristicDist
          p.2 = ⊥ := by
        rw [eq_bot_iff]
        intro v hv
        rw [(0 : Manifold.PoissonManifold 𝓘(ℝ, ℝ) ℝ).isPoissonBracket.mem_characteristicDist_iff,
          Manifold.PoissonManifold.sharpAt_isPoissonBracket] at hv
        obtain ⟨α, rfl⟩ := hv
        simp [Manifold.PoissonManifold.zero_bivector]
      rw [hbot, finrank_bot]
    rw [h1, h2]
  have hreg : P.IsRegularPoisson := by
    rw [Manifold.PoissonManifold.isRegularPoisson_iff]
    exact ⟨2, hrank⟩
  refine ⟨hreg, hrank, ⟨ContMDiffMap.snd, ?_, ?_⟩⟩
  · rw [P.isPoissonBracket.mem_poissonCenter_iff]
    intro g
    ext p
    rw [P.bracket_apply, Manifold.PoissonManifold.prod_bivector,
      Manifold.SmoothBivector.prod_sharp_apply, Manifold.PoissonManifold.zero_bivector,
      Manifold.SmoothBivector.zero_sharp]
    have hfst_comp : ((mvfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ))
        (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ),
          EuclideanSpace ℝ (Fin 2) × ℝ; 𝓘(ℝ, ℝ), ℝ⟯) p).comp
        ((TauCeti.Manifold.tangentSpaceProdEquiv
          (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (J := 𝓘(ℝ, ℝ)) p).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ
            (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1)
            (TangentSpace 𝓘(ℝ, ℝ) p.2)))) = 0 := by
      ext u
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, zero_apply]
      have hmf : mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
          (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ),
            EuclideanSpace ℝ (Fin 2) × ℝ; 𝓘(ℝ, ℝ), ℝ⟯) p =
          ContinuousLinearMap.snd ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1)
            (TangentSpace 𝓘(ℝ, ℝ) p.2) :=
        mfderiv_snd (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (I' := 𝓘(ℝ, ℝ)) (x := p)
      change NormedSpace.fromTangentSpace (ContMDiffMap.snd p)
        (mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ)
          (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ),
            EuclideanSpace ℝ (Fin 2) × ℝ; 𝓘(ℝ, ℝ), ℝ⟯) p
          ((TauCeti.Manifold.tangentSpaceProdEquiv
            (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (J := 𝓘(ℝ, ℝ)) p).symm (u, 0))) = 0
      rw [hmf]
      simp [TauCeti.Manifold.tangentSpaceProdEquiv_symm_apply]
      rfl
    rw [hfst_comp, map_zero]
    have hzero : ((TauCeti.Manifold.tangentSpaceProdEquiv
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (J := 𝓘(ℝ, ℝ)) p).symm
        ((0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1),
         (0 : TangentSpace 𝓘(ℝ, ℝ) p.2))) = 0 := map_zero _
    change (mvfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod 𝓘(ℝ, ℝ)) g p)
      ((TauCeti.Manifold.tangentSpaceProdEquiv
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (J := 𝓘(ℝ, ℝ)) p).symm
        ((0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p.1),
         (0 : TangentSpace 𝓘(ℝ, ℝ) p.2))) = 0
    rw [hzero, map_zero]
  · rintro ⟨c, hc⟩
    have h0 := DFunLike.congr_fun hc (0, (0 : ℝ))
    have h1 := DFunLike.congr_fun hc (0, (1 : ℝ))
    change c = (0 : ℝ) at h0
    change c = (1 : ℝ) at h1
    linarith

/-- **Negative Witness (Non-Regular Rank-Jumping `𝔰𝔬(3)*` Lie--Poisson Manifold)**:
On `so3LiePoissonManifold`, the origin leaf `{0}` has rank `0` while unit sphere leaves `S²` have
rank `2`, so `¬ so3LiePoissonManifold.IsRegularPoisson`. -/
theorem not_isRegularPoisson_so3 :
    ¬ Manifold.so3LiePoissonManifold.IsRegularPoisson := by
  rw [Manifold.PoissonManifold.isRegularPoisson_iff]
  rintro ⟨rk, hrk⟩
  have h0 : Manifold.so3LiePoissonManifold.rankAt 0 = 0 := by
    have hs := Manifold.exists_jumping_symplecticLeaves_so3LiePoissonManifold.1
      (0 : EuclideanSpace ℝ (Fin 0))
    have hmap := Manifold.so3OriginSymplecticLeaf_map_apply (0 : EuclideanSpace ℝ (Fin 0))
    rw [hmap] at hs
    exact hs
  have hpt : EuclideanSpace.basisFun (Fin 3) ℝ 0 ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    simp
  have h2 : Manifold.so3LiePoissonManifold.rankAt
      (EuclideanSpace.basisFun (Fin 3) ℝ 0) = 2 := by
    have hs := Manifold.exists_jumping_symplecticLeaves_so3LiePoissonManifold.2
      ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, hpt⟩
    have hmap : Manifold.so3SphereSymplecticLeaf.map
        ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, hpt⟩ =
        EuclideanSpace.basisFun (Fin 3) ℝ 0 :=
      Manifold.so3SphereSymplecticLeaf_map_apply ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, hpt⟩
    rw [hmap] at hs
    exact hs
  have heq : Manifold.so3LiePoissonManifold.rankAt 0 =
      Manifold.so3LiePoissonManifold.rankAt (EuclideanSpace.basisFun (Fin 3) ℝ 0) :=
    (hrk 0).trans (hrk (EuclideanSpace.basisFun (Fin 3) ℝ 0)).symm
  omega

end PoissonWitnesses

end PaperLib.Geometry.Poisson
