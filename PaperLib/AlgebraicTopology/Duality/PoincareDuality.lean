module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.AlgebraicTopology.Singular.BettiNumber

import TauCeti.AlgebraicTopology.Cohomology.Cap.Associativity
import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
import TauCeti.AlgebraicTopology.Cohomology.Cap.Unit
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.Topology.CWComplex.Classical.Sphere.Basic

/-!
# Singular Cap-Product Poincaré Duality, Betti Symmetry, and Intersection Parity

This module formulates Poincaré duality directly in terms of the singular Alexander–Whitney cap
product on a topological space $M$ over a commutative ring $R$ and develops its unconditional
homological, Betti-number, cohomological intersection-pairing, Euler-characteristic, and
$4r$-dimensional signature-parity consequences, together with closed sphere witnesses across all
positive dimensions and non-compact or wrong-dimension counterexamples.

## Main declarations

- `TopCat.singularCapWith`: the $R$-linear cap-product evaluation homomorphism
  $(- \frown \mu) : H^p(X; R) \to H_q(X; R)$ for $p + q = n$ and $\mu \in H_n(X; R)$, with
  unitality `TopCat.singularCapWith_constSingularCocycle_one`, cap–cup associativity
  `TopCat.singularCapWith_assoc`, Kronecker adjointness `TopCat.singularKronecker_singularCapWith`,
  and the projection formula `TopCat.singularHomologyMap_singularCapWith`.
- `TopologicalSpace.IsPoincareDualitySpace`: predicate (implemented as a `Prop`-valued typeclass)
  asserting that a topological space $M$ admits a fundamental class $\mu \in H_n(M; R)$ such that
  capping with $\mu$ is bijective whenever $p + q = n$ and both $H_k(M; R)$ and $H^k(M; R)$ vanish
  for $k > n$, with `TopologicalSpace.fundamentalClass`, `TopologicalSpace.poincareCapEquiv`, and
  `TopologicalSpace.poincareCapSubEquiv`.
- `TopCat.singularIntersectionPairing`: the cohomological intersection pairing
  $\mathcal{I}_\mu(\alpha, \beta) = \langle \alpha \smile \beta, \mu \rangle$, together with Betti
  symmetry (`TopologicalSpace.IsPoincareDualitySpace.bettiNumber_eq_of_add_eq`,
  `TopologicalSpace.IsPoincareDualitySpace.bettiNumber_eq_sub`), high-degree vanishing
  (`TopologicalSpace.IsPoincareDualitySpace.bettiNumber_eq_zero_of_gt`), and perfect-pairing
  unimodularity over fields (`TopCat.isPerfPair_singularIntersectionPairing`,
  `TopologicalSpace.IsPoincareDualitySpace.isPerfPair_singularIntersectionPairing`,
  `TopologicalSpace.IsPoincareDualitySpace.isPerfPair_singularIntersectionPairing_of_finiteCWType`).
- `AlgebraicTopology.truncatedEulerChar`: the truncated alternating Betti sum
  $\chi_n(M; K) = \sum_{k = 0}^n (-1)^k b_k(M; K)$, its agreement with `TauCeti.eulerChar` on
  spaces of finite CW type
  (`TopologicalSpace.IsPoincareDualitySpace.eulerChar_eq_truncatedEulerChar`), reflection
  (`TopologicalSpace.IsPoincareDualitySpace.truncatedEulerChar_eq_neg_one_pow_mul`), odd-dimensional
  vanishing (`TopologicalSpace.IsPoincareDualitySpace.truncatedEulerChar_eq_zero_of_odd`,
  `TopologicalSpace.IsPoincareDualitySpace.eulerChar_eq_zero_of_odd`), even middle-degree
  decomposition and modulo-two congruence
  (`TopologicalSpace.IsPoincareDualitySpace.truncatedEulerChar_two_mul`,
  `TopologicalSpace.IsPoincareDualitySpace.truncatedEulerChar_two_mul_emod_two`), and
  $4r$-dimensional signature parity
  (`TopologicalSpace.IsPoincareDualitySpace.signature_emod_two_eq_truncatedEulerChar`,
  `TopologicalSpace.IsPoincareDualitySpace.signature_emod_two_eq_eulerChar`).
- `TopologicalSpace.isPoincareDualitySpace_punit`,
  `TopologicalSpace.isPoincareDualitySpace_sphere_succ`,
  `TopologicalSpace.not_compactSpace_real`,
  `TopologicalSpace.not_isPoincareDualitySpace_one_real`,
  `TopologicalSpace.not_isPoincareDualitySpace_two_sphere_one`: positive witnesses over arbitrary
  commutative rings on `PUnit` and `TopCat.sphere (m + 1)` and negative witnesses on $\mathbb{R}$
  and on the compact nontrivial circle `TopCat.sphere 1`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology

universe w

/-! ### Evaluation of singular cap product on a homology class -/

namespace TopCat

section CapWith

variable (X : TopCat.{w}) (R : Type w) [CommRing R]

/-- **Evaluation of the singular cap product on a homology class**: for a space $X$, a commutative
ring $R$, degrees $p + q = n$, and a singular homology class $\mu \in H_n(X; R)$,
`X.singularCapWith R p q n h μ` is the $R$-linear map $(- \frown \mu) : H^p(X; R) \to H_q(X; R)$
obtained by evaluating `TopCat.singularCap` at $\mu$. -/
def singularCapWith (p q n : ℕ) (h : p + q = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) :
    X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p →ₗ[R]
      ((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).obj X :=
  (LinearMap.applyₗ μ).comp
    (ModuleCat.homLinearEquiv.toLinearMap.comp
      (X.singularCap R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom p q n h))

/-- Definitional expansion of `TopCat.singularCapWith` as evaluation of `TopCat.singularCap` at the
homology class $\mu$. -/
theorem singularCapWith_def (p q n : ℕ) (h : p + q = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) :
    X.singularCapWith R p q n h μ =
      (LinearMap.applyₗ μ).comp
        (ModuleCat.homLinearEquiv.toLinearMap.comp
          (X.singularCap R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom p q n h)) :=
  rfl

/-- Evaluation formula for `TopCat.singularCapWith` on a cohomology class $\alpha$. -/
@[simp, grind =]
theorem singularCapWith_apply (p q n : ℕ) (h : p + q = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p) :
    X.singularCapWith R p q n h μ α =
      X.singularCap R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom p q n h α μ :=
  rfl

/-- Capping with the zero homology class is the zero linear map. -/
@[simp, grind =]
theorem singularCapWith_zero (p q n : ℕ) (h : p + q = n) :
    X.singularCapWith R p q n h 0 = 0 := by
  ext α
  simp

/-- `TopCat.singularCapWith` is additive in the homology class. -/
@[simp, grind =]
theorem singularCapWith_add (p q n : ℕ) (h : p + q = n)
    (μ ν : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) :
    X.singularCapWith R p q n h (μ + ν) =
      X.singularCapWith R p q n h μ + X.singularCapWith R p q n h ν := by
  ext α
  simp

/-- `TopCat.singularCapWith` is $R$-homogeneous in the homology class. -/
@[simp, grind =]
theorem singularCapWith_smul (p q n : ℕ) (h : p + q = n) (r : R)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) :
    X.singularCapWith R p q n h (r • μ) = r • X.singularCapWith R p q n h μ := by
  ext α
  simp

/-- **Unitality of capping with a homology class**: capping any $\mu \in H_n(X; R)$ with the
cohomological multiplicative unit $1 \in H^0(X; R)$ (represented by the constant degree-zero
cocycle of value $\mathrm{id}_R$) recovers $\mu$. -/
@[grind =]
theorem singularCapWith_constSingularCocycle_one (n : ℕ) (h : 0 + n = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) :
    X.singularCapWith R 0 n n h μ
      ((X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ 0
        (X.constSingularCocycle R (𝟙 (ModuleCat.of R R)))) = μ :=
  ConcreteCategory.congr_hom (TauCeti.singularCap_unit R (ModuleCat.of R R) n) μ

/-- **Cap–cup associativity for `TopCat.singularCapWith`**: capping $\mu \in H_n(X; R)$ first with
$\alpha \in H^p(X; R)$ and then with $\beta \in H^q(X; R)$ agrees with capping $\mu$ once with the
cup product $\alpha \smile \beta \in H^{p + q}(X; R)$. -/
theorem singularCapWith_assoc {p q r m n : ℕ} (hp : p + m = n) (hq : q + r = m)
    (hpqr : (p + q) + r = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p)
    (β : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) q) :
    X.singularCapWith R q r m hq (X.singularCapWith R p m n hp μ α) β =
      X.singularCapWith R (p + q) r n hpqr μ
        (X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
          p q (p + q) rfl α β) := by
  have h_assoc := X.singularCap_assoc R hp hq α β
  rw [← unitors_equal] at h_assoc
  exact ConcreteCategory.congr_hom h_assoc μ

/-- **Kronecker adjointness of cap and cup products**: evaluating $\beta \in H^q(X; R)$ via the
singular Kronecker map on $\alpha \frown \mu \in H_q(X; R)$ equals evaluating $\alpha \smile \beta$
on $\mu \in H_n(X; R)$. -/
theorem singularKronecker_singularCapWith (p q n : ℕ) (h : p + q = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p)
    (β : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) q) :
    X.singularKronecker R q β (X.singularCapWith R p q n h μ α) =
      X.singularKronecker R n
        (X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
          p q n h α β) μ :=
  ConcreteCategory.congr_hom
    (X.singularCap_comp_singularKronecker (R := ModuleCat.of R R)
      (S := ModuleCat.of R R) (T := ModuleCat.of R R) (N := ModuleCat.of R R)
      R (λ_ (ModuleCat.of R R)).inv p q n h α β) μ

variable {X} in
/-- **Projection formula for `TopCat.singularCapWith`**: for any continuous map $f : X \to Y$,
homology class $\mu \in H_n(X; R)$, and cohomology class $\alpha \in H^p(Y; R)$ with $p + q = n$,
$f_*(f^*\alpha \frown \mu) = \alpha \frown f_*\mu$. -/
theorem singularHomologyMap_singularCapWith {Y : TopCat.{w}} (f : X ⟶ Y) (p q n : ℕ)
    (h : p + q = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α : Y.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p) :
    ((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).map f
        (X.singularCapWith R p q n h μ (TopCat.singularCohomologyMap f p α)) =
      Y.singularCapWith R p q n h
        (((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).map f μ) α :=
  ConcreteCategory.congr_hom
    (TopCat.singularCap_naturality f R (λ_ (ModuleCat.of R R)).inv
      (λ_ (ModuleCat.of R R)).hom p q n h α) μ

/-- **Cohomological intersection pairing** $\mathcal{I}_\mu : H^p(X; R) \to H^q(X; R) \to R$
associated to a singular homology class $\mu \in H_n(X; R)$ for $p + q = n$, sending
$(\alpha, \beta)$ to the Kronecker pairing $\langle \alpha \smile \beta, \mu \rangle$. -/
def singularIntersectionPairing (p q n : ℕ) (h : p + q = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) :
    X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p →ₗ[R]
      X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) q →ₗ[R] R :=
  LinearMap.compr₂
    (X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom p q n h)
    ((LinearMap.applyₗ μ).comp
      (ModuleCat.homLinearEquiv.toLinearMap.comp
        (X.singularKronecker (R := ModuleCat.of R R) (M := ModuleCat.of R R) R n)))

/-- Definitional expansion of `TopCat.singularIntersectionPairing` as cup product followed by
Kronecker evaluation on $\mu$. -/
theorem singularIntersectionPairing_def (p q n : ℕ) (h : p + q = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X) :
    X.singularIntersectionPairing R p q n h μ =
      LinearMap.compr₂
        (X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom p q n h)
        ((LinearMap.applyₗ μ).comp
          (ModuleCat.homLinearEquiv.toLinearMap.comp
            (X.singularKronecker (R := ModuleCat.of R R) (M := ModuleCat.of R R) R n))) :=
  rfl

/-- Evaluation formula for `TopCat.singularIntersectionPairing` on a pair of cohomology classes. -/
@[simp, grind =]
theorem singularIntersectionPairing_apply (p q n : ℕ) (h : p + q = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p)
    (β : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) q) :
    X.singularIntersectionPairing R p q n h μ α β =
      X.singularKronecker R n
        (X.singularCup R (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
          p q n h α β) μ :=
  rfl

/-- Adjointness identity $\mathcal{I}_\mu(\alpha, \beta) = \langle \beta, \alpha \frown \mu \rangle$
for the cohomological intersection pairing. -/
theorem singularIntersectionPairing_eq_singularKronecker_singularCapWith
    (p q n : ℕ) (h : p + q = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (α : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p)
    (β : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) q) :
    X.singularIntersectionPairing R p q n h μ α β =
      X.singularKronecker R q β (X.singularCapWith R p q n h μ α) :=
  (X.singularKronecker_singularCapWith R p q n h μ α β).symm

end CapWith

section FieldPerfPair

variable (X : TopCat.{w}) (K : Type w) [Field K]

/-- Over a field $K$, whenever capping with $\mu \in H_n(X; K)$ is bijective in complementary
degrees $p + q = n$ and $H_q(X; K)$ is finite-dimensional over $K$, the cohomological intersection
pairing $\mathcal{I}_\mu : H^p(X; K) \to H^q(X; K) \to K$ is a perfect bilinear pairing. -/
theorem isPerfPair_singularIntersectionPairing (p q n : ℕ) (h : p + q = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} K) n).obj (ModuleCat.of K K)).obj X)
    (hcap : Function.Bijective (X.singularCapWith K p q n h μ))
    [Module.Finite K
      (((singularHomologyFunctor (ModuleCat.{w} K) q).obj (ModuleCat.of K K)).obj X)] :
    (X.singularIntersectionPairing K p q n h μ).IsPerfPair := by
  let eCap : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) p ≃ₗ[K]
      ((singularHomologyFunctor (ModuleCat.{w} K) q).obj (ModuleCat.of K K)).obj X :=
    LinearEquiv.ofBijective (X.singularCapWith K p q n h μ) hcap
  let eDual : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) q ≃ₗ[K]
      Module.Dual K
        (((singularHomologyFunctor (ModuleCat.{w} K) q).obj (ModuleCat.of K K)).obj X) :=
    X.singularCohomologyDualEquiv q
  refine LinearMap.IsPerfPair.congr (p := Module.Dual.eval K _) eCap eDual
    (X.singularIntersectionPairing K p q n h μ) ?_
  ext x φ
  simp only [LinearMap.compl₁₂_apply,
    singularIntersectionPairing_eq_singularKronecker_singularCapWith]
  change (X.singularKronecker K q (eDual.symm φ)).hom
    (X.singularCapWith K p q n h μ (eCap.symm x)) = Module.Dual.eval K _ x φ
  have h1 : X.singularCapWith K p q n h μ (eCap.symm x) = x := eCap.apply_symm_apply x
  have h2 : (X.singularKronecker K q (eDual.symm φ)).hom = φ := by
    rw [← TopCat.singularCohomologyDualEquiv_apply]
    exact eDual.apply_symm_apply φ
  rw [h1, h2, Module.Dual.eval_apply]

end FieldPerfPair

end TopCat

/-! ### Truncated Euler characteristic -/

namespace AlgebraicTopology

/-- **Truncated alternating Betti sum**
$\chi_n(M; K) := \sum_{k = 0}^n (-1)^k b_k(M; K) \in \mathbb{Z}$
of a topological space $M$ up to formal dimension $n$ over a division ring $K$. -/
def truncatedEulerChar (K : Type w) [DivisionRing K] (n : ℕ)
    (M : Type w) [TopologicalSpace M] : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (TauCeti.bettiNumber K M k : ℤ)

/-- Definitional expansion of `AlgebraicTopology.truncatedEulerChar`. -/
theorem truncatedEulerChar_def (K : Type w) [DivisionRing K] (n : ℕ)
    (M : Type w) [TopologicalSpace M] :
    truncatedEulerChar K n M =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (TauCeti.bettiNumber K M k : ℤ) :=
  rfl

/-- At formal dimension $0$, the truncated Euler characteristic equals the zeroth Betti number. -/
@[simp, grind =]
theorem truncatedEulerChar_zero (K : Type w) [DivisionRing K]
    (M : Type w) [TopologicalSpace M] :
    truncatedEulerChar K 0 M = (TauCeti.bettiNumber K M 0 : ℤ) := by
  simp [truncatedEulerChar]

/-- Successor recursion for `AlgebraicTopology.truncatedEulerChar`. -/
@[simp, grind =]
theorem truncatedEulerChar_succ (K : Type w) [DivisionRing K] (n : ℕ)
    (M : Type w) [TopologicalSpace M] :
    truncatedEulerChar K (n + 1) M =
      truncatedEulerChar K n M + (-1 : ℤ) ^ (n + 1) * (TauCeti.bettiNumber K M (n + 1) : ℤ) := by
  rw [truncatedEulerChar, Finset.sum_range_succ, ← truncatedEulerChar]

end AlgebraicTopology

/-! ### Poincaré duality spaces, Betti symmetry, intersection unimodularity, and parity -/

namespace TopologicalSpace

section CommRing

variable (R : Type w) [CommRing R] (n : ℕ) (M : Type w) [TopologicalSpace M]

/-- **$R$-oriented Poincaré duality space of formal dimension $n$**: a topological space $M$
admitting a fundamental homology class $\mu \in H_n(M; R)$ such that capping with $\mu$ is
bijective in all complementary degrees $p + q = n$ and both $H_k(M; R)$ and $H^k(M; R)$ vanish
above degree $n$. -/
class IsPoincareDualitySpace : Prop where
  /-- Existence of a fundamental homology class inducing cap-product bijections in complementary
  degrees and accompanied by homological and cohomological vanishing above degree $n$. -/
  exists_fundamentalClass :
    ∃ μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj
        (ModuleCat.of R R)).obj (TopCat.of M),
      (∀ p q : ℕ, ∀ hpq : p + q = n,
        Function.Bijective ((TopCat.of M).singularCapWith R p q n hpq μ)) ∧
      (∀ k : ℕ, n < k →
        Limits.IsZero (((singularHomologyFunctor (ModuleCat.{w} R) k).obj
          (ModuleCat.of R R)).obj (TopCat.of M)) ∧
        Limits.IsZero ((TopCat.of M).singularCohomology
          (ModuleCat.of R R) R (ModuleCat.of R R) k))

/-- Characterization of `TopologicalSpace.IsPoincareDualitySpace` by existence of a fundamental
class with complementary cap-product bijections and vanishing above degree $n$. -/
@[grind =]
theorem isPoincareDualitySpace_iff :
    IsPoincareDualitySpace R n M ↔
      ∃ μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj
          (ModuleCat.of R R)).obj (TopCat.of M),
        (∀ p q : ℕ, ∀ hpq : p + q = n,
          Function.Bijective ((TopCat.of M).singularCapWith R p q n hpq μ)) ∧
        (∀ k : ℕ, n < k →
          Limits.IsZero (((singularHomologyFunctor (ModuleCat.{w} R) k).obj
            (ModuleCat.of R R)).obj (TopCat.of M)) ∧
          Limits.IsZero ((TopCat.of M).singularCohomology
            (ModuleCat.of R R) R (ModuleCat.of R R) k)) :=
  ⟨fun h ↦ h.exists_fundamentalClass, fun h ↦ ⟨h⟩⟩

/-- Chosen fundamental homology class $\mu \in H_n(M; R)$ of an $R$-oriented Poincaré duality
space $M$ of formal dimension $n$. -/
def fundamentalClass [h : IsPoincareDualitySpace R n M] :
    ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj (TopCat.of M) :=
  h.exists_fundamentalClass.choose

/-- Capping with `TopologicalSpace.fundamentalClass` is bijective in all complementary degrees
$p + q = n$. -/
theorem IsPoincareDualitySpace.bijective_singularCapWith [h : IsPoincareDualitySpace R n M]
    {p q : ℕ} (hpq : p + q = n) :
    Function.Bijective
      ((TopCat.of M).singularCapWith R p q n hpq (fundamentalClass R n M)) :=
  h.exists_fundamentalClass.choose_spec.1 p q hpq

/-- Singular homology $H_k(M; R)$ vanishes in all degrees $k > n$ on an $n$-dimensional Poincaré
duality space. -/
theorem IsPoincareDualitySpace.isZero_singularHomology_of_gt [h : IsPoincareDualitySpace R n M]
    {k : ℕ} (hk : n < k) :
    Limits.IsZero (((singularHomologyFunctor (ModuleCat.{w} R) k).obj
      (ModuleCat.of R R)).obj (TopCat.of M)) :=
  (h.exists_fundamentalClass.choose_spec.2 k hk).1

/-- Singular cohomology $H^k(M; R)$ vanishes in all degrees $k > n$ on an $n$-dimensional Poincaré
duality space. -/
theorem IsPoincareDualitySpace.isZero_singularCohomology_of_gt [h : IsPoincareDualitySpace R n M]
    {k : ℕ} (hk : n < k) :
    Limits.IsZero ((TopCat.of M).singularCohomology
      (ModuleCat.of R R) R (ModuleCat.of R R) k) :=
  (h.exists_fundamentalClass.choose_spec.2 k hk).2

/-- **Poincaré duality cap-product equivalence** $H^p(M; R) \simeq_R H_q(M; R)$ for complementary
degrees $p + q = n$, induced by capping with `TopologicalSpace.fundamentalClass`. -/
def poincareCapEquiv [IsPoincareDualitySpace R n M] {p q : ℕ} (hpq : p + q = n) :
    (TopCat.of M).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p ≃ₗ[R]
      ((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).obj (TopCat.of M) :=
  LinearEquiv.ofBijective
    ((TopCat.of M).singularCapWith R p q n hpq (fundamentalClass R n M))
    (IsPoincareDualitySpace.bijective_singularCapWith R n M hpq)

/-- Definitional expansion of `TopologicalSpace.poincareCapEquiv`. -/
theorem poincareCapEquiv_def [IsPoincareDualitySpace R n M] {p q : ℕ} (hpq : p + q = n) :
    poincareCapEquiv R n M hpq =
      LinearEquiv.ofBijective
        ((TopCat.of M).singularCapWith R p q n hpq (fundamentalClass R n M))
        (IsPoincareDualitySpace.bijective_singularCapWith R n M hpq) :=
  rfl

/-- Evaluation of `TopologicalSpace.poincareCapEquiv` on a cohomology class $\alpha$. -/
@[simp, grind =]
theorem poincareCapEquiv_apply [IsPoincareDualitySpace R n M] {p q : ℕ} (hpq : p + q = n)
    (α : (TopCat.of M).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p) :
    poincareCapEquiv R n M hpq α =
      (TopCat.of M).singularCapWith R p q n hpq (fundamentalClass R n M) α :=
  rfl

/-- **Poincaré duality cap-product equivalence in subtracted degree**
$H^k(M; R) \simeq_R H_{n - k}(M; R)$ for $k \le n$. -/
def poincareCapSubEquiv [IsPoincareDualitySpace R n M] {k : ℕ} (hk : k ≤ n) :
    (TopCat.of M).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k ≃ₗ[R]
      ((singularHomologyFunctor (ModuleCat.{w} R) (n - k)).obj
        (ModuleCat.of R R)).obj (TopCat.of M) :=
  poincareCapEquiv R n M (Nat.add_sub_of_le hk)

/-- Definitional expansion of `TopologicalSpace.poincareCapSubEquiv`. -/
theorem poincareCapSubEquiv_def [IsPoincareDualitySpace R n M] {k : ℕ} (hk : k ≤ n) :
    poincareCapSubEquiv R n M hk = poincareCapEquiv R n M (Nat.add_sub_of_le hk) :=
  rfl

/-- Evaluation of `TopologicalSpace.poincareCapSubEquiv` on a cohomology class $\alpha$. -/
@[simp, grind =]
theorem poincareCapSubEquiv_apply [IsPoincareDualitySpace R n M] {k : ℕ} (hk : k ≤ n)
    (α : (TopCat.of M).singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k) :
    poincareCapSubEquiv R n M hk α =
      (TopCat.of M).singularCapWith R k (n - k) n (Nat.add_sub_of_le hk)
        (fundamentalClass R n M) α :=
  rfl

variable {R n M} in
/-- Homeomorphic spaces satisfy $R$-oriented Poincaré duality of formal dimension $n$
simultaneously. -/
theorem Homeomorph.isPoincareDualitySpace_iff {N : Type w} [TopologicalSpace N] (e : M ≃ₜ N) :
    IsPoincareDualitySpace R n M ↔ IsPoincareDualitySpace R n N := by
  let iso : TopCat.of M ≅ TopCat.of N := TopCat.isoOfHomeo e
  have trans : ∀ {X Y : TopCat.{w}} (i : X ≅ Y),
      (∃ μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X,
        (∀ p q : ℕ, ∀ hpq : p + q = n,
          Function.Bijective (X.singularCapWith R p q n hpq μ)) ∧
        (∀ k : ℕ, n < k →
          Limits.IsZero (((singularHomologyFunctor (ModuleCat.{w} R) k).obj
            (ModuleCat.of R R)).obj X) ∧
          Limits.IsZero (X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k))) →
      ∃ ν : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj Y,
        (∀ p q : ℕ, ∀ hpq : p + q = n,
          Function.Bijective (Y.singularCapWith R p q n hpq ν)) ∧
        (∀ k : ℕ, n < k →
          Limits.IsZero (((singularHomologyFunctor (ModuleCat.{w} R) k).obj
            (ModuleCat.of R R)).obj Y) ∧
          Limits.IsZero (Y.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k)) := by
    intro X Y i ⟨μ, hcap, hzero⟩
    refine ⟨((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).map i.hom μ,
      fun p q hpq ↦ ?_, fun k hk ↦ ?_⟩
    · let eCoh : Y.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p ≃ₗ[R]
          X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) p :=
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of R R) R (ModuleCat.of R R) p).mapIso
          i.op).toLinearEquiv
      let eHom : ((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).obj X ≃ₗ[R]
          ((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).obj Y :=
        (((singularHomologyFunctor (ModuleCat.{w} R) q).obj (ModuleCat.of R R)).mapIso
          i).toLinearEquiv
      have h_eq : ⇑(Y.singularCapWith R p q n hpq
          (((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).map i.hom μ)) =
          ⇑eHom ∘ ⇑(X.singularCapWith R p q n hpq μ) ∘ ⇑eCoh := by
        funext α
        exact (TopCat.singularHomologyMap_singularCapWith R i.hom p q n hpq μ α).symm
      rw [h_eq]
      exact eHom.bijective.comp ((hcap p q hpq).comp eCoh.bijective)
    · refine ⟨(hzero k hk).1.of_iso
        (((singularHomologyFunctor (ModuleCat.{w} R) k).obj (ModuleCat.of R R)).mapIso i.symm),
        (hzero k hk).2.of_iso
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of R R) R (ModuleCat.of R R) k).mapIso
            i.op)⟩
  exact ⟨fun ⟨h⟩ ↦ ⟨trans iso h⟩, fun ⟨h⟩ ↦ ⟨trans iso.symm h⟩⟩

end CommRing

/-! ### Field consequences: Betti symmetry, unimodularity, Euler characteristic, and $4r$ parity -/

section Field

variable (K : Type w) [Field K] (n : ℕ) (M : Type w) [TopologicalSpace M]

/-- **Betti number symmetry** $b_p(M; K) = b_q(M; K)$ for $p + q = n$ on any $K$-oriented Poincaré
duality space $M$ of formal dimension $n$ over a field $K$. -/
theorem IsPoincareDualitySpace.bettiNumber_eq_of_add_eq [IsPoincareDualitySpace K n M]
    {p q : ℕ} (hpq : p + q = n) :
    TauCeti.bettiNumber K M p = TauCeti.bettiNumber K M q := by
  rw [TauCeti.bettiNumber_def, TauCeti.bettiNumber_def, ← TopCat.finrank_singularCohomology]
  exact (poincareCapEquiv K n M hpq).finrank_eq

/-- **Subtracted-degree Betti number symmetry** $b_k(M; K) = b_{n - k}(M; K)$ for $0 \le k \le n$ on
any $K$-oriented Poincaré duality space $M$ of formal dimension $n$ over a field $K$. -/
theorem IsPoincareDualitySpace.bettiNumber_eq_sub [IsPoincareDualitySpace K n M]
    {k : ℕ} (hk : k ≤ n) :
    TauCeti.bettiNumber K M k = TauCeti.bettiNumber K M (n - k) :=
  IsPoincareDualitySpace.bettiNumber_eq_of_add_eq K n M (Nat.add_sub_of_le hk)

/-- **High-degree Betti vanishing** $b_k(M; K) = 0$ for all $k > n$ on any $K$-oriented Poincaré
duality space $M$ of formal dimension $n$. -/
theorem IsPoincareDualitySpace.bettiNumber_eq_zero_of_gt [IsPoincareDualitySpace K n M]
    {k : ℕ} (hk : n < k) :
    TauCeti.bettiNumber K M k = 0 := by
  rw [TauCeti.bettiNumber_def]
  have hz := IsPoincareDualitySpace.isZero_singularHomology_of_gt K n M hk
  have : Subsingleton
      (((singularHomologyFunctor (ModuleCat.{w} K) k).obj (ModuleCat.of K K)).obj (TopCat.of M)) :=
    ModuleCat.subsingleton_of_isZero hz
  exact Module.finrank_zero_of_subsingleton

/-- **Unimodularity of the cohomological intersection pairing** on a $K$-oriented Poincaré duality
space $M$ of formal dimension $n$: when $p + q = n$ and $H_q(M; K)$ is finite-dimensional over $K$,
$\mathcal{I}_\mu : H^p(M; K) \to H^q(M; K) \to K$ is a perfect pairing. -/
theorem IsPoincareDualitySpace.isPerfPair_singularIntersectionPairing
    [IsPoincareDualitySpace K n M] {p q : ℕ} (hpq : p + q = n)
    [Module.Finite K
      (((singularHomologyFunctor (ModuleCat.{w} K) q).obj (ModuleCat.of K K)).obj (TopCat.of M))] :
    ((TopCat.of M).singularIntersectionPairing K p q n hpq (fundamentalClass K n M)).IsPerfPair :=
  TopCat.isPerfPair_singularIntersectionPairing (TopCat.of M) K p q n hpq
    (fundamentalClass K n M) (IsPoincareDualitySpace.bijective_singularCapWith K n M hpq)

/-- **Unimodularity of the cohomological intersection pairing on finite-CW-type spaces**: for any
$K$-oriented Poincaré duality space $M$ of formal dimension $n$ having finite CW type, the
cohomological intersection pairing in complementary degrees $p + q = n$ is a perfect pairing. -/
theorem IsPoincareDualitySpace.isPerfPair_singularIntersectionPairing_of_finiteCWType
    [TauCeti.FiniteCWType M] [IsPoincareDualitySpace K n M] {p q : ℕ} (hpq : p + q = n) :
    ((TopCat.of M).singularIntersectionPairing K p q n hpq
      (fundamentalClass K n M)).IsPerfPair := by
  have : Module.Finite K
      (((singularHomologyFunctor (ModuleCat.{w} K) q).obj (ModuleCat.of K K)).obj (TopCat.of M)) :=
    TauCeti.finite_singularHomology_of_finiteCWType M (ModuleCat.of K K) q
  exact IsPoincareDualitySpace.isPerfPair_singularIntersectionPairing K n M hpq

/-- **Comparison with the topological Euler characteristic**: on a $K$-oriented Poincaré duality
space $M$ of formal dimension $n$ having finite CW type, `TauCeti.eulerChar M` equals the truncated
alternating Betti sum `AlgebraicTopology.truncatedEulerChar K n M`. -/
theorem IsPoincareDualitySpace.eulerChar_eq_truncatedEulerChar [TauCeti.FiniteCWType M]
    [IsPoincareDualitySpace K n M] :
    TauCeti.eulerChar M = truncatedEulerChar K n M := by
  rw [TauCeti.eulerChar_eq_finsum_finrank_singularHomology M K, truncatedEulerChar_def]
  have hsupp : Function.support (fun i : ℕ ↦
      (-1 : ℤ) ^ i * (Module.finrank K
        (((singularHomologyFunctor (ModuleCat.{w} K) i).obj
          (ModuleCat.of K K)).obj (TopCat.of M)) : ℤ)) ⊆
      ↑(Finset.range (n + 1)) := by
    intro i hi
    simp only [Function.mem_support, Finset.mem_coe, Finset.mem_range] at hi ⊢
    by_contra! hle
    have hb : TauCeti.bettiNumber K M i = 0 :=
      IsPoincareDualitySpace.bettiNumber_eq_zero_of_gt K n M (by omega)
    rw [TauCeti.bettiNumber_def] at hb
    exact hi (by simp [hb])
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TauCeti.bettiNumber_def]

/-- **Euler characteristic reflection law** $\chi_n(M; K) = (-1)^n \chi_n(M; K)$ on a $K$-oriented
Poincaré duality space $M$ of formal dimension $n$. -/
theorem IsPoincareDualitySpace.truncatedEulerChar_eq_neg_one_pow_mul
    [IsPoincareDualitySpace K n M] :
    truncatedEulerChar K n M = (-1 : ℤ) ^ n * truncatedEulerChar K n M := by
  rw [truncatedEulerChar_def, Finset.mul_sum]
  conv_lhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.add_sub_cancel, ← IsPoincareDualitySpace.bettiNumber_eq_sub K n M hkn,
    ← Int.coe_negOnePow_natCast, Nat.cast_sub hkn, Int.negOnePow_sub, Units.val_mul,
    Int.coe_negOnePow_natCast, Int.coe_negOnePow_natCast, mul_assoc]

/-- **Odd-dimensional Euler characteristic vanishing** $\chi_n(M; K) = 0$ when $n$ is odd on any
$K$-oriented Poincaré duality space $M$ of formal dimension $n$. -/
theorem IsPoincareDualitySpace.truncatedEulerChar_eq_zero_of_odd [IsPoincareDualitySpace K n M]
    (hn : Odd n) :
    truncatedEulerChar K n M = 0 := by
  have h := IsPoincareDualitySpace.truncatedEulerChar_eq_neg_one_pow_mul K n M
  rw [hn.neg_one_pow] at h
  omega

/-- **Odd-dimensional topological Euler characteristic vanishing** $\chi(M) = 0$ on any
odd-dimensional $K$-oriented Poincaré duality space $M$ of finite CW type. -/
theorem IsPoincareDualitySpace.eulerChar_eq_zero_of_odd [TauCeti.FiniteCWType M]
    [IsPoincareDualitySpace K n M] (hn : Odd n) :
    TauCeti.eulerChar M = 0 := by
  rw [IsPoincareDualitySpace.eulerChar_eq_truncatedEulerChar K n M,
    IsPoincareDualitySpace.truncatedEulerChar_eq_zero_of_odd K n M hn]

end Field

section EvenAndSignatureParity

variable (K : Type w) [Field K]

/-- **Even-dimensional middle-degree decomposition** of the truncated Euler characteristic on a
$K$-oriented Poincaré duality space $M$ of formal dimension $2m$:
$\chi_{2m}(M; K) = (-1)^m b_m(M; K) + 2 \sum_{k = 0}^{m - 1} (-1)^k b_k(M; K)$. -/
theorem IsPoincareDualitySpace.truncatedEulerChar_two_mul (m : ℕ) (M : Type w)
    [TopologicalSpace M] [IsPoincareDualitySpace K (2 * m) M] :
    truncatedEulerChar K (2 * m) M =
      (-1 : ℤ) ^ m * (TauCeti.bettiNumber K M m : ℤ) +
        2 * ∑ k ∈ Finset.range m, (-1 : ℤ) ^ k * (TauCeti.bettiNumber K M k : ℤ) := by
  rw [truncatedEulerChar_def]
  have hsplit : 2 * m + 1 = (m + 1) + m := by omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_succ]
  have hupper : (∑ x ∈ Finset.range m,
      (-1 : ℤ) ^ (m + 1 + x) * (TauCeti.bettiNumber K M (m + 1 + x) : ℤ)) =
      ∑ k ∈ Finset.range m, (-1 : ℤ) ^ k * (TauCeti.bettiNumber K M k : ℤ) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m := Finset.mem_range.mp hk
    have hidx : m + 1 + (m - 1 - k) = 2 * m - k := by omega
    rw [hidx, ← IsPoincareDualitySpace.bettiNumber_eq_sub K (2 * m) M (by omega),
      ← Int.coe_negOnePow_natCast, Nat.cast_sub (by omega), Int.negOnePow_sub, Units.val_mul,
      Int.coe_negOnePow_natCast, Int.coe_negOnePow_natCast, (even_two_mul m).neg_one_pow, one_mul]
  rw [hupper]
  ring

/-- **Modulo-two congruence in even formal dimension**: on a $K$-oriented Poincaré duality space $M$
of formal dimension $2m$, $\chi_{2m}(M; K) \equiv b_m(M; K) \pmod 2$. -/
theorem IsPoincareDualitySpace.truncatedEulerChar_two_mul_emod_two (m : ℕ) (M : Type w)
    [TopologicalSpace M] [IsPoincareDualitySpace K (2 * m) M] :
    truncatedEulerChar K (2 * m) M % 2 = (TauCeti.bettiNumber K M m : ℤ) % 2 := by
  rw [IsPoincareDualitySpace.truncatedEulerChar_two_mul K m M]
  rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_one_pow]
    omega
  · rw [hm.neg_one_pow]
    omega

/-- **Signature parity in formal dimensions $4r$**: if $M$ is a $K$-oriented Poincaré duality space
of formal dimension $4r$ and $p_+ + p_- = b_{2r}(M; K)$, then the signature $\sigma = p_+ - p_-$
satisfies $\sigma \equiv \chi_{4r}(M; K) \pmod 2$. -/
theorem IsPoincareDualitySpace.signature_emod_two_eq_truncatedEulerChar (r : ℕ) (M : Type w)
    [TopologicalSpace M] [h : IsPoincareDualitySpace K (4 * r) M] {pPos pNeg : ℕ}
    (hp : pPos + pNeg = TauCeti.bettiNumber K M (2 * r)) :
    ((pPos : ℤ) - (pNeg : ℤ)) % 2 = truncatedEulerChar K (4 * r) M % 2 := by
  have h4 : 4 * r = 2 * (2 * r) := by omega
  have h' : IsPoincareDualitySpace K (2 * (2 * r)) M := h4 ▸ h
  rw [h4, IsPoincareDualitySpace.truncatedEulerChar_two_mul_emod_two K (2 * r) M, ← hp]
  omega

/-- **Topological Euler characteristic signature parity in formal dimensions $4r$**: on a
$K$-oriented Poincaré duality space $M$ of formal dimension $4r$ having finite CW type, any split
$p_+ + p_- = b_{2r}(M; K)$ satisfies $p_+ - p_- \equiv \chi(M) \pmod 2$. -/
theorem IsPoincareDualitySpace.signature_emod_two_eq_eulerChar (r : ℕ) (M : Type w)
    [TopologicalSpace M] [TauCeti.FiniteCWType M] [IsPoincareDualitySpace K (4 * r) M]
    {pPos pNeg : ℕ} (hp : pPos + pNeg = TauCeti.bettiNumber K M (2 * r)) :
    ((pPos : ℤ) - (pNeg : ℤ)) % 2 = TauCeti.eulerChar M % 2 := by
  rw [IsPoincareDualitySpace.eulerChar_eq_truncatedEulerChar K (4 * r) M]
  exact IsPoincareDualitySpace.signature_emod_two_eq_truncatedEulerChar K r M hp

end EvenAndSignatureParity

end TopologicalSpace

/-! ### Closed sphere witnesses across all dimensions and non-compact / wrong-dimension failures -/

namespace TopCat

/-- Every Euclidean sphere `TopCat.sphere d` is a compact topological space. -/
instance instCompactSpaceSphere (d : ℕ) : CompactSpace (TopCat.sphere.{w} d) :=
  inferInstanceAs (CompactSpace (TopCat.diskBoundary.{w} (d + 1)))

/-- Every Euclidean sphere `TopCat.sphere d` has at least two distinct points (antipodal poles). -/
instance instNontrivialSphere (d : ℕ) : Nontrivial (TopCat.sphere.{w} d) := by
  let p : Metric.sphere (0 : EuclideanSpace ℝ (ULift.{w} (Fin (d + 1)))) 1 :=
    ⟨EuclideanSpace.single (ULift.up 0) 1, by simp⟩
  have hne : p ≠ -p := by
    intro h
    have h0 := congrArg (fun z : Metric.sphere (0 : EuclideanSpace ℝ (ULift.{w} (Fin (d + 1)))) 1 ↦
      (z : EuclideanSpace ℝ (ULift.{w} (Fin (d + 1)))) (ULift.up 0)) h
    simp [p] at h0
    linarith
  exact (TauCeti.diskBoundaryHomeomorph (d + 1)).toEquiv.nontrivial_congr.mpr ⟨⟨p, -p, hne⟩⟩

/-- Every Euclidean sphere `TopCat.sphere d` has finite CW type. -/
instance instFiniteCWTypeSphere (d : ℕ) : TauCeti.FiniteCWType (TopCat.sphere.{w} d) := by
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (ULift.{w} (Fin (d + 1)))) := inferInstance
  exact (TauCeti.diskBoundaryHomeomorph (d + 1)).finiteCWType

end TopCat

namespace TopologicalSpace

/-- Evaluating the class of the constant unit $0$-cocycle via `TopCat.singularKronecker` agrees
with the degree-zero singular augmentation `singularHomology₀ε`. -/
private lemma singularKronecker_constSingularCocycle_one (X : TopCat.{w}) (R : Type w)
    [CommRing R] :
    X.singularKronecker R 0
      ((X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ 0
        (X.constSingularCocycle R (𝟙 (ModuleCat.of R R)))) =
      X.singularHomology₀ε (ModuleCat.of R R) := by
  refine TauCeti.singularHomology₀_hom_ext (ModuleCat.of R R) fun x ↦ ?_
  rw [TauCeti.singularHomology₀Section_singularHomology₀ε]
  let σ := TopCat.toSSetObj₀Equiv.symm x
  have hsec := TauCeti.singularHomology₀Section_def (ModuleCat.of R R) x
  have hι := SSet.ιHomology₀_def (ModuleCat.of R R) σ
  have hk := X.singularKronecker_homologyπ R 0 (X.constSingularCocycle R (𝟙 (ModuleCat.of R R)))
  have h1 := ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R)).liftCycles_i
    ((TopCat.toSSet.obj X).ιChainComplex σ) 0 (by simp) (by simp)
  have h2 := X.iCycles_constSingularCocycle R (𝟙 (ModuleCat.of R R))
  have h3 := SSet.ιChainComplex_constCochain (TopCat.toSSet.obj X) (𝟙 (ModuleCat.of R R)) σ
  exact (congrArg (· ≫ _) (hsec.trans hι)).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) hk).trans <|
    (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) h1).trans <|
    (congrArg (_ ≫ ·) h2).trans h3

/-- On a path-connected space $X$, capping with a homology class $\mu \in H_n(X; R)$ in degree zero
($0 + n = n$) is bijective whenever $r \mapsto r \cdot \mu$ is an $R$-linear equivalence
$R \simeq_R H_n(X; R)$. -/
private lemma bijective_singularCapWith_zero_of_pathConnected (X : TopCat.{w})
    [PathConnectedSpace X] (R : Type w) [CommRing R] {n : ℕ} (hpq : 0 + n = n)
    (μ : ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (eHm : R ≃ₗ[R] ((singularHomologyFunctor (ModuleCat.{w} R) n).obj (ModuleCat.of R R)).obj X)
    (hm1 : eHm 1 = μ) :
    Function.Bijective (X.singularCapWith R 0 n n hpq μ) := by
  let x₀ : X := Classical.arbitrary X
  let sIso₀ : ModuleCat.of R R ≅
      ((singularHomologyFunctor (ModuleCat.{w} R) 0).obj (ModuleCat.of R R)).obj X :=
    { hom := TauCeti.singularHomology₀Section (ModuleCat.of R R) x₀
      inv := X.singularHomology₀ε (ModuleCat.of R R)
      hom_inv_id := TauCeti.singularHomology₀Section_singularHomology₀ε _ x₀
      inv_hom_id := TauCeti.singularHomology₀ε_singularHomology₀Section _ x₀ }
  let eH0 : X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) 0 ≃ₗ[R] R :=
    (LinearEquiv.ofBijective (X.singularKronecker R 0) (X.singularKronecker_bijective_zero R)).trans
      ((Linear.homCongr R sIso₀.symm (Iso.refl (ModuleCat.of R R))).trans
        (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf R R R)))
  suffices h_eq : ⇑(X.singularCapWith R 0 n n hpq μ) = ⇑eHm ∘ ⇑eH0 by
    rw [h_eq]
    exact eHm.bijective.comp eH0.bijective
  funext α
  let one₀ := (X.singularCochainComplex (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ 0
    (X.constSingularCocycle R (𝟙 (ModuleCat.of R R)))
  have he1 : eH0 one₀ = 1 := by
    simp only [eH0, one₀, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
      Linear.homCongr_apply, Iso.symm_inv, Iso.refl_hom, Category.comp_id, sIso₀,
      singularKronecker_constSingularCocycle_one,
      TauCeti.singularHomology₀Section_singularHomology₀ε]
    rfl
  have hα : α = (eH0 α) • one₀ := eH0.injective (by rw [map_smul, he1, smul_eq_mul, mul_one])
  conv_lhs => rw [hα]
  rw [map_smul, TopCat.singularCapWith_constSingularCocycle_one]
  rw [Function.comp_apply, ← hm1, ← map_smul, smul_eq_mul, mul_one]

/-- **One-point $0$-dimensional Poincaré duality**: over every commutative ring $R$, the one-point
space `PUnit` is an $R$-oriented Poincaré duality space of formal dimension $0$. -/
instance isPoincareDualitySpace_punit (R : Type w) [CommRing R] :
    IsPoincareDualitySpace R 0 PUnit.{w + 1} where
  exists_fundamentalClass := by
    let x₀ : TopCat.of PUnit.{w + 1} := PUnit.unit
    let sIso : ModuleCat.of R R ≅
        ((singularHomologyFunctor (ModuleCat.{w} R) 0).obj (ModuleCat.of R R)).obj
          (TopCat.of PUnit.{w + 1}) :=
      { hom := TauCeti.singularHomology₀Section (ModuleCat.of R R) x₀
        inv := (TopCat.of PUnit.{w + 1}).singularHomology₀ε (ModuleCat.of R R)
        hom_inv_id := TauCeti.singularHomology₀Section_singularHomology₀ε _ x₀
        inv_hom_id := TauCeti.singularHomology₀ε_singularHomology₀Section _ x₀ }
    refine ⟨sIso.toLinearEquiv 1, ?_, ?_⟩
    · intro p q hpq
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      exact bijective_singularCapWith_zero_of_pathConnected (TopCat.of PUnit.{w + 1}) R hpq
        (sIso.toLinearEquiv 1) sIso.toLinearEquiv rfl
    · intro k hk
      exact ⟨TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace
          (ModuleCat.of R R) (TopCat.of PUnit.{w + 1}) (by omega),
        TauCeti.isZero_singularCohomology_point
          (ModuleCat.of R R) R (ModuleCat.of R R) (TopCat.of PUnit.{w + 1}) (by omega)⟩

/-- **Closed positive-dimensional sphere Poincaré duality**: over every commutative ring $R$ and
every $m \in \mathbb{N}$, the sphere `TopCat.sphere (m + 1)` is an $R$-oriented Poincaré duality
space of formal dimension $m + 1$. -/
instance isPoincareDualitySpace_sphere_succ (R : Type w) [CommRing R] (m : ℕ) :
    IsPoincareDualitySpace R (m + 1) (TopCat.sphere.{w} (m + 1)) where
  exists_fundamentalClass := by
    refine ⟨TauCeti.singularHomologyTopCatSphereGenerator R m, ?_, ?_⟩
    · intro p q hpq
      by_cases hp0 : p = 0
      · subst hp0
        obtain rfl : q = m + 1 := by omega
        let eHm : R ≃ₗ[R]
            ((singularHomologyFunctor (ModuleCat.{w} R) (m + 1)).obj (ModuleCat.of R R)).obj
              (TopCat.sphere.{w} (m + 1)) :=
          (((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of R R) m).app
              (TopCat.sphere.{w} (m + 1))).symm ≪≫
            TauCeti.reducedSingularHomologyTopCatSphereIso
              (ModuleCat.of R R) (m + 1)).symm.toLinearEquiv
        exact bijective_singularCapWith_zero_of_pathConnected (TopCat.sphere.{w} (m + 1)) R hpq
          (TauCeti.singularHomologyTopCatSphereGenerator R m) eHm (by
            rw [TauCeti.singularHomologyTopCatSphereGenerator_def,
              ← TauCeti.reducedSingularHomologySuccIso_hom]
            rfl)
      · by_cases hq0 : q = 0
        · subst hq0
          obtain rfl : p = m + 1 := by omega
          let x₀ : TopCat.sphere.{w} (m + 1) := Classical.arbitrary _
          let sIso₀ : ModuleCat.of R R ≅
              ((singularHomologyFunctor (ModuleCat.{w} R) 0).obj (ModuleCat.of R R)).obj
                (TopCat.sphere.{w} (m + 1)) :=
            { hom := TauCeti.singularHomology₀Section (ModuleCat.of R R) x₀
              inv := (TopCat.sphere.{w} (m + 1)).singularHomology₀ε (ModuleCat.of R R)
              hom_inv_id := TauCeti.singularHomology₀Section_singularHomology₀ε _ x₀
              inv_hom_id := TauCeti.singularHomology₀ε_singularHomology₀Section _ x₀ }
          let eTop := TauCeti.singularCohomologyTopCatSphereEquiv R (ModuleCat.of R R) m
          suffices h_post : ∀ α, sIso₀.symm.toLinearEquiv
              ((TopCat.sphere.{w} (m + 1)).singularCapWith R (m + 1) 0 (m + 1) hpq
                (TauCeti.singularHomologyTopCatSphereGenerator R m) α) = eTop α by
            have h_eq : ⇑((TopCat.sphere.{w} (m + 1)).singularCapWith R (m + 1) 0 (m + 1) hpq
                (TauCeti.singularHomologyTopCatSphereGenerator R m)) =
                ⇑sIso₀.toLinearEquiv ∘ ⇑eTop := by
              funext α
              apply sIso₀.symm.toLinearEquiv.injective
              rw [h_post α, Function.comp_apply]
              exact (sIso₀.hom_inv_id_apply (eTop α)).symm
            rw [h_eq]
            exact sIso₀.toLinearEquiv.bijective.comp eTop.bijective
          intro α
          change ((TopCat.sphere.{w} (m + 1)).singularHomology₀ε (ModuleCat.of R R))
            ((TopCat.sphere.{w} (m + 1)).singularCapWith R (m + 1) 0 (m + 1) hpq
              (TauCeti.singularHomologyTopCatSphereGenerator R m) α) = eTop α
          let one₀ := ((TopCat.sphere.{w} (m + 1)).singularCochainComplex
            (ModuleCat.of R R) R (ModuleCat.of R R)).homologyπ 0
            ((TopCat.sphere.{w} (m + 1)).constSingularCocycle R (𝟙 (ModuleCat.of R R)))
          rw [← singularKronecker_constSingularCocycle_one,
            TopCat.singularKronecker_singularCapWith]
          have hcup : (TopCat.sphere.{w} (m + 1)).singularCup R
              (λ_ (ModuleCat.of R R)).inv (λ_ (ModuleCat.of R R)).hom
              (m + 1) 0 (m + 1) hpq α one₀ = α := by
            have hu : (λ_ (𝟙_ (ModuleCat.{w} R))).inv = (ρ_ (𝟙_ (ModuleCat.{w} R))).inv :=
              unitors_inv_equal
            have hμ : (λ_ (𝟙_ (ModuleCat.{w} R))).hom = (ρ_ (𝟙_ (ModuleCat.{w} R))).hom :=
              unitors_equal
            exact (TopCat.sphere.{w} (m + 1)).singularCup_constSingularCocycle_right R
              (R := 𝟙_ (ModuleCat.{w} R)) (S := 𝟙_ (ModuleCat.{w} R))
              (M := 𝟙_ (ModuleCat.{w} R)) (N := 𝟙_ (ModuleCat.{w} R))
              (u := (λ_ (𝟙_ (ModuleCat.{w} R))).inv) (μ := (λ_ (𝟙_ (ModuleCat.{w} R))).hom)
              (e := 𝟙 (𝟙_ (ModuleCat.{w} R))) (η := 𝟙 (𝟙_ (ModuleCat.{w} R)))
              (by rw [hu]) (by rw [hμ, whiskerLeft_id, Category.id_comp]) hpq α
          rw [hcup, TauCeti.singularCohomologyTopCatSphereEquiv_apply]
        · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
          obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
          have hzp := TauCeti.isZero_singularCohomology_topCatSphere_of_ne
            R (ModuleCat.of R R) (m + 1) p' (by omega)
          have hzq := TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne
            (n := m + 1) (q := q') (ModuleCat.of R R) (by omega)
          have : Subsingleton ((TopCat.sphere.{w} (m + 1)).singularCohomology
              (ModuleCat.of R R) R (ModuleCat.of R R) (p' + 1)) :=
            ModuleCat.subsingleton_of_isZero hzp
          have : Subsingleton (((singularHomologyFunctor (ModuleCat.{w} R) (q' + 1)).obj
              (ModuleCat.of R R)).obj (TopCat.sphere.{w} (m + 1))) :=
            ModuleCat.subsingleton_of_isZero hzq
          exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    · intro k hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact ⟨TauCeti.isZero_singularHomologyFunctor_topCatSphere_of_ne
          (n := m + 1) (q := k') (ModuleCat.of R R) (by omega),
        TauCeti.isZero_singularCohomology_topCatSphere_of_ne
          R (ModuleCat.of R R) (m + 1) k' (by omega)⟩

/-- Every odd-dimensional sphere $S^{2m + 1}$ has topological Euler characteristic zero, witnessed
directly by Poincaré duality over $\mathbb{Q}$. -/
theorem eulerChar_sphere_odd_eq_zero (m : ℕ) :
    TauCeti.eulerChar (TopCat.sphere.{w} (2 * m + 1)) = 0 :=
  IsPoincareDualitySpace.eulerChar_eq_zero_of_odd (ULift.{w} ℚ) (2 * m + 1)
    (TopCat.sphere.{w} (2 * m + 1)) ⟨m, rfl⟩

/-- The real line $\mathbb{R}$ is not a compact topological space. -/
theorem not_compactSpace_real : ¬ CompactSpace ℝ := by
  intro h
  obtain ⟨r, hr⟩ := isCompact_univ.isBounded.subset_closedBall (0 : ℝ)
  have hmem : |r| + 1 ∈ Metric.closedBall (0 : ℝ) r := hr (Set.mem_univ _)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at hmem
  linarith [le_abs_self r]

/-- **Non-compact manifold failure**: over every field $K$, the non-compact $1$-manifold
$\mathbb{R}$ is not a $1$-dimensional $K$-oriented Poincaré duality space, because
$b_0(\mathbb{R}; K) = 1 \neq 0 = b_1(\mathbb{R}; K)$. -/
theorem not_isPoincareDualitySpace_one_real (K : Type) [Field K] :
    ¬ IsPoincareDualitySpace K 1 ℝ := by
  intro h
  have hsym := IsPoincareDualitySpace.bettiNumber_eq_of_add_eq K 1 ℝ (Nat.zero_add 1)
  have hb0 : TauCeti.bettiNumber K ℝ 0 = 1 := by
    rw [TauCeti.bettiNumber_def,
      ModuleCat.finrank_singularHomology_of_contractibleSpace (ModuleCat.of K K) (TopCat.of ℝ) 0]
    simp
  have hb1 : TauCeti.bettiNumber K ℝ 1 = 0 := by
    rw [TauCeti.bettiNumber_def,
      ModuleCat.finrank_singularHomology_of_contractibleSpace (ModuleCat.of K K) (TopCat.of ℝ) 1]
    simp
  omega

/-- **Compact wrong-dimension failure**: over every field $K$, the compact nontrivial circle
`TopCat.sphere 1` (which satisfies $1$-dimensional Poincaré duality) is not a $2$-dimensional
$K$-oriented Poincaré duality space, because $b_0(S^1; K) = 1 \neq 0 = b_2(S^1; K)$. -/
theorem not_isPoincareDualitySpace_two_sphere_one (K : Type w) [Field K] :
    ¬ IsPoincareDualitySpace K 2 (TopCat.sphere.{w} 1) := by
  intro h
  have hsym := IsPoincareDualitySpace.bettiNumber_eq_of_add_eq K 2 (TopCat.sphere.{w} 1)
    (Nat.zero_add 2)
  have hb0 : TauCeti.bettiNumber K (TopCat.sphere.{w} 1) 0 = 1 := by
    rw [TauCeti.bettiNumber_def]
    exact (ModuleCat.finrank_singularHomology_sphere (ModuleCat.of K K) 1 0).trans (by simp)
  have hb2 : TauCeti.bettiNumber K (TopCat.sphere.{w} 1) 2 = 0 := by
    rw [TauCeti.bettiNumber_def]
    exact (ModuleCat.finrank_singularHomology_sphere (ModuleCat.of K K) 1 2).trans (by simp)
  omega

end TopologicalSpace

end
