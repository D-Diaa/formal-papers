/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
public import PaperLib.AlgebraicGeometry.Curves.PlaneBezout

import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.LinearSubst
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Principal Divisors, Weil Class Groups, and Plane Bézout Intersection Cycles

This module bridges the abstract theory of principal Weil divisors and divisor class groups
attached to an `OrderSystem` with projective plane Bézout intersection theory for pairs of
relatively prime homogeneous ternary polynomials over a field `K`. All proofs rely exclusively
on standard Lean axioms.

## Main definitions and results

* `AlgebraicGeometry.WeilToricInterop.weilClassGroupOfOrderSystem`, `weilClassGroupProj`,
  `weilClassGroupLift`, and functorial `OrderSystemHom.mapClassGroup`.
* `AlgebraicGeometry.WeilToricInterop.degreeHom_factorsThrough_weilClassGroup`,
  `weightedDegreeClassHom`, `unweightedDegreeClassHom`, and exactness/surjectivity theorems.
* `AlgebraicGeometry.WeilToricInterop.planeBezout_intersectionWeilDivisor` with effectivity,
  support, finite-sum expansion, symmetry, scalar/sign invariance, factor additivity, and
  `GL_3(K)` covariance via `WeilDivisor.pushforward` and `pullback`.
* `AlgebraicGeometry.WeilToricInterop.planeBezout_intersectionWeilDivisor_degree` over
  `[IsAlgClosed K]`, class-group degree evaluation, non-vanishing, and degree-zero differences.
* Concrete witnesses: `twoPointOrderSystem` (`Cl ≃+ ℤ`, involutive `OrderSystemHom`) and
  transverse lines, tangent conic-line, and reducible curve pairs over `AlgebraicClosure ℚ`.
-/

public section

namespace AlgebraicGeometry.WeilToricInterop

open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.WeilDivisor

/-! ### 1. Weil class group of an order system and functoriality -/

section ClassGroup

variable {X Y Z G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- The Weil divisor class group of an `OrderSystem X G`, defined canonically as the quotient
`WeilDivisor X ⧸ S.principalSubgroup` (`S.ClassGroup`). -/
abbrev weilClassGroupOfOrderSystem (S : OrderSystem X G) : Type _ :=
  S.ClassGroup

/-- The canonical quotient homomorphism `WeilDivisor X →+ Cl(S)` sending a Weil divisor to its
linear equivalence class. -/
noncomputable def weilClassGroupProj (S : OrderSystem X G) :
    WeilDivisor X →+ weilClassGroupOfOrderSystem S :=
  S.divisorClass

/-- Evaluation of `weilClassGroupProj` on a Weil divisor. -/
theorem weilClassGroupProj_apply (S : OrderSystem X G) (D : WeilDivisor X) :
    weilClassGroupProj S D = S.divisorClass D := by rfl

/-- The canonical projection onto the Weil class group is surjective. -/
theorem weilClassGroupProj_surjective (S : OrderSystem X G) :
    Function.Surjective (weilClassGroupProj S) := S.divisorClass_surjective

/-- Every principal divisor maps to zero in the Weil class group. -/
@[simp]
theorem weilClassGroupProj_principalDivisor (S : OrderSystem X G) (g : G) :
    weilClassGroupProj S (S.principalDivisor g) = 0 := S.divisorClass_principalDivisor g

/-- Two Weil divisors have equal classes in `Cl(S)` if and only if they are linearly equivalent. -/
theorem weilClassGroupProj_eq_iff (S : OrderSystem X G) {D E : WeilDivisor X} :
    weilClassGroupProj S D = weilClassGroupProj S E ↔ S.LinearlyEquivalent D E :=
  S.divisorClass_eq_iff

/-- A Weil divisor has zero class in `Cl(S)` if and only if it is principal. -/
theorem weilClassGroupProj_eq_zero_iff (S : OrderSystem X G) {D : WeilDivisor X} :
    weilClassGroupProj S D = 0 ↔ D ∈ S.principalSubgroup := S.divisorClass_eq_zero_iff

/-- The kernel of the Weil class group projection is the subgroup of principal divisors. -/
theorem ker_weilClassGroupProj (S : OrderSystem X G) :
    (weilClassGroupProj S).ker = S.principalSubgroup := by
  ext D; rw [AddMonoidHom.mem_ker, weilClassGroupProj_eq_zero_iff]

/-- Extensionality for additive homomorphisms out of the Weil class group. -/
theorem weilClassGroup_hom_ext (S : OrderSystem X G)
    {ψ₁ ψ₂ : weilClassGroupOfOrderSystem S →+ H}
    (h : ∀ D : WeilDivisor X, ψ₁ (weilClassGroupProj S D) = ψ₂ (weilClassGroupProj S D)) :
    ψ₁ = ψ₂ := by
  apply AddMonoidHom.ext; intro c
  obtain ⟨D, rfl⟩ := weilClassGroupProj_surjective S c
  exact h D

/-- Universal lifting of an additive homomorphism `φ : WeilDivisor X →+ H` vanishing on all
principal divisors to the Weil class group `Cl(S) →+ H`. -/
noncomputable def weilClassGroupLift (S : OrderSystem X G) (φ : WeilDivisor X →+ H)
    (hφ : ∀ g : G, φ (S.principalDivisor g) = 0) :
    weilClassGroupOfOrderSystem S →+ H :=
  OrderSystem.ClassGroup.lift S φ hφ

/-- Evaluating the lifted homomorphism on a divisor class recovers the original homomorphism. -/
@[simp]
theorem weilClassGroupLift_proj (S : OrderSystem X G) (φ : WeilDivisor X →+ H)
    (hφ : ∀ g : G, φ (S.principalDivisor g) = 0) (D : WeilDivisor X) :
    weilClassGroupLift S φ hφ (weilClassGroupProj S D) = φ D :=
  OrderSystem.ClassGroup.lift_divisorClass S φ hφ D

/-- The composition of `weilClassGroupLift S φ hφ` with `weilClassGroupProj S` equals `φ`. -/
theorem weilClassGroupLift_comp_proj (S : OrderSystem X G) (φ : WeilDivisor X →+ H)
    (hφ : ∀ g : G, φ (S.principalDivisor g) = 0) :
    (weilClassGroupLift S φ hφ).comp (weilClassGroupProj S) = φ := by
  apply AddMonoidHom.ext; intro D; exact weilClassGroupLift_proj S φ hφ D

/-- Uniqueness of the factorization through the Weil class group. -/
theorem weilClassGroupLift_unique (S : OrderSystem X G) (φ : WeilDivisor X →+ H)
    (hφ : ∀ g : G, φ (S.principalDivisor g) = 0)
    {ψ : weilClassGroupOfOrderSystem S →+ H}
    (hψ : ψ.comp (weilClassGroupProj S) = φ) :
    ψ = weilClassGroupLift S φ hφ := by
  refine weilClassGroup_hom_ext S fun D ↦ ?_
  rw [weilClassGroupLift_proj]
  exact congrArg (fun f ↦ f D) hψ

/-- A morphism between order systems `S₁ : OrderSystem X₁ G₁` and `S₂ : OrderSystem X₂ G₂`
consists of a point map `toPoint : X₁ → X₂` and a group homomorphism `toGroup : G₁ →+ G₂` such
that Weil divisor pushforward carries principal divisors of `S₁` to principal divisors of `S₂`. -/
structure OrderSystemHom {X₁ X₂ G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (S₁ : OrderSystem X₁ G₁) (S₂ : OrderSystem X₂ G₂) where
  /-- The underlying map of point sets. -/
  toPoint : X₁ → X₂
  /-- The accompanying homomorphism of function groups. -/
  toGroup : G₁ →+ G₂
  /-- Compatibility of divisor pushforward with principal divisors. -/
  map_principalDivisor : ∀ g : G₁,
    pushforward toPoint (S₁.principalDivisor g) = S₂.principalDivisor (toGroup g)

namespace OrderSystemHom

variable {X₁ X₂ X₃ G₁ G₂ G₃ : Type*}
  [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup G₃]
  {S₁ : OrderSystem X₁ G₁} {S₂ : OrderSystem X₂ G₂} {S₃ : OrderSystem X₃ G₃}

/-- Extensionality for morphisms of order systems. -/
@[ext]
theorem ext {f g : OrderSystemHom S₁ S₂} (hp : f.toPoint = g.toPoint)
    (hg : f.toGroup = g.toGroup) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact ⟨hp, hg⟩

/-- The identity morphism on an order system. -/
def id (S : OrderSystem X₁ G₁) : OrderSystemHom S S where
  toPoint := _root_.id
  toGroup := AddMonoidHom.id G₁
  map_principalDivisor g := by
    simp only [pushforward_id, AddMonoidHom.id_apply]

/-- Composition of morphisms of order systems. -/
def comp (g : OrderSystemHom S₂ S₃) (f : OrderSystemHom S₁ S₂) : OrderSystemHom S₁ S₃ where
  toPoint := g.toPoint ∘ f.toPoint
  toGroup := g.toGroup.comp f.toGroup
  map_principalDivisor a := by
    rw [pushforward_comp, AddMonoidHom.comp_apply, f.map_principalDivisor,
      g.map_principalDivisor, AddMonoidHom.comp_apply]

/-- A morphism of order systems preserves linear equivalence under Weil divisor pushforward. -/
theorem map_linearlyEquivalent (f : OrderSystemHom S₁ S₂) {D E : WeilDivisor X₁}
    (hDE : S₁.LinearlyEquivalent D E) :
    S₂.LinearlyEquivalent (pushforward f.toPoint D) (pushforward f.toPoint E) := by
  rw [OrderSystem.linearlyEquivalent_iff_exists_principalDivisor] at hDE ⊢
  obtain ⟨g, hg⟩ := hDE
  exact ⟨f.toGroup g, by rw [← f.map_principalDivisor g, hg, map_sub]⟩

/-- Functorial pushforward homomorphism on Weil divisor class groups induced by a morphism of
order systems. -/
noncomputable def mapClassGroup (f : OrderSystemHom S₁ S₂) :
    weilClassGroupOfOrderSystem S₁ →+ weilClassGroupOfOrderSystem S₂ :=
  weilClassGroupLift S₁ ((weilClassGroupProj S₂).comp (pushforward f.toPoint)) fun g ↦ by
    rw [AddMonoidHom.comp_apply, f.map_principalDivisor, weilClassGroupProj_principalDivisor]

/-- Evaluating the induced class-group map on a divisor class pushes the representative forward. -/
@[simp]
theorem mapClassGroup_proj (f : OrderSystemHom S₁ S₂) (D : WeilDivisor X₁) :
    f.mapClassGroup (weilClassGroupProj S₁ D) = weilClassGroupProj S₂ (pushforward f.toPoint D) :=
  weilClassGroupLift_proj S₁ _ _ D

/-- The identity morphism induces the identity homomorphism on the Weil class group. -/
@[simp]
theorem mapClassGroup_id (S : OrderSystem X₁ G₁) :
    (id S).mapClassGroup = AddMonoidHom.id (weilClassGroupOfOrderSystem S) := by
  refine weilClassGroup_hom_ext S fun D ↦ ?_
  rw [mapClassGroup_proj, AddMonoidHom.id_apply]
  change weilClassGroupProj S (pushforward (_root_.id : X₁ → X₁) D) = _
  rw [pushforward_id, AddMonoidHom.id_apply]

/-- Functoriality of `mapClassGroup` with respect to composition of order-system morphisms. -/
theorem mapClassGroup_comp (g : OrderSystemHom S₂ S₃) (f : OrderSystemHom S₁ S₂) :
    (g.comp f).mapClassGroup = g.mapClassGroup.comp f.mapClassGroup := by
  refine weilClassGroup_hom_ext S₁ fun D ↦ ?_
  rw [mapClassGroup_proj, AddMonoidHom.comp_apply, mapClassGroup_proj, mapClassGroup_proj]
  change weilClassGroupProj S₃ (pushforward (g.toPoint ∘ f.toPoint) D) = _
  rw [pushforward_comp, AddMonoidHom.comp_apply]

end OrderSystemHom

end ClassGroup

/-! ### 2. Factorization of degree homomorphisms through the Weil class group -/

section DegreeFactorization

variable {X G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- **Universal factorization of degree-like homomorphisms**: any additive homomorphism
`φ : WeilDivisor X →+ H` that vanishes on all principal divisors of `S` factors uniquely through
the Weil class group `Cl(S) = weilClassGroupOfOrderSystem S`. -/
theorem degreeHom_factorsThrough_weilClassGroup (S : OrderSystem X G) (φ : WeilDivisor X →+ H)
    (hφ : ∀ g : G, φ (S.principalDivisor g) = 0) :
    ∃! ψ : weilClassGroupOfOrderSystem S →+ H, ψ.comp (weilClassGroupProj S) = φ :=
  ⟨weilClassGroupLift S φ hφ, weilClassGroupLift_comp_proj S φ hφ,
    fun _ hψ ↦ weilClassGroupLift_unique S φ hφ hψ⟩

/-- The canonical descended weighted degree homomorphism `Cl(S) →+ ℤ` when every principal
divisor has weighted degree zero for the weight `w : X → ℤ`. -/
noncomputable def weightedDegreeClassHom (S : OrderSystem X G) (w : X → ℤ)
    (hw : S.IsWeightedDegreeZero w) : weilClassGroupOfOrderSystem S →+ ℤ :=
  S.weightedDegreeClass w hw

/-- Evaluation of `weightedDegreeClassHom` on a divisor class recovers the weighted degree. -/
@[simp]
theorem weightedDegreeClassHom_proj (S : OrderSystem X G) (w : X → ℤ)
    (hw : S.IsWeightedDegreeZero w) (D : WeilDivisor X) :
    weightedDegreeClassHom S w hw (weilClassGroupProj S D) = weightedDegree w D :=
  S.weightedDegreeClass_divisorClass w hw D

/-- The weighted degree homomorphism factors uniquely through `weilClassGroupOfOrderSystem S`
whenever principal divisors have weighted degree zero. -/
theorem weightedDegree_factorsThrough_weilClassGroup (S : OrderSystem X G) (w : X → ℤ)
    (hw : S.IsWeightedDegreeZero w) :
    ∃! ψ : weilClassGroupOfOrderSystem S →+ ℤ,
      ψ.comp (weilClassGroupProj S) = weightedDegree w :=
  degreeHom_factorsThrough_weilClassGroup S (weightedDegree w) hw

/-- The kernel of the descended weighted degree homomorphism is `S.picZero w hw`. -/
theorem ker_weightedDegreeClassHom (S : OrderSystem X G) (w : X → ℤ)
    (hw : S.IsWeightedDegreeZero w) :
    (weightedDegreeClassHom S w hw).ker = S.picZero w hw := by
  rfl

/-- Linearly equivalent divisors have the same weighted degree when principal divisors have
weighted degree zero. -/
theorem weightedDegree_invariant_of_linearlyEquivalent (S : OrderSystem X G) (w : X → ℤ)
    (hw : S.IsWeightedDegreeZero w) {D E : WeilDivisor X} (hDE : S.LinearlyEquivalent D E) :
    weightedDegree w D = weightedDegree w E :=
  S.weightedDegree_eq_of_linearlyEquivalent w hw hDE

/-- The canonical descended unweighted degree homomorphism `Cl(S) →+ ℤ` when every principal
divisor has unweighted degree zero. -/
noncomputable def unweightedDegreeClassHom (S : OrderSystem X G) (h : S.IsUnweightedDegreeZero) :
    weilClassGroupOfOrderSystem S →+ ℤ :=
  S.unweightedDegreeClass h

/-- Evaluation of `unweightedDegreeClassHom` on a divisor class recovers `WeilDivisor.degree`. -/
@[simp]
theorem unweightedDegreeClassHom_proj (S : OrderSystem X G) (h : S.IsUnweightedDegreeZero)
    (D : WeilDivisor X) :
    unweightedDegreeClassHom S h (weilClassGroupProj S D) = degree D :=
  S.unweightedDegreeClass_divisorClass h D

/-- The unweighted degree homomorphism factors uniquely through `weilClassGroupOfOrderSystem S`
whenever principal divisors have unweighted degree zero. -/
theorem unweightedDegree_factorsThrough_weilClassGroup (S : OrderSystem X G)
    (h : S.IsUnweightedDegreeZero) :
    ∃! ψ : weilClassGroupOfOrderSystem S →+ ℤ,
      ψ.comp (weilClassGroupProj S) = degree :=
  degreeHom_factorsThrough_weilClassGroup S degree fun g ↦ by
    rw [← weightedDegree_one_eq_degree]
    exact h g

/-- On any nonempty point set `X`, the descended unweighted degree map `Cl(S) →+ ℤ` is
surjective. -/
theorem unweightedDegreeClassHom_surjective [Nonempty X] (S : OrderSystem X G)
    (h : S.IsUnweightedDegreeZero) :
    Function.Surjective (unweightedDegreeClassHom S h) := by
  intro n
  obtain ⟨D, rfl⟩ := degree_surjective (X := X) n
  exact ⟨weilClassGroupProj S D, unweightedDegreeClassHom_proj S h D⟩

/-- Exactness characterization: the kernel of `unweightedDegreeClassHom` is precisely the image
of `degreeZeroSubgroup X` in `Cl(S)`. -/
theorem ker_unweightedDegreeClassHom (S : OrderSystem X G) (h : S.IsUnweightedDegreeZero) :
    (unweightedDegreeClassHom S h).ker =
      (degreeZeroSubgroup X).map (weilClassGroupProj S) := by
  ext c
  constructor
  · intro hc
    obtain ⟨D, rfl⟩ := weilClassGroupProj_surjective S c
    rw [AddMonoidHom.mem_ker, unweightedDegreeClassHom_proj] at hc
    exact ⟨D, (mem_degreeZeroSubgroup D).mpr hc, rfl⟩
  · rintro ⟨D, hD, rfl⟩
    rw [AddMonoidHom.mem_ker, unweightedDegreeClassHom_proj]
    exact (mem_degreeZeroSubgroup D).mp hD

/-- Morphisms of unweighted-degree-zero order systems preserve the descended unweighted degree on
divisor classes. -/
theorem OrderSystemHom.unweightedDegreeClassHom_mapClassGroup
    {X₁ X₂ G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : OrderSystem X₁ G₁} {S₂ : OrderSystem X₂ G₂}
    (f : OrderSystemHom S₁ S₂)
    (h₁ : S₁.IsUnweightedDegreeZero) (h₂ : S₂.IsUnweightedDegreeZero)
    (c : weilClassGroupOfOrderSystem S₁) :
    unweightedDegreeClassHom S₂ h₂ (f.mapClassGroup c) = unweightedDegreeClassHom S₁ h₁ c := by
  obtain ⟨D, rfl⟩ := weilClassGroupProj_surjective S₁ c
  rw [f.mapClassGroup_proj, unweightedDegreeClassHom_proj, unweightedDegreeClassHom_proj,
    degree_pushforward]

end DegreeFactorization

/-! ### 3. Plane Bézout intersection zero-cycle as a Weil divisor -/

section PlaneBezoutDivisor

open MvPolynomial

private lemma finite_support_projIntersectionMult {K : Type*} [Field K] {d e : ℕ}
    {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e)
    (hFG : IsRelPrime F G) :
    (Function.support fun P : Projectivization K (Fin 3 → K) ↦
      (projIntersectionMult K P F G : ℤ)).Finite := by
  refine (hF.finite_inter_projectiveZeroSet K hG hFG).subset ?_
  intro P hP
  by_contra hnot
  exact hP (by simp [projIntersectionMult_eq_zero_of_notMem_inter hF hG hnot])

/-- A finite product of homogeneous ternary polynomials of degrees `e k` is homogeneous of degree
`∑ k ∈ s, e k`. -/
theorem isHomogeneous_finsetProd {K : Type*} [Field K] {ι : Type*} (s : Finset ι)
    (e : ι → ℕ) (G : ι → MvPolynomial (Fin 3) K) (hG : ∀ k ∈ s, (G k).IsHomogeneous (e k)) :
    (∏ k ∈ s, G k).IsHomogeneous (∑ k ∈ s, e k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHomogeneous_one (Fin 3) K
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hG a (Finset.mem_insert_self a t)).mul
      (ih fun k hk ↦ hG k (Finset.mem_insert_of_mem hk))

/-- A `GL_3(K)` linear change of coordinates is a ring automorphism of `K[X₀, X₁, X₂]` and hence
preserves relative primality of polynomials. -/
theorem isRelPrime_linearSubst {K : Type*} [Field K]
    (M : Matrix.GeneralLinearGroup (Fin 3) K) {F G : MvPolynomial (Fin 3) K}
    (hFG : IsRelPrime F G) :
    IsRelPrime (linearSubst (M : Matrix (Fin 3) (Fin 3) K) F)
      (linearSubst (M : Matrix (Fin 3) (Fin 3) K) G) := by
  let A : Matrix (Fin 3) (Fin 3) K := M
  let B : Matrix (Fin 3) (Fin 3) K := (M⁻¹ : Matrix.GeneralLinearGroup (Fin 3) K)
  have hAB : A * B = 1 := by
    change (M : Matrix (Fin 3) (Fin 3) K) * (M⁻¹ : Matrix.GeneralLinearGroup (Fin 3) K) = 1
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hBA : B * A = 1 := by
    change ((M⁻¹ : Matrix.GeneralLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * M = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hinv : ∀ p, linearSubst B (linearSubst A p) = p := fun p ↦ by
    rw [← linearSubst_mul_apply, hAB, linearSubst_one, AlgHom.id_apply]
  have hinv' : ∀ p, linearSubst A (linearSubst B p) = p := fun p ↦ by
    rw [← linearSubst_mul_apply, hBA, linearSubst_one, AlgHom.id_apply]
  intro r hrF hrG
  have hdvd : ∀ {p}, r ∣ linearSubst A p → linearSubst B r ∣ p := fun {p} ⟨q, hq⟩ ↦
    ⟨linearSubst B q, by have h := congrArg (linearSubst B) hq; rwa [hinv p, map_mul] at h⟩
  have hu := (hFG (hdvd hrF) (hdvd hrG)).map (linearSubst A).toRingHom
  rwa [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hinv' r] at hu

variable {K : Type*} [Field K]

/-- The projective intersection zero-cycle of two relatively prime homogeneous ternary polynomials
`F, G : MvPolynomial (Fin 3) K`, packaged as a `WeilDivisor` on `ℙ²(K)` whose coefficient at each
point `P` is the projective local intersection multiplicity `(projIntersectionMult K P F G : ℤ)`.
-/
@[nolint defsWithUnderscore]
noncomputable def planeBezout_intersectionWeilDivisor {d e : ℕ}
    {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e)
    (hFG : IsRelPrime F G) :
    WeilDivisor (Projectivization K (Fin 3 → K)) :=
  Finsupp.ofSupportFinite
    (fun P ↦ (projIntersectionMult K P F G : ℤ))
    (finite_support_projIntersectionMult hF hG hFG)

/-- The coefficient of `planeBezout_intersectionWeilDivisor` at a projective point `P` is the
projective local intersection multiplicity `I(P, F ∩ G)`. -/
@[simp]
theorem coeff_planeBezout_intersectionWeilDivisor {d e : ℕ}
    {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e)
    (hFG : IsRelPrime F G) (P : Projectivization K (Fin 3 → K)) :
    coeff (planeBezout_intersectionWeilDivisor hF hG hFG) P =
      (projIntersectionMult K P F G : ℤ) := by
  rw [planeBezout_intersectionWeilDivisor, coeff, Finsupp.ofSupportFinite_coe]

/-- The plane Bézout intersection Weil divisor is effective (`0 ≤ D`). -/
theorem planeBezout_intersectionWeilDivisor_nonneg {d e : ℕ}
    {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e)
    (hFG : IsRelPrime F G) :
    0 ≤ planeBezout_intersectionWeilDivisor hF hG hFG := by
  rw [nonneg_iff]
  intro P
  rw [coeff_planeBezout_intersectionWeilDivisor]
  exact Int.natCast_nonneg _

/-- A point `P ∈ ℙ²(K)` belongs to the support of `planeBezout_intersectionWeilDivisor` if and
only if it lies in the common projective zero locus of `F` and `G`. -/
theorem mem_support_planeBezout_intersectionWeilDivisor_iff {d e : ℕ}
    {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e)
    (hFG : IsRelPrime F G) {P : Projectivization K (Fin 3 → K)} :
    P ∈ (planeBezout_intersectionWeilDivisor hF hG hFG).support ↔
      P ∈ F.projectiveZeroSet K ∩ G.projectiveZeroSet K := by
  rw [WeilDivisor.mem_support_iff, coeff_planeBezout_intersectionWeilDivisor,
    Int.natCast_ne_zero, ← Nat.pos_iff_ne_zero,
    projIntersectionMult_pos_iff_of_isRelPrime hF hG hFG]

/-- Finite-sum expansion: given any finset `S` enumerating the common projective zeros of `F` and
`G`, `planeBezout_intersectionWeilDivisor` equals the multiplicity-weighted sum of point divisors
over `S`. -/
theorem planeBezout_intersectionWeilDivisor_eq_sum {d e : ℕ}
    {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e)
    (hFG : IsRelPrime F G) (S : Finset (Projectivization K (Fin 3 → K)))
    (hS : ∀ P, P ∈ S ↔ P ∈ F.projectiveZeroSet K ∩ G.projectiveZeroSet K) :
    planeBezout_intersectionWeilDivisor hF hG hFG =
      ∑ P ∈ S, (projIntersectionMult K P F G : ℤ) • ofPoint P := by
  classical
  have heq :
      planeBezout_intersectionWeilDivisor hF hG hFG =
        ofFinsetWithMultiplicity S (fun P ↦ projIntersectionMult K P F G) := by
    ext P
    rw [coeff_planeBezout_intersectionWeilDivisor, coeff_ofFinsetWithMultiplicity]
    split_ifs with hP
    · rfl
    · have hnot : P ∉ F.projectiveZeroSet K ∩ G.projectiveZeroSet K := by rwa [← hS P]
      simp [projIntersectionMult_eq_zero_of_notMem_inter hF hG hnot]
  rw [heq, ofFinsetWithMultiplicity_eq_sum]

/-- Symmetry of the plane Bézout intersection Weil divisor in `F` and `G`. -/
theorem planeBezout_intersectionWeilDivisor_comm {d e : ℕ}
    {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e)
    (hFG : IsRelPrime F G) :
    planeBezout_intersectionWeilDivisor hF hG hFG =
      planeBezout_intersectionWeilDivisor hG hF hFG.symm := by
  ext P; simp [projIntersectionMult_comm]

/-- Nonzero scalar invariance of `planeBezout_intersectionWeilDivisor` in the left argument. -/
theorem planeBezout_intersectionWeilDivisor_C_mul_left {d e : ℕ} {c : K} (hc : c ≠ 0)
    {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e)
    (hFG : IsRelPrime F G) (hCF : (C c * F).IsHomogeneous d)
    (hCFG : IsRelPrime (C c * F) G) :
    planeBezout_intersectionWeilDivisor hCF hG hCFG =
      planeBezout_intersectionWeilDivisor hF hG hFG := by
  ext P; simp [projIntersectionMult_C_mul_left P hc]

/-- Nonzero scalar invariance of `planeBezout_intersectionWeilDivisor` in the right argument. -/
theorem planeBezout_intersectionWeilDivisor_C_mul_right {d e : ℕ} {c : K} (hc : c ≠ 0)
    {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e)
    (hFG : IsRelPrime F G) (hCG : (C c * G).IsHomogeneous e)
    (hFCG : IsRelPrime F (C c * G)) :
    planeBezout_intersectionWeilDivisor hF hCG hFCG =
      planeBezout_intersectionWeilDivisor hF hG hFG := by
  ext P; simp [projIntersectionMult_C_mul_right P hc]

/-- Negation invariance of `planeBezout_intersectionWeilDivisor` in the left argument. -/
theorem planeBezout_intersectionWeilDivisor_neg_left {d e : ℕ}
    {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e)
    (hFG : IsRelPrime F G) :
    planeBezout_intersectionWeilDivisor hF.neg hG hFG.neg_left =
      planeBezout_intersectionWeilDivisor hF hG hFG := by
  ext P; simp [projIntersectionMult_neg_left]

/-- Negation invariance of `planeBezout_intersectionWeilDivisor` in the right argument. -/
theorem planeBezout_intersectionWeilDivisor_neg_right {d e : ℕ}
    {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e)
    (hFG : IsRelPrime F G) :
    planeBezout_intersectionWeilDivisor hF hG.neg hFG.neg_right =
      planeBezout_intersectionWeilDivisor hF hG hFG := by
  ext P; simp [projIntersectionMult_neg_right]

/-- **Multiplicativity on reducible right factors**: intersecting `F` with `G₁ * G₂` yields the
sum `I(F, G₁) + I(F, G₂)` of Weil divisors. -/
theorem planeBezout_intersectionWeilDivisor_mul_right {d e₁ e₂ : ℕ}
    {F G₁ G₂ : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d)
    (hG₁ : G₁.IsHomogeneous e₁) (hG₂ : G₂.IsHomogeneous e₂)
    (hrel : IsRelPrime F (G₁ * G₂)) :
    planeBezout_intersectionWeilDivisor hF (hG₁.mul hG₂) hrel =
      planeBezout_intersectionWeilDivisor hF hG₁ hrel.of_mul_right_left +
        planeBezout_intersectionWeilDivisor hF hG₂ hrel.of_mul_right_right := by
  ext P; simp [projIntersectionMult_mul_right P hF hG₁ hG₂ hrel]

/-- **Multiplicativity on reducible left factors**: intersecting `F₁ * F₂` with `G` yields the sum
`I(F₁, G) + I(F₂, G)` of Weil divisors. -/
theorem planeBezout_intersectionWeilDivisor_mul_left {d₁ d₂ e : ℕ}
    {F₁ F₂ G : MvPolynomial (Fin 3) K} (hF₁ : F₁.IsHomogeneous d₁)
    (hF₂ : F₂.IsHomogeneous d₂) (hG : G.IsHomogeneous e)
    (hrel : IsRelPrime (F₁ * F₂) G) :
    planeBezout_intersectionWeilDivisor (hF₁.mul hF₂) hG hrel =
      planeBezout_intersectionWeilDivisor hF₁ hG hrel.of_mul_left_left +
        planeBezout_intersectionWeilDivisor hF₂ hG hrel.of_mul_left_right := by
  ext P; simp [projIntersectionMult_mul_left P hF₁ hF₂ hG hrel]

/-- **Finite-product additivity on the right**: intersecting `F` with `∏ k ∈ s, G k` produces the
finite sum `∑ k ∈ s, I(F, G k)` of Weil divisors. -/
theorem planeBezout_intersectionWeilDivisor_prod_right {ι : Type*} {d : ℕ}
    {F : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (s : Finset ι)
    (e : ι → ℕ) (G : ι → MvPolynomial (Fin 3) K)
    (hG : ∀ k, (G k).IsHomogeneous (e k)) (hrel : ∀ k, IsRelPrime F (G k)) :
    planeBezout_intersectionWeilDivisor hF
        (isHomogeneous_finsetProd s e G fun k _ ↦ hG k)
        (IsRelPrime.prod_right fun k _ ↦ hrel k) =
      ∑ k ∈ s, planeBezout_intersectionWeilDivisor hF (hG k) (hrel k) := by
  ext P
  rw [coeff_planeBezout_intersectionWeilDivisor,
    projIntersectionMult_prod_right P hF s e G (fun k _ ↦ hG k)
      (IsRelPrime.prod_right fun k _ ↦ hrel k),
    Nat.cast_sum]
  change _ = (∑ k ∈ s, planeBezout_intersectionWeilDivisor hF (hG k) (hrel k)) P
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (coeff_planeBezout_intersectionWeilDivisor hF (hG k) (hrel k) P).symm

/-- **Projective `GL_3(K)` covariance (forward pushforward form)**: pushing the intersection Weil
divisor of `(linearSubst M F, linearSubst M G)` forward along `generalLinearProjectivizationEquiv`
recovers the intersection Weil divisor of `(F, G)`. -/
theorem pushforward_planeBezout_intersectionWeilDivisor_linearSubst
    (M : Matrix.GeneralLinearGroup (Fin 3) K) {d e : ℕ}
    {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e)
    (hFG : IsRelPrime F G) :
    pushforward (generalLinearProjectivizationEquiv K M)
        (planeBezout_intersectionWeilDivisor
          (hF.linearSubst (M : Matrix (Fin 3) (Fin 3) K))
          (hG.linearSubst (M : Matrix (Fin 3) (Fin 3) K))
          (isRelPrime_linearSubst M hFG)) =
      planeBezout_intersectionWeilDivisor hF hG hFG := by
  let eM := generalLinearProjectivizationEquiv K M
  ext P
  conv_lhs => rw [← eM.apply_symm_apply P]
  rw [← coeff_pullback eM.injective, pullback_pushforward eM.injective,
    coeff_planeBezout_intersectionWeilDivisor, coeff_planeBezout_intersectionWeilDivisor,
    projIntersectionMult_linearSubst M (eM.symm P) hF hG]
  simp [eM]

/-- **Projective `GL_3(K)` covariance (inverse pushforward form)**: the intersection Weil divisor
of `(linearSubst M F, linearSubst M G)` is the pushforward of `I(F, G)` along the inverse
projective automorphism `(generalLinearProjectivizationEquiv K M).symm`. -/
theorem planeBezout_intersectionWeilDivisor_linearSubst
    (M : Matrix.GeneralLinearGroup (Fin 3) K) {d e : ℕ}
    {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e)
    (hFG : IsRelPrime F G) :
    planeBezout_intersectionWeilDivisor
        (hF.linearSubst (M : Matrix (Fin 3) (Fin 3) K))
        (hG.linearSubst (M : Matrix (Fin 3) (Fin 3) K))
        (isRelPrime_linearSubst M hFG) =
      pushforward (generalLinearProjectivizationEquiv K M).symm
        (planeBezout_intersectionWeilDivisor hF hG hFG) := by
  let eM := generalLinearProjectivizationEquiv K M
  rw [← pushforward_planeBezout_intersectionWeilDivisor_linearSubst M hF hG hFG,
    ← AddMonoidHom.comp_apply, ← pushforward_comp]
  have hfun : (eM.symm ∘ eM : _ → _) = _root_.id := funext eM.symm_apply_apply
  rw [hfun, pushforward_id, AddMonoidHom.id_apply]

end PlaneBezoutDivisor

/-! ### 4. Plane Bézout degree theorem on Weil divisors and class groups -/

section PlaneBezoutDegree

open MvPolynomial

variable {K : Type*} [Field K]

private lemma weightedDegree_const_eq_mul_degree {X : Type*} (c : ℤ) (D : WeilDivisor X) :
    weightedDegree (fun _ : X ↦ c) D = c * degree D := by
  rw [weightedDegree_apply, degree_apply, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Plane Bézout Theorem for Weil divisors**: over an algebraically closed field `K`, the Weil
divisor degree of the intersection zero-cycle `planeBezout_intersectionWeilDivisor hF hG hFG` of
relatively prime homogeneous plane curves of degrees `d` and `e` equals `(d * e : ℤ)`. -/
theorem planeBezout_intersectionWeilDivisor_degree [IsAlgClosed K] {d e : ℕ}
    {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e)
    (hFG : IsRelPrime F G) :
    degree (planeBezout_intersectionWeilDivisor hF hG hFG) = (d * e : ℤ) := by
  let D := planeBezout_intersectionWeilDivisor hF hG hFG
  let m : Projectivization K (Fin 3 → K) → ℕ := fun P ↦ projIntersectionMult K P F G
  have hfin : (Function.support m).Finite := by
    refine (hF.finite_inter_projectiveZeroSet K hG hFG).subset ?_
    intro P hP
    by_contra hnot
    exact hP (projIntersectionMult_eq_zero_of_notMem_inter hF hG hnot)
  have hsupp_eq : D.support = hfin.toFinset := by
    ext P
    rw [Set.Finite.mem_toFinset, Function.mem_support, WeilDivisor.mem_support_iff,
      coeff_planeBezout_intersectionWeilDivisor, Int.natCast_ne_zero]
  rw [degree_apply, hsupp_eq]
  have hcast :
      (∑ P ∈ hfin.toFinset, D P) = ((∑ P ∈ hfin.toFinset, m P : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun P _ ↦ coeff_planeBezout_intersectionWeilDivisor hF hG hFG P
  rw [hcast, ← finsum_eq_sum m hfin, projective_bezout hF hG hFG]
  push_cast
  rfl

/-- Constant-weight Weil degree of `planeBezout_intersectionWeilDivisor`. -/
theorem planeBezout_intersectionWeilDivisor_weightedDegree_const [IsAlgClosed K] (c : ℤ)
    {d e : ℕ} {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e)
    (hFG : IsRelPrime F G) :
    weightedDegree (fun _ ↦ c) (planeBezout_intersectionWeilDivisor hF hG hFG) =
      c * (d * e : ℤ) := by
  rw [weightedDegree_const_eq_mul_degree, planeBezout_intersectionWeilDivisor_degree]

/-- Two relatively prime projective plane curves of positive degrees over an algebraically closed
field have a nonzero intersection Weil divisor. -/
theorem planeBezout_intersectionWeilDivisor_ne_zero [IsAlgClosed K] {d e : ℕ}
    (hd : 0 < d) (he : 0 < e) {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d)
    (hG : G.IsHomogeneous e) (hFG : IsRelPrime F G) :
    planeBezout_intersectionWeilDivisor hF hG hFG ≠ 0 := by
  intro hzero
  have hdeg := planeBezout_intersectionWeilDivisor_degree hF hG hFG
  rw [hzero, degree_zero] at hdeg
  have hpos : (0 : ℤ) < (d * e : ℤ) := by positivity
  linarith

/-- Consequently, the support of `planeBezout_intersectionWeilDivisor` is nonempty when
`0 < d` and `0 < e` over an algebraically closed field. -/
theorem planeBezout_intersectionWeilDivisor_support_nonempty [IsAlgClosed K] {d e : ℕ}
    (hd : 0 < d) (he : 0 < e) {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d)
    (hG : G.IsHomogeneous e) (hFG : IsRelPrime F G) :
    (planeBezout_intersectionWeilDivisor hF hG hFG).support.Nonempty := by
  rw [Finsupp.support_nonempty_iff]
  exact planeBezout_intersectionWeilDivisor_ne_zero hd he hF hG hFG

/-- The cardinality of the support of `planeBezout_intersectionWeilDivisor` is positive when
`0 < d` and `0 < e`. -/
theorem planeBezout_intersectionWeilDivisor_support_card_pos [IsAlgClosed K] {d e : ℕ}
    (hd : 0 < d) (he : 0 < e) {F G : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d)
    (hG : G.IsHomogeneous e) (hFG : IsRelPrime F G) :
    0 < (planeBezout_intersectionWeilDivisor hF hG hFG).support.card :=
  Finset.card_pos.mpr (planeBezout_intersectionWeilDivisor_support_nonempty hd he hF hG hFG)

/-- **Class-group Bézout degree**: for any unweighted-degree-zero `OrderSystem` on `ℙ²(K)`, the
descended degree homomorphism evaluates on the divisor class of
`planeBezout_intersectionWeilDivisor hF hG hFG` to `(d * e : ℤ)`. -/
theorem planeBezout_intersectionWeilDivisor_classDegree [IsAlgClosed K]
    {G_ord : Type*} [AddCommGroup G_ord]
    (S : OrderSystem (Projectivization K (Fin 3 → K)) G_ord)
    (hS : S.IsUnweightedDegreeZero) {d e : ℕ} {F G : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous e) (hFG : IsRelPrime F G) :
    unweightedDegreeClassHom S hS
        (weilClassGroupProj S (planeBezout_intersectionWeilDivisor hF hG hFG)) =
      (d * e : ℤ) := by
  rw [unweightedDegreeClassHom_proj, planeBezout_intersectionWeilDivisor_degree]

/-- Two coprime plane-curve intersections whose degree products agree (`d₁ * e₁ = d₂ * e₂`) have
difference in `WeilDivisor.degreeZeroSubgroup`. -/
theorem planeBezout_intersectionWeilDivisor_sub_mem_degreeZeroSubgroup [IsAlgClosed K]
    {d₁ e₁ d₂ e₂ : ℕ} {F₁ G₁ F₂ G₂ : MvPolynomial (Fin 3) K}
    (hF₁ : F₁.IsHomogeneous d₁) (hG₁ : G₁.IsHomogeneous e₁) (hFG₁ : IsRelPrime F₁ G₁)
    (hF₂ : F₂.IsHomogeneous d₂) (hG₂ : G₂.IsHomogeneous e₂) (hFG₂ : IsRelPrime F₂ G₂)
    (hdeg : d₁ * e₁ = d₂ * e₂) :
    planeBezout_intersectionWeilDivisor hF₁ hG₁ hFG₁ -
        planeBezout_intersectionWeilDivisor hF₂ hG₂ hFG₂ ∈
      degreeZeroSubgroup (Projectivization K (Fin 3 → K)) := by
  rw [mem_degreeZeroSubgroup, degree_sub, planeBezout_intersectionWeilDivisor_degree,
    planeBezout_intersectionWeilDivisor_degree]
  have hcast : (d₁ * e₁ : ℤ) = (d₂ * e₂ : ℤ) := by exact_mod_cast hdeg
  rw [hcast, sub_self]

/-- Degree additivity for reducible right factors `G₁ * G₂`. -/
theorem planeBezout_intersectionWeilDivisor_mul_degree {d e₁ e₂ : ℕ}
    {F G₁ G₂ : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous d)
    (hG₁ : G₁.IsHomogeneous e₁) (hG₂ : G₂.IsHomogeneous e₂)
    (hrel : IsRelPrime F (G₁ * G₂)) :
    degree (planeBezout_intersectionWeilDivisor hF (hG₁.mul hG₂) hrel) =
      degree (planeBezout_intersectionWeilDivisor hF hG₁ hrel.of_mul_right_left) +
        degree (planeBezout_intersectionWeilDivisor hF hG₂ hrel.of_mul_right_right) := by
  rw [planeBezout_intersectionWeilDivisor_mul_right hF hG₁ hG₂ hrel, degree_add]

end PlaneBezoutDegree

/-! ### 5. Concrete non-vacuity witnesses -/

section Witnesses

/-! #### 5.1 Two-point order system on `Bool` -/

/-- A concrete two-point `OrderSystem Bool ℤ` modelling a rational function with a single zero of
order `n` at `false` and a single pole of order `n` at `true`. -/
def twoPointOrderSystem : OrderSystem Bool ℤ where
  ord b := if b then -AddMonoidHom.id ℤ else AddMonoidHom.id ℤ
  finite_support _ := Set.toFinite _

/-- Explicit formula for the principal divisor of `n : ℤ` in `twoPointOrderSystem`. -/
theorem twoPointOrderSystem_principalDivisor (n : ℤ) :
    twoPointOrderSystem.principalDivisor n = n • (ofPoint false - ofPoint true) := by
  ext b
  cases b <;> simp [twoPointOrderSystem, OrderSystem.coeff_principalDivisor]

/-- Every principal divisor in `twoPointOrderSystem` has unweighted degree zero. -/
theorem twoPointOrderSystem_isUnweightedDegreeZero :
    twoPointOrderSystem.IsUnweightedDegreeZero := by
  intro n
  rw [weightedDegree_one_eq_degree, twoPointOrderSystem_principalDivisor, map_zsmul, degree_sub,
    degree_ofPoint, degree_ofPoint, sub_self, smul_zero]

/-- The Weil divisor class group of `twoPointOrderSystem` is canonically isomorphic to `ℤ` via
the descended unweighted degree homomorphism. -/
noncomputable def twoPointOrderSystemClassGroupEquivInt :
    weilClassGroupOfOrderSystem twoPointOrderSystem ≃+ ℤ where
  toFun := unweightedDegreeClassHom twoPointOrderSystem twoPointOrderSystem_isUnweightedDegreeZero
  invFun n := n • weilClassGroupProj twoPointOrderSystem (ofPoint false)
  map_add' := map_add
    (unweightedDegreeClassHom twoPointOrderSystem twoPointOrderSystem_isUnweightedDegreeZero)
  left_inv c := by
    obtain ⟨D, rfl⟩ := weilClassGroupProj_surjective twoPointOrderSystem c
    dsimp only
    rw [unweightedDegreeClassHom_proj, ← map_zsmul, weilClassGroupProj_eq_iff,
      OrderSystem.linearlyEquivalent_iff_exists_principalDivisor]
    refine ⟨coeff D true, ?_⟩
    rw [twoPointOrderSystem_principalDivisor]
    have hdeg : degree D = coeff D false + coeff D true := by
      have huniv : D.support ⊆ ({false, true} : Finset Bool) := fun b _ ↦ by cases b <;> simp
      rw [degree_apply, Finset.sum_subset huniv fun _ _ hb ↦ Finsupp.notMem_support_iff.mp hb]
      simp [coeff]
    ext b
    cases b <;> simp [hdeg]
  right_inv n := by
    rw [map_zsmul, unweightedDegreeClassHom_proj, degree_ofPoint, smul_eq_mul, mul_one]

/-- The effective point divisor `ofPoint false` has nonzero class in
`weilClassGroupOfOrderSystem twoPointOrderSystem`. -/
theorem twoPointOrderSystem_ofPoint_false_class_ne_zero :
    0 ≤ ofPoint false ∧ weilClassGroupProj twoPointOrderSystem (ofPoint false) ≠ 0 := by
  refine ⟨ofPoint_nonneg false, fun hzero ↦ ?_⟩
  have hdeg := congrArg
    (unweightedDegreeClassHom twoPointOrderSystem twoPointOrderSystem_isUnweightedDegreeZero) hzero
  rw [unweightedDegreeClassHom_proj, degree_ofPoint, map_zero] at hdeg
  norm_num at hdeg

/-- The point difference `ofPoint false - ofPoint true` is a nonzero principal divisor in
`twoPointOrderSystem`, hence maps to zero in the Weil class group. -/
theorem twoPointOrderSystem_pointDifference_class_eq_zero :
    ofPoint false - ofPoint true ≠ 0 ∧
      weilClassGroupProj twoPointOrderSystem (ofPoint false - ofPoint true) = 0 := by
  refine ⟨fun hzero ↦ ?_, ?_⟩
  · have hc := congrArg (fun D : WeilDivisor Bool ↦ coeff D false) hzero
    simp at hc
  · have hprin : ofPoint false - ofPoint true = twoPointOrderSystem.principalDivisor 1 := by
      rw [twoPointOrderSystem_principalDivisor, one_zsmul]
    rw [hprin, weilClassGroupProj_principalDivisor]

/-- A nontrivial involutive endomorphism of `twoPointOrderSystem` swapping the two points and
negating the function group. -/
def twoPointOrderSystemSwapHom :
    OrderSystemHom twoPointOrderSystem twoPointOrderSystem where
  toPoint := Bool.not
  toGroup := -AddMonoidHom.id ℤ
  map_principalDivisor n := by
    rw [twoPointOrderSystem_principalDivisor, twoPointOrderSystem_principalDivisor,
      map_zsmul, map_sub, pushforward_ofPoint, pushforward_ofPoint]
    simp only [Bool.not_false, Bool.not_true, AddMonoidHom.neg_apply, AddMonoidHom.id_apply,
      neg_smul]
    rw [← smul_neg, neg_sub]

/-- Non-vacuity witness for `OrderSystemHom`: `twoPointOrderSystemSwapHom` is a nontrivial
involution whose induced map on `Cl(twoPointOrderSystem)` is the identity. -/
theorem twoPointOrderSystemSwapHom_witness :
    twoPointOrderSystemSwapHom ≠ OrderSystemHom.id twoPointOrderSystem ∧
      twoPointOrderSystemSwapHom.comp twoPointOrderSystemSwapHom =
        OrderSystemHom.id twoPointOrderSystem ∧
      twoPointOrderSystemSwapHom.mapClassGroup =
        AddMonoidHom.id (weilClassGroupOfOrderSystem twoPointOrderSystem) := by
  refine ⟨fun heq ↦ ?_, ?_, ?_⟩
  · have hpt := congrArg (fun f : OrderSystemHom _ _ ↦ f.toPoint false) heq
    simp [twoPointOrderSystemSwapHom, OrderSystemHom.id] at hpt
  · ext b <;> simp [twoPointOrderSystemSwapHom, OrderSystemHom.id, OrderSystemHom.comp]
  · refine weilClassGroup_hom_ext twoPointOrderSystem fun D ↦ ?_
    apply twoPointOrderSystemClassGroupEquivInt.injective
    exact twoPointOrderSystemSwapHom.unweightedDegreeClassHom_mapClassGroup
      twoPointOrderSystem_isUnweightedDegreeZero twoPointOrderSystem_isUnweightedDegreeZero _

/-! #### 5.2 Plane Bézout Weil divisor witnesses over `AlgebraicClosure ℚ` -/

open MvPolynomial

private lemma eq_zsmul_ofPoint_of_nonneg_of_degree_eq {X : Type*} {D : WeilDivisor X}
    (hD : 0 ≤ D) {x₀ : X} {n : ℤ} (hx₀ : coeff D x₀ = n) (hdeg : degree D = n) :
    D = n • ofPoint x₀ := by
  have hsub_nonneg : 0 ≤ D - n • ofPoint x₀ := by
    rw [nonneg_iff]
    intro x
    by_cases hx : x = x₀
    · subst hx; simp [hx₀]
    · simp [coeff_ofPoint_of_ne hx, coeff_nonneg hD x]
  have hsub_deg : degree (D - n • ofPoint x₀) = 0 := by
    rw [degree_sub, map_zsmul, degree_ofPoint, smul_eq_mul, mul_one, hdeg, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_degree_eq_zero hsub_nonneg hsub_deg)

private lemma irreducible_X_fin3 (K : Type*) [Field K] (i : Fin 3) :
    Irreducible (X i : MvPolynomial (Fin 3) K) :=
  irreducible_iff.mpr ⟨fun hu ↦ by
    have hm := totalDegree_mul_of_isDomain hu.unit.ne_zero (hu.unit⁻¹).ne_zero
    rw [Units.mul_inv, totalDegree_one, hu.unit_spec, totalDegree_X] at hm; omega,
    fun a b hab ↦ by
      have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ X_ne_zero i)
      have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ X_ne_zero i)
      have hm := totalDegree_mul_of_isDomain ha0 hb0
      rw [← hab, totalDegree_X] at hm
      rcases show a.totalDegree = 0 ∨ b.totalDegree = 0 by omega with ha | hb
      · left; have hC := totalDegree_eq_zero_iff_eq_C.mp ha
        exact hC ▸ (IsUnit.mk0 (a.coeff 0) fun hc0 ↦ ha0 (by rw [hC, hc0, map_zero])).map C
      · right; have hC := totalDegree_eq_zero_iff_eq_C.mp hb
        exact hC ▸ (IsUnit.mk0 (b.coeff 0) fun hc0 ↦ hb0 (by rw [hC, hc0, map_zero])).map C⟩

private lemma isRelPrime_X_X_fin3 (K : Type*) [Field K] {i j : Fin 3} (hij : i ≠ j) :
    IsRelPrime (X i : MvPolynomial (Fin 3) K) (X j) :=
  (irreducible_X_fin3 K i).dvd_or_isRelPrime.resolve_left fun ⟨q, hq⟩ ↦ by
    have hev := congrArg (eval fun k : Fin 3 ↦ if k = j then (1 : K) else 0) hq
    simp [hij] at hev

/-- **Transverse lines witness**: over `AlgebraicClosure ℚ`, the intersection Weil divisor of
`X 0` and `X 1` equals `ofPoint [0 : 0 : 1]`, has degree `1`, and is effective and nonzero. -/
theorem planeBezout_witness_transverseLines :
    let K := AlgebraicClosure ℚ
    let P₀ : Projectivization K (Fin 3 → K) := Projectivization.mk K ![0, 0, 1] (by simp)
    ∃ (hF : (X (0 : Fin 3) : MvPolynomial (Fin 3) K).IsHomogeneous 1)
      (hG : (X (1 : Fin 3) : MvPolynomial (Fin 3) K).IsHomogeneous 1)
      (hFG : IsRelPrime (X (0 : Fin 3) : MvPolynomial (Fin 3) K) (X 1)),
      let D := planeBezout_intersectionWeilDivisor hF hG hFG
      D = ofPoint P₀ ∧ degree D = 1 ∧ 0 ≤ D ∧ D ≠ 0 := by
  intro K P₀
  have hF : (X (0 : Fin 3) : MvPolynomial (Fin 3) K).IsHomogeneous 1 := isHomogeneous_X K 0
  have hG : (X (1 : Fin 3) : MvPolynomial (Fin 3) K).IsHomogeneous 1 := isHomogeneous_X K 1
  have hFG : IsRelPrime (X (0 : Fin 3) : MvPolynomial (Fin 3) K) (X 1) :=
    isRelPrime_X_X_fin3 K (by decide)
  refine ⟨hF, hG, hFG, ?_⟩
  let D := planeBezout_intersectionWeilDivisor hF hG hFG
  have hnonneg : 0 ≤ D := planeBezout_intersectionWeilDivisor_nonneg hF hG hFG
  have hdeg : degree D = 1 := by
    simpa [D] using planeBezout_intersectionWeilDivisor_degree hF hG hFG
  have hcoeff : coeff D P₀ = 1 := by
    rw [coeff_planeBezout_intersectionWeilDivisor]
    exact_mod_cast projective_bezout_witness_lines.1
  exact ⟨by simpa using eq_zsmul_ofPoint_of_nonneg_of_degree_eq hnonneg hcoeff hdeg, hdeg,
    hnonneg, planeBezout_intersectionWeilDivisor_ne_zero zero_lt_one zero_lt_one hF hG hFG⟩

/-- **Tangent conic-line witness**: over `AlgebraicClosure ℚ`, the intersection Weil divisor of
the conic `X 1 * X 2 - X 0 ^ 2` and its tangent line `X 1` equals `2 • ofPoint [0 : 0 : 1]`,
has coefficient `2` at `[0 : 0 : 1]`, and has degree `2`. -/
theorem planeBezout_witness_conicTangent :
    let K := AlgebraicClosure ℚ
    let F : MvPolynomial (Fin 3) K := X 1 * X 2 - X 0 ^ 2
    let G : MvPolynomial (Fin 3) K := X 1
    let P₀ : Projectivization K (Fin 3 → K) := Projectivization.mk K ![0, 0, 1] (by simp)
    ∃ (hF : F.IsHomogeneous 2) (hG : G.IsHomogeneous 1) (hFG : IsRelPrime F G),
      let D := planeBezout_intersectionWeilDivisor hF hG hFG
      D = (2 : ℤ) • ofPoint P₀ ∧ coeff D P₀ = 2 ∧ degree D = 2 := by
  intro K F G P₀
  have hF : F.IsHomogeneous 2 :=
    ((isHomogeneous_X K 1).mul (isHomogeneous_X K 2)).sub (isHomogeneous_X_pow (R := K) 0 2)
  have hG : G.IsHomogeneous 1 := isHomogeneous_X K 1
  have hFG : IsRelPrime F G :=
    ((irreducible_X_fin3 K 1).dvd_or_isRelPrime.resolve_left fun ⟨q, hq⟩ ↦ by
      have hev := congrArg (eval (![(1 : K), 0, 1])) hq
      simp [F] at hev).symm
  refine ⟨hF, hG, hFG, ?_⟩
  let D := planeBezout_intersectionWeilDivisor hF hG hFG
  have hnonneg : 0 ≤ D := planeBezout_intersectionWeilDivisor_nonneg hF hG hFG
  have hdeg : degree D = 2 := by
    simpa [D] using planeBezout_intersectionWeilDivisor_degree hF hG hFG
  have hcoeff : coeff D P₀ = 2 := by
    rw [coeff_planeBezout_intersectionWeilDivisor]
    exact_mod_cast projective_bezout_witness_conic_line.1
  exact ⟨eq_zsmul_ofPoint_of_nonneg_of_degree_eq hnonneg hcoeff hdeg, hcoeff, hdeg⟩

/-- **Reducible curve witness**: over `AlgebraicClosure ℚ`, intersecting `X 0` with the reducible
conic `X 1 * X 2` decomposes additively as `I(X 0, X 1) + I(X 0, X 2) = [0:0:1] + [0:1:0]` with
two distinct intersection points and total Weil degree `1 * 2 = 2`. -/
theorem planeBezout_witness_reducibleLinePair :
    let K := AlgebraicClosure ℚ
    let P₁ : Projectivization K (Fin 3 → K) := Projectivization.mk K ![0, 0, 1] (by simp)
    let P₂ : Projectivization K (Fin 3 → K) := Projectivization.mk K ![0, 1, 0] (by simp)
    ∃ (hF : (X (0 : Fin 3) : MvPolynomial (Fin 3) K).IsHomogeneous 1)
      (hG₁ : (X (1 : Fin 3) : MvPolynomial (Fin 3) K).IsHomogeneous 1)
      (hG₂ : (X (2 : Fin 3) : MvPolynomial (Fin 3) K).IsHomogeneous 1)
      (hrel : IsRelPrime (X (0 : Fin 3) : MvPolynomial (Fin 3) K) (X 1 * X 2)),
      planeBezout_intersectionWeilDivisor hF (hG₁.mul hG₂) hrel =
          planeBezout_intersectionWeilDivisor hF hG₁ hrel.of_mul_right_left +
            planeBezout_intersectionWeilDivisor hF hG₂ hrel.of_mul_right_right ∧
        planeBezout_intersectionWeilDivisor hF (hG₁.mul hG₂) hrel = ofPoint P₁ + ofPoint P₂ ∧
        P₁ ≠ P₂ ∧
        degree (planeBezout_intersectionWeilDivisor hF (hG₁.mul hG₂) hrel) = 2 := by
  intro K P₁ P₂
  obtain ⟨hF, hG₁, hrel₁, hD₁, _, _, _⟩ := planeBezout_witness_transverseLines
  have hG₂ : (X (2 : Fin 3) : MvPolynomial (Fin 3) K).IsHomogeneous 1 := isHomogeneous_X K 2
  have hrel : IsRelPrime (X (0 : Fin 3) : MvPolynomial (Fin 3) K) (X 1 * X 2) :=
    hrel₁.mul_right (isRelPrime_X_X_fin3 K (by decide))
  refine ⟨hF, hG₁, hG₂, hrel,
    planeBezout_intersectionWeilDivisor_mul_right hF hG₁ hG₂ hrel, ?_, ?_,
    by simpa using planeBezout_intersectionWeilDivisor_degree hF (hG₁.mul hG₂) hrel⟩
  · rw [planeBezout_intersectionWeilDivisor_mul_right hF hG₁ hG₂ hrel, hD₁]
    have hdeg₂ :
        degree (planeBezout_intersectionWeilDivisor hF hG₂ hrel.of_mul_right_right) = 1 := by
      simpa using planeBezout_intersectionWeilDivisor_degree hF hG₂ hrel.of_mul_right_right
    have hmult₂ : projIntersectionMult K P₂ (X 0) (X 2) = 1 := by
      rw [projIntersectionMult_mk_010 hF hG₂]
      have hdx0 : TauCeti.dehomogenize (1 : Fin 3) (X 0 : MvPolynomial (Fin 3) K) = X 0 := by
        simp [show Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) K) 1 1 X 0 = X 0 from rfl]
      have hdx2 : TauCeti.dehomogenize (1 : Fin 3) (X 2 : MvPolynomial (Fin 3) K) = X 1 := by
        simp [show Fin.insertNth (α := fun _ ↦ MvPolynomial (Fin 2) K) 1 1 X 2 = X 1 from rfl]
      rw [hdx0, hdx2]
      exact affineIntersectionMult_eq_one_of_jacobian_ne_zero (by simp) (by simp)
        (by simp [pderiv_X])
    have hD₂ : planeBezout_intersectionWeilDivisor hF hG₂ hrel.of_mul_right_right = ofPoint P₂ := by
      have hc₂ :
          coeff (planeBezout_intersectionWeilDivisor hF hG₂ hrel.of_mul_right_right) P₂ = 1 := by
        rw [coeff_planeBezout_intersectionWeilDivisor, hmult₂]; rfl
      simpa using eq_zsmul_ofPoint_of_nonneg_of_degree_eq
        (planeBezout_intersectionWeilDivisor_nonneg hF hG₂ hrel.of_mul_right_right) hc₂ hdeg₂
    rw [hD₂]
  · intro heq
    rw [Projectivization.mk_eq_mk_iff] at heq
    obtain ⟨c, hc⟩ := heq
    have hc2 := congrFun hc 2
    simp at hc2

end Witnesses

end AlgebraicGeometry.WeilToricInterop
