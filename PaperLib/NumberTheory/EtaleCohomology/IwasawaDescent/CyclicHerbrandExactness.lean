module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Averaging
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.InflationRestriction
public import TauCeti.RepresentationTheory.Homological.TateCohomology.HerbrandQuotient
public import TauCeti.RepresentationTheory.Invariants

import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import TauCeti.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Cyclic Inflation-Restriction, Herbrand Quotients, and Tame Descent

For a `k`-linear representation `A : Rep k G` and a normal subgroup `S : Subgroup G`, this module
establishes low-degree Hochschild–Serre / inflation-restriction descent along finite cyclic
quotients `G ⧸ S`, connects the restriction kernels in degrees `1` and `2` through the Herbrand
quotient `TauCeti.TateCohomology.herbrandQuotient (A.quotientToInvariants S)`, and proves
prime-to-order (`Invertible (Fintype.card (G ⧸ S) : k)`) tame cohomology vanishing and invariant
descent `H¹(G, A) ≃ₗ[k] H¹(S, A)^{G ⧸ S}`.

## Main declarations

- **Cyclic quotient periodic-resolution descent**:
  `invariantsQuotientToInvariantsEquiv`, `quotientNormSubmodule`,
  `quotientNormSubmodule_le_invariants`, `cyclicQuotientH1Equiv`, `cyclicQuotientKerResH1Equiv`,
  `cyclicQuotientH1FullEquiv`, `cyclicQuotientH2Equiv`, `mono_and_exact_HInfRes_two`,
  `cyclicQuotientKerResH2Equiv`, `cyclicQuotientH2FullEquiv`.
- **Herbrand quotient exactness and cardinality bounds**:
  `natCard_h1_quotient_eq_normKerQuot`, `natCard_h1_quotient_eq_ker_res_h1`,
  `natCard_ker_res_h1_dvd_h1`, `natCard_h1_dvd_ker_res_mul_res`, `natCard_h1_two_sided_bounds`,
  `natCard_h2_quotient_eq_normCoinvariants`, `natCard_normCoinvariants_dvd_h2`,
  `natCard_h2_dvd_normCoinvariants_mul_res`, `natCard_h2_two_sided_bounds`,
  `herbrandQuotient_quotientToInvariants_eq_div`,
  `herbrandQuotient_quotientToInvariants_eq_div_h1`,
  `herbrandQuotient_quotientToInvariants_eq_normCoinvariants_of_isZero_h1`,
  `natCard_h2_quotient_eq_h1_quotient_of_finite`,
  `natCard_normCoinvariants_eq_ker_res_h1_of_finite`,
  `natCard_h1_eq_normCoinvariants_of_finite`, `natCard_h1_dvd_h2_of_finite`,
  `natCard_h2_dvd_h1_mul_res_of_finite`, `natCard_h2_two_sided_bounds_of_finite_invariants`.
- **Conjugation action and prime-to-order tame descent**:
  `conjResHom`, `conjCohomologyRepresentation`, `conjCohomologyRepresentation_one_mem_eq_self`,
  `h1QuotientRep`, `range_restriction_h1_le_invariants`, `isZero_quotientToInvariants_succ`,
  `invertibleCardQuotientZModPrimePow`, `isZero_quotientToInvariants_succ_zmod_prime_pow`,
  `restriction_h1_injective_of_invertible`, `exists_restriction_h1_eq_of_mem_invariants`,
  `tameRestrictionH1Equiv`, `tameRestrictionH1EquivZModPrimePow`,
  `mono_restriction_succ_of_invertible`, `mono_restriction_two_of_invertible`,
  `mono_restriction_two_zmod_prime_pow`.

## References

- J. Neukirch, A. Schmidt, and K. Wingberg (2008), *Cohomology of Number Fields*, 2nd ed.,
  Springer, Chapter I (§7) and Chapter II (§§2.1–2.4).
- C. Soulé (1999), *Perfect forms and the Vandiver conjecture*, J. Reine Angew. Math. **517**,
  209–221 (§1.3).
- K. S. Brown (1982), *Cohomology of Groups*, GTM 87, Springer, Chapter I §6 and Chapter III
  §§9–10.
-/

@[expose] public section

namespace EtaleCohomology.TowerDescent

universe u

open CategoryTheory Limits Rep
open scoped IsMulCommutative

/-! ### Section 1: Cyclic Quotient Edge Terms and Inflation-Restriction Descent -/

section CyclicQuotientDescent

variable {k G : Type u} [CommRing k] [Group G]

/-- Canonical `k`-linear equivalence `(A^S)^{G ⧸ S} ≃ₗ[k] A^G` between `G ⧸ S`-invariants of the
`S`-invariant representation `A.quotientToInvariants S` and ambient `G`-invariants of `A`. -/
def invariantsQuotientToInvariantsEquiv (A : Rep.{u} k G) (S : Subgroup G) [S.Normal] :
    (A.quotientToInvariants S).ρ.invariants ≃ₗ[k] A.ρ.invariants where
  toFun x := ⟨x.1.1, fun g ↦ congrArg Subtype.val (x.2 (QuotientGroup.mk g))⟩
  invFun y := ⟨⟨y.1, fun s ↦ y.2 s.1⟩, fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H g => exact Subtype.ext (y.2 g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Underlying carrier evaluation of `invariantsQuotientToInvariantsEquiv`. -/
theorem coe_invariantsQuotientToInvariantsEquiv_apply (A : Rep.{u} k G) (S : Subgroup G)
    [S.Normal] (x : (A.quotientToInvariants S).ρ.invariants) :
    (invariantsQuotientToInvariantsEquiv A S x : A.V) = x.1.1 :=
  rfl

/-- Underlying carrier evaluation of `invariantsQuotientToInvariantsEquiv.symm`. -/
theorem coe_invariantsQuotientToInvariantsEquiv_symm_apply (A : Rep.{u} k G) (S : Subgroup G)
    [S.Normal] (y : A.ρ.invariants) :
    (((invariantsQuotientToInvariantsEquiv A S).symm y :
      (A.quotientToInvariants S).ρ.invariants).1 : A.V) = y.1 :=
  rfl

/-- Ambient quotient norm submodule `N_{G ⧸ S}(A^S) ≤ A.V`, defined as the image in `A.V` of the
norm range of `A.quotientToInvariants S`. -/
noncomputable def quotientNormSubmodule (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] : Submodule k A.V :=
  (LinearMap.range (A.quotientToInvariants S).ρ.norm).map
    (Representation.invariants (A.ρ.comp S.subtype)).subtype

/-- Membership in `quotientNormSubmodule A S` means being the ambient value of `N_{G ⧸ S}(y)` for
some `S`-invariant vector `y ∈ A^S`. -/
@[scoped simp]
theorem mem_quotientNormSubmodule_iff (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] (a : A.V) :
    a ∈ quotientNormSubmodule A S ↔
      ∃ y : Representation.invariants (A.ρ.comp S.subtype),
        ((A.quotientToInvariants S).ρ.norm y : A.V) = a := by
  rw [quotientNormSubmodule, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(A.quotientToInvariants S).ρ.norm y, ⟨y, rfl⟩, rfl⟩

/-- Every ambient quotient norm `N_{G ⧸ S}(y)` (`y ∈ A^S`) is `G`-invariant, so
`quotientNormSubmodule A S ≤ A.ρ.invariants`. -/
theorem quotientNormSubmodule_le_invariants (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] :
    quotientNormSubmodule A S ≤ A.ρ.invariants := by
  intro a ha g
  obtain ⟨y, rfl⟩ := (mem_quotientNormSubmodule_iff A S a).1 ha
  exact congrArg Subtype.val
    (Representation.self_norm_apply (A.quotientToInvariants S).ρ (QuotientGroup.mk g) y)

/-- Canonical `k`-linear isomorphism
`Ker(N_{G ⧸ S}) / Im(ρ(g) - id) ≃ₗ[k] H¹(G ⧸ S, A^S)` induced by the odd periodic-resolution
projection at a generator `g` of `G ⧸ S`. -/
noncomputable def cyclicQuotientH1Equiv (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] (g : G ⧸ S) (hg : ∀ x : G ⧸ S, x ∈ Subgroup.zpowers g) :
    (LinearMap.ker (A.quotientToInvariants S).ρ.norm ⧸
      (LinearMap.range ((A.quotientToInvariants S).ρ g - LinearMap.id)).submoduleOf
        (LinearMap.ker (A.quotientToInvariants S).ρ.norm)) ≃ₗ[k]
      groupCohomology (A.quotientToInvariants S) 1 := by
  have hcyc : IsCyclic (G ⧸ S) := ⟨g, fun x ↦ Subgroup.mem_zpowers_iff.1 (hg x)⟩
  let π₁ : LinearMap.ker (A.quotientToInvariants S).ρ.norm →ₗ[k]
      groupCohomology (A.quotientToInvariants S) 1 :=
    (Rep.FiniteCyclicGroup.groupCohomologyπOdd
      (A.quotientToInvariants S) g hg 1 odd_one).hom
  have hsurj : Function.Surjective π₁ :=
    Rep.FiniteCyclicGroup.groupCohomologyπOdd_surjective
      (A.quotientToInvariants S) g hg 1 odd_one
  have hker :
      (LinearMap.range ((A.quotientToInvariants S).ρ g - LinearMap.id)).submoduleOf
        (LinearMap.ker (A.quotientToInvariants S).ρ.norm) = LinearMap.ker π₁ := by
    ext x
    rw [Submodule.submoduleOf, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker]
    exact (Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff
      (A.quotientToInvariants S) g hg 1 odd_one x).symm
  exact (Submodule.quotEquivOfEq _ _ hker).trans (π₁.quotKerEquivOfSurjective hsurj)

/-- Evaluation of `cyclicQuotientH1Equiv` on the quotient class of `x ∈ Ker(N_{G ⧸ S})`. -/
theorem cyclicQuotientH1Equiv_mk (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] [IsCyclic (G ⧸ S)] (g : G ⧸ S)
    (hg : ∀ x : G ⧸ S, x ∈ Subgroup.zpowers g)
    (x : LinearMap.ker (A.quotientToInvariants S).ρ.norm) :
    cyclicQuotientH1Equiv A S g hg (Submodule.Quotient.mk x) =
      Rep.FiniteCyclicGroup.groupCohomologyπOdd (A.quotientToInvariants S) g hg 1 odd_one x :=
  rfl

/-- Unconditional `k`-linear isomorphism between `H¹(G ⧸ S, A^S)` and the degree-`1` restriction
kernel `Ker(res : H¹(G, A) → H¹(S, A))`. -/
noncomputable def quotientH1EquivKerResH1 (A : Rep.{u} k G) (S : Subgroup G) [S.Normal] :
    groupCohomology (A.quotientToInvariants S) 1 ≃ₗ[k]
      LinearMap.ker (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 1).hom := by
  have hinj : Function.Injective (groupCohomology.H1InfRes A S).f.hom :=
    (ModuleCat.mono_iff_injective (groupCohomology.H1InfRes A S).f).1 inferInstance
  have hexact : LinearMap.range (groupCohomology.H1InfRes A S).f.hom =
      LinearMap.ker (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 1).hom :=
    (groupCohomology.H1InfRes_exact A S).moduleCat_range_eq_ker
  exact (LinearEquiv.ofInjective (groupCohomology.H1InfRes A S).f.hom hinj).trans
    (LinearEquiv.ofEq _ _ hexact)

/-- Canonical `k`-linear isomorphism between `Ker(N_{G ⧸ S}) / Im(ρ(g) - id)` and the degree-`1`
restriction kernel `Ker(res : H¹(G, A) → H¹(S, A))`. -/
noncomputable def cyclicQuotientKerResH1Equiv (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] (g : G ⧸ S) (hg : ∀ x : G ⧸ S, x ∈ Subgroup.zpowers g) :
    (LinearMap.ker (A.quotientToInvariants S).ρ.norm ⧸
      (LinearMap.range ((A.quotientToInvariants S).ρ g - LinearMap.id)).submoduleOf
        (LinearMap.ker (A.quotientToInvariants S).ρ.norm)) ≃ₗ[k]
      LinearMap.ker (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 1).hom :=
  (cyclicQuotientH1Equiv A S g hg).trans (quotientH1EquivKerResH1 A S)

/-- When `H¹(S, A) = 0`, inflation `H¹(G ⧸ S, A^S) ⟶ H¹(G, A)` is an isomorphism, identifying
`Ker(N_{G ⧸ S}) / Im(ρ(g) - id)` with the full first cohomology module `H¹(G, A)`. -/
noncomputable def cyclicQuotientH1FullEquiv (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] (g : G ⧸ S) (hg : ∀ x : G ⧸ S, x ∈ Subgroup.zpowers g)
    (h1 : IsZero (groupCohomology (Rep.res S.subtype A) 1)) :
    (LinearMap.ker (A.quotientToInvariants S).ρ.norm ⧸
      (LinearMap.range ((A.quotientToInvariants S).ρ g - LinearMap.id)).submoduleOf
        (LinearMap.ker (A.quotientToInvariants S).ρ.norm)) ≃ₗ[k]
      groupCohomology A 1 := by
  have hiso : IsIso (groupCohomology.HInfRes A S 1).f :=
    TauCeti.groupCohomology.isIso_HInfRes_f A 0 fun i hi ↦ by
      obtain rfl : i = 0 := Nat.le_zero.1 hi
      exact h1
  exact (cyclicQuotientH1Equiv A S g hg).trans
    (asIso (groupCohomology.HInfRes A S 1).f).toLinearEquiv

/-- Canonical `k`-linear isomorphism
`A^G / N_{G ⧸ S}(A^S) ≃ₗ[k] H²(G ⧸ S, A^S)` induced by the even periodic-resolution projection
at a generator `g` of `G ⧸ S`. -/
noncomputable def cyclicQuotientH2Equiv (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] (g : G ⧸ S) (hg : ∀ x : G ⧸ S, x ∈ Subgroup.zpowers g) :
    (A.ρ.invariants ⧸ (quotientNormSubmodule A S).submoduleOf A.ρ.invariants) ≃ₗ[k]
      groupCohomology (A.quotientToInvariants S) 2 := by
  have hcyc : IsCyclic (G ⧸ S) := ⟨g, fun x ↦ Subgroup.mem_zpowers_iff.1 (hg x)⟩
  let π₂ : LinearMap.ker
      (Rep.applyAsHom (A.quotientToInvariants S) g -
        𝟙 (A.quotientToInvariants S)).hom.toLinearMap →ₗ[k]
      groupCohomology (A.quotientToInvariants S) 2 :=
    (Rep.FiniteCyclicGroup.groupCohomologyπEven
      (A.quotientToInvariants S) g hg 2 even_two).hom
  have hsurj : Function.Surjective π₂ :=
    Rep.FiniteCyclicGroup.groupCohomologyπEven_surjective
      (A.quotientToInvariants S) g hg 2 even_two
  let e : A.ρ.invariants ≃ₗ[k]
      LinearMap.ker
        (Rep.applyAsHom (A.quotientToInvariants S) g -
          𝟙 (A.quotientToInvariants S)).hom.toLinearMap :=
    (invariantsQuotientToInvariantsEquiv A S).symm.trans
      (LinearEquiv.ofEq _ _ (by
        simpa [Rep.sub_hom, Rep.applyAsHom] using
          Rep.FiniteCyclicGroup.invariants_eq_ker_apply_sub (A.quotientToInvariants S) g hg))
  have hsub :
      Submodule.map (e : A.ρ.invariants →ₗ[k] _)
        ((quotientNormSubmodule A S).submoduleOf A.ρ.invariants) = LinearMap.ker π₂ := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [Submodule.submoduleOf, SetLike.mem_coe, Submodule.mem_comap, Submodule.coe_subtype,
        mem_quotientNormSubmodule_iff] at ha
      obtain ⟨y, hy⟩ := ha
      rw [LinearMap.mem_ker]
      exact (Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff
        (A.quotientToInvariants S) g hg 2 even_two (e a)).2 ⟨y, Subtype.ext hy⟩
    · intro hz
      rw [LinearMap.mem_ker] at hz
      obtain ⟨y, hy⟩ := (Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff
        (A.quotientToInvariants S) g hg 2 even_two z).1 hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      rw [Submodule.submoduleOf, SetLike.mem_coe, Submodule.mem_comap, Submodule.coe_subtype,
        mem_quotientNormSubmodule_iff]
      exact ⟨y, congrArg Subtype.val hy⟩
  exact (Submodule.Quotient.equiv _ _ e hsub).trans (π₂.quotKerEquivOfSurjective hsurj)

/-- Evaluation of `cyclicQuotientH2Equiv` on the coset of `a ∈ A^G`. -/
theorem cyclicQuotientH2Equiv_mk (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] [IsCyclic (G ⧸ S)] (g : G ⧸ S)
    (hg : ∀ x : G ⧸ S, x ∈ Subgroup.zpowers g) (a : A.ρ.invariants) :
    cyclicQuotientH2Equiv A S g hg (Submodule.Quotient.mk a) =
      Rep.FiniteCyclicGroup.groupCohomologyπEven (A.quotientToInvariants S) g hg 2 even_two
        ⟨⟨a.1, fun s ↦ a.2 s.1⟩, by
          rw [LinearMap.mem_ker]
          induction g using QuotientGroup.induction_on with
          | H g₀ => exact Subtype.ext (sub_eq_zero.2 (a.2 g₀))⟩ := by
  refine congrArg
    (Rep.FiniteCyclicGroup.groupCohomologyπEven (A.quotientToInvariants S) g hg 2 even_two) ?_
  exact Subtype.ext (Subtype.ext rfl)

/-- Under `H¹(S, A) = 0`, inflation `H²(G ⧸ S, A^S) ⟶ H²(G, A)` is a monomorphism with exact image
`Ker(res : H²(G, A) → H²(S, A))`. -/
theorem mono_and_exact_HInfRes_two (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    (h1 : IsZero (groupCohomology (Rep.res S.subtype A) 1)) :
    Mono (groupCohomology.HInfRes A S 2).f ∧
      LinearMap.range (groupCohomology.HInfRes A S 2).f.hom =
        LinearMap.ker (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 2).hom := by
  have hhyp : ∀ i < 1, IsZero (groupCohomology (Rep.res S.subtype A) (i + 1)) := by
    intro i hi
    obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
    exact h1
  exact ⟨TauCeti.groupCohomology.mono_HInfRes_f A 1 hhyp,
    (TauCeti.groupCohomology.HInfRes_exact A 1 hhyp).moduleCat_range_eq_ker⟩

/-- Under `H¹(S, A) = 0`, the degree-`2` restriction kernel `Ker(res : H²(G, A) → H²(S, A))` is
canonically `k`-linearly isomorphic to the Tate norm coinvariants `A^G / N_{G ⧸ S}(A^S)`. -/
noncomputable def cyclicQuotientKerResH2Equiv (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] (g : G ⧸ S) (hg : ∀ x : G ⧸ S, x ∈ Subgroup.zpowers g)
    (h1 : IsZero (groupCohomology (Rep.res S.subtype A) 1)) :
    (A.ρ.invariants ⧸ (quotientNormSubmodule A S).submoduleOf A.ρ.invariants) ≃ₗ[k]
      LinearMap.ker (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 2).hom := by
  obtain ⟨hmono, hexact⟩ := mono_and_exact_HInfRes_two A S h1
  have hinj : Function.Injective (groupCohomology.HInfRes A S 2).f.hom :=
    (ModuleCat.mono_iff_injective (groupCohomology.HInfRes A S 2).f).1 hmono
  exact (cyclicQuotientH2Equiv A S g hg).trans
    ((LinearEquiv.ofInjective (groupCohomology.HInfRes A S 2).f.hom hinj).trans
      (LinearEquiv.ofEq _ _ hexact))

/-- When both `H¹(S, A) = 0` and `H²(S, A) = 0`, inflation identifies the Tate norm coinvariants
`A^G / N_{G ⧸ S}(A^S)` with the full second cohomology module `H²(G, A)`. -/
noncomputable def cyclicQuotientH2FullEquiv (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] (g : G ⧸ S) (hg : ∀ x : G ⧸ S, x ∈ Subgroup.zpowers g)
    (h1 : IsZero (groupCohomology (Rep.res S.subtype A) 1))
    (h2 : IsZero (groupCohomology (Rep.res S.subtype A) 2)) :
    (A.ρ.invariants ⧸ (quotientNormSubmodule A S).submoduleOf A.ρ.invariants) ≃ₗ[k]
      groupCohomology A 2 := by
  have hiso : IsIso (groupCohomology.HInfRes A S 2).f :=
    TauCeti.groupCohomology.isIso_HInfRes_f A 1 fun i hi ↦ by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
      · exact h1
      · exact h2
  exact (cyclicQuotientH2Equiv A S g hg).trans
    (asIso (groupCohomology.HInfRes A S 2).f).toLinearEquiv

end CyclicQuotientDescent

/-! ### Section 2: Herbrand Quotient Exactness and Degree-1 / Degree-2 Cardinality Bounds -/

section HerbrandQuotientExactness

variable {k G : Type u} [CommRing k] [Group G]

/-- Unconditional cardinality identity `|H¹(G ⧸ S, A^S)| = |Ker(N_{G ⧸ S}) / Im(ρ(g) - id)|` for a
generator `g` of `G ⧸ S`. -/
theorem natCard_h1_quotient_eq_normKerQuot (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] (g : G ⧸ S) (hg : ∀ x : G ⧸ S, x ∈ Subgroup.zpowers g) :
    Nat.card (groupCohomology (A.quotientToInvariants S) 1) =
      Nat.card (LinearMap.ker (A.quotientToInvariants S).ρ.norm ⧸
        (LinearMap.range ((A.quotientToInvariants S).ρ g - LinearMap.id)).submoduleOf
          (LinearMap.ker (A.quotientToInvariants S).ρ.norm)) :=
  (Nat.card_congr (cyclicQuotientH1Equiv A S g hg).toEquiv).symm

/-- Unconditional cardinality identity `|H¹(G ⧸ S, A^S)| = |Ker(res : H¹(G, A) → H¹(S, A))|` for
any normal subgroup `S : Subgroup G`. -/
theorem natCard_h1_quotient_eq_ker_res_h1 (A : Rep.{u} k G) (S : Subgroup G) [S.Normal] :
    Nat.card (groupCohomology (A.quotientToInvariants S) 1) =
      Nat.card (LinearMap.ker (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 1).hom) :=
  Nat.card_congr (quotientH1EquivKerResH1 A S).toEquiv

/-- Unconditional degree-`1` lower divisibility: `|Ker(res : H¹(G, A) → H¹(S, A))|` divides
`Nat.card (groupCohomology A 1)`. -/
theorem natCard_ker_res_h1_dvd_h1 (A : Rep.{u} k G) (S : Subgroup G) :
    Nat.card (LinearMap.ker (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 1).hom) ∣
      Nat.card (groupCohomology A 1) :=
  AddSubgroup.card_dvd_of_injective (Submodule.subtype _).toAddMonoidHom Subtype.val_injective

/-- Unconditional degree-`1` upper divisibility: `Nat.card (groupCohomology A 1)` divides
`|Ker(res : H¹(G, A) → H¹(S, A))| * Nat.card (groupCohomology (Rep.res S.subtype A) 1)`. -/
theorem natCard_h1_dvd_ker_res_mul_res (A : Rep.{u} k G) (S : Subgroup G) [S.Normal] :
    Nat.card (groupCohomology A 1) ∣
      Nat.card (LinearMap.ker (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 1).hom) *
        Nat.card (groupCohomology (Rep.res S.subtype A) 1) := by
  rw [← natCard_h1_quotient_eq_ker_res_h1 A S]
  exact TauCeti.groupCohomology.natCard_groupCohomology_succ_dvd_mul A 0
    fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

/-- Unconditional two-sided bounds on `Nat.card (groupCohomology A 1)` when `H¹(G ⧸ S, A^S)` and
`H¹(S, A)` are finite. -/
theorem natCard_h1_two_sided_bounds (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Finite (groupCohomology (A.quotientToInvariants S) 1)]
    [Finite (groupCohomology (Rep.res S.subtype A) 1)] :
    Finite (groupCohomology A 1) ∧
      Nat.card (groupCohomology (A.quotientToInvariants S) 1) ≤
        Nat.card (groupCohomology A 1) ∧
      Nat.card (groupCohomology A 1) ≤
        Nat.card (groupCohomology (A.quotientToInvariants S) 1) *
          Nat.card (groupCohomology (Rep.res S.subtype A) 1) := by
  have hdvd_lo : Nat.card (groupCohomology (A.quotientToInvariants S) 1) ∣
      Nat.card (groupCohomology A 1) := by
    rw [natCard_h1_quotient_eq_ker_res_h1 A S]
    exact natCard_ker_res_h1_dvd_h1 A S
  have hdvd_up : Nat.card (groupCohomology A 1) ∣
      Nat.card (groupCohomology (A.quotientToInvariants S) 1) *
        Nat.card (groupCohomology (Rep.res S.subtype A) 1) :=
    TauCeti.groupCohomology.natCard_groupCohomology_succ_dvd_mul A 0
      fun _ hi ↦ absurd hi (Nat.not_lt_zero _)
  have hpos_prod : 0 < Nat.card (groupCohomology (A.quotientToInvariants S) 1) *
      Nat.card (groupCohomology (Rep.res S.subtype A) 1) :=
    Nat.mul_pos Nat.card_pos Nat.card_pos
  have hfin : Finite (groupCohomology A 1) := Nat.finite_of_card_ne_zero fun hzero ↦
    hpos_prod.ne' (eq_zero_of_zero_dvd (hzero ▸ hdvd_up))
  exact ⟨hfin, Nat.le_of_dvd Nat.card_pos hdvd_lo, Nat.le_of_dvd hpos_prod hdvd_up⟩

/-- Unconditional cardinality identity `|H²(G ⧸ S, A^S)| = |A^G / N_{G ⧸ S}(A^S)|` for any finite
cyclic quotient `G ⧸ S` (independent of generator choice). -/
theorem natCard_h2_quotient_eq_normCoinvariants (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] [IsCyclic (G ⧸ S)] :
    Nat.card (groupCohomology (A.quotientToInvariants S) 2) =
      Nat.card (A.ρ.invariants ⧸ (quotientNormSubmodule A S).submoduleOf A.ρ.invariants) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G ⧸ S)
  exact (Nat.card_congr
    (cyclicQuotientH2Equiv A S g (fun x ↦ Subgroup.mem_zpowers_iff.2 (hg x))).toEquiv).symm

/-- Lower cardinality divisibility: when `H¹(S, A) = 0` and `G ⧸ S` is finite cyclic, the
cardinality of `A^G / N_{G ⧸ S}(A^S)` divides `Nat.card (groupCohomology A 2)`. -/
theorem natCard_normCoinvariants_dvd_h2 (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] [IsCyclic (G ⧸ S)]
    (h1 : IsZero (groupCohomology (Rep.res S.subtype A) 1)) :
    Nat.card (A.ρ.invariants ⧸ (quotientNormSubmodule A S).submoduleOf A.ρ.invariants) ∣
      Nat.card (groupCohomology A 2) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G ⧸ S)
  let e := cyclicQuotientKerResH2Equiv A S g (fun x ↦ Subgroup.mem_zpowers_iff.2 (hg x)) h1
  let ι : (A.ρ.invariants ⧸ (quotientNormSubmodule A S).submoduleOf A.ρ.invariants) →+
      groupCohomology A 2 :=
    (Submodule.subtype _).toAddMonoidHom.comp e.toAddEquiv.toAddMonoidHom
  exact AddSubgroup.card_dvd_of_injective ι (Subtype.val_injective.comp e.injective)

/-- Upper cardinality divisibility: when `H¹(S, A) = 0` and `G ⧸ S` is finite cyclic,
`Nat.card (groupCohomology A 2)` divides
`Nat.card (A^G / N_{G ⧸ S}(A^S)) * Nat.card (groupCohomology (Rep.res S.subtype A) 2)`. -/
theorem natCard_h2_dvd_normCoinvariants_mul_res (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] [IsCyclic (G ⧸ S)]
    (h1 : IsZero (groupCohomology (Rep.res S.subtype A) 1)) :
    Nat.card (groupCohomology A 2) ∣
      Nat.card (A.ρ.invariants ⧸ (quotientNormSubmodule A S).submoduleOf A.ρ.invariants) *
        Nat.card (groupCohomology (Rep.res S.subtype A) 2) := by
  rw [← natCard_h2_quotient_eq_normCoinvariants A S]
  refine TauCeti.groupCohomology.natCard_groupCohomology_succ_dvd_mul A 1 fun i hi ↦ ?_
  obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
  exact h1

/-- Explicit two-sided cardinality bounds on `Nat.card (groupCohomology A 2)` when `G ⧸ S` is
finite cyclic, `H¹(S, A) = 0`, and both `A^G / N_{G ⧸ S}(A^S)` and `H²(S, A)` are finite. -/
theorem natCard_h2_two_sided_bounds (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] [IsCyclic (G ⧸ S)]
    [Finite (A.ρ.invariants ⧸ (quotientNormSubmodule A S).submoduleOf A.ρ.invariants)]
    [Finite (groupCohomology (Rep.res S.subtype A) 2)]
    (h1 : IsZero (groupCohomology (Rep.res S.subtype A) 1)) :
    Finite (groupCohomology A 2) ∧
      Nat.card (A.ρ.invariants ⧸ (quotientNormSubmodule A S).submoduleOf A.ρ.invariants) ≤
        Nat.card (groupCohomology A 2) ∧
      Nat.card (groupCohomology A 2) ≤
        Nat.card (A.ρ.invariants ⧸ (quotientNormSubmodule A S).submoduleOf A.ρ.invariants) *
          Nat.card (groupCohomology (Rep.res S.subtype A) 2) := by
  have hdvd_up := natCard_h2_dvd_normCoinvariants_mul_res A S h1
  have hdvd_lo := natCard_normCoinvariants_dvd_h2 A S h1
  have hpos_prod :
      0 < Nat.card (A.ρ.invariants ⧸ (quotientNormSubmodule A S).submoduleOf A.ρ.invariants) *
        Nat.card (groupCohomology (Rep.res S.subtype A) 2) :=
    Nat.mul_pos Nat.card_pos Nat.card_pos
  have hfin : Finite (groupCohomology A 2) := Nat.finite_of_card_ne_zero fun hzero ↦
    hpos_prod.ne' (eq_zero_of_zero_dvd (hzero ▸ hdvd_up))
  exact ⟨hfin, Nat.le_of_dvd Nat.card_pos hdvd_lo, Nat.le_of_dvd hpos_prod hdvd_up⟩

/-- Herbrand ratio identity for a cyclic quotient `G ⧸ S`: `h(G ⧸ S, A^S)` equals the rational
ratio `|A^G / N_{G ⧸ S}(A^S)| / |Ker(res : H¹(G, A) → H¹(S, A))|`. -/
theorem herbrandQuotient_quotientToInvariants_eq_div (A : Rep.{u} k G) (S : Subgroup G)
    [S.Normal] [Fintype (G ⧸ S)] [IsCyclic (G ⧸ S)] :
    TauCeti.TateCohomology.herbrandQuotient (A.quotientToInvariants S) =
      (Nat.card (A.ρ.invariants ⧸ (quotientNormSubmodule A S).submoduleOf A.ρ.invariants) : ℚ) /
        Nat.card
          (LinearMap.ker (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 1).hom) := by
  rw [TauCeti.TateCohomology.herbrandQuotient_eq_natCard_H2_div_natCard_H1
    (A.quotientToInvariants S)]
  change (Nat.card (groupCohomology (A.quotientToInvariants S) 2) : ℚ) /
      Nat.card (groupCohomology (A.quotientToInvariants S) 1) = _
  rw [natCard_h2_quotient_eq_normCoinvariants A S, natCard_h1_quotient_eq_ker_res_h1 A S]

/-- Under `H¹(S, A) = 0`, the Herbrand quotient `h(G ⧸ S, A^S)` equals
`|A^G / N_{G ⧸ S}(A^S)| / |H¹(G, A)|`. -/
theorem herbrandQuotient_quotientToInvariants_eq_div_h1 (A : Rep.{u} k G) (S : Subgroup G)
    [S.Normal] [Fintype (G ⧸ S)] [IsCyclic (G ⧸ S)]
    (h1 : IsZero (groupCohomology (Rep.res S.subtype A) 1)) :
    TauCeti.TateCohomology.herbrandQuotient (A.quotientToInvariants S) =
      (Nat.card (A.ρ.invariants ⧸ (quotientNormSubmodule A S).submoduleOf A.ρ.invariants) : ℚ) /
        Nat.card (groupCohomology A 1) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G ⧸ S)
  have hg' : ∀ x : G ⧸ S, x ∈ Subgroup.zpowers g := fun x ↦ Subgroup.mem_zpowers_iff.2 (hg x)
  have hcard1 : Nat.card (groupCohomology (A.quotientToInvariants S) 1) =
      Nat.card (groupCohomology A 1) :=
    Nat.card_congr ((cyclicQuotientH1Equiv A S g hg').symm.trans
      (cyclicQuotientH1FullEquiv A S g hg' h1)).toEquiv
  rw [TauCeti.TateCohomology.herbrandQuotient_eq_natCard_H2_div_natCard_H1
    (A.quotientToInvariants S)]
  change (Nat.card (groupCohomology (A.quotientToInvariants S) 2) : ℚ) /
      Nat.card (groupCohomology (A.quotientToInvariants S) 1) = _
  rw [natCard_h2_quotient_eq_normCoinvariants A S, hcard1]

/-- Hilbert-90 Herbrand specialization: when `H¹(G, A) = 0` (without requiring `H¹(S, A) = 0`),
injectivity of degree-`1` inflation forces `H¹(G ⧸ S, A^S) = 0`, so `h(G ⧸ S, A^S)` equals the
Tate norm coinvariant order `|A^G / N_{G ⧸ S}(A^S)|`. -/
theorem herbrandQuotient_quotientToInvariants_eq_normCoinvariants_of_isZero_h1
    (A : Rep.{u} k G) (S : Subgroup G) [S.Normal] [Fintype (G ⧸ S)] [IsCyclic (G ⧸ S)]
    (hG1 : IsZero (groupCohomology A 1)) :
    TauCeti.TateCohomology.herbrandQuotient (A.quotientToInvariants S) =
      Nat.card (A.ρ.invariants ⧸ (quotientNormSubmodule A S).submoduleOf A.ρ.invariants) := by
  have hinj : Function.Injective (groupCohomology.H1InfRes A S).f.hom :=
    (ModuleCat.mono_iff_injective (groupCohomology.H1InfRes A S).f).1 inferInstance
  have hsubG : Subsingleton (groupCohomology.H1InfRes A S).X₂ :=
    ModuleCat.subsingleton_of_isZero hG1
  have hsubQ : Subsingleton (groupCohomology.H1 (A.quotientToInvariants S)) :=
    hinj.subsingleton
  rw [TauCeti.TateCohomology.herbrandQuotient_eq_natCard_H2 (A.quotientToInvariants S)]
  change (Nat.card (groupCohomology (A.quotientToInvariants S) 2) : ℚ) = _
  rw [natCard_h2_quotient_eq_normCoinvariants A S]

/-- Finite-invariant Herbrand equality: when `A^S` is finite and `G ⧸ S` is finite cyclic,
`|H²(G ⧸ S, A^S)| = |H¹(G ⧸ S, A^S)|`. -/
theorem natCard_h2_quotient_eq_h1_quotient_of_finite (A : Rep.{u} k G) (S : Subgroup G)
    [S.Normal] [Finite (G ⧸ S)] [IsCyclic (G ⧸ S)] [Finite (A.quotientToInvariants S)] :
    Nat.card (groupCohomology (A.quotientToInvariants S) 2) =
      Nat.card (groupCohomology (A.quotientToInvariants S) 1) := by
  cases nonempty_fintype (G ⧸ S)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G ⧸ S)
  have hg' : ∀ x : G ⧸ S, x ∈ Subgroup.zpowers g := fun x ↦ Subgroup.mem_zpowers_iff.2 (hg x)
  have hfin_ker : Finite (LinearMap.ker (A.quotientToInvariants S).ρ.norm) := Subtype.finite
  have hfin_quot : Finite (LinearMap.ker (A.quotientToInvariants S).ρ.norm ⧸
      (LinearMap.range ((A.quotientToInvariants S).ρ g - LinearMap.id)).submoduleOf
        (LinearMap.ker (A.quotientToInvariants S).ρ.norm)) :=
    Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  have hfin_h1 : Finite (groupCohomology (A.quotientToInvariants S) 1) :=
    Finite.of_equiv _ (cyclicQuotientH1Equiv A S g hg').toEquiv
  have hne : (Nat.card (groupCohomology.H1 (A.quotientToInvariants S)) : ℚ) ≠ 0 := by
    change (Nat.card (groupCohomology (A.quotientToInvariants S) 1) : ℚ) ≠ 0
    exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hrat : (Nat.card (groupCohomology.H2 (A.quotientToInvariants S)) : ℚ) /
      Nat.card (groupCohomology.H1 (A.quotientToInvariants S)) = 1 := by
    rw [← TauCeti.TateCohomology.herbrandQuotient_eq_natCard_H2_div_natCard_H1,
      TauCeti.TateCohomology.herbrandQuotient_eq_one_of_finite]
  exact Nat.cast_injective ((div_eq_one_iff_eq hne).1 hrat)

/-- Finite-invariant Herbrand equality for restriction kernels: when `A^S` is finite and `G ⧸ S` is
finite cyclic, `|A^G / N_{G ⧸ S}(A^S)| = |Ker(res : H¹(G, A) → H¹(S, A))|`. -/
theorem natCard_normCoinvariants_eq_ker_res_h1_of_finite (A : Rep.{u} k G) (S : Subgroup G)
    [S.Normal] [Fintype (G ⧸ S)] [IsCyclic (G ⧸ S)] [Finite (A.quotientToInvariants S)] :
    Nat.card (A.ρ.invariants ⧸ (quotientNormSubmodule A S).submoduleOf A.ρ.invariants) =
      Nat.card (LinearMap.ker (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 1).hom) := by
  rw [← natCard_h2_quotient_eq_normCoinvariants A S,
    ← natCard_h1_quotient_eq_ker_res_h1 A S,
    natCard_h2_quotient_eq_h1_quotient_of_finite A S]

/-- When `A^S` is finite, `G ⧸ S` is finite cyclic, and `H¹(S, A) = 0`, `|H¹(G, A)|` equals the
Tate norm coinvariant cardinality `|A^G / N_{G ⧸ S}(A^S)|`. -/
theorem natCard_h1_eq_normCoinvariants_of_finite (A : Rep.{u} k G) (S : Subgroup G)
    [S.Normal] [Fintype (G ⧸ S)] [IsCyclic (G ⧸ S)] [Finite (A.quotientToInvariants S)]
    (h1 : IsZero (groupCohomology (Rep.res S.subtype A) 1)) :
    Nat.card (groupCohomology A 1) =
      Nat.card (A.ρ.invariants ⧸ (quotientNormSubmodule A S).submoduleOf A.ρ.invariants) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G ⧸ S)
  have hg' : ∀ x : G ⧸ S, x ∈ Subgroup.zpowers g := fun x ↦ Subgroup.mem_zpowers_iff.2 (hg x)
  calc
    Nat.card (groupCohomology A 1) =
        Nat.card (groupCohomology (A.quotientToInvariants S) 1) :=
      (Nat.card_congr ((cyclicQuotientH1Equiv A S g hg').symm.trans
        (cyclicQuotientH1FullEquiv A S g hg' h1)).toEquiv).symm
    _ = Nat.card (groupCohomology (A.quotientToInvariants S) 2) :=
      (natCard_h2_quotient_eq_h1_quotient_of_finite A S).symm
    _ = Nat.card (A.ρ.invariants ⧸ (quotientNormSubmodule A S).submoduleOf A.ρ.invariants) :=
      natCard_h2_quotient_eq_normCoinvariants A S

/-- Herbrand lower `H¹`-to-`H²` divisibility: when `A^S` is finite, `G ⧸ S` is finite cyclic, and
`H¹(S, A) = 0`, `Nat.card (groupCohomology A 1)` divides `Nat.card (groupCohomology A 2)`. -/
theorem natCard_h1_dvd_h2_of_finite (A : Rep.{u} k G) (S : Subgroup G)
    [S.Normal] [Finite (G ⧸ S)] [IsCyclic (G ⧸ S)] [Finite (A.quotientToInvariants S)]
    (h1 : IsZero (groupCohomology (Rep.res S.subtype A) 1)) :
    Nat.card (groupCohomology A 1) ∣ Nat.card (groupCohomology A 2) := by
  cases nonempty_fintype (G ⧸ S)
  rw [natCard_h1_eq_normCoinvariants_of_finite A S h1]
  exact natCard_normCoinvariants_dvd_h2 A S h1

/-- Herbrand upper `H²` divisibility: when `A^S` is finite, `G ⧸ S` is finite cyclic, and
`H¹(S, A) = 0`, `Nat.card (groupCohomology A 2)` divides
`Nat.card (groupCohomology A 1) * Nat.card (groupCohomology (Rep.res S.subtype A) 2)`. -/
theorem natCard_h2_dvd_h1_mul_res_of_finite (A : Rep.{u} k G) (S : Subgroup G)
    [S.Normal] [Finite (G ⧸ S)] [IsCyclic (G ⧸ S)] [Finite (A.quotientToInvariants S)]
    (h1 : IsZero (groupCohomology (Rep.res S.subtype A) 1)) :
    Nat.card (groupCohomology A 2) ∣
      Nat.card (groupCohomology A 1) * Nat.card (groupCohomology (Rep.res S.subtype A) 2) := by
  cases nonempty_fintype (G ⧸ S)
  rw [natCard_h1_eq_normCoinvariants_of_finite A S h1]
  exact natCard_h2_dvd_normCoinvariants_mul_res A S h1

/-- Herbrand two-sided `H²` bounds in terms of `|H¹(G, A)|` when `A^S` and `H²(S, A)` are finite
and `H¹(S, A) = 0`. -/
theorem natCard_h2_two_sided_bounds_of_finite_invariants (A : Rep.{u} k G) (S : Subgroup G)
    [S.Normal] [Finite (G ⧸ S)] [IsCyclic (G ⧸ S)] [Finite (A.quotientToInvariants S)]
    [Finite (groupCohomology (Rep.res S.subtype A) 2)]
    (h1 : IsZero (groupCohomology (Rep.res S.subtype A) 1)) :
    Finite (groupCohomology A 2) ∧
      Nat.card (groupCohomology A 1) ≤ Nat.card (groupCohomology A 2) ∧
      Nat.card (groupCohomology A 2) ≤
        Nat.card (groupCohomology A 1) * Nat.card (groupCohomology (Rep.res S.subtype A) 2) := by
  cases nonempty_fintype (G ⧸ S)
  have hfin_inv : Finite A.ρ.invariants :=
    Finite.of_equiv _ (invariantsQuotientToInvariantsEquiv A S).toEquiv
  have hfin_quot : Finite
      (A.ρ.invariants ⧸ (quotientNormSubmodule A S).submoduleOf A.ρ.invariants) :=
    Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  rw [natCard_h1_eq_normCoinvariants_of_finite A S h1]
  exact natCard_h2_two_sided_bounds A S h1

end HerbrandQuotientExactness

/-! ### Section 3: Conjugation Action and Prime-to-Order Tame Descent -/

section TameDescent

variable {k G : Type u} [CommRing k] [Group G]

/-- Compatible-pair intertwining morphism for inverse conjugation `s ↦ g⁻¹ s g` on a normal
subgroup `S` and `A.ρ g` on coefficients. -/
noncomputable def conjResHom (A : Rep.{u} k G) (S : Subgroup G) [S.Normal] (g : G) :
    Rep.res (MulAut.conjNormal (H := S) g⁻¹).toMonoidHom (Rep.res S.subtype A) ⟶
      Rep.res S.subtype A :=
  Rep.ofHom ⟨A.ρ g, fun s ↦ LinearMap.ext fun a ↦ by
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
      MulEquiv.coe_toMonoidHom, MulAut.conjNormal_apply, inv_inv, ← mul_apply_eq_comp, ← map_mul]
    congr 2
    group⟩

/-- Underlying linear action of `conjResHom A S g` is `A.ρ g`. -/
theorem conjResHom_hom_apply (A : Rep.{u} k G) (S : Subgroup G) [S.Normal] (g : G) (a : A.V) :
    (conjResHom A S g).hom a = A.ρ g a :=
  rfl

/-- Conjugation representation of `G` on `H^q(S, A)` (`groupCohomology (Rep.res S.subtype A) q`)
induced by `g ↦ (s ↦ g⁻¹ s g, A.ρ g)`. -/
noncomputable def conjCohomologyRepresentation (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    (q : ℕ) : Representation k G (groupCohomology (Rep.res S.subtype A) q) where
  toFun g := (groupCohomology.map (MulAut.conjNormal (H := S) g⁻¹).toMonoidHom
    (conjResHom A S g) q).hom
  map_one' := by
    have hmap :
        groupCohomology.map (MulAut.conjNormal (H := S) (1 : G)⁻¹).toMonoidHom
          (conjResHom A S 1) q =
        groupCohomology.map (A := Rep.res S.subtype A) (B := Rep.res S.subtype A)
          (MonoidHom.id S) (𝟙 (Rep.res S.subtype A)) q := by
      refine groupCohomology.map_congr ?_ ?_ q
      · ext s
        simp
      · ext a
        change A.ρ 1 a = a
        simp
    rw [hmap, groupCohomology.map_id]
    rfl
  map_mul' g h := by
    have hmap :
        groupCohomology.map (MulAut.conjNormal (H := S) (g * h)⁻¹).toMonoidHom
          (conjResHom A S (g * h)) q =
        groupCohomology.map (MulAut.conjNormal (H := S) h⁻¹).toMonoidHom (conjResHom A S h) q ≫
          groupCohomology.map (MulAut.conjNormal (H := S) g⁻¹).toMonoidHom
            (conjResHom A S g) q := by
      rw [← groupCohomology.map_comp]
      refine groupCohomology.map_congr ?_ ?_ q
      · ext s
        simp [mul_assoc]
      · ext a
        change A.ρ (g * h) a = A.ρ g (A.ρ h a)
        rw [map_mul, mul_apply_eq_comp]
    rw [hmap, ModuleCat.hom_comp, ← Module.End.mul_eq_comp]

/-- Pointwise evaluation of `conjCohomologyRepresentation`. -/
@[scoped simp]
theorem conjCohomologyRepresentation_apply (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    (q : ℕ) (g : G) (x : groupCohomology (Rep.res S.subtype A) q) :
    conjCohomologyRepresentation A S q g x =
      (groupCohomology.map (MulAut.conjNormal (H := S) g⁻¹).toMonoidHom
        (conjResHom A S g) q).hom x :=
  rfl

private lemma cocycle_conj_sub_eq (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    (c : groupCohomology.cocycles₁ (Rep.res S.subtype A)) (s₀ s : S) :
    A.ρ (s₀ : G) (c (MulAut.conjNormal (H := S) (s₀ : G)⁻¹ s)) - c s =
      A.ρ (s : G) (c s₀) - c s₀ := by
  have hc := (groupCohomology.mem_cocycles₁_iff c).1 c.2
  have hleft := hc s₀ (MulAut.conjNormal (H := S) (s₀ : G)⁻¹ s)
  have hprod : s₀ * MulAut.conjNormal (H := S) (s₀ : G)⁻¹ s = s * s₀ := by
    ext
    simp [mul_assoc]
  rw [hprod] at hleft
  have heq : A.ρ (s₀ : G) (c (MulAut.conjNormal (H := S) (s₀ : G)⁻¹ s)) + c s₀ =
      A.ρ (s : G) (c s₀) + c s := hleft.symm.trans (hc s s₀)
  exact sub_eq_sub_iff_add_eq_add.2 (by simpa [add_comm] using heq)

/-- Inner automorphisms from `s₀ ∈ S` act trivially on `H¹(S, A)`: conjugating a `1`-cocycle `c`
by `s₀` shifts `c` by the coboundary `d₀₁ (c s₀)`. -/
theorem conjCohomologyRepresentation_one_mem_eq_self (A : Rep.{u} k G) (S : Subgroup G)
    [S.Normal] (s₀ : S) (x : groupCohomology (Rep.res S.subtype A) 1) :
    conjCohomologyRepresentation A S 1 (s₀ : G) x = x := by
  induction x using groupCohomology.H1_induction_on (A := Rep.res S.subtype A) with
  | h c =>
    change (groupCohomology.map (MulAut.conjNormal (H := S) (s₀ : G)⁻¹).toMonoidHom
        (conjResHom A S s₀) 1) (groupCohomology.H1π (Rep.res S.subtype A) c) =
      groupCohomology.H1π (Rep.res S.subtype A) c
    rw [groupCohomology.H1π_comp_map_apply, groupCohomology.H1π_eq_iff]
    exact ⟨c s₀, funext fun s ↦ (cocycle_conj_sub_eq A S c s₀ s).symm⟩

/-- Residual `G ⧸ S`-representation on `H¹(S, A)` descended from `conjCohomologyRepresentation`
along `S ≤ ker`. -/
noncomputable def h1QuotientRep (A : Rep.{u} k G) (S : Subgroup G) [S.Normal] :
    Rep.{u} k (G ⧸ S) :=
  Rep.of (QuotientGroup.lift S (conjCohomologyRepresentation A S 1) fun s hs ↦
    LinearMap.ext fun x ↦ conjCohomologyRepresentation_one_mem_eq_self A S ⟨s, hs⟩ x)

/-- Coset action of `h1QuotientRep A S` on `H¹(S, A)`. -/
@[scoped simp]
theorem h1QuotientRep_ρ_mk_apply (A : Rep.{u} k G) (S : Subgroup G) [S.Normal] (g : G)
    (x : groupCohomology (Rep.res S.subtype A) 1) :
    (h1QuotientRep A S).ρ (QuotientGroup.mk g) x =
      conjCohomologyRepresentation A S 1 g x :=
  rfl

/-- Unconditionally on `k`, the image of restriction `H¹(G, A) → H¹(S, A)` is contained in the
conjugation-invariant submodule `(h1QuotientRep A S).ρ.invariants` (`H¹(S, A)^{G ⧸ S}`). -/
theorem range_restriction_h1_le_invariants (A : Rep.{u} k G) (S : Subgroup G) [S.Normal] :
    LinearMap.range (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 1).hom ≤
      (h1QuotientRep A S).ρ.invariants := by
  rintro _ ⟨x, rfl⟩ q
  induction q using QuotientGroup.induction_on with
  | H g =>
    induction x using groupCohomology.H1_induction_on (A := A) with
    | h c =>
      change (groupCohomology.map (MulAut.conjNormal (H := S) g⁻¹).toMonoidHom
          (conjResHom A S g) 1)
          ((groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 1)
            (groupCohomology.H1π A c)) =
        (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 1)
          (groupCohomology.H1π A c)
      rw [groupCohomology.H1π_comp_map_apply, groupCohomology.H1π_comp_map_apply,
        groupCohomology.H1π_eq_iff]
      refine ⟨c g, funext fun s ↦ ?_⟩
      have hc := (groupCohomology.mem_cocycles₁_iff c).1 c.2
      have hleft := hc g ((MulAut.conjNormal (H := S) g⁻¹ s : S) : G)
      have hprod : g * ((MulAut.conjNormal (H := S) g⁻¹ s : S) : G) = (s : G) * g := by
        simp [mul_assoc]
      rw [hprod] at hleft
      change A.ρ (s : G) (c g) - c g =
        A.ρ g (c ((MulAut.conjNormal (H := S) g⁻¹ s : S) : G)) - c (s : G)
      have heq : A.ρ g (c ((MulAut.conjNormal (H := S) g⁻¹ s : S) : G)) + c g =
          A.ρ (s : G) (c g) + c (s : G) := hleft.symm.trans (hc (s : G) g)
      exact (sub_eq_sub_iff_add_eq_add.2 (by simpa [add_comm] using heq)).symm

/-- Positive-degree cohomology of the quotient representation `A^S` vanishes whenever `|G ⧸ S|` is
invertible in `k`: `H^{q+1}(G ⧸ S, A^S) = 0` for all `q : ℕ`. -/
theorem isZero_quotientToInvariants_succ (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] [Invertible (Fintype.card (G ⧸ S) : k)] (q : ℕ) :
    IsZero (groupCohomology (A.quotientToInvariants S) (q + 1)) := by
  have hunit : IsUnit (Nat.card (G ⧸ S) : k) := by
    rw [Nat.card_eq_fintype_card]
    exact isUnit_of_invertible (Fintype.card (G ⧸ S) : k)
  have hsub : Subsingleton (groupCohomology (A.quotientToInvariants S) (q + 1)) :=
    groupCohomology.subsingleton_of_isUnit_natCard (A.quotientToInvariants S) hunit q
  exact ModuleCat.isZero_of_subsingleton _

/-- Prime-to-order invertibility in the `ℓ ≠ p` regime: when `|H ⧸ S| = p ^ n` and `p ≠ ℓ` are
primes, `Fintype.card (H ⧸ S)` is invertible in `ZMod (ℓ ^ m)`. -/
@[instance_reducible]
noncomputable def invertibleCardQuotientZModPrimePow {H : Type*} [Group H]
    {S : Subgroup H} [Fintype (H ⧸ S)]
    {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ) {n : ℕ} (m : ℕ)
    (hcard : Fintype.card (H ⧸ S) = p ^ n) :
    Invertible (Fintype.card (H ⧸ S) : ZMod (ℓ ^ m)) := by
  have hcop : (Fintype.card (H ⧸ S)).Coprime (ℓ ^ m) := by
    rw [hcard]
    exact ((hp.coprime_iff_not_dvd.2 fun hdvd ↦
      hpℓ ((Nat.prime_dvd_prime_iff_eq hp hℓ).1 hdvd)).pow_left n).pow_right m
  let u : (ZMod (ℓ ^ m))ˣ := ZMod.unitOfCoprime (Fintype.card (H ⧸ S)) hcop
  exact
    { invOf := ↑u⁻¹
      invOf_mul_self := Units.inv_mul u
      mul_invOf_self := Units.mul_inv u }

/-- Specialization of `isZero_quotientToInvariants_succ` to `k = ZMod (ℓ ^ m)` when
`|H ⧸ S| = p ^ n` with distinct primes `p ≠ ℓ`. -/
theorem isZero_quotientToInvariants_succ_zmod_prime_pow {H : Type} [Group H] {p ℓ m n : ℕ}
    (hp : p.Prime) (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ)
    (A : Rep (ZMod (ℓ ^ m)) H) (S : Subgroup H) [S.Normal] [Fintype (H ⧸ S)]
    (hcard : Fintype.card (H ⧸ S) = p ^ n) (q : ℕ) :
    IsZero (groupCohomology (A.quotientToInvariants S) (q + 1)) := by
  have hinv : Invertible (Fintype.card (H ⧸ S) : ZMod (ℓ ^ m)) :=
    invertibleCardQuotientZModPrimePow hp hℓ hpℓ m hcard
  exact isZero_quotientToInvariants_succ A S q

/-- When `|G ⧸ S|` is invertible in `k`, restriction `H¹(G, A) → H¹(S, A)` is injective. -/
theorem restriction_h1_injective_of_invertible (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] [Invertible (Fintype.card (G ⧸ S) : k)] :
    Function.Injective (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 1).hom := by
  have hz : IsZero (groupCohomology (A.quotientToInvariants S) 1) :=
    isZero_quotientToInvariants_succ A S 0
  have hmono : Mono (groupCohomology.H1InfRes A S).g :=
    (groupCohomology.H1InfRes_exact A S).mono_g (hz.eq_of_src _ _)
  exact (ModuleCat.mono_iff_injective (groupCohomology.H1InfRes A S).g).1 hmono

/-- Cochain-averaging surjectivity onto `H¹(S, A)^{G ⧸ S}`: when `|G ⧸ S|` is invertible in `k`,
every `G ⧸ S`-invariant class in `H¹(S, A)` is the restriction of a class in `H¹(G, A)`. -/
theorem exists_restriction_h1_eq_of_mem_invariants (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] [Invertible (Fintype.card (G ⧸ S) : k)]
    {y : groupCohomology (Rep.res S.subtype A) 1} (hy : y ∈ (h1QuotientRep A S).ρ.invariants) :
    ∃ x : groupCohomology A 1,
      (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 1).hom x = y := by
  classical
  induction y using groupCohomology.H1_induction_on (A := Rep.res S.subtype A) with
  | h c =>
    have hc := (groupCohomology.mem_cocycles₁_iff c).1 c.2
    have hconj_all (q : G ⧸ S) :
        ∃ b : A.V, ∀ s : S,
          A.ρ q.out (c (MulAut.conjNormal (H := S) q.out⁻¹ s)) - c s = A.ρ (s : G) b - b := by
      have hq := hy q
      rw [← QuotientGroup.out_eq' q] at hq
      change (groupCohomology.map (MulAut.conjNormal (H := S) q.out⁻¹).toMonoidHom
          (conjResHom A S q.out) 1) (groupCohomology.H1π (Rep.res S.subtype A) c) =
        groupCohomology.H1π (Rep.res S.subtype A) c at hq
      rw [groupCohomology.H1π_comp_map_apply, groupCohomology.H1π_eq_iff] at hq
      obtain ⟨b, hb⟩ := hq
      exact ⟨b, fun s ↦ (congrFun hb s).symm⟩
    have hs₁_mem : (1 : G ⧸ S).out ∈ S :=
      (QuotientGroup.eq_one_iff (1 : G ⧸ S).out).1 (QuotientGroup.out_eq' (1 : G ⧸ S))
    let s₁ : S := ⟨(1 : G ⧸ S).out, hs₁_mem⟩
    let b : G ⧸ S → A.V := fun q ↦
      if q = 1 then c s₁ else Classical.choose (hconj_all q)
    have hb (q : G ⧸ S) (s : S) :
        A.ρ q.out (c (MulAut.conjNormal (H := S) q.out⁻¹ s)) - c s =
          A.ρ (s : G) (b q) - b q := by
      by_cases hq1 : q = 1
      · subst hq1
        simp only [b, ↓reduceIte]
        exact cocycle_conj_sub_eq A S c s₁ s
      · simp only [b, hq1, ↓reduceIte]
        exact Classical.choose_spec (hconj_all q) s
    have hrem (g : G) : ((g : G ⧸ S).out)⁻¹ * g ∈ S :=
      QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : G ⧸ S))
    let f₀ : G → A.V := fun g ↦
      b (g : G ⧸ S) + A.ρ (g : G ⧸ S).out (c ⟨((g : G ⧸ S).out)⁻¹ * g, hrem g⟩)
    have hf₀_S (s : S) : f₀ (s : G) = c s := by
      have hmk : ((s : G) : G ⧸ S) = 1 := (QuotientGroup.eq_one_iff (s : G)).2 s.2
      have hsub :
          (⟨(((s : G) : G ⧸ S).out)⁻¹ * (s : G), hrem (s : G)⟩ : S) = s₁⁻¹ * s := by
        ext
        simp [s₁, hmk]
      simp only [f₀, hsub]
      rw [hmk]
      simp only [b, ↓reduceIte]
      have hmul := hc s₁ (s₁⁻¹ * s)
      rw [mul_inv_cancel_left] at hmul
      exact (hmul.trans (add_comm _ _)).symm
    have hf₀_mul_right (g : G) (s : S) : f₀ (g * (s : G)) = f₀ g + A.ρ g (c s) := by
      have hmk : ((g * (s : G) : G) : G ⧸ S) = (g : G ⧸ S) := by
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (s : G)).2 s.2, mul_one]
      have hsub :
          (⟨(((g * (s : G) : G) : G ⧸ S).out)⁻¹ * (g * (s : G)), hrem (g * (s : G))⟩ : S) =
            ⟨((g : G ⧸ S).out)⁻¹ * g, hrem g⟩ * s := by
        ext
        simp [hmk, mul_assoc]
      simp only [f₀, hsub]
      rw [hmk, hc, map_add]
      dsimp only [res_obj_ρ, MonoidHom.comp_apply, Subgroup.coe_subtype]
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
      abel
    have hf₀_mul_left (s : S) (x : G) : f₀ ((s : G) * x) = c s + A.ρ (s : G) (f₀ x) := by
      set q : G ⧸ S := (x : G ⧸ S)
      have hmk : (((s : G) * x : G) : G ⧸ S) = q := by
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (s : G)).2 s.2, one_mul]
      have hsub :
          (⟨((((s : G) * x : G) : G ⧸ S).out)⁻¹ * ((s : G) * x), hrem ((s : G) * x)⟩ : S) =
            MulAut.conjNormal (H := S) q.out⁻¹ s * ⟨q.out⁻¹ * x, hrem x⟩ := by
        ext
        simp [hmk, q, mul_assoc]
      simp only [f₀, hsub]
      rw [hmk, hc, map_add]
      dsimp only [res_obj_ρ, MonoidHom.comp_apply, Subgroup.coe_subtype]
      rw [← mul_apply_eq_comp, ← map_mul]
      have hconj_eq : q.out * ↑(MulAut.conjNormal (H := S) q.out⁻¹ s) = (s : G) * q.out := by
        simp [mul_assoc]
      rw [hconj_eq, map_add, ← mul_apply_eq_comp, ← map_mul, eq_add_of_sub_eq (hb q s)]
      abel
    let u : G × G → A.V := (groupCohomology.d₁₂ A).hom f₀
    have hu_cocycle : ∀ g₁ g₂ g₃ : G,
        A.ρ g₁ (u (g₂, g₃)) - u (g₁ * g₂, g₃) + u (g₁, g₂ * g₃) - u (g₁, g₂) = 0 :=
      (groupCohomology.mem_cocycles₂_def u).1 (groupCohomology.d₁₂_apply_mem_cocycles₂ f₀)
    have hu_right (g : G) (s : S) : u (g, (s : G)) = 0 := by
      change A.ρ g (f₀ (s : G)) - f₀ (g * (s : G)) + f₀ g = 0
      rw [hf₀_S, hf₀_mul_right]
      abel
    have hu_left (s : S) (x : G) : u ((s : G), x) = 0 := by
      change A.ρ (s : G) (f₀ x) - f₀ ((s : G) * x) + f₀ (s : G) = 0
      rw [hf₀_S, hf₀_mul_left]
      abel
    have hu_mul_snd (g y : G) (s : S) : u (g, y * (s : G)) = u (g, y) := by
      have hc2 := hu_cocycle g y (s : G)
      rw [hu_right y s, hu_right (g * y) s, map_zero, sub_zero, zero_add, sub_eq_zero] at hc2
      exact hc2
    let δf : G → A.V := fun g ↦ ⅟(Fintype.card (G ⧸ S) : k) • ∑ r : G ⧸ S, u (g, r.out)
    have hδf_S (s : S) : δf (s : G) = 0 := by
      simp only [δf, hu_left s, Finset.sum_const_zero, smul_zero]
    have hd_δf (g h : G) : (groupCohomology.d₁₂ A).hom δf (g, h) = u (g, h) := by
      change A.ρ g (δf h) - δf (g * h) + δf g = u (g, h)
      simp only [δf, map_smul, map_sum, ← smul_sub, ← smul_add, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      have hshift : ∑ r : G ⧸ S, u (g, r.out) = ∑ r : G ⧸ S, u (g, h * r.out) := by
        refine (Equiv.sum_comp (Equiv.mulLeft (h : G ⧸ S))
          (fun q : G ⧸ S ↦ u (g, q.out))).symm.trans ?_
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hcoset : (((h : G ⧸ S) * r).out)⁻¹ * (h * r.out) ∈ S := by
          refine QuotientGroup.eq.1 ?_
          rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq']
        have hrewrite :
            h * r.out = ((h : G ⧸ S) * r).out *
              (⟨(((h : G ⧸ S) * r).out)⁻¹ * (h * r.out), hcoset⟩ : S) := by
          simp
        conv_rhs => rw [hrewrite]
        exact (hu_mul_snd g (((h : G ⧸ S) * r).out) _).symm
      conv_lhs =>
        arg 2
        arg 2
        intro r
        rw [show A.ρ g (u (h, r.out)) - u (g * h, r.out) + u (g, r.out) =
          (A.ρ g (u (h, r.out)) - u (g * h, r.out) + u (g, h * r.out)) +
            (u (g, r.out) - u (g, h * r.out)) by abel]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hshift, sub_self, add_zero]
      have hterm (r : G ⧸ S) :
          A.ρ g (u (h, r.out)) - u (g * h, r.out) + u (g, h * r.out) = u (g, h) :=
        sub_eq_zero.1 (hu_cocycle g h r.out)
      simp only [hterm, Finset.sum_const, Finset.card_univ,
        ← Nat.cast_smul_eq_nsmul k (Fintype.card (G ⧸ S)), smul_smul, invOf_mul_self, one_smul]
    let f : G → A.V := f₀ - δf
    have hf_cocycle : f ∈ groupCohomology.cocycles₁ A := by
      rw [groupCohomology.cocycles₁, LinearMap.mem_ker, map_sub]
      funext ⟨g, h⟩
      exact sub_eq_zero.2 (hd_δf g h).symm
    refine ⟨groupCohomology.H1π A ⟨f, hf_cocycle⟩, ?_⟩
    change (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 1)
        (groupCohomology.H1π A ⟨f, hf_cocycle⟩) =
      groupCohomology.H1π (Rep.res S.subtype A) c
    rw [groupCohomology.H1π_comp_map_apply]
    congr 1
    ext s
    change f₀ (s : G) - δf (s : G) = c s
    rw [hf₀_S s, hδf_S s, sub_zero]

/-- Canonical `k`-linear tame descent isomorphism `H¹(G, A) ≃ₗ[k] H¹(S, A)^{G ⧸ S}` when
`|G ⧸ S|` is invertible in `k`. -/
noncomputable def tameRestrictionH1Equiv (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] [Invertible (Fintype.card (G ⧸ S) : k)] :
    groupCohomology A 1 ≃ₗ[k] (h1QuotientRep A S).ρ.invariants := by
  let resMap :=
    ((groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 1).hom).codRestrict
      (h1QuotientRep A S).ρ.invariants
      fun x ↦ range_restriction_h1_le_invariants A S ⟨x, rfl⟩
  refine LinearEquiv.ofBijective resMap ⟨?_, ?_⟩
  · intro x₁ x₂ hx
    exact restriction_h1_injective_of_invertible A S (congrArg Subtype.val hx)
  · intro y
    obtain ⟨x, hx⟩ := exists_restriction_h1_eq_of_mem_invariants A S y.2
    exact ⟨x, Subtype.ext hx⟩

/-- Underlying evaluation of `tameRestrictionH1Equiv` is restriction `H¹(G, A) → H¹(S, A)`. -/
theorem coe_tameRestrictionH1Equiv_apply (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] [Invertible (Fintype.card (G ⧸ S) : k)] (x : groupCohomology A 1) :
    Subtype.val (tameRestrictionH1Equiv A S x) =
      (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 1).hom x :=
  rfl

/-- `ℓ ≠ p` prime-power specialization of `tameRestrictionH1Equiv`: when `|H ⧸ S| = p ^ n` and
`k = ZMod (ℓ ^ m)` for distinct primes `p ≠ ℓ`, `H¹(H, A) ≃ₗ[ZMod (ℓ ^ m)] H¹(S, A)^{H ⧸ S}`. -/
noncomputable def tameRestrictionH1EquivZModPrimePow {H : Type} [Group H] {p ℓ m n : ℕ}
    (hp : p.Prime) (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ)
    (A : Rep (ZMod (ℓ ^ m)) H) (S : Subgroup H) [S.Normal] [Fintype (H ⧸ S)]
    (hcard : Fintype.card (H ⧸ S) = p ^ n) :
    groupCohomology A 1 ≃ₗ[ZMod (ℓ ^ m)] (h1QuotientRep A S).ρ.invariants := by
  have hinv : Invertible (Fintype.card (H ⧸ S) : ZMod (ℓ ^ m)) :=
    invertibleCardQuotientZModPrimePow hp hℓ hpℓ m hcard
  exact tameRestrictionH1Equiv A S

/-- Higher-degree tame restriction injectivity: when `|G ⧸ S|` is invertible in `k` and
`H^{i+1}(S, A) = 0` for all `i < q`, restriction `H^{q+1}(G, A) ⟶ H^{q+1}(S, A)` is a
monomorphism. -/
theorem mono_restriction_succ_of_invertible (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] [Invertible (Fintype.card (G ⧸ S) : k)] (q : ℕ)
    (hS : ∀ i < q, IsZero (groupCohomology (Rep.res S.subtype A) (i + 1))) :
    Mono (groupCohomology.HInfRes A S (q + 1)).g ∧
      Function.Injective (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) (q + 1)).hom := by
  have hz : IsZero (groupCohomology (A.quotientToInvariants S) (q + 1)) :=
    isZero_quotientToInvariants_succ A S q
  have hmono : Mono (groupCohomology.HInfRes A S (q + 1)).g :=
    (TauCeti.groupCohomology.HInfRes_exact A q hS).mono_g (hz.eq_of_src _ _)
  exact ⟨hmono, (ModuleCat.mono_iff_injective (groupCohomology.HInfRes A S (q + 1)).g).1 hmono⟩

/-- Degree-`2` tame restriction injectivity: when `|G ⧸ S|` is invertible in `k` and
`H¹(S, A) = 0`, restriction `H²(G, A) ⟶ H²(S, A)` is a monomorphism. -/
theorem mono_restriction_two_of_invertible (A : Rep.{u} k G) (S : Subgroup G) [S.Normal]
    [Fintype (G ⧸ S)] [Invertible (Fintype.card (G ⧸ S) : k)]
    (h1 : IsZero (groupCohomology (Rep.res S.subtype A) 1)) :
    Mono (groupCohomology.HInfRes A S 2).g ∧
      Function.Injective (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 2).hom := by
  refine mono_restriction_succ_of_invertible A S 1 fun i hi ↦ ?_
  obtain rfl : i = 0 := Nat.lt_one_iff.1 hi
  exact h1

/-- `ℓ ≠ p` prime-power specialization of `mono_restriction_two_of_invertible`: when
`|H ⧸ S| = p ^ n` and `k = ZMod (ℓ ^ m)` for distinct primes `p ≠ ℓ`, restriction
`H²(H, A) ⟶ H²(S, A)` is injective whenever `H¹(S, A) = 0`. -/
theorem mono_restriction_two_zmod_prime_pow {H : Type} [Group H] {p ℓ m n : ℕ}
    (hp : p.Prime) (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ)
    (A : Rep (ZMod (ℓ ^ m)) H) (S : Subgroup H) [S.Normal] [Fintype (H ⧸ S)]
    (hcard : Fintype.card (H ⧸ S) = p ^ n)
    (h1 : IsZero (groupCohomology (Rep.res S.subtype A) 1)) :
    Mono (groupCohomology.HInfRes A S 2).g ∧
      Function.Injective (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 2).hom := by
  have hinv : Invertible (Fintype.card (H ⧸ S) : ZMod (ℓ ^ m)) :=
    invertibleCardQuotientZModPrimePow hp hℓ hpℓ m hcard
  exact mono_restriction_two_of_invertible A S h1

end TameDescent

end EtaleCohomology.TowerDescent
