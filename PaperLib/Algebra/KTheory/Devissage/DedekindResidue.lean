module

public import PaperLib.Algebra.KTheory.Determinant.LocalEuclidean
public import PaperLib.Algebra.KTheory.Devissage.Core
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.DirectSum.Finsupp
public import Mathlib.Algebra.Module.DedekindDomain
public import Mathlib.RingTheory.DedekindDomain.Factorization

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Category.ModuleCat.Finrank

/-!
# Dedekind Domains, Residue Fields, and the Low-Degree Localization Sequence

For a Dedekind domain `R` with fraction field `K = FractionRing R` and height-one prime spectrum
`HeightOneSpectrum R`, this module develops the algebraic and categorical ingredients of Quillen's
dévissage and low-degree localization exact sequence (Quillen 1973, §5; Srinivas 1996, Ch. 4;
Weibel 2013, Ch. V, §6, Corollary 6.9.2):

1. **Residue fields and direct sum of residue `K₀`-groups**:
   * Maximality `isMaximal_heightOneSpectrum` and local `Field (R ⧸ v.asIdeal)` structure
     `residueField` for every `v : HeightOneSpectrum R`.
   * Residue-rank isomorphism `residueFieldK0EquivInt : K₀(R ⧸ v.asIdeal) ≃+ ℤ` and direct-sum
     divisor identification
     `directSumResidueK0EquivFinsupp : (⨁ v, K₀(R ⧸ v.asIdeal)) ≃+ (HeightOneSpectrum R →₀ ℤ)`.
2. **Unique factorization of invertible fractional submodules**:
   * Canonical group isomorphism
     `fractionalIdealUnitsEquivDivisor : (Submodule R (FractionRing R))ˣ ≃*
       Multiplicative (HeightOneSpectrum R →₀ ℤ)` valid uniformly whether `IsField R` holds or
     `¬ IsField R` holds, together with explicit characterizations in both cases and the
     residue-`K₀` transport `submoduleUnitsEquivResidueK0`.
3. **Quillen–Dedekind boundary homomorphism and unconditional low-degree exactness**:
   * Boundary map `dedekindBoundaryHom : K₁(FractionRing R) →* Multiplicative (⨁ v, K₀(R ⧸ v))`,
     divisor-to-Picard map `dedekindDivisorToPicHom`, and generic rank `dedekindGenericRankHom`.
   * Exactness at every spot: `ker(K₁(R) → K₁(K)) = SpecialK1 R`, unconditional exactness
     `Function.MulExact (AlgebraicK1.map (algebraMap R K)) (dedekindBoundaryHom R)` at `K₁(K)`,
     exactness `Function.MulExact (dedekindBoundaryHom R) (dedekindDivisorToPicHom R)` at
     `⨁ v, K₀(R ⧸ v)`, surjectivity onto `CommRing.Pic R`, and split surjectivity on `K₀(K)`.
4. **Primary torsion decomposition and finite residue-field filtrations**:
   * Object property `isPrimeResidueTorsionObj R` of modules annihilated by a height-one prime,
     prime-power induction `hasFiniteSubcatFiltration_of_prime_pow_annihilator`, primary torsion
     splitting `isInternal_prime_power_torsion_dedekind`, and finite dévissage filtration
     `hasFiniteSubcatFiltration_of_isTorsion` for every finitely generated torsion `R`-module.
5. **Arithmetic specialization to `ℤ ↪ ℚ`**:
   * Triviality of `ker(K₁(ℤ) → K₁(ℚ))`, surjectivity of `dedekindBoundaryHom ℤ` and
     `dedekindRatBoundaryHom`, explicit evaluation at `2 ∈ ℚˣ` (`twoPrimeInt`), and
     `nontrivial_multiplicativeDirectSumResidueK0Int`.

## Main declarations

* `Algebra.KTheory.DedekindResidue.residueField`
* `Algebra.KTheory.DedekindResidue.residueFieldK0EquivInt`
* `Algebra.KTheory.DedekindResidue.directSumResidueK0EquivFinsupp`
* `Algebra.KTheory.DedekindResidue.fractionalIdealUnitsEquivDivisor`
* `Algebra.KTheory.DedekindResidue.submoduleUnitsEquivResidueK0`
* `Algebra.KTheory.DedekindResidue.dedekindBoundaryHom`
* `Algebra.KTheory.DedekindResidue.dedekindDivisorToPicHom`
* `Algebra.KTheory.DedekindResidue.dedekindGenericRankHom`
* `Algebra.KTheory.DedekindResidue.mulExact_map_dedekindBoundaryHom`
* `Algebra.KTheory.DedekindResidue.mulExact_dedekindBoundaryHom_dedekindDivisorToPicHom`
* `Algebra.KTheory.DedekindResidue.surjective_dedekindDivisorToPicHom`
* `Algebra.KTheory.DedekindResidue.surjective_k0Extend_fractionRing`
* `Algebra.KTheory.DedekindResidue.isPrimeResidueTorsionObj`
* `Algebra.KTheory.DedekindResidue.hasFiniteSubcatFiltration_of_isTorsion`
* `Algebra.KTheory.DedekindResidue.dedekindRatBoundaryHom`
* `Algebra.KTheory.DedekindResidue.dedekindRatBoundaryHom_two_ne_one`
-/

public section

noncomputable section

namespace PaperLib.Algebra.KTheory.DedekindResidue

open CategoryTheory IsDedekindDomain Algebra.KTheory
open scoped DirectSum nonZeroDivisors

universe u

private theorem essentiallySmall_finiteProjectiveFullSubcategory (S : Type u) [Ring S] :
    CategoryTheory.EssentiallySmall.{u} (TauCeti.finiteProjectiveModules S).FullSubcategory :=
  inferInstance

local instance instEssentiallySmallFiniteProjectiveLocal (S : Type u) [Ring S] :
    CategoryTheory.EssentiallySmall.{u} (TauCeti.finiteProjectiveModules S).FullSubcategory :=
  essentiallySmall_finiteProjectiveFullSubcategory S

/-! ### 1. Residue Fields and Direct Sum of Residue `K₀`-Groups -/

section ResidueFieldsAndDirectSum

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

/-- Every height-one prime ideal `v : HeightOneSpectrum R` of a Dedekind domain `R` is maximal. -/
theorem isMaximal_heightOneSpectrum (v : HeightOneSpectrum R) : v.asIdeal.IsMaximal :=
  v.isMaximal

/-- Field structure on the residue ring `R ⧸ v.asIdeal` at a height-one prime `v` of a Dedekind
domain `R`, kept scoped via `attribute [local instance]` rather than registered globally. -/
@[expose, instance_reducible]
def residueField (v : HeightOneSpectrum R) : Field (R ⧸ v.asIdeal) :=
  Ideal.Quotient.field v.asIdeal

attribute [local instance] residueField

/-- Canonical rank isomorphism `K₀(R ⧸ v.asIdeal) ≃+ ℤ` for the residue field at a height-one
prime `v : HeightOneSpectrum R`, sending `[V]` to its `R ⧸ v.asIdeal`-dimension. -/
def residueFieldK0EquivInt (v : HeightOneSpectrum R) :
    TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure (R ⧸ v.asIdeal)) ≃+ ℤ :=
  TauCeti.projectiveFinrankEquivOfLocalRing (R ⧸ v.asIdeal)

@[simp]
theorem residueFieldK0EquivInt_of (v : HeightOneSpectrum R)
    (P : (TauCeti.finiteProjectiveModules (R ⧸ v.asIdeal)).FullSubcategory) :
    residueFieldK0EquivInt v (TauCeti.ExactK0.of.{u, u, u + 1} P) =
      (Module.finrank (R ⧸ v.asIdeal) P.obj : ℤ) :=
  TauCeti.projectiveFinrankEquivOfLocalRing_of (R ⧸ v.asIdeal) P

theorem residueFieldK0EquivInt_freeUnitObj (v : HeightOneSpectrum R) :
    residueFieldK0EquivInt v
        (TauCeti.ExactK0.of.{u, u, u + 1} (TauCeti.freeUnitObj (R ⧸ v.asIdeal))) = 1 := by
  rw [residueFieldK0EquivInt_of, TauCeti.freeUnitObj_obj, ModuleCat.finrank_of_self, Nat.cast_one]

@[simp]
theorem residueFieldK0EquivInt_symm_apply (v : HeightOneSpectrum R) (m : ℤ) :
    (residueFieldK0EquivInt v).symm m = TauCeti.freeClassHom (R ⧸ v.asIdeal) m :=
  TauCeti.projectiveFinrankEquivOfLocalRing_symm_apply (R ⧸ v.asIdeal) m

/-- Componentwise additive equivalence of direct sums induced by a family `∀ i, α i ≃+ β i`. -/
def directSumCongrRight {ι : Type*} {α β : ι → Type*}
    [∀ i, AddCommMonoid (α i)] [∀ i, AddCommMonoid (β i)] (e : ∀ i, α i ≃+ β i) :
    (⨁ i, α i) ≃+ (⨁ i, β i) :=
  AddMonoidHom.toAddEquiv
    (DirectSum.map fun i ↦ (e i).toAddMonoidHom)
    (DirectSum.map fun i ↦ (e i).symm.toAddMonoidHom)
    (by
      ext x i
      simp only [AddMonoidHom.comp_apply, DirectSum.map_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.symm_apply_apply, AddMonoidHom.id_apply])
    (by
      ext y i
      simp only [AddMonoidHom.comp_apply, DirectSum.map_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.apply_symm_apply, AddMonoidHom.id_apply])

variable (R) in
/-- Canonical additive equivalence identifying the direct sum of residue-field `K₀`-groups over
`HeightOneSpectrum R` with the divisor group `HeightOneSpectrum R →₀ ℤ`. -/
def directSumResidueK0EquivFinsupp :
    (⨁ v : HeightOneSpectrum R,
        TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure (R ⧸ v.asIdeal))) ≃+
      (HeightOneSpectrum R →₀ ℤ) :=
  (directSumCongrRight (fun v : HeightOneSpectrum R ↦ residueFieldK0EquivInt v)).trans
    (@finsuppLEquivDirectSum ℤ ℤ _ _ _ (HeightOneSpectrum R)
      (Classical.decEq (HeightOneSpectrum R))).symm.toAddEquiv

@[simp]
theorem directSumResidueK0EquivFinsupp_apply
    (x : ⨁ v : HeightOneSpectrum R,
      TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure (R ⧸ v.asIdeal)))
    (v : HeightOneSpectrum R) :
    directSumResidueK0EquivFinsupp R x v = residueFieldK0EquivInt v (x v) := by
  let eDS := @finsuppLEquivDirectSum ℤ ℤ _ _ _ (HeightOneSpectrum R)
    (Classical.decEq (HeightOneSpectrum R))
  change (eDS.symm
    (directSumCongrRight (fun w : HeightOneSpectrum R ↦ residueFieldK0EquivInt w) x)) v = _
  have h := eDS.apply_symm_apply
    (directSumCongrRight (fun w : HeightOneSpectrum R ↦ residueFieldK0EquivInt w) x)
  exact (congrArg (fun g : ⨁ _ : HeightOneSpectrum R, ℤ ↦ g v) h).trans
    (DirectSum.map_apply (fun w : HeightOneSpectrum R ↦ (residueFieldK0EquivInt w).toAddMonoidHom)
      v x)

@[simp]
theorem directSumResidueK0EquivFinsupp_symm_apply (f : HeightOneSpectrum R →₀ ℤ)
    (v : HeightOneSpectrum R) :
    (directSumResidueK0EquivFinsupp R).symm f v = (residueFieldK0EquivInt v).symm (f v) := by
  apply (residueFieldK0EquivInt v).injective
  rw [← directSumResidueK0EquivFinsupp_apply, AddEquiv.apply_symm_apply,
    AddEquiv.apply_symm_apply]

end ResidueFieldsAndDirectSum

/-! ### 2. Divisor Group Identification for Invertible Fractional Submodules -/

section DivisorGroupEquiv

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

/-- A height-one prime ideal `v : HeightOneSpectrum R` viewed as a unit in the fractional ideal
semifield `FractionalIdeal R⁰ (FractionRing R)`. -/
def primeFractionalIdealUnit (v : HeightOneSpectrum R) :
    (FractionalIdeal R⁰ (FractionRing R))ˣ :=
  Units.mk0 (v.asIdeal : FractionalIdeal R⁰ (FractionRing R))
    (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)

@[simp]
theorem coe_primeFractionalIdealUnit (v : HeightOneSpectrum R) :
    (primeFractionalIdealUnit v : FractionalIdeal R⁰ (FractionRing R)) =
      (v.asIdeal : FractionalIdeal R⁰ (FractionRing R)) := by
  rfl

private theorem coe_zpow_primeFractionalIdealUnit (v : HeightOneSpectrum R) (n : ℤ) :
    ((primeFractionalIdealUnit v ^ n : (FractionalIdeal R⁰ (FractionRing R))ˣ) :
        FractionalIdeal R⁰ (FractionRing R)) =
      (v.asIdeal : FractionalIdeal R⁰ (FractionRing R)) ^ n := by
  simp only [Units.val_zpow_eq_zpow_val, coe_primeFractionalIdealUnit]

private theorem coe_finsuppProd_primeFractionalIdealUnit (e : HeightOneSpectrum R →₀ ℤ) :
    ((e.prod (fun v n ↦ primeFractionalIdealUnit v ^ n) :
        (FractionalIdeal R⁰ (FractionRing R))ˣ) : FractionalIdeal R⁰ (FractionRing R)) =
      e.prod (fun v n ↦ (v.asIdeal : FractionalIdeal R⁰ (FractionRing R)) ^ n) := by
  rw [Finsupp.prod, Finsupp.prod]
  change Units.coeHom (FractionalIdeal R⁰ (FractionRing R))
      (∏ v ∈ e.support, primeFractionalIdealUnit v ^ e v) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  exact coe_zpow_primeFractionalIdealUnit v (e v)

/-- Finitely supported valuation profile `v ↦ count (FractionRing R) v I` of an invertible
fractional ideal `I : (FractionalIdeal R⁰ (FractionRing R))ˣ`. -/
def fractionalIdealDivisorFinsupp (I : (FractionalIdeal R⁰ (FractionRing R))ˣ) :
    HeightOneSpectrum R →₀ ℤ :=
  Finsupp.onFinset
    (FractionalIdeal.finite_factors (I : FractionalIdeal R⁰ (FractionRing R))).toFinset
    (fun v ↦ FractionalIdeal.count (FractionRing R) v (I : FractionalIdeal R⁰ (FractionRing R)))
    (fun _ hv ↦
      (FractionalIdeal.finite_factors
        (I : FractionalIdeal R⁰ (FractionRing R))).mem_toFinset.mpr hv)

@[simp]
theorem fractionalIdealDivisorFinsupp_apply (I : (FractionalIdeal R⁰ (FractionRing R))ˣ)
    (v : HeightOneSpectrum R) :
    fractionalIdealDivisorFinsupp I v =
      FractionalIdeal.count (FractionRing R) v (I : FractionalIdeal R⁰ (FractionRing R)) := by
  rfl

variable (R) in
/-- Canonical multiplicative isomorphism `(FractionalIdeal R⁰ (FractionRing R))ˣ ≃*
Multiplicative (HeightOneSpectrum R →₀ ℤ)` induced by unique prime-ideal factorization. -/
def fractionalIdealUnitsEquivFinsupp :
    (FractionalIdeal R⁰ (FractionRing R))ˣ ≃* Multiplicative (HeightOneSpectrum R →₀ ℤ) where
  toFun I := Multiplicative.ofAdd (fractionalIdealDivisorFinsupp I)
  invFun d := (Multiplicative.toAdd d).prod (fun v n ↦ primeFractionalIdealUnit v ^ n)
  left_inv I := by
    apply Units.ext
    dsimp only
    rw [toAdd_ofAdd, coe_finsuppProd_primeFractionalIdealUnit]
    have hfin := FractionalIdeal.finprod_heightOneSpectrum_factorization'
      (R := R) (K := FractionRing R) I.ne_zero
    refine Eq.trans ?_ hfin
    rw [Finsupp.prod]
    symm
    refine finprod_eq_prod_of_mulSupport_subset _ (s := (fractionalIdealDivisorFinsupp I).support)
      fun v hv ↦ ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff, fractionalIdealDivisorFinsupp_apply]
    intro h0
    rw [Function.mem_mulSupport, h0, zpow_zero] at hv
    exact hv rfl
  right_inv d := by
    apply Multiplicative.toAdd.injective
    dsimp only
    rw [toAdd_ofAdd]
    ext v
    rw [fractionalIdealDivisorFinsupp_apply, coe_finsuppProd_primeFractionalIdealUnit]
    exact FractionalIdeal.count_finsuppProd (FractionRing R) v (Multiplicative.toAdd d)
  map_mul' I J := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
    ext v
    rw [Finsupp.add_apply, fractionalIdealDivisorFinsupp_apply,
      fractionalIdealDivisorFinsupp_apply, fractionalIdealDivisorFinsupp_apply, Units.val_mul]
    exact FractionalIdeal.count_mul (FractionRing R) v I.ne_zero J.ne_zero

variable (R) in
/-- Canonical multiplicative isomorphism `(Submodule R (FractionRing R))ˣ ≃*
Multiplicative (HeightOneSpectrum R →₀ ℤ)` identifying invertible `R`-submodules of
`FractionRing R` with finitely supported divisors on `HeightOneSpectrum R`. -/
def fractionalIdealUnitsEquivDivisor :
    (Submodule R (FractionRing R))ˣ ≃* Multiplicative (HeightOneSpectrum R →₀ ℤ) :=
  FractionalIdeal.unitsMulEquivSubmodule.symm.trans (fractionalIdealUnitsEquivFinsupp R)

@[simp]
theorem toAdd_fractionalIdealUnitsEquivDivisor_apply
    (I : (Submodule R (FractionRing R))ˣ) (v : HeightOneSpectrum R) :
    Multiplicative.toAdd (fractionalIdealUnitsEquivDivisor R I) v =
      FractionalIdeal.count (FractionRing R) v
        ((FractionalIdeal.unitsMulEquivSubmodule.symm I :
            (FractionalIdeal R⁰ (FractionRing R))ˣ) :
          FractionalIdeal R⁰ (FractionRing R)) := by
  change Multiplicative.toAdd
      (Multiplicative.ofAdd
        (fractionalIdealDivisorFinsupp (FractionalIdeal.unitsMulEquivSubmodule.symm I))) v = _
  rw [toAdd_ofAdd, fractionalIdealDivisorFinsupp_apply]

/-- Evaluating `fractionalIdealUnitsEquivDivisor R` on the invertible submodule attached to a
height-one prime `v : HeightOneSpectrum R` yields `Multiplicative.ofAdd (Finsupp.single v 1)`. -/
theorem fractionalIdealUnitsEquivDivisor_prime (v : HeightOneSpectrum R) :
    fractionalIdealUnitsEquivDivisor R
        (FractionalIdeal.unitsMulEquivSubmodule (primeFractionalIdealUnit v)) =
      Multiplicative.ofAdd (Finsupp.single v 1) := by
  classical
  apply Multiplicative.toAdd.injective
  ext w
  rw [toAdd_fractionalIdealUnitsEquivDivisor_apply, MulEquiv.symm_apply_apply,
    coe_primeFractionalIdealUnit, toAdd_ofAdd, Finsupp.single_apply,
    FractionalIdeal.count_maximal (FractionRing R) w v]

end DivisorGroupEquiv

section FieldHeightOne

variable {R : Type u} [CommRing R]

/-- When a commutative ring `R` is a field, its height-one prime spectrum `HeightOneSpectrum R` is
empty. -/
theorem isEmpty_heightOneSpectrum_of_isField (hR : IsField R) :
    IsEmpty (HeightOneSpectrum R) := by
  refine ⟨fun v ↦ ?_⟩
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  obtain ⟨y, hy⟩ := hR.mul_inv_cancel hx0
  have hunit : IsUnit x := isUnit_iff_exists_inv.mpr ⟨y, hy⟩
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal hx hunit)

end FieldHeightOne

section DivisorResidueBridge

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

/-- When a Dedekind domain `R` is a field, the group `(Submodule R (FractionRing R))ˣ` of
invertible `R`-submodules of `FractionRing R` is trivial. -/
theorem subsingleton_submoduleUnits_of_isField (hR : IsField R) :
    Subsingleton (Submodule R (FractionRing R))ˣ := by
  have _ : IsEmpty (HeightOneSpectrum R) := isEmpty_heightOneSpectrum_of_isField hR
  exact (fractionalIdealUnitsEquivDivisor R).toEquiv.subsingleton

/-- When a Dedekind domain `R` is not a field, `HeightOneSpectrum R` is nonempty. -/
theorem nonempty_heightOneSpectrum_of_not_isField (hR : ¬ IsField R) :
    Nonempty (HeightOneSpectrum R) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  exact ⟨⟨m, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm hR⟩⟩

variable (R) in
/-- Canonical multiplicative isomorphism identifying `(Submodule R (FractionRing R))ˣ` with
`Multiplicative (⨁ v : HeightOneSpectrum R, K₀(R ⧸ v.asIdeal))`. -/
def submoduleUnitsEquivResidueK0 :
    (Submodule R (FractionRing R))ˣ ≃*
      Multiplicative
        (⨁ v : HeightOneSpectrum R,
          TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure (R ⧸ v.asIdeal))) :=
  (fractionalIdealUnitsEquivDivisor R).trans
    (directSumResidueK0EquivFinsupp R).symm.toMultiplicative

end DivisorResidueBridge

/-! ### 3. Boundary Homomorphism and Low-Degree Localization Exactness -/

section DomainPrincipalUnits

variable {S : Type u} [CommRing S]

private lemma units_map_spanSingleton_eq_one_iff (u : (FractionRing S)ˣ) :
    Units.map (Submodule.spanSingleton S (A := FractionRing S)).toMonoidHom u = 1 ↔
      u ∈ (Units.map (algebraMap S (FractionRing S)).toMonoidHom).range := by
  constructor
  · intro hu
    have hu1 : Submodule.span S {(u : FractionRing S)} = (1 : Submodule S (FractionRing S)) :=
      congrArg Units.val hu
    have hinv :
        Units.map (Submodule.spanSingleton S (A := FractionRing S)).toMonoidHom u⁻¹ = 1 := by
      rw [map_inv, hu, inv_one]
    have hu2 : Submodule.span S {(↑u⁻¹ : FractionRing S)} = (1 : Submodule S (FractionRing S)) :=
      congrArg Units.val hinv
    have hmem1 : (u : FractionRing S) ∈ (1 : Submodule S (FractionRing S)) := by
      rw [← hu1]
      exact Submodule.mem_span_singleton_self (u : FractionRing S)
    have hmem2 : (↑u⁻¹ : FractionRing S) ∈ (1 : Submodule S (FractionRing S)) := by
      rw [← hu2]
      exact Submodule.mem_span_singleton_self (↑u⁻¹ : FractionRing S)
    rw [Submodule.mem_one] at hmem1 hmem2
    obtain ⟨r, hr⟩ := hmem1
    obtain ⟨s, hs⟩ := hmem2
    have hrs : r * s = 1 := by
      apply IsFractionRing.injective S (FractionRing S)
      rw [map_mul, map_one, hr, hs, u.mul_inv]
    have hsr : s * r = 1 := by
      rw [mul_comm, hrs]
    refine ⟨⟨r, s, hrs, hsr⟩, ?_⟩
    ext
    exact hr
  · rintro ⟨v, rfl⟩
    apply Units.ext
    change Submodule.span S {algebraMap S (FractionRing S) (v : S)} = 1
    ext k
    rw [Submodule.mem_span_singleton, Submodule.mem_one]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c * (v : S), by rw [map_mul, Algebra.smul_def]⟩
    · rintro ⟨c, rfl⟩
      refine ⟨c * (↑v⁻¹ : S), ?_⟩
      rw [Algebra.smul_def, ← map_mul, mul_assoc, v.inv_mul, mul_one]

end DomainPrincipalUnits

section BoundaryAndExactness

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

attribute [local instance] residueField

variable (R) in
/-- The **Quillen–Dedekind boundary homomorphism**
`∂_R : K₁(FractionRing R) →* Multiplicative (⨁ v : HeightOneSpectrum R, K₀(R ⧸ v.asIdeal))`,
sending `y ∈ K₁(FractionRing R)` via `det` to the divisor class of its principal fractional
submodule. -/
def dedekindBoundaryHom :
    TauCeti.AlgebraicK1 (FractionRing R) →*
      Multiplicative
        (⨁ v : HeightOneSpectrum R,
          TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure (R ⧸ v.asIdeal))) :=
  (submoduleUnitsEquivResidueK0 R).toMonoidHom.comp
    ((Units.map (Submodule.spanSingleton R (A := FractionRing R)).toMonoidHom).comp
      (TauCeti.AlgebraicK1.detEquivOfLocalRing (FractionRing R)).toMonoidHom)

variable (R) in
/-- The **divisor-to-Picard connecting homomorphism**
`Multiplicative (⨁ v : HeightOneSpectrum R, K₀(R ⧸ v.asIdeal)) →* CommRing.Pic R`, sending a
virtual residue-field class to the Picard class of the corresponding invertible fractional
submodule. -/
def dedekindDivisorToPicHom :
    Multiplicative
        (⨁ v : HeightOneSpectrum R,
          TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure (R ⧸ v.asIdeal))) →*
      CommRing.Pic R :=
  (Submodule.unitsToPic R (FractionRing R)).comp
    (submoduleUnitsEquivResidueK0 R).symm.toMonoidHom

variable (R) in
/-- The **generic rank homomorphism** `K₀(R) →+ ℤ` on finitely generated projective `R`-modules,
obtained by composing scalar extension `K₀(R) →+ K₀(FractionRing R)` with vector-space dimension
over `FractionRing R`. -/
def dedekindGenericRankHom :
    TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R) →+ ℤ :=
  (TauCeti.projectiveFinrankEquivOfLocalRing (FractionRing R)).toAddMonoidHom.comp
    (algebraMap R (FractionRing R)).finiteProjectiveModulesK0Extend

/-- Explicit valuation formula for the `v`-component of `dedekindBoundaryHom R y` under
`residueFieldK0EquivInt v`. -/
theorem dedekindBoundaryHom_residueRank_apply (y : TauCeti.AlgebraicK1 (FractionRing R))
    (v : HeightOneSpectrum R) :
    residueFieldK0EquivInt v ((Multiplicative.toAdd (dedekindBoundaryHom R y)) v) =
      FractionalIdeal.count (FractionRing R) v
        (FractionalIdeal.spanSingleton R⁰
          (PaperLib.Algebra.KTheory.AlgebraicK1.det (FractionRing R) y : FractionRing R)) := by
  let u : (FractionRing R)ˣ := PaperLib.Algebra.KTheory.AlgebraicK1.det (FractionRing R) y
  have hsymm :
      ((FractionalIdeal.unitsMulEquivSubmodule.symm
          (Units.map (Submodule.spanSingleton R (A := FractionRing R)).toMonoidHom u) :
          (FractionalIdeal R⁰ (FractionRing R))ˣ) : FractionalIdeal R⁰ (FractionRing R)) =
        FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) := by
    apply FractionalIdeal.coeToSubmodule_injective
    change Submodule.span R {(u : FractionRing R)} =
      ((FractionalIdeal.spanSingleton R⁰ (u : FractionRing R) :
        FractionalIdeal R⁰ (FractionRing R)) : Submodule R (FractionRing R))
    rw [FractionalIdeal.coeToSubmodule_spanSingleton]
  change residueFieldK0EquivInt v
      ((directSumResidueK0EquivFinsupp R).symm
        (Multiplicative.toAdd
          (fractionalIdealUnitsEquivDivisor R
            (Units.map (Submodule.spanSingleton R (A := FractionRing R)).toMonoidHom u))) v) = _
  rw [directSumResidueK0EquivFinsupp_symm_apply, AddEquiv.apply_symm_apply,
    toAdd_fractionalIdealUnitsEquivDivisor_apply, hsymm]

variable (R) in
/-- For any Dedekind domain `R`, the kernel of `K₁(R) →* K₁(FractionRing R)` equals `SK₁(R)`. -/
theorem ker_map_fractionRing_eq_specialK1 :
    (TauCeti.AlgebraicK1.map (algebraMap R (FractionRing R))).ker =
      PaperLib.Algebra.KTheory.SpecialK1 R := by
  ext x
  rw [MonoidHom.mem_ker, PaperLib.Algebra.KTheory.mem_specialK1_iff]
  constructor
  · intro hx
    have hdet := congrArg (PaperLib.Algebra.KTheory.AlgebraicK1.det (FractionRing R)) hx
    rw [PaperLib.Algebra.KTheory.AlgebraicK1.det_map, map_one] at hdet
    apply Units.ext
    apply IsFractionRing.injective R (FractionRing R)
    simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, Units.val_one,
      map_one] using congrArg Units.val hdet
  · intro hdet
    apply (TauCeti.AlgebraicK1.detEquivOfLocalRing (FractionRing R)).injective
    rw [TauCeti.AlgebraicK1.detEquivOfLocalRing_apply,
      PaperLib.Algebra.KTheory.AlgebraicK1.det_map, hdet, map_one, map_one]

variable (R) in
/-- Whenever `SpecialK1 R` is trivial, `K₁(R) →* K₁(FractionRing R)` is injective. -/
theorem injective_map_fractionRing_of_subsingleton_specialK1
    [Subsingleton (PaperLib.Algebra.KTheory.SpecialK1 R)] :
    Function.Injective (TauCeti.AlgebraicK1.map (algebraMap R (FractionRing R))) := by
  intro x y hxy
  have hmem : x * y⁻¹ ∈ (TauCeti.AlgebraicK1.map (algebraMap R (FractionRing R))).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
  rw [ker_map_fractionRing_eq_specialK1 R] at hmem
  have hone :
      (⟨x * y⁻¹, hmem⟩ : PaperLib.Algebra.KTheory.SpecialK1 R) = 1 :=
    Subsingleton.elim _ 1
  exact mul_inv_eq_one.mp (congrArg Subtype.val hone)

variable (R) in
/-- **Unconditional kernel of the Quillen–Dedekind boundary homomorphism**: for *every* Dedekind
domain `R` (with no assumption on `SpecialK1 R`), `ker(dedekindBoundaryHom R)` equals the image of
`K₁(R) →* K₁(FractionRing R)`. -/
theorem ker_dedekindBoundaryHom :
    (dedekindBoundaryHom R).ker =
      (TauCeti.AlgebraicK1.map (algebraMap R (FractionRing R))).range := by
  ext y
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro hy
    have hspan :
        Units.map (Submodule.spanSingleton R (A := FractionRing R)).toMonoidHom
          (TauCeti.AlgebraicK1.detEquivOfLocalRing (FractionRing R) y) = 1 :=
      (submoduleUnitsEquivResidueK0 R).injective (by simpa [dedekindBoundaryHom] using hy)
    obtain ⟨v, hv⟩ := (units_map_spanSingleton_eq_one_iff _).mp hspan
    refine ⟨TauCeti.AlgebraicK1.ofUnits R v, ?_⟩
    apply (TauCeti.AlgebraicK1.detEquivOfLocalRing (FractionRing R)).injective
    rw [TauCeti.AlgebraicK1.map_ofUnits, TauCeti.AlgebraicK1.detEquivOfLocalRing_apply,
      PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits]
    exact hv
  · rintro ⟨x, rfl⟩
    change submoduleUnitsEquivResidueK0 R
        (Units.map (Submodule.spanSingleton R (A := FractionRing R)).toMonoidHom
          (PaperLib.Algebra.KTheory.AlgebraicK1.det (FractionRing R)
            (TauCeti.AlgebraicK1.map (algebraMap R (FractionRing R)) x))) = 1
    have hspan :
        Units.map (Submodule.spanSingleton R (A := FractionRing R)).toMonoidHom
          (PaperLib.Algebra.KTheory.AlgebraicK1.det (FractionRing R)
            (TauCeti.AlgebraicK1.map (algebraMap R (FractionRing R)) x)) = 1 := by
      rw [PaperLib.Algebra.KTheory.AlgebraicK1.det_map]
      exact (units_map_spanSingleton_eq_one_iff _).mpr
        ⟨PaperLib.Algebra.KTheory.AlgebraicK1.det R x, rfl⟩
    rw [hspan, map_one]

variable (R) in
/-- **Unconditional exactness at `K₁(FractionRing R)`** of the low-degree Quillen localization
sequence for any Dedekind domain `R`. -/
theorem mulExact_map_dedekindBoundaryHom :
    Function.MulExact
      (TauCeti.AlgebraicK1.map (algebraMap R (FractionRing R)))
      (dedekindBoundaryHom R) :=
  MonoidHom.mulExact_iff.mpr (ker_dedekindBoundaryHom R)

variable (R) in
/-- Kernel of `dedekindDivisorToPicHom R` equals the image of `dedekindBoundaryHom R`. -/
theorem ker_dedekindDivisorToPicHom :
    (dedekindDivisorToPicHom R).ker = (dedekindBoundaryHom R).range := by
  ext d
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro hd
    have hker :
        (submoduleUnitsEquivResidueK0 R).symm d ∈
          (Submodule.unitsToPic R (FractionRing R)).ker := hd
    rw [Submodule.ker_unitsToPic, MonoidHom.mem_range] at hker
    obtain ⟨u, hu⟩ := hker
    refine ⟨(TauCeti.AlgebraicK1.detEquivOfLocalRing (FractionRing R)).symm u, ?_⟩
    change submoduleUnitsEquivResidueK0 R
        (Units.map (Submodule.spanSingleton R (A := FractionRing R)).toMonoidHom
          (TauCeti.AlgebraicK1.detEquivOfLocalRing (FractionRing R)
            ((TauCeti.AlgebraicK1.detEquivOfLocalRing (FractionRing R)).symm u))) = d
    rw [MulEquiv.apply_symm_apply, hu, MulEquiv.apply_symm_apply]
  · rintro ⟨y, rfl⟩
    change Submodule.unitsToPic R (FractionRing R)
        ((submoduleUnitsEquivResidueK0 R).symm
          (submoduleUnitsEquivResidueK0 R
            (Units.map (Submodule.spanSingleton R (A := FractionRing R)).toMonoidHom
              (TauCeti.AlgebraicK1.detEquivOfLocalRing (FractionRing R) y)))) = 1
    rw [MulEquiv.symm_apply_apply]
    exact MonoidHom.mem_ker.mp
      (Submodule.ker_unitsToPic R (FractionRing R) ▸ ⟨_, rfl⟩)

variable (R) in
/-- **Exactness at `⨁ v, K₀(R ⧸ v.asIdeal)`** of the low-degree Quillen localization sequence for
any Dedekind domain `R`. -/
theorem mulExact_dedekindBoundaryHom_dedekindDivisorToPicHom :
    Function.MulExact (dedekindBoundaryHom R) (dedekindDivisorToPicHom R) :=
  MonoidHom.mulExact_iff.mpr (ker_dedekindDivisorToPicHom R)

variable (R) in
/-- **Surjectivity onto `CommRing.Pic R`**: since `FractionRing R` is a field and has trivial
Picard group, `dedekindDivisorToPicHom R` is surjective onto `CommRing.Pic R`. -/
theorem surjective_dedekindDivisorToPicHom :
    Function.Surjective (dedekindDivisorToPicHom R) := by
  intro p
  have hmem : p ∈ CommRing.relPic R (FractionRing R) := by
    rw [CommRing.relPic_eq_top R (FractionRing R)]
    exact Subgroup.mem_top p
  rw [← Submodule.range_unitsToPic R (FractionRing R), MonoidHom.mem_range] at hmem
  obtain ⟨I, rfl⟩ := hmem
  refine ⟨submoduleUnitsEquivResidueK0 R I, ?_⟩
  change Submodule.unitsToPic R (FractionRing R)
      ((submoduleUnitsEquivResidueK0 R).symm (submoduleUnitsEquivResidueK0 R I)) = _
  rw [MulEquiv.symm_apply_apply]

variable (R) in
/-- Over any Dedekind domain `R` with trivial Picard group `Subsingleton (CommRing.Pic R)`, the
boundary homomorphism `dedekindBoundaryHom R` is surjective. -/
theorem surjective_dedekindBoundaryHom_of_subsingleton_pic [Subsingleton (CommRing.Pic R)] :
    Function.Surjective (dedekindBoundaryHom R) := by
  intro d
  have hker : d ∈ (dedekindDivisorToPicHom R).ker :=
    MonoidHom.mem_ker.mpr (Subsingleton.elim (dedekindDivisorToPicHom R d) 1)
  rwa [ker_dedekindDivisorToPicHom R, MonoidHom.mem_range] at hker

variable (R) in
/-- The generic rank of the regular rank-one projective module `freeUnitObj R` equals `1`. -/
@[simp]
theorem dedekindGenericRankHom_freeUnitObj :
    dedekindGenericRankHom R (TauCeti.ExactK0.of.{u, u, u + 1} (TauCeti.freeUnitObj R)) = 1 := by
  change TauCeti.projectiveFinrankEquivOfLocalRing (FractionRing R)
      ((algebraMap R (FractionRing R)).finiteProjectiveModulesK0Extend
        (TauCeti.ExactK0.of.{u, u, u + 1} (TauCeti.freeUnitObj R))) = 1
  rw [RingHom.finiteProjectiveModulesK0Extend_freeUnitObj,
    TauCeti.projectiveFinrankEquivOfLocalRing_of, TauCeti.freeUnitObj_obj,
    ModuleCat.finrank_of_self, Nat.cast_one]

variable (R) in
/-- The free-class homomorphism `TauCeti.freeClassHom R : ℤ →+ K₀(R)` splits
`dedekindGenericRankHom R`. -/
@[simp]
theorem dedekindGenericRankHom_comp_freeClassHom :
    (dedekindGenericRankHom R).comp (TauCeti.freeClassHom R) = AddMonoidHom.id ℤ := by
  apply AddMonoidHom.ext_int
  rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, TauCeti.freeClassHom_one,
    dedekindGenericRankHom_freeUnitObj]

variable (R) in
/-- Surjectivity of the generic rank homomorphism `dedekindGenericRankHom R : K₀(R) →+ ℤ`. -/
theorem surjective_dedekindGenericRankHom :
    Function.Surjective (dedekindGenericRankHom R) := fun m ↦
  ⟨TauCeti.freeClassHom R m,
    DFunLike.congr_fun (dedekindGenericRankHom_comp_freeClassHom R) m⟩

variable (R) in
/-- **Rank surjectivity at `K₀(FractionRing R)`**: scalar extension `K₀(R) →+ K₀(FractionRing R)`
along `algebraMap R (FractionRing R)` is surjective for every Dedekind domain `R`. -/
theorem surjective_k0Extend_fractionRing :
    Function.Surjective (algebraMap R (FractionRing R)).finiteProjectiveModulesK0Extend := by
  intro y
  let m : ℤ := TauCeti.projectiveFinrankEquivOfLocalRing (FractionRing R) y
  refine ⟨TauCeti.freeClassHom R m, ?_⟩
  rw [RingHom.finiteProjectiveModulesK0Extend_freeClassHom,
    ← TauCeti.projectiveFinrankEquivOfLocalRing_symm_apply (FractionRing R) m,
    AddEquiv.symm_apply_apply]

end BoundaryAndExactness

/-! ### 4. Primary Torsion Decomposition and Finite Residue-Field Filtrations -/

section TorsionSubmoduleShortExact

variable {S : Type u} [Ring S]

private lemma shortExact_submodule_mkQ {M : Type u} [AddCommGroup M] [Module S M]
    (N : Submodule S M) :
    (ShortComplex.moduleCatMk N.subtype N.mkQ
      (by
        ext x
        simp)).ShortExact :=
  ModuleCat.shortComplex_shortExact _
    (LinearMap.exact_subtype_mkQ N) N.injective_subtype N.mkQ_surjective

end TorsionSubmoduleShortExact

section PrimePowerFiltration

variable {R : Type u} [CommRing R]

variable (R) in
/-- Object property on `ModuleCat.{u} R` satisfied by `R`-modules annihilated by at least one
height-one prime ideal `v : HeightOneSpectrum R` (that is, modules arising by scalar restriction
from a residue ring `R ⧸ v.asIdeal`). -/
@[expose]
def isPrimeResidueTorsionObj : ObjectProperty (ModuleCat.{u} R) :=
  fun M ↦ ∃ v : HeightOneSpectrum R, ∀ r ∈ v.asIdeal, ∀ x : M, r • x = 0

/-- For every height-one prime `v : HeightOneSpectrum R`, the cyclic quotient `R ⧸ v.asIdeal`
satisfies `isPrimeResidueTorsionObj R`. -/
theorem isPrimeResidueTorsionObj_quotient (v : HeightOneSpectrum R) :
    isPrimeResidueTorsionObj R (ModuleCat.of R (R ⧸ v.asIdeal)) := by
  refine ⟨v, fun r hr x ↦ ?_⟩
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk v.asIdeal (r * s) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right s v.asIdeal hr

/-- Every `R`-module `M : ModuleCat.{u} R` annihilated by `v.asIdeal ^ n`
(`v : HeightOneSpectrum R`, `n : ℕ`) admits a finite `isPrimeResidueTorsionObj R`-filtration in
`ModuleCat.{u} R`. -/
theorem hasFiniteSubcatFiltration_of_prime_pow_annihilator (v : HeightOneSpectrum R) :
    ∀ (n : ℕ) (M : ModuleCat.{u} R),
      (∀ r ∈ v.asIdeal ^ n, ∀ x : M, r • x = 0) →
      HasFiniteSubcatFiltration (isPrimeResidueTorsionObj R) M
  | 0, M, hM => by
    have hsub : Subsingleton M := by
      refine ⟨fun x y ↦ ?_⟩
      have hx : (1 : R) • x = 0 := hM 1 (by simp) x
      have hy : (1 : R) • y = 0 := hM 1 (by simp) y
      rw [one_smul] at hx hy
      exact hx.trans hy.symm
    exact HasFiniteSubcatFiltration.of_isZero (ModuleCat.isZero_of_subsingleton M)
  | n + 1, M, hM => by
    let N : Submodule R M := v.asIdeal • (⊤ : Submodule R M)
    have hN : ∀ r ∈ v.asIdeal ^ n, ∀ y : N, r • y = 0 := by
      intro r hr y
      apply Subtype.ext
      change r • (y : M) = 0
      refine Submodule.smul_induction_on y.2 (fun a ha x _ ↦ ?_) (fun z₁ z₂ hz₁ hz₂ ↦ ?_)
      · rw [smul_smul]
        have hmul : r * a ∈ v.asIdeal ^ (n + 1) := by
          rw [pow_succ]
          exact Ideal.mul_mem_mul hr ha
        exact hM (r * a) hmul x
      · rw [smul_add, hz₁, hz₂, add_zero]
    have hQ : isPrimeResidueTorsionObj R (ModuleCat.of R (M ⧸ N)) := by
      refine ⟨v, fun r hr q ↦ ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective N q
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    have hfiltN : HasFiniteSubcatFiltration (isPrimeResidueTorsionObj R) (ModuleCat.of R N) :=
      hasFiniteSubcatFiltration_of_prime_pow_annihilator v n (ModuleCat.of R N) hN
    have hfiltQ :
        HasFiniteSubcatFiltration (isPrimeResidueTorsionObj R) (ModuleCat.of R (M ⧸ N)) :=
      HasFiniteSubcatFiltration.of_prop hQ
    exact HasFiniteSubcatFiltration.of_shortExact (shortExact_submodule_mkQ N) hfiltN hfiltQ

private lemma hasFiniteSubcatFiltration_directSum_finset {ι : Type u}
    (s : Finset ι) (A : ι → Type u) [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    (hA : ∀ i ∈ s,
      HasFiniteSubcatFiltration (isPrimeResidueTorsionObj R) (ModuleCat.of R (A i))) :
    HasFiniteSubcatFiltration (isPrimeResidueTorsionObj R)
      (ModuleCat.of R (⨁ i : {x // x ∈ s}, A i.1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have _ : Subsingleton (⨁ i : {x // x ∈ (∅ : Finset ι)}, A i.1) := inferInstance
    exact HasFiniteSubcatFiltration.of_isZero (ModuleCat.isZero_of_subsingleton _)
  | @insert a s ha ih =>
    have hhead : HasFiniteSubcatFiltration (isPrimeResidueTorsionObj R) (ModuleCat.of R (A a)) :=
      hA a (Finset.mem_insert_self a s)
    have htail : HasFiniteSubcatFiltration (isPrimeResidueTorsionObj R)
        (ModuleCat.of R (⨁ i : {x // x ∈ s}, A i.1)) :=
      ih (fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))
    let eIdx : {x // x ∈ insert a s} ≃ Option {x // x ∈ s} :=
      { toFun := fun x ↦ if h : x.1 = a then none else some ⟨x.1, by
          rcases Finset.mem_insert.mp x.2 with h' | h'
          · exact absurd h' h
          · exact h'⟩
        invFun := fun o ↦ match o with
          | none => ⟨a, Finset.mem_insert_self a s⟩
          | some y => ⟨y.1, Finset.mem_insert_of_mem y.2⟩
        left_inv := fun x ↦ by
          by_cases hx : x.1 = a
          · ext
            simp [hx]
          · simp [hx]
        right_inv := fun o ↦ by
          cases o with
          | none => simp
          | some y =>
            have hya : y.1 ≠ a := fun h ↦ ha (h ▸ y.2)
            simp [hya] }
    let αOpt : Option {x // x ∈ s} → Type u := fun o ↦ A (eIdx.symm o).1
    let eAdd : (⨁ i : {x // x ∈ insert a s}, A i.1) ≃+
        A a × (⨁ j : {x // x ∈ s}, A j.1) :=
      (DirectSum.equivCongrLeft eIdx).trans (DirectSum.addEquivProdDirectSum (α := αOpt))
    let eLin : (⨁ i : {x // x ∈ insert a s}, A i.1) ≃ₗ[R]
        A a × (⨁ j : {x // x ∈ s}, A j.1) :=
      { eAdd with
        map_smul' := fun r f ↦ by
          apply Prod.ext
          · change (r • f) ⟨a, Finset.mem_insert_self a s⟩ =
              r • f ⟨a, Finset.mem_insert_self a s⟩
            exact DFinsupp.smul_apply r f ⟨a, Finset.mem_insert_self a s⟩
          · ext j
            change (r • f) ⟨j.1, Finset.mem_insert_of_mem j.2⟩ =
              r • f ⟨j.1, Finset.mem_insert_of_mem j.2⟩
            exact DFinsupp.smul_apply r f ⟨j.1, Finset.mem_insert_of_mem j.2⟩ }
    have hbiprod := HasFiniteSubcatFiltration.biprod hhead htail
    have hiso : (ModuleCat.of R (A a) ⊞ ModuleCat.of R (⨁ j : {x // x ∈ s}, A j.1)) ≅
        ModuleCat.of R (⨁ i : {x // x ∈ insert a s}, A i.1) :=
      (ModuleCat.biprodIsoProd (ModuleCat.of R (A a))
        (ModuleCat.of R (⨁ j : {x // x ∈ s}, A j.1))) ≪≫ eLin.symm.toModuleIso
    exact HasFiniteSubcatFiltration.of_iso hiso hbiprod

end PrimePowerFiltration

section TorsionFiltration

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

/-- **Primary torsion decomposition over a Dedekind domain**: every finitely generated torsion
`R`-module `M` splits internally as the direct sum of its prime-power torsion submodules over the
prime factors of `(⊤ : Submodule R M).annihilator`. -/
theorem isInternal_prime_power_torsion_dedekind (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hM : Module.IsTorsion R M) :
    DirectSum.IsInternal
      fun p : (UniqueFactorizationMonoid.factors (⊤ : Submodule R M).annihilator).toFinset ↦
        Submodule.torsionBySet R M
          (p ^ (UniqueFactorizationMonoid.factors (⊤ : Submodule R M).annihilator).count ↑p :
            Ideal R) :=
  Submodule.isInternal_prime_power_torsion hM

/-- **Dévissage filtration theorem for finitely generated torsion modules over a Dedekind domain**:
every finitely generated torsion `R`-module `M` admits a finite filtration in `ModuleCat.{u} R`
whose graded pieces satisfy `isPrimeResidueTorsionObj R`. -/
theorem hasFiniteSubcatFiltration_of_isTorsion (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hM : Module.IsTorsion R M) :
    HasFiniteSubcatFiltration (isPrimeResidueTorsionObj R) (ModuleCat.of R M) := by
  classical
  obtain ⟨P, _, hPprime, e, hInt⟩ := Submodule.exists_isInternal_prime_power_torsion hM
  let eTotal : Ideal R → ℕ := fun p ↦ if hp : p ∈ P then e ⟨p, hp⟩ else 0
  let A : Ideal R → Submodule R M := fun p ↦
    Submodule.torsionBySet R M (p ^ eTotal p : Ideal R)
  have hEach : ∀ p ∈ P,
      HasFiniteSubcatFiltration (isPrimeResidueTorsionObj R) (ModuleCat.of R (A p)) := by
    intro p hp
    let v : HeightOneSpectrum R := HeightOneSpectrum.ofPrime (hPprime p hp)
    refine hasFiniteSubcatFiltration_of_prime_pow_annihilator v (e ⟨p, hp⟩) (ModuleCat.of R (A p))
      ?_
    intro r hr x
    apply Subtype.ext
    have hmem := (Submodule.mem_torsionBySet_iff _ _).mp x.2
    have hpow : p ^ eTotal p = v.asIdeal ^ e ⟨p, hp⟩ := by
      dsimp only [eTotal, v]
      rw [dite_eq_left hp]
      rfl
    rw [hpow] at hmem
    exact hmem ⟨r, hr⟩
  have hDir := hasFiniteSubcatFiltration_directSum_finset (R := R) P (fun p ↦ A p) hEach
  let fSub : (p : P) → Submodule R M := fun p ↦
    Submodule.torsionBySet R M (p.1 ^ e p : Ideal R)
  have hSubEq : ∀ p : P, A p.1 = fSub p := fun p ↦ by
    dsimp only [A, fSub, eTotal]
    rw [dite_eq_left p.2]
  let eSumCongr : (⨁ p : P, A p.1) ≃ₗ[R] (⨁ p : P, fSub p) :=
    { directSumCongrRight (fun p : P ↦ (LinearEquiv.ofEq (A p.1) (fSub p) (hSubEq p)).toAddEquiv)
      with
      map_smul' := fun r g ↦ by
        ext p
        change ((r • g) p : M) = r • (g p : M)
        rw [DFinsupp.smul_apply, Submodule.coe_smul] }
  let eMod : (⨁ p : P, fSub p) ≃ₗ[R] M :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap fSub) hInt
  exact HasFiniteSubcatFiltration.of_iso (eSumCongr.trans eMod).toModuleIso hDir

end TorsionFiltration

/-! ### 5. Concrete Arithmetic Instantiation on `R = ℤ` (`ℚ` Localization Sequence) -/

section IntRatInstantiation

attribute [local instance] residueField

/-- Transport of the Quillen–Dedekind boundary homomorphism along the canonical algebra
isomorphism `ℚ ≃ₐ[ℤ] FractionRing ℤ`, producing
`∂_{ℤ,ℚ} : K₁(ℚ) →* Multiplicative (⨁ v : HeightOneSpectrum ℤ, K₀(ℤ ⧸ v.asIdeal))`. -/
def dedekindRatBoundaryHom :
    TauCeti.AlgebraicK1 ℚ →*
      Multiplicative
        (⨁ v : HeightOneSpectrum ℤ,
          TauCeti.ExactK0.{0} (TauCeti.finiteProjectiveModulesExactStructure (ℤ ⧸ v.asIdeal))) :=
  (dedekindBoundaryHom ℤ).comp
    (TauCeti.AlgebraicK1.map (FractionRing.algEquiv ℤ ℚ).symm.toRingHom)

/-- Injectivity of `K₁(ℤ) →* K₁(FractionRing ℤ)`. -/
theorem injective_map_int_fractionRing :
    Function.Injective (TauCeti.AlgebraicK1.map (algebraMap ℤ (FractionRing ℤ))) :=
  injective_map_fractionRing_of_subsingleton_specialK1 ℤ

/-- Triviality of `ker(K₁(ℤ) →* K₁(FractionRing ℤ))` since `SK₁(ℤ) = 1`. -/
theorem ker_map_int_fractionRing_eq_bot :
    (TauCeti.AlgebraicK1.map (algebraMap ℤ (FractionRing ℤ))).ker = ⊥ := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_bot]
  exact ⟨fun hx ↦ injective_map_int_fractionRing (hx.trans (map_one _).symm),
    fun hx ↦ hx.symm ▸ map_one _⟩

private lemma symm_comp_algebraMap_int_rat :
    (FractionRing.algEquiv ℤ ℚ).symm.toRingHom.comp (algebraMap ℤ ℚ) =
      algebraMap ℤ (FractionRing ℤ) := by
  ext n
  exact (FractionRing.algEquiv ℤ ℚ).symm.commutes n

/-- Injectivity of `K₁(ℤ) →* K₁(ℚ)`, proved via `SK₁(ℤ) = 1`
(`TauCeti.AlgebraicK1.detEquivOfEuclideanDomain ℤ`). -/
theorem injective_map_int_rat :
    Function.Injective (TauCeti.AlgebraicK1.map (algebraMap ℤ ℚ)) := by
  intro x y hxy
  apply (TauCeti.AlgebraicK1.detEquivOfEuclideanDomain ℤ).injective
  rw [TauCeti.AlgebraicK1.detEquivOfEuclideanDomain_apply,
    TauCeti.AlgebraicK1.detEquivOfEuclideanDomain_apply]
  have hdet := congrArg (PaperLib.Algebra.KTheory.AlgebraicK1.det ℚ) hxy
  rw [PaperLib.Algebra.KTheory.AlgebraicK1.det_map,
    PaperLib.Algebra.KTheory.AlgebraicK1.det_map] at hdet
  apply Units.ext
  have hval := congrArg Units.val hdet
  simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, eq_intCast,
    Int.cast_inj] using hval

/-- Triviality of `ker(K₁(ℤ) →* K₁(ℚ))`. -/
theorem ker_map_int_rat_eq_bot :
    (TauCeti.AlgebraicK1.map (algebraMap ℤ ℚ)).ker = ⊥ := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_bot]
  exact ⟨fun hx ↦ injective_map_int_rat (hx.trans (map_one _).symm),
    fun hx ↦ hx.symm ▸ map_one _⟩

/-- Surjectivity of `dedekindBoundaryHom ℤ` onto
`Multiplicative (⨁ v : HeightOneSpectrum ℤ, K₀(ℤ ⧸ v.asIdeal))`, since `Subsingleton (Pic ℤ)`. -/
theorem surjective_dedekindBoundaryHom_int :
    Function.Surjective (dedekindBoundaryHom ℤ) := by
  have _ : Subsingleton (CommRing.Pic ℤ) :=
    CommRing.Pic.subsingleton_of_isPrincipalIdealRing ℤ
  exact surjective_dedekindBoundaryHom_of_subsingleton_pic ℤ

/-- Surjectivity of the rational boundary homomorphism `dedekindRatBoundaryHom`. -/
theorem surjective_dedekindRatBoundaryHom :
    Function.Surjective dedekindRatBoundaryHom := by
  intro d
  obtain ⟨y, rfl⟩ := surjective_dedekindBoundaryHom_int d
  refine ⟨TauCeti.AlgebraicK1.map (FractionRing.algEquiv ℤ ℚ).toRingHom y, ?_⟩
  change dedekindBoundaryHom ℤ
      (TauCeti.AlgebraicK1.map (FractionRing.algEquiv ℤ ℚ).symm.toRingHom
        (TauCeti.AlgebraicK1.map (FractionRing.algEquiv ℤ ℚ).toRingHom y)) = _
  rw [TauCeti.AlgebraicK1.map_map]
  have hid : (FractionRing.algEquiv ℤ ℚ).symm.toRingHom.comp
      (FractionRing.algEquiv ℤ ℚ).toRingHom = RingHom.id (FractionRing ℤ) := by
    ext x
    exact (FractionRing.algEquiv ℤ ℚ).symm_apply_apply x
  rw [hid, TauCeti.AlgebraicK1.map_id, MonoidHom.id_apply]

/-- Exactness of `K₁(ℤ) →* K₁(ℚ) →* Multiplicative (⨁ v : HeightOneSpectrum ℤ, K₀(ℤ ⧸ v))`. -/
theorem mulExact_map_int_rat_dedekindRatBoundaryHom :
    Function.MulExact (TauCeti.AlgebraicK1.map (algebraMap ℤ ℚ)) dedekindRatBoundaryHom := by
  rw [MonoidHom.mulExact_iff]
  ext y
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  constructor
  · intro hy
    have hker : TauCeti.AlgebraicK1.map (FractionRing.algEquiv ℤ ℚ).symm.toRingHom y ∈
        (dedekindBoundaryHom ℤ).ker := hy
    rw [ker_dedekindBoundaryHom ℤ, MonoidHom.mem_range] at hker
    obtain ⟨x, hx⟩ := hker
    refine ⟨x, ?_⟩
    have hinj : Function.Injective
        (TauCeti.AlgebraicK1.map (FractionRing.algEquiv ℤ ℚ).symm.toRingHom) := by
      intro a b hab
      have h' := congrArg (TauCeti.AlgebraicK1.map (FractionRing.algEquiv ℤ ℚ).toRingHom) hab
      rw [TauCeti.AlgebraicK1.map_map, TauCeti.AlgebraicK1.map_map] at h'
      have hid : (FractionRing.algEquiv ℤ ℚ).toRingHom.comp
          (FractionRing.algEquiv ℤ ℚ).symm.toRingHom = RingHom.id ℚ := by
        ext q
        exact (FractionRing.algEquiv ℤ ℚ).apply_symm_apply q
      simpa only [hid, TauCeti.AlgebraicK1.map_id, MonoidHom.id_apply] using h'
    apply hinj
    rw [TauCeti.AlgebraicK1.map_map, symm_comp_algebraMap_int_rat]
    exact hx
  · rintro ⟨x, rfl⟩
    change dedekindBoundaryHom ℤ
        (TauCeti.AlgebraicK1.map (FractionRing.algEquiv ℤ ℚ).symm.toRingHom
          (TauCeti.AlgebraicK1.map (algebraMap ℤ ℚ) x)) = 1
    rw [TauCeti.AlgebraicK1.map_map, symm_comp_algebraMap_int_rat]
    exact MonoidHom.mem_ker.mp ((ker_dedekindBoundaryHom ℤ).symm ▸ ⟨x, rfl⟩)

/-- The height-one prime ideal `(2) = Ideal.span {2}` in `HeightOneSpectrum ℤ`. -/
def twoPrimeInt : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(2 : ℤ)}
  isPrime := (Ideal.span_singleton_prime (by norm_num)).mpr Int.prime_two
  ne_bot := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    norm_num

/-- The rational unit `2 : ℚˣ`. -/
def twoRatUnit : ℚˣ :=
  Units.mk0 (2 : ℚ) two_ne_zero

/-- The unit `2` in `(FractionRing ℤ)ˣ`, obtained by transporting `twoRatUnit` along
`(FractionRing.algEquiv ℤ ℚ).symm`. -/
def twoFracIntUnit : (FractionRing ℤ)ˣ :=
  Units.map (FractionRing.algEquiv ℤ ℚ).symm.toRingHom.toMonoidHom twoRatUnit

private lemma coe_twoFracIntUnit :
    (twoFracIntUnit : FractionRing ℤ) = algebraMap ℤ (FractionRing ℤ) 2 := by
  change (FractionRing.algEquiv ℤ ℚ).symm (2 : ℚ) = algebraMap ℤ (FractionRing ℤ) 2
  have h2 : (2 : ℚ) = algebraMap ℤ ℚ 2 := by norm_num
  rw [h2]
  exact (FractionRing.algEquiv ℤ ℚ).symm.commutes 2

/-- At `twoPrimeInt = (2)`, the residue rank of `dedekindRatBoundaryHom` on `[2] ∈ K₁(ℚ)` equals
`1`. -/
@[simp]
theorem dedekindRatBoundaryHom_two_rank_self :
    residueFieldK0EquivInt twoPrimeInt
        ((Multiplicative.toAdd
          (dedekindRatBoundaryHom (TauCeti.AlgebraicK1.ofUnits ℚ twoRatUnit))) twoPrimeInt) =
      1 := by
  have hmap :
      TauCeti.AlgebraicK1.map (FractionRing.algEquiv ℤ ℚ).symm.toRingHom
          (TauCeti.AlgebraicK1.ofUnits ℚ twoRatUnit) =
        TauCeti.AlgebraicK1.ofUnits (FractionRing ℤ) twoFracIntUnit :=
    TauCeti.AlgebraicK1.map_ofUnits _ twoRatUnit
  change residueFieldK0EquivInt twoPrimeInt
      ((Multiplicative.toAdd
        (dedekindBoundaryHom ℤ
          (TauCeti.AlgebraicK1.map (FractionRing.algEquiv ℤ ℚ).symm.toRingHom
            (TauCeti.AlgebraicK1.ofUnits ℚ twoRatUnit)))) twoPrimeInt) = 1
  rw [hmap, dedekindBoundaryHom_residueRank_apply, PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits,
    coe_twoFracIntUnit, ← FractionalIdeal.coeIdeal_span_singleton]
  exact FractionalIdeal.count_self (FractionRing ℤ) twoPrimeInt

/-- At every height-one prime `v ≠ twoPrimeInt`, the residue rank of `dedekindRatBoundaryHom` on
`[2] ∈ K₁(ℚ)` vanishes. -/
theorem dedekindRatBoundaryHom_two_rank_of_ne {v : HeightOneSpectrum ℤ} (hv : v ≠ twoPrimeInt) :
    residueFieldK0EquivInt v
        ((Multiplicative.toAdd
          (dedekindRatBoundaryHom (TauCeti.AlgebraicK1.ofUnits ℚ twoRatUnit))) v) =
      0 := by
  have hmap :
      TauCeti.AlgebraicK1.map (FractionRing.algEquiv ℤ ℚ).symm.toRingHom
          (TauCeti.AlgebraicK1.ofUnits ℚ twoRatUnit) =
        TauCeti.AlgebraicK1.ofUnits (FractionRing ℤ) twoFracIntUnit :=
    TauCeti.AlgebraicK1.map_ofUnits _ twoRatUnit
  change residueFieldK0EquivInt v
      ((Multiplicative.toAdd
        (dedekindBoundaryHom ℤ
          (TauCeti.AlgebraicK1.map (FractionRing.algEquiv ℤ ℚ).symm.toRingHom
            (TauCeti.AlgebraicK1.ofUnits ℚ twoRatUnit)))) v) = 0
  rw [hmap, dedekindBoundaryHom_residueRank_apply, PaperLib.Algebra.KTheory.AlgebraicK1.det_ofUnits,
    coe_twoFracIntUnit, ← FractionalIdeal.coeIdeal_span_singleton]
  exact FractionalIdeal.count_maximal_coprime (FractionRing ℤ) v (Ne.symm hv)

/-- Non-triviality witness for `dedekindBoundaryHom ℤ`: the class of `2 ∈ (FractionRing ℤ)ˣ` has
nontrivial boundary (`≠ 1`). -/
theorem dedekindBoundaryHom_int_two_ne_one :
    dedekindBoundaryHom ℤ (TauCeti.AlgebraicK1.ofUnits (FractionRing ℤ) twoFracIntUnit) ≠ 1 := by
  intro h1
  have hmap :
      dedekindRatBoundaryHom (TauCeti.AlgebraicK1.ofUnits ℚ twoRatUnit) =
        dedekindBoundaryHom ℤ (TauCeti.AlgebraicK1.ofUnits (FractionRing ℤ) twoFracIntUnit) := by
    change dedekindBoundaryHom ℤ
        (TauCeti.AlgebraicK1.map (FractionRing.algEquiv ℤ ℚ).symm.toRingHom
          (TauCeti.AlgebraicK1.ofUnits ℚ twoRatUnit)) = _
    rw [TauCeti.AlgebraicK1.map_ofUnits]
    rfl
  have hrank := dedekindRatBoundaryHom_two_rank_self
  rw [hmap, h1, toAdd_one, DirectSum.zero_apply, map_zero] at hrank
  exact zero_ne_one hrank

/-- Non-triviality witness for `dedekindRatBoundaryHom` on `[2] ∈ K₁(ℚ)`. -/
theorem dedekindRatBoundaryHom_two_ne_one :
    dedekindRatBoundaryHom (TauCeti.AlgebraicK1.ofUnits ℚ twoRatUnit) ≠ 1 := by
  intro h1
  have hrank := dedekindRatBoundaryHom_two_rank_self
  rw [h1, toAdd_one, DirectSum.zero_apply, map_zero] at hrank
  exact zero_ne_one hrank

/-- The multiplicative direct sum of residue-field `K₀`-groups over `HeightOneSpectrum ℤ` is
nontrivial, witnessed by `dedekindRatBoundaryHom [2]`. -/
theorem nontrivial_multiplicativeDirectSumResidueK0Int :
    Nontrivial
      (Multiplicative
        (⨁ v : HeightOneSpectrum ℤ,
          TauCeti.ExactK0.{0} (TauCeti.finiteProjectiveModulesExactStructure (ℤ ⧸ v.asIdeal)))) :=
  ⟨⟨dedekindRatBoundaryHom (TauCeti.AlgebraicK1.ofUnits ℚ twoRatUnit), 1,
    dedekindRatBoundaryHom_two_ne_one⟩⟩

end IntRatInstantiation

end PaperLib.Algebra.KTheory.DedekindResidue

end
