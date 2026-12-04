module

public import PaperLib.NumberTheory.DiophantineApproximation.DyadicUnitEquation
public import PaperLib.NumberTheory.ModularForms.HilbertNewform
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.DivisionField
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.PotentialGoodReduction
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.RamificationIndex

import Mathlib.Tactic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AdicCompletion
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Valuation
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.GoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Inertia
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.PotentialGoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.TorsionCriterion
import TauCeti.NumberTheory.LocalField.AdicCompletion
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.GaloisAction
import TauCeti.NumberTheory.LocalField.RamificationGroup
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Dyadic Elliptic Division-Field Ramification and Good-Reduction Base

This module develops local-field, `p`-division-field, and minimal-model discriminant-valuation
results for elliptic curves over number fields at dyadic primes, establishing the forward direction
of the dyadic mod-`p` inertia `3`-divisibility criterion (`3 ∤ v(Δ) → 3 ∣ #I_p`).

## Main definitions

- `PaperLib.NumberTheory.divisionFieldAlg`
- `PaperLib.NumberTheory.divisionFieldAlgEquiv`

## Main results

- `PaperLib.NumberTheory.two_mem_maximalIdeal_of_dyadic`
- `PaperLib.NumberTheory.prime_ge_three_notMem_maximalIdeal`
- `PaperLib.NumberTheory.valuationSubring_maximalIdeal_eq_integer`
- `PaperLib.NumberTheory.natCard_modPInertiaImage_eq_ramificationIndex`
- `PaperLib.NumberTheory.hasGoodReduction_minimal_divisionFieldAlg`
- `PaperLib.NumberTheory.twelve_mul_toAdd_normalizedValuation_u_eq`
- `PaperLib.NumberTheory.three_dvd_inertia_of_not_three_dvd_ord`

## References

- N. Freitas and S. Siksek, *The asymptotic Fermat's Last Theorem for five-sixths of real
  quadratic fields*, Compos. Math. 151 (2015), no. 8, 1395–1415, Lemma 3.6.
- A. Kraus, *Sur le défaut de semi-stabilité des courbes elliptiques à réduction additive*,
  Manuscripta Math. 69 (1990), no. 4, 353–385.
-/

public section

universe u

open scoped NumberField
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace PaperLib.NumberTheory

section DyadicResidue

private lemma dyadic_two_mem_maximalIdeal_adicCompletion
    {K : Type u} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (hv2 : v ∈ NumberField.dyadicPrimes K) :
    (2 : ↥(ValuativeRel.valuation (v.adicCompletion K)).integer) ∈
      IsLocalRing.maximalIdeal ↥(ValuativeRel.valuation (v.adicCompletion K)).integer := by
  have h2mem : ((2 : ℕ) : 𝓞 K) ∈ v.asIdeal := by
    have hv := (NumberField.mem_dyadicPrimes_iff).mp hv2
    rw [NumberField.mem_primesOverNat_iff] at hv
    have h2 : (2 : ℤ) ∈ v.asIdeal.under ℤ :=
      hv.over ▸ (Ideal.subset_span rfl : (2 : ℤ) ∈ Ideal.span {(2 : ℤ)})
    simpa [Ideal.mem_comap] using h2
  have hnotunit :
      ¬ IsUnit (2 : ↥(ValuativeRel.valuation (v.adicCompletion K)).integer) := by
    rw [show (2 : ↥(ValuativeRel.valuation (v.adicCompletion K)).integer) = ((2 : ℕ) : _) by
      norm_num]
    rw [isUnit_natCast_integer_adicCompletion_iff]
    exact not_not.mpr h2mem
  exact (IsLocalRing.mem_maximalIdeal _).mpr hnotunit

/-- In any nonarchimedean local field `M` extending the completion `K_v` at a dyadic prime
`v ∈ NumberField.dyadicPrimes K`, the element `2` lies in the maximal ideal of `𝒪_M`. -/
theorem two_mem_maximalIdeal_of_dyadic
    {K : Type u} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (hv2 : v ∈ NumberField.dyadicPrimes K)
    {M : Type u} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra (v.adicCompletion K) M] [ValuativeExtension (v.adicCompletion K) M] :
    (2 : ↥(ValuativeRel.valuation M).integer) ∈
      IsLocalRing.maximalIdeal ↥(ValuativeRel.valuation M).integer := by
  have h2Kv := dyadic_two_mem_maximalIdeal_adicCompletion v hv2
  rw [IsLocalRing.mem_maximalIdeal] at h2Kv ⊢
  intro hunit
  have hmap : algebraMap ↥(ValuativeRel.valuation (v.adicCompletion K)).integer
      ↥(ValuativeRel.valuation M).integer 2 = 2 := map_ofNat _ 2
  rw [← hmap] at hunit
  exact h2Kv (isUnit_of_map_unit _ _ hunit)

private lemma two_eq_zero_residueField_of_dyadic
    {K : Type u} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (hv2 : v ∈ NumberField.dyadicPrimes K)
    {M : Type u} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra (v.adicCompletion K) M] [ValuativeExtension (v.adicCompletion K) M] :
    (2 : IsLocalRing.ResidueField ↥(ValuativeRel.valuation M).integer) = 0 := by
  have h2 : (IsLocalRing.residue ↥(ValuativeRel.valuation M).integer) 2 = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr (two_mem_maximalIdeal_of_dyadic v hv2)
  exact (map_ofNat (IsLocalRing.residue _) 2).symm.trans h2

/-- Every rational prime `p ≥ 3` lies outside the maximal ideal of the valuation ring of any
nonarchimedean local field extending `K_v` at a dyadic prime `v`. -/
theorem prime_ge_three_notMem_maximalIdeal
    {K : Type u} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (hv2 : v ∈ NumberField.dyadicPrimes K)
    {M : Type u} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra (v.adicCompletion K) M] [ValuativeExtension (v.adicCompletion K) M]
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (p : ↥(ValuativeRel.valuation M).integer) ∉
      (IsDiscreteValuationRing.maximalIdeal ↥(ValuativeRel.valuation M).integer).asIdeal := by
  intro hmem
  have hp_max : (p : ↥(ValuativeRel.valuation M).integer) ∈
      IsLocalRing.maximalIdeal ↥(ValuativeRel.valuation M).integer := hmem
  have hp0 : ((p : ℕ) : IsLocalRing.ResidueField ↥(ValuativeRel.valuation M).integer) = 0 := by
    rw [← map_natCast (IsLocalRing.residue ↥(ValuativeRel.valuation M).integer) p]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr hp_max
  have hcop : Nat.Coprime p 2 :=
    (hp.coprime_iff_not_dvd).mpr (fun hd ↦ by
      have hle := Nat.le_of_dvd (by decide) hd
      omega)
  have hgcd : Int.gcd (p : ℤ) 2 = 1 := by simpa [Int.gcd] using hcop
  have hab := Int.gcd_eq_gcd_ab (p : ℤ) 2
  rw [hgcd, Nat.cast_one] at hab
  have h10 : (1 : IsLocalRing.ResidueField ↥(ValuativeRel.valuation M).integer) = 0 := by
    have h := congrArg (Int.cast (R := IsLocalRing.ResidueField
      ↥(ValuativeRel.valuation M).integer)) hab
    simp only [Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat] at h
    rw [hp0, two_eq_zero_residueField_of_dyadic v hv2 (M := M), zero_mul, zero_mul, add_zero] at h
    exact h
  exact one_ne_zero h10

private lemma ord_eq_toAdd_normalizedValuation
    {K : Type u} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    {x : K} (hx : x ≠ 0) :
    (v.valuation K).ord x =
      Multiplicative.toAdd (TauCeti.normalizedValuation (v.adicCompletion K)
        (Units.map (algebraMap K (v.adicCompletion K) : K →* v.adicCompletion K)
          (Units.mk0 x hx))) := by
  have hcoe := coe_normalizedValuation_unitsMap_algebraMap v (Units.mk0 x hx)
  have hlog := congrArg WithZero.log hcoe
  rw [Units.val_mk0, WithZero.log_inv] at hlog
  rw [Valuation.ord_def]
  have hcoe_exp : ∀ m : Multiplicative ℤ, (m : WithZero (Multiplicative ℤ)).log =
      Multiplicative.toAdd m := fun _ ↦ rfl
  rw [hcoe_exp] at hlog
  exact hlog.symm

private lemma hasPotentialGoodReduction_adicCompletion_extension
    {K : Type u} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (v : HeightOneSpectrum (𝓞 K))
    (hpg : W.HasPotentialGoodReduction (Localization.AtPrime v.asIdeal))
    {M : Type u} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra (v.adicCompletion K) M] [ValuativeExtension (v.adicCompletion K) M] :
    ((W.baseChange (v.adicCompletion K)).baseChange M).HasPotentialGoodReduction
      ↥(ValuativeRel.valuation M).integer := by
  have hj : IsLocalization.IsInteger (Localization.AtPrime v.asIdeal) W.j :=
    WeierstrassCurve.HasPotentialGoodReduction.isInteger_j (Localization.AtPrime v.asIdeal) hpg
  obtain ⟨r, hr⟩ := hj
  obtain ⟨p_loc, hmk⟩ := IsLocalization.mk'_surjective v.asIdeal.primeCompl r
  rcases p_loc with ⟨a, ⟨b, hb⟩⟩
  dsimp only at hmk
  have hjb : W.j * algebraMap (𝓞 K) K b = algebraMap (𝓞 K) K a := by
    have hspec := congrArg (algebraMap (Localization.AtPrime v.asIdeal) K)
      (IsLocalization.mk'_spec (Localization.AtPrime v.asIdeal) a ⟨b, hb⟩)
    rw [map_mul, hmk, hr] at hspec
    simpa only [IsScalarTower.algebraMap_apply (𝓞 K) (Localization.AtPrime v.asIdeal) K]
      using hspec
  have hjKv : algebraMap K (v.adicCompletion K) W.j ∈
      (ValuativeRel.valuation (v.adicCompletion K)).integer := by
    let akv : ↥(ValuativeRel.valuation (v.adicCompletion K)).integer :=
      ⟨algebraMap (𝓞 K) (v.adicCompletion K) a, algebraMap_mem_integer_adicCompletion v a⟩
    let bkv : ↥(ValuativeRel.valuation (v.adicCompletion K)).integer :=
      ⟨algebraMap (𝓞 K) (v.adicCompletion K) b, algebraMap_mem_integer_adicCompletion v b⟩
    have hbu : IsUnit bkv := by
      have hmap : (algebraMap ↥(ValuativeRel.valuation (v.adicCompletion K)).integer
          (v.adicCompletion K)) bkv =
          (algebraMap K (v.adicCompletion K)) (algebraMap (𝓞 K) K b) :=
        (@IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K) _ _ _ _ _ _ _ b).symm
      rw [TauCeti.isUnit_integer_adicCompletion_iff_valuation_eq_one (𝓞 K) v hmap]
      rw [valuation_of_algebraMap, intValuation_eq_one_iff]
      exact hb
    have hjb_kv : algebraMap K (v.adicCompletion K) W.j * (bkv : v.adicCompletion K) =
        (akv : v.adicCompletion K) := by
      have h1 := congrArg (algebraMap K (v.adicCompletion K)) hjb
      simpa [akv, bkv,
        @IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K) _ _ _ _ _ _ _] using h1
    have hinv : ((hbu.unit⁻¹ : (↥(ValuativeRel.valuation (v.adicCompletion K)).integer)ˣ) :
        v.adicCompletion K) * (bkv : v.adicCompletion K) = 1 := by
      have h1 := congrArg (algebraMap ↥(ValuativeRel.valuation (v.adicCompletion K)).integer
        (v.adicCompletion K)) hbu.unit.inv_mul
      rw [map_mul, map_one] at h1
      exact h1
    have hj_eq : algebraMap K (v.adicCompletion K) W.j =
        ((akv * (hbu.unit⁻¹ : _)) :
          ↥(ValuativeRel.valuation (v.adicCompletion K)).integer) := by
      calc algebraMap K (v.adicCompletion K) W.j
          = algebraMap K (v.adicCompletion K) W.j *
              (((hbu.unit⁻¹ : _) : v.adicCompletion K) * (bkv : v.adicCompletion K)) := by
              rw [hinv, mul_one]
        _ = (algebraMap K (v.adicCompletion K) W.j * (bkv : v.adicCompletion K)) *
              ((hbu.unit⁻¹ : _) : v.adicCompletion K) := by ring
        _ = (akv : v.adicCompletion K) * ((hbu.unit⁻¹ : _) : v.adicCompletion K) := by
              rw [hjb_kv]
        _ = ((akv * (hbu.unit⁻¹ : _)) :
              ↥(ValuativeRel.valuation (v.adicCompletion K)).integer) := rfl
    rw [hj_eq]
    exact (akv * (hbu.unit⁻¹ : _)).2
  let Wv := W.baseChange (v.adicCompletion K)
  have hjM : (Wv.baseChange M).j = algebraMap (v.adicCompletion K) M Wv.j := by
    change ((W.baseChange (v.adicCompletion K)).map (algebraMap _ M)).j = _
    exact WeierstrassCurve.map_j Wv (algebraMap (v.adicCompletion K) M)
  have hjKv' : Wv.j ∈ (ValuativeRel.valuation (v.adicCompletion K)).integer := by
    have : Wv.j = algebraMap K (v.adicCompletion K) W.j :=
      WeierstrassCurve.map_j W (algebraMap K (v.adicCompletion K))
    rw [this]
    exact hjKv
  have hj_mem : (Wv.baseChange M).j ∈ (ValuativeRel.valuation M).integer := by
    rw [hjM]
    exact (algebraMap ↥(ValuativeRel.valuation (v.adicCompletion K)).integer
      ↥(ValuativeRel.valuation M).integer ⟨Wv.j, hjKv'⟩).2
  exact WeierstrassCurve.hasPotentialGoodReduction_of_isInteger_j
    ↥(ValuativeRel.valuation M).integer ⟨⟨(Wv.baseChange M).j, hj_mem⟩, rfl⟩

/-- The valuation subring of the maximal-ideal valuation on a nonarchimedean local field `M`
coincides with the valuation integer subring `(ValuativeRel.valuation M).integer`. -/
theorem valuationSubring_maximalIdeal_eq_integer
    (M : Type u) [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M] :
    ((IsDiscreteValuationRing.maximalIdeal ↥(ValuativeRel.valuation M).integer).valuation
      M).valuationSubring.toSubring = (ValuativeRel.valuation M).integer := by
  ext x
  let R := ↥(ValuativeRel.valuation M).integer
  let u := IsDiscreteValuationRing.maximalIdeal R
  change x ∈ (u.valuation M).valuationSubring.toSubring ↔ x ∈ (ValuativeRel.valuation M).integer
  rw [ValuationSubring.mem_toSubring, Valuation.mem_valuationSubring_iff]
  constructor
  · intro hx
    by_contra hnot
    have hx0 : x ≠ 0 := fun h0 ↦ hnot (h0 ▸ Subring.zero_mem _)
    have hlt0 : Multiplicative.toAdd
        (TauCeti.normalizedValuation M (Units.mk0 x hx0)) < 0 := by
      by_contra hge
      rw [not_lt] at hge
      exact hnot ((TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg
        (Units.mk0 x hx0)).mpr hge)
    have hgt0 : 0 < Multiplicative.toAdd
        (TauCeti.normalizedValuation M (Units.mk0 x⁻¹ (inv_ne_zero hx0))) := by
      have : Units.mk0 x⁻¹ (inv_ne_zero hx0) = (Units.mk0 x hx0)⁻¹ := by ext; rfl
      rw [this, map_inv, toAdd_inv]; omega
    have hinv_mem : x⁻¹ ∈ (ValuativeRel.valuation M).integer :=
      (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg
        (Units.mk0 x⁻¹ (inv_ne_zero hx0))).mpr (le_of_lt hgt0)
    have hinv_not_unit : ¬ IsUnit (⟨x⁻¹, hinv_mem⟩ : R) := by
      rw [TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one]
      intro h1
      have h1' : TauCeti.normalizedValuation M (Units.mk0 x⁻¹ (inv_ne_zero hx0)) = 1 := by
        have hcoe : (TauCeti.normalizedValuation M (Units.mk0 x⁻¹ (inv_ne_zero hx0)) :
            WithZero (Multiplicative ℤ)) = 1 := by
          rw [← TauCeti.normalizedValuationWithZero_coe]; exact h1
        exact WithZero.coe_inj.mp hcoe
      have h0 : Multiplicative.toAdd
          (TauCeti.normalizedValuation M (Units.mk0 x⁻¹ (inv_ne_zero hx0))) = 0 := by
        rw [h1', toAdd_one]
      omega
    have hmax : (⟨x⁻¹, hinv_mem⟩ : R) ∈ u.asIdeal :=
      (IsLocalRing.mem_maximalIdeal (⟨x⁻¹, hinv_mem⟩ : R)).mpr hinv_not_unit
    have hlt1 : u.valuation M x⁻¹ < 1 :=
      (u.valuation_lt_one_iff_mem (K := M) ⟨x⁻¹, hinv_mem⟩).mpr hmax
    have hx_inv_v : u.valuation M x⁻¹ = (u.valuation M x)⁻¹ := map_inv₀ _ x
    rw [hx_inv_v] at hlt1
    have hxpos : 0 < u.valuation M x := zero_lt_iff.mpr ((u.valuation M).ne_zero_iff.mpr hx0)
    have h1lt : 1 < u.valuation M x := (inv_lt_one₀ hxpos).mp hlt1
    exact not_lt_of_ge hx h1lt
  · intro hx
    have : x = algebraMap R M ⟨x, hx⟩ := rfl
    rw [this, valuation_of_algebraMap]
    exact u.intValuation_le_one ⟨x, hx⟩

end DyadicResidue

section DivisionFieldRamification

/-- The `p`-division field of `W` over `K_v`, embedded as an intermediate field inside
`AlgebraicClosure (v.adicCompletion K)`. -/
noncomputable def divisionFieldAlg
    {K : Type u} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) (p : ℕ) :
    IntermediateField (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)) :=
  ((W.baseChange (v.adicCompletion K)).divisionField p).map
    (IsScalarTower.toAlgHom (v.adicCompletion K)
      (SeparableClosure (v.adicCompletion K)) (AlgebraicClosure (v.adicCompletion K)))

/-- The canonical `K_v`-algebra isomorphism from `(W.baseChange K_v).divisionField p` onto
`divisionFieldAlg W v p`. -/
noncomputable def divisionFieldAlgEquiv
    {K : Type u} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) (p : ℕ) :
    ((W.baseChange (v.adicCompletion K)).divisionField p) ≃ₐ[v.adicCompletion K]
      ↥(divisionFieldAlg W v p) :=
  IntermediateField.equivMap ((W.baseChange (v.adicCompletion K)).divisionField p)
    (IsScalarTower.toAlgHom (v.adicCompletion K)
      (SeparableClosure (v.adicCompletion K)) (AlgebraicClosure (v.adicCompletion K)))

/-- The `p`-division field `divisionFieldAlg W v p` is finite-dimensional over `K_v`. -/
theorem divisionFieldAlg_finiteDimensional
    {K : Type u} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime) :
    FiniteDimensional (v.adicCompletion K) (divisionFieldAlg W v p) := by
  let Kv := v.adicCompletion K
  have : NeZero p := ⟨hp.ne_zero⟩
  have := WeierstrassCurve.finiteDimensional_divisionField (W.baseChange Kv) p
  exact (divisionFieldAlgEquiv W v p).toLinearEquiv.finiteDimensional

/-- The `p`-division field `divisionFieldAlg W v p` is Galois over `K_v`. -/
theorem divisionFieldAlg_isGalois
    {K : Type u} [Field K] [NumberField K]
    (W : WeierstrassCurve K) (v : HeightOneSpectrum (𝓞 K)) (p : ℕ) :
    IsGalois (v.adicCompletion K) (divisionFieldAlg W v p) := by
  let Kv := v.adicCompletion K
  have := WeierstrassCurve.isGalois_divisionField (W.baseChange Kv) p
  exact IsGalois.of_algEquiv (divisionFieldAlgEquiv W v p)

private lemma cast_point_some {L : Type u} [Field L] {E₁ E₂ : WeierstrassCurve L} (hE : E₁ = E₂)
    {x y : L} (h₁ : E₁.toAffine.Nonsingular x y) (h₂ : E₂.toAffine.Nonsingular x y) :
    cast (congrArg (fun E : WeierstrassCurve L ↦ E.toAffine.Point) hE)
      (WeierstrassCurve.Affine.Point.some x y h₁) =
      WeierstrassCurve.Affine.Point.some x y h₂ := by
  subst hE; rfl

private noncomputable def castPointAddEquiv {L : Type u} [Field L] [DecidableEq L]
    {E₁ E₂ : WeierstrassCurve L} (hE : E₁ = E₂) :
    E₁.toAffine.Point ≃+ E₂.toAffine.Point :=
  AddEquiv.mk (Equiv.cast (congrArg (fun E : WeierstrassCurve L ↦ E.toAffine.Point) hE))
    (by intro x y; subst hE; rfl)

private lemma nonsingular_map_of_injective {R S : Type*} [CommRing R] [CommRing S]
    (W : WeierstrassCurve R) {f : R →+* S} (hf : Function.Injective f) {x y : R}
    (h : W.toAffine.Nonsingular x y) :
    (W.map f).toAffine.Nonsingular (f x) (f y) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · have := congrArg f h.1
    simpa [WeierstrassCurve.Affine.equation_iff] using this
  · rcases h.2 with h1 | h1
    · left; intro he; apply h1; apply hf
      simpa [map_add, map_mul, map_pow, map_ofNat] using he
    · right; intro he; apply h1; apply hf
      simpa [map_neg, map_sub, map_add, map_mul] using he

/-- The cardinality of the mod-`p` inertia image `W.modPInertiaImage v p` equals the ramification
index of the `p`-division field `divisionFieldAlg W v p` over `K_v`. -/
theorem natCard_modPInertiaImage_eq_ramificationIndex
    {K : Type u} [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    [ValuativeRel ↥(divisionFieldAlg W v p)]
    [TopologicalSpace ↥(divisionFieldAlg W v p)]
    [IsNonarchimedeanLocalField ↥(divisionFieldAlg W v p)]
    [ValuativeExtension (v.adicCompletion K) ↥(divisionFieldAlg W v p)] :
    Nat.card (W.modPInertiaImage v p) =
      TauCeti.ramificationIndex (v.adicCompletion K) ↥(divisionFieldAlg W v p) := by
  classical
  let Kv := v.adicCompletion K
  let M := divisionFieldAlg W v p
  let ι_sep : SeparableClosure Kv →ₐ[Kv] AlgebraicClosure Kv :=
    IsScalarTower.toAlgHom Kv (SeparableClosure Kv) (AlgebraicClosure Kv)
  have : FiniteDimensional Kv M := divisionFieldAlg_finiteDimensional W v hp
  have : IsGalois Kv M := divisionFieldAlg_isGalois W v p
  let φ : TauCeti.inertiaSubgroup Kv →*
      Multiplicative (AddAut (W.torsionPoints K p)) :=
    (W.modPGaloisRep K p).comp (WeierstrassCurve.restrictInertiaHom K v)
  let res : TauCeti.inertiaSubgroup Kv →* Gal(M / Kv) :=
    (AlgEquiv.restrictNormalHom (↥M)).comp (TauCeti.inertiaSubgroup Kv).subtype
  have hker : φ.ker = res.ker := by
    let ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure Kv := IsAlgClosed.lift
    let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure Kv) := ι.toAlgebra
    have : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure Kv) :=
      IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
    have hbc_K : (W.baseChange Kv).baseChange (AlgebraicClosure Kv) =
        W.baseChange (AlgebraicClosure Kv) := by
      change (W.map (algebraMap K Kv)).map (algebraMap Kv (AlgebraicClosure Kv)) =
        W.map (algebraMap K (AlgebraicClosure Kv))
      rw [WeierstrassCurve.map_map]; rfl
    let ebc := castPointAddEquiv hbc_K.symm
    let liftPt : W.torsionPoints K p →+ (W.baseChange Kv).torsionPoints Kv p :=
      { toFun := fun P ↦ ⟨ebc (WeierstrassCurve.Affine.Point.map ι P.1), by
          rw [AddSubgroup.torsionBy.nsmul_iff]
          have h1 : p • WeierstrassCurve.Affine.Point.map ι P.1 = 0 := by
            rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.2,
              WeierstrassCurve.Affine.Point.map_zero]
          rw [← map_nsmul, h1, map_zero]⟩
        map_zero' := Subtype.ext (by
          change ebc (WeierstrassCurve.Affine.Point.map ι 0) = 0
          rw [WeierstrassCurve.Affine.Point.map_zero, map_zero])
        map_add' := fun P Q ↦ Subtype.ext (by
          change ebc (WeierstrassCurve.Affine.Point.map ι (P.1 + Q.1)) = _
          rw [map_add, map_add]; rfl) }
    have hlift_inj : Function.Injective liftPt := by
      rw [injective_iff_map_eq_zero]
      intro P hP
      have hP0' : ebc (WeierstrassCurve.Affine.Point.map ι P.1) = 0 := congrArg Subtype.val hP
      have hP0 : WeierstrassCurve.Affine.Point.map ι P.1 = 0 :=
        ebc.injective (by rw [map_zero]; exact hP0')
      apply Subtype.ext
      cases hP1 : P.1 with
      | zero => rfl
      | some x y hxy =>
          rw [hP1, WeierstrassCurve.Affine.Point.map_some] at hP0
          simp at hP0
    have hcardK : Nat.card (W.torsionPoints K p) = p ^ 2 := by
      have hpK : ((p : ℤ) : AlgebraicClosure K) ≠ 0 := by exact_mod_cast hp.ne_zero
      convert (W.baseChange (AlgebraicClosure K)).natCard_torsionBy (n := (p : ℤ)) hpK
      exact (Int.natAbs_natCast p).symm
    have hcardKv : Nat.card ((W.baseChange Kv).torsionPoints Kv p) = p ^ 2 := by
      have hpKv : ((p : ℤ) : AlgebraicClosure Kv) ≠ 0 := by exact_mod_cast hp.ne_zero
      convert ((W.baseChange Kv).baseChange (AlgebraicClosure Kv)).natCard_torsionBy
        (n := (p : ℤ)) hpKv
      exact (Int.natAbs_natCast p).symm
    have : Finite ((W.baseChange Kv).torsionPoints Kv p) :=
      Nat.finite_of_card_ne_zero (by rw [hcardKv]; exact pow_ne_zero 2 hp.ne_zero)
    have hlift_surj : Function.Surjective liftPt :=
      (hlift_inj.bijective_of_nat_card_le (by rw [hcardK, hcardKv])).surjective
    ext σ
    let σ' : Gal(AlgebraicClosure Kv / Kv) := (TauCeti.inertiaSubgroup Kv).subtype σ
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    have hres_app : ∀ (x : ↥M), ((res σ x : ↥M) : AlgebraicClosure Kv) = σ' x := fun x ↦ by
      change ((AlgEquiv.restrictNormalHom (↥M) σ' x : ↥M) : AlgebraicClosure Kv) = σ' x
      exact AlgEquiv.restrictNormal_commutes σ' M x
    have hres_iff : res σ = 1 ↔ σ' ∈ M.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff, AlgEquiv.ext_iff]
      constructor
      · intro h1 x hx
        have hco := congrArg (fun z : ↥M ↦ (z : AlgebraicClosure Kv)) (h1 ⟨x, hx⟩)
        rw [hres_app] at hco; exact hco
      · intro hfix ⟨x, hx⟩
        apply Subtype.ext
        rw [hres_app]; exact hfix x hx
    have hfix_iff : σ' ∈ M.fixingSubgroup ↔
        TauCeti.absoluteGaloisGroupRestrictEquiv Kv σ' ∈
          ((W.baseChange Kv).divisionField p).fixingSubgroup := by
      simp only [IntermediateField.mem_fixingSubgroup_iff, M, divisionFieldAlg,
        IntermediateField.mem_map]
      constructor
      · intro h y hy
        apply ι_sep.injective
        have hc : ι_sep ((TauCeti.absoluteGaloisGroupRestrictEquiv Kv σ') y) =
            σ' (ι_sep y) := by
          rw [TauCeti.absoluteGaloisGroupRestrictEquiv_apply]
          exact AlgEquiv.restrictNormal_commutes σ' (SeparableClosure Kv) y
        change ι_sep ((TauCeti.absoluteGaloisGroupRestrictEquiv Kv σ') y) = ι_sep y
        rw [hc]
        exact h (ι_sep y) ⟨y, hy, rfl⟩
      · rintro h x ⟨y, hy, rfl⟩
        have hc : σ' (ι_sep y) =
            ι_sep ((TauCeti.absoluteGaloisGroupRestrictEquiv Kv σ') y) := by
          rw [TauCeti.absoluteGaloisGroupRestrictEquiv_apply]
          exact (AlgEquiv.restrictNormal_commutes σ' (SeparableClosure Kv) y).symm
        change σ' (ι_sep y) = ι_sep y
        rw [hc, h y hy]
    have hdiv_iff : TauCeti.absoluteGaloisGroupRestrictEquiv Kv σ' ∈
          ((W.baseChange Kv).divisionField p).fixingSubgroup ↔
        ∀ Q : (W.baseChange Kv).torsionPoints Kv p,
          WeierstrassCurve.Affine.Point.map σ'.toAlgHom Q.1 = Q.1 := by
      rw [WeierstrassCurve.mem_fixingSubgroup_divisionField_iff,
        WeierstrassCurve.forall_smul_torsionCoeff_eq_self_iff (by exact_mod_cast hp.ne_zero) σ']
      exact ⟨fun h Q ↦ h Q.1 (AddSubgroup.torsionBy.nsmul_iff.mp Q.2),
        fun h Q hQ ↦ h ⟨Q, AddSubgroup.torsionBy.nsmul_iff.mpr hQ⟩⟩
    have hφ_iff : φ σ = 1 ↔ ∀ P : W.torsionPoints K p,
        WeierstrassCurve.Affine.Point.map
          ((WeierstrassCurve.restrictInertiaHom K v σ : Gal(AlgebraicClosure K / K))).toAlgHom
          P.1 = P.1 := by
      rw [show (1 : Multiplicative (AddAut (W.torsionPoints K p))) =
        Multiplicative.ofAdd 0 from rfl]
      constructor
      · intro h P
        have h' := congrArg (fun a : Multiplicative (AddAut (W.torsionPoints K p)) ↦
          ((Multiplicative.toAdd a P : W.torsionPoints K p) :
            (W.baseChange (AlgebraicClosure K)).toAffine.Point)) h
        change ((Multiplicative.toAdd (φ σ) P : W.torsionPoints K p) :
            (W.baseChange (AlgebraicClosure K)).toAffine.Point) = P.1 at h'
        dsimp [φ] at h'
        rwa [WeierstrassCurve.coe_modPGaloisRep_apply] at h'
      · intro h
        apply Multiplicative.toAdd.injective
        ext P
        simpa [φ, WeierstrassCurve.coe_modPGaloisRep_apply] using h P
    rw [hres_iff, hfix_iff, hdiv_iff, hφ_iff]
    have hebc_comm : ∀ (Q : (W.baseChange (AlgebraicClosure Kv)).toAffine.Point),
        WeierstrassCurve.Affine.Point.map σ'.toAlgHom (ebc Q) =
          ebc (WeierstrassCurve.Affine.Point.map (R := K) σ'.toAlgHom Q) := by
      intro Q
      cases hQ : Q with
      | zero =>
          have hz : ebc 0 = 0 := map_zero ebc
          change WeierstrassCurve.Affine.Point.map σ'.toAlgHom (ebc 0) =
            ebc (WeierstrassCurve.Affine.Point.map (R := K) σ'.toAlgHom 0)
          rw [hz, WeierstrassCurve.Affine.Point.map_zero,
            WeierstrassCurve.Affine.Point.map_zero, hz]
      | some x y hxy =>
          have h1 : ((W.baseChange Kv).baseChange (AlgebraicClosure Kv)).toAffine.Nonsingular
              x y := by rw [hbc_K]; exact hxy
          have h2' : (W.baseChange (AlgebraicClosure Kv)).toAffine.Nonsingular (σ' x) (σ' y) := by
            have hns := nonsingular_map_of_injective (W.baseChange (AlgebraicClosure Kv))
              σ'.toAlgHom.toRingHom.injective hxy
            convert hns using 1
            · exact (WeierstrassCurve.map_baseChange W σ'.toAlgHom).symm
            · rfl
            · rfl
          have h2 : ((W.baseChange Kv).baseChange (AlgebraicClosure Kv)).toAffine.Nonsingular
              (σ' x) (σ' y) := by rw [hbc_K]; exact h2'
          have he1 : ebc (WeierstrassCurve.Affine.Point.some x y hxy) =
              WeierstrassCurve.Affine.Point.some x y h1 :=
            cast_point_some hbc_K.symm hxy h1
          rw [he1, WeierstrassCurve.Affine.Point.map_some,
            WeierstrassCurve.Affine.Point.map_some]
          exact (cast_point_some hbc_K.symm h2' h2).symm
    let σK : Gal(AlgebraicClosure K / K) := WeierstrassCurve.restrictInertiaHom K v σ
    constructor
    · intro h Q
      obtain ⟨P, rfl⟩ := hlift_surj Q
      have hcomm : WeierstrassCurve.Affine.Point.map (R := K) σ'.toAlgHom
          (WeierstrassCurve.Affine.Point.map ι P.1) =
          WeierstrassCurve.Affine.Point.map ι
            (WeierstrassCurve.Affine.Point.map σK.toAlgHom P.1) := by
        cases hP1 : P.1 with
        | zero =>
            change WeierstrassCurve.Affine.Point.map (R := K) σ'.toAlgHom
              (WeierstrassCurve.Affine.Point.map ι 0) =
              WeierstrassCurve.Affine.Point.map ι (WeierstrassCurve.Affine.Point.map σK.toAlgHom 0)
            rw [WeierstrassCurve.Affine.Point.map_zero, WeierstrassCurve.Affine.Point.map_zero,
              WeierstrassCurve.Affine.Point.map_zero, WeierstrassCurve.Affine.Point.map_zero]
        | some x y hxy =>
            simp only [WeierstrassCurve.Affine.Point.map_some,
              WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨(WeierstrassCurve.restrictInertiaHom_commutes K v σ x).symm,
              (WeierstrassCurve.restrictInertiaHom_commutes K v σ y).symm⟩
      change WeierstrassCurve.Affine.Point.map σ'.toAlgHom (ebc _) = ebc _
      rw [hebc_comm, hcomm, h P]
    · intro h P
      let P' : W.torsionPoints K p := ⟨WeierstrassCurve.Affine.Point.map σK.toAlgHom P.1, by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul,
          AddSubgroup.torsionBy.nsmul_iff.mp P.2, WeierstrassCurve.Affine.Point.map_zero]⟩
      change P'.1 = P.1
      have hinj := hlift_inj (a₁ := P') (a₂ := P)
      refine congrArg Subtype.val (hinj (Subtype.ext ?_))
      have hcomm : WeierstrassCurve.Affine.Point.map ι P'.1 =
          WeierstrassCurve.Affine.Point.map (R := K) σ'.toAlgHom
            (WeierstrassCurve.Affine.Point.map ι P.1) := by
        dsimp [P']
        cases hP1 : P.1 with
        | zero =>
            change WeierstrassCurve.Affine.Point.map ι
              (WeierstrassCurve.Affine.Point.map σK.toAlgHom 0) =
              WeierstrassCurve.Affine.Point.map (R := K) σ'.toAlgHom
                (WeierstrassCurve.Affine.Point.map ι 0)
            simp [WeierstrassCurve.Affine.Point.map_zero]
        | some x y hxy =>
            simp only [WeierstrassCurve.Affine.Point.map_some,
              WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨WeierstrassCurve.restrictInertiaHom_commutes K v σ x,
              WeierstrassCurve.restrictInertiaHom_commutes K v σ y⟩
      change ebc (WeierstrassCurve.Affine.Point.map ι P'.1) = ebc _
      rw [hcomm, ← hebc_comm]
      exact h (liftPt P)
  have hle : res.range ≤ TauCeti.LocalFieldsRamification.lowerRamificationGroup Kv M 0 := by
    rintro _ ⟨σ, rfl⟩
    exact TauCeti.restrictNormal_mem_lowerRamificationGroup_zero M σ.2
  let F_sub : IntermediateField Kv M := IntermediateField.fixedField res.range
  let F_alg : IntermediateField Kv (AlgebraicClosure Kv) := F_sub.map M.val
  let eF : F_sub ≃ₐ[Kv] F_alg := IntermediateField.equivMap F_sub M.val
  have : FiniteDimensional Kv F_sub := IntermediateField.finiteDimensional_left F_sub
  have : FiniteDimensional Kv F_alg := eF.toLinearEquiv.finiteDimensional
  let _ := TauCeti.finiteIntermediateFieldValuativeRel Kv M F_sub
  let _ := TauCeti.finiteIntermediateFieldTopology Kv M F_sub
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField Kv M F_sub
  have := TauCeti.finiteIntermediateField_valuativeExtension Kv M F_sub
  have := IntermediateField.valuativeExtension_of_isNonarchimedeanLocalField F_sub
  let _ := TauCeti.finiteIntermediateFieldValuativeRel Kv (AlgebraicClosure Kv) F_alg
  let _ := TauCeti.finiteIntermediateFieldTopology Kv (AlgebraicClosure Kv) F_alg
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField Kv (AlgebraicClosure Kv) F_alg
  have := TauCeti.finiteIntermediateField_valuativeExtension Kv (AlgebraicClosure Kv) F_alg
  have hunr_alg : TauCeti.IsUnramified Kv F_alg := by
    rw [← TauCeti.inertiaSubgroup_le_fixingSubgroup_iff F_alg]
    intro σ hσ
    let σ' : Gal(AlgebraicClosure Kv / Kv) := (TauCeti.inertiaSubgroup Kv).subtype ⟨σ, hσ⟩
    change σ' ∈ F_alg.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    rintro x ⟨y, hy, rfl⟩
    have hy' : (res ⟨σ, hσ⟩) y = y := hy ⟨res ⟨σ, hσ⟩, ⟨⟨σ, hσ⟩, rfl⟩⟩
    have hco := congrArg (fun z : M ↦ (z : AlgebraicClosure Kv)) hy'
    change ((AlgEquiv.restrictNormalHom (↥M) σ') y : AlgebraicClosure Kv) =
      (y : AlgebraicClosure Kv) at hco
    rw [AlgEquiv.restrictNormalHom_apply] at hco
    exact hco
  have heF1 : TauCeti.ramificationIndex Kv F_sub = 1 := by
    rw [TauCeti.ramificationIndex_eq_of_algEquiv Kv F_sub F_alg eF]
    exact hunr_alg.ramificationIndex_eq_one
  have hunr_sub : TauCeti.IsUnramified Kv F_sub :=
    (TauCeti.isUnramified_iff_ramificationIndex_eq_one Kv F_sub).mpr heF1
  have hram_eq : TauCeti.ramificationIndex Kv M = TauCeti.ramificationIndex F_sub M :=
    (hunr_sub.ramificationIndex_tower_eq Kv F_sub M).symm
  have hram_le : TauCeti.ramificationIndex F_sub M ≤ Module.finrank F_sub M := by
    have hmul := TauCeti.ramificationIndex_mul_inertiaDegree F_sub M
    have hpos := TauCeti.inertiaDegree_pos (K := F_sub) (L := M)
    nlinarith
  have hfin_eq : Module.finrank F_sub M = Nat.card res.range :=
    IntermediateField.finrank_fixedField_eq_card res.range
  have hI_card : Nat.card (TauCeti.LocalFieldsRamification.lowerRamificationGroup Kv M 0) =
      TauCeti.ramificationIndex Kv M :=
    TauCeti.LocalFieldsRamification.natCard_lowerRamificationGroup_zero Kv M
  have hrange_eq : res.range = TauCeti.LocalFieldsRamification.lowerRamificationGroup Kv M 0 :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [hI_card, hram_eq, ← hfin_eq]; exact hram_le)
  have hcard_range : Nat.card (W.modPInertiaImage v p) = Nat.card res.range := by
    rw [WeierstrassCurve.modPInertiaImage_def]
    change Nat.card φ.range = Nat.card res.range
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv,
      ← Nat.card_congr (QuotientGroup.quotientKerEquivRange res).toEquiv, hker]
  rw [hcard_range, hrange_eq, hI_card]

/-- If an elliptic curve `WM` over a characteristic-zero field `M` has full `M`-rational
`p`-torsion (cardinality `p ^ 2`), then every `σ ∈ Gal(AlgebraicClosure M / M)` fixes all
geometric `p`-torsion points. -/
theorem forall_galois_fix_torsion_of_natCard_torsionBy
    {M : Type u} [Field M] [CharZero M] [DecidableEq M] [DecidableEq (AlgebraicClosure M)]
    (WM : WeierstrassCurve M) [WM.IsElliptic] {p : ℕ} (hp : p.Prime)
    (hcard_M : Nat.card (AddSubgroup.torsionBy WM.toAffine.Point (p : ℤ)) = p ^ 2)
    (σ : Gal(AlgebraicClosure M/M)) :
    ∀ Q : (WM.baseChange (AlgebraicClosure M)).toAffine.Point,
      p • Q = 0 → WeierstrassCurve.Affine.Point.map σ.toAlgHom Q = Q := by
  have hWM_self : WM.baseChange M = WM := WeierstrassCurve.map_id WM
  let eSelf := castPointAddEquiv hWM_self
  let hincl : AddSubgroup.torsionBy WM.toAffine.Point (p : ℤ) →+
      AddSubgroup.torsionBy (WM.baseChange (AlgebraicClosure M)).toAffine.Point (p : ℤ) :=
    { toFun := fun Q ↦ ⟨WeierstrassCurve.Affine.Point.map
        (Algebra.ofId M (AlgebraicClosure M)) (eSelf.symm Q.1), by
        rw [AddSubgroup.torsionBy.nsmul_iff]
        have hQ0 : p • eSelf.symm Q.1 = 0 := by
          rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp Q.2, map_zero]
        rw [← map_nsmul, hQ0, WeierstrassCurve.Affine.Point.map_zero]⟩
      map_zero' := Subtype.ext (by
        change WeierstrassCurve.Affine.Point.map
          (Algebra.ofId M (AlgebraicClosure M)) (eSelf.symm 0) = 0
        rw [map_zero, WeierstrassCurve.Affine.Point.map_zero])
      map_add' := fun Q₁ Q₂ ↦ Subtype.ext (by
        change WeierstrassCurve.Affine.Point.map
          (Algebra.ofId M (AlgebraicClosure M)) (eSelf.symm (Q₁.1 + Q₂.1)) = _
        rw [map_add, map_add]; rfl) }
  have hincl_inj : Function.Injective hincl := by
    rw [injective_iff_map_eq_zero]
    intro Q hQ
    have hQ0 : WeierstrassCurve.Affine.Point.map
        (Algebra.ofId M (AlgebraicClosure M)) (eSelf.symm Q.1) = 0 := congrArg Subtype.val hQ
    apply Subtype.ext; apply eSelf.symm.injective
    change eSelf.symm Q.1 = eSelf.symm 0
    rw [map_zero]
    cases hQ1 : eSelf.symm Q.1 with
    | zero => rfl
    | some x y hxy =>
        rw [hQ1, WeierstrassCurve.Affine.Point.map_some] at hQ0
        simp at hQ0
  have hcard_alg : Nat.card (AddSubgroup.torsionBy
      (WM.baseChange (AlgebraicClosure M)).toAffine.Point (p : ℤ)) = p ^ 2 := by
    have hpA : ((p : ℤ) : AlgebraicClosure M) ≠ 0 :=
      Int.cast_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
    have h0 := (WM.baseChange (AlgebraicClosure M)).natCard_torsionBy (n := (p : ℤ)) hpA
    rw [Int.natAbs_natCast] at h0
    have haux : ∀ d₁ d₂ : DecidableEq (AlgebraicClosure M),
        @Nat.card ↥(@AddSubgroup.torsionBy _
          (@WeierstrassCurve.Affine.Point.instAddCommGroup _ _
            (WM.baseChange (AlgebraicClosure M)).toAffine d₁) (p : ℤ)) =
        @Nat.card ↥(@AddSubgroup.torsionBy _
          (@WeierstrassCurve.Affine.Point.instAddCommGroup _ _
            (WM.baseChange (AlgebraicClosure M)).toAffine d₂) (p : ℤ)) :=
      fun d₁ d₂ ↦ by cases Subsingleton.elim d₁ d₂; rfl
    rw [← h0]
    exact haux _ _
  have : Finite (AddSubgroup.torsionBy
      (WM.baseChange (AlgebraicClosure M)).toAffine.Point (p : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_alg]; exact pow_ne_zero 2 hp.ne_zero)
  have hincl_surj : Function.Surjective hincl :=
    (hincl_inj.bijective_of_nat_card_le (by rw [hcard_M, hcard_alg])).surjective
  intro Q₀ hQ₀
  have hQ₀_tor : Q₀ ∈ AddSubgroup.torsionBy
      (WM.baseChange (AlgebraicClosure M)).toAffine.Point (p : ℤ) :=
    AddSubgroup.torsionBy.nsmul_iff.mpr hQ₀
  obtain ⟨Q, hQ⟩ := hincl_surj ⟨Q₀, hQ₀_tor⟩
  have hQ_val : WeierstrassCurve.Affine.Point.map
      (Algebra.ofId M (AlgebraicClosure M)) (eSelf.symm Q.1) = Q₀ := congrArg Subtype.val hQ
  rw [← hQ_val]
  have hcomp : σ.toAlgHom.comp (Algebra.ofId M (AlgebraicClosure M)) =
      Algebra.ofId M (AlgebraicClosure M) := by
    ext
  rw [WeierstrassCurve.Affine.Point.map_map, hcomp]

/-- Every automorphism of `AlgebraicClosure M` fixing an algebra `M` isomorphic to the
`p`-division field of an elliptic curve `Wv` over a characteristic-zero field `Kv` fixes all
geometric `p`-torsion points. -/
theorem forall_galois_fix_torsion_of_algEquiv
    {Kv M : Type u} [Field Kv] [CharZero Kv] [Field M] [Algebra Kv M]
    [DecidableEq (AlgebraicClosure M)]
    (Wv : WeierstrassCurve Kv) [Wv.IsElliptic] {p : ℕ} (hp : p.Prime)
    (eM : Wv.divisionField p ≃ₐ[Kv] M)
    (σ : Gal(AlgebraicClosure M/M)) :
    ∀ Q : ((Wv.baseChange M).baseChange (AlgebraicClosure M)).toAffine.Point,
      p • Q = 0 → WeierstrassCurve.Affine.Point.map σ.toAlgHom Q = Q := by
  classical
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap Kv M).injective
  let L := Wv.divisionField p
  have hpKv : ((p : ℕ) : Kv) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcard_div : Nat.card (AddSubgroup.torsionBy
      (Wv.baseChange ↥L).toAffine.Point (p : ℤ)) = p ^ 2 :=
    WeierstrassCurve.natCard_torsionBy_of_divisionField_le hpKv (le_refl _)
  let ePt : (Wv.baseChange ↥L).toAffine.Point ≃+ (Wv.baseChange M).toAffine.Point :=
    WeierstrassCurve.Affine.Point.mapEquiv Wv eM
  have hcard_M : Nat.card (AddSubgroup.torsionBy (Wv.baseChange M).toAffine.Point (p : ℤ)) =
      p ^ 2 := by
    rw [← hcard_div]
    exact Nat.card_congr (AddEquiv.torsionByCongr ePt (p : ℤ)).symm.toEquiv
  exact forall_galois_fix_torsion_of_natCard_torsionBy (Wv.baseChange M) hp hcard_M σ

/-- Every automorphism of `AlgebraicClosure (divisionFieldAlg W v p)` fixing
`divisionFieldAlg W v p` acts trivially on geometric `p`-torsion points. -/
theorem forall_galois_fix_torsion_divisionFieldAlg
    {K : Type u} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    [DecidableEq (AlgebraicClosure ↥(divisionFieldAlg W v p))]
    (σ : Gal(AlgebraicClosure ↥(divisionFieldAlg W v p)/↥(divisionFieldAlg W v p))) :
    ∀ Q : (((W.baseChange (v.adicCompletion K)).baseChange
      ↥(divisionFieldAlg W v p)).baseChange
        (AlgebraicClosure ↥(divisionFieldAlg W v p))).toAffine.Point,
      p • Q = 0 → WeierstrassCurve.Affine.Point.map σ.toAlgHom Q = Q := by
  exact forall_galois_fix_torsion_of_algEquiv (W.baseChange (v.adicCompletion K)) hp
    (divisionFieldAlgEquiv W v p) σ

end DivisionFieldRamification

section MinimalModelAndForward

/-- If `W` has potential good reduction at a dyadic prime `v`, then for any prime `p ≥ 3`, any
minimal model of `W` over the `p`-division field `divisionFieldAlg W v p` has good reduction
(by the Néron–Ogg–Shafarevich / Raynaud criterion). -/
theorem hasGoodReduction_minimal_divisionFieldAlg
    {K : Type u} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (v : HeightOneSpectrum (𝓞 K)) (hv2 : v ∈ NumberField.dyadicPrimes K)
    (hpg : W.HasPotentialGoodReduction (Localization.AtPrime v.asIdeal))
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    [ValuativeRel ↥(divisionFieldAlg W v p)]
    [TopologicalSpace ↥(divisionFieldAlg W v p)]
    [IsNonarchimedeanLocalField ↥(divisionFieldAlg W v p)]
    [ValuativeExtension (v.adicCompletion K) ↥(divisionFieldAlg W v p)]
    {C : WeierstrassCurve.VariableChange ↥(divisionFieldAlg W v p)}
    {W_min : WeierstrassCurve ↥(divisionFieldAlg W v p)}
    [W_min.IsElliptic]
    [WeierstrassCurve.IsMinimal ↥(ValuativeRel.valuation ↥(divisionFieldAlg W v p)).integer W_min]
    (hC : C • ((W.baseChange (v.adicCompletion K)).baseChange ↥(divisionFieldAlg W v p)) = W_min) :
    WeierstrassCurve.HasGoodReduction ↥(ValuativeRel.valuation ↥(divisionFieldAlg W v p)).integer
      W_min := by
  classical
  let Kv := v.adicCompletion K
  let M := divisionFieldAlg W v p
  let WM := (W.baseChange Kv).baseChange ↥M
  have hpgM : WM.HasPotentialGoodReduction ↥(ValuativeRel.valuation ↥M).integer :=
    hasPotentialGoodReduction_adicCompletion_extension W v hpg
  have hpg_min : W_min.HasPotentialGoodReduction ↥(ValuativeRel.valuation ↥M).integer := by
    rw [← hC, WeierstrassCurve.hasPotentialGoodReduction_smul]; exact hpgM
  have hp_res : ((p : ℕ) :
      IsLocalRing.ResidueField ↥(ValuativeRel.valuation ↥M).integer) ≠ 0 := by
    intro h0
    have hp_max : (p : ↥(ValuativeRel.valuation ↥M).integer) ∈
        IsLocalRing.maximalIdeal ↥(ValuativeRel.valuation ↥M).integer := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]; exact h0
    exact prime_ge_three_notMem_maximalIdeal v hv2 hp hp3 hp_max
  apply WeierstrassCurve.HasPotentialGoodReduction.hasGoodReduction_of_forall_mem_inertiaSubgroup
    hpg_min hp3 hp_res
  intro σ _ P hP
  let σ' : Gal(AlgebraicClosure ↥M / ↥M) := σ
  let eAlg : ((C • WM).baseChange (AlgebraicClosure ↥M)).toAffine.Point ≃+
      (WM.baseChange (AlgebraicClosure ↥M)).toAffine.Point :=
    WM.pointEquivVariableChange (AlgebraicClosure ↥M) C
  have hC_alg : (C • WM).baseChange (AlgebraicClosure ↥M) =
      W_min.baseChange (AlgebraicClosure ↥M) :=
    congrArg (fun E ↦ E.baseChange (AlgebraicClosure ↥M)) hC
  let eMin := castPointAddEquiv hC_alg.symm
  have hQ0_tor : p • eAlg (eMin P) = 0 := by
    have h1 : p • eMin P = 0 := by rw [← map_nsmul, hP, map_zero]
    rw [← map_nsmul, h1, map_zero]
  have hQ_fix := forall_galois_fix_torsion_divisionFieldAlg W v hp σ' (eAlg (eMin P)) hQ0_tor
  have heMin_comm : eMin (WeierstrassCurve.Affine.Point.map σ'.toAlgHom P) =
      WeierstrassCurve.Affine.Point.map σ'.toAlgHom (eMin P) := by
    cases hP1 : P with
    | zero =>
        change eMin (WeierstrassCurve.Affine.Point.map σ'.toAlgHom 0) =
          WeierstrassCurve.Affine.Point.map σ'.toAlgHom (eMin 0)
        rw [WeierstrassCurve.Affine.Point.map_zero, map_zero,
          WeierstrassCurve.Affine.Point.map_zero]
    | some x y hxy =>
        have h1 : ((C • WM).baseChange (AlgebraicClosure ↥M)).toAffine.Nonsingular x y := by
          rw [hC_alg]; exact hxy
        have h2' : (W_min.baseChange (AlgebraicClosure ↥M)).toAffine.Nonsingular
            (σ' x) (σ' y) := by
          have hns := nonsingular_map_of_injective (W_min.baseChange (AlgebraicClosure ↥M))
            σ'.toAlgHom.toRingHom.injective hxy
          convert hns using 1
          · exact (WeierstrassCurve.map_baseChange W_min σ'.toAlgHom).symm
          · rfl
          · rfl
        have h2 : ((C • WM).baseChange (AlgebraicClosure ↥M)).toAffine.Nonsingular
            (σ' x) (σ' y) := by rw [hC_alg]; exact h2'
        have he1 : eMin (WeierstrassCurve.Affine.Point.some x y hxy) =
            WeierstrassCurve.Affine.Point.some x y h1 :=
          cast_point_some hC_alg.symm hxy h1
        rw [WeierstrassCurve.Affine.Point.map_some, he1,
          WeierstrassCurve.Affine.Point.map_some]
        exact cast_point_some hC_alg.symm h2' h2
  have hP_fix : eAlg (eMin (WeierstrassCurve.Affine.Point.map σ'.toAlgHom P)) =
      eAlg (eMin P) := by
    rw [heMin_comm]
    have hcomm := WeierstrassCurve.map_pointEquivVariableChange WM (AlgebraicClosure ↥M) C
      σ'.toAlgHom (eMin P)
    dsimp [eAlg]
    rw [← hcomm]
    exact hQ_fix
  exact eMin.injective (eAlg.injective hP_fix)

private lemma normalizedValuation_eq_one_of_integer_mem
    (M : Type u) [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    (x : Mˣ) (h1 : (x : M) ∈ (ValuativeRel.valuation M).integer)
    (h2 : ((x⁻¹ : Mˣ) : M) ∈ (ValuativeRel.valuation M).integer) :
    TauCeti.normalizedValuation M x = 1 := by
  let x_int : (↥(ValuativeRel.valuation M).integer)ˣ :=
    ⟨⟨x, h1⟩, ⟨(x⁻¹ : Mˣ), h2⟩, Subtype.ext x.mul_inv, Subtype.ext x.inv_mul⟩
  have hnv : TauCeti.normalizedValuationWithZero M (x : M) = 1 :=
    (TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one).mp (Units.isUnit x_int)
  have hcoe : (TauCeti.normalizedValuation M x : WithZero (Multiplicative ℤ)) = 1 := by
    rw [← TauCeti.normalizedValuationWithZero_coe]; exact hnv
  exact WithZero.coe_inj.mp hcoe

/-- If an admissible change of variables `C` carries `W` over a local field extension `M / K_v` to
a good-reduction model `W₀`, then `12 · v_M(C.u) = e(M / K_v) · v(Δ(W))`. -/
theorem twelve_mul_toAdd_normalizedValuation_u_eq
    {K : Type u} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (v : HeightOneSpectrum (𝓞 K))
    {M : Type u} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
    [Algebra (v.adicCompletion K) M] [ValuativeExtension (v.adicCompletion K) M]
    {C : WeierstrassCurve.VariableChange M}
    {W₀ : WeierstrassCurve M} (hC : C • ((W.baseChange (v.adicCompletion K)).baseChange M) = W₀)
    (hgood : WeierstrassCurve.HasGoodReduction ↥(ValuativeRel.valuation M).integer W₀) :
    (12 : ℤ) * Multiplicative.toAdd (TauCeti.normalizedValuation M C.u) =
      (TauCeti.ramificationIndex (v.adicCompletion K) M : ℤ) * (v.valuation K).ord W.Δ := by
  let Kv := v.adicCompletion K
  let WM := (W.baseChange Kv).baseChange M
  have hΔ_val : (IsDiscreteValuationRing.maximalIdeal
      ↥(ValuativeRel.valuation M).integer).valuation M W₀.Δ = 1 := hgood.goodReduction
  have hΔ_min_ne : W₀.Δ ≠ 0 := hgood.isElliptic.isUnit.ne_zero
  have hΔ_W_ne : W.Δ ≠ 0 := ‹W.IsElliptic›.isUnit.ne_zero
  have hΔ_Kv_ne : (W.baseChange Kv).Δ ≠ 0 := by
    change (W.map (algebraMap K Kv)).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff (algebraMap K Kv) (RingHom.injective _)).mpr hΔ_W_ne
  have hΔ_M_ne : WM.Δ ≠ 0 := by
    change ((W.baseChange Kv).map (algebraMap Kv M)).Δ ≠ 0
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff (algebraMap Kv M) (RingHom.injective _)).mpr hΔ_Kv_ne
  let uΔmin : Mˣ := Units.mk0 W₀.Δ hΔ_min_ne
  have hΔ_min_eq1 : TauCeti.normalizedValuation M uΔmin = 1 := by
    apply normalizedValuation_eq_one_of_integer_mem
    · rw [← valuationSubring_maximalIdeal_eq_integer M]
      change (uΔmin : M) ∈ ((IsDiscreteValuationRing.maximalIdeal
        ↥(ValuativeRel.valuation M).integer).valuation M).valuationSubring
      rw [Valuation.mem_valuationSubring_iff]; exact le_of_eq hΔ_val
    · rw [← valuationSubring_maximalIdeal_eq_integer M]
      change ((uΔmin⁻¹ : Mˣ) : M) ∈ ((IsDiscreteValuationRing.maximalIdeal
        ↥(ValuativeRel.valuation M).integer).valuation M).valuationSubring
      rw [Valuation.mem_valuationSubring_iff, Units.val_inv_eq_inv_val, map_inv₀]
      change ((IsDiscreteValuationRing.maximalIdeal
        ↥(ValuativeRel.valuation M).integer).valuation M W₀.Δ)⁻¹ ≤ 1
      rw [hΔ_val, inv_one]
  have hΔ_rel : uΔmin = C.u⁻¹ ^ 12 * Units.mk0 WM.Δ hΔ_M_ne := by
    apply Units.ext; dsimp [uΔmin]; rw [← hC, WeierstrassCurve.variableChange_Δ]
  have htoAdd_eq : (12 : ℤ) * Multiplicative.toAdd (TauCeti.normalizedValuation M C.u) =
      Multiplicative.toAdd (TauCeti.normalizedValuation M (Units.mk0 WM.Δ hΔ_M_ne)) := by
    have h := congrArg (fun x ↦ Multiplicative.toAdd (TauCeti.normalizedValuation M x)) hΔ_rel
    rw [hΔ_min_eq1, toAdd_one, map_mul, map_pow, map_inv, toAdd_mul, toAdd_pow, toAdd_inv,
      nsmul_eq_mul] at h
    push_cast at h
    linarith
  have hΔM_alg : Units.mk0 WM.Δ hΔ_M_ne =
      Units.map (algebraMap Kv M : Kv →* M) (Units.mk0 (W.baseChange Kv).Δ hΔ_Kv_ne) := by
    apply Units.ext; exact WeierstrassCurve.map_Δ (W.baseChange Kv) (algebraMap Kv M)
  have hΔKv_alg : Units.mk0 (W.baseChange Kv).Δ hΔ_Kv_ne =
      Units.map (algebraMap K Kv : K →* Kv) (Units.mk0 W.Δ hΔ_W_ne) := by
    apply Units.ext; exact WeierstrassCurve.map_Δ W (algebraMap K Kv)
  rw [htoAdd_eq, hΔM_alg, TauCeti.toAdd_normalizedValuation_algebraMap, hΔKv_alg,
    ← ord_eq_toAdd_normalizedValuation v hΔ_W_ne]

/-- Forward direction of the dyadic inertia criterion: if `W` has potential good reduction at a
dyadic prime `v` and `3 ∤ (v.valuation K).ord W.Δ`, then for every prime `p ≥ 3`,
`3 ∣ Nat.card (W.modPInertiaImage v p)`. -/
theorem three_dvd_inertia_of_not_three_dvd_ord
    {K : Type u} [Field K] [NumberField K] [DecidableEq (AlgebraicClosure K)]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (v : HeightOneSpectrum (𝓞 K)) (hv2 : v ∈ NumberField.dyadicPrimes K)
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hpg : W.HasPotentialGoodReduction (Localization.AtPrime v.asIdeal))
    (hndvd : ¬ (3 : ℤ) ∣ (v.valuation K).ord W.Δ) :
    3 ∣ Nat.card (W.modPInertiaImage v p) := by
  let Kv := v.adicCompletion K
  let M := divisionFieldAlg W v p
  have : FiniteDimensional Kv M := divisionFieldAlg_finiteDimensional W v hp
  let _ := TauCeti.finiteIntermediateFieldValuativeRel Kv (AlgebraicClosure Kv) M
  let _ := TauCeti.finiteIntermediateFieldTopology Kv (AlgebraicClosure Kv) M
  have := TauCeti.finiteIntermediateField_isNonarchimedeanLocalField Kv (AlgebraicClosure Kv) M
  have := TauCeti.finiteIntermediateField_valuativeExtension Kv (AlgebraicClosure Kv) M
  rw [natCard_modPInertiaImage_eq_ramificationIndex W v hp]
  let WM := (W.baseChange Kv).baseChange ↥M
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_smul_eq_minimal
    ↥(ValuativeRel.valuation ↥M).integer WM
  have : (WeierstrassCurve.minimal ↥(ValuativeRel.valuation ↥M).integer WM).IsElliptic :=
    WeierstrassCurve.isElliptic_minimal _ WM
  have : WeierstrassCurve.IsMinimal ↥(ValuativeRel.valuation ↥M).integer
      (WeierstrassCurve.minimal ↥(ValuativeRel.valuation ↥M).integer WM) := inferInstance
  have hgood := hasGoodReduction_minimal_divisionFieldAlg W v hv2 hpg hp hp3 hC
  have heq := twelve_mul_toAdd_normalizedValuation_u_eq W v hC hgood
  have hdvd3 : (3 : ℤ) ∣ (TauCeti.ramificationIndex Kv ↥M : ℤ) * (v.valuation K).ord W.Δ := by
    rw [← heq]
    exact ⟨4 * Multiplicative.toAdd (TauCeti.normalizedValuation ↥M C.u), by ring⟩
  have h3prime : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  rcases h3prime.dvd_or_dvd hdvd3 with h3e | h3ord
  · exact Int.ofNat_dvd.mp h3e
  · exact False.elim (hndvd h3ord)

end MinimalModelAndForward

end PaperLib.NumberTheory
