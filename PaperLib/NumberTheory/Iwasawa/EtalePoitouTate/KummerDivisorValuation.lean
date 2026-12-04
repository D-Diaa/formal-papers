module

public import PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer
public import PaperLib.NumberTheory.Iwasawa.UnramifiedTateTwist
public import TauCeti.FieldTheory.GaloisCohomology.EquivariantKummer

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.Unramified.Basic
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.RamificationInertia.Galois
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.FractionalIdeal.Extended
import TauCeti.RingTheory.RamificationInertia.Unramified

/-!
# Equivariant Kummer Divisor Valuations on $S$-Ramified Extensions

This module constructs the canonical divisor-valuation homomorphism
$$\nu_S : H^1(N_E, \mu_\ell)^{G_E / N_E} \longrightarrow
  \bigoplus_{v \notin S} \mathbb{Z} / \ell \mathbb{Z}$$
on conjugation-invariant $S$-ramified Kummer classes of an algebraic number field $E$:

1. **Equivariant Kummer dictionary (`unramifiedKummerEquiv`, `smul_unramifiedKummerEquiv`,
   `kummerConjInv_iff_powerInv`)**: identifies $H^1(N_E, \mu_\ell)$ Galois-equivariantly with
   $M_E^\times / (M_E^\times)^\ell$.
2. **Well-definedness and additivity (`kummerDivisorHom`, `kummerDivisorHom_apply_mem`)**: proves
   that normalized prime valuations modulo $\ell$ outside $S$ are independent of the finite Galois
   layer $L \in \mathrm{unramifiedSepSet}\,E\,S$ and the prime $w \mid v$ for
   conjugation-invariant Kummer classes.
3. **Global injectivity and principal-divisor compatibility (`kummerDivisorHom_injective`,
   `kummerDivisorHom_resConj1`)**: whenever $S \supseteq S_\ell(E)$, radical closure forces
   $\nu_S$ to be injective, while global Kummer classes from $E^\times$ map to their principal
   divisor multiplicities outside $S$.

## Main declarations

* `count_span_eq_of_unramified`, `normalClosure_mem_sepSet`: unramified valuation invariance and
  canonical finite Galois layers inside $M_E$.
* `unramifiedKummerEquiv`, `smul_unramifiedKummerEquiv`, `kummerConjInv_iff_powerInv`: equivariant
  Kummer isomorphism on $N_E = \mathrm{Gal}(E^{\mathrm{sep}} / M_E)$.
* `kummerDivisorHom`, `kummerDivisorHom_apply_mem`, `kummerDivisorHom_injective`,
  `kummerDivisorHom_resConj1`, `kummerDivisorHom_inj_rat3`: divisor valuation homomorphism,
  injectivity, principal-divisor formula, and ground witness over $\mathbb{Q}$ at $\ell = 3$.
-/

public section

noncomputable section

open IsDedekindDomain PaperLib.NumberTheory.Iwasawa NumberField TauCeti
open PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer
open scoped NumberField PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer Pointwise
  Topology
  nonZeroDivisors

namespace PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.KummerDivisorValuation

section DivisorValuation

/-- In an extension unramified above `v`, prime multiplicity of an extended principal
fractional ideal equals its downstairs multiplicity. -/
theorem count_span_eq_of_unramified {F L₁ L₂ : Type*} [Field F]
    [Field L₁] [NumberField L₁] [Algebra F L₁]
    [Field L₂] [NumberField L₂] [Algebra F L₂] [Algebra L₁ L₂] [IsScalarTower F L₁ L₂]
    {v : HeightOneSpectrum (𝓞 F)} (hur₂ : Algebra.IsUnramifiedIn (𝓞 L₂) v.asIdeal)
    (w₂ : HeightOneSpectrum (𝓞 L₂)) (hw₂ : w₂.asIdeal.LiesOver v.asIdeal) (a : L₁ˣ) :
    FractionalIdeal.count L₂ w₂
        (FractionalIdeal.spanSingleton (𝓞 L₂)⁰ (algebraMap L₁ L₂ (a : L₁))) =
      FractionalIdeal.count L₁ (w₂.under (𝓞 L₁))
        (FractionalIdeal.spanSingleton (𝓞 L₁)⁰ (a : L₁)) := by
  have : w₂.asIdeal.LiesOver v.asIdeal := hw₂
  let : Algebra (𝓞 L₁) (𝓞 L₂) := NumberField.inst_ringOfIntegersAlgebra L₁ L₂
  have : IsScalarTower (𝓞 F) (𝓞 L₁) (𝓞 L₂) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ RingOfIntegers.ext
      (IsScalarTower.algebraMap_apply F L₁ L₂ (r : F))
  have hinj : Function.Injective (algebraMap (𝓞 L₁) (𝓞 L₂)) := fun x y hxy ↦
    RingOfIntegers.ext ((algebraMap L₁ L₂).injective (congrArg (algebraMap (𝓞 L₂) L₂) hxy))
  have : Algebra.IsIntegral (𝓞 L₁) (𝓞 L₂) :=
    ⟨fun x ↦ IsIntegral.tower_top (Algebra.IsIntegral.isIntegral (R := ℤ) x)⟩
  have : FaithfulSMul (𝓞 L₁) (𝓞 L₂) :=
    FaithfulSMul.of_field_isFractionRing (𝓞 L₁) (𝓞 L₂) L₁ L₂
  have hf : (𝓞 L₁)⁰ ≤ Submonoid.comap (algebraMap (𝓞 L₁) (𝓞 L₂)) (𝓞 L₂)⁰ :=
    nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj
  have hloc_eq : IsLocalization.map L₂ (algebraMap (𝓞 L₁) (𝓞 L₂)) hf (a : L₁) =
      algebraMap L₁ L₂ (a : L₁) := by
    obtain ⟨n, d, _, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 L₁) (a : L₁)
    rw [← hnd, map_div₀, map_div₀, IsLocalization.map_eq hf n, IsLocalization.map_eq hf d]
    rfl
  have hext : FractionalIdeal.extended L₂ hf
      (FractionalIdeal.spanSingleton (𝓞 L₁)⁰ (a : L₁)) =
      FractionalIdeal.spanSingleton (𝓞 L₂)⁰ (algebraMap L₁ L₂ (a : L₁)) := by
    rw [FractionalIdeal.extended_spanSingleton L₂ hf (a : L₁), hloc_eq]
  rw [← hext, FractionalIdeal.count_extended]
  have : Algebra.IsUnramifiedAt (𝓞 F) w₂.asIdeal := hur₂ w₂.asIdeal w₂.isPrime hw₂
  have : IsScalarTower (𝓞 F) (𝓞 L₁) (Localization.AtPrime w₂.asIdeal) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L₂) (Localization.AtPrime w₂.asIdeal),
        IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L₁) (𝓞 L₂),
        ← IsScalarTower.algebraMap_apply (𝓞 L₁) (𝓞 L₂) (Localization.AtPrime w₂.asIdeal)]
  have hur_rel : Algebra.IsUnramifiedAt (𝓞 L₁) w₂.asIdeal :=
    Algebra.FormallyUnramified.of_restrictScalars (𝓞 F) (𝓞 L₁) (Localization.AtPrime w₂.asIdeal)
  have : Module.Finite (𝓞 L₁) (𝓞 L₂) :=
    IsIntegralClosure.finite (𝓞 L₁) L₁ L₂ (𝓞 L₂)
  have hram₁ : (w₂.under (𝓞 L₁)).asIdeal.ramificationIdx' w₂.asIdeal = 1 := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx (w₂.under (𝓞 L₁)).asIdeal w₂.asIdeal
      (w₂.under (𝓞 L₁)).ne_bot]
    exact (Ideal.isUnramifiedAt_iff_ramificationIdx_eq_one_and_isSeparable_residueField
      (R := 𝓞 L₁) w₂.asIdeal).mp hur_rel |>.1
  rw [hram₁, Nat.cast_one, one_mul]

private lemma smul_asIdeal_ne_bot {E L : Type*} [Field E] [Field L] [Algebra E L]
    (σ : L ≃ₐ[E] L) (w : HeightOneSpectrum (𝓞 L)) : σ • w.asIdeal ≠ ⊥ := by
  intro h0
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  have hmem : σ • y ∈ σ • w.asIdeal := by
    rw [Ideal.pointwise_smul_def]
    exact Ideal.mem_map_of_mem _ hy
  rw [h0, Ideal.mem_bot] at hmem
  have h1 := congrArg (algebraMap (𝓞 L) L) hmem
  rw [NumberField.algebraMap_smul_eq_apply, map_zero] at h1
  exact hy0 (RingOfIntegers.ext ((map_eq_zero_iff σ σ.injective).mp h1))

private lemma mem_smul_asIdeal_iff {E L : Type*} [Field E] [Field L] [Algebra E L]
    (σ : L ≃ₐ[E] L) (w : HeightOneSpectrum (𝓞 L)) (x : 𝓞 L) :
    x ∈ σ • w.asIdeal ↔ (RingOfIntegers.mapRingEquiv σ.toRingEquiv.symm) x ∈ w.asIdeal := by
  have hsurj : Function.Surjective (MulSemiringAction.toRingHom (L ≃ₐ[E] L) (𝓞 L) σ) :=
    fun z ↦ ⟨σ⁻¹ • z, smul_inv_smul σ z⟩
  rw [Ideal.pointwise_smul_def, Ideal.mem_map_iff_of_surjective _ hsurj]
  refine ⟨?_, fun hx ↦ ⟨(RingOfIntegers.mapRingEquiv σ.toRingEquiv.symm) x, hx, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    have heq : (RingOfIntegers.mapRingEquiv σ.toRingEquiv.symm) (σ • y) = y := by
      apply RingOfIntegers.ext
      change σ.symm (algebraMap (𝓞 L) L (σ • y)) = algebraMap (𝓞 L) L y
      rw [NumberField.algebraMap_smul_eq_apply, σ.symm_apply_apply]
    change (RingOfIntegers.mapRingEquiv σ.toRingEquiv.symm) (σ • y) ∈ w.asIdeal
    rwa [heq]
  · apply RingOfIntegers.ext
    change algebraMap (𝓞 L) L (σ • (RingOfIntegers.mapRingEquiv σ.toRingEquiv.symm x)) =
      algebraMap (𝓞 L) L x
    rw [NumberField.algebraMap_smul_eq_apply]
    exact σ.apply_symm_apply (algebraMap (𝓞 L) L x)

private lemma count_spanSingleton_smul_prime {E L : Type*} [Field E]
    [Field L] [NumberField L] [Algebra E L]
    (σ : L ≃ₐ[E] L) (w : HeightOneSpectrum (𝓞 L)) (a : Lˣ) :
    FractionalIdeal.count L ⟨σ • w.asIdeal, inferInstance, smul_asIdeal_ne_bot σ w⟩
        (FractionalIdeal.spanSingleton (𝓞 L)⁰ (σ (a : L))) =
      FractionalIdeal.count L w (FractionalIdeal.spanSingleton (𝓞 L)⁰ (a : L)) := by
  let wσ : HeightOneSpectrum (𝓞 L) := ⟨σ • w.asIdeal, inferInstance, smul_asIdeal_ne_bot σ w⟩
  have hcnt₁ := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation L wσ
    (Units.map (σ.toRingEquiv.toMonoidHom : L →* L) a)
  have hcnt₂ := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation L w a
  rw [coe_toPrincipalIdeal] at hcnt₁ hcnt₂
  have hu_coe : (((Units.map (σ.toRingEquiv.toMonoidHom : L →* L) a : Lˣ) : L)) = σ (a : L) := rfl
  rw [hu_coe] at hcnt₁
  change FractionalIdeal.count L wσ (FractionalIdeal.spanSingleton (𝓞 L)⁰ (σ (a : L))) = _
  rw [hcnt₁, hcnt₂]
  congr 2
  obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 L) (a : L)
  have hn0 : n ≠ 0 := by
    intro h0
    apply a.ne_zero
    rw [← hnd, h0, map_zero, zero_div]
  let eInt := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hσ_div : σ (a : L) = algebraMap (𝓞 L) L (eInt n) / algebraMap (𝓞 L) L (eInt d) := by
    rw [← hnd, map_div₀]
    rfl
  rw [hσ_div, ← hnd, map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap]
  have hwσ_map : wσ.asIdeal = Ideal.map eInt.toRingHom w.asIdeal := by
    ext z
    rw [mem_smul_asIdeal_iff σ w z, Ideal.mem_map_iff_of_surjective eInt.toRingHom eInt.surjective]
    refine ⟨fun hz ↦ ⟨eInt.symm z, hz, eInt.apply_symm_apply z⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    change eInt.symm (eInt y) ∈ w.asIdeal
    rwa [eInt.symm_apply_apply]
  have hw_map : w.asIdeal = Ideal.map eInt.symm.toRingHom wσ.asIdeal := by
    rw [hwσ_map, Ideal.map_map]
    have hid : eInt.symm.toRingHom.comp eInt.toRingHom = RingHom.id (𝓞 L) :=
      RingHom.ext eInt.symm_apply_apply
    rw [hid, Ideal.map_id]
  have hint_eq : ∀ x : 𝓞 L, x ≠ 0 → wσ.intValuation (eInt x) = w.intValuation x := by
    intro x hx
    have hex0 : eInt x ≠ 0 := (map_ne_zero_iff eInt eInt.injective).mpr hx
    rw [HeightOneSpectrum.intValuation_if_neg w hx,
      HeightOneSpectrum.intValuation_if_neg wσ hex0]
    congr 3
    apply le_antisymm
    · rw [HeightOneSpectrum.le_count_associates_iff_le_pow w
          (Ideal.span_singleton_eq_bot.not.mpr hx),
        Ideal.span_singleton_le_iff_mem]
      have hle_wσ : Ideal.span {eInt x} ≤ wσ.asIdeal ^
          (Associates.mk wσ.asIdeal).count (Associates.mk (Ideal.span {eInt x})).factors :=
        (HeightOneSpectrum.le_count_associates_iff_le_pow wσ
          (Ideal.span_singleton_eq_bot.not.mpr hex0) _).mp le_rfl
      have hex_mem := hle_wσ (Ideal.mem_span_singleton_self (eInt x))
      have hmap_mem := Ideal.mem_map_of_mem eInt.symm.toRingHom hex_mem
      rw [Ideal.map_pow, ← hw_map] at hmap_mem
      change eInt.symm (eInt x) ∈ _ at hmap_mem
      rwa [eInt.symm_apply_apply] at hmap_mem
    · rw [HeightOneSpectrum.le_count_associates_iff_le_pow wσ
          (Ideal.span_singleton_eq_bot.not.mpr hex0),
        Ideal.span_singleton_le_iff_mem]
      have hle_w : Ideal.span {x} ≤ w.asIdeal ^
          (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {x})).factors :=
        (HeightOneSpectrum.le_count_associates_iff_le_pow w
          (Ideal.span_singleton_eq_bot.not.mpr hx) _).mp le_rfl
      have hx_mem := hle_w (Ideal.mem_span_singleton_self x)
      have hmap_mem := Ideal.mem_map_of_mem eInt.toRingHom hx_mem
      rwa [Ideal.map_pow, ← hwσ_map] at hmap_mem
  rw [hint_eq n hn0, hint_eq d (nonZeroDivisors.ne_zero hd)]

private def h1CongrSubgroup {G M : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    {N₁ N₂ : Subgroup G} (hN : N₁ = N₂) :
    ContCohomology.H1 N₁ M ≃+ ContCohomology.H1 N₂ M :=
  hN ▸ AddEquiv.refl _

private lemma smul_h1CongrSubgroup {G M : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    {N₁ N₂ : Subgroup G} [N₁.Normal] [N₂.Normal] (hN : N₁ = N₂) (g : G)
    (y : ContCohomology.H1 N₁ M) :
    g • h1CongrSubgroup hN y = h1CongrSubgroup hN (g • y) := by
  subst hN
  rfl

private lemma explicitRes1_h1CongrSubgroup {G M : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    {N₁ N₂ : Subgroup G} (hN : N₁ = N₂) (z : ContCohomology.H1 G M) :
    h1CongrSubgroup hN (ContCohomology.explicitRes1 G M N₁ z) =
      ContCohomology.explicitRes1 G M N₂ z := by
  subst hN
  rfl

private def kummerFieldEquiv (E : Type*) [Field E] [CharZero E] (ℓ : ℕ)
    [hℓ : Fact ℓ.Prime] (ME : IntermediateField E (SeparableClosure E)) :
    Additive (powerClassQuotient (↥ME)ˣ ℓ) ≃+
      ContCohomology.H1 ME.fixingSubgroup (KummerCoeff E ℓ) :=
  let hℓ_unit : IsUnit (ℓ : E) := IsUnit.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
  (fixingSubgroupKummerEquiv ME.val hℓ_unit).trans
    (h1CongrSubgroup (congrArg IntermediateField.fixingSubgroup ME.fieldRange_val))

private lemma smul_fixingSubgroupKummerEquiv_ringEquiv {E M : Type*} [Field E] [CharZero E]
    [Field M] [Algebra E M] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (ι : M →ₐ[E] SeparableClosure E) [ι.fieldRange.fixingSubgroup.Normal]
    (g : AbsoluteGaloisGroup E) (τ : M ≃ₐ[E] M) (hτ : ∀ z : M, ι (τ z) = g (ι z))
    (x : Additive (powerClassQuotient Mˣ ℓ)) :
    g • fixingSubgroupKummerEquiv ι (IsUnit.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) x =
      fixingSubgroupKummerEquiv ι (IsUnit.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero))
        (MonoidHom.toAdditive (powerClassMap ℓ (Units.map τ.toRingEquiv.toMonoidHom)) x) :=
  smul_fixingSubgroupKummerEquiv ι (IsUnit.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero))
    g τ.toAlgHom hτ x

private lemma smul_kummerFieldEquiv (E : Type*) [Field E] [CharZero E] (ℓ : ℕ)
    [hℓ : Fact ℓ.Prime] (ME : IntermediateField E (SeparableClosure E)) [Normal E ME]
    [ME.fixingSubgroup.Normal] (g : AbsoluteGaloisGroup E)
    (x : Additive (powerClassQuotient (↥ME)ˣ ℓ)) :
    g • kummerFieldEquiv E ℓ ME x =
      kummerFieldEquiv E ℓ ME
        (MonoidHom.toAdditive
          (powerClassMap ℓ
            (Units.map (AlgEquiv.restrictNormalHom ME g).toRingEquiv.toMonoidHom)) x) := by
  have hsub : ME.val.fieldRange.fixingSubgroup = ME.fixingSubgroup :=
    congrArg IntermediateField.fixingSubgroup ME.fieldRange_val
  have : ME.val.fieldRange.fixingSubgroup.Normal := hsub.symm ▸ inferInstance
  have hτ : ∀ z : ↥ME, ME.val (AlgEquiv.restrictNormalHom ME g z) = g (ME.val z) :=
    fun z ↦ g.restrictNormal_commutes ME z
  exact (smul_h1CongrSubgroup hsub g _).trans
    (congrArg (h1CongrSubgroup hsub)
      (smul_fixingSubgroupKummerEquiv_ringEquiv ME.val g (AlgEquiv.restrictNormalHom ME g) hτ x))

/-- Equivariant Kummer isomorphism identifying `Additive (powerClassQuotient (↥M_E)ˣ ℓ)` with
`H1 N_E (KummerCoeff E ℓ)`. -/
@[expose]
def unramifiedKummerEquiv (E : Type*) [Field E] [NumberField E] (ℓ : ℕ)
    [hℓ : Fact ℓ.Prime] (S : Set (HeightOneSpectrum (𝓞 E))) :
    Additive (powerClassQuotient (↥(maximalUnramifiedSep E S))ˣ ℓ) ≃+
      ContCohomology.H1 (maximalUnramifiedSep E S).fixingSubgroup
        (KummerCoeff E ℓ) :=
  (fixingSubgroupKummerEquiv (maximalUnramifiedSep E S).val
    (IsUnit.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero))).trans
    (congrArg IntermediateField.fixingSubgroup (maximalUnramifiedSep E S).fieldRange_val ▸
      AddEquiv.refl _)

/-- Galois conjugation equivariance of `unramifiedKummerEquiv`. -/
@[scoped simp]
theorem smul_unramifiedKummerEquiv (E : Type*) [Field E] [NumberField E] (ℓ : ℕ)
    [Fact ℓ.Prime] (S : Set (HeightOneSpectrum (𝓞 E)))
    (g : AbsoluteGaloisGroup E)
    (x : Additive (powerClassQuotient (↥(maximalUnramifiedSep E S))ˣ ℓ)) :
    g • unramifiedKummerEquiv E ℓ S x =
      unramifiedKummerEquiv E ℓ S
        (MonoidHom.toAdditive
          (powerClassMap ℓ
            (Units.map
              (AlgEquiv.restrictNormalHom (maximalUnramifiedSep E S)
                g).toRingEquiv.toMonoidHom)) x) :=
  smul_kummerFieldEquiv E ℓ (maximalUnramifiedSep E S) g x

/-- The normal closure over `E` of `E(η)` for `η ∈ (↥M_E)ˣ` lies in
`unramifiedSepSet E S`. -/
theorem normalClosure_mem_sepSet {E : Type*} [Field E] [NumberField E]
    {S : Set (HeightOneSpectrum (𝓞 E))}
    (η : (↥(maximalUnramifiedSep E S))ˣ) :
    IntermediateField.normalClosure E
      (IntermediateField.adjoin E {((η : ↥(maximalUnramifiedSep E S)) :
      SeparableClosure E)}) (SeparableClosure E) ∈ unramifiedSepSet E S := by
  let ME := maximalUnramifiedSep E S
  let z : SeparableClosure E := ((η : ↥ME) : SeparableClosure E)
  have hz_int : IsIntegral E z := Algebra.IsIntegral.isIntegral z
  let Ez := IntermediateField.adjoin E {z}
  have : FiniteDimensional E Ez := IntermediateField.adjoin.finiteDimensional hz_int
  let L := IntermediateField.normalClosure E Ez (SeparableClosure E)
  have : FiniteDimensional E L :=
    normalClosure.is_finiteDimensional E Ez (SeparableClosure E)
  have hnormL : Normal E L := normalClosure.normal E Ez (SeparableClosure E)
  have : IsGalois E L :=
    { to_isSeparable := Algebra.IsSeparable.of_algHom (f := L.val)
      to_normal := hnormL }
  have hEz_le_ME : Ez ≤ ME := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact (η : ↥ME).2
  have hL_le_ME : L ≤ ME := IntermediateField.normalClosure_le_iff_of_normal.mpr hEz_le_ME
  exact mem_unramifiedSepSet_of_le L hL_le_ME

private def liftSubfieldUnit {E : Type*} [Field E] {S : Set (HeightOneSpectrum (𝓞 E))}
    {L : IntermediateField E (SeparableClosure E)}
    (η : (↥(maximalUnramifiedSep E S))ˣ)
    (hz : ((η : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) ∈ L) : Lˣ :=
  Units.mk0 ⟨_, hz⟩ fun h0 ↦ by
    have h1 : ((η : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) = 0 :=
      congrArg Subtype.val h0
    exact η.ne_zero (Subtype.ext h1)

private def powerClassRep (G : Type*) [CommGroup G] (ℓ : ℕ) (x : powerClassQuotient G ℓ) : G :=
  Function.surjInv (powerClassHom_surjective G ℓ) x

private lemma powerClassRep_mk (G : Type*) [CommGroup G] (ℓ : ℕ) (x : powerClassQuotient G ℓ) :
    powerClassHom G ℓ (powerClassRep G ℓ x) = x :=
  Function.surjInv_eq (powerClassHom_surjective G ℓ) x

private lemma exists_pow_eq_inv_mul_of_powerClassHom_eq {G : Type*} [CommGroup G] {ℓ : ℕ}
    {a b : G} (h : powerClassHom G ℓ a = powerClassHom G ℓ b) :
    ∃ δ : G, δ ^ ℓ = a⁻¹ * b := by
  apply (mem_powerSubgroup_iff ℓ).mp
  rw [← ker_powerClassHom, MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]

private lemma exists_pow_eq_inv_mul_of_powerClassMap_eq {G : Type*} [CommGroup G] {ℓ : ℕ}
    (f : G →* G) {η : G}
    (h : powerClassMap ℓ f (powerClassHom G ℓ η) = powerClassHom G ℓ η) :
    ∃ δ : G, δ ^ ℓ = η⁻¹ * f η :=
  exists_pow_eq_inv_mul_of_powerClassHom_eq <| by
    rw [← h, powerClassHom_apply, powerClassMap_mk, powerClassHom_apply]

private lemma exists_layer_extend_unit {E : Type*} [Field E] [NumberField E]
    {S : Set (HeightOneSpectrum (𝓞 E))} {L : IntermediateField E (SeparableClosure E)}
    (hL : L ∈ unramifiedSepSet E S)
    (δ : (↥(maximalUnramifiedSep E S))ˣ) :
    ∃ L' ∈ unramifiedSepSet E S, L ≤ L' ∧
      ((δ : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) ∈ L' :=
  ⟨L ⊔ IntermediateField.normalClosure E
      (IntermediateField.adjoin E
        {((δ : ↥(maximalUnramifiedSep E S)) : SeparableClosure E)})
      (SeparableClosure E),
    sup_mem_unramifiedSepSet hL (normalClosure_mem_sepSet δ),
    le_sup_left,
    (le_sup_right : _ ≤ L ⊔ _)
      (IntermediateField.le_normalClosure (IntermediateField.adjoin E _)
        (IntermediateField.mem_adjoin_simple_self E _))⟩

private lemma exists_layer_three_units {E : Type*} [Field E] [NumberField E]
    {S : Set (HeightOneSpectrum (𝓞 E))}
    (η₁ η₂ δ : (↥(maximalUnramifiedSep E S))ˣ) :
    ∃ L ∈ unramifiedSepSet E S,
      ((η₁ : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) ∈ L ∧
      ((η₂ : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) ∈ L ∧
      ((δ : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) ∈ L := by
  obtain ⟨L₁, hL₁, h₁⟩ : ∃ L₁ ∈ unramifiedSepSet E S,
      ((η₁ : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) ∈ L₁ :=
    ⟨_, normalClosure_mem_sepSet η₁,
      IntermediateField.le_normalClosure (IntermediateField.adjoin E _)
        (IntermediateField.mem_adjoin_simple_self E _)⟩
  obtain ⟨L₁₂, hL₁₂, hle₁₂, h₂⟩ := exists_layer_extend_unit hL₁ η₂
  obtain ⟨L, hL, hleL, h₃⟩ := exists_layer_extend_unit hL₁₂ δ
  exact ⟨L, hL, hleL (hle₁₂ h₁), hleL h₂, h₃⟩

private lemma count_mul_mul_pow_mod_eq {L : Type*} [Field L] [NumberField L] {ℓ : ℕ}
    [Fact ℓ.Prime] (w : HeightOneSpectrum (𝓞 L)) (u₁ u₂ uδ : Lˣ) :
    ((FractionalIdeal.count L w
        (FractionalIdeal.spanSingleton (𝓞 L)⁰ (((u₁ * u₂ * uδ ^ ℓ : Lˣ) : L))) : ℤ) : ZMod ℓ) =
      ((FractionalIdeal.count L w
          (FractionalIdeal.spanSingleton (𝓞 L)⁰ (u₁ : L)) : ℤ) : ZMod ℓ) +
        ((FractionalIdeal.count L w
          (FractionalIdeal.spanSingleton (𝓞 L)⁰ (u₂ : L)) : ℤ) : ZMod ℓ) := by
  have hspan : FractionalIdeal.spanSingleton (𝓞 L)⁰ (((u₁ * u₂ * uδ ^ ℓ : Lˣ) : L)) =
      FractionalIdeal.spanSingleton (𝓞 L)⁰ (u₁ : L) *
        FractionalIdeal.spanSingleton (𝓞 L)⁰ (u₂ : L) *
        (FractionalIdeal.spanSingleton (𝓞 L)⁰ (uδ : L)) ^ ℓ := by
    rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_mul, map_pow]
  have hu₁_ne : FractionalIdeal.spanSingleton (𝓞 L)⁰ (u₁ : L) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr u₁.ne_zero
  have hu₂_ne : FractionalIdeal.spanSingleton (𝓞 L)⁰ (u₂ : L) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr u₂.ne_zero
  have huδ_ne : FractionalIdeal.spanSingleton (𝓞 L)⁰ (uδ : L) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr uδ.ne_zero
  rw [hspan, FractionalIdeal.count_mul L w (mul_ne_zero hu₁_ne hu₂_ne) (pow_ne_zero ℓ huδ_ne),
    FractionalIdeal.count_mul L w hu₁_ne hu₂_ne, FractionalIdeal.count_pow,
    Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero,
    zero_mul, add_zero]

private lemma count_map_mul_pow_mod_eq {E L L' : Type*} [Field E]
    [Field L] [NumberField L] [Algebra E L] [Field L'] [NumberField L'] [Algebra E L']
    [Algebra L L'] [IsScalarTower E L L'] {ℓ : ℕ} [Fact ℓ.Prime]
    {v : HeightOneSpectrum (𝓞 E)} (hur' : Algebra.IsUnramifiedIn (𝓞 L') v.asIdeal)
    (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L'))
    (hQ'v : w'.asIdeal.LiesOver v.asIdeal) (hunder : w'.under (𝓞 L) = w)
    (u : Lˣ) (uδ : L'ˣ) :
    ((FractionalIdeal.count L' w'
        (FractionalIdeal.spanSingleton (𝓞 L')⁰
          (((Units.map (algebraMap L L').toMonoidHom u * uδ ^ ℓ : L'ˣ) : L'))) : ℤ) : ZMod ℓ) =
      ((FractionalIdeal.count L w
        (FractionalIdeal.spanSingleton (𝓞 L)⁰ (u : L)) : ℤ) : ZMod ℓ) := by
  have hspan : FractionalIdeal.spanSingleton (𝓞 L')⁰
      (((Units.map (algebraMap L L').toMonoidHom u * uδ ^ ℓ : L'ˣ) : L')) =
      FractionalIdeal.spanSingleton (𝓞 L')⁰ (algebraMap L L' (u : L)) *
        (FractionalIdeal.spanSingleton (𝓞 L')⁰ (uδ : L')) ^ ℓ := by
    rw [Units.val_mul, Units.coe_map, Units.val_pow_eq_pow_val, map_mul, map_pow]
    rfl
  have huL'_ne : FractionalIdeal.spanSingleton (𝓞 L')⁰ (algebraMap L L' (u : L)) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr
      ((map_ne_zero_iff _ (algebraMap L L').injective).mpr u.ne_zero)
  have huδ_ne : FractionalIdeal.spanSingleton (𝓞 L')⁰ (uδ : L') ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr uδ.ne_zero
  rw [hspan, FractionalIdeal.count_mul L' w' huL'_ne (pow_ne_zero ℓ huδ_ne),
    count_span_eq_of_unramified hur' w' hQ'v u, hunder,
    FractionalIdeal.count_pow, Int.cast_add, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero,
    zero_mul, add_zero]

private lemma count_mod_eq_of_smul_prime {E L₃ : Type*} [Field E] [Field L₃]
    [NumberField L₃] [Algebra E L₃] {ℓ : ℕ} [Fact ℓ.Prime]
    (u'₁ u'₂ : HeightOneSpectrum (𝓞 L₃)) (σ₃ : L₃ ≃ₐ[E] L₃)
    (hσ₃ : u'₂.asIdeal = σ₃ • u'₁.asIdeal) (u₃ δ₃ : L₃ˣ)
    (hσ₃_u₃ : Units.map (σ₃.symm.toRingEquiv.toMonoidHom : L₃ →* L₃) u₃ = u₃ * δ₃ ^ ℓ) :
    ((FractionalIdeal.count L₃ u'₁ (FractionalIdeal.spanSingleton (𝓞 L₃)⁰ (u₃ : L₃)) : ℤ) :
        ZMod ℓ) =
      ((FractionalIdeal.count L₃ u'₂ (FractionalIdeal.spanSingleton (𝓞 L₃)⁰ (u₃ : L₃)) : ℤ) :
        ZMod ℓ) := by
  have hu'₂_eq : u'₂ = ⟨σ₃ • u'₁.asIdeal, inferInstance, smul_asIdeal_ne_bot σ₃ u'₁⟩ :=
    HeightOneSpectrum.ext hσ₃
  rw [hu'₂_eq]
  have hsmul_cnt := count_spanSingleton_smul_prime σ₃ u'₁
    (Units.map (σ₃.symm.toRingEquiv.toMonoidHom : L₃ →* L₃) u₃)
  have happly_cancel : σ₃ (((Units.map (σ₃.symm.toRingEquiv.toMonoidHom : L₃ →* L₃) u₃ : L₃ˣ) :
      L₃)) = (u₃ : L₃) := σ₃.apply_symm_apply (u₃ : L₃)
  rw [happly_cancel] at hsmul_cnt
  rw [hsmul_cnt, hσ₃_u₃]
  have hspan_mul : FractionalIdeal.spanSingleton (𝓞 L₃)⁰ (((u₃ * δ₃ ^ ℓ : L₃ˣ) : L₃)) =
      FractionalIdeal.spanSingleton (𝓞 L₃)⁰ (u₃ : L₃) *
        (FractionalIdeal.spanSingleton (𝓞 L₃)⁰ (δ₃ : L₃)) ^ ℓ := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
  have hu₃_ne : FractionalIdeal.spanSingleton (𝓞 L₃)⁰ (u₃ : L₃) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr u₃.ne_zero
  have hδ₃_ne : FractionalIdeal.spanSingleton (𝓞 L₃)⁰ (δ₃ : L₃) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr δ₃.ne_zero
  rw [hspan_mul, FractionalIdeal.count_mul L₃ u'₁ hu₃_ne (pow_ne_zero ℓ hδ₃_ne),
    FractionalIdeal.count_pow, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    CharP.cast_eq_zero, zero_mul, add_zero]

private lemma exists_prime_above_count_eq {E : Type*} [Field E]
    {S : Set (HeightOneSpectrum (𝓞 E))} {v : HeightOneSpectrum (𝓞 E)} (hvS : v ∉ S)
    {L₁ L₂ : IntermediateField E (SeparableClosure E)} [NumberField L₁] [NumberField L₂]
    [Algebra L₁ L₂] [IsScalarTower E L₁ L₂]
    (hL₂ : L₂ ∈ unramifiedSepSet E S) (u₁ : L₁ˣ)
    (w₁ : HeightOneSpectrum (𝓞 L₁)) (hw₁ : w₁.asIdeal.LiesOver v.asIdeal) :
    ∃ w₂ : HeightOneSpectrum (𝓞 L₂), w₂.asIdeal.LiesOver v.asIdeal ∧
      w₂.under (𝓞 L₁) = w₁ ∧
      FractionalIdeal.count L₂ w₂
        (FractionalIdeal.spanSingleton (𝓞 L₂)⁰
          (((Units.map (algebraMap L₁ L₂).toMonoidHom u₁ : L₂ˣ) : L₂))) =
      FractionalIdeal.count L₁ w₁ (FractionalIdeal.spanSingleton (𝓞 L₁)⁰ (u₁ : L₁)) := by
  obtain ⟨⟨Q, hQp, hQo⟩⟩ := (inferInstance : Nonempty (w₁.asIdeal.primesOver (𝓞 L₂)))
  have : Q.IsPrime := hQp
  have : Q.LiesOver w₁.asIdeal := hQo
  have : w₁.asIdeal.LiesOver v.asIdeal := hw₁
  have hQv : Q.LiesOver v.asIdeal := Ideal.LiesOver.trans Q w₁.asIdeal v.asIdeal
  let w₂ : HeightOneSpectrum (𝓞 L₂) :=
    ⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩
  have hunder : w₂.under (𝓞 L₁) = w₁ := HeightOneSpectrum.ext hQo.over.symm
  refine ⟨w₂, hQv, hunder, ?_⟩
  rw [← hunder]
  exact count_span_eq_of_unramified
    ((mem_unramifiedSepSet_iff.mp hL₂).2.2 v hvS) w₂ hQv u₁

private lemma smul_under_eq_of_restrictNormal_eq {E : Type*} [Field E]
    {L₁₂ L₃ : IntermediateField E (SeparableClosure E)}
    [Normal E L₁₂] [Normal E L₃] [Algebra L₁₂ L₃]
    (hinc : ∀ x : L₁₂, (algebraMap L₁₂ L₃ x : SeparableClosure E) = (x : SeparableClosure E))
    {σ₀ : L₁₂ ≃ₐ[E] L₁₂} {g : AbsoluteGaloisGroup E}
    (hg : AlgEquiv.restrictNormalHom L₁₂ g = σ₀⁻¹)
    {w'₁ w'₂ : HeightOneSpectrum (𝓞 L₁₂)} (hσ₀_ideal : σ₀ • w'₁.asIdeal = w'₂.asIdeal)
    {u'₁ : HeightOneSpectrum (𝓞 L₃)} (hu'₁_under : u'₁.under (𝓞 L₁₂) = w'₁) :
    (⟨((AlgEquiv.restrictNormalHom L₃ g)⁻¹) • u'₁.asIdeal, inferInstance,
      smul_asIdeal_ne_bot ((AlgEquiv.restrictNormalHom L₃ g)⁻¹) u'₁⟩ :
        HeightOneSpectrum (𝓞 L₃)).under (𝓞 L₁₂) = w'₂ := by
  let σ₃ : L₃ ≃ₐ[E] L₃ := (AlgEquiv.restrictNormalHom L₃ g)⁻¹
  apply HeightOneSpectrum.ext
  rw [HeightOneSpectrum.under_asIdeal, Ideal.under_def, ← hσ₀_ideal]
  ext r
  have hu'₁_id : Ideal.comap (algebraMap (𝓞 L₁₂) (𝓞 L₃)) u'₁.asIdeal = w'₁.asIdeal :=
    congrArg HeightOneSpectrum.asIdeal hu'₁_under
  rw [Ideal.mem_comap,
    show (⟨σ₃ • u'₁.asIdeal, inferInstance, smul_asIdeal_ne_bot σ₃ u'₁⟩ :
      HeightOneSpectrum (𝓞 L₃)).asIdeal = σ₃ • u'₁.asIdeal from rfl,
    mem_smul_asIdeal_iff, mem_smul_asIdeal_iff, ← hu'₁_id, Ideal.mem_comap]
  have hcomm_r : RingOfIntegers.mapRingEquiv σ₃.toRingEquiv.symm (algebraMap (𝓞 L₁₂) (𝓞 L₃) r) =
      algebraMap (𝓞 L₁₂) (𝓞 L₃) (RingOfIntegers.mapRingEquiv σ₀.toRingEquiv.symm r) := by
    apply RingOfIntegers.ext
    change σ₃⁻¹ (algebraMap L₁₂ L₃ (r : L₁₂)) = algebraMap L₁₂ L₃ (σ₀⁻¹ (r : L₁₂))
    have h₁ : (σ₃⁻¹ (algebraMap L₁₂ L₃ (r : L₁₂)) : SeparableClosure E) =
        g ((r : L₁₂) : SeparableClosure E) := by
      rw [inv_inv]
      exact (g.restrictNormal_commutes L₃ (algebraMap L₁₂ L₃ (r : L₁₂))).trans
        (congrArg g (hinc (r : L₁₂)))
    have h₂ : (algebraMap L₁₂ L₃ (σ₀⁻¹ (r : L₁₂)) : SeparableClosure E) =
        g ((r : L₁₂) : SeparableClosure E) := by
      rw [hinc, ← hg]
      exact g.restrictNormal_commutes L₁₂ (r : L₁₂)
    exact Subtype.ext (h₁.trans h₂.symm)
  rw [hcomm_r]

private lemma units_map_symm_eq_mul_pow {E : Type*} [Field E] {ℓ : ℕ}
    {S : Set (HeightOneSpectrum (𝓞 E))}
    {L₃ : IntermediateField E (SeparableClosure E)} [Normal E L₃]
    {η δ : (↥(maximalUnramifiedSep E S))ˣ}
    {g : AbsoluteGaloisGroup E}
    (hδ : δ ^ ℓ = η⁻¹ * Units.map
      (AlgEquiv.restrictNormalHom (maximalUnramifiedSep E S)
        g).toRingEquiv.toMonoidHom η)
    (u₃ δ₃ : L₃ˣ)
    (hu₃_val : ((u₃ : L₃) : SeparableClosure E) =
      ((η : ↥(maximalUnramifiedSep E S)) : SeparableClosure E))
    (hδ₃_val : ((δ₃ : L₃) : SeparableClosure E) =
      ((δ : ↥(maximalUnramifiedSep E S)) : SeparableClosure E)) :
    Units.map (((AlgEquiv.restrictNormalHom L₃ g)⁻¹).symm.toRingEquiv.toMonoidHom : L₃ →* L₃)
        u₃ = u₃ * δ₃ ^ ℓ := by
  apply Units.ext
  apply Subtype.ext
  have hval_δ : (((u₃ * δ₃ ^ ℓ : L₃ˣ) : L₃) : SeparableClosure E) =
      ((η : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) *
        ((δ : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) ^ ℓ := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
      hu₃_val, hδ₃_val]
  have hmul_me : Units.map
      (AlgEquiv.restrictNormalHom (maximalUnramifiedSep E S)
        g).toRingEquiv.toMonoidHom η = η * δ ^ ℓ := by
    rw [hδ, mul_inv_cancel_left]
  have hgη : g (((η : ↥(maximalUnramifiedSep E S)) : SeparableClosure E)) =
      ((η : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) *
        ((δ : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) ^ ℓ := by
    have hcomm := (g.restrictNormal_commutes (maximalUnramifiedSep E S)
      (η : ↥(maximalUnramifiedSep E S))).symm
    have hval := congrArg (fun z : (↥(maximalUnramifiedSep E S))ˣ ↦
      ((z : ↥(maximalUnramifiedSep E S)) : SeparableClosure E)) hmul_me
    rw [Units.val_mul, Units.val_pow_eq_pow_val, MulMemClass.coe_mul,
      SubmonoidClass.coe_pow] at hval
    exact hcomm.trans hval
  have hσ₃_inv : ((((AlgEquiv.restrictNormalHom L₃ g)⁻¹).symm (u₃ : L₃) : L₃) :
      SeparableClosure E) =
      g (((η : ↥(maximalUnramifiedSep E S)) : SeparableClosure E)) := by
    change ((AlgEquiv.restrictNormalHom L₃ g (u₃ : L₃) : L₃) : SeparableClosure E) = _
    exact (g.restrictNormal_commutes L₃ (u₃ : L₃)).trans (congrArg g hu₃_val)
  exact hσ₃_inv.trans (hgη.trans hval_δ.symm)

private lemma count_mod_eq_on_single_layer {E : Type*} [Field E] [NumberField E] {ℓ : ℕ}
    [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
    {η : (↥(maximalUnramifiedSep E S))ˣ}
    (hinv : ∀ g : AbsoluteGaloisGroup E,
      powerClassMap ℓ
        (Units.map
          (AlgEquiv.restrictNormalHom (maximalUnramifiedSep E S)
            g).toRingEquiv.toMonoidHom)
        (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η) =
      powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η)
    {v : HeightOneSpectrum (𝓞 E)} (hvS : v ∉ S)
    {L₁₂ : IntermediateField E (SeparableClosure E)} [NumberField L₁₂]
    (hL₁₂ : L₁₂ ∈ unramifiedSepSet E S)
    (u₁₂ : L₁₂ˣ) (hu₁₂ : L₁₂.val (u₁₂ : L₁₂) =
      ((η : ↥(maximalUnramifiedSep E S)) : SeparableClosure E))
    (w'₁ : HeightOneSpectrum (𝓞 L₁₂)) (hQ₁v : w'₁.asIdeal.LiesOver v.asIdeal)
    (w'₂ : HeightOneSpectrum (𝓞 L₁₂)) (hw'₂v : w'₂.asIdeal.LiesOver v.asIdeal) :
    ((FractionalIdeal.count L₁₂ w'₁
        (FractionalIdeal.spanSingleton (𝓞 L₁₂)⁰ (u₁₂ : L₁₂)) : ℤ) : ZMod ℓ) =
      ((FractionalIdeal.count L₁₂ w'₂
        (FractionalIdeal.spanSingleton (𝓞 L₁₂)⁰ (u₁₂ : L₁₂)) : ℤ) : ZMod ℓ) := by
  have : IsGalois E L₁₂ := (mem_unramifiedSepSet_iff.mp hL₁₂).2.1
  have : MulAction.IsPretransitive (L₁₂ ≃ₐ[E] L₁₂) (v.asIdeal.primesOver (𝓞 L₁₂)) :=
    TauCeti.isPretransitive_primesOver_ringOfIntegers E L₁₂
  obtain ⟨σ₀, hσ₀⟩ := MulAction.exists_smul_eq (L₁₂ ≃ₐ[E] L₁₂)
    (⟨w'₁.asIdeal, w'₁.isPrime, hQ₁v⟩ : v.asIdeal.primesOver (𝓞 L₁₂))
    (⟨w'₂.asIdeal, w'₂.isPrime, hw'₂v⟩ : v.asIdeal.primesOver (𝓞 L₁₂))
  have hσ₀_ideal : σ₀ • w'₁.asIdeal = w'₂.asIdeal := by
    have hval := congrArg Subtype.val hσ₀
    rwa [TauCeti.coe_smul_primesOver_ringOfIntegers] at hval
  obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (SeparableClosure E) σ₀⁻¹
  obtain ⟨δ, hδ⟩ := exists_pow_eq_inv_mul_of_powerClassMap_eq _ (hinv g)
  obtain ⟨L₃, hL₃, hL₁₂_le, hδL₃_mem⟩ := exists_layer_extend_unit hL₁₂ δ
  have : FiniteDimensional E L₃ := (mem_unramifiedSepSet_iff.mp hL₃).1
  have : IsGalois E L₃ := (mem_unramifiedSepSet_iff.mp hL₃).2.1
  have : NumberField L₃ := NumberField.of_module_finite E L₃
  let : Algebra L₁₂ L₃ := (IntermediateField.inclusion hL₁₂_le).toRingHom.toAlgebra
  have : IsScalarTower E L₁₂ L₃ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨u'₁, _, hu'₁_under, hlift₁_symm⟩ :=
    exists_prime_above_count_eq hvS hL₃ u₁₂ w'₁ hQ₁v
  let σ₃ : L₃ ≃ₐ[E] L₃ := (AlgEquiv.restrictNormalHom L₃ g)⁻¹
  let u'₂ : HeightOneSpectrum (𝓞 L₃) :=
    ⟨σ₃ • u'₁.asIdeal, inferInstance, smul_asIdeal_ne_bot σ₃ u'₁⟩
  have hu'₂_over_w'₂ : u'₂.under (𝓞 L₁₂) = w'₂ :=
    smul_under_eq_of_restrictNormal_eq (fun _ ↦ rfl) hg hσ₀_ideal hu'₁_under
  have hu'₂_v : u'₂.asIdeal.LiesOver v.asIdeal := by
    have : u'₂.asIdeal.LiesOver (u'₂.under (𝓞 L₁₂)).asIdeal := ⟨rfl⟩
    have : (u'₂.under (𝓞 L₁₂)).asIdeal.LiesOver v.asIdeal := hu'₂_over_w'₂.symm ▸ hw'₂v
    exact Ideal.LiesOver.trans u'₂.asIdeal (u'₂.under (𝓞 L₁₂)).asIdeal v.asIdeal
  let u₃ : L₃ˣ := Units.map (algebraMap L₁₂ L₃).toMonoidHom u₁₂
  let δ₃ : L₃ˣ := liftSubfieldUnit δ hδL₃_mem
  have hlift₂ : FractionalIdeal.count L₁₂ w'₂
      (FractionalIdeal.spanSingleton (𝓞 L₁₂)⁰ (u₁₂ : L₁₂)) =
      FractionalIdeal.count L₃ u'₂ (FractionalIdeal.spanSingleton (𝓞 L₃)⁰ (u₃ : L₃)) := by
    symm
    rw [← hu'₂_over_w'₂]
    exact count_span_eq_of_unramified
      ((mem_unramifiedSepSet_iff.mp hL₃).2.2 v hvS) u'₂ hu'₂_v u₁₂
  rw [← hlift₁_symm, hlift₂]
  have hu₃_val : ((u₃ : L₃) : SeparableClosure E) =
      ((η : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) := by
    dsimp only [u₃]
    rw [Units.coe_map]
    exact hu₁₂
  exact count_mod_eq_of_smul_prime u'₁ u'₂ σ₃ rfl u₃ δ₃
    (units_map_symm_eq_mul_pow hδ u₃ δ₃ hu₃_val rfl)

private lemma count_mod_wellDefined {E : Type*} [Field E] [NumberField E] {ℓ : ℕ}
    [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
    {η : (↥(maximalUnramifiedSep E S))ˣ}
    (hinv : ∀ g : AbsoluteGaloisGroup E,
      powerClassMap ℓ
        (Units.map
          (AlgEquiv.restrictNormalHom (maximalUnramifiedSep E S)
            g).toRingEquiv.toMonoidHom)
        (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η) =
      powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η)
    {v : HeightOneSpectrum (𝓞 E)} (hvS : v ∉ S)
    {L₁ L₂ : IntermediateField E (SeparableClosure E)} [NumberField L₁] [NumberField L₂]
    (hL₁ : L₁ ∈ unramifiedSepSet E S) (hL₂ : L₂ ∈ unramifiedSepSet E S)
    (u₁ : L₁ˣ) (hu₁ : L₁.val (u₁ : L₁) = ((η : ↥(maximalUnramifiedSep E S)) :
      SeparableClosure E))
    (u₂ : L₂ˣ) (hu₂ : L₂.val (u₂ : L₂) = ((η : ↥(maximalUnramifiedSep E S)) :
      SeparableClosure E))
    (w₁ : HeightOneSpectrum (𝓞 L₁)) (hw₁ : w₁.asIdeal.LiesOver v.asIdeal)
    (w₂ : HeightOneSpectrum (𝓞 L₂)) (hw₂ : w₂.asIdeal.LiesOver v.asIdeal) :
    ((FractionalIdeal.count L₁ w₁
        (FractionalIdeal.spanSingleton (𝓞 L₁)⁰ (u₁ : L₁)) : ℤ) : ZMod ℓ) =
      ((FractionalIdeal.count L₂ w₂
        (FractionalIdeal.spanSingleton (𝓞 L₂)⁰ (u₂ : L₂)) : ℤ) : ZMod ℓ) := by
  obtain ⟨L₁₂, hL₁₂, hL₁_le, hL₂_le⟩ :
      ∃ L₁₂ ∈ unramifiedSepSet E S, L₁ ≤ L₁₂ ∧ L₂ ≤ L₁₂ :=
    ⟨L₁ ⊔ L₂, sup_mem_unramifiedSepSet hL₁ hL₂, le_sup_left, le_sup_right⟩
  have : FiniteDimensional E L₁₂ := (mem_unramifiedSepSet_iff.mp hL₁₂).1
  have : NumberField L₁₂ := NumberField.of_module_finite E L₁₂
  let : Algebra L₁ L₁₂ := (IntermediateField.inclusion hL₁_le).toRingHom.toAlgebra
  have : IsScalarTower E L₁ L₁₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra L₂ L₁₂ := (IntermediateField.inclusion hL₂_le).toRingHom.toAlgebra
  have : IsScalarTower E L₂ L₁₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let u₁₂ : L₁₂ˣ := Units.map (algebraMap L₁ L₁₂).toMonoidHom u₁
  have hu₁₂_eq : Units.map (algebraMap L₂ L₁₂).toMonoidHom u₂ = u₁₂ := by
    apply Units.ext
    apply Subtype.ext
    exact hu₂.trans hu₁.symm
  have hu₁₂_val : L₁₂.val (u₁₂ : L₁₂) =
      ((η : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) := by
    dsimp only [u₁₂]
    rw [Units.coe_map]
    exact hu₁
  obtain ⟨w'₁, hQ₁v, _, hc₁⟩ := exists_prime_above_count_eq hvS hL₁₂ u₁ w₁ hw₁
  obtain ⟨w'₂, hw'₂v, _, hcw'₂⟩ := exists_prime_above_count_eq hvS hL₁₂ u₂ w₂ hw₂
  rw [hu₁₂_eq] at hcw'₂
  rw [← hc₁, ← hcw'₂]
  exact count_mod_eq_on_single_layer hinv hvS hL₁₂ u₁₂ hu₁₂_val w'₁ hQ₁v w'₂ hw'₂v

private def conjUnitVal {E : Type*} [Field E] [NumberField E] {ℓ : ℕ} [Fact ℓ.Prime]
    {S : Set (HeightOneSpectrum (𝓞 E))}
    (η : (↥(maximalUnramifiedSep E S))ˣ)
    (v : {v : HeightOneSpectrum (𝓞 E) // v ∉ S}) : ZMod ℓ :=
  let L := IntermediateField.normalClosure E (IntermediateField.adjoin E
    {((η : ↥(maximalUnramifiedSep E S)) : SeparableClosure E)}) (SeparableClosure E)
  let hL := normalClosure_mem_sepSet (S := S) η
  have : FiniteDimensional E L := (mem_unramifiedSepSet_iff.mp hL).1
  have : NumberField L := NumberField.of_module_finite E L
  let hz_mem : ((η : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) ∈ L :=
    IntermediateField.le_normalClosure (IntermediateField.adjoin E _)
      (IntermediateField.mem_adjoin_simple_self E _)
  let u : Lˣ := liftSubfieldUnit η hz_mem
  let Q := (inferInstance : Nonempty (v.1.asIdeal.primesOver (𝓞 L))).some
  have : Q.1.IsPrime := Q.2.1
  have : Q.1.LiesOver v.1.asIdeal := Q.2.2
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨Q.1, Q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.1.ne_bot Q.1⟩
  ((FractionalIdeal.count L w (FractionalIdeal.spanSingleton (𝓞 L)⁰ (u : L)) : ℤ) : ZMod ℓ)

private lemma conjUnitVal_eq_of_mem {E : Type*} [Field E] [NumberField E] {ℓ : ℕ}
    [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
    {η : (↥(maximalUnramifiedSep E S))ˣ}
    (hinv : ∀ g : AbsoluteGaloisGroup E,
      powerClassMap ℓ
        (Units.map
          (AlgEquiv.restrictNormalHom (maximalUnramifiedSep E S)
            g).toRingEquiv.toMonoidHom)
        (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η) =
      powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η)
    (v : {v : HeightOneSpectrum (𝓞 E) // v ∉ S})
    {L : IntermediateField E (SeparableClosure E)} [NumberField L]
    (hL : L ∈ unramifiedSepSet E S)
    (u : Lˣ) (hu : L.val (u : L) = ((η : ↥(maximalUnramifiedSep E S)) :
      SeparableClosure E))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.LiesOver v.1.asIdeal) :
    conjUnitVal η v =
      ((FractionalIdeal.count L w (FractionalIdeal.spanSingleton (𝓞 L)⁰ (u : L)) : ℤ) :
        ZMod ℓ) := by
  let L₀ := IntermediateField.normalClosure E (IntermediateField.adjoin E
    {((η : ↥(maximalUnramifiedSep E S)) : SeparableClosure E)}) (SeparableClosure E)
  let hL₀ := normalClosure_mem_sepSet (S := S) η
  have : FiniteDimensional E L₀ := (mem_unramifiedSepSet_iff.mp hL₀).1
  have : NumberField L₀ := NumberField.of_module_finite E L₀
  let Q := (inferInstance : Nonempty (v.1.asIdeal.primesOver (𝓞 L₀))).some
  exact count_mod_wellDefined hinv v.2 hL₀ hL _ rfl u hu
    ⟨Q.1, Q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.1.ne_bot Q.1⟩ Q.2.2 w hw

private lemma finite_support_conjUnitVal {E : Type*} [Field E] [NumberField E] {ℓ : ℕ}
    [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
    (η : (↥(maximalUnramifiedSep E S))ˣ) :
    {v : {v : HeightOneSpectrum (𝓞 E) // v ∉ S} | conjUnitVal (ℓ := ℓ) η v ≠ 0}.Finite := by
  let L := IntermediateField.normalClosure E (IntermediateField.adjoin E
    {((η : ↥(maximalUnramifiedSep E S)) : SeparableClosure E)}) (SeparableClosure E)
  let hL := normalClosure_mem_sepSet (S := S) η
  have : FiniteDimensional E L := (mem_unramifiedSepSet_iff.mp hL).1
  have : NumberField L := NumberField.of_module_finite E L
  let hz_mem : ((η : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) ∈ L :=
    IntermediateField.le_normalClosure (IntermediateField.adjoin E _)
      (IntermediateField.mem_adjoin_simple_self E _)
  let u : Lˣ := liftSubfieldUnit η hz_mem
  let Iu := FractionalIdeal.spanSingleton (𝓞 L)⁰ (u : L)
  have hfinL : {w : HeightOneSpectrum (𝓞 L) | FractionalIdeal.count L w Iu ≠ 0}.Finite :=
    Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors Iu)
  let proj : HeightOneSpectrum (𝓞 L) → HeightOneSpectrum (𝓞 E) := fun w ↦ w.under (𝓞 E)
  have hfinE : (proj '' {w : HeightOneSpectrum (𝓞 L) | FractionalIdeal.count L w Iu ≠ 0}).Finite :=
    hfinL.image proj
  refine (hfinE.preimage (Subtype.val_injective.injOn)).subset fun v hv ↦ ?_
  let Q := (inferInstance : Nonempty (v.1.asIdeal.primesOver (𝓞 L))).some
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨Q.1, Q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.1.ne_bot Q.1⟩
  have hcnt_ne : FractionalIdeal.count L w Iu ≠ 0 := by
    intro h0
    apply hv
    change ((FractionalIdeal.count L w Iu : ℤ) : ZMod ℓ) = 0
    rw [h0, Int.cast_zero]
  exact ⟨w, hcnt_ne, HeightOneSpectrum.ext Q.2.2.over.symm⟩

/-- Characterization of `H1ConjInvariants` via Galois-invariant `ℓ`-th power classes in `M_Eˣ`. -/
theorem kummerConjInv_iff_powerInv {E : Type*} [Field E] [NumberField E] {ℓ : ℕ}
    [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
    (x : powerClassQuotient (↥(maximalUnramifiedSep E S))ˣ ℓ) :
    unramifiedKummerEquiv E ℓ S (Additive.ofMul x) ∈
        ContCohomology.H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
          (maximalUnramifiedSep E S).fixingSubgroup ↔
      ∀ g : AbsoluteGaloisGroup E,
        powerClassMap ℓ
          (Units.map
            (AlgEquiv.restrictNormalHom (maximalUnramifiedSep E S)
              g).toRingEquiv.toMonoidHom) x = x := by
  rw [ContCohomology.mem_H1ConjInvariants_iff]
  refine forall_congr' fun g ↦ ?_
  rw [ContCohomology.explicitConj1_apply_eq_smul, smul_unramifiedKummerEquiv,
    (unramifiedKummerEquiv E ℓ S).injective.eq_iff, MonoidHom.toAdditive_apply_apply,
    toMul_ofMul, Additive.ofMul.injective.eq_iff]

private def divisorValFun (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (S : Set (HeightOneSpectrum (𝓞 E)))
    (y : ContCohomology.H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
      (maximalUnramifiedSep E S).fixingSubgroup) :
    {v : HeightOneSpectrum (𝓞 E) // v ∉ S} →₀ ZMod ℓ :=
  let x := Additive.toMul ((unramifiedKummerEquiv E ℓ S).symm y.1)
  let η : (↥(maximalUnramifiedSep E S))ˣ :=
    powerClassRep (↥(maximalUnramifiedSep E S))ˣ ℓ x
  Finsupp.onFinset (finite_support_conjUnitVal (ℓ := ℓ) η).toFinset
    (conjUnitVal (ℓ := ℓ) η)
    (fun _ hv ↦ (finite_support_conjUnitVal (ℓ := ℓ) η).mem_toFinset.mpr hv)

private lemma divisorValFun_zero (E : Type*) [Field E] [NumberField E] (ℓ : ℕ)
    [Fact ℓ.Prime] (S : Set (HeightOneSpectrum (𝓞 E))) :
    divisorValFun E ℓ S 0 = 0 := by
  ext v
  dsimp only [divisorValFun]
  rw [Finsupp.onFinset_apply, Finsupp.zero_apply, AddSubgroup.coe_zero]
  let x₀ : powerClassQuotient (↥(maximalUnramifiedSep E S))ˣ ℓ :=
    Additive.toMul ((unramifiedKummerEquiv E ℓ S).symm 0)
  have hx₀ : x₀ = 1 := by
    dsimp only [x₀]
    rw [map_zero, toMul_zero]
  let η₀ : (↥(maximalUnramifiedSep E S))ˣ :=
    powerClassRep (↥(maximalUnramifiedSep E S))ˣ ℓ x₀
  have hη₀_cls : powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η₀ = 1 :=
    (powerClassRep_mk (↥(maximalUnramifiedSep E S))ˣ ℓ x₀).trans hx₀
  have hinv₀ : ∀ g : AbsoluteGaloisGroup E,
      powerClassMap ℓ
        (Units.map
          (AlgEquiv.restrictNormalHom (maximalUnramifiedSep E S)
            g).toRingEquiv.toMonoidHom)
        (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η₀) =
      powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η₀ := by
    intro g
    rw [hη₀_cls, map_one]
  have hmem_pow : η₀ ∈ powerSubgroup (↥(maximalUnramifiedSep E S))ˣ ℓ := by
    rw [← ker_powerClassHom, MonoidHom.mem_ker]
    exact hη₀_cls
  obtain ⟨δ, hδ⟩ := (mem_powerSubgroup_iff ℓ).mp hmem_pow
  obtain ⟨Lδ, hLδ, hz_mem⟩ : ∃ Lδ ∈ unramifiedSepSet E S,
      ((δ : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) ∈ Lδ :=
    ⟨IntermediateField.normalClosure E
        (IntermediateField.adjoin E
          {((δ : ↥(maximalUnramifiedSep E S)) : SeparableClosure E)})
        (SeparableClosure E),
      normalClosure_mem_sepSet (S := S) δ,
      IntermediateField.le_normalClosure (IntermediateField.adjoin E _)
        (IntermediateField.mem_adjoin_simple_self E _)⟩
  have : FiniteDimensional E Lδ := (mem_unramifiedSepSet_iff.mp hLδ).1
  have : NumberField Lδ := NumberField.of_module_finite E Lδ
  let uδ : Lδˣ := liftSubfieldUnit δ hz_mem
  let Q := (inferInstance : Nonempty (v.1.asIdeal.primesOver (𝓞 Lδ))).some
  let w : HeightOneSpectrum (𝓞 Lδ) :=
    ⟨Q.1, Q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.1.ne_bot Q.1⟩
  have hu_pow : Lδ.val ((uδ ^ ℓ : Lδˣ) : Lδ) =
      ((η₀ : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) := by
    rw [← hδ, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, map_pow,
      SubmonoidClass.coe_pow]
    rfl
  rw [conjUnitVal_eq_of_mem hinv₀ v hLδ (uδ ^ ℓ) hu_pow w Q.2.2, Units.val_pow_eq_pow_val,
    map_pow, FractionalIdeal.count_pow, Int.cast_mul,
    Int.cast_natCast, CharP.cast_eq_zero, zero_mul]

private lemma powerClassInv_powerClassRep_of_conjInv {E : Type*} [Field E] [NumberField E]
    {ℓ : ℕ} [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
    (y : ContCohomology.H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
      (maximalUnramifiedSep E S).fixingSubgroup)
    (g : AbsoluteGaloisGroup E) :
    powerClassMap ℓ
      (Units.map
        (AlgEquiv.restrictNormalHom (maximalUnramifiedSep E S)
          g).toRingEquiv.toMonoidHom)
      (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ
        (powerClassRep (↥(maximalUnramifiedSep E S))ˣ ℓ
          (Additive.toMul ((unramifiedKummerEquiv E ℓ S).symm y.1)))) =
    powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ
      (powerClassRep (↥(maximalUnramifiedSep E S))ˣ ℓ
        (Additive.toMul ((unramifiedKummerEquiv E ℓ S).symm y.1))) := by
  rw [powerClassRep_mk]
  refine (kummerConjInv_iff_powerInv _).mp ?_ g
  rw [ofMul_toMul, AddEquiv.apply_symm_apply]
  exact y.2

private lemma powerClassHom_powerClassRep_add {E : Type*} [Field E] [NumberField E]
    {ℓ : ℕ} [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
    (y₁ y₂ : ContCohomology.H1 (maximalUnramifiedSep E S).fixingSubgroup
      (KummerCoeff E ℓ)) :
    powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ
      (powerClassRep (↥(maximalUnramifiedSep E S))ˣ ℓ
        (Additive.toMul ((unramifiedKummerEquiv E ℓ S).symm (y₁ + y₂)))) =
    powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ
      (powerClassRep (↥(maximalUnramifiedSep E S))ˣ ℓ
          (Additive.toMul ((unramifiedKummerEquiv E ℓ S).symm y₁)) *
        powerClassRep (↥(maximalUnramifiedSep E S))ˣ ℓ
          (Additive.toMul ((unramifiedKummerEquiv E ℓ S).symm y₂))) := by
  rw [map_mul, powerClassRep_mk, powerClassRep_mk, powerClassRep_mk, map_add, toMul_add]

private lemma conjUnitVal_eq_add_of_pow_eq {E : Type*} [Field E] [NumberField E]
    {ℓ : ℕ} [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
    (v : {v : HeightOneSpectrum (𝓞 E) // v ∉ S})
    (η₁ η₂ η₁₂ δ : (↥(maximalUnramifiedSep E S))ˣ)
    (hinv₁ : ∀ g : AbsoluteGaloisGroup E,
      powerClassMap ℓ
        (Units.map
          (AlgEquiv.restrictNormalHom (maximalUnramifiedSep E S)
            g).toRingEquiv.toMonoidHom)
        (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η₁) =
      powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η₁)
    (hinv₂ : ∀ g : AbsoluteGaloisGroup E,
      powerClassMap ℓ
        (Units.map
          (AlgEquiv.restrictNormalHom (maximalUnramifiedSep E S)
            g).toRingEquiv.toMonoidHom)
        (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η₂) =
      powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η₂)
    (hinv₁₂ : ∀ g : AbsoluteGaloisGroup E,
      powerClassMap ℓ
        (Units.map
          (AlgEquiv.restrictNormalHom (maximalUnramifiedSep E S)
            g).toRingEquiv.toMonoidHom)
        (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η₁₂) =
      powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η₁₂)
    (hδ : δ ^ ℓ = (η₁ * η₂)⁻¹ * η₁₂) :
    conjUnitVal (ℓ := ℓ) η₁₂ v =
      conjUnitVal (ℓ := ℓ) η₁ v + conjUnitVal (ℓ := ℓ) η₂ v := by
  obtain ⟨L, hL, hmem₁, hmem₂, hmemδ⟩ := exists_layer_three_units η₁ η₂ δ
  have : FiniteDimensional E L := (mem_unramifiedSepSet_iff.mp hL).1
  have : NumberField L := NumberField.of_module_finite E L
  let u₁ : Lˣ := liftSubfieldUnit η₁ hmem₁
  let u₂ : Lˣ := liftSubfieldUnit η₂ hmem₂
  let uδ : Lˣ := liftSubfieldUnit δ hmemδ
  have hu₁₂ : L.val (((u₁ * u₂ * uδ ^ ℓ : Lˣ) : L)) =
      ((η₁₂ : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) := by
    have hmul_me : η₁₂ = η₁ * η₂ * δ ^ ℓ := by
      rw [hδ, mul_inv_cancel_left]
    rw [hmul_me, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
      map_mul, map_mul, map_pow,
      MulMemClass.coe_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    rfl
  let Q := (inferInstance : Nonempty (v.1.asIdeal.primesOver (𝓞 L))).some
  let w : HeightOneSpectrum (𝓞 L) :=
    ⟨Q.1, Q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.1.ne_bot Q.1⟩
  rw [conjUnitVal_eq_of_mem hinv₁₂ v hL (u₁ * u₂ * uδ ^ ℓ) hu₁₂ w Q.2.2,
    conjUnitVal_eq_of_mem hinv₁ v hL u₁ rfl w Q.2.2,
    conjUnitVal_eq_of_mem hinv₂ v hL u₂ rfl w Q.2.2]
  exact count_mul_mul_pow_mod_eq w u₁ u₂ uδ

private lemma exists_pow_eq_powerClassRep_add {E : Type*} [Field E] [NumberField E]
    {ℓ : ℕ} [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
    (y₁ y₂ : ContCohomology.H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
      (maximalUnramifiedSep E S).fixingSubgroup) :
    ∃ δ : (↥(maximalUnramifiedSep E S))ˣ,
      δ ^ ℓ =
        (powerClassRep (↥(maximalUnramifiedSep E S))ˣ ℓ
            (Additive.toMul ((unramifiedKummerEquiv E ℓ S).symm y₁.1)) *
          powerClassRep (↥(maximalUnramifiedSep E S))ˣ ℓ
            (Additive.toMul ((unramifiedKummerEquiv E ℓ S).symm y₂.1)))⁻¹ *
        powerClassRep (↥(maximalUnramifiedSep E S))ˣ ℓ
          (Additive.toMul ((unramifiedKummerEquiv E ℓ S).symm (y₁ + y₂).1)) := by
  apply exists_pow_eq_inv_mul_of_powerClassHom_eq (ℓ := ℓ)
  rw [AddSubgroup.coe_add]
  exact (powerClassHom_powerClassRep_add y₁.1 y₂.1).symm

private lemma divisorValFun_add (E : Type*) [Field E] [NumberField E] (ℓ : ℕ)
    [Fact ℓ.Prime] (S : Set (HeightOneSpectrum (𝓞 E)))
    (y₁ y₂ : ContCohomology.H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
      (maximalUnramifiedSep E S).fixingSubgroup) :
    divisorValFun E ℓ S (y₁ + y₂) =
      divisorValFun E ℓ S y₁ + divisorValFun E ℓ S y₂ := by
  ext v
  dsimp only [divisorValFun]
  rw [Finsupp.onFinset_apply, Finsupp.add_apply, Finsupp.onFinset_apply, Finsupp.onFinset_apply]
  let hpow := exists_pow_eq_powerClassRep_add y₁ y₂
  exact conjUnitVal_eq_add_of_pow_eq v _ _ _ hpow.choose
    (powerClassInv_powerClassRep_of_conjInv y₁)
    (powerClassInv_powerClassRep_of_conjInv y₂)
    (powerClassInv_powerClassRep_of_conjInv (y₁ + y₂))
    hpow.choose_spec

/-- **Divisor valuation homomorphism on conjugation-invariant $S$-ramified Kummer classes**: sends
`y ∈ H1ConjInvariants G_E (KummerCoeff E ℓ) N_E` to the finitely supported family of normalized
prime valuations modulo `ℓ` outside `S` of its Kummer representative in `M_Eˣ`. -/
@[expose]
def kummerDivisorHom (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (S : Set (HeightOneSpectrum (𝓞 E))) :
    ContCohomology.H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
      (maximalUnramifiedSep E S).fixingSubgroup →+
      ({v : HeightOneSpectrum (𝓞 E) // v ∉ S} →₀ ZMod ℓ) where
  toFun y :=
    let x := Additive.toMul ((unramifiedKummerEquiv E ℓ S).symm y.1)
    let η : (↥(maximalUnramifiedSep E S))ˣ :=
      Function.surjInv (powerClassHom_surjective (↥(maximalUnramifiedSep E S))ˣ ℓ) x
    let valAt : {v : HeightOneSpectrum (𝓞 E) // v ∉ S} → ZMod ℓ := fun v ↦
      let L := IntermediateField.normalClosure E (IntermediateField.adjoin E
        {((η : ↥(maximalUnramifiedSep E S)) : SeparableClosure E)}) (SeparableClosure E)
      have : FiniteDimensional E L :=
        (mem_unramifiedSepSet_iff.mp (normalClosure_mem_sepSet (S := S) η)).1
      have : NumberField L := NumberField.of_module_finite E L
      let u : Lˣ := Units.mk0
        ⟨_, IntermediateField.le_normalClosure (IntermediateField.adjoin E _)
          (IntermediateField.mem_adjoin_simple_self E _)⟩
        (by
          intro h0
          have h1 : ((η : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) = 0 :=
            congrArg Subtype.val h0
          exact η.ne_zero (Subtype.ext h1))
      let Q := (inferInstance : Nonempty (v.1.asIdeal.primesOver (𝓞 L))).some
      have : Q.1.IsPrime := Q.2.1
      have : Q.1.LiesOver v.1.asIdeal := Q.2.2
      let w : HeightOneSpectrum (𝓞 L) :=
        ⟨Q.1, Q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.1.ne_bot Q.1⟩
      ((FractionalIdeal.count L w (FractionalIdeal.spanSingleton (𝓞 L)⁰ (u : L)) : ℤ) : ZMod ℓ)
    have hfin : {v : {v : HeightOneSpectrum (𝓞 E) // v ∉ S} | valAt v ≠ 0}.Finite := by
      exact finite_support_conjUnitVal (ℓ := ℓ) η
    Finsupp.onFinset hfin.toFinset valAt (fun _ hv ↦ hfin.mem_toFinset.mpr hv)
  map_zero' := by exact divisorValFun_zero E ℓ S
  map_add' := by exact divisorValFun_add E ℓ S

private lemma powerClassHom_eq_powerClassRep_apply {E : Type*} [Field E] [NumberField E]
    {ℓ : ℕ} [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
    (η : (↥(maximalUnramifiedSep E S))ˣ) :
    powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η =
      powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ
        (powerClassRep (↥(maximalUnramifiedSep E S))ˣ ℓ
          (Additive.toMul ((unramifiedKummerEquiv E ℓ S).symm
            (unramifiedKummerEquiv E ℓ S
              (Additive.ofMul
                (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η)))))) := by
  rw [powerClassRep_mk, AddEquiv.symm_apply_apply, toMul_ofMul]

/-- Pointwise evaluation of `kummerDivisorHom` on a Kummer unit representative in a finite
unramified-outside-`S` Galois layer. -/
theorem kummerDivisorHom_apply_mem {E : Type*} [Field E] [NumberField E] {ℓ : ℕ}
    [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
    (η : (↥(maximalUnramifiedSep E S))ˣ)
    (hy : unramifiedKummerEquiv E ℓ S
      (Additive.ofMul (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η)) ∈
      ContCohomology.H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
        (maximalUnramifiedSep E S).fixingSubgroup)
    (v : {v : HeightOneSpectrum (𝓞 E) // v ∉ S})
    {L : IntermediateField E (SeparableClosure E)} [NumberField L]
    (hL : L ∈ unramifiedSepSet E S)
    (u : Lˣ) (hu : L.val (u : L) = ((η : ↥(maximalUnramifiedSep E S)) :
      SeparableClosure E))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.LiesOver v.1.asIdeal) :
    kummerDivisorHom E ℓ S
      ⟨unramifiedKummerEquiv E ℓ S
        (Additive.ofMul (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η)),
        hy⟩ v =
      ((FractionalIdeal.count L w (FractionalIdeal.spanSingleton (𝓞 L)⁰ (u : L)) : ℤ) :
        ZMod ℓ) := by
  change divisorValFun E ℓ S _ v = _
  dsimp only [divisorValFun]
  rw [Finsupp.onFinset_apply]
  let y : ContCohomology.H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
      (maximalUnramifiedSep E S).fixingSubgroup :=
    ⟨unramifiedKummerEquiv E ℓ S
      (Additive.ofMul (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η)), hy⟩
  let η' : (↥(maximalUnramifiedSep E S))ˣ :=
    powerClassRep (↥(maximalUnramifiedSep E S))ˣ ℓ
      (Additive.toMul ((unramifiedKummerEquiv E ℓ S).symm y.1))
  obtain ⟨δ, hδ⟩ := exists_pow_eq_inv_mul_of_powerClassHom_eq
    (powerClassHom_eq_powerClassRep_apply (ℓ := ℓ) η)
  obtain ⟨L', hL', hL_le, hmemδ⟩ := exists_layer_extend_unit hL δ
  have : FiniteDimensional E L' := (mem_unramifiedSepSet_iff.mp hL').1
  have : NumberField L' := NumberField.of_module_finite E L'
  let : Algebra L L' := (IntermediateField.inclusion hL_le).toRingHom.toAlgebra
  have : IsScalarTower E L L' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let uδ : L'ˣ := liftSubfieldUnit δ hmemδ
  let u' : L'ˣ := Units.map (algebraMap L L').toMonoidHom u * uδ ^ ℓ
  have hu' : L'.val (u' : L') =
      ((η' : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) := by
    have hmul_me : η' = η * δ ^ ℓ := by
      rw [hδ, mul_inv_cancel_left]
    have hval : ((η' : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) =
        ((η : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) *
          ((δ : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) ^ ℓ := by
      rw [hmul_me, Units.val_mul, Units.val_pow_eq_pow_val, MulMemClass.coe_mul,
        SubmonoidClass.coe_pow]
    rw [hval, ← hu]
    dsimp only [u']
    rw [Units.val_mul, Units.coe_map, Units.val_pow_eq_pow_val, map_mul, map_pow]
    rfl
  obtain ⟨⟨Q', hQ'p, hQ'o⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 L')))
  have : Q'.IsPrime := hQ'p
  have : Q'.LiesOver w.asIdeal := hQ'o
  have : w.asIdeal.LiesOver v.1.asIdeal := hw
  have hQ'v : Q'.LiesOver v.1.asIdeal := Ideal.LiesOver.trans Q' w.asIdeal v.1.asIdeal
  let w' : HeightOneSpectrum (𝓞 L') :=
    ⟨Q', hQ'p, Ideal.ne_bot_of_liesOver_of_ne_bot v.1.ne_bot Q'⟩
  rw [conjUnitVal_eq_of_mem (powerClassInv_powerClassRep_of_conjInv y)
    v hL' u' hu' w' hQ'v]
  exact count_map_mul_pow_mod_eq ((mem_unramifiedSepSet_iff.mp hL').2.2 v.1 v.2)
    w w' hQ'v (HeightOneSpectrum.ext hQ'o.over.symm) u uδ

private lemma exists_unit_conjInv_eq {E : Type*} [Field E] [NumberField E] {ℓ : ℕ}
    [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
    (y : ContCohomology.H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
      (maximalUnramifiedSep E S).fixingSubgroup) :
    ∃ (η : (↥(maximalUnramifiedSep E S))ˣ)
      (hy_mem : unramifiedKummerEquiv E ℓ S
        (Additive.ofMul (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η)) ∈
        ContCohomology.H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
          (maximalUnramifiedSep E S).fixingSubgroup),
      y = ⟨unramifiedKummerEquiv E ℓ S
        (Additive.ofMul (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η)),
        hy_mem⟩ := by
  let η : (↥(maximalUnramifiedSep E S))ˣ :=
    powerClassRep (↥(maximalUnramifiedSep E S))ˣ ℓ
      (Additive.toMul ((unramifiedKummerEquiv E ℓ S).symm y.1))
  have hy_val : y.1 = unramifiedKummerEquiv E ℓ S
      (Additive.ofMul (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η)) := by
    rw [powerClassRep_mk, ofMul_toMul, AddEquiv.apply_symm_apply]
  exact ⟨η, hy_val ▸ y.2, Subtype.ext hy_val⟩

private lemma exists_pow_eq_of_forall_dvd_count {E : Type*} [Field E] [NumberField E]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
    (hSℓ : primesAboveSet E ℓ ⊆ S)
    (η : (↥(maximalUnramifiedSep E S))ˣ)
    {L : IntermediateField E (SeparableClosure E)} [NumberField L]
    (hL : L ∈ unramifiedSepSet E S)
    (u : Lˣ) (hu : L.val (u : L) = ((η : ↥(maximalUnramifiedSep E S)) :
      SeparableClosure E))
    (hdvd : ∀ (v : HeightOneSpectrum (𝓞 E)), v ∉ S →
      ∀ (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.LiesOver v.asIdeal →
        (ℓ : ℤ) ∣ FractionalIdeal.count L w (FractionalIdeal.spanSingleton (𝓞 L)⁰ (u : L))) :
    ∃ γME : (↥(maximalUnramifiedSep E S))ˣ, γME ^ ℓ = η := by
  have hℓ_unit_L : IsUnit (ℓ : L) := IsUnit.mk0 (ℓ : L) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
  obtain ⟨γL, hγL⟩ := exists_pow_eq_units_map hℓ_unit_L u
  let γsep : (SeparableClosure E)ˣ :=
    Units.map (separableClosureRingEquiv E L L.val).toMonoidHom γL
  have hγ_pow : (γsep : SeparableClosure E) ^ ℓ = L.val (u : L) := by
    rw [Units.coe_map, ← map_pow, ← Units.val_pow_eq_pow_val, hγL]
    simp
  have hSℓ' : ∀ v : HeightOneSpectrum (𝓞 E), v ∉ S → (ℓ : 𝓞 E) ∉ v.asIdeal :=
    fun v hvS hmem ↦ hvS (hSℓ (mem_primesAboveSet_iff.mpr hmem))
  have hγ_mem : (γsep : SeparableClosure E) ∈ maximalUnramifiedSep E S :=
    radical_mem_maximalSep hSℓ' hL hγ_pow hdvd
  let γME : (↥(maximalUnramifiedSep E S))ˣ := Units.mk0 ⟨_, hγ_mem⟩
    fun h0 ↦ γsep.ne_zero (congrArg Subtype.val h0)
  refine ⟨γME, ?_⟩
  apply Units.ext
  apply Subtype.ext
  rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow]
  exact hγ_pow.trans hu

private lemma conjInv_mk_eq_zero_of_exists_pow {E : Type*} [Field E] [NumberField E]
    {ℓ : ℕ} [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
    (η : (↥(maximalUnramifiedSep E S))ˣ)
    (hy_mem : unramifiedKummerEquiv E ℓ S
      (Additive.ofMul (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η)) ∈
      ContCohomology.H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
        (maximalUnramifiedSep E S).fixingSubgroup)
    (hpow : ∃ γME : (↥(maximalUnramifiedSep E S))ˣ, γME ^ ℓ = η) :
    (⟨unramifiedKummerEquiv E ℓ S
      (Additive.ofMul (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η)),
      hy_mem⟩ : ContCohomology.H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
        (maximalUnramifiedSep E S).fixingSubgroup) = 0 := by
  have hη_one : powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η = 1 := by
    rw [← MonoidHom.mem_ker, ker_powerClassHom, mem_powerSubgroup_iff]
    exact hpow
  apply Subtype.ext
  change unramifiedKummerEquiv E ℓ S
    (Additive.ofMul (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η)) = 0
  rw [hη_one, ofMul_one, map_zero]

private lemma conjInv_mk_eq_zero_of_divMod_eq_zero {E : Type*} [Field E] [NumberField E]
    {ℓ : ℕ} [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
    (hSℓ : primesAboveSet E ℓ ⊆ S)
    (η : (↥(maximalUnramifiedSep E S))ˣ)
    (hy_mem : unramifiedKummerEquiv E ℓ S
      (Additive.ofMul (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η)) ∈
      ContCohomology.H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
        (maximalUnramifiedSep E S).fixingSubgroup)
    (hzero : kummerDivisorHom E ℓ S
      ⟨unramifiedKummerEquiv E ℓ S
        (Additive.ofMul (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η)),
        hy_mem⟩ = 0) :
    (⟨unramifiedKummerEquiv E ℓ S
      (Additive.ofMul (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ η)),
      hy_mem⟩ : ContCohomology.H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
        (maximalUnramifiedSep E S).fixingSubgroup) = 0 := by
  let L := IntermediateField.normalClosure E
    (IntermediateField.adjoin E
      {((η : ↥(maximalUnramifiedSep E S)) : SeparableClosure E)})
    (SeparableClosure E)
  have hL : L ∈ unramifiedSepSet E S :=
    normalClosure_mem_sepSet (S := S) η
  have hz_mem : ((η : ↥(maximalUnramifiedSep E S)) : SeparableClosure E) ∈ L :=
    IntermediateField.le_normalClosure (IntermediateField.adjoin E _)
      (IntermediateField.mem_adjoin_simple_self E _)
  have : FiniteDimensional E L := (mem_unramifiedSepSet_iff.mp hL).1
  have : NumberField L := NumberField.of_module_finite E L
  let u : Lˣ := liftSubfieldUnit η hz_mem
  have hdvd : ∀ (v : HeightOneSpectrum (𝓞 E)), v ∉ S →
      ∀ (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.LiesOver v.asIdeal →
        (ℓ : ℤ) ∣ FractionalIdeal.count L w (FractionalIdeal.spanSingleton (𝓞 L)⁰ (u : L)) := by
    intro v hvS w hw
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← kummerDivisorHom_apply_mem η hy_mem ⟨v, hvS⟩ hL u rfl w hw, hzero, Finsupp.zero_apply]
  exact conjInv_mk_eq_zero_of_exists_pow η hy_mem
    (exists_pow_eq_of_forall_dvd_count hSℓ η hL u rfl hdvd)

/-- **Injectivity of `kummerDivisorHom`**: when `primesAboveSet E ℓ ⊆ S`, a conjugation-invariant
class in `H1 N_E (KummerCoeff E ℓ)` whose prime valuations outside `S` are all divisible by `ℓ` is
zero. -/
theorem kummerDivisorHom_injective (E : Type*) [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    {S : Set (HeightOneSpectrum (𝓞 E))} (hSℓ : primesAboveSet E ℓ ⊆ S) :
    Function.Injective (kummerDivisorHom E ℓ S) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro y hy
  rw [AddMonoidHom.mem_ker] at hy
  let hex := exists_unit_conjInv_eq y
  have hy_eq := hex.choose_spec.choose_spec
  rw [hy_eq] at hy ⊢
  exact conjInv_mk_eq_zero_of_divMod_eq_zero hSℓ hex.choose hex.choose_spec.choose hy

private lemma explicitRes1_kummerMap_algHom {E M : Type*} [Field E] [CharZero E]
    [Field M] [Algebra E M] {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (ι : M →ₐ[E] SeparableClosure E) (a : Eˣ) :
    ContCohomology.explicitRes1 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
      ι.fieldRange.fixingSubgroup
        (Multiplicative.toAdd (kummerMap E ℓ
          (IsUnit.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) a)) =
      fixingSubgroupKummerEquiv ι (IsUnit.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero))
        (Additive.ofMul (powerClassHom Mˣ ℓ (Units.map (algebraMap E M).toMonoidHom a))) := by
  have hℓ_unit : IsUnit (ℓ : E) := IsUnit.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
  obtain ⟨α, hα⟩ := exists_pow_eq_units_map hℓ_unit a
  have hα_val : (α : SeparableClosure E) ^ ℓ =
      ι ((Units.map (algebraMap E M).toMonoidHom a : Mˣ) : M) :=
    (congrArg Units.val hα).trans (ι.commutes (a : E)).symm
  rw [powerClassHom_apply, kummerMap_eq_kummerCocycleClass hℓ_unit hα,
    fixingSubgroupKummerEquiv_ofMul_mk hℓ_unit hα_val, kummerCocycleClass_def]
  let cE : ContCohomology.Z1 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ) :=
    ⟨kummerCocycle hα, kummerCocycle_mem_Z1 hα⟩
  let cN : ContCohomology.Z1 ↥ι.fieldRange.fixingSubgroup (KummerCoeff E ℓ) :=
    subgroupKummerCocycle (N := ι.fieldRange.fixingSubgroup)
      (smul_pow_eq_of_mem_fixingSubgroup hα_val)
  change ContCohomology.explicitRes1 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
      ι.fieldRange.fixingSubgroup
      (cE : ContCohomology.H1 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)) =
    (cN : ContCohomology.H1 ↥ι.fieldRange.fixingSubgroup (KummerCoeff E ℓ))
  rw [ContCohomology.explicitRes1_mk]
  refine congrArg _
    (Subtype.ext (funext fun h ↦ Additive.toMul.injective (Subtype.ext (Units.ext ?_))))
  simp [cE, cN]

private lemma explicitResConj1_kummerMap_intermediateField {E : Type*} [Field E] [CharZero E]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (ME : IntermediateField E (SeparableClosure E))
    [ME.fixingSubgroup.Normal] (a : Eˣ) :
    (ContCohomology.explicitResConj1 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
      ME.fixingSubgroup
        (Multiplicative.toAdd (kummerMap E ℓ
          (IsUnit.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) a))).1 =
      kummerFieldEquiv E ℓ ME
        (Additive.ofMul (powerClassHom (↥ME)ˣ ℓ
          (Units.map (algebraMap E ↥ME).toMonoidHom a))) := by
  have hsub : ME.val.fieldRange.fixingSubgroup = ME.fixingSubgroup :=
    congrArg IntermediateField.fixingSubgroup ME.fieldRange_val
  rw [ContCohomology.coe_explicitResConj1, ← explicitRes1_h1CongrSubgroup hsub,
    explicitRes1_kummerMap_algHom ME.val a]
  rfl

private lemma explicitResConj1_kummerMap_eq {E : Type*} [Field E] [NumberField E] {ℓ : ℕ}
    [hℓ : Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))} (a : Eˣ) :
    (ContCohomology.explicitResConj1 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
      (maximalUnramifiedSep E S).fixingSubgroup
        (Multiplicative.toAdd (kummerMap E ℓ
          (IsUnit.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) a))).1 =
      unramifiedKummerEquiv E ℓ S
        (Additive.ofMul (powerClassHom (↥(maximalUnramifiedSep E S))ˣ ℓ
          (Units.map (algebraMap E ↥(maximalUnramifiedSep E S)).toMonoidHom a))) :=
  explicitResConj1_kummerMap_intermediateField (maximalUnramifiedSep E S) a

/-- On restricted global Kummer classes `explicitResConj1 (kummerMap a)`, `kummerDivisorHom`
computes the principal divisor multiplicity modulo `ℓ` outside `S`. -/
theorem kummerDivisorHom_resConj1 {E : Type*} [Field E] [NumberField E]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))} (a : Eˣ)
    (v : {v : HeightOneSpectrum (𝓞 E) // v ∉ S}) :
    kummerDivisorHom E ℓ S
      (ContCohomology.explicitResConj1 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
        (maximalUnramifiedSep E S).fixingSubgroup
          (Multiplicative.toAdd (kummerMap E ℓ
            (IsUnit.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) a))) v =
      ((FractionalIdeal.count E v.1 (FractionalIdeal.spanSingleton (𝓞 E)⁰ (a : E)) : ℤ) :
        ZMod ℓ) := by
  let ME := maximalUnramifiedSep E S
  let η : (↥ME)ˣ := Units.map (algebraMap E ↥ME).toMonoidHom a
  let y := ContCohomology.explicitResConj1 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
    ME.fixingSubgroup (Multiplicative.toAdd (kummerMap E ℓ
      (IsUnit.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) a))
  have hy_eq : y.1 = unramifiedKummerEquiv E ℓ S
      (Additive.ofMul (powerClassHom (↥ME)ˣ ℓ η)) :=
    explicitResConj1_kummerMap_eq a
  have hy_mem : unramifiedKummerEquiv E ℓ S
      (Additive.ofMul (powerClassHom (↥ME)ˣ ℓ η)) ∈
      ContCohomology.H1ConjInvariants (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
        ME.fixingSubgroup :=
    hy_eq ▸ y.2
  have hsub_eq : y = ⟨unramifiedKummerEquiv E ℓ S
      (Additive.ofMul (powerClassHom (↥ME)ˣ ℓ η)), hy_mem⟩ :=
    Subtype.ext hy_eq
  change kummerDivisorHom E ℓ S y v = _
  rw [hsub_eq]
  let L₀ : IntermediateField E (SeparableClosure E) := ⊥
  have hL₀ : L₀ ∈ unramifiedSepSet E S := bot_mem_unramifiedSepSet E S
  have : FiniteDimensional E L₀ := (mem_unramifiedSepSet_iff.mp hL₀).1
  have : NumberField L₀ := NumberField.of_module_finite E L₀
  let eBot : E ≃ₐ[E] L₀ := (IntermediateField.botEquiv E (SeparableClosure E)).symm
  let u₀ : L₀ˣ := Units.map eBot.toRingEquiv.toMonoidHom a
  have hu₀_alg : (u₀ : L₀) = algebraMap E L₀ (a : E) := by
    simpa [u₀] using eBot.commutes (a : E)
  have hu₀ : L₀.val (u₀ : L₀) = ((η : ↥ME) : SeparableClosure E) := by
    rw [hu₀_alg, L₀.val.commutes (a : E)]
    exact (ME.val.commutes (a : E)).symm
  obtain ⟨⟨Q₀, hQ₀p, hQ₀o⟩⟩ := (inferInstance : Nonempty (v.1.asIdeal.primesOver (𝓞 L₀)))
  have : Q₀.IsPrime := hQ₀p
  have : Q₀.LiesOver v.1.asIdeal := hQ₀o
  let w₀ : HeightOneSpectrum (𝓞 L₀) :=
    ⟨Q₀, hQ₀p, Ideal.ne_bot_of_liesOver_of_ne_bot v.1.ne_bot Q₀⟩
  rw [kummerDivisorHom_apply_mem η hy_mem v hL₀ u₀ hu₀ w₀ hQ₀o]
  have hunder : w₀.under (𝓞 E) = v.1 := HeightOneSpectrum.ext hQ₀o.over.symm
  have hcnt := count_span_eq_of_unramified
    ((mem_unramifiedSepSet_iff.mp hL₀).2.2 v.1 v.2) w₀ hQ₀o a
  rw [hunder] at hcnt
  rw [hu₀_alg, hcnt]

/-- Unconditional ground witness of `kummerDivisorHom_injective` over `ℚ` at `ℓ = 3` and
`S = primesAboveSet ℚ 3`. -/
theorem kummerDivisorHom_inj_rat3 :
    Function.Injective (kummerDivisorHom ℚ 3 (primesAboveSet ℚ 3)) :=
  kummerDivisorHom_injective ℚ 3 subset_rfl

end DivisorValuation

end PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.KummerDivisorValuation
