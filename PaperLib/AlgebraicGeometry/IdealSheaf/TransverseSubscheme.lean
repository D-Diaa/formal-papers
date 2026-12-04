module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Data.Rat.Init
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.Topology.KrullDimension.Local

/-!
# Zero-Dimensional Reduced Subschemes and Zariski Tangent Transversality

This module connects zero-dimensional reduced intersections of closed subschemes with Zariski
cotangent generation and Zariski tangent transversality at every support point, without Noetherian,
finite-index, or field-base hypotheses:

1. **Zero-dimensional reduced rings**: in any reduced local commutative semiring `(R, 𝔪)` of Krull
   dimension `≤ 0`, `𝔪 = ⊥` and every ideal is `⊥` or `⊤`. Localizing at maximal ideals shows that
   every ideal of a reduced zero-dimensional commutative semiring is radical, hence every quotient
   of a reduced zero-dimensional commutative ring is reduced.
2. **Closed subschemes of zero-dimensional reduced schemes**: `Scheme.IsZeroDimReduced X` holds iff
   `IsReduced X ∧ topologicalKrullDim X ≤ 0`, equivalently iff every affine open has reduced
   zero-dimensional coordinate ring. Closed immersions inherit `IsZeroDimReduced`, forcing
   `(I ⊔ J).subscheme`, `(⨆ r, (I_Y ⊔ I r)).subscheme`, and `(⨆ r, (I r).comap J.subschemeι)`
   (via `subschemeComapSubschemeιIsoSup : (I.comap J.subschemeι).subscheme ≅ (I ⊔ J).subscheme`)
   to be zero-dimensional and reduced whenever one factor or ambient intersection is.
3. **Zariski cotangent and tangent transversality**: `IsLocalRing.zariskiTangentSubspace I` is the
   annihilator in `Module.Dual κ (IsLocalRing.CotangentSpace R)` of `zariskiCotangentSubspace I`.
   Suprema of ideals map to infima of Zariski tangent subspaces, any `I < ⊤` with `R ⧸ I` reduced
   and zero-dimensional equals `𝔪`, and passing to `Scheme.stalkIdeal` yields maximal-ideal
   generation and tangent transversality on `X` and on `J.subscheme`.
4. **Witnesses**: `Spec (.of ℚ)`, `[Nontrivial]` `Spec (.of (ℚ × ℚ))`, transverse coordinate axes
   on `𝔸²_ℚ`, dual numbers `ℚ[X] ⧸ (X²)`, and `Spec (.of ℚ[X])`.

## Main declarations

- `IsLocalRing.maximalIdeal_eq_bot_of_isReduced_of_krullDimLE_zero`,
  `Ideal.isRadical_of_isReduced_of_krullDimLE_zero`, `isReduced_quotient_of_krullDimLE_zero`.
- `AlgebraicGeometry.Scheme.IsZeroDimReduced`,
  `AlgebraicGeometry.Scheme.isZeroDimReduced_of_isClosedImmersion`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isZeroDimReduced_subscheme_sup`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isZeroDimReduced_subscheme_sup_iSup`,
  `AlgebraicGeometry.Scheme.IdealSheafData.subschemeComapSubschemeιIsoSup`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isZeroDimReduced_subscheme_iSup_comap`.
- `IsLocalRing.zariskiTangentSubspace`, `AlgebraicGeometry.Scheme.stalkIdeal`,
  `IsLocalRing.iInf_zariskiTangentSubspace_eq_bot_of_iSup_eq_maximalIdeal`,
  `IsLocalRing.eq_maximalIdeal_of_isReduced_of_krullDimLE_zero`,
  `AlgebraicGeometry.Scheme.iSup_stalkIdeal_eq_maximalIdeal_of_isZeroDimReduced`,
  `AlgebraicGeometry.Scheme.iInf_zariskiTangentSubspace_stalkIdeal_eq_bot_of_isZeroDimReduced`.
-/

public section

open CategoryTheory Limits TopologicalSpace
open scoped Polynomial

/-! ### 1. Zero-dimensional reduced commutative rings -/

section ZeroDimReducedRings

/-- In a reduced local commutative semiring of Krull dimension `≤ 0`, the maximal ideal is `⊥`. -/
theorem IsLocalRing.maximalIdeal_eq_bot_of_isReduced_of_krullDimLE_zero {R : Type*}
    [CommSemiring R] [IsLocalRing R] [IsReduced R] [Ring.KrullDimLE 0 R] :
    IsLocalRing.maximalIdeal R = ⊥ := by
  rw [← Ring.KrullDimLE.nilradical_eq_maximalIdeal, nilradical_eq_zero, Ideal.zero_eq_bot]

/-- In a reduced local commutative semiring of Krull dimension `≤ 0`, every ideal is `⊥` or `⊤`. -/
theorem IsLocalRing.eq_bot_or_eq_top_of_isReduced_of_krullDimLE_zero {R : Type*}
    [CommSemiring R] [IsLocalRing R] [IsReduced R] [Ring.KrullDimLE 0 R] (I : Ideal R) :
    I = ⊥ ∨ I = ⊤ := by
  by_cases hI : I = ⊤
  · exact Or.inr hI
  · exact Or.inl <| le_bot_iff.mp <| (IsLocalRing.le_maximalIdeal hI).trans_eq
      IsLocalRing.maximalIdeal_eq_bot_of_isReduced_of_krullDimLE_zero

private lemma isReduced_localization_of_isReduced {R : Type*} [CommSemiring R] [IsReduced R]
    (M : Submonoid R) (S : Type*) [CommSemiring S] [Algebra R S] [IsLocalization M S] :
    IsReduced S := by
  refine ⟨fun z ⟨n, hn⟩ ↦ ?_⟩
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
  rw [← IsLocalization.mk'_pow, IsLocalization.mk'_eq_zero_iff] at hn
  obtain ⟨t, ht⟩ := hn
  have hnil : (t.1 * r) ^ (n + 1) = 0 := by
    calc (t.1 * r) ^ (n + 1) = t.1 ^ n * (t.1 * r ^ n) * r := by ring
      _ = 0 := by rw [ht, mul_zero, zero_mul]
  exact (IsLocalization.mk'_eq_zero_iff r s).mpr ⟨t, eq_zero_of_pow_eq_zero hnil⟩

/-- In a reduced commutative semiring `R` of Krull dimension at most `0`, every ideal is radical. -/
theorem Ideal.isRadical_of_isReduced_of_krullDimLE_zero {R : Type*} [CommSemiring R]
    [IsReduced R] [Ring.KrullDimLE 0 R] (I : Ideal R) : I.IsRadical := by
  intro x hx
  by_contra hxI
  let J : Ideal R :=
    { carrier := {r : R | r * x ∈ I}
      add_mem' := fun {a b} ha hb ↦ by change (a + b) * x ∈ I; rw [add_mul]; exact I.add_mem ha hb
      zero_mem' := by change 0 * x ∈ I; rw [zero_mul]; exact I.zero_mem
      smul_mem' := fun c {r} hr ↦ by
        change (c * r) * x ∈ I; rw [mul_assoc]; exact I.mul_mem_left c hr }
  have hJ : J ≠ ⊤ := fun htop ↦ hxI <| by
    have h1 : (1 : R) ∈ J := htop ▸ Submodule.mem_top
    change (1 : R) * x ∈ I at h1; rwa [one_mul] at h1
  obtain ⟨𝔪, h𝔪_max, hJ𝔪⟩ := J.exists_le_maximal hJ
  have h𝔪_prime : 𝔪.IsPrime := h𝔪_max.isPrime
  let R𝔪 := Localization.AtPrime 𝔪
  have : IsReduced R𝔪 := isReduced_localization_of_isReduced 𝔪.primeCompl R𝔪
  have : Ring.KrullDimLE 0 R𝔪 :=
    Ring.KrullDimLE.of_isLocalization 𝔪 𝔪.mem_minimalPrimes_of_krullDimLE_zero R𝔪
  have hrad_local : (I.map (algebraMap R R𝔪)).IsRadical := by
    rcases IsLocalRing.eq_bot_or_eq_top_of_isReduced_of_krullDimLE_zero
        (I.map (algebraMap R R𝔪)) with h | h <;> rw [h]
    · rw [← Ideal.zero_eq_bot, ← nilradical_eq_zero]; exact Ideal.radical_isRadical ⊥
    · exact fun _ _ ↦ Submodule.mem_top
  have hx_loc : algebraMap R R𝔪 x ∈ I.map (algebraMap R R𝔪) := by
    rw [← hrad_local.radical, ← IsLocalization.map_radical 𝔪.primeCompl R𝔪 I]
    exact Ideal.mem_map_of_mem _ hx
  obtain ⟨s, hs𝔪, hsx⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔪.primeCompl R𝔪 I x).mp hx_loc
  exact hs𝔪 (hJ𝔪 hsx)

/-- In a reduced commutative semiring of Krull dimension `≤ 0`, every ideal equals its radical. -/
theorem Ideal.radical_eq_self_of_isReduced_of_krullDimLE_zero {R : Type*} [CommSemiring R]
    [IsReduced R] [Ring.KrullDimLE 0 R] (I : Ideal R) : I.radical = I :=
  (Ideal.isRadical_of_isReduced_of_krullDimLE_zero I).radical

/-- Every quotient `R ⧸ I` of a reduced commutative ring `R` of Krull dimension `≤ 0` is reduced. -/
theorem isReduced_quotient_of_krullDimLE_zero {R : Type*} [CommRing R] [IsReduced R]
    [Ring.KrullDimLE 0 R] (I : Ideal R) : IsReduced (R ⧸ I) :=
  (Ideal.isRadical_iff_quotient_reduced I).mp (Ideal.isRadical_of_isReduced_of_krullDimLE_zero I)

end ZeroDimReducedRings

/-! ### 2. Closed subschemes of zero-dimensional reduced schemes -/

namespace AlgebraicGeometry.Scheme

universe u

/-- A scheme `X` is zero-dimensional and reduced if `IsReduced X ∧ topologicalKrullDim X ≤ 0`. -/
def IsZeroDimReduced (X : Scheme.{u}) : Prop := IsReduced X ∧ topologicalKrullDim X ≤ 0

/-- Definitional unfolding of `Scheme.IsZeroDimReduced`. -/
theorem isZeroDimReduced_def (X : Scheme.{u}) :
    X.IsZeroDimReduced = (IsReduced X ∧ topologicalKrullDim X ≤ 0) := by rw [IsZeroDimReduced]

/-- Characterization of `Scheme.IsZeroDimReduced` as `IsReduced X ∧ topologicalKrullDim X ≤ 0`. -/
@[simp, grind =]
theorem isZeroDimReduced_iff {X : Scheme.{u}} :
    X.IsZeroDimReduced ↔ IsReduced X ∧ topologicalKrullDim X ≤ 0 := by rw [IsZeroDimReduced]

/-- `Scheme.IsZeroDimReduced` is preserved along scheme isomorphisms. -/
theorem IsZeroDimReduced.of_iso {X Y : Scheme.{u}} (e : X ≅ Y) (hX : X.IsZeroDimReduced) :
    Y.IsZeroDimReduced := by
  have : IsReduced X := hX.1
  refine ⟨isReduced_of_isOpenImmersion e.inv, ?_⟩
  rw [← (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).isHomeomorph.topologicalKrullDim_eq]
  exact hX.2

/-- On a zero-dimensional reduced scheme `X`, every affine open `U` has reduced zero-dimensional
coordinate ring `Γ(X, U)`. -/
theorem IsZeroDimReduced.isReduced_and_krullDimLE_zero_sections {X : Scheme.{u}}
    (hX : X.IsZeroDimReduced) (U : X.affineOpens) :
    _root_.IsReduced Γ(X, U) ∧ Ring.KrullDimLE 0 Γ(X, U) := by
  have : IsReduced X := hX.1
  refine ⟨inferInstance, ?_⟩
  rw [Ring.krullDimLE_iff, Nat.cast_zero, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  change topologicalKrullDim (Spec Γ(X, U)) ≤ 0
  rw [← IsHomeomorph.topologicalKrullDim_eq _ U.2.isoSpec.hom.homeomorph.isHomeomorph]
  exact (topologicalKrullDim_subspace_le X U.1).trans hX.2

/-- `X.IsZeroDimReduced` holds iff every affine open `U` has reduced zero-dimensional `Γ(X, U)`. -/
theorem isZeroDimReduced_iff_forall_affineOpens {X : Scheme.{u}} :
    X.IsZeroDimReduced ↔
      ∀ U : X.affineOpens, _root_.IsReduced Γ(X, U) ∧ Ring.KrullDimLE 0 Γ(X, U) := by
  refine ⟨fun hX ↦ hX.isReduced_and_krullDimLE_zero_sections, fun h ↦ ?_⟩
  have hred : IsReduced X := by
    let 𝒰 := X.openCoverOfIsOpenCover _ (iSup_affineOpens_eq_top X)
    have h𝒰 (U : X.affineOpens) : IsReduced (𝒰.X U) := by
      have : _root_.IsReduced Γ(X, U.1) := (h U).1
      have : _root_.IsReduced Γ(U.1.toScheme, ⊤) :=
        isReduced_of_injective U.1.topIso.hom.hom
          (ConcreteCategory.bijective_of_isIso U.1.topIso.hom).1
      have : IsAffine U.1.toScheme := U.2
      exact isReduced_of_isAffine_isReduced U.1.toScheme
    exact @IsReduced.of_openCover _ 𝒰 h𝒰
  refine ⟨hred, ?_⟩
  rw [TauCeti.iSup_topologicalKrullDimAt]
  refine iSup_le fun x ↦ ?_
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  refine (TauCeti.topologicalKrullDimAt_le_of_isOpen U.isOpen hxU).trans ?_
  change topologicalKrullDim U ≤ 0
  rw [IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph]
  change topologicalKrullDim (PrimeSpectrum Γ(X, U)) ≤ 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ← Nat.cast_zero, ← Ring.krullDimLE_iff]
  exact (h ⟨U, hU⟩).2

/-- `Spec R` is zero-dimensional and reduced iff `R` is reduced and `Ring.KrullDimLE 0 R`. -/
@[grind =]
theorem isZeroDimReduced_Spec_iff {R : CommRingCat.{u}} :
    (Spec R).IsZeroDimReduced ↔ _root_.IsReduced R ∧ Ring.KrullDimLE 0 R := by
  rw [isZeroDimReduced_iff, affine_isReduced_iff]
  refine and_congr_right' ?_
  change topologicalKrullDim (PrimeSpectrum R) ≤ 0 ↔ Ring.KrullDimLE 0 R
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ← Nat.cast_zero, Ring.krullDimLE_iff]

/-- **Closed subschemes of zero-dimensional reduced schemes**: if `f : Z ⟶ X` is a closed immersion
and `X` is zero-dimensional and reduced, then `Z` is also zero-dimensional and reduced. -/
theorem isZeroDimReduced_of_isClosedImmersion {Z X : Scheme.{u}} (f : Z ⟶ X)
    [IsClosedImmersion f] (hX : X.IsZeroDimReduced) : Z.IsZeroDimReduced := by
  have hrad : ∀ U : X.affineOpens, (f.ker.ideal U).IsRadical := fun U ↦ by
    obtain ⟨hredU, hdimU⟩ := hX.isReduced_and_krullDimLE_zero_sections U
    exact Ideal.isRadical_of_isReduced_of_krullDimLE_zero (f.ker.ideal U)
  have : IsReduced f.ker.subscheme :=
    (IdealSheafData.isReduced_subscheme_iff_isRadical_ideal f.ker).mpr hrad
  have : IsReduced Z := isReduced_of_isOpenImmersion (asIso f.toImage).hom
  exact ⟨inferInstance, f.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hX.2⟩

/-- Any closed immersion into a finite scheme has a finite source scheme. -/
theorem finite_of_isClosedImmersion {Z X : Scheme.{u}} (f : Z ⟶ X)
    [IsClosedImmersion f] [Finite X] : Finite Z :=
  Finite.of_injective f f.isClosedEmbedding.injective

namespace IdealSheafData

variable {X Y : Scheme.{u}}

/-- If `I.subscheme` is zero-dimensional and reduced, so is `(I ⊔ J).subscheme`. -/
theorem isZeroDimReduced_subscheme_sup {I J : X.IdealSheafData}
    (hI : I.subscheme.IsZeroDimReduced) : (I ⊔ J).subscheme.IsZeroDimReduced :=
  isZeroDimReduced_of_isClosedImmersion (inclusion (le_sup_left : I ≤ I ⊔ J)) hI

/-- If `I.subscheme` is zero-dimensional and reduced, then `(I ⊔ J).subscheme` is reduced. -/
theorem isReduced_subscheme_sup_of_isZeroDimReduced {I J : X.IdealSheafData}
    (hI : I.subscheme.IsZeroDimReduced) : IsReduced (I ⊔ J).subscheme :=
  (isZeroDimReduced_subscheme_sup (J := J) hI).1

/-- If `I.subscheme` is zero-dimensional and reduced, then `(I ⊔ J).radical = I ⊔ J`. -/
theorem radical_sup_eq_self_of_isZeroDimReduced {I J : X.IdealSheafData}
    (hI : I.subscheme.IsZeroDimReduced) : (I ⊔ J).radical = I ⊔ J := by
  have := isReduced_subscheme_sup_of_isZeroDimReduced (J := J) hI
  exact (isReduced_subscheme_iff_radical_eq (I ⊔ J)).mp inferInstance

/-- Over a nonempty index type `ι`, binary supremum with `I_Y` distributes over `⨆ r, I r`. -/
theorem sup_iSup_eq_iSup_sup {ι : Type*} [Nonempty ι] (I_Y : X.IdealSheafData)
    (I : ι → X.IdealSheafData) : I_Y ⊔ ⨆ r, I r = ⨆ r, (I_Y ⊔ I r) := by
  refine le_antisymm ?_ (iSup_le fun r ↦ sup_le_sup_left (le_iSup I r) I_Y)
  obtain ⟨r₀⟩ := ‹Nonempty ι›
  exact sup_le ((le_sup_left : I_Y ≤ I_Y ⊔ I r₀).trans (le_iSup (fun r ↦ I_Y ⊔ I r) r₀))
    (iSup_mono fun _ ↦ le_sup_right)

/-- For any `ι` (including empty `ι`), `IsZeroDimReduced (⨆ r, I r).subscheme` implies
`IsZeroDimReduced (⨆ r, (I_Y ⊔ I r)).subscheme`. -/
theorem isZeroDimReduced_subscheme_sup_iSup {ι : Type*} (I_Y : X.IdealSheafData)
    (I : ι → X.IdealSheafData) (hI : (⨆ r, I r).subscheme.IsZeroDimReduced) :
    (⨆ r, (I_Y ⊔ I r)).subscheme.IsZeroDimReduced :=
  isZeroDimReduced_of_isClosedImmersion (inclusion (iSup_mono fun _ ↦ le_sup_right)) hI

/-- For any `ι`, `IsZeroDimReduced (⨆ r, I r).subscheme` implies
`IsReduced (⨆ r, (I_Y ⊔ I r)).subscheme`. -/
theorem isReduced_subscheme_sup_iSup {ι : Type*} (I_Y : X.IdealSheafData)
    (I : ι → X.IdealSheafData) (hI : (⨆ r, I r).subscheme.IsZeroDimReduced) :
    IsReduced (⨆ r, (I_Y ⊔ I r)).subscheme :=
  (isZeroDimReduced_subscheme_sup_iSup I_Y I hI).1

/-- Pulling back ideal sheaves along any scheme morphism `f : X ⟶ Y` preserves arbitrary `iSup`. -/
@[simp, grind =]
theorem comap_iSup {ι : Type*} (I : ι → Y.IdealSheafData) (f : X ⟶ Y) :
    (⨆ r, I r).comap f = ⨆ r, (I r).comap f := (map_gc f).l_iSup

/-- On `J.subscheme`, `(inclusion le_sup_right).ker = (I.comap J.subschemeι).subschemeι.ker`. -/
theorem ker_inclusion_sup_right (I J : X.IdealSheafData) :
    (inclusion (le_sup_right : J ≤ I ⊔ J)).ker = (I.comap J.subschemeι).subschemeι.ker := by
  have hJ : J.comap J.subschemeι = ⊥ :=
    (congrArg (·.comap J.subschemeι) J.ker_subschemeι).symm.trans J.subschemeι.comap_ker_self
  rw [ker_inclusion, comap_sup, hJ, sup_bot_eq, ker_subschemeι]

/-- Canonical scheme isomorphism `(I.comap J.subschemeι).subscheme ≅ (I ⊔ J).subscheme`. -/
noncomputable def subschemeComapSubschemeιIsoSup (I J : X.IdealSheafData) :
    (I.comap J.subschemeι).subscheme ≅ (I ⊔ J).subscheme :=
  @asIso _ _ _ _ (IsClosedImmersion.lift (inclusion (le_sup_right : J ≤ I ⊔ J))
      (I.comap J.subschemeι).subschemeι (ker_inclusion_sup_right I J).le)
    (IsClosedImmersion.isIso_lift _ _ (ker_inclusion_sup_right I J))

/-- Definitional characterization of `subschemeComapSubschemeιIsoSup`. -/
theorem subschemeComapSubschemeιIsoSup_def (I J : X.IdealSheafData) :
    subschemeComapSubschemeιIsoSup I J =
      @asIso _ _ _ _ (IsClosedImmersion.lift (inclusion (le_sup_right : J ≤ I ⊔ J))
        (I.comap J.subschemeι).subschemeι (ker_inclusion_sup_right I J).le)
        (IsClosedImmersion.isIso_lift _ _ (ker_inclusion_sup_right I J)) := by
  rw [subschemeComapSubschemeιIsoSup]

/-- Composing `(subschemeComapSubschemeιIsoSup I J).hom` with `inclusion le_sup_right`. -/
@[reassoc (attr := simp)]
theorem subschemeComapSubschemeιIsoSup_hom_inclusion (I J : X.IdealSheafData) :
    (subschemeComapSubschemeιIsoSup I J).hom ≫ inclusion (le_sup_right : J ≤ I ⊔ J) =
      (I.comap J.subschemeι).subschemeι := by
  rw [subschemeComapSubschemeιIsoSup, asIso_hom, IsClosedImmersion.lift_fac]

/-- Inverse factorization of `subschemeComapSubschemeιIsoSup` along `subschemeι`. -/
@[reassoc (attr := simp)]
theorem subschemeComapSubschemeιIsoSup_inv_subschemeι (I J : X.IdealSheafData) :
    (subschemeComapSubschemeιIsoSup I J).inv ≫ (I.comap J.subschemeι).subschemeι =
      inclusion (le_sup_right : J ≤ I ⊔ J) := by
  rw [Iso.inv_comp_eq, subschemeComapSubschemeιIsoSup_hom_inclusion]

/-- Composing `(subschemeComapSubschemeιIsoSup I J).hom` with `(I ⊔ J).subschemeι`. -/
@[reassoc (attr := simp)]
theorem subschemeComapSubschemeιIsoSup_hom_subschemeι (I J : X.IdealSheafData) :
    (subschemeComapSubschemeιIsoSup I J).hom ≫ (I ⊔ J).subschemeι =
      (I.comap J.subschemeι).subschemeι ≫ J.subschemeι := by
  rw [← inclusion_subschemeι (le_sup_right : J ≤ I ⊔ J), ← Category.assoc,
    subschemeComapSubschemeιIsoSup_hom_inclusion]

/-- Existence form of `(I.comap J.subschemeι).subscheme ≅ (I ⊔ J).subscheme`. -/
theorem subscheme_comap_subschemeι_iso_sup (I J : X.IdealSheafData) :
    Nonempty ((I.comap J.subschemeι).subscheme ≅ (I ⊔ J).subscheme) :=
  ⟨subschemeComapSubschemeιIsoSup I J⟩

/-- `IsZeroDimReduced (⨆ r, I r).subscheme` implies
`IsZeroDimReduced (⨆ r, (I r).comap J.subschemeι).subscheme` on `J.subscheme`. -/
theorem isZeroDimReduced_subscheme_iSup_comap {ι : Type*} (J : X.IdealSheafData)
    (I : ι → X.IdealSheafData) (hI : (⨆ r, I r).subscheme.IsZeroDimReduced) :
    (⨆ r, (I r).comap J.subschemeι).subscheme.IsZeroDimReduced := by
  rw [← comap_iSup]
  exact (isZeroDimReduced_subscheme_sup (J := J) hI).of_iso
    (subschemeComapSubschemeιIsoSup _ J).symm

/-- `IsZeroDimReduced (⨆ r, I r).subscheme` implies
`IsReduced (⨆ r, (I r).comap J.subschemeι).subscheme`. -/
theorem isReduced_subscheme_iSup_comap {ι : Type*} (J : X.IdealSheafData)
    (I : ι → X.IdealSheafData) (hI : (⨆ r, I r).subscheme.IsZeroDimReduced) :
    IsReduced (⨆ r, (I r).comap J.subschemeι).subscheme :=
  (isZeroDimReduced_subscheme_iSup_comap J I hI).1

end IdealSheafData

end AlgebraicGeometry.Scheme

/-! ### 3. Zariski cotangent/tangent transversality -/

namespace IsLocalRing

section LocalZariskiTangent

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- The `ResidueField R`-subspace of `CotangentSpace R = 𝔪 / 𝔪²` spanned by `I ⊓ maximalIdeal R`. -/
noncomputable def zariskiCotangentSubspace (I : Ideal R) :
    Submodule (ResidueField R) (CotangentSpace R) :=
  (Submodule.comap (maximalIdeal R).subtype I).map (toCotangentSpace R)

/-- Definitional unfolding of `IsLocalRing.zariskiCotangentSubspace`. -/
theorem zariskiCotangentSubspace_def (I : Ideal R) :
    zariskiCotangentSubspace I =
      (Submodule.comap (maximalIdeal R).subtype I).map (toCotangentSpace R) := by
  rw [zariskiCotangentSubspace]

/-- Membership in `zariskiCotangentSubspace I` is witnessed by an element of `I ⊓ 𝔪`. -/
@[simp, grind =]
theorem mem_zariskiCotangentSubspace_iff {I : Ideal R} {v : CotangentSpace R} :
    v ∈ zariskiCotangentSubspace I ↔
      ∃ x : maximalIdeal R, (x : R) ∈ I ∧ toCotangentSpace R x = v := by
  rw [zariskiCotangentSubspace, Submodule.mem_map]; rfl

private lemma zariskiCotangentSubspace_mono : Monotone (zariskiCotangentSubspace (R := R)) :=
  fun _ _ hIJ ↦ Submodule.map_mono (Submodule.comap_mono hIJ)

/-- The cotangent subspace cut out by `maximalIdeal R` is `⊤`. -/
@[simp, grind =]
theorem zariskiCotangentSubspace_maximalIdeal :
    zariskiCotangentSubspace (maximalIdeal R) = ⊤ := by
  rw [zariskiCotangentSubspace, Submodule.comap_subtype_self, Submodule.map_top,
    LinearMap.range_eq_top]
  exact (maximalIdeal R).toCotangent_surjective

private lemma zariskiCotangentSubspace_top : zariskiCotangentSubspace (⊤ : Ideal R) = ⊤ :=
  top_unique <|
    zariskiCotangentSubspace_maximalIdeal (R := R) ▸ zariskiCotangentSubspace_mono le_top

/-- `zariskiCotangentSubspace` preserves arbitrary suprema of ideals. -/
@[simp, grind =]
theorem zariskiCotangentSubspace_iSup {ι : Type*} (I : ι → Ideal R) :
    zariskiCotangentSubspace (⨆ r, I r) = ⨆ r, zariskiCotangentSubspace (I r) := by
  refine le_antisymm ?_ (iSup_le fun r ↦ zariskiCotangentSubspace_mono (le_iSup I r))
  by_cases htop : ∃ r, I r = ⊤
  · obtain ⟨r₀, hr₀⟩ := htop
    have hsup : (⨆ r, zariskiCotangentSubspace (I r)) = ⊤ :=
      eq_top_iff.mpr ((hr₀ ▸ zariskiCotangentSubspace_top (R := R)).symm.trans_le
        (le_iSup (fun r ↦ zariskiCotangentSubspace (I r)) r₀))
    exact hsup ▸ le_top
  · push Not at htop
    have hle : ∀ r, I r ≤ maximalIdeal R := fun r ↦ le_maximalIdeal (htop r)
    have hcomap : Submodule.comap (maximalIdeal R).subtype (⨆ r, I r) =
        ⨆ r, Submodule.comap (maximalIdeal R).subtype (I r) := by
      apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr (iSup_le hle),
        Submodule.map_iSup]
      refine iSup_congr fun r ↦ ?_
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr (hle r)]
    rw [zariskiCotangentSubspace, hcomap, Submodule.map_iSup]; rfl

/-- The **Zariski tangent subspace** cut out by `I : Ideal R` inside
`Module.Dual (ResidueField R) (CotangentSpace R)`, defined as `(zariskiCotangentSubspace I)⊥`. -/
noncomputable def zariskiTangentSubspace (I : Ideal R) :
    Submodule (ResidueField R) (Module.Dual (ResidueField R) (CotangentSpace R)) :=
  (zariskiCotangentSubspace I).dualAnnihilator

/-- Definitional unfolding of `IsLocalRing.zariskiTangentSubspace`. -/
theorem zariskiTangentSubspace_def (I : Ideal R) :
    zariskiTangentSubspace I = (zariskiCotangentSubspace I).dualAnnihilator := by
  rw [zariskiTangentSubspace]

/-- `φ ∈ zariskiTangentSubspace I` iff `φ (toCotangentSpace R x) = 0` for all `x ∈ I ⊓ 𝔪`. -/
@[simp, grind =]
theorem mem_zariskiTangentSubspace_iff {I : Ideal R}
    {φ : Module.Dual (ResidueField R) (CotangentSpace R)} :
    φ ∈ zariskiTangentSubspace I ↔
      ∀ x : maximalIdeal R, (x : R) ∈ I → φ (toCotangentSpace R x) = 0 := by
  rw [zariskiTangentSubspace_def, Submodule.mem_dualAnnihilator]
  refine ⟨fun h x hx ↦ h (toCotangentSpace R x)
    (mem_zariskiCotangentSubspace_iff.mpr ⟨x, hx, rfl⟩), fun h v hv ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_zariskiCotangentSubspace_iff.mp hv; exact h x hx

/-- The Zariski tangent subspace cut out by `maximalIdeal R` is `⊥`. -/
@[simp, grind =]
theorem zariskiTangentSubspace_maximalIdeal : zariskiTangentSubspace (maximalIdeal R) = ⊥ := by
  rw [zariskiTangentSubspace_def, zariskiCotangentSubspace_maximalIdeal,
    Submodule.dualAnnihilator_top]

/-- `zariskiTangentSubspace` sends arbitrary suprema of ideals to infima of tangent subspaces. -/
@[simp, grind =]
theorem zariskiTangentSubspace_iSup {ι : Type*} (I : ι → Ideal R) :
    zariskiTangentSubspace (⨆ r, I r) = ⨅ r, zariskiTangentSubspace (I r) := by
  ext φ
  simp only [zariskiTangentSubspace_def, zariskiCotangentSubspace_iSup,
    Submodule.mem_dualAnnihilator, Submodule.mem_iInf]
  exact ⟨fun h r w hw ↦ h w (Submodule.mem_iSup_of_mem r hw),
    fun h w hw ↦ iSup_le (f := fun r ↦ zariskiCotangentSubspace (I r)) (a := LinearMap.ker φ) h hw⟩

/-- `zariskiTangentSubspace` sends binary suprema to binary infima of tangent subspaces. -/
@[simp, grind =]
theorem zariskiTangentSubspace_sup (I J : Ideal R) :
    zariskiTangentSubspace (I ⊔ J) = zariskiTangentSubspace I ⊓ zariskiTangentSubspace J := by
  rw [sup_eq_iSup, zariskiTangentSubspace_iSup, iInf_bool_eq]; rfl

/-- **Zariski tangent transversality**: `⨆ r, I r = maximalIdeal R` implies
`⨅ r, zariskiTangentSubspace (I r) = ⊥`. -/
theorem iInf_zariskiTangentSubspace_eq_bot_of_iSup_eq_maximalIdeal {ι : Type*} (I : ι → Ideal R)
    (h : ⨆ r, I r = maximalIdeal R) : ⨅ r, zariskiTangentSubspace (I r) = ⊥ := by
  rw [← zariskiTangentSubspace_iSup, h, zariskiTangentSubspace_maximalIdeal]

/-- Over any local ring `R`, `zariskiTangentSubspace I = ⊥` iff `𝔪 ≤ I ⊔ 𝔪 ^ 2`. -/
theorem zariskiTangentSubspace_eq_bot_iff (I : Ideal R) :
    zariskiTangentSubspace I = ⊥ ↔ maximalIdeal R ≤ I ⊔ maximalIdeal R ^ 2 := by
  have hdual : zariskiTangentSubspace I = ⊥ ↔ zariskiCotangentSubspace I = ⊤ := by
    refine ⟨fun hbot ↦ ?_, fun htop ↦ by
      rw [zariskiTangentSubspace_def, htop, Submodule.dualAnnihilator_top]⟩
    by_contra hne
    have ⟨v, hv⟩ : ∃ v, v ∉ zariskiCotangentSubspace I := by
      contrapose! hne; exact eq_top_iff.mpr fun v _ ↦ hne v
    have hmk : (zariskiCotangentSubspace I).mkQ v ≠ 0 := by
      rwa [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero (ResidueField R) hmk
    have hφ : ψ.comp (zariskiCotangentSubspace I).mkQ ∈ zariskiTangentSubspace I := by
      rw [zariskiTangentSubspace_def, Submodule.mem_dualAnnihilator]
      intro w hw; change ψ ((zariskiCotangentSubspace I).mkQ w) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hw, map_zero]
    rw [hbot, Submodule.mem_bot] at hφ
    exact hψ (congrFun (congrArg DFunLike.coe hφ) v)
  rw [hdual, eq_top_iff]
  refine ⟨fun h m hm ↦ ?_, fun h v _ ↦ ?_⟩
  · obtain ⟨x, hxI, heq⟩ := mem_zariskiCotangentSubspace_iff.mp
      (h (Submodule.mem_top : toCotangentSpace R ⟨m, hm⟩ ∈ ⊤))
    have hsub : (↑(⟨m, hm⟩ - x) : R) ∈ maximalIdeal R ^ 2 := by
      rw [← Ideal.mem_toCotangent_ker, LinearMap.mem_ker, map_sub, sub_eq_zero]; exact heq.symm
    rw [(add_sub_cancel x.1 m).symm]; exact Submodule.add_mem_sup hxI hsub
  · obtain ⟨m, rfl⟩ := (maximalIdeal R).toCotangent_surjective v
    obtain ⟨a, haI, b, hb2, hab⟩ := Submodule.mem_sup.mp (h m.2)
    have ha_m : a ∈ maximalIdeal R := (Ideal.add_mem_iff_left (maximalIdeal R)
      (Ideal.pow_le_self (by decide : 2 ≠ 0) hb2)).mp (hab ▸ m.2)
    refine mem_zariskiCotangentSubspace_iff.mpr ⟨⟨a, ha_m⟩, haI, ?_⟩
    rw [toCotangentSpace_apply, Ideal.toCotangent_eq]
    change a - m.1 ∈ maximalIdeal R ^ 2
    rw [← hab, sub_add_cancel_left]; exact neg_mem hb2

/-- **Nakayama cotangent/tangent transversality equivalence**: when `(maximalIdeal R).FG` and every
`I r ≤ maximalIdeal R`, `⨅ r, zariskiTangentSubspace (I r) = ⊥ ↔ ⨆ r, I r = maximalIdeal R`. -/
theorem iInf_zariskiTangentSubspace_eq_bot_iff_iSup_eq_maximalIdeal {ι : Type*} (I : ι → Ideal R)
    (hle : ∀ r, I r ≤ maximalIdeal R) (hfg : (maximalIdeal R).FG) :
    ⨅ r, zariskiTangentSubspace (I r) = ⊥ ↔ ⨆ r, I r = maximalIdeal R := by
  refine ⟨fun hbot ↦ le_antisymm (iSup_le hle) ?_,
    iInf_zariskiTangentSubspace_eq_bot_of_iSup_eq_maximalIdeal I⟩
  rw [← zariskiTangentSubspace_iSup, zariskiTangentSubspace_eq_bot_iff] at hbot
  apply Submodule.le_of_le_smul_of_le_jacobson hfg (ringJacobson_eq_maximalIdeal R).ge
  rwa [Ideal.smul_eq_mul, ← pow_two]

/-- If `I < ⊤` is a proper ideal of a local ring `R` with `R ⧸ I` reduced and zero-dimensional,
then `I = IsLocalRing.maximalIdeal R`. -/
theorem eq_maximalIdeal_of_isReduced_of_krullDimLE_zero {I : Ideal R} (hI : I < ⊤)
    [IsReduced (R ⧸ I)] [Ring.KrullDimLE 0 (R ⧸ I)] : I = maximalIdeal R := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI.ne
  have : IsLocalRing (R ⧸ I) := .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  exact eq_maximalIdeal
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient I).mpr Ring.KrullDimLE.isField_of_isReduced)

end LocalZariskiTangent

end IsLocalRing

namespace AlgebraicGeometry.Scheme

universe u

section StalkTransversality

variable {X : Scheme.{u}}

/-- The stalk ideal in `X.presheaf.stalk x` cut out by `I : X.IdealSheafData` at `x : X`. -/
noncomputable def stalkIdeal (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  ⨆ (U : X.affineOpens) (hx : x ∈ U.1), (I.ideal U).map (X.presheaf.germ U.1 x hx).hom

/-- Definitional unfolding of `Scheme.stalkIdeal`. -/
theorem stalkIdeal_def (I : X.IdealSheafData) (x : X) :
    stalkIdeal I x =
      ⨆ (U : X.affineOpens) (hx : x ∈ U.1), (I.ideal U).map (X.presheaf.germ U.1 x hx).hom := by
  rw [stalkIdeal]

private lemma map_ideal_germ_eq_of_le (I : X.IdealSheafData) {U V : X.affineOpens}
    (hVU : V.1 ≤ U.1) (x : X) (hx : x ∈ V.1) :
    (I.ideal V).map (X.presheaf.germ V.1 x hx).hom =
      (I.ideal U).map (X.presheaf.germ U.1 x (hVU hx)).hom := by
  rw [← I.map_ideal hVU, Ideal.map_map, ← CommRingCat.hom_comp]
  exact congrArg (Ideal.map · (I.ideal U))
    (congrArg CommRingCat.Hom.hom (X.presheaf.germ_res (homOfLE hVU) x hx))

/-- On any affine open `U` containing `x`, `stalkIdeal I x` equals `(I.ideal U).map germ`. -/
theorem stalkIdeal_eq_map_germ (I : X.IdealSheafData) (U : X.affineOpens) (x : X) (hx : x ∈ U.1) :
    stalkIdeal I x = (I.ideal U).map (X.presheaf.germ U.1 x hx).hom := by
  rw [stalkIdeal]
  refine le_antisymm (iSup₂_le fun V hxV ↦ ?_)
    (le_iSup₂ (f := fun (V : X.affineOpens) (hxV : x ∈ V.1) ↦
      (I.ideal V).map (X.presheaf.germ V.1 x hxV).hom) U hx)
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_inter hx hxV) (U.1.isOpen.inter V.1.isOpen)
  rw [← map_ideal_germ_eq_of_le I (U := V) (V := ⟨W, hW⟩) (fun _ hy ↦ (hWUV hy).2) x hxW,
    map_ideal_germ_eq_of_le I (U := U) (V := ⟨W, hW⟩) (fun _ hy ↦ (hWUV hy).1) x hxW]

/-- Taking stalk ideals at `x` preserves arbitrary suprema of ideal sheaves. -/
@[simp, grind =]
theorem stalkIdeal_iSup {ι : Type*} (I : ι → X.IdealSheafData) (x : X) :
    stalkIdeal (⨆ r, I r) x = ⨆ r, stalkIdeal (I r) x := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  rw [stalkIdeal_eq_map_germ (⨆ r, I r) ⟨U, hU⟩ x hxU, IdealSheafData.ideal_iSup, iSup_apply,
    Ideal.map_iSup]
  exact iSup_congr fun r ↦ (stalkIdeal_eq_map_germ (I r) ⟨U, hU⟩ x hxU).symm

/-- Taking stalk ideals at `x` preserves binary suprema of ideal sheaves. -/
@[simp, grind =]
theorem stalkIdeal_sup (I J : X.IdealSheafData) (x : X) :
    stalkIdeal (I ⊔ J) x = stalkIdeal I x ⊔ stalkIdeal J x := by
  rw [sup_eq_iSup, stalkIdeal_iSup, iSup_bool_eq]; rfl

/-- At `x : X`, `stalkIdeal I x = ⊤` if and only if `x ∉ I.support`. -/
@[simp, grind =]
theorem stalkIdeal_eq_top_iff_notMem_support (I : X.IdealSheafData) (x : X) :
    stalkIdeal I x = ⊤ ↔ x ∉ I.support := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have hmem (s : Γ(X, U)) :
      s ∉ ((hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl : Set Γ(X, U)) ↔ x ∉ X.basicOpen s := by
    refine not_congr ?_
    have hfx : hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
    have h1 : x ∈ X.basicOpen s ↔ hU.primeIdealOf ⟨x, hxU⟩ ∈ (hU.fromSpec ⁻¹ᵁ X.basicOpen s).1 :=
      iff_of_eq (congrArg (· ∈ (X.basicOpen s).1) hfx.symm)
    have h2 : hU.primeIdealOf ⟨x, hxU⟩ ∈ (hU.fromSpec ⁻¹ᵁ X.basicOpen s).1 ↔
        hU.primeIdealOf ⟨x, hxU⟩ ∈ PrimeSpectrum.basicOpen s :=
      iff_of_eq (congrArg (fun V : (Spec Γ(X, U)).Opens ↦ hU.primeIdealOf ⟨x, hxU⟩ ∈ V.1)
        (hU.fromSpec_preimage_basicOpen s))
    exact (h1.trans h2).trans (PrimeSpectrum.mem_basicOpen s (hU.primeIdealOf ⟨x, hxU⟩)) |>.symm
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  rw [stalkIdeal_eq_map_germ I ⟨U, hU⟩ x hxU, ← not_iff_not, ← ne_eq, not_not,
    I.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxU, X.mem_zeroLocus_iff]
  change (I.ideal ⟨U, hU⟩).map (algebraMap Γ(X, U) (X.presheaf.stalk x)) ≠ ⊤ ↔ _
  rw [IsLocalization.map_algebraMap_ne_top_iff_disjoint
    (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl, Set.disjoint_right]
  exact forall₂_congr fun s _ ↦ hmem s

/-- At `x : X`, `stalkIdeal I x < ⊤` if and only if `x ∈ I.support`. -/
@[simp, grind =]
theorem stalkIdeal_lt_top_iff_mem_support (I : X.IdealSheafData) (x : X) :
    stalkIdeal I x < ⊤ ↔ x ∈ I.support := by
  rw [lt_top_iff_ne_top, ne_eq, stalkIdeal_eq_top_iff_notMem_support, not_not]

/-- At `z : I.subscheme`, `RingHom.ker (I.subschemeι.stalkMap z).hom` equals `stalkIdeal I`. -/
theorem ker_stalkMap_subschemeι (I : X.IdealSheafData) (z : I.subscheme) :
    RingHom.ker (I.subschemeι.stalkMap z).hom = stalkIdeal I (I.subschemeι z) := by
  set x := I.subschemeι z
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have hV : IsAffineOpen (I.subschemeι ⁻¹ᵁ U) := hU.preimage I.subschemeι
  rw [stalkIdeal_eq_map_germ I ⟨U, hU⟩ x hxU]
  refine le_antisymm (fun g hg ↦ ?_) (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_)
  · let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hxU).hom.toAlgebra
    have : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal :=
      hU.isLocalization_stalk ⟨x, hxU⟩
    let _ : Algebra Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U) (I.subscheme.presheaf.stalk z) :=
      (I.subscheme.presheaf.germ (I.subschemeι ⁻¹ᵁ U) z hxU).hom.toAlgebra
    have : IsLocalization.AtPrime (I.subscheme.presheaf.stalk z)
        (hV.primeIdealOf ⟨z, hxU⟩).asIdeal := hV.isLocalization_stalk ⟨z, hxU⟩
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl g
    dsimp only at has
    have hφa_zero :
        (I.subscheme.presheaf.germ (I.subschemeι ⁻¹ᵁ U) z hxU).hom (I.subschemeι.app U a) = 0 := by
      have hcomm := congrArg (fun f ↦ f.hom a) (I.subschemeι.germ_stalkMap U z hxU)
      dsimp only [CommRingCat.hom_comp, RingHom.comp_apply] at hcomm
      rw [← hcomm]
      change (I.subschemeι.stalkMap z).hom (algebraMap Γ(X, U) (X.presheaf.stalk x) a) = 0
      rw [← has, map_mul, RingHom.mem_ker.mp hg, zero_mul]
    obtain ⟨t', ht'⟩ := (IsLocalization.map_eq_zero_iff
      (hV.primeIdealOf ⟨z, hxU⟩).asIdeal.primeCompl
      (I.subscheme.presheaf.stalk z) (I.subschemeι.app U a)).mp hφa_zero
    obtain ⟨t, ht⟩ := I.subschemeι_app_surjective ⟨U, hU⟩ t'.1
    have hta_mem : t * a ∈ I.ideal ⟨U, hU⟩ := by
      rw [← I.ker_subschemeι_app ⟨U, hU⟩, RingHom.mem_ker, map_mul]
      change I.subschemeι.app U t * I.subschemeι.app U a = 0; rwa [ht]
    have ht_unit : IsUnit ((X.presheaf.germ U x hxU).hom t) := by
      apply isUnit_of_map_unit (I.subschemeι.stalkMap z).hom
      have hcomm := congrArg (fun f ↦ f.hom t) (I.subschemeι.germ_stalkMap U z hxU)
      dsimp only [CommRingCat.hom_comp, RingHom.comp_apply] at hcomm
      rw [hcomm]
      change IsUnit (algebraMap Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U) (I.subscheme.presheaf.stalk z) _)
      rw [ht]; exact IsLocalization.map_units (I.subscheme.presheaf.stalk z) t'
    have hs_unit : IsUnit ((X.presheaf.germ U x hxU).hom s.1) :=
      IsLocalization.map_units (X.presheaf.stalk x) s
    obtain ⟨u, hu⟩ := hs_unit.mul ht_unit
    have hug : ↑u * g = (X.presheaf.germ U x hxU).hom (t * a) := by
      have has' : g * (X.presheaf.germ U x hxU).hom s.1 = (X.presheaf.germ U x hxU).hom a := has
      calc ↑u * g
        _ = (X.presheaf.germ U x hxU).hom t * (g * (X.presheaf.germ U x hxU).hom s.1) := by
            rw [hu]; ring
        _ = (X.presheaf.germ U x hxU).hom (t * a) := by rw [has', ← map_mul]
    have hinv := Ideal.mul_mem_left _ (↑u⁻¹ : X.presheaf.stalk x)
      (hug.symm ▸ Ideal.mem_map_of_mem _ hta_mem)
    rwa [← mul_assoc, Units.inv_mul, one_mul] at hinv
  · rw [Ideal.mem_comap, RingHom.mem_ker]
    have hcomm := congrArg (fun f ↦ f.hom a) (I.subschemeι.germ_stalkMap U z hxU)
    dsimp only [CommRingCat.hom_comp, RingHom.comp_apply] at hcomm
    have ha0 : (I.subschemeι.app U).hom a = 0 := by
      rwa [← RingHom.mem_ker, I.ker_subschemeι_app ⟨U, hU⟩]
    rw [hcomm, ha0, map_zero]

/-- Canonical ring isomorphism `(X.presheaf.stalk (I.subschemeι z) ⧸ stalkIdeal I (I.subschemeι z))
≃+* I.subscheme.presheaf.stalk z` induced by `I.subschemeι`. -/
noncomputable def stalkQuotientEquivSubschemeStalk (I : X.IdealSheafData) (z : I.subscheme) :
    (X.presheaf.stalk (I.subschemeι z) ⧸ stalkIdeal I (I.subschemeι z)) ≃+*
      I.subscheme.presheaf.stalk z :=
  (Ideal.quotEquivOfEq (ker_stalkMap_subschemeι I z).symm).trans
    (RingHom.quotientKerEquivOfSurjective (I.subschemeι.stalkMap_surjective z))

/-- Definitional characterization of `stalkQuotientEquivSubschemeStalk`. -/
theorem stalkQuotientEquivSubschemeStalk_def (I : X.IdealSheafData) (z : I.subscheme) :
    stalkQuotientEquivSubschemeStalk I z =
      (Ideal.quotEquivOfEq (ker_stalkMap_subschemeι I z).symm).trans
        (RingHom.quotientKerEquivOfSurjective (I.subschemeι.stalkMap_surjective z)) := by
  rw [stalkQuotientEquivSubschemeStalk]

/-- `stalkQuotientEquivSubschemeStalk I z` maps `mk g` to `(I.subschemeι.stalkMap z).hom g`. -/
@[simp, grind =]
theorem stalkQuotientEquivSubschemeStalk_mk (I : X.IdealSheafData) (z : I.subscheme)
    (g : X.presheaf.stalk (I.subschemeι z)) :
    stalkQuotientEquivSubschemeStalk I z (Ideal.Quotient.mk (stalkIdeal I (I.subschemeι z)) g) =
      (I.subschemeι.stalkMap z).hom g := by
  rw [stalkQuotientEquivSubschemeStalk]; rfl

/-- If `I.subscheme` is zero-dimensional and reduced, then at every `x ∈ I.support`,
`stalkIdeal I x = IsLocalRing.maximalIdeal (X.presheaf.stalk x)`. -/
theorem stalkIdeal_eq_maximalIdeal_of_isZeroDimReduced {I : X.IdealSheafData}
    (hI : I.subscheme.IsZeroDimReduced) {x : X} (hx : x ∈ I.support) :
    stalkIdeal I x = IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  have hx_range : x ∈ Set.range I.subschemeι := by rwa [I.range_subschemeι]
  obtain ⟨z, rfl⟩ := hx_range
  have : IsReduced I.subscheme := hI.1
  obtain ⟨W, hW, hzW, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top z)
  let _ : Algebra Γ(I.subscheme, W) (I.subscheme.presheaf.stalk z) :=
    (I.subscheme.presheaf.germ W z hzW).hom.toAlgebra
  have : IsLocalization.AtPrime (I.subscheme.presheaf.stalk z) (hW.primeIdealOf ⟨z, hzW⟩).asIdeal :=
    hW.isLocalization_stalk ⟨z, hzW⟩
  have : Ring.KrullDimLE 0 Γ(I.subscheme, W) :=
    (hI.isReduced_and_krullDimLE_zero_sections ⟨W, hW⟩).2
  have : Ring.KrullDimLE 0 (I.subscheme.presheaf.stalk z) :=
    Ring.KrullDimLE.of_isLocalization _
      (hW.primeIdealOf ⟨z, hzW⟩).asIdeal.mem_minimalPrimes_of_krullDimLE_zero
      (I.subscheme.presheaf.stalk z)
  let e := stalkQuotientEquivSubschemeStalk I z
  have : _root_.IsReduced (X.presheaf.stalk (I.subschemeι z) ⧸ stalkIdeal I (I.subschemeι z)) :=
    isReduced_of_injective e.toRingHom e.injective
  have : Ring.KrullDimLE 0 (X.presheaf.stalk (I.subschemeι z) ⧸ stalkIdeal I (I.subschemeι z)) :=
    Ring.krullDimLE_iff.mpr <|
      (ringKrullDim_eq_of_ringEquiv e).trans_le (Ring.krullDimLE_iff.mp ‹_›)
  exact IsLocalRing.eq_maximalIdeal_of_isReduced_of_krullDimLE_zero
    ((stalkIdeal_lt_top_iff_mem_support I (I.subschemeι z)).mpr hx)

/-- **Scheme-level cotangent generation**: if `(⨆ r, I r).subscheme` is zero-dimensional and
reduced, then at `x ∈ (⨆ r, I r).support`, `⨆ r, stalkIdeal (I r) x = maximalIdeal _`. -/
theorem iSup_stalkIdeal_eq_maximalIdeal_of_isZeroDimReduced {ι : Type*}
    (I : ι → X.IdealSheafData) (hI : (⨆ r, I r).subscheme.IsZeroDimReduced)
    {x : X} (hx : x ∈ (⨆ r, I r).support) :
    ⨆ r, stalkIdeal (I r) x = IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [← stalkIdeal_iSup]; exact stalkIdeal_eq_maximalIdeal_of_isZeroDimReduced hI hx

/-- **Scheme-level Zariski tangent transversality**: if `(⨆ r, I r).subscheme` is zero-dimensional
and reduced, then at `x ∈ (⨆ r, I r).support`, the Zariski tangent subspaces meet in `⊥`. -/
theorem iInf_zariskiTangentSubspace_stalkIdeal_eq_bot_of_isZeroDimReduced {ι : Type*}
    (I : ι → X.IdealSheafData) (hI : (⨆ r, I r).subscheme.IsZeroDimReduced)
    {x : X} (hx : x ∈ (⨆ r, I r).support) :
    ⨅ r, IsLocalRing.zariskiTangentSubspace (stalkIdeal (I r) x) = ⊥ :=
  IsLocalRing.iInf_zariskiTangentSubspace_eq_bot_of_iSup_eq_maximalIdeal _
    (iSup_stalkIdeal_eq_maximalIdeal_of_isZeroDimReduced I hI hx)

/-- If `(⨆ r, I r).subscheme` is zero-dimensional and reduced, then at any
`x ∈ (⨆ r, (J ⊔ I r)).support`, `⨆ r, stalkIdeal (J ⊔ I r) x = maximalIdeal _`. -/
theorem iSup_stalkIdeal_sup_eq_maximalIdeal_of_isZeroDimReduced {ι : Type*}
    (J : X.IdealSheafData) (I : ι → X.IdealSheafData)
    (hI : (⨆ r, I r).subscheme.IsZeroDimReduced) {x : X} (hx : x ∈ (⨆ r, (J ⊔ I r)).support) :
    ⨆ r, stalkIdeal (J ⊔ I r) x = IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
  iSup_stalkIdeal_eq_maximalIdeal_of_isZeroDimReduced (fun r ↦ J ⊔ I r)
    (IdealSheafData.isZeroDimReduced_subscheme_sup_iSup J I hI) hx

/-- If `(⨆ r, I r).subscheme` is zero-dimensional and reduced, then at any
`x ∈ (⨆ r, (J ⊔ I r)).support`, `⨅ r, zariskiTangentSubspace (stalkIdeal (J ⊔ I r) x) = ⊥`. -/
theorem iInf_zariskiTangentSubspace_stalkIdeal_sup_eq_bot_of_isZeroDimReduced {ι : Type*}
    (J : X.IdealSheafData) (I : ι → X.IdealSheafData)
    (hI : (⨆ r, I r).subscheme.IsZeroDimReduced) {x : X} (hx : x ∈ (⨆ r, (J ⊔ I r)).support) :
    ⨅ r, IsLocalRing.zariskiTangentSubspace (stalkIdeal (J ⊔ I r) x) = ⊥ :=
  iInf_zariskiTangentSubspace_stalkIdeal_eq_bot_of_isZeroDimReduced (fun r ↦ J ⊔ I r)
    (IdealSheafData.isZeroDimReduced_subscheme_sup_iSup J I hI) hx

/-- **Pulled-back cotangent generation on `J.subscheme`** from `IsZeroDimReduced (⨆ r, I r)`. -/
theorem iSup_stalkIdeal_comap_subschemeι_eq_maximalIdeal_of_isZeroDimReduced {ι : Type*}
    (J : X.IdealSheafData) (I : ι → X.IdealSheafData)
    (hI : (⨆ r, I r).subscheme.IsZeroDimReduced)
    {z : J.subscheme} (hz : z ∈ (⨆ r, (I r).comap J.subschemeι).support) :
    ⨆ r, stalkIdeal ((I r).comap J.subschemeι) z =
      IsLocalRing.maximalIdeal (J.subscheme.presheaf.stalk z) :=
  iSup_stalkIdeal_eq_maximalIdeal_of_isZeroDimReduced (fun r ↦ (I r).comap J.subschemeι)
    (IdealSheafData.isZeroDimReduced_subscheme_iSup_comap J I hI) hz

/-- **Pulled-back Zariski tangent transversality on `J.subscheme`** from
`IsZeroDimReduced (⨆ r, I r)`. -/
theorem iInf_zariskiTangentSubspace_stalkIdeal_comap_subschemeι_eq_bot_of_isZeroDimReduced
    {ι : Type*} (J : X.IdealSheafData) (I : ι → X.IdealSheafData)
    (hI : (⨆ r, I r).subscheme.IsZeroDimReduced)
    {z : J.subscheme} (hz : z ∈ (⨆ r, (I r).comap J.subschemeι).support) :
    ⨅ r, IsLocalRing.zariskiTangentSubspace (stalkIdeal ((I r).comap J.subschemeι) z) = ⊥ :=
  iInf_zariskiTangentSubspace_stalkIdeal_eq_bot_of_isZeroDimReduced
    (fun r ↦ (I r).comap J.subschemeι)
    (IdealSheafData.isZeroDimReduced_subscheme_iSup_comap J I hI) hz

end StalkTransversality

/-! ### 4. Explicit positive and sharpness witnesses -/

section Witnesses

/-- Over any field `K`, `Spec (.of K)` is zero-dimensional and reduced. -/
theorem isZeroDimReduced_Spec_field (K : Type u) [Field K] : (Spec (.of K)).IsZeroDimReduced :=
  isZeroDimReduced_Spec_iff.mpr ⟨inferInstance, inferInstance⟩

/-- `Spec (.of ℚ)` is zero-dimensional and reduced. -/
theorem isZeroDimReduced_Spec_rat : (Spec (.of ℚ)).IsZeroDimReduced :=
  isZeroDimReduced_Spec_field ℚ

/-- `Spec (.of (ℚ × ℚ))` is a `[Nontrivial]` two-point scheme. -/
theorem nontrivial_Spec_rat_prod : Nontrivial (Spec (.of (ℚ × ℚ))) := by
  let p₁ : Spec (.of (ℚ × ℚ)) := ⟨RingHom.ker (RingHom.fst ℚ ℚ), RingHom.ker_isPrime _⟩
  let p₂ : Spec (.of (ℚ × ℚ)) := ⟨RingHom.ker (RingHom.snd ℚ ℚ), RingHom.ker_isPrime _⟩
  refine ⟨⟨p₁, p₂, fun h ↦ ?_⟩⟩
  have hmem : ((0 : ℚ), (1 : ℚ)) ∈ p₁.asIdeal := rfl
  rw [congrArg PrimeSpectrum.asIdeal h] at hmem; exact one_ne_zero hmem

/-- `Spec (.of (ℚ × ℚ))` is zero-dimensional and reduced (`[Nontrivial]` witness). -/
theorem isZeroDimReduced_Spec_rat_prod : (Spec (.of (ℚ × ℚ))).IsZeroDimReduced := by
  rw [isZeroDimReduced_Spec_iff]
  change _root_.IsReduced (ℚ × ℚ) ∧ Ring.KrullDimLE 0 (ℚ × ℚ)
  have hmax_ker (p : Ideal (ℚ × ℚ)) (hp : p.IsPrime) (h10 : ((1 : ℚ), (0 : ℚ)) ∈ p) :
      p.IsMaximal := by
    have heq : p = RingHom.ker (RingHom.snd ℚ ℚ) := by
      refine le_antisymm (fun x hx ↦ ?_) fun x (hx : x.2 = 0) ↦ ?_
      · by_contra hb
        have hb' : x.2 ≠ 0 := hb
        have h1 : ((1 : ℚ), (0 : ℚ)) + ((0 : ℚ), x.2⁻¹) * x = 1 :=
          Prod.ext (by simp) (by simp [hb'])
        exact hp.ne_top (p.eq_top_iff_one.mpr (h1 ▸ p.add_mem h10 (p.mul_mem_left _ hx)))
      · exact (Prod.ext (by simp) (by simp [hx]) : x = (x.1, 0) * (1, 0)) ▸ p.mul_mem_left _ h10
    exact heq ▸ RingHom.ker_isMaximal_of_surjective (RingHom.snd ℚ ℚ) fun q ↦ ⟨(0, q), rfl⟩
  refine ⟨inferInstance, .mk₀ fun p hp ↦ ?_⟩
  have hmul : ((1 : ℚ), (0 : ℚ)) * ((0 : ℚ), (1 : ℚ)) ∈ p := by
    rw [Prod.mk_mul_mk, mul_zero, zero_mul]; exact p.zero_mem
  rcases hp.mem_or_mem hmul with h10 | h01
  · exact hmax_ker p hp h10
  · let σ : (ℚ × ℚ) ≃+* (ℚ × ℚ) := RingEquiv.prodComm
    have hp' : (p.map σ.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv σ
    have hmax' := hmax_ker (p.map σ.toRingHom) hp' (Ideal.mem_map_of_mem σ.toRingHom h01)
    have hcomap : (p.map σ.toRingHom).comap σ.toRingHom = p :=
      Ideal.comap_map_of_bijective _ σ.bijective
    exact hcomap ▸ Ideal.comap_isMaximal_of_surjective σ.toRingHom σ.surjective (K := p.map _)

/-- The `i`-th coordinate-axis ideal sheaf `(X_i) · 𝒪_{𝔸²_ℚ}` on `𝔸²_ℚ`. -/
noncomputable abbrev coordAxisIdealSheaf (i : Fin 2) :
    (Spec (.of (MvPolynomial (Fin 2) ℚ))).IdealSheafData :=
  IdealSheafData.ofIdealTop ((Ideal.span {MvPolynomial.X i}).map
    (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv.hom)

/-- The rational origin point `V(X_0, X_1)` of `𝔸²_ℚ = Spec (.of (MvPolynomial (Fin 2) ℚ))`. -/
noncomputable abbrev affinePlaneOriginRat : Spec (.of (MvPolynomial (Fin 2) ℚ)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval (0 : Fin 2 → ℚ))) ⟨⊥, Ideal.isPrime_bot⟩

private lemma ker_Spec_eval_zero_affinePlane_rat :
    (Spec.map (CommRingCat.ofHom (MvPolynomial.eval (0 : Fin 2 → ℚ)))).ker =
      coordAxisIdealSheaf 0 ⊔ coordAxisIdealSheaf 1 := by
  have hker : RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ)) =
      Ideal.span {MvPolynomial.X (R := ℚ) 0} ⊔ Ideal.span {MvPolynomial.X (R := ℚ) 1} := by
    have himg : MvPolynomial.X '' (Set.univ : Set (Fin 2)) =
        ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) ℚ)) := by
      ext f
      simp only [Set.image_univ, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
        Fin.exists_fin_two]; tauto
    rw [← Ideal.span_insert, ← himg]; ext f
    rw [RingHom.mem_ker, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq,
      MvPolynomial.mem_ideal_span_X_image]
    simp only [MvPolynomial.mem_support_iff, Set.mem_univ, true_and, Fin.exists_fin_two]
    refine ⟨fun hf0 m hm ↦ ?_, fun h ↦ ?_⟩
    · by_contra! hm0
      exact hm ((Finsupp.ext fun i ↦ by fin_cases i <;> [exact hm0.1; exact hm0.2] : m = 0) ▸ hf0)
    · by_contra hf0; rcases h 0 hf0 with h0 | h0 <;> exact h0 rfl
  rw [Scheme.Hom.ker_Spec_map, show (CommRingCat.ofHom (MvPolynomial.eval (0 : Fin 2 → ℚ))).hom =
    MvPolynomial.eval (0 : Fin 2 → ℚ) from rfl, hker, Ideal.map_sup]
  let R₂ := CommRingCat.of (MvPolynomial (Fin 2) ℚ)
  apply (IdealSheafData.equivOfIsAffine (X := Spec R₂)).injective; simp [coordAxisIdealSheaf]

/-- On `𝔸²_ℚ`, `(coordAxisIdealSheaf 0 ⊔ coordAxisIdealSheaf 1).subscheme` is `IsZeroDimReduced`. -/
theorem isZeroDimReduced_subscheme_coordAxes_affinePlane_rat :
    (coordAxisIdealSheaf 0 ⊔ coordAxisIdealSheaf 1).subscheme.IsZeroDimReduced := by
  let ε₀ : CommRingCat.of (MvPolynomial (Fin 2) ℚ) ⟶ CommRingCat.of ℚ :=
    CommRingCat.ofHom (MvPolynomial.eval 0)
  have : IsClosedImmersion (Spec.map ε₀) :=
    IsClosedImmersion.spec_of_surjective ε₀ fun q ↦ ⟨MvPolynomial.C q, MvPolynomial.eval_C q⟩
  rw [← ker_Spec_eval_zero_affinePlane_rat]
  exact isZeroDimReduced_Spec_rat.of_iso (asIso (Spec.map ε₀).toImage)

/-- At `affinePlaneOriginRat`, the Zariski tangent subspaces of the coordinate axes meet in `⊥`. -/
theorem zariskiTangentSubspace_coordAxes_inf_eq_bot_affinePlane_rat :
    IsLocalRing.zariskiTangentSubspace (stalkIdeal (coordAxisIdealSheaf 0) affinePlaneOriginRat) ⊓
      IsLocalRing.zariskiTangentSubspace (stalkIdeal (coordAxisIdealSheaf 1) affinePlaneOriginRat) =
        ⊥ := by
  let ε₀ : CommRingCat.of (MvPolynomial (Fin 2) ℚ) ⟶ CommRingCat.of ℚ :=
    CommRingCat.ofHom (MvPolynomial.eval 0)
  have : IsClosedImmersion (Spec.map ε₀) :=
    IsClosedImmersion.spec_of_surjective ε₀ fun q ↦ ⟨MvPolynomial.C q, MvPolynomial.eval_C q⟩
  have hsup : (⨆ i : Fin 2, coordAxisIdealSheaf i) =
      coordAxisIdealSheaf 0 ⊔ coordAxisIdealSheaf 1 :=
    le_antisymm (iSup_le fun i ↦ by fin_cases i <;> [exact le_sup_left; exact le_sup_right])
      (sup_le (le_iSup coordAxisIdealSheaf 0) (le_iSup coordAxisIdealSheaf 1))
  have hmem : affinePlaneOriginRat ∈ (⨆ i : Fin 2, coordAxisIdealSheaf i).support := by
    rw [hsup, ← ker_Spec_eval_zero_affinePlane_rat, ← SetLike.mem_coe, Scheme.Hom.support_ker]
    exact subset_closure ⟨⟨⊥, Ideal.isPrime_bot⟩, rfl⟩
  rw [← iInf_zariskiTangentSubspace_stalkIdeal_eq_bot_of_isZeroDimReduced coordAxisIdealSheaf
    (hsup.symm ▸ isZeroDimReduced_subscheme_coordAxes_affinePlane_rat) hmem]
  exact le_antisymm (le_iInf fun i ↦ by fin_cases i <;> [exact inf_le_left; exact inf_le_right])
    (le_inf (iInf_le _ 0) (iInf_le _ 1))

private lemma isMaximal_span_X_rat : (Ideal.span {(Polynomial.X : ℚ[X])}).IsMaximal := by
  have hker : RingHom.ker (Polynomial.evalRingHom (0 : ℚ)) = Ideal.span {Polynomial.X} := by
    ext p
    rw [RingHom.mem_ker, Polynomial.coe_evalRingHom, Ideal.mem_span_singleton,
      ← sub_zero Polynomial.X, ← map_zero Polynomial.C, Polynomial.dvd_iff_isRoot]; rfl
  exact hker ▸ RingHom.ker_isMaximal_of_surjective (Polynomial.evalRingHom 0)
    fun q ↦ ⟨Polynomial.C q, Polynomial.eval_C⟩

/-- `Spec (.of (ℚ[X] ⧸ Ideal.span {X ^ 2}))` has topological Krull dimension at most `0`. -/
theorem topologicalKrullDim_Spec_dualNumber_rat_le_zero :
    topologicalKrullDim (Spec (.of (ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X]) ^ 2}))) ≤ 0 := by
  have hdim : Ring.KrullDimLE 0 (ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X]) ^ 2}) := by
    rw [Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal]
    intro J hJ
    have hX : (Polynomial.X : ℚ[X]) ∈ J :=
      hJ.1.1.mem_of_pow_mem 2 (hJ.1.2 (Ideal.subset_span rfl))
    exact (isMaximal_span_X_rat.eq_of_le hJ.1.1.ne_top
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hX))) ▸ isMaximal_span_X_rat
  change topologicalKrullDim (PrimeSpectrum (ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X]) ^ 2})) ≤ 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ← Nat.cast_zero, ← Ring.krullDimLE_iff]
  exact hdim

/-- **Sharpness of reducedness**: `Spec (.of (ℚ[X] ⧸ Ideal.span {X ^ 2}))` fails `IsZeroDimReduced`.
-/
theorem not_isZeroDimReduced_Spec_dualNumber_rat :
    ¬ (Spec (.of (ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X]) ^ 2}))).IsZeroDimReduced := by
  rw [isZeroDimReduced_Spec_iff, not_and_or]
  refine Or.inl fun hred ↦ ?_
  let I₂ := Ideal.span {(Polynomial.X : ℚ[X]) ^ 2}
  have hpow : (Ideal.Quotient.mk I₂ Polynomial.X) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl
  have hdvd : (Polynomial.X : ℚ[X]) ^ 2 ∣ Polynomial.X :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (eq_zero_of_pow_eq_zero hpow))
  have hdeg := Polynomial.natDegree_le_of_dvd hdvd Polynomial.X_ne_zero
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X] at hdeg; omega

/-- **Sharpness of zero-dimensionality**: `Spec (.of ℚ[X])` fails `IsZeroDimReduced`. -/
theorem not_isZeroDimReduced_Spec_polynomial_rat : ¬ (Spec (.of ℚ[X])).IsZeroDimReduced := by
  rw [isZeroDimReduced_Spec_iff]
  rintro ⟨-, hdim⟩
  have heq : (⊥ : Ideal ℚ[X]) = Ideal.span {Polynomial.X} :=
    Ideal.isPrime_bot.isMaximal'.eq_of_le isMaximal_span_X_rat.ne_top bot_le
  exact Polynomial.X_ne_zero (Ideal.mem_bot.mp (heq.symm ▸ Ideal.subset_span rfl))

end Witnesses

end AlgebraicGeometry.Scheme
