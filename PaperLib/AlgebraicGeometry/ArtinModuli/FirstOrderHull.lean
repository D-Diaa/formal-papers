module

public import PaperLib.AlgebraicGeometry.Stack.CohenRing
public import PaperLib.AlgebraicGeometry.ArtinModuli.PowerSeriesHull
public import PaperLib.AlgebraicGeometry.ArtinModuli.SmallExtension

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.KrullDimension.Basic

/-!
# First-Order Universal Deformation and Power-Series Artinian Quotients

This module builds the commutative-algebraic and first-order deformation-theoretic foundation for
Schlessinger's minimal-ideal hull construction over a finite field `k`:

1. Artinian local quotients `quotArtin C d I` of `S = MvPowerSeries (Fin d) C.ring` (where `C` is
   an unramified Cohen ring of `k`) and their canonical quotient morphisms `quotArtinHom`;
2. Formal smoothness (`lift_cohenPow_along_surjective`) and the small-extension dichotomy
   (`surjective_or_ker_eq_of_smallExtension`);
3. The first-order base ring `firstOrderArtin C d = S ⧸ (C p, (X_1, …, X_d)^2)`, multi-variable
   dual numbers `vecDualArtin k r = k ⊕ k^r`, and the universal first-order deformation
   `exists_firstOrder_universal_deform` for any functor
   `F : ArtinLocalAlg.{0, u} ℤ k ⥤ Type (u + 1)`
   satisfying Schlessinger's conditions `(H0), (H2), (H3)`.

## Main declarations

- Power-series Artinian quotients: `intAlgHomOfRingHom`, `exists_maximalIdeal_pow_eq_bot_artin`,
  `cohenPowAug`, `cohenPowAug_surjective`, `ker_cohenPowAug`,
  `isLocalRing_quotient_of_le_maximalIdeal`, `isArtinianRing_quotient_of_pow_le`, `quotArtin`,
  `maximalIdeal_quotArtin`, `quotArtinHom`, `quotArtinHom_surjective`, `quotArtinHom_comp`,
  `quotArtinHom_refl`.
- Lifting and small-extension dichotomy: `lift_cohenPow_along_surjective`,
  `surjective_or_ker_eq_of_smallExtension`.
- First-order base and universal deformation: `firstOrderIdeal`, `firstOrderArtin`, `vecDualArtin`,
  `vecDualLinearRingHom`, `vecDualLinearHom`, `exists_vecDual_universal_deform`,
  `exists_firstOrder_universal_deform`.
-/

open CategoryTheory IsLocalRing DualNumber TrivSqZeroExt
open scoped DualNumber

namespace TauCeti.AlgebraicGeometry

open TauCeti.Deformation
open TauCeti.Deformation.ArtinLocalAlg

@[expose] public section

universe u

/-! ### 1. Artinian Quotients of `MvPowerSeries (Fin d) C.ring` -/

section PowerSeriesQuotients

/-- Lift any ring homomorphism `f : A →+* B` between `ℤ`-algebras to a `ℤ`-algebra homomorphism
without depending on definitional equality of the `Algebra ℤ` instances. -/
def intAlgHomOfRingHom {A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (f : A →+* B) : A →ₐ[ℤ] B :=
  { toFun := f
    map_one' := f.map_one
    map_mul' := f.map_mul
    map_zero' := f.map_zero
    map_add' := f.map_add
    commutes' := fun n ↦ by
      change f (algebraMap ℤ A n) = algebraMap ℤ B n
      rw [eq_intCast, eq_intCast, map_intCast] }

/-- Evaluation of `intAlgHomOfRingHom f` agrees with `f`. -/
@[simp, grind =]
lemma intAlgHomOfRingHom_apply {A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B]
    (f : A →+* B) (a : A) : intAlgHomOfRingHom f a = f a := rfl

/-- The maximal ideal of an Artinian local `ℤ`-algebra over a field `k` is nilpotent. -/
lemma exists_maximalIdeal_pow_eq_bot_artin {k : Type u} [Field k] (A : ArtinLocalAlg.{0, u} ℤ k) :
    ∃ N : ℕ, IsLocalRing.maximalIdeal A.obj.left ^ N = ⊥ := by
  have hnil : IsNilpotent (IsLocalRing.maximalIdeal A.obj.left) := by
    have hjac : Ring.jacobson A.obj.left = IsLocalRing.maximalIdeal A.obj.left := by
      rw [← Ideal.jacobson_bot,
        IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A.obj.left) bot_ne_top]
    rw [← hjac]
    exact IsArtinianRing.isNilpotent_jacobson A.obj.left
  exact hnil

variable {k : Type u} [Field k] (C : PaperLib.UnramifiedCohenRing.{u, u} k) (d : ℕ)

/-- Canonical augmentation `MvPowerSeries (Fin d) C.ring →+* k` taking constant coefficient and
reducing modulo the maximal ideal of `C.ring`. -/
noncomputable def cohenPowAug : MvPowerSeries (Fin d) C.ring →+* k :=
  C.residueMap.comp MvPowerSeries.constantCoeff

/-- Evaluation of the canonical augmentation `cohenPowAug C d` on a power series `f`. -/
@[simp, grind =]
lemma cohenPowAug_apply (f : MvPowerSeries (Fin d) C.ring) :
    cohenPowAug C d f = C.residueMap (MvPowerSeries.constantCoeff f) := rfl

/-- The canonical augmentation `cohenPowAug C d : MvPowerSeries (Fin d) C.ring →+* k` is
surjective. -/
lemma cohenPowAug_surjective : Function.Surjective (cohenPowAug C d) := fun c ↦ by
  obtain ⟨r, hr⟩ := C.residueMap_surjective c
  exact ⟨MvPowerSeries.C r, by simp [cohenPowAug, hr]⟩

/-- The kernel of `cohenPowAug C d` equals the maximal ideal of
`MvPowerSeries (Fin d) C.ring`. -/
lemma ker_cohenPowAug :
    RingHom.ker (cohenPowAug C d) = IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) := by
  ext f
  rw [RingHom.mem_ker, cohenPowAug_apply, maximalIdeal_mvPowerSeries_eq_comap_constantCoeff,
    Ideal.mem_comap, ← C.ker_residueMap, RingHom.mem_ker]

/-- The image of the maximal ideal of a local ring `S` in `S ⧸ I` is maximal whenever
`I ≤ IsLocalRing.maximalIdeal S`. -/
lemma isMaximal_map_maximalIdeal_quotient {S : Type*} [CommRing S] [IsLocalRing S]
    {I : Ideal S} (hI_le : I ≤ IsLocalRing.maximalIdeal S) :
    ((IsLocalRing.maximalIdeal S).map (Ideal.Quotient.mk I)).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
    obtain ⟨x, hx, hx1⟩ := h1
    have hdiff : 1 - x ∈ I := Ideal.Quotient.eq.mp hx1.symm
    have h1m : (1 : S) ∈ IsLocalRing.maximalIdeal S := by
      have hrew : (1 : S) = x + (1 - x) := by ring
      rw [hrew]; exact add_mem hx (hI_le hdiff)
    exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1m isUnit_one)
  · intro J x _ hx hxJ
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hs : s ∉ IsLocalRing.maximalIdeal S := fun hsm ↦
      hx (Ideal.mem_map_of_mem _ hsm)
    have hunit : IsUnit s := by rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hs
    exact Ideal.eq_top_of_isUnit_mem J hxJ (hunit.map (Ideal.Quotient.mk I)) ▸ trivial

/-- Any quotient `S ⧸ I` of a local ring `S` by `I ≤ 𝔪` is a local ring. -/
lemma isLocalRing_quotient_of_le_maximalIdeal {S : Type*} [CommRing S] [IsLocalRing S]
    {I : Ideal S} (hI_le : I ≤ IsLocalRing.maximalIdeal S) : IsLocalRing (S ⧸ I) := by
  have hI_ne : I ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal S).ne_top hI_le
  have _ : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

/-- Any quotient `S ⧸ I` of a Noetherian local ring `S` by `I ≤ 𝔪` containing a power `𝔪 ^ N` is
an Artinian ring. -/
lemma isArtinianRing_quotient_of_pow_le {S : Type*} [CommRing S] [IsNoetherianRing S]
    [IsLocalRing S] {I : Ideal S} (hI_le : I ≤ IsLocalRing.maximalIdeal S)
    (hI_pow : ∃ N : ℕ, IsLocalRing.maximalIdeal S ^ N ≤ I) : IsArtinianRing (S ⧸ I) := by
  have _ : IsLocalRing (S ⧸ I) := isLocalRing_quotient_of_le_maximalIdeal hI_le
  obtain ⟨N, hN⟩ := hI_pow
  have hmax_map : IsLocalRing.maximalIdeal (S ⧸ I) =
      (IsLocalRing.maximalIdeal S).map (Ideal.Quotient.mk I) :=
    (IsLocalRing.eq_maximalIdeal (isMaximal_map_maximalIdeal_quotient hI_le)).symm
  have hkd : Ring.KrullDimLE 0 (S ⧸ I) := Ring.krullDimLE_zero_iff.mpr fun P hP ↦ by
    have hpow_le : IsLocalRing.maximalIdeal (S ⧸ I) ^ N ≤ P := by
      rw [hmax_map, ← Ideal.map_pow]
      refine Ideal.map_le_iff_le_comap.mpr (hN.trans ?_)
      intro x hx
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact P.zero_mem
    have hle : IsLocalRing.maximalIdeal (S ⧸ I) ≤ P := hP.le_of_pow_le hpow_le
    have hEq : P = IsLocalRing.maximalIdeal (S ⧸ I) :=
      le_antisymm (IsLocalRing.le_maximalIdeal hP.ne_top) hle
    rw [hEq]
    exact IsLocalRing.maximalIdeal.isMaximal _
  exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero

/-- The Artinian local `ℤ`-algebra `MvPowerSeries (Fin d) C.ring ⧸ I` with residue field `k` for
an ideal `I ≤ 𝔪` containing a power of `𝔪`. -/
noncomputable def quotArtin (I : Ideal (MvPowerSeries (Fin d) C.ring))
    (hI_le : I ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring))
    (hI_pow : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ N ≤ I) :
    ArtinLocalAlg.{0, u} ℤ k :=
  @ArtinLocalAlg.mk' ℤ _ k _ _ (MvPowerSeries (Fin d) C.ring ⧸ I) _ _
    (isArtinianRing_quotient_of_pow_le hI_le hI_pow)
    (isLocalRing_quotient_of_le_maximalIdeal hI_le)
    (intAlgHomOfRingHom (Ideal.Quotient.lift I (cohenPowAug C d) fun x hx ↦ by
      rw [← RingHom.mem_ker, ker_cohenPowAug]; exact hI_le hx))
    (fun c ↦ by obtain ⟨s, hs⟩ := cohenPowAug_surjective C d c; exact ⟨Ideal.Quotient.mk I s, hs⟩)

/-- Explicit formula for the augmentation homomorphism of `quotArtin C d I hI_le hI_pow`. -/
lemma quotArtin_augmentation_eq (I : Ideal (MvPowerSeries (Fin d) C.ring))
    (hI_le : I ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring))
    (hI_pow : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ N ≤ I) :
    (quotArtin C d I hI_le hI_pow).augmentation =
      intAlgHomOfRingHom (Ideal.Quotient.lift I (cohenPowAug C d) fun x hx ↦ by
        rw [← RingHom.mem_ker, ker_cohenPowAug]; exact hI_le hx) :=
  @ArtinLocalAlg.augmentation_mk' ℤ _ k _ _ (MvPowerSeries (Fin d) C.ring ⧸ I) _ _
    (isArtinianRing_quotient_of_pow_le hI_le hI_pow)
    (isLocalRing_quotient_of_le_maximalIdeal hI_le) _ _

/-- The augmentation of `quotArtin C d I hI_le hI_pow` sends `Ideal.Quotient.mk I s` to
`cohenPowAug C d s`. -/
@[simp, grind =]
lemma quotArtin_augmentation_mk (I : Ideal (MvPowerSeries (Fin d) C.ring))
    (hI_le : I ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring))
    (hI_pow : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ N ≤ I)
    (s : MvPowerSeries (Fin d) C.ring) :
    (quotArtin C d I hI_le hI_pow).augmentation
      ((Ideal.Quotient.mk I s : MvPowerSeries (Fin d) C.ring ⧸ I)) =
      cohenPowAug C d s := by
  rw [quotArtin_augmentation_eq]
  rfl

/-- The maximal ideal of `quotArtin C d I hI_le hI_pow` is the image of the maximal ideal of
`MvPowerSeries (Fin d) C.ring`. -/
lemma maximalIdeal_quotArtin (I : Ideal (MvPowerSeries (Fin d) C.ring))
    (hI_le : I ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring))
    (hI_pow : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ N ≤ I) :
    IsLocalRing.maximalIdeal (quotArtin C d I hI_le hI_pow).obj.left =
      (IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring)).map (Ideal.Quotient.mk I) := by
  let _ : IsLocalRing (MvPowerSeries (Fin d) C.ring ⧸ I) :=
    isLocalRing_quotient_of_le_maximalIdeal hI_le
  exact (IsLocalRing.eq_maximalIdeal (isMaximal_map_maximalIdeal_quotient hI_le)).symm

/-- Canonical quotient morphism `quotArtin C d I₁ ⟶ quotArtin C d I₂` for `I₁ ≤ I₂`. -/
noncomputable def quotArtinHom {I₁ I₂ : Ideal (MvPowerSeries (Fin d) C.ring)}
    {h₁ : I₁ ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring)}
    {hp₁ : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ N ≤ I₁}
    {h₂ : I₂ ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring)}
    {hp₂ : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ N ≤ I₂}
    (hle : I₁ ≤ I₂) :
    quotArtin C d I₁ h₁ hp₁ ⟶ quotArtin C d I₂ h₂ hp₂ :=
  ArtinLocalAlg.homMk' (intAlgHomOfRingHom (Ideal.Quotient.factor hle)) <| by
    ext x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (quotArtin C d I₂ h₂ hp₂).augmentation
      (Ideal.Quotient.mk I₂ s : MvPowerSeries (Fin d) C.ring ⧸ I₂) =
      (quotArtin C d I₁ h₁ hp₁).augmentation
      (Ideal.Quotient.mk I₁ s : MvPowerSeries (Fin d) C.ring ⧸ I₁)
    rw [quotArtin_augmentation_mk, quotArtin_augmentation_mk]

/-- The canonical quotient morphism `quotArtinHom C d hle` sends `Ideal.Quotient.mk I₁ s` to
`Ideal.Quotient.mk I₂ s`. -/
@[simp, grind =]
lemma quotArtinHom_apply_mk {I₁ I₂ : Ideal (MvPowerSeries (Fin d) C.ring)}
    {h₁ : I₁ ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring)}
    {hp₁ : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ N ≤ I₁}
    {h₂ : I₂ ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring)}
    {hp₂ : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ N ≤ I₂}
    (hle : I₁ ≤ I₂) (s : MvPowerSeries (Fin d) C.ring) :
    (quotArtinHom C d (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₂) (hp₂ := hp₂) hle).hom.left.hom
      ((Ideal.Quotient.mk I₁ s : MvPowerSeries (Fin d) C.ring ⧸ I₁)) =
      (Ideal.Quotient.mk I₂ s : MvPowerSeries (Fin d) C.ring ⧸ I₂) := by
  rw [quotArtinHom, ArtinLocalAlg.homMk'_hom_left_hom]
  rfl

/-- The canonical quotient morphism `quotArtinHom C d hle` is surjective on underlying rings. -/
lemma quotArtinHom_surjective {I₁ I₂ : Ideal (MvPowerSeries (Fin d) C.ring)}
    {h₁ : I₁ ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring)}
    {hp₁ : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ N ≤ I₁}
    {h₂ : I₂ ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring)}
    {hp₂ : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ N ≤ I₂}
    (hle : I₁ ≤ I₂) :
    Function.Surjective
      (quotArtinHom C d (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₂) (hp₂ := hp₂) hle).hom.left.hom :=
  fun y ↦ by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := I₂) y
    exact ⟨Ideal.Quotient.mk I₁ s, quotArtinHom_apply_mk C d hle s⟩

/-- Composition of canonical quotient morphisms `quotArtinHom C d` respects ideal inclusions. -/
lemma quotArtinHom_comp {I₁ I₂ I₃ : Ideal (MvPowerSeries (Fin d) C.ring)}
    {h₁ : I₁ ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring)}
    {hp₁ : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ N ≤ I₁}
    {h₂ : I₂ ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring)}
    {hp₂ : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ N ≤ I₂}
    {h₃ : I₃ ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring)}
    {hp₃ : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ N ≤ I₃}
    (h₁₂ : I₁ ≤ I₂) (h₂₃ : I₂ ≤ I₃) :
    quotArtinHom C d (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₂) (hp₂ := hp₂) h₁₂ ≫
      quotArtinHom C d (h₁ := h₂) (hp₁ := hp₂) (h₂ := h₃) (hp₂ := hp₃) h₂₃ =
    quotArtinHom C d (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₃) (hp₂ := hp₃) (h₁₂.trans h₂₃) := by
  apply ArtinLocalAlg.hom_ext
  ext x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := I₁) x
  change (quotArtinHom C d (h₁ := h₂) (hp₁ := hp₂) (h₂ := h₃) (hp₂ := hp₃) h₂₃).hom.left.hom
      ((quotArtinHom C d (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₂) (hp₂ := hp₂) h₁₂).hom.left.hom
        (Ideal.Quotient.mk I₁ s)) =
    (quotArtinHom C d (h₁ := h₁) (hp₁ := hp₁) (h₂ := h₃) (hp₂ := hp₃)
      (h₁₂.trans h₂₃)).hom.left.hom (Ideal.Quotient.mk I₁ s)
  rw [quotArtinHom_apply_mk, quotArtinHom_apply_mk, quotArtinHom_apply_mk]

/-- The canonical quotient morphism `quotArtinHom C d le_rfl` is the identity morphism. -/
lemma quotArtinHom_refl {I : Ideal (MvPowerSeries (Fin d) C.ring)}
    {h : I ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring)}
    {hp : ∃ N : ℕ, IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ N ≤ I} :
    quotArtinHom C d (h₁ := h) (hp₁ := hp) (h₂ := h) (hp₂ := hp) le_rfl = 𝟙 _ := by
  apply ArtinLocalAlg.hom_ext
  ext x
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
  change (quotArtinHom C d (h₁ := h) (hp₁ := hp) (h₂ := h) (hp₂ := hp) le_rfl).hom.left.hom
      (Ideal.Quotient.mk I s) = Ideal.Quotient.mk I s
  rw [quotArtinHom_apply_mk]

/-- **Formal smoothness of `MvPowerSeries (Fin d) C.ring` over `ArtinLocalAlg.{0, u} ℤ k`**:
every augmented ring homomorphism `φ : S →+* A` lifts along any surjection `π : A' ⟶ A` in
`ArtinLocalAlg.{0, u} ℤ k` to an augmented ring homomorphism `ψ : S →+* A'`. -/
theorem lift_cohenPow_along_surjective [Finite k] {A' A : ArtinLocalAlg.{0, u} ℤ k} (π : A' ⟶ A)
    (hπ : Function.Surjective π.hom.left.hom)
    (φ : MvPowerSeries (Fin d) C.ring →+* A.obj.left)
    (hφ : A.augmentation.toRingHom.comp φ = cohenPowAug C d) :
    ∃ ψ : MvPowerSeries (Fin d) C.ring →+* A'.obj.left,
      π.hom.left.hom.toRingHom.comp ψ = φ ∧
        A'.augmentation.toRingHom.comp ψ = cohenPowAug C d := by
  classical
  have hC' := C.existsUnique_hom_artinLocalAlg A'
  have hC := C.existsUnique_hom_artinLocalAlg A
  let φ₀' : C.ring →+* A'.obj.left := hC'.choose
  have hφ₀'_aug : A'.augmentation.toRingHom.comp φ₀' = C.residueMap := hC'.choose_spec.1
  have hπ_φ₀' : π.hom.left.hom.toRingHom.comp φ₀' = φ.comp MvPowerSeries.C := by
    have h1 : A.augmentation.toRingHom.comp (π.hom.left.hom.toRingHom.comp φ₀') = C.residueMap := by
      ext r
      change A.augmentation (π.hom.left.hom (φ₀' r)) = C.residueMap r
      rw [ArtinLocalAlg.augmentation_hom_apply]
      exact RingHom.congr_fun hφ₀'_aug r
    have h2 : A.augmentation.toRingHom.comp (φ.comp MvPowerSeries.C) = C.residueMap := by
      ext r
      have := RingHom.congr_fun hφ (MvPowerSeries.C r)
      simpa [cohenPowAug] using this
    exact (hC.choose_spec.2 _ h1).trans (hC.choose_spec.2 _ h2).symm
  have hX : ∀ i : Fin d, ∃ a : A'.obj.left, π.hom.left.hom a = φ (MvPowerSeries.X i) := fun i ↦
    hπ (φ (MvPowerSeries.X i))
  choose a ha using hX
  have ha_mem : ∀ i : Fin d, a i ∈ IsLocalRing.maximalIdeal A'.obj.left := fun i ↦ by
    rw [← ArtinLocalAlg.ker_augmentation A', RingHom.mem_ker,
      ← ArtinLocalAlg.augmentation_hom_apply π (a i), ha i]
    have := RingHom.congr_fun hφ (MvPowerSeries.X i)
    simpa [cohenPowAug] using this
  obtain ⟨N', hN'⟩ := exists_maximalIdeal_pow_eq_bot_artin A'
  let _ : Algebra C.ring A'.obj.left := φ₀'.toAlgebra
  let ψAlg : MvPowerSeries (Fin d) C.ring →ₐ[C.ring] A'.obj.left :=
    mvPowerSeriesEvalOfNilpotent (Λ := C.ring) hN' a ha_mem
  let ψ : MvPowerSeries (Fin d) C.ring →+* A'.obj.left := ψAlg.toRingHom
  have hπψ : π.hom.left.hom.toRingHom.comp ψ = φ := by
    obtain ⟨N, hN⟩ := exists_maximalIdeal_pow_eq_bot_artin A
    have hφX_mem : ∀ i : Fin d, φ (MvPowerSeries.X i) ∈ IsLocalRing.maximalIdeal A.obj.left :=
      fun i ↦ by
        rw [← ArtinLocalAlg.ker_augmentation A, RingHom.mem_ker]
        have := RingHom.congr_fun hφ (MvPowerSeries.X i)
        simpa [cohenPowAug] using this
    let _ : Algebra C.ring A.obj.left := (φ.comp MvPowerSeries.C).toAlgebra
    let φAlg : MvPowerSeries (Fin d) C.ring →ₐ[C.ring] A.obj.left :=
      { φ with commutes' := fun _ ↦ rfl }
    let πψAlg : MvPowerSeries (Fin d) C.ring →ₐ[C.ring] A.obj.left :=
      { π.hom.left.hom.toRingHom.comp ψ with
        commutes' := fun r ↦ by
          change π.hom.left.hom (ψAlg (MvPowerSeries.C r)) = φ (MvPowerSeries.C r)
          rw [show MvPowerSeries.C r = algebraMap C.ring (MvPowerSeries (Fin d) C.ring) r from rfl,
            ψAlg.commutes]
          exact RingHom.congr_fun hπ_φ₀' r }
    have h1 : πψAlg = mvPowerSeriesEvalOfNilpotent (Λ := C.ring) hN
        (fun i ↦ φ (MvPowerSeries.X i)) hφX_mem :=
      mvPowerSeriesEvalOfNilpotent_unique (Λ := C.ring) hN
        (fun i ↦ φ (MvPowerSeries.X i)) hφX_mem πψAlg fun i ↦ by
          change π.hom.left.hom (ψAlg (MvPowerSeries.X i)) = φ (MvPowerSeries.X i)
          rw [mvPowerSeriesEvalOfNilpotent_X, ha i]
    have h2 : φAlg = mvPowerSeriesEvalOfNilpotent (Λ := C.ring) hN
        (fun i ↦ φ (MvPowerSeries.X i)) hφX_mem :=
      mvPowerSeriesEvalOfNilpotent_unique (Λ := C.ring) hN
        (fun i ↦ φ (MvPowerSeries.X i)) hφX_mem φAlg fun _ ↦ rfl
    exact congrArg AlgHom.toRingHom (h1.trans h2.symm)
  have hψ_aug : A'.augmentation.toRingHom.comp ψ = cohenPowAug C d := by
    ext s
    change A'.augmentation (ψ s) = cohenPowAug C d s
    rw [← ArtinLocalAlg.augmentation_hom_apply π (ψ s)]
    have h1 := RingHom.congr_fun hπψ s
    change π.hom.left.hom (ψ s) = φ s at h1
    rw [h1]
    exact RingHom.congr_fun hφ s
  exact ⟨ψ, hπψ, hψ_aug⟩

/-- **Small-extension dichotomy**: if `p : P ⟶ A` is a small extension and `ψ : S →+* P` is an
augmented ring homomorphism whose composition `p ∘ ψ` is surjective, then either `ψ` is surjective
or `ker ψ = ker (p ∘ ψ)` (in which case `ψ` induces a section of `p`). -/
theorem surjective_or_ker_eq_of_smallExtension {P A : ArtinLocalAlg.{0, u} ℤ k}
    (p : P ⟶ A) (hp : IsSmallExtension p)
    (ψ : MvPowerSeries (Fin d) C.ring →+* P.obj.left)
    (hψ_aug : P.augmentation.toRingHom.comp ψ = cohenPowAug C d)
    (hpψ_surj : Function.Surjective (p.hom.left.hom.toRingHom.comp ψ)) :
    Function.Surjective ψ ∨ RingHom.ker ψ = RingHom.ker (p.hom.left.hom.toRingHom.comp ψ) := by
  classical
  by_cases hsurj : Function.Surjective ψ
  · exact Or.inl hsurj
  · right
    apply le_antisymm
    · intro s hs
      rw [RingHom.mem_ker] at hs ⊢
      change p.hom.left.hom (ψ s) = 0
      rw [hs, map_zero]
    · intro s hs
      rw [RingHom.mem_ker] at hs ⊢
      by_contra hne
      apply hsurj
      have hmem_ker : ψ s ∈ RingHom.ker p.hom.left.hom := hs
      have hker_mul : IsLocalRing.maximalIdeal P.obj.left * RingHom.ker p.hom.left.hom = ⊥ :=
        hp.maximalIdeal_mul_ker
      let Iker : Ideal P.obj.left := RingHom.ker p.hom.left.hom
      let _ : Module k Iker := moduleResidueOfMaximalIdealMulEqBot Iker hker_mul
      have hsimp : IsSimpleModule P.obj.left Iker := hp.isSimpleModule_ker
      have hsub_ne_bot : (Submodule.span P.obj.left {(⟨ψ s, hmem_ker⟩ : Iker)}) ≠ ⊥ := by
        intro hbot
        have hmem : (⟨ψ s, hmem_ker⟩ : Iker) ∈ (⊥ : Submodule P.obj.left Iker) := by
          rw [← hbot]; exact Submodule.subset_span (Set.mem_singleton _)
        exact hne (congrArg Subtype.val hmem)
      have hspan_top : Submodule.span P.obj.left {(⟨ψ s, hmem_ker⟩ : Iker)} = ⊤ :=
        (hsimp.eq_bot_or_eq_top _).resolve_left hsub_ne_bot
      have hker_in_range : ∀ z ∈ Iker, ∃ r : MvPowerSeries (Fin d) C.ring, ψ r = z := fun z hz ↦ by
        have hmem : (⟨z, hz⟩ : Iker) ∈ Submodule.span P.obj.left {(⟨ψ s, hmem_ker⟩ : Iker)} := by
          rw [hspan_top]; trivial
        rw [Submodule.mem_span_singleton] at hmem
        obtain ⟨a, ha⟩ := hmem
        obtain ⟨t, ht⟩ := cohenPowAug_surjective C d (P.augmentation a)
        refine ⟨t * s, ?_⟩
        rw [map_mul]
        have hdiff : ψ t - a ∈ IsLocalRing.maximalIdeal P.obj.left := by
          rw [← ArtinLocalAlg.ker_augmentation P, RingHom.mem_ker, map_sub]
          have h1 := RingHom.congr_fun hψ_aug t
          change P.augmentation (ψ t) = cohenPowAug C d t at h1
          rw [h1, ht, sub_self]
        have hkill : (ψ t - a) * ψ s = 0 := by
          rw [← Ideal.mem_bot, ← hker_mul]
          exact Ideal.mul_mem_mul hdiff hmem_ker
        have hEq : ψ t * ψ s = a * ψ s := sub_eq_zero.mp (by simpa [sub_mul] using hkill)
        rw [hEq]
        exact congrArg Subtype.val ha
      intro y
      obtain ⟨r₁, hr₁⟩ := hpψ_surj (p.hom.left.hom y)
      have hdiff_ker : y - ψ r₁ ∈ Iker := by
        rw [RingHom.mem_ker, map_sub, sub_eq_zero]
        exact hr₁.symm
      obtain ⟨r₂, hr₂⟩ := hker_in_range (y - ψ r₁) hdiff_ker
      refine ⟨r₁ + r₂, ?_⟩
      rw [map_add, hr₂]
      abel

/-- The first-order base ideal `I₀ = (C p, (X₁, …, X_d)²)` in `MvPowerSeries (Fin d) C.ring`. -/
noncomputable def firstOrderIdeal : Ideal (MvPowerSeries (Fin d) C.ring) :=
  Ideal.span {MvPowerSeries.C (ringChar k : C.ring)} ⊔
    (Ideal.span (Set.range (MvPowerSeries.X (σ := Fin d) (R := C.ring)))) ^ 2

/-- The first-order ideal `firstOrderIdeal C d` is contained in the maximal ideal of
`MvPowerSeries (Fin d) C.ring`. -/
lemma firstOrderIdeal_le_maximalIdeal :
    firstOrderIdeal C d ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) := by
  rw [firstOrderIdeal, ← ker_cohenPowAug C d]
  refine sup_le ?_ ?_
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, cohenPowAug_apply,
      MvPowerSeries.constantCoeff_C, ← RingHom.mem_ker, C.ker_residueMap,
      C.maximalIdeal_ring_eq_span_ringChar]
    exact Ideal.mem_span_singleton_self _
  · rw [pow_two, Ideal.mul_le]
    intro a ha _ _
    have hX_le : Ideal.span (Set.range (MvPowerSeries.X (σ := Fin d) (R := C.ring))) ≤
        RingHom.ker (cohenPowAug C d) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, cohenPowAug_apply, MvPowerSeries.constantCoeff_X,
        map_zero]
    exact Ideal.mul_mem_right _ _ (hX_le ha)

/-- The square of the maximal ideal of `MvPowerSeries (Fin d) C.ring` is contained in
`firstOrderIdeal C d`. -/
lemma maximalIdeal_sq_le_firstOrderIdeal :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) ^ 2 ≤ firstOrderIdeal C d := by
  have hmax_le : IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) C.ring) ≤
      Ideal.span {MvPowerSeries.C (ringChar k : C.ring)} ⊔
        Ideal.span (Set.range (MvPowerSeries.X (σ := Fin d) (R := C.ring))) := by
    intro f hf
    rw [maximalIdeal_mvPowerSeries_eq_comap_constantCoeff, Ideal.mem_comap,
      C.maximalIdeal_ring_eq_span_ringChar, Ideal.mem_span_singleton] at hf
    obtain ⟨r, hr⟩ := hf
    have hc : MvPowerSeries.C (σ := Fin d) (MvPowerSeries.constantCoeff f) ∈
        Ideal.span {MvPowerSeries.C (σ := Fin d) (ringChar k : C.ring)} := by
      rw [hr, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    have hrem : f - MvPowerSeries.C (σ := Fin d) (MvPowerSeries.constantCoeff f) ∈
        Ideal.span (Set.range (MvPowerSeries.X (σ := Fin d) (R := C.ring))) := by
      have hmem := mem_pow_span_range_X_of_coeff_eq_zero
        (f := f - MvPowerSeries.C (σ := Fin d) (MvPowerSeries.constantCoeff f)) (N := 1)
        fun (e : Fin d →₀ ℕ) he ↦ by
          have hdeg0 : ∑ j : Fin d, e j = 0 := by
            have h0 : e.degree = 0 := Nat.lt_one_iff.mp he
            simpa [Finsupp.degree_apply, Finsupp.sum_fintype] using h0
          have he0 : e = 0 := by
            ext i
            have hle : e i ≤ ∑ j : Fin d, e j :=
              Finset.single_le_sum (f := fun j : Fin d ↦ e j) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_univ i)
            change e i = 0; omega
          subst he0
          simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      simpa using hmem
    have hsum : f = MvPowerSeries.C (σ := Fin d) (MvPowerSeries.constantCoeff f) +
        (f - MvPowerSeries.C (σ := Fin d) (MvPowerSeries.constantCoeff f)) := by ring
    rw [hsum]
    exact Submodule.add_mem_sup hc hrem
  rw [pow_two, Ideal.mul_le]
  intro a ha b hb
  have ha' := hmax_le ha
  have hb' := hmax_le hb
  rw [Submodule.mem_sup] at ha' hb'
  obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := ha'
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hb'
  have h1 : a₁ * b₁ ∈ firstOrderIdeal C d := Ideal.mem_sup_left (Ideal.mul_mem_right _ _ ha₁)
  have h2 : a₁ * b₂ ∈ firstOrderIdeal C d := Ideal.mem_sup_left (Ideal.mul_mem_right _ _ ha₁)
  have h3 : a₂ * b₁ ∈ firstOrderIdeal C d := Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hb₁)
  have h4 : a₂ * b₂ ∈ firstOrderIdeal C d := Ideal.mem_sup_right (by
    rw [pow_two]; exact Ideal.mul_mem_mul ha₂ hb₂)
  have hrew : (a₁ + a₂) * (b₁ + b₂) = a₁ * b₁ + a₁ * b₂ + a₂ * b₁ + a₂ * b₂ := by ring
  rw [hrew]
  exact add_mem (add_mem (add_mem h1 h2) h3) h4

/-- The first-order base ring `S ⧸ (C p, (X₁, …, X_d)²)` in `ArtinLocalAlg.{0, u} ℤ k`. -/
noncomputable def firstOrderArtin : ArtinLocalAlg.{0, u} ℤ k :=
  quotArtin C d (firstOrderIdeal C d) (firstOrderIdeal_le_maximalIdeal C d)
    ⟨2, maximalIdeal_sq_le_firstOrderIdeal C d⟩

end PowerSeriesQuotients

/-! ### 2. Multi-Variable Dual Numbers and Universal First-Order Deformation -/

section FirstOrderBase

open ArtinLocalAlg

/-- The split square-zero extension `TrivSqZeroExt k (Fin r → k)` over a field `k` is an
Artinian ring. -/
lemma isArtinianRing_vecDual (k : Type u) [Field k] (r : ℕ) :
    IsArtinianRing (TrivSqZeroExt k (Fin r → k)) := by
  have _ : Module.Finite k (TrivSqZeroExt k (Fin r → k)) := by
    let e : TrivSqZeroExt k (Fin r → k) ≃ₗ[k] k × (Fin r → k) :=
      { toFun := fun z ↦ (z.fst, z.snd)
        invFun := fun p ↦ TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
        left_inv := fun z ↦ TrivSqZeroExt.ext (by simp) (by simp)
        right_inv := fun p ↦ Prod.ext (by simp) (by simp)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact Module.Finite.equiv e.symm
  have _ : IsScalarTower k (TrivSqZeroExt k (Fin r → k)) (TrivSqZeroExt k (Fin r → k)) :=
    ⟨fun c x y ↦ TrivSqZeroExt.ext
      (by
        simp only [TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_mul, smul_eq_mul]
        exact mul_assoc _ _ _)
      (by
        ext i
        simp only [TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
          MulOpposite.unop_op]
        ring)⟩
  exact isArtinian_of_tower k isArtinian_of_fg_of_artinian'

/-- The split square-zero extension `TrivSqZeroExt k (Fin r → k)` over a field `k` is a local
ring. -/
lemma isLocalRing_vecDual (k : Type u) [Field k] (r : ℕ) :
    IsLocalRing (TrivSqZeroExt k (Fin r → k)) :=
  IsLocalRing.of_nonunits_add fun {x y} hx hy hsum ↦ by
    have hunit : ∀ z : TrivSqZeroExt k (Fin r → k), IsUnit z ↔ z.fst ≠ 0 := fun z ↦ by
      constructor
      · rintro ⟨u, rfl⟩ h0
        have h1 : ((u : TrivSqZeroExt k (Fin r → k)) * u.inv).fst = 1 := by
          rw [u.val_inv]; rfl
        rw [TrivSqZeroExt.fst_mul, h0, zero_mul] at h1
        exact zero_ne_one h1
      · intro h0
        refine isUnit_iff_exists_inv.mpr ⟨TrivSqZeroExt.inl z.fst⁻¹ -
          TrivSqZeroExt.inr (z.fst⁻¹ ^ 2 • z.snd), ?_⟩
        apply TrivSqZeroExt.ext
        · simp [mul_inv_cancel₀ h0]
        · ext i
          simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, sub_zero, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl,
            TrivSqZeroExt.snd_inr, zero_sub, TrivSqZeroExt.snd_one, Pi.add_apply, Pi.smul_apply,
            Pi.neg_apply, Pi.zero_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
            MulOpposite.unop_op]
          field_simp [h0]
          ring
    rw [mem_nonunits_iff, hunit, not_not] at hx hy
    have hne : (x + y).fst ≠ 0 := (hunit (x + y)).mp hsum
    exact hne (by simp [hx, hy])

/-- The `r`-dimensional split square-zero extension `k ⊕ (Fin r → k)` in
`ArtinLocalAlg.{0, u} ℤ k`. -/
noncomputable def vecDualArtin (k : Type u) [Field k] (r : ℕ) : ArtinLocalAlg.{0, u} ℤ k :=
  @ArtinLocalAlg.mk' ℤ _ k _ _ (TrivSqZeroExt k (Fin r → k)) _ _
    (isArtinianRing_vecDual k r) (isLocalRing_vecDual k r)
    (intAlgHomOfRingHom (TrivSqZeroExt.fstHom ℤ k (Fin r → k)).toRingHom)
    (fun c ↦ ⟨TrivSqZeroExt.inl c, by simp⟩)

/-- Explicit formula for the augmentation homomorphism of `vecDualArtin k r`. -/
lemma vecDualArtin_augmentation_eq (k : Type u) [Field k] (r : ℕ) :
    (vecDualArtin k r).augmentation =
      intAlgHomOfRingHom (TrivSqZeroExt.fstHom ℤ k (Fin r → k)).toRingHom :=
  @ArtinLocalAlg.augmentation_mk' ℤ _ k _ _ (TrivSqZeroExt k (Fin r → k)) _ _
    (isArtinianRing_vecDual k r) (isLocalRing_vecDual k r) _ _

/-- The augmentation of `vecDualArtin k r` projects `z : TrivSqZeroExt k (Fin r → k)` to its
first component `z.fst`. -/
@[simp, grind =]
lemma vecDualArtin_augmentation {k : Type u} [Field k] (r : ℕ)
    (z : TrivSqZeroExt k (Fin r → k)) :
    (vecDualArtin k r).augmentation z = z.fst := by
  rw [vecDualArtin_augmentation_eq]
  rfl

/-- Underlying ring hom of `vecDualLinearHom`. -/
noncomputable def vecDualLinearRingHom {k : Type u} [Field k] {r : ℕ} (c : Fin r → k) :
    TrivSqZeroExt k (Fin r → k) →+* k[ε] :=
  { toFun := fun z ↦ TrivSqZeroExt.inl z.fst +
      TrivSqZeroExt.inr (∑ i : Fin r, c i * z.snd i)
    map_one' := TrivSqZeroExt.ext (by simp) (by simp)
    map_mul' := fun x y ↦ TrivSqZeroExt.ext (by simp) (by
      simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_add, mul_zero,
        Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [add_comm]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring)
    map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
    map_add' := fun x y ↦ TrivSqZeroExt.ext (by simp) (by
      simp [mul_add, Finset.sum_add_distrib]) }

/-- Linear functional `vecDualArtin k r ⟶ dualNumbers ℤ k` sending
`(a, w) ↦ (a, ∑ i, c i * w i)`. -/
noncomputable def vecDualLinearHom {k : Type u} [Field k] {r : ℕ} (c : Fin r → k) :
    vecDualArtin k r ⟶ dualNumbers ℤ k :=
  ArtinLocalAlg.homMk' (intAlgHomOfRingHom (vecDualLinearRingHom c)) <| by
    ext z
    change (dualNumbers ℤ k).augmentation (vecDualLinearRingHom c z) =
      (vecDualArtin k r).augmentation z
    rw [augmentation_dualNumbers, vecDualArtin_augmentation_eq]
    change (TrivSqZeroExt.inl (z : TrivSqZeroExt k (Fin r → k)).fst +
      TrivSqZeroExt.inr (∑ i : Fin r, c i * (z : TrivSqZeroExt k (Fin r → k)).snd i) : k[ε]).fst =
      (z : TrivSqZeroExt k (Fin r → k)).fst
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]

/-- Explicit formula for the underlying `ℤ`-algebra homomorphism of `vecDualLinearHom c`. -/
lemma vecDualLinearHom_hom_eq {k : Type u} [Field k] {r : ℕ} (c : Fin r → k) :
    (vecDualLinearHom c).hom.left.hom = intAlgHomOfRingHom (vecDualLinearRingHom c) :=
  ArtinLocalAlg.homMk'_hom_left_hom _ _

/-- Evaluation of `vecDualLinearHom c` on `z : TrivSqZeroExt k (Fin r → k)`. -/
@[simp, grind =]
lemma vecDualLinearHom_apply {k : Type u} [Field k] {r : ℕ} (c : Fin r → k)
    (z : TrivSqZeroExt k (Fin r → k)) :
    ((vecDualLinearHom c).hom.left.hom z : k[ε]) =
      TrivSqZeroExt.inl z.fst + TrivSqZeroExt.inr (∑ i : Fin r, c i * z.snd i) := by
  rw [vecDualLinearHom_hom_eq]
  rfl

/-- For `r : ℕ`, any family of tangent vectors `v : Fin r → TangentSpace F` is realized by an
element `η ∈ F(vecDualArtin k r)` such that every linear functional `vecDualLinearHom c` maps `η`
to `∑ i, c i • v i`. -/
theorem exists_vecDual_universal_deform {k : Type u} [Field k]
    (F : ArtinLocalAlg.{0, u} ℤ k ⥤ Type (u + 1))
    [HasSchlessingerH0 F] [HasSchlessingerH2 F] :
    ∀ (r : ℕ) (v : Fin r → TangentSpace F),
      ∃ η : F.obj (vecDualArtin k r),
        ∀ c : Fin r → k, F.map (vecDualLinearHom c) η = (∑ i : Fin r, c i • v i).val := by
  intro r
  induction r with
  | zero =>
    intro v
    let fromK : residue ℤ k ⟶ vecDualArtin k 0 :=
      ArtinLocalAlg.homMk'
        (intAlgHomOfRingHom (TrivSqZeroExt.inlHom (R := k) (M := Fin 0 → k))) (by
          ext a
          change (vecDualArtin k 0).augmentation (TrivSqZeroExt.inl a) =
            (residue ℤ k).augmentation a
          rw [augmentation_residue, vecDualArtin_augmentation_eq]
          rfl)
    have hfrom_eq : fromK.hom.left.hom =
        intAlgHomOfRingHom (TrivSqZeroExt.inlHom (R := k) (M := Fin 0 → k)) :=
      ArtinLocalAlg.homMk'_hom_left_hom _ _
    have _ : Unique (F.obj (residue ℤ k)) :=
      (HasSchlessingerH0.nonempty_unique_residue (F := F)).some
    let h0 : F.obj (residue ℤ k) := default
    refine ⟨F.map fromK h0, fun c ↦ ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hcomp : fromK ≫ vecDualLinearHom c = fromResidueDualNumbers ℤ k := by
      apply ArtinLocalAlg.hom_ext
      ext a
      change ((vecDualLinearHom c).hom.left.hom (fromK.hom.left.hom a) : k[ε]) =
        ((fromResidueDualNumbers ℤ k).hom.left.hom a : k[ε])
      rw [fromResidueDualNumbers_hom_left_hom_apply, hfrom_eq]
      change ((vecDualLinearHom c).hom.left.hom
        (TrivSqZeroExt.inl (a : k) : TrivSqZeroExt k (Fin 0 → k)) : k[ε]) = _
      rw [vecDualLinearHom_apply]
      apply TrivSqZeroExt.ext
      · change (a : k) + 0 = (a : k); exact add_zero _
      · change (0 : k) + ∑ i : Fin 0, c i * (0 : k) = 0; simp
    have h1 : F.map (vecDualLinearHom c) (F.map fromK h0) =
        F.map (fromK ≫ vecDualLinearHom c) h0 := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    rw [h1, hcomp]
    have h0eq : h0 = (HasSchlessingerH0.nonempty_unique_residue (F := F)).some.default :=
      Subsingleton.elim _ _
    rw [h0eq]
    rfl
  | succ r ih =>
    intro v
    obtain ⟨ηr, hηr⟩ := ih (fun i ↦ v i.castSucc)
    let P := ArtinLocalAlg.pullback (toResidue (vecDualArtin k r)) (toResidue (dualNumbers ℤ k))
      (toResidue_surjective (dualNumbers ℤ k))
    have hbij := HasSchlessingerH2.bijective_pullback_dualNumbers (F := F) (vecDualArtin k r)
    have _ : Unique (F.obj (residue ℤ k)) :=
      (HasSchlessingerH0.nonempty_unique_residue (F := F)).some
    let pair : { p : F.obj (vecDualArtin k r) × F.obj (dualNumbers ℤ k) //
        F.map (toResidue (vecDualArtin k r)) p.1 = F.map (toResidue (dualNumbers ℤ k)) p.2 } :=
      ⟨(ηr, (v (Fin.last r)).val), Subsingleton.elim _ _⟩
    obtain ⟨ηP, hηP⟩ := hbij.2 pair
    have hηP₁ : F.map (pullbackFst _ _ _) ηP = ηr := congrArg (fun t ↦ t.1.1) hηP
    have hηP₂ : F.map (pullbackSnd _ _ _) ηP = (v (Fin.last r)).val := congrArg (fun t ↦ t.1.2) hηP
    let pL : P.obj.left →+* TrivSqZeroExt k (Fin r → k) :=
      (pullbackFst (toResidue (vecDualArtin k r)) (toResidue (dualNumbers ℤ k))
        (toResidue_surjective (dualNumbers ℤ k))).hom.left.hom.toRingHom
    let pR : P.obj.left →+* k[ε] :=
      (pullbackSnd (toResidue (vecDualArtin k r)) (toResidue (dualNumbers ℤ k))
        (toResidue_surjective (dualNumbers ℤ k))).hom.left.hom.toRingHom
    have hPfst : ∀ z : P.obj.left, (pL z).fst = (pR z).fst := fun z ↦ by
      have h1 : (vecDualArtin k r).augmentation (pL z) = P.augmentation z :=
        ArtinLocalAlg.augmentation_hom_apply (pullbackFst _ _ _) z
      have h2 : (dualNumbers ℤ k).augmentation (pR z) = P.augmentation z :=
        ArtinLocalAlg.augmentation_hom_apply (pullbackSnd _ _ _) z
      rw [vecDualArtin_augmentation] at h1
      rw [augmentation_dualNumbers] at h2
      exact h1.trans h2.symm
    let toVecRing : P.obj.left →+* TrivSqZeroExt k (Fin (r + 1) → k) :=
      { toFun := fun z ↦ TrivSqZeroExt.inl (pL z).fst +
          TrivSqZeroExt.inr (Fin.snoc (α := fun _ ↦ k) (pL z).snd (pR z).snd)
        map_one' := TrivSqZeroExt.ext (by simp [map_one]) (by
          ext j; simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            zero_add, map_one, TrivSqZeroExt.snd_one]
          refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp)
        map_mul' := fun x y ↦ TrivSqZeroExt.ext (by simp [map_mul]) (by
          have hxfst := hPfst x
          have hyfst := hPfst y
          ext j
          simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
            TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, add_zero, map_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp [hxfst, hyfst]
          · simp [mul_comm])
        map_zero' := TrivSqZeroExt.ext (by simp [map_zero]) (by
          ext j; simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
            zero_add, map_zero, TrivSqZeroExt.snd_zero]
          refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp)
        map_add' := fun x y ↦ TrivSqZeroExt.ext (by simp [map_add]) (by
          ext j
          simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
            map_add, Pi.add_apply]
          refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [Fin.snoc_last, Fin.snoc_castSucc]) }
    let toVec : P ⟶ vecDualArtin k (r + 1) :=
      ArtinLocalAlg.homMk' (intAlgHomOfRingHom toVecRing) <| by
        ext z
        change (vecDualArtin k (r + 1)).augmentation (toVecRing z) = P.augmentation z
        have h1 : (vecDualArtin k r).augmentation (pL z) = P.augmentation z :=
          ArtinLocalAlg.augmentation_hom_apply (pullbackFst _ _ _) z
        rw [vecDualArtin_augmentation] at h1 ⊢
        simpa [toVecRing] using h1
    have htoVec_eq : toVec.hom.left.hom = intAlgHomOfRingHom toVecRing :=
      ArtinLocalAlg.homMk'_hom_left_hom _ _
    refine ⟨F.map toVec ηP, fun c ↦ ?_⟩
    rw [Fin.sum_univ_castSucc]
    let D := ArtinLocalAlg.pullback (toResidue (dualNumbers ℤ k)) (toResidue (dualNumbers ℤ k))
      (toResidue_surjective (dualNumbers ℤ k))
    let mL : P ⟶ dualNumbers ℤ k :=
      pullbackFst _ _ _ ≫ vecDualLinearHom (fun i ↦ c i.castSucc)
    let mR : P ⟶ dualNumbers ℤ k :=
      pullbackSnd _ _ _ ≫ scaleDualNumbers ℤ (c (Fin.last r))
    let mD : P ⟶ D := (ArtinLocalAlg.isPullback _ _ _).lift mL mR
      ((eq_toResidue _).trans (eq_toResidue _).symm)
    have hcomp : toVec ≫ vecDualLinearHom c = mD ≫ addDualNumbers ℤ k := by
      apply ArtinLocalAlg.hom_ext
      ext z
      let aL : k[ε] := mL.hom.left.hom z
      let aR : k[ε] := mR.hom.left.hom z
      have h1 : (pullbackFst _ _ _).hom.left.hom (mD.hom.left.hom z) = aL :=
        congrArg (fun f : P ⟶ dualNumbers ℤ k ↦ f.hom.left.hom z)
          ((ArtinLocalAlg.isPullback _ _ _).lift_fst _ _ _)
      have h2 : (pullbackSnd _ _ _).hom.left.hom (mD.hom.left.hom z) = aR :=
        congrArg (fun f : P ⟶ dualNumbers ℤ k ↦ f.hom.left.hom z)
          ((ArtinLocalAlg.isPullback _ _ _).lift_snd _ _ _)
      have hzfst := hPfst z
      have hadd : ((mD ≫ addDualNumbers ℤ k).hom.left.hom z : k[ε]) =
          aL + aR - TrivSqZeroExt.inl (R := k) (M := k) aL.fst := by
        change (addDualNumbers ℤ k).hom.left.hom (mD.hom.left.hom z) = _
        rw [addDualNumbers_def]
        let dL : (dualNumbers ℤ k).obj.left := (mD.hom.left.hom z).1.1
        let dR : (dualNumbers ℤ k).obj.left := (mD.hom.left.hom z).1.2
        have hf : (dL : k[ε]) = aL := by
          simpa only [dL, pullbackFst_hom_left_hom_apply] using h1
        have hs : (dR : k[ε]) = aR := by
          simpa only [dR, pullbackSnd_hom_left_hom_apply] using h2
        have ha : (fromResidueDualNumbers ℤ k).hom.left.hom
            ((toResidue (dualNumbers ℤ k)).hom.left.hom dL) =
            TrivSqZeroExt.inl (R := k) (M := k) (dL : k[ε]).fst := by
          rw [fromResidueDualNumbers_hom_left_hom_apply, toResidue_hom_left_hom,
            augmentation_dualNumbers]
          rfl
        change (dL : k[ε]) + (dR : k[ε]) -
          (fromResidueDualNumbers ℤ k).hom.left.hom
            ((toResidue (dualNumbers ℤ k)).hom.left.hom dL) = _
        rw [ha, hf, hs]
        rfl
      have hL : aL = TrivSqZeroExt.inl (pL z).fst +
            TrivSqZeroExt.inr (∑ i : Fin r, c i.castSucc * (pL z).snd i) :=
        vecDualLinearHom_apply (fun i ↦ c i.castSucc) (pL z)
      have hR : aR = TrivSqZeroExt.inl (pR z).fst +
            TrivSqZeroExt.inr (c (Fin.last r) * (pR z).snd) := by
        let uR : (dualNumbers ℤ k).obj.left := pR z
        have hsc : (scaleDualNumbers ℤ (c (Fin.last r))).hom.left.hom uR =
            TrivSqZeroExt.map (LinearMap.lsmul k k (c (Fin.last r))) uR :=
          scaleDualNumbers_hom_left_hom_apply ℤ (c (Fin.last r)) uR
        change (scaleDualNumbers ℤ (c (Fin.last r))).hom.left.hom uR = _
        rw [hsc]
        apply TrivSqZeroExt.ext
        · rw [TrivSqZeroExt.fst_map]
          change (pR z).fst = (pR z).fst + 0
          exact (add_zero _).symm
        · rw [TrivSqZeroExt.snd_map]
          change c (Fin.last r) * (pR z).snd = 0 + c (Fin.last r) * (pR z).snd
          exact (zero_add _).symm
      have hLHS : ((toVec ≫ vecDualLinearHom c).hom.left.hom z : k[ε]) =
          TrivSqZeroExt.inl (pL z).fst +
            TrivSqZeroExt.inr (∑ i : Fin (r + 1), c i *
              Fin.snoc (α := fun _ ↦ k) (pL z).snd (pR z).snd i) := by
        change ((vecDualLinearHom c).hom.left.hom (toVec.hom.left.hom z) : k[ε]) = _
        rw [htoVec_eq]
        change ((vecDualLinearHom c).hom.left.hom (toVecRing z) : k[ε]) = _
        rw [vecDualLinearHom_apply]
        apply TrivSqZeroExt.ext
        · change ((pL z).fst + 0) + 0 = (pL z).fst + 0; rw [add_zero]
        · change 0 + ∑ i : Fin (r + 1), c i * (0 + Fin.snoc (α := fun _ ↦ k) (pL z).snd
            (pR z).snd i) = 0 + ∑ i : Fin (r + 1), c i *
            Fin.snoc (α := fun _ ↦ k) (pL z).snd (pR z).snd i
          simp only [zero_add]
      change ((toVec ≫ vecDualLinearHom c).hom.left.hom z : k[ε]) =
        ((mD ≫ addDualNumbers ℤ k).hom.left.hom z : k[ε])
      rw [hLHS, hadd, hL, hR]
      apply TrivSqZeroExt.ext
      · change (pL z).fst + 0 = ((pL z).fst + 0) + ((pR z).fst + 0) - ((pL z).fst + 0)
        rw [hzfst]; ring
      · change 0 + ∑ i : Fin (r + 1), c i * Fin.snoc (α := fun _ ↦ k) (pL z).snd (pR z).snd i =
          (0 + ∑ i : Fin r, c i.castSucc * (pL z).snd i) + (0 + c (Fin.last r) * (pR z).snd) - 0
        simp only [zero_add, sub_zero, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have hmap : F.map (vecDualLinearHom c) (F.map toVec ηP) =
        F.map (addDualNumbers ℤ k) (F.map mD ηP) := by
      have h1 : F.map (vecDualLinearHom c) (F.map toVec ηP) =
          F.map (toVec ≫ vecDualLinearHom c) ηP := by rw [CategoryTheory.Functor.map_comp]; rfl
      have h2 : F.map (addDualNumbers ℤ k) (F.map mD ηP) =
          F.map (mD ≫ addDualNumbers ℤ k) ηP := by rw [CategoryTheory.Functor.map_comp]; rfl
      rw [h1, h2, hcomp]
    rw [hmap]
    symm
    refine TangentSpace.add_val_of_map F (z := F.map mD ηP) ?_ ?_
    · have h1 : F.map (pullbackFst _ _ _) (F.map mD ηP) = F.map mL ηP := by
        have hm := (ArtinLocalAlg.isPullback (toResidue (dualNumbers ℤ k))
          (toResidue (dualNumbers ℤ k)) (toResidue_surjective _)).lift_fst mL mR
          ((eq_toResidue _).trans (eq_toResidue _).symm)
        have hcomp1 : F.map (pullbackFst _ _ _) (F.map mD ηP) =
            F.map (mD ≫ pullbackFst _ _ _) ηP := by rw [CategoryTheory.Functor.map_comp]; rfl
        rw [hcomp1, hm]
      rw [h1]
      have h2 : F.map mL ηP =
          F.map (vecDualLinearHom (fun i ↦ c i.castSucc)) (F.map (pullbackFst _ _ _) ηP) := by
        rw [CategoryTheory.Functor.map_comp]; rfl
      rw [h2, hηP₁]
      exact hηr (fun i ↦ c i.castSucc)
    · have h1 : F.map (pullbackSnd _ _ _) (F.map mD ηP) = F.map mR ηP := by
        have hm := (ArtinLocalAlg.isPullback (toResidue (dualNumbers ℤ k))
          (toResidue (dualNumbers ℤ k)) (toResidue_surjective _)).lift_snd mL mR
          ((eq_toResidue _).trans (eq_toResidue _).symm)
        have hcomp1 : F.map (pullbackSnd _ _ _) (F.map mD ηP) =
            F.map (mD ≫ pullbackSnd _ _ _) ηP := by rw [CategoryTheory.Functor.map_comp]; rfl
        rw [hcomp1, hm]
      rw [h1]
      have h2 : F.map mR ηP =
          F.map (scaleDualNumbers ℤ (c (Fin.last r))) (F.map (pullbackSnd _ _ _) ηP) := by
        rw [CategoryTheory.Functor.map_comp]; rfl
      rw [h2, hηP₂, TangentSpace.smul_val]

/-- **Universal first-order deformation**: for `d = finrank k (TangentSpace F)` and an unramified
Cohen ring `C` of `k`, there exists `ξ₀ ∈ F(firstOrderArtin C d)` whose pushforwards along
morphisms `firstOrderArtin C d ⟶ dualNumbers ℤ k` surject onto `TangentSpace F`. -/
theorem exists_firstOrder_universal_deform {k : Type u} [Field k]
    (C : PaperLib.UnramifiedCohenRing.{u, u} k)
    (F : ArtinLocalAlg.{0, u} ℤ k ⥤ Type (u + 1)) [HasSchlessingerH3 F] :
    ∃ ξ₀ : F.obj (firstOrderArtin C (Module.finrank k (TangentSpace F))),
      ∀ v : TangentSpace F,
        ∃ δ : firstOrderArtin C (Module.finrank k (TangentSpace F)) ⟶ dualNumbers ℤ k,
          F.map δ ξ₀ = v.val := by
  classical
  let d := Module.finrank k (TangentSpace F)
  have _ : FiniteDimensional k (TangentSpace F) := HasSchlessingerH3.finite_tangentSpace
  let b : Module.Basis (Fin d) k (TangentSpace F) := Module.finBasis k (TangentSpace F)
  obtain ⟨η, hη⟩ := exists_vecDual_universal_deform F d b
  let S := MvPowerSeries (Fin d) C.ring
  let I₁ := firstOrderIdeal C d
  let θ : S →+* TrivSqZeroExt k (Fin d → k) :=
    { toFun := fun f ↦ TrivSqZeroExt.inl (C.residueMap (MvPowerSeries.constantCoeff f)) +
        TrivSqZeroExt.inr (fun i ↦ C.residueMap (f.coeff (Finsupp.single i 1)))
      map_one' := TrivSqZeroExt.ext (by simp) (by
        ext i; simp [MvPowerSeries.coeff_one, Finsupp.single_eq_zero])
      map_mul' := fun f g ↦ TrivSqZeroExt.ext (by simp [map_mul]) (by
        ext i
        simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
          TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
          TrivSqZeroExt.fst_inr, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        rw [MvPowerSeries.coeff_mul]
        have hanti : Finset.antidiagonal (Finsupp.single i 1) =
            {(0, Finsupp.single i 1), (Finsupp.single i 1, 0)} := by
          ext ⟨a, c⟩
          simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq]
          constructor
          · intro hab
            have h1 : a i + c i = 1 := by
              simpa using congrArg (fun m : Fin d →₀ ℕ ↦ m i) hab
            have hother : ∀ j ≠ i, a j = 0 ∧ c j = 0 := fun j hj ↦ by
              have hj0 : a j + c j = 0 := by
                simpa [Finsupp.single_eq_of_ne hj] using congrArg (fun m : Fin d →₀ ℕ ↦ m j) hab
              omega
            rcases (by omega : (a i = 0 ∧ c i = 1) ∨ (a i = 1 ∧ c i = 0)) with
              ⟨ha, hc⟩ | ⟨ha, hc⟩
            · left
              refine ⟨Finsupp.ext fun j ↦ ?_, Finsupp.ext fun j ↦ ?_⟩
              · by_cases hj : j = i
                · subst hj; exact ha
                · exact (hother j hj).1
              · by_cases hj : j = i
                · subst hj; simpa using hc
                · rw [Finsupp.single_eq_of_ne hj]; exact (hother j hj).2
            · right
              refine ⟨Finsupp.ext fun j ↦ ?_, Finsupp.ext fun j ↦ ?_⟩
              · by_cases hj : j = i
                · subst hj; simpa using ha
                · rw [Finsupp.single_eq_of_ne hj]; exact (hother j hj).1
              · by_cases hj : j = i
                · subst hj; exact hc
                · exact (hother j hj).2
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
        rw [hanti, Finset.sum_pair (by simp [Finsupp.single_eq_zero])]
        simp [map_add, map_mul, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, mul_comm])
      map_zero' := TrivSqZeroExt.ext (by simp) (by ext i; simp)
      map_add' := fun f g ↦ TrivSqZeroExt.ext (by simp [map_add]) (by ext i; simp [map_add]) }
  have hI₁_le_ker : I₁ ≤ RingHom.ker θ := by
    refine sup_le ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      apply TrivSqZeroExt.ext
      · simp only [θ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.fst_add,
          TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, MvPowerSeries.constantCoeff_C,
          TrivSqZeroExt.fst_zero]
        rw [← RingHom.mem_ker, C.ker_residueMap, C.maximalIdeal_ring_eq_span_ringChar]
        exact Ideal.mem_span_singleton_self _
      · ext i
        simp [θ]
    · rw [pow_two, Ideal.mul_le]
      intro a ha c hc
      have hfst : ∀ x ∈ Ideal.span (Set.range (MvPowerSeries.X (σ := Fin d) (R := C.ring))),
          (θ x).fst = 0 := fun x hx ↦ by
        refine Submodule.span_induction ?_ (by simp) (fun u w _ _ hu hw ↦ by simp [hu, hw])
          (fun r u _ hu ↦ by simp [hu]) hx
        rintro _ ⟨i, rfl⟩; simp [θ]
      rw [RingHom.mem_ker, map_mul]
      apply TrivSqZeroExt.ext <;> simp [hfst a ha, hfst c hc]
  let fwdRing : (S ⧸ I₁) →+* TrivSqZeroExt k (Fin d → k) :=
    Ideal.Quotient.lift I₁ θ fun x hx ↦ RingHom.mem_ker.mp (hI₁_le_ker hx)
  let eFwd : firstOrderArtin C d ⟶ vecDualArtin k d :=
    ArtinLocalAlg.homMk' (intAlgHomOfRingHom fwdRing) <| by
      ext x
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective (I := I₁) x
      change (vecDualArtin k d).augmentation (θ s) =
        (quotArtin C d (firstOrderIdeal C d) (firstOrderIdeal_le_maximalIdeal C d)
          ⟨2, maximalIdeal_sq_le_firstOrderIdeal C d⟩).augmentation (Ideal.Quotient.mk I₁ s)
      rw [quotArtin_augmentation_mk, vecDualArtin_augmentation]
      simp [θ, cohenPowAug]
  let baseHom : C.ring →+* (S ⧸ I₁) := (Ideal.Quotient.mk I₁).comp MvPowerSeries.C
  have hker_base : RingHom.ker C.residueMap ≤ RingHom.ker baseHom := by
    rw [C.ker_residueMap, C.maximalIdeal_ring_eq_span_ringChar, Ideal.span_singleton_le_iff_mem,
      RingHom.mem_ker]
    change Ideal.Quotient.mk I₁ (MvPowerSeries.C (ringChar k : C.ring)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  let ι : k →+* (S ⧸ I₁) :=
    (Ideal.Quotient.lift (RingHom.ker C.residueMap) baseHom fun r hr ↦
      RingHom.mem_ker.mp (hker_base hr)).comp
      (RingHom.quotientKerEquivOfSurjective C.residueMap_surjective).symm.toRingHom
  have hι_res : ∀ r : C.ring, ι (C.residueMap r) = Ideal.Quotient.mk I₁ (MvPowerSeries.C r) := by
    intro r
    have hq : (RingHom.quotientKerEquivOfSurjective C.residueMap_surjective).symm (C.residueMap r) =
        Ideal.Quotient.mk (RingHom.ker C.residueMap) r := by
      apply (RingHom.quotientKerEquivOfSurjective C.residueMap_surjective).injective
      rw [RingEquiv.apply_symm_apply]
      rfl
    change Ideal.Quotient.lift (RingHom.ker C.residueMap) baseHom
      (fun r hr ↦ RingHom.mem_ker.mp (hker_base hr))
      ((RingHom.quotientKerEquivOfSurjective C.residueMap_surjective).symm (C.residueMap r)) = _
    rw [hq]
    rfl
  have hXX : ∀ i j : Fin d,
      (Ideal.Quotient.mk I₁ (MvPowerSeries.X i : S)) *
        (Ideal.Quotient.mk I₁ (MvPowerSeries.X j : S)) = 0 := fun i j ↦ by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_sup_right (by
      rw [pow_two]
      exact Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) (Ideal.subset_span ⟨j, rfl⟩))
  let bwdRing : TrivSqZeroExt k (Fin d → k) →+* (S ⧸ I₁) :=
    { toFun := fun z ↦ ι z.fst +
        ∑ i : Fin d, ι (z.snd i) * Ideal.Quotient.mk I₁ (MvPowerSeries.X i)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hzero : (∑ i : Fin d, ι (x.snd i) * Ideal.Quotient.mk I₁ (MvPowerSeries.X i)) *
            (∑ j : Fin d, ι (y.snd j) * Ideal.Quotient.mk I₁ (MvPowerSeries.X j)) = 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          calc
            ι (x.snd i) * Ideal.Quotient.mk I₁ (MvPowerSeries.X i) *
                (ι (y.snd j) * Ideal.Quotient.mk I₁ (MvPowerSeries.X j))
              = ι (x.snd i) * ι (y.snd j) *
                  (Ideal.Quotient.mk I₁ (MvPowerSeries.X i) *
                    Ideal.Quotient.mk I₁ (MvPowerSeries.X j)) :=
                  mul_mul_mul_comm _ _ _ _
            _ = 0 := by rw [hXX i j, mul_zero]
        rw [add_mul, mul_add, mul_add, hzero, add_zero]
        simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, map_add, map_mul,
          add_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
        have h1 : ∑ i : Fin d, ι x.fst *
            (ι (y.snd i) * Ideal.Quotient.mk I₁ (MvPowerSeries.X i)) =
          ∑ i : Fin d, ι x.fst * ι (y.snd i) * Ideal.Quotient.mk I₁ (MvPowerSeries.X i) :=
          Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm
        have h2 : ∑ i : Fin d, ι (x.snd i) * Ideal.Quotient.mk I₁ (MvPowerSeries.X i) * ι y.fst =
          ∑ i : Fin d, ι (x.snd i) * ι y.fst * Ideal.Quotient.mk I₁ (MvPowerSeries.X i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [mul_right_comm]
        rw [h1, h2, add_assoc]
      map_zero' := by simp
      map_add' := fun x y ↦ by
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, Pi.add_apply, map_add, add_mul,
          Finset.sum_add_distrib]
        exact add_add_add_comm _ _ _ _ }
  have hfwd_bwd : ∀ z : TrivSqZeroExt k (Fin d → k), fwdRing (bwdRing z) = z := fun z ↦ by
    obtain ⟨r₀, hr₀⟩ := C.residueMap_surjective z.fst
    choose r hr using fun i : Fin d ↦ C.residueMap_surjective (z.snd i)
    have hb : bwdRing z = Ideal.Quotient.mk I₁ (MvPowerSeries.C r₀ +
        ∑ i : Fin d, MvPowerSeries.C (r i) * MvPowerSeries.X i) := by
      simp only [bwdRing, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ← hr₀, hι_res, map_add,
        map_sum, map_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by rw [← hr i, hι_res]
    rw [hb]
    change θ (MvPowerSeries.C r₀ + ∑ i : Fin d, MvPowerSeries.C (r i) * MvPowerSeries.X i) = z
    apply TrivSqZeroExt.ext
    · simpa [θ] using hr₀
    · ext j
      have hterm : ∀ i : Fin d,
          (MvPowerSeries.C (r i) * MvPowerSeries.X i).coeff (Finsupp.single j 1) =
            if i = j then r i else 0 := fun i ↦ by
        rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun h ↦ by
            have hi := congrArg (fun m : Fin d →₀ ℕ ↦ m i) h
            simp [Finsupp.single_eq_of_ne hij] at hi
          simp [ite_eq_right hne, hij]
      simp only [θ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
      rw [map_add, map_sum, MvPowerSeries.coeff_C, ite_eq_right (by simp), zero_add]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ j]
      simpa using hr j
  have hfe : ∀ u : (S ⧸ I₁), eFwd.hom.left.hom u = fwdRing u := fun u ↦ by
    dsimp only [eFwd]; rw [ArtinLocalAlg.homMk'_hom_left_hom]; rfl
  let eBwd : vecDualArtin k d ⟶ firstOrderArtin C d :=
    ArtinLocalAlg.homMk' (intAlgHomOfRingHom bwdRing) <| by
      ext z
      have h := congrArg (vecDualArtin k d).augmentation (hfwd_bwd z)
      have haug : (vecDualArtin k d).augmentation (eFwd.hom.left.hom (bwdRing z)) =
          (firstOrderArtin C d).augmentation (bwdRing z) :=
        ArtinLocalAlg.augmentation_hom_apply eFwd (bwdRing z)
      have hfez : eFwd.hom.left.hom (bwdRing z) = fwdRing (bwdRing z) := hfe (bwdRing z)
      rw [hfez] at haug
      exact haug.symm.trans h
  have hbe : ∀ u : TrivSqZeroExt k (Fin d → k), eBwd.hom.left.hom u = bwdRing u := fun u ↦ by
    dsimp only [eBwd]; rw [ArtinLocalAlg.homMk'_hom_left_hom]; rfl
  have heFB : eBwd ≫ eFwd = 𝟙 (vecDualArtin k d) := by
    apply ArtinLocalAlg.hom_ext
    ext y
    change eFwd.hom.left.hom (eBwd.hom.left.hom y) = y
    rw [hbe y, hfe (bwdRing y)]
    exact hfwd_bwd y
  refine ⟨F.map eBwd η, fun v ↦ ?_⟩
  let c : Fin d → k := fun i ↦ b.repr v i
  refine ⟨eFwd ≫ vecDualLinearHom c, ?_⟩
  have h1 : F.map (eFwd ≫ vecDualLinearHom c) (F.map eBwd η) =
      F.map (vecDualLinearHom c) (F.map (eBwd ≫ eFwd) η) := by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]; rfl
  rw [h1, heFB, CategoryTheory.Functor.map_id]
  change F.map (vecDualLinearHom c) η = v.val
  rw [hη c]
  have hv : ∑ i : Fin d, c i • b i = v := b.sum_repr v
  rw [hv]

end FirstOrderBase

end

end TauCeti.AlgebraicGeometry
