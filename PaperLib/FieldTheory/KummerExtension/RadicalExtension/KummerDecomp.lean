module

public import PaperLib.FieldTheory.KummerExtension.Pairing
public import PaperLib.FieldTheory.KummerExtension.RadicalExtension.Basic
public import Mathlib.Data.Nat.Factorization.Defs

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.NoncommPiCoprod

/-!
# Kummer Theory and Prime-Power Decomposition for Radical Extensions

This module builds on `PaperLib.FieldTheory.KummerExtension.RadicalExtension.Basic` and
`PaperLib.FieldTheory.KummerExtension.Pairing` to establish Kummer theory and prime-power
decompositions for radical field extensions `K(G) / K` inside an ambient extension `Kbar / K`:

1. **Kummer theory when `K` contains the `n`-th roots of unity**: bridges
   `PaperLib.Algebra.adjoinRadicalField K Kbar G` to the Kummer field construction to obtain the
   canonical Galois character isomorphisms `PaperLib.AlgEquiv.galRadicalMulEquiv`,
   `PaperLib.AlgEquiv.galRadicalMulEquivRootsOfUnity` (with evaluation formula
   `PaperLib.AlgEquiv.coe_galRadicalMulEquivRootsOfUnity_apply`), and
   `PaperLib.AlgEquiv.galRadicalMulEquivOfIsPrimitiveRoot`, together with the exact index collapse
   `PaperLib.Subgroup.relIndex_radicalGroup_eq_relIndex_powerSubgroup` and degree formulas
   `PaperLib.IntermediateField.finrank_adjoin_radical_eq_relIndex`,
   `PaperLib.IntermediateField.finrank_adjoin_radical_eq_relIndex_powerSubgroup`, and
   `PaperLib.IntermediateField.finrank_adjoin_radical_eq_relIndex_of_isPrimitiveRoot`.
2. **Prime-power decomposition**: for `n ≥ 2` with `G^n ≤ Kˣ`, decomposes `GKˣ / Kˣ` and `K(G)`
   into their primary components `G_p = G^{n / p^{v_p(n)}}`, proving
   `PaperLib.Subgroup.relIndex_radicalGroup_eq_prod_primeFactors`,
   `PaperLib.Algebra.adjoinRadicalField_iSup_primeFactors`, and
   `PaperLib.IntermediateField.finrank_adjoin_radical_eq_prod_primeFactors`.

## Main declarations

* `PaperLib.HasEnoughRootsOfUnity.of_mem_baseUnitsSubgroup`
* `PaperLib.AlgEquiv.galRadicalMulEquiv`, `PaperLib.AlgEquiv.galRadicalMulEquivRootsOfUnity`,
  `PaperLib.AlgEquiv.coe_galRadicalMulEquivRootsOfUnity_apply`,
  `PaperLib.AlgEquiv.galRadicalMulEquivOfIsPrimitiveRoot`
* `PaperLib.Subgroup.relIndex_radicalGroup_eq_relIndex_powerSubgroup`
* `PaperLib.IntermediateField.finrank_adjoin_radical_eq_relIndex`,
  `PaperLib.IntermediateField.finrank_adjoin_radical_eq_relIndex_powerSubgroup`,
  `PaperLib.IntermediateField.finrank_adjoin_radical_eq_relIndex_of_isPrimitiveRoot`
* `PaperLib.Subgroup.relIndex_radicalGroup_eq_prod_primeFactors`,
  `PaperLib.Algebra.adjoinRadicalField_iSup_primeFactors`,
  `PaperLib.IntermediateField.finrank_adjoin_radical_eq_prod_primeFactors`
-/

public section

open Algebra IntermediateField Module

namespace PaperLib

open _root_.PaperLib.Algebra

/-! ### 1. Kummer Theory When `K` Contains `n`-th Roots of Unity -/

namespace HasEnoughRootsOfUnity

/-- If `Kbarˣ` contains a primitive `n`-th root of unity lying in
`PaperLib.Algebra.baseUnitsSubgroup K Kbar` (`n ≠ 0`), then `K` satisfies
`HasEnoughRootsOfUnity K n`. -/
theorem of_mem_baseUnitsSubgroup
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    {n : ℕ} [NeZero n] {ζ : Kbarˣ}
    (hζ : IsPrimitiveRoot (ζ : Kbar) n) (hζK : ζ ∈ baseUnitsSubgroup K Kbar) :
    HasEnoughRootsOfUnity K n where
  prim :=
    let ⟨a, ha⟩ := mem_baseUnitsSubgroup_iff.mp hζK
    have hζ' : IsPrimitiveRoot (algebraMap K Kbar a) n := ha.symm ▸ hζ
    ⟨a, hζ'.of_map_of_injective (algebraMap K Kbar).injective⟩
  cyc := inferInstance

end HasEnoughRootsOfUnity

namespace Algebra

section KummerBridgeHelpers

private noncomputable def radicalPowHom
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) (n : ℕ) (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar) :
    radicalGroup K Kbar G →* baseUnitsSubgroup K Kbar where
  toFun x := ⟨(x : Kbarˣ) ^ n, pow_mem_baseUnitsSubgroup_of_mem_radicalGroup hpow x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [mul_pow])

private noncomputable def radicalRadicandSubgroup
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) (n : ℕ) : Subgroup Kˣ :=
  ((radicalGroup K Kbar G).map (powMonoidHom n)).comap
    (Units.map (algebraMap K Kbar : K →* Kbar))

private noncomputable def radicalToRadicandHom
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) (n : ℕ) (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar) :
    radicalGroup K Kbar G →* radicalRadicandSubgroup K Kbar G n where
  toFun x :=
    let b := radicalPowHom K Kbar G n hpow x
    ⟨(baseUnitsEquiv K Kbar).symm b, by
      rw [radicalRadicandSubgroup, Subgroup.mem_comap, Subgroup.mem_map]
      refine ⟨x, x.2, ?_⟩
      have hb : Units.map (algebraMap K Kbar : K →* Kbar) ((baseUnitsEquiv K Kbar).symm b) =
          (b : Kbarˣ) :=
        (coe_baseUnitsEquiv_apply _).symm.trans
          (Subtype.ext_iff.mp ((baseUnitsEquiv K Kbar).apply_symm_apply b))
      exact hb.symm⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)

private lemma unitsMap_radicalToRadicandHom
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) (n : ℕ) (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar)
    (x : radicalGroup K Kbar G) :
    Units.map (algebraMap K Kbar : K →* Kbar) (radicalToRadicandHom K Kbar G n hpow x : Kˣ) =
      (x : Kbarˣ) ^ n :=
  (coe_baseUnitsEquiv_apply _).symm.trans
    (Subtype.ext_iff.mp ((baseUnitsEquiv K Kbar).apply_symm_apply
      (radicalPowHom K Kbar G n hpow x)))

private lemma algebraMap_radicalToRadicandHom
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) (n : ℕ) (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar)
    (x : radicalGroup K Kbar G) :
    algebraMap K Kbar (radicalToRadicandHom K Kbar G n hpow x : Kˣ) = ((x : Kbarˣ) : Kbar) ^ n :=
  congrArg (fun u : Kbarˣ ↦ (u : Kbar)) (unitsMap_radicalToRadicandHom K Kbar G n hpow x)

private lemma radicalToRadicandHom_surjective
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) (n : ℕ) (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar) :
    Function.Surjective (radicalToRadicandHom K Kbar G n hpow) := by
  rintro ⟨a, ha⟩
  rw [radicalRadicandSubgroup, Subgroup.mem_comap, Subgroup.mem_map] at ha
  obtain ⟨x, hx, hxn⟩ := ha
  refine ⟨⟨x, hx⟩, Subtype.ext <| Units.map_injective (algebraMap K Kbar).injective ?_⟩
  exact (unitsMap_radicalToRadicandHom K Kbar G n hpow ⟨x, hx⟩).trans hxn

private noncomputable def radicalQuotientEquivRadicandQuotient
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar) :
    (radicalGroup K Kbar G ⧸
        (baseUnitsSubgroup K Kbar).subgroupOf (radicalGroup K Kbar G)) ≃*
      (radicalRadicandSubgroup K Kbar G n ⧸
        (powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf (radicalRadicandSubgroup K Kbar G n)) := by
  set φ := (QuotientGroup.mk'
    ((powMonoidHom n : Kˣ →* Kˣ).range.subgroupOf (radicalRadicandSubgroup K Kbar G n))).comp
    (radicalToRadicandHom K Kbar G n hpow)
  have hsurj : Function.Surjective φ :=
    (QuotientGroup.mk'_surjective _).comp (radicalToRadicandHom_surjective K Kbar G n hpow)
  have hker : φ.ker = (baseUnitsSubgroup K Kbar).subgroupOf (radicalGroup K Kbar G) := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
      MonoidHom.mem_range, mem_baseUnitsSubgroup_iff]
    constructor
    · rintro ⟨c, hc⟩
      have hpow_eq : ((x : Kbarˣ) : Kbar) ^ n = (algebraMap K Kbar (c : K)) ^ n := by
        have hc' := congrArg (fun u : Kˣ ↦ algebraMap K Kbar (u : K)) hc
        simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, map_pow] at hc'
        rw [← algebraMap_radicalToRadicandHom K Kbar G n hpow x, hc']
      obtain ⟨z, hz⟩ := TauCeti.exists_eq_algebraMap_mul_of_pow_eq (K := K) hpow_eq
      exact ⟨z * c, by rw [map_mul, hz]⟩
    · rintro ⟨a, ha⟩
      have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at ha; exact (x : Kbarˣ).ne_zero ha.symm
      refine ⟨Units.mk0 a ha0, Units.ext <| (algebraMap K Kbar).injective ?_⟩
      have h := algebraMap_radicalToRadicandHom K Kbar G n hpow x
      simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0, map_pow] at h ⊢
      rw [h, ha]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)

private lemma exists_pow_eq_radicalRadicandSubgroup
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) (n : ℕ) (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar) :
    ∀ a ∈ radicalRadicandSubgroup K Kbar G n, ∃ x : Kbar, x ^ n = algebraMap K Kbar a := by
  intro a ha
  obtain ⟨y, hy⟩ := radicalToRadicandHom_surjective K Kbar G n hpow ⟨a, ha⟩
  exact ⟨((y : Kbarˣ) : Kbar), by rw [← algebraMap_radicalToRadicandHom K Kbar G n hpow y, hy]⟩

private lemma adjoinRadicalField_eq_kummerField
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar) :
    adjoinRadicalField K Kbar G =
      TauCeti.kummerField Kbar n (radicalRadicandSubgroup K Kbar G n) := by
  refine le_antisymm (adjoinRadicalField_le_iff.mpr fun g hg ↦ ?_)
    (TauCeti.kummerField_le_iff.mpr fun a ha y hy ↦ ?_)
  · set x : radicalGroup K Kbar G := ⟨g, le_radicalGroup K Kbar G hg⟩
    exact TauCeti.mem_kummerField_of_pow_eq (radicalToRadicandHom K Kbar G n hpow x).2
      (algebraMap_radicalToRadicandHom K Kbar G n hpow x).symm
  · obtain ⟨x, hx⟩ := radicalToRadicandHom_surjective K Kbar G n hpow ⟨a, ha⟩
    have hxn : ((x : Kbarˣ) : Kbar) ^ n = algebraMap K Kbar a := by
      rw [← algebraMap_radicalToRadicandHom K Kbar G n hpow x, hx]
    obtain ⟨z, hz⟩ := TauCeti.exists_eq_algebraMap_mul_of_pow_eq (K := K) (hy.trans hxn.symm)
    rw [hz]
    exact (adjoinRadicalField K Kbar G).mul_mem
      (IntermediateField.algebraMap_mem _ (z : K))
      (coe_mem_adjoinRadicalField_of_mem_radicalGroup x.2)

private lemma relIndex_radicalGroup_eq_relIndex_radicand
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar) :
    (baseUnitsSubgroup K Kbar).relIndex (radicalGroup K Kbar G) =
      (powMonoidHom n : Kˣ →* Kˣ).range.relIndex (radicalRadicandSubgroup K Kbar G n) := by
  have hcard := Nat.card_congr (radicalQuotientEquivRadicandQuotient K Kbar G n hpow).toEquiv
  rw [Subgroup.relIndex, Subgroup.relIndex, Subgroup.index_eq_card, Subgroup.index_eq_card]
  exact hcard

private lemma isFiniteRelIndex_radicalRadicandSubgroup
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar)
    [(baseUnitsSubgroup K Kbar).IsFiniteRelIndex G] :
    (powMonoidHom n : Kˣ →* Kˣ).range.IsFiniteRelIndex (radicalRadicandSubgroup K Kbar G n) := by
  rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero,
    ← relIndex_radicalGroup_eq_relIndex_radicand K Kbar G n hpow,
    radicalGroup_def, Subgroup.relIndex_sup_right]
  exact Subgroup.relIndex_ne_zero

private noncomputable def algEquivCongrOfEq
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {E₁ E₂ : IntermediateField K L} (h : E₁ = E₂) :
    (E₁ ≃ₐ[K] E₁) ≃* (E₂ ≃ₐ[K] E₂) where
  toFun σ := (IntermediateField.equivOfEq h).symm.trans (σ.trans (IntermediateField.equivOfEq h))
  invFun τ := (IntermediateField.equivOfEq h).trans (τ.trans (IntermediateField.equivOfEq h).symm)
  left_inv σ := AlgEquiv.ext fun x ↦ by simp
  right_inv τ := AlgEquiv.ext fun y ↦ by simp
  map_mul' σ₁ σ₂ := AlgEquiv.ext fun y ↦ by simp [AlgEquiv.mul_apply]

end KummerBridgeHelpers

end Algebra

namespace AlgEquiv

/-- **Kummer Galois character isomorphism for radical extensions**: when `K` has enough `n`-th
roots of unity (`n ≠ 0`), `G^n ≤ Kˣ`, and `|GKˣ : Kˣ| < ∞`, the Galois group `Gal(K(G) / K)` is
canonically isomorphic to `Hom(GKˣ / Kˣ, μ_n(K))`. -/
noncomputable def galRadicalMulEquiv
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar)
    [(baseUnitsSubgroup K Kbar).IsFiniteRelIndex G] :
    (adjoinRadicalField K Kbar G ≃ₐ[K] adjoinRadicalField K Kbar G) ≃*
      ((radicalGroup K Kbar G ⧸
        (baseUnitsSubgroup K Kbar).subgroupOf (radicalGroup K Kbar G)) →*
          rootsOfUnity n K) := by
  have hfin := isFiniteRelIndex_radicalRadicandSubgroup K Kbar G n hpow
  have hroots := exists_pow_eq_radicalRadicandSubgroup K Kbar G n hpow
  have heq := adjoinRadicalField_eq_kummerField K Kbar G n hpow
  exact (algEquivCongrOfEq heq).trans
    ((PaperLib.KummerExtension.kummerGalEquivMonoidHom hroots).trans
      ((radicalQuotientEquivRadicandQuotient K Kbar G n hpow).symm.monoidHomCongrLeft))

/-- Variant of `PaperLib.AlgEquiv.galRadicalMulEquiv` taking values in `rootsOfUnity n Kbar` via
`PaperLib.Algebra.rootsOfUnityMapEquiv`. -/
noncomputable def galRadicalMulEquivRootsOfUnity
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar)
    [(baseUnitsSubgroup K Kbar).IsFiniteRelIndex G] :
    (adjoinRadicalField K Kbar G ≃ₐ[K] adjoinRadicalField K Kbar G) ≃*
      ((radicalGroup K Kbar G ⧸
        (baseUnitsSubgroup K Kbar).subgroupOf (radicalGroup K Kbar G)) →*
          rootsOfUnity n Kbar) :=
  (galRadicalMulEquiv K Kbar G n hpow).trans
    (PaperLib.Algebra.rootsOfUnityMapEquiv K Kbar n).monoidHomCongrRight

/-- Evaluation formula for `PaperLib.AlgEquiv.galRadicalMulEquivRootsOfUnity` on a coset
`QuotientGroup.mk u`. -/
@[simp]
theorem coe_galRadicalMulEquivRootsOfUnity_apply
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar)
    [(baseUnitsSubgroup K Kbar).IsFiniteRelIndex G]
    (σ : adjoinRadicalField K Kbar G ≃ₐ[K] adjoinRadicalField K Kbar G)
    (u : radicalGroup K Kbar G) :
    ((galRadicalMulEquivRootsOfUnity K Kbar G n hpow σ (QuotientGroup.mk u) :
        Kbarˣ) : Kbar) =
      ((σ ⟨((u : Kbarˣ) : Kbar), coe_mem_adjoinRadicalField_of_mem_radicalGroup u.2⟩ :
        adjoinRadicalField K Kbar G) : Kbar) / ((u : Kbarˣ) : Kbar) := by
  have hfin := isFiniteRelIndex_radicalRadicandSubgroup K Kbar G n hpow
  have hroots := exists_pow_eq_radicalRadicandSubgroup K Kbar G n hpow
  have heq := adjoinRadicalField_eq_kummerField K Kbar G n hpow
  set τ := algEquivCongrOfEq heq σ
  set a := radicalToRadicandHom K Kbar G n hpow u
  let yA : adjoinRadicalField K Kbar G :=
    ⟨((u : Kbarˣ) : Kbar), coe_mem_adjoinRadicalField_of_mem_radicalGroup u.2⟩
  let yB := IntermediateField.equivOfEq heq yA
  have hyB_pow : yB ^ n = algebraMap K _ (a : Kˣ) :=
    Subtype.ext (algebraMap_radicalToRadicandHom K Kbar G n hpow u).symm
  have hval_pairing :
      algebraMap K Kbar ((PaperLib.KummerExtension.kummerUnitPairing hroots τ a : Kˣ) : K) =
        (τ yB : Kbar) / (yB : Kbar) :=
    congrArg (IntermediateField.val _)
      (PaperLib.KummerExtension.algebraMap_kummerUnitPairing_apply_of_pow_eq hroots τ hyB_pow)
  have hτ_val : (τ yB : Kbar) = ((σ yA : adjoinRadicalField K Kbar G) : Kbar) := rfl
  have hyB_val : (yB : Kbar) = ((u : Kbarˣ) : Kbar) := rfl
  change ((PaperLib.Algebra.rootsOfUnityMapEquiv K Kbar n
      (PaperLib.KummerExtension.kummerGalEquivMonoidHom hroots τ
        (QuotientGroup.mk a)) : Kbarˣ) : Kbar) =
    ((σ yA : adjoinRadicalField K Kbar G) : Kbar) / ((u : Kbarˣ) : Kbar)
  rw [PaperLib.Algebra.coe_rootsOfUnityMapEquiv_apply,
    PaperLib.KummerExtension.kummerGalEquivMonoidHom_apply,
    PaperLib.KummerExtension.kummerPairing_mk_apply, hval_pairing, hτ_val, hyB_val]

/-- Variant of `PaperLib.AlgEquiv.galRadicalMulEquiv` taking an explicit primitive `n`-th root of
unity `ζ ∈ PaperLib.Algebra.baseUnitsSubgroup K Kbar`. -/
noncomputable def galRadicalMulEquivOfIsPrimitiveRoot
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) {n : ℕ} (hn : 0 < n)
    {ζ : Kbarˣ} (hζ : IsPrimitiveRoot (ζ : Kbar) n) (hζK : ζ ∈ baseUnitsSubgroup K Kbar)
    (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar)
    [(baseUnitsSubgroup K Kbar).IsFiniteRelIndex G] :
    (adjoinRadicalField K Kbar G ≃ₐ[K] adjoinRadicalField K Kbar G) ≃*
      ((radicalGroup K Kbar G ⧸
        (baseUnitsSubgroup K Kbar).subgroupOf (radicalGroup K Kbar G)) →*
          rootsOfUnity n K) :=
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : HasEnoughRootsOfUnity K n := HasEnoughRootsOfUnity.of_mem_baseUnitsSubgroup hζ hζK
  galRadicalMulEquiv K Kbar G n hpow

end AlgEquiv

namespace Subgroup

/-- When `K` contains the `n`-th roots of unity (`n ≠ 0`) and `G^n ≤ Kˣ`,
`|GKˣ : Kˣ| = |G^n (Kˣ)^n : (Kˣ)^n|`. -/
theorem relIndex_radicalGroup_eq_relIndex_powerSubgroup
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar) :
    (baseUnitsSubgroup K Kbar).relIndex (radicalGroup K Kbar G) =
      (TauCeti.powerSubgroup (baseUnitsSubgroup K Kbar) n).relIndex
        ((G.map (powMonoidHom n)).subgroupOf (baseUnitsSubgroup K Kbar) ⊔
          TauCeti.powerSubgroup (baseUnitsSubgroup K Kbar) n) := by
  have hroots_eq : rootsOfUnitySubgroup (radicalGroup K Kbar G) n =
      rootsOfUnitySubgroup (baseUnitsSubgroup K Kbar) n := by
    refine le_antisymm (fun x hx ↦ mem_rootsOfUnitySubgroup_iff.mpr
      ⟨?_, (mem_rootsOfUnitySubgroup_iff.mp hx).2⟩)
      (rootsOfUnitySubgroup_mono (baseUnitsSubgroup_le_radicalGroup K Kbar G) n)
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
    have hζ' : IsPrimitiveRoot (algebraMap K Kbar ζ) n :=
      hζ.map_of_injective (algebraMap K Kbar).injective
    have hx_pow : (x : Kbar) ^ n = 1 := by
      simpa using congrArg (fun u : Kbarˣ ↦ (u : Kbar)) (mem_rootsOfUnitySubgroup_iff.mp hx).2
    obtain ⟨i, -, hi⟩ := hζ'.eq_pow_of_pow_eq_one hx_pow
    exact mem_baseUnitsSubgroup_iff.mpr ⟨ζ ^ i, by rw [map_pow, hi]⟩
  rw [Subgroup.relIndex_radicalGroup_eq_mul K Kbar G n hpow, hroots_eq,
    Subgroup.relIndex_self, mul_one]

end Subgroup

namespace IntermediateField

/-- **Degree of a Kummer radical extension**: when `K` has enough `n`-th roots of unity (`n ≠ 0`),
`G^n ≤ Kˣ`, and `|GKˣ : Kˣ| < ∞`, we have `[K(G) : K] = |GKˣ : Kˣ|`. -/
theorem finrank_adjoin_radical_eq_relIndex
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar)
    [(baseUnitsSubgroup K Kbar).IsFiniteRelIndex G] :
    Module.finrank K (adjoinRadicalField K Kbar G) =
      (baseUnitsSubgroup K Kbar).relIndex (radicalGroup K Kbar G) := by
  have hfin := isFiniteRelIndex_radicalRadicandSubgroup K Kbar G n hpow
  have hroots := exists_pow_eq_radicalRadicandSubgroup K Kbar G n hpow
  have heq := adjoinRadicalField_eq_kummerField K Kbar G n hpow
  rw [LinearEquiv.finrank_eq (IntermediateField.equivOfEq heq).toLinearEquiv,
    TauCeti.finrank_kummerField hroots,
    ← relIndex_radicalGroup_eq_relIndex_radicand K Kbar G n hpow]

/-- **Power-class degree formula for a Kummer radical extension**: when `K` has enough `n`-th roots
of unity (`n ≠ 0`), `G^n ≤ Kˣ`, and `|GKˣ : Kˣ| < ∞`,
`[K(G) : K] = |G^n (Kˣ)^n : (Kˣ)^n|`. -/
theorem finrank_adjoin_radical_eq_relIndex_powerSubgroup
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) (n : ℕ) [NeZero n] [HasEnoughRootsOfUnity K n]
    (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar)
    [(baseUnitsSubgroup K Kbar).IsFiniteRelIndex G] :
    Module.finrank K (adjoinRadicalField K Kbar G) =
      (TauCeti.powerSubgroup (baseUnitsSubgroup K Kbar) n).relIndex
        ((G.map (powMonoidHom n)).subgroupOf (baseUnitsSubgroup K Kbar) ⊔
          TauCeti.powerSubgroup (baseUnitsSubgroup K Kbar) n) := by
  rw [finrank_adjoin_radical_eq_relIndex K Kbar G n hpow,
    Subgroup.relIndex_radicalGroup_eq_relIndex_powerSubgroup K Kbar G n hpow]

/-- Variant of `PaperLib.IntermediateField.finrank_adjoin_radical_eq_relIndex` taking an explicit
primitive `n`-th root of unity `ζ ∈ PaperLib.Algebra.baseUnitsSubgroup K Kbar`. -/
theorem finrank_adjoin_radical_eq_relIndex_of_isPrimitiveRoot
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) {n : ℕ} (hn : 0 < n)
    {ζ : Kbarˣ} (hζ : IsPrimitiveRoot (ζ : Kbar) n) (hζK : ζ ∈ baseUnitsSubgroup K Kbar)
    (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar)
    [(baseUnitsSubgroup K Kbar).IsFiniteRelIndex G] :
    Module.finrank K (adjoinRadicalField K Kbar G) =
      (baseUnitsSubgroup K Kbar).relIndex (radicalGroup K Kbar G) :=
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : HasEnoughRootsOfUnity K n := HasEnoughRootsOfUnity.of_mem_baseUnitsSubgroup hζ hζK
  finrank_adjoin_radical_eq_relIndex K Kbar G n hpow

end IntermediateField

/-! ### 2. Prime-Power Decomposition -/

namespace Algebra

section PrimePowerHelpers

private lemma finset_gcd_div_factorization_eq_one {n : ℕ} (hn : 2 ≤ n) :
    n.primeFactors.gcd (fun p ↦ n / p ^ (n.factorization p)) = 1 := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨p₀, hp₀⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < n)
  have hp₀_dvd : p₀ ^ (n.factorization p₀) ∣ n := Nat.ordProj_dvd n p₀
  set d := n.primeFactors.gcd (fun p ↦ n / p ^ (n.factorization p))
  have hd_dvd₀ : d ∣ n / p₀ ^ (n.factorization p₀) := Finset.gcd_dvd hp₀
  by_contra hd1
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
  have hqn : q ∣ n := dvd_trans (dvd_trans hqd hd_dvd₀) (Nat.div_dvd_of_dvd hp₀_dvd)
  have hq_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn0⟩
  obtain ⟨m, hm⟩ := dvd_trans hqd (Finset.gcd_dvd hq_mem)
  have hpow_dvd : q ^ (n.factorization q + 1) ∣ n := ⟨m, by
    calc n = (n / q ^ (n.factorization q)) * q ^ (n.factorization q) :=
          (Nat.div_mul_cancel (Nat.ordProj_dvd n q)).symm
      _ = (q * m) * q ^ (n.factorization q) := by rw [hm]
      _ = q ^ (n.factorization q + 1) * m := by rw [pow_succ']; ring⟩
  exact Nat.pow_succ_factorization_not_dvd hn0 hq hpow_dvd

private lemma exists_sum_mul_eq_gcd {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∃ c : ι → ℤ, ∑ i ∈ s, c i * (f i : ℤ) = ((s.gcd f : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    rw [Finset.gcd_insert]
    refine ⟨fun i ↦ if i = a then (f a).gcdA (s.gcd f) else (f a).gcdB (s.gcd f) * c i, ?_⟩
    rw [Finset.sum_insert ha]; simp only [ite_true]
    have hsum : ∑ x ∈ s, (if x = a then (f a).gcdA (s.gcd f) else
        (f a).gcdB (s.gcd f) * c x) * (f x : ℤ) =
        (f a).gcdB (s.gcd f) * ∑ x ∈ s, c x * (f x : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
      simp [hxa, mul_assoc]
    have hgcd := Nat.gcd_eq_gcd_ab (f a) (s.gcd f)
    rw [hsum, hc, mul_comm ((f a).gcdA _), mul_comm ((f a).gcdB _)]
    exact hgcd.symm

private lemma zpow_sum_eq_prod {M ι : Type*} [CommGroup M] (g : M) (s : Finset ι) (f : ι → ℤ) :
    g ^ (∑ i ∈ s, f i) = ∏ i ∈ s, g ^ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]

private lemma exists_prod_primeFactors_div_factorization {M : Type*} [CommGroup M]
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ c : ℕ → ℤ, ∀ g : M,
      g = ∏ p ∈ n.primeFactors, (g ^ (n / p ^ (n.factorization p))) ^ (c p) := by
  obtain ⟨c, hc⟩ := exists_sum_mul_eq_gcd n.primeFactors (fun p ↦ n / p ^ (n.factorization p))
  rw [finset_gcd_div_factorization_eq_one hn, Nat.cast_one] at hc
  refine ⟨c, fun g ↦ ?_⟩
  calc g = g ^ (1 : ℤ) := (zpow_one g).symm
    _ = g ^ (∑ p ∈ n.primeFactors, c p * ((n / p ^ (n.factorization p) : ℕ) : ℤ)) := by rw [hc]
    _ = ∏ p ∈ n.primeFactors, g ^ (c p * ((n / p ^ (n.factorization p) : ℕ) : ℤ)) :=
      zpow_sum_eq_prod g n.primeFactors _
    _ = ∏ p ∈ n.primeFactors, (g ^ (n / p ^ (n.factorization p))) ^ (c p) :=
      Finset.prod_congr rfl fun p _ ↦ by rw [mul_comm, zpow_mul, zpow_natCast]

private lemma iSup_map_powMonoidHom_primeFactors_eq {M : Type*} [CommGroup M]
    (G : Subgroup M) {n : ℕ} (hn : 2 ≤ n) :
    (⨆ p ∈ n.primeFactors, G.map (powMonoidHom (n / p ^ (n.factorization p)))) = G := by
  classical
  refine le_antisymm (iSup₂_le fun p _ _ ⟨g, hg, hgx⟩ ↦ ?_) fun g hg ↦ ?_
  · rw [← hgx, powMonoidHom_apply]; exact G.pow_mem hg _
  · obtain ⟨c, hc⟩ := exists_prod_primeFactors_div_factorization (M := M) hn
    rw [hc g]
    refine Subgroup.prod_mem _ fun p hp ↦ Subgroup.zpow_mem _ ?_ (c p)
    exact Subgroup.mem_iSup_of_mem p (Subgroup.mem_iSup_of_mem hp ⟨g, hg, rfl⟩)

private lemma finrank_biSup_eq_prod_of_prime_pow
    {L Kbar : Type*} [Field L] [Field Kbar] [Algebra L Kbar]
    (T : Finset ℕ) (F : ℕ → IntermediateField L Kbar)
    (hT : ∀ p ∈ T, p.Prime ∧ ∃ k : ℕ, Module.finrank L (F p) = p ^ k) :
    FiniteDimensional L ↥(⨆ p ∈ T, F p) ∧
      Module.finrank L ↥(⨆ p ∈ T, F p) = ∏ p ∈ T, Module.finrank L (F p) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have hbot : (⨆ p ∈ (∅ : Finset ℕ), F p) = ⊥ := by simp
    rw [hbot, Finset.prod_empty]; exact ⟨inferInstance, IntermediateField.finrank_bot⟩
  | @insert p T hp ih =>
    have hp_spec := hT p (Finset.mem_insert_self p T)
    have ih' := ih fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
    obtain ⟨kp, hkp⟩ := hp_spec.2
    have hfin_p : FiniteDimensional L (F p) :=
      Module.finite_of_finrank_pos (by rw [hkp]; exact pow_pos hp_spec.1.pos kp)
    have hfin_T : FiniteDimensional L ↥(⨆ q ∈ T, F q) := ih'.1
    have hsup_eq : (⨆ q ∈ insert p T, F q) = F p ⊔ (⨆ q ∈ T, F q) := by
      simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
    rw [hsup_eq, Finset.prod_insert hp]
    refine ⟨(F p).finiteDimensional_sup (⨆ q ∈ T, F q), ?_⟩
    have hdvd1 : Module.finrank L (F p) ∣ Module.finrank L ↥(F p ⊔ ⨆ q ∈ T, F q) :=
      IntermediateField.finrank_dvd_of_le_right le_sup_left
    have hdvd2 : Module.finrank L ↥(⨆ q ∈ T, F q) ∣ Module.finrank L ↥(F p ⊔ ⨆ q ∈ T, F q) :=
      IntermediateField.finrank_dvd_of_le_right le_sup_right
    have hcop : Nat.Coprime (Module.finrank L (F p)) (Module.finrank L ↥(⨆ q ∈ T, F q)) := by
      rw [hkp, ih'.2]
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hq_spec := hT q (Finset.mem_insert_of_mem hq)
      obtain ⟨kq, hkq⟩ := hq_spec.2
      rw [hkq]; exact ((Nat.coprime_primes hp_spec.1 hq_spec.1).mpr (fun h ↦ hp (h ▸ hq))).pow kp kq
    have hle : Module.finrank L (F p) * Module.finrank L ↥(⨆ q ∈ T, F q) ≤
        Module.finrank L ↥(F p ⊔ ⨆ q ∈ T, F q) :=
      Nat.le_of_dvd Module.finrank_pos (hcop.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2)
    rw [le_antisymm (IntermediateField.finrank_sup_le (F p) (⨆ q ∈ T, F q)) hle, ih'.2]

end PrimePowerHelpers

/-- The radical field `K(G)` equals the compositum `⨆ p ∈ n.primeFactors, K(G_p)` where
`G_p = G.map (powMonoidHom (n / p ^ (n.factorization p)))`. -/
theorem adjoinRadicalField_iSup_primeFactors
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) {n : ℕ} (hn : 2 ≤ n) :
    (⨆ p ∈ n.primeFactors,
        adjoinRadicalField K Kbar (G.map (powMonoidHom (n / p ^ (n.factorization p))))) =
      adjoinRadicalField K Kbar G := by
  refine le_antisymm (iSup₂_le fun p _ ↦ adjoinRadicalField_mono ?_)
    (adjoinRadicalField_le_iff.mpr fun g hg ↦ ?_)
  · rintro _ ⟨g, hg, hgx⟩; rw [← hgx, powMonoidHom_apply]; exact G.pow_mem hg _
  · set F := ⨆ p ∈ n.primeFactors,
      adjoinRadicalField K Kbar (G.map (powMonoidHom (n / p ^ (n.factorization p))))
    let U : Subgroup Kbarˣ :=
      { carrier := {x : Kbarˣ | (x : Kbar) ∈ F}
        one_mem' := F.one_mem
        mul_mem' := fun hx hy ↦ F.mul_mem hx hy
        inv_mem' := fun {x} hx ↦ by simpa using F.inv_mem hx }
    have hGU : G ≤ U := by
      rw [← iSup_map_powMonoidHom_primeFactors_eq G hn]
      refine iSup₂_le fun p hp x hx ↦ ?_
      exact (le_iSup₂ (f := fun q (_ : q ∈ n.primeFactors) ↦
        adjoinRadicalField K Kbar (G.map (powMonoidHom (n / q ^ (n.factorization q))))) p hp)
        (coe_mem_adjoinRadicalField hx)
    exact hGU hg

end Algebra

namespace Subgroup

/-- **Prime-power decomposition of the radical group index**: for `n ≥ 2` with `G^n ≤ Kˣ`,
setting `G_p = G.map (powMonoidHom (n / p ^ (n.factorization p)))`, we have
`|GKˣ : Kˣ| = ∏ p ∈ n.primeFactors, |G_p Kˣ : Kˣ|`. -/
theorem relIndex_radicalGroup_eq_prod_primeFactors
    (K Kbar : Type*) [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) {n : ℕ} (hn : 2 ≤ n)
    (hpow : ∀ g ∈ G, g ^ n ∈ baseUnitsSubgroup K Kbar) :
    (baseUnitsSubgroup K Kbar).relIndex (radicalGroup K Kbar G) =
      ∏ p ∈ n.primeFactors,
        (baseUnitsSubgroup K Kbar).relIndex
          (radicalGroup K Kbar (G.map (powMonoidHom (n / p ^ (n.factorization p))))) := by
  classical
  set B := baseUnitsSubgroup K Kbar; set H := radicalGroup K Kbar G
  let nP : ℕ → ℕ := fun p ↦ n / p ^ (n.factorization p)
  let Gp : ℕ → Subgroup Kbarˣ := fun p ↦ G.map (powMonoidHom (nP p))
  let Hp : ℕ → Subgroup Kbarˣ := fun p ↦ radicalGroup K Kbar (Gp p)
  have hGp_le : ∀ p, Gp p ≤ G := by
    rintro p _ ⟨g, hg, hgx⟩; rw [← hgx, powMonoidHom_apply]; exact G.pow_mem hg _
  have hHp_le : ∀ p, Hp p ≤ H := fun p ↦ radicalGroup_mono (hGp_le p)
  set Q := H ⧸ B.subgroupOf H; set π := QuotientGroup.mk' (B.subgroupOf H)
  let M : ↥n.primeFactors → Subgroup Q := fun p ↦ ((Hp p.1).subgroupOf H).map π
  have hiSup_M : (⨆ p : ↥n.primeFactors, M p) = ⊤ := by
    rw [Subgroup.eq_top_iff']; intro q
    induction q using QuotientGroup.induction_on with | H x =>
    obtain ⟨g, hg, b, hb, hgb⟩ := mem_radicalGroup_iff.mp x.2
    obtain ⟨c, hc⟩ := exists_prod_primeFactors_div_factorization (M := Kbarˣ) hn
    have hx_eq : x = ⟨g, le_radicalGroup K Kbar G hg⟩ *
        ⟨b, baseUnitsSubgroup_le_radicalGroup K Kbar G hb⟩ := Subtype.ext hgb.symm
    have hb_ker : π ⟨b, baseUnitsSubgroup_le_radicalGroup K Kbar G hb⟩ = 1 := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]; exact hb
    have hπx : π x = ∏ p ∈ n.primeFactors,
        π ⟨(g ^ nP p) ^ (c p), le_radicalGroup K Kbar G (G.zpow_mem (G.pow_mem hg _) _)⟩ := by
      rw [hx_eq, map_mul, hb_ker, mul_one]
      have hg_sub : (⟨g, le_radicalGroup K Kbar G hg⟩ : H) =
          ∏ p ∈ n.primeFactors,
            ⟨(g ^ nP p) ^ (c p), le_radicalGroup K Kbar G (G.zpow_mem (G.pow_mem hg _) _)⟩ := by
        ext; simpa [nP] using congrArg Units.val (hc g)
      rw [hg_sub, map_prod]
    change π x ∈ ⨆ p : ↥n.primeFactors, M p; rw [hπx]
    refine Subgroup.prod_mem _ fun p hp ↦ ?_
    refine (le_iSup M ⟨p, hp⟩) ⟨⟨(g ^ nP p) ^ (c p), _⟩, Subgroup.mem_subgroupOf.mpr ?_, rfl⟩
    exact le_radicalGroup K Kbar (Gp p) ((Gp p).zpow_mem ⟨g, hg, rfl⟩ _)
  have hpow_M : ∀ (p : ↥n.primeFactors) (x : Q),
      x ∈ M p → x ^ (p.1 ^ (n.factorization p.1)) = 1 := by
    intro p x hx; obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    obtain ⟨u, hu, b, hb, hub⟩ := mem_radicalGroup_iff.mp (Subgroup.mem_subgroupOf.mp hy)
    obtain ⟨g, hg, hgu⟩ := Subgroup.mem_map.mp hu
    have hy_pow : (y : Kbarˣ) ^ (p.1 ^ (n.factorization p.1)) =
        g ^ n * b ^ (p.1 ^ (n.factorization p.1)) := by
      rw [← hub, mul_pow, ← hgu, powMonoidHom_apply, ← pow_mul,
        Nat.div_mul_cancel (Nat.ordProj_dvd n p.1)]
    change (y : Kbarˣ) ^ (p.1 ^ (n.factorization p.1)) ∈ B
    rw [hy_pow]; exact B.mul_mem (hpow g hg) (B.pow_mem hb _)
  have hindep : iSupIndep M := by
    intro p N hMp hN x hxN; rw [Subgroup.mem_bot]
    set E := ∏ q ∈ n.primeFactors.erase p.1, q ^ (n.factorization q)
    have hKE : (⨆ q ≠ p, M q) ≤ (powMonoidHom E : Q →* Q).ker := by
      refine iSup₂_le fun q hqp z hz ↦ ?_
      rw [MonoidHom.mem_ker, powMonoidHom_apply]
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun r ↦ r ^ (n.factorization r))
        (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hqp, q.2⟩)
      dsimp [E]; rw [hm, pow_mul, hpow_M q z hz, one_pow]
    have hx_pow2 : x ^ E = 1 := by
      have hx_ker := hKE (hN hxN); simpa [MonoidHom.mem_ker, powMonoidHom_apply] using hx_ker
    have hcop : Nat.Coprime (p.1 ^ (n.factorization p.1)) E := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.2)
        (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2)).mpr
        (Finset.mem_erase.mp hq).1.symm).pow _ _
    have hord_dvd : orderOf x ∣ Nat.gcd (p.1 ^ (n.factorization p.1)) E :=
      Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr (hpow_M p x (hMp hxN)))
        (orderOf_dvd_iff_pow_eq_one.mpr hx_pow2)
    rw [hcop, Nat.dvd_one] at hord_dvd; exact orderOf_eq_one_iff.mp hord_dvd
  have hcomm : Pairwise fun p q : ↥n.primeFactors ↦
      ∀ x y : Q, x ∈ M p → y ∈ M q → Commute x y := fun _ _ _ x y _ _ ↦ Commute.all x y
  let eProd : (∀ p : ↥n.primeFactors, M p) ≃* Q :=
    MulEquiv.ofBijective (Subgroup.noncommPiCoprod hcomm)
      ⟨Subgroup.injective_noncommPiCoprod_of_iSupIndep hindep,
        MonoidHom.range_eq_top.mp (Subgroup.noncommPiCoprod_range.trans hiSup_M)⟩
  have hcomp : ∀ p : ↥n.primeFactors, Nonempty ((Hp p.1 ⧸ B.subgroupOf (Hp p.1)) ≃* M p) := by
    intro p; let φ : Hp p.1 →* Q := π.comp (Subgroup.inclusion (hHp_le p.1))
    have hrange : φ.range = M p := by
      ext z; constructor
      · rintro ⟨⟨a, ha⟩, rfl⟩; exact ⟨⟨a, hHp_le p.1 ha⟩, ha, rfl⟩
      · rintro ⟨⟨a, _⟩, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩
    have hker : φ.ker = B.subgroupOf (Hp p.1) := by
      ext ⟨a, ha⟩
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]; rfl
    exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      ((QuotientGroup.quotientKerEquivRange φ).trans (MulEquiv.subgroupCongr hrange))⟩
  have hcard_Q : B.relIndex H = Nat.card Q := (Subgroup.index_eq_card _).symm
  rw [hcard_Q, ← Nat.card_congr eProd.toEquiv, Nat.card_pi]
  have hcard_M : ∀ p : ↥n.primeFactors, Nat.card (M p) = B.relIndex (Hp p.1) := by
    intro p; obtain ⟨ep⟩ := hcomp p
    rw [Subgroup.relIndex, Subgroup.index_eq_card]; exact (Nat.card_congr ep.toEquiv).symm
  simp_rw [hcard_M]; exact Finset.prod_coe_sort n.primeFactors (fun p ↦ B.relIndex (Hp p))

end Subgroup

namespace IntermediateField

/-- **Prime-power decomposition of radical extension degrees**: for `n ≥ 2`, setting
`G_p = G.map (powMonoidHom (n / p ^ (n.factorization p)))`, if for every `p ∈ n.primeFactors`
there exists `k` with `[L(G_p) : L] = p ^ k` (for an intermediate field
`L : IntermediateField K Kbar`), then `[L(G) : L] = ∏ p ∈ n.primeFactors, [L(G_p) : L]`. -/
theorem finrank_adjoin_radical_eq_prod_primeFactors
    {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    (G : Subgroup Kbarˣ) {n : ℕ} (hn : 2 ≤ n) (L : IntermediateField K Kbar)
    (hpk : ∀ p ∈ n.primeFactors, ∃ k : ℕ,
      Module.finrank L
        (adjoinRadicalField L Kbar
          (G.map (powMonoidHom (n / p ^ (n.factorization p))))) = p ^ k) :
    Module.finrank L (adjoinRadicalField L Kbar G) =
      ∏ p ∈ n.primeFactors,
        Module.finrank L
          (adjoinRadicalField L Kbar
            (G.map (powMonoidHom (n / p ^ (n.factorization p))))) := by
  rw [← adjoinRadicalField_iSup_primeFactors L Kbar G hn]
  exact (finrank_biSup_eq_prod_of_prime_pow n.primeFactors
    (fun p ↦ adjoinRadicalField L Kbar (G.map (powMonoidHom (n / p ^ (n.factorization p)))))
    fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp, hpk p hp⟩).2

end IntermediateField

end PaperLib

end
