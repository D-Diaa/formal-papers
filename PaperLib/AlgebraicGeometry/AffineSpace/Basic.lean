module

public import PaperLib.AlgebraicGeometry.AffineSpace.Relative.Straightening
public import TauCeti.AlgebraicGeometry.Scheme.CohenMacaulay

import PaperLib.AlgebraicGeometry.Scheme.ComponentDecomposition.Basic
import PaperLib.AlgebraicGeometry.Scheme.ComponentDecomposition.Unibranch
import PaperLib.AlgebraicGeometry.Scheme.ComponentDecomposition.Witnesses
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.CohenMacaulay
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent
import TauCeti.RingTheory.MvPolynomial.IntegrallyClosed
import TauCeti.RingTheory.MvPolynomial.Noetherian

/-!
# Global Regular Functions, Units, Flatness, Permanence, and Krull Dimension of Affine Spaces

For `n : Type u` and `S : Scheme.{u}`, we establish: (1) `globalPolyRingHom n S` is natural in base
change and reindexing, retracted by `coordSection` (splitting `(𝔸(n; S) ↘ S).appTop`), injective on
all schemes, and bijective on affine bases (`globalPolyRingEquivOfIsAffine`), affine open preimages
(`preimageSectionsRingEquiv`), and QCQS schemes (`globalPolyRingEquiv`); (2) over `[IsReduced S]`,
unit pullback gives `globalUnitsMulEquiv` and `preimageUnitsMulEquiv`, failing over `ZMod 4`; and
(3) `𝔸(n; S) ↘ S` is flat for all `n`, Noetherian/normal/Cohen–Macaulay/regular properties ascend
and descend, and `topologicalKrullDim 𝔸(n; S) = topologicalKrullDim S + Nat.card n` on nonempty
locally Noetherian bases for finite `n` (`⊥` when `IsEmpty S`, `⊤` when `Infinite n`).

## Main declarations

* `AlgebraicGeometry.AffineSpace.preimageIso`, `globalPolyRingHom`,
  `globalPolyRingEquivOfIsAffine`, `preimageSectionsRingEquiv`, `globalPolyRingEquiv`
* `AlgebraicGeometry.AffineSpace.bijective_unitsMap_over_appTop`, `globalUnitsMulEquiv`,
  `preimageUnitsMulEquiv`, `not_surjective_unitsMap_over_appTop_Spec_zmod_four`
* `AlgebraicGeometry.AffineSpace.flat_over`, `isLocallyNoetherian_iff`,
  `isNoetherian_iff_of_finite`, `isNormalScheme_iff_of_isLocallyNoetherian`,
  `isNormalScheme_iff_of_isIntegral`, `isCohenMacaulay_iff`, `isRegular_iff`,
  `topologicalKrullDim_eq`, `topologicalKrullDim_of_isEmpty`, `topologicalKrullDim_of_infinite`
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry.AffineSpace

namespace AlgebraicGeometry.AffineSpace

universe u

private noncomputable def appTopRingEquiv {X Y : Scheme.{u}} (e : X ≅ Y) : Γ(Y, ⊤) ≃+* Γ(X, ⊤) :=
  { toFun := e.hom.appTop, invFun := e.inv.appTop
    left_inv s := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.inv_hom_id, Scheme.Hom.id_appTop,
        CommRingCat.id_apply]
    right_inv s := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.hom_inv_id, Scheme.Hom.id_appTop,
        CommRingCat.id_apply]
    map_mul' := map_mul e.hom.appTop.hom, map_add' := map_add e.hom.appTop.hom }

private lemma mvPoly_ringHom_ext {n R A : Type*} [CommSemiring R] [CommSemiring A]
    {f g : MvPolynomial n R →+* A} (hC : ∀ r : R, f (MvPolynomial.C r) = g (MvPolynomial.C r))
    (hX : ∀ i : n, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g :=
  MvPolynomial.ringHom_ext' (RingHom.ext hC) hX

private lemma ι_appLE_self_top {X : Scheme.{u}} (U : X.Opens) :
    U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl

private lemma ι_appTop_comp_topIso_hom {X : Scheme.{u}} (U : X.Opens) :
    U.ι.appTop ≫ U.topIso.hom = X.presheaf.map (homOfLE le_top).op := by
  rw [← Iso.eq_comp_inv, ← ι_appLE_self_top, Scheme.Hom.map_appLE, Scheme.Hom.appTop,
    Scheme.Hom.app_eq_appLE]; rfl

private lemma morphismRestrict_appTop_comp_topIso_hom {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Y.Opens) : (f ∣_ V).appTop ≫ (f ⁻¹ᵁ V).topIso.hom = V.topIso.hom ≫ f.app V := by
  rw [← Iso.inv_comp_eq, ← cancel_mono (f ⁻¹ᵁ V).topIso.inv, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, ← ι_appLE_self_top V, ← ι_appLE_self_top (f ⁻¹ᵁ V),
    Scheme.Hom.app_eq_appLE f, Scheme.Hom.appLE_comp_appLE]
  have hcongr : ∀ {g₁ g₂ : ((f ⁻¹ᵁ V : X.Opens) : Scheme.{u}) ⟶ Y} (hg : g₁ = g₂)
      (e₁ : ⊤ ≤ g₁ ⁻¹ᵁ V) (e₂ : ⊤ ≤ g₂ ⁻¹ᵁ V), g₁.appLE V ⊤ e₁ = g₂.appLE V ⊤ e₂ := by
    rintro g₁ _ rfl _ _; rfl
  exact ((congrArg (V.ι.appLE V ⊤ (by simp) ≫ ·)
    (Scheme.Hom.appLE_eq_app (f ∣_ V) (U := ⊤)).symm).trans
      (Scheme.Hom.appLE_comp_appLE (f ∣_ V) V.ι V ⊤ ⊤ (by simp) le_top)).trans
        (hcongr (morphismRestrict_ι f V) _ _)

/-- Canonical scheme isomorphism identifying the open preimage `(𝔸(n; S) ↘ S) ⁻¹ᵁ V` over an open
subset `V : S.Opens` with `𝔸(n; (V : Scheme.{u}))`. -/
noncomputable def preimageIso (n : Type u) {S : Scheme.{u}} (V : S.Opens) :
    ((𝔸(n; S) ↘ S) ⁻¹ᵁ V : Scheme.{u}) ≅ 𝔸(n; V) :=
  ((isPullback_morphismRestrict (𝔸(n; S) ↘ S) V).flip).isoIsPullback _ _ (isPullback_map V.ι)

theorem preimageIso_def (n : Type u) {S : Scheme.{u}} (V : S.Opens) :
    preimageIso n V =
      ((isPullback_morphismRestrict (𝔸(n; S) ↘ S) V).flip).isoIsPullback _ _
        (isPullback_map V.ι) := by rfl

@[reassoc (attr := simp)]
theorem preimageIso_hom_map_ι (n : Type u) {S : Scheme.{u}} (V : S.Opens) :
    (preimageIso n V).hom ≫ map n V.ι = ((𝔸(n; S) ↘ S) ⁻¹ᵁ V).ι :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

@[reassoc (attr := simp)]
theorem preimageIso_hom_over (n : Type u) {S : Scheme.{u}} (V : S.Opens) :
    (preimageIso n V).hom ≫ (𝔸(n; (V : Scheme.{u})) ↘ (V : Scheme.{u})) = (𝔸(n; S) ↘ S) ∣_ V :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

@[reassoc (attr := simp)]
theorem preimageIso_inv_ι (n : Type u) {S : Scheme.{u}} (V : S.Opens) :
    (preimageIso n V).inv ≫ ((𝔸(n; S) ↘ S) ⁻¹ᵁ V).ι = map n V.ι := by
  rw [← preimageIso_hom_map_ι, Iso.inv_hom_id_assoc]

@[reassoc (attr := simp)]
theorem preimageIso_inv_morphismRestrict (n : Type u) {S : Scheme.{u}} (V : S.Opens) :
    (preimageIso n V).inv ≫ ((𝔸(n; S) ↘ S) ∣_ V) = 𝔸(n; (V : Scheme.{u})) ↘ (V : Scheme.{u}) := by
  rw [← preimageIso_hom_over, Iso.inv_hom_id_assoc]

/-! ### 1. Global Polynomial Comparison, Naturality, and Base Isomorphisms -/

section GlobalPoly

/-- Global polynomial evaluation `MvPolynomial n Γ(S, ⊤) →+* Γ(𝔸(n; S), ⊤)`. -/
noncomputable def globalPolyRingHom (n : Type u) (S : Scheme.{u}) :
    MvPolynomial n Γ(S, ⊤) →+* Γ(𝔸(n; S), ⊤) :=
  MvPolynomial.eval₂Hom ((𝔸(n; S) ↘ S).appTop).hom (coord S)

lemma globalPolyRingHom_def (n : Type u) (S : Scheme.{u}) :
    globalPolyRingHom n S = MvPolynomial.eval₂Hom ((𝔸(n; S) ↘ S).appTop).hom (coord S) := by rfl

/-- `globalPolyRingHom n S` sends constant polynomials `C r` to `(𝔸(n; S) ↘ S).appTop r`. -/
@[simp, grind =] theorem globalPolyRingHom_C (n : Type u) (S : Scheme.{u}) (r : Γ(S, ⊤)) :
    globalPolyRingHom n S (MvPolynomial.C r) = (𝔸(n; S) ↘ S).appTop r := by
  rw [globalPolyRingHom_def, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]

@[simp] theorem globalPolyRingHom_comp_C (n : Type u) (S : Scheme.{u}) :
    (globalPolyRingHom n S).comp MvPolynomial.C = (𝔸(n; S) ↘ S).appTop.hom :=
  RingHom.ext (globalPolyRingHom_C n S)

/-- `globalPolyRingHom n S` sends the `i`-th indeterminate `X i` to `coord S i`. -/
@[simp, grind =] theorem globalPolyRingHom_X (n : Type u) (S : Scheme.{u}) (i : n) :
    globalPolyRingHom n S (MvPolynomial.X i) = coord S i := by
  rw [globalPolyRingHom_def, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

/-- `globalPolyRingHom n S` is uniquely determined by its values on `C r` and `X i`. -/
theorem eq_globalPolyRingHom_of_C_of_X {n : Type u} {S : Scheme.{u}}
    (φ : MvPolynomial n Γ(S, ⊤) →+* Γ(𝔸(n; S), ⊤))
    (hC : ∀ r : Γ(S, ⊤), φ (MvPolynomial.C r) = (𝔸(n; S) ↘ S).appTop r)
    (hX : ∀ i : n, φ (MvPolynomial.X i) = coord S i) : φ = globalPolyRingHom n S :=
  mvPoly_ringHom_ext (fun r ↦ (hC r).trans (globalPolyRingHom_C n S r).symm)
    fun i ↦ (hX i).trans (globalPolyRingHom_X n S i).symm

/-- Base-change naturality of `globalPolyRingHom` along `f : S ⟶ T`. -/
theorem map_appTop_comp_globalPolyRingHom (n : Type u) {S T : Scheme.{u}} (f : S ⟶ T) :
    (map n f).appTop.hom.comp (globalPolyRingHom n T) =
      (globalPolyRingHom n S).comp (MvPolynomial.map f.appTop.hom) :=
  mvPoly_ringHom_ext
    (fun r ↦ by
      simp only [RingHom.comp_apply, globalPolyRingHom_C, MvPolynomial.map_C]
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, map_over, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply])
    (fun i ↦ by simp)

@[simp] theorem map_appTop_globalPolyRingHom (n : Type u) {S T : Scheme.{u}} (f : S ⟶ T)
    (P : MvPolynomial n Γ(T, ⊤)) : (map n f).appTop (globalPolyRingHom n T P) =
      globalPolyRingHom n S (MvPolynomial.map f.appTop.hom P) :=
  RingHom.congr_fun (map_appTop_comp_globalPolyRingHom n f) P

/-- Variable-reindexing naturality of `globalPolyRingHom` along `α : m → n`. -/
theorem reindex_appTop_comp_globalPolyRingHom {m n : Type u} (α : m → n) (S : Scheme.{u}) :
    (reindex α S).appTop.hom.comp (globalPolyRingHom m S) =
      (globalPolyRingHom n S).comp (MvPolynomial.rename α).toRingHom :=
  mvPoly_ringHom_ext
    (fun r ↦ by
      simp only [RingHom.comp_apply, globalPolyRingHom_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.rename_C]
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, reindex_over])
    (fun j ↦ by simp)

@[simp] theorem reindex_appTop_globalPolyRingHom {m n : Type u} (α : m → n) (S : Scheme.{u})
    (P : MvPolynomial m Γ(S, ⊤)) : (reindex α S).appTop (globalPolyRingHom m S P) =
      globalPolyRingHom n S (MvPolynomial.rename α P) :=
  RingHom.congr_fun (reindex_appTop_comp_globalPolyRingHom α S) P

@[simp] theorem coordSection_appTop_over_appTop {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤))
    (r : Γ(S, ⊤)) : (coordSection v).appTop ((𝔸(n; S) ↘ S).appTop r) = r := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, coordSection_over, Scheme.Hom.id_appTop,
    CommRingCat.id_apply]

@[simp] theorem zeroSection_appTop_over_appTop (n : Type u) (S : Scheme.{u}) (r : Γ(S, ⊤)) :
    (zeroSection n S).appTop ((𝔸(n; S) ↘ S).appTop r) = r := by
  rw [zeroSection_def, coordSection_appTop_over_appTop]

/-- Pulling back `globalPolyRingHom n S` along `coordSection v` evaluates polynomials at `v`. -/
theorem coordSection_appTop_comp_globalPolyRingHom {n : Type u} {S : Scheme.{u}}
    (v : n → Γ(S, ⊤)) : (coordSection v).appTop.hom.comp (globalPolyRingHom n S) =
      MvPolynomial.eval v := mvPoly_ringHom_ext (fun r ↦ by simp) (fun i ↦ by simp)

@[simp] theorem coordSection_appTop_globalPolyRingHom {n : Type u} {S : Scheme.{u}}
    (v : n → Γ(S, ⊤)) (P : MvPolynomial n Γ(S, ⊤)) :
    (coordSection v).appTop (globalPolyRingHom n S P) = MvPolynomial.eval v P :=
  RingHom.congr_fun (coordSection_appTop_comp_globalPolyRingHom v) P

/-- Pulling back `globalPolyRingHom n S` along `zeroSection n S` extracts constant coefficients. -/
theorem zeroSection_appTop_comp_globalPolyRingHom (n : Type u) (S : Scheme.{u}) :
    (zeroSection n S).appTop.hom.comp (globalPolyRingHom n S) = MvPolynomial.constantCoeff := by
  rw [zeroSection_def, coordSection_appTop_comp_globalPolyRingHom]; ext r <;> simp

@[simp] theorem zeroSection_appTop_globalPolyRingHom (n : Type u) (S : Scheme.{u})
    (P : MvPolynomial n Γ(S, ⊤)) :
    (zeroSection n S).appTop (globalPolyRingHom n S P) = MvPolynomial.constantCoeff P :=
  RingHom.congr_fun (zeroSection_appTop_comp_globalPolyRingHom n S) P

/-- Every `coordSection v` induces a left inverse to `(𝔸(n; S) ↘ S).appTop.hom`. -/
theorem leftInverse_coordSection_appTop {n : Type u} {S : Scheme.{u}} (v : n → Γ(S, ⊤)) :
    Function.LeftInverse (coordSection v).appTop.hom (𝔸(n; S) ↘ S).appTop.hom :=
  coordSection_appTop_over_appTop v

/-- On every scheme `S` and index type `n`, global pullback `(𝔸(n; S) ↘ S).appTop` is injective. -/
theorem injective_over_appTop (n : Type u) (S : Scheme.{u}) :
    Function.Injective (𝔸(n; S) ↘ S).appTop :=
  (leftInverse_coordSection_appTop (0 : n → Γ(S, ⊤))).injective

section IsAffine

/-- Over any affine scheme `S` and index type `n`, `globalPolyRingHom n S` is bijective. -/
theorem bijective_globalPolyRingHom_of_isAffine (n : Type u) (S : Scheme.{u}) [IsAffine S] :
    Function.Bijective (globalPolyRingHom n S) := by
  let e := (Scheme.ΓSpecIso (.of (MvPolynomial n Γ(S, ⊤)))).commRingCatIsoToRingEquiv.symm.trans
    (appTopRingEquiv (isoOfIsAffine n S))
  have heq : (globalPolyRingHom n S : MvPolynomial n Γ(S, ⊤) → _) = e := funext fun P ↦ by
    have h := ConcreteCategory.congr_hom (isoOfIsAffine_hom_appTop (n := n) S)
      ((Scheme.ΓSpecIso (.of (MvPolynomial n Γ(S, ⊤)))).inv P)
    rwa [CommRingCat.comp_apply, Iso.inv_hom_id_apply, ConcreteCategory.hom_ofHom,
      ← globalPolyRingHom_def, eq_comm] at h
  exact heq ▸ e.bijective

variable (n : Type u) (S : Scheme.{u}) [IsAffine S]

/-- Ring isomorphism `MvPolynomial n Γ(S, ⊤) ≃+* Γ(𝔸(n; S), ⊤)` over an affine base `S`. -/
noncomputable def globalPolyRingEquivOfIsAffine : MvPolynomial n Γ(S, ⊤) ≃+* Γ(𝔸(n; S), ⊤) :=
  RingEquiv.ofBijective (globalPolyRingHom n S) (bijective_globalPolyRingHom_of_isAffine n S)

lemma globalPolyRingEquivOfIsAffine_def :
    (globalPolyRingEquivOfIsAffine n S).toRingHom = globalPolyRingHom n S := by rfl

@[simp, grind =] theorem globalPolyRingEquivOfIsAffine_apply (P : MvPolynomial n Γ(S, ⊤)) :
    globalPolyRingEquivOfIsAffine n S P = globalPolyRingHom n S P := by rfl

@[simp] theorem globalPolyRingEquivOfIsAffine_symm_globalPolyRingHom (P : MvPolynomial n Γ(S, ⊤)) :
    (globalPolyRingEquivOfIsAffine n S).symm (globalPolyRingHom n S P) = P :=
  (globalPolyRingEquivOfIsAffine n S).symm_apply_apply P

@[simp] theorem globalPolyRingHom_globalPolyRingEquivOfIsAffine_symm (g : Γ(𝔸(n; S), ⊤)) :
    globalPolyRingHom n S ((globalPolyRingEquivOfIsAffine n S).symm g) = g :=
  (globalPolyRingEquivOfIsAffine n S).apply_symm_apply g

@[simp] theorem globalPolyRingEquivOfIsAffine_symm_coord (i : n) :
    (globalPolyRingEquivOfIsAffine n S).symm (coord S i) = MvPolynomial.X i := by
  rw [← globalPolyRingHom_X n S i, globalPolyRingEquivOfIsAffine_symm_globalPolyRingHom]

@[simp] theorem globalPolyRingEquivOfIsAffine_symm_over_appTop (r : Γ(S, ⊤)) :
    (globalPolyRingEquivOfIsAffine n S).symm ((𝔸(n; S) ↘ S).appTop r) = MvPolynomial.C r := by
  rw [← globalPolyRingHom_C n S r, globalPolyRingEquivOfIsAffine_symm_globalPolyRingHom]

end IsAffine

private noncomputable def preimagePolyRingHom (n : Type u) {S : Scheme.{u}} (V : S.Opens) :
    MvPolynomial n Γ(S, V) →+* Γ(𝔸(n; S), (𝔸(n; S) ↘ S) ⁻¹ᵁ V) :=
  MvPolynomial.eval₂Hom ((𝔸(n; S) ↘ S).app V).hom
    (fun i ↦ 𝔸(n; S).presheaf.map (homOfLE le_top).op (coord S i))

private lemma preimageIso_comp_globalPolyRingHom (n : Type u) {S : Scheme.{u}} (V : S.Opens) :
    ((𝔸(n; S) ↘ S) ⁻¹ᵁ V).topIso.hom.hom.comp
        ((preimageIso n V).hom.appTop.hom.comp (globalPolyRingHom n (V : Scheme.{u}))) =
      (preimagePolyRingHom n V).comp (MvPolynomial.map V.topIso.hom.hom) :=
  mvPoly_ringHom_ext
    (fun r ↦ by
      simp only [RingHom.comp_apply, preimagePolyRingHom, globalPolyRingHom_C, MvPolynomial.map_C,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Category.assoc,
        ← Scheme.Hom.comp_appTop, preimageIso_hom_over, morphismRestrict_appTop_comp_topIso_hom,
        CommRingCat.comp_apply])
    (fun i ↦ by
      simp only [RingHom.comp_apply, preimagePolyRingHom, globalPolyRingHom_X, MvPolynomial.map_X,
        MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      have h := congrArg (fun f ↦ (((𝔸(n; S) ↘ S) ⁻¹ᵁ V).topIso.hom) (f.appTop (coord S i)))
        (preimageIso_hom_map_ι n V)
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_appTop_coord] at h
      rw [h, ← ConcreteCategory.comp_apply, ι_appTop_comp_topIso_hom])

section PreimageSections

variable (n : Type u) {S : Scheme.{u}} {U : S.Opens} (hU : IsAffineOpen U)

/-- Ring isomorphism `MvPolynomial n Γ(S, U) ≃+* Γ(𝔸(n; S), (𝔸(n; S) ↘ S) ⁻¹ᵁ U)` over an affine
open `U : S.Opens` (`hU : IsAffineOpen U`). -/
noncomputable def preimageSectionsRingEquiv :
    MvPolynomial n Γ(S, U) ≃+* Γ(𝔸(n; S), (𝔸(n; S) ↘ S) ⁻¹ᵁ U) :=
  let _ : IsAffine (U : Scheme.{u}) := hU
  RingEquiv.ofBijective (preimagePolyRingHom n U) (by
    let e₁ := MvPolynomial.mapEquiv n U.topIso.commRingCatIsoToRingEquiv.symm
    let e₃ := (appTopRingEquiv (preimageIso n U)).trans
      ((𝔸(n; S) ↘ S) ⁻¹ᵁ U).topIso.commRingCatIsoToRingEquiv
    have hcomp : (preimagePolyRingHom n U : MvPolynomial n Γ(S, U) → _) =
        e₃ ∘ globalPolyRingEquivOfIsAffine n (U : Scheme.{u}) ∘ e₁ := funext fun P ↦ by
      dsimp only [Function.comp_apply, e₁, e₃, MvPolynomial.mapEquiv_apply]
      have hQP : MvPolynomial.map U.topIso.hom.hom (MvPolynomial.map U.topIso.inv.hom P) = P := by
        rw [MvPolynomial.map_map, ← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id,
          MvPolynomial.map_id]
      exact (congrArg (preimagePolyRingHom n U) hQP.symm).trans
        (RingHom.congr_fun (preimageIso_comp_globalPolyRingHom n U) _).symm
    exact hcomp ▸ e₃.bijective.comp ((bijective_globalPolyRingHom_of_isAffine n _).comp
      e₁.bijective))

lemma preimageSectionsRingEquiv_def :
    (preimageSectionsRingEquiv n hU).toRingHom = MvPolynomial.eval₂Hom ((𝔸(n; S) ↘ S).app U).hom
      (fun i ↦ 𝔸(n; S).presheaf.map (homOfLE le_top).op (coord S i)) := by rfl

@[simp, grind =] theorem preimageSectionsRingEquiv_C (r : Γ(S, U)) :
    preimageSectionsRingEquiv n hU (MvPolynomial.C r) = ((𝔸(n; S) ↘ S).app U) r := by
  change preimagePolyRingHom n U (MvPolynomial.C r) = _
  simp only [preimagePolyRingHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]

@[simp] theorem preimageSectionsRingEquiv_comp_C :
    (↑(preimageSectionsRingEquiv n hU) : MvPolynomial n Γ(S, U) →+* _).comp MvPolynomial.C =
      ((𝔸(n; S) ↘ S).app U).hom := RingHom.ext (preimageSectionsRingEquiv_C n hU)

@[simp, grind =] theorem preimageSectionsRingEquiv_X (i : n) :
    preimageSectionsRingEquiv n hU (MvPolynomial.X i) =
      𝔸(n; S).presheaf.map (homOfLE le_top).op (coord S i) := by
  change preimagePolyRingHom n U (MvPolynomial.X i) = _
  simp only [preimagePolyRingHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

@[simp] theorem preimageSectionsRingEquiv_symm_app (r : Γ(S, U)) :
    (preimageSectionsRingEquiv n hU).symm (((𝔸(n; S) ↘ S).app U) r) = MvPolynomial.C r := by
  rw [← preimageSectionsRingEquiv_C n hU r, RingEquiv.symm_apply_apply]

/-- Compatibility of `preimageSectionsRingEquiv` with restriction from `⊤`. -/
theorem presheaf_map_globalPolyRingHom_eq_preimageSectionsRingEquiv (P : MvPolynomial n Γ(S, ⊤)) :
    𝔸(n; S).presheaf.map (homOfLE (le_top : (𝔸(n; S) ↘ S) ⁻¹ᵁ U ≤ ⊤)).op
        (globalPolyRingHom n S P) =
      preimageSectionsRingEquiv n hU
        (MvPolynomial.map (S.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom P) := by
  have hhom : (𝔸(n; S).presheaf.map (homOfLE (le_top : (𝔸(n; S) ↘ S) ⁻¹ᵁ U ≤ ⊤)).op).hom.comp
      (globalPolyRingHom n S) = (preimageSectionsRingEquiv n hU).toRingHom.comp
        (MvPolynomial.map (S.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom) :=
    mvPoly_ringHom_ext
      (fun r ↦ by
        change 𝔸(n; S).presheaf.map _ (globalPolyRingHom n S _) =
          preimageSectionsRingEquiv n hU (MvPolynomial.map _ _)
        rw [globalPolyRingHom_C, MvPolynomial.map_C, preimageSectionsRingEquiv_C]
        exact ConcreteCategory.congr_hom ((𝔸(n; S) ↘ S).naturality (homOfLE le_top).op).symm r)
      (fun i ↦ by simp)
  exact RingHom.congr_fun hhom P

end PreimageSections

/-- Compatibility of `preimageSectionsRingEquiv` across affine open inclusions `V ≤ U`. -/
theorem presheaf_map_preimageSectionsRingEquiv (n : Type u) {S : Scheme.{u}} {V U : S.Opens}
    (hV : IsAffineOpen V) (hU : IsAffineOpen U) (hVU : V ≤ U) (P : MvPolynomial n Γ(S, U)) :
    𝔸(n; S).presheaf.map (homOfLE ((𝔸(n; S) ↘ S).preimage_mono hVU)).op
        (preimageSectionsRingEquiv n hU P) =
      preimageSectionsRingEquiv n hV
        (MvPolynomial.map (S.presheaf.map (homOfLE hVU).op).hom P) := by
  have hhom : (𝔸(n; S).presheaf.map (homOfLE ((𝔸(n; S) ↘ S).preimage_mono hVU)).op).hom.comp
      (preimagePolyRingHom n U) =
        (preimagePolyRingHom n V).comp (MvPolynomial.map (S.presheaf.map (homOfLE hVU).op).hom) :=
    mvPoly_ringHom_ext
      (fun r ↦ by
        simp only [RingHom.comp_apply, preimagePolyRingHom, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_C, MvPolynomial.map_C, Scheme.Hom.app_eq_appLE]
        rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_map, ← ConcreteCategory.comp_apply,
          Scheme.Hom.map_appLE])
      (fun i ↦ by
        simp only [RingHom.comp_apply, preimagePolyRingHom, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, MvPolynomial.map_X, ← ConcreteCategory.comp_apply,
          ← 𝔸(n; S).presheaf.map_comp]; rfl)
  exact RingHom.congr_fun hhom P

/-- On every scheme `S` and for every index type `n`, `globalPolyRingHom n S` is injective. -/
theorem injective_globalPolyRingHom (n : Type u) (S : Scheme.{u}) :
    Function.Injective (globalPolyRingHom n S) := by
  rw [injective_iff_map_eq_zero]; intro P hP; ext m; change P.coeff m = 0
  refine S.eq_of_forall_affineOpens_map_eq fun U ↦ ?_
  have hres := presheaf_map_globalPolyRingHom_eq_preimageSectionsRingEquiv n U.2 P
  rw [hP, map_zero] at hres
  have hmap : MvPolynomial.map (S.presheaf.map (homOfLE (le_top : U.1 ≤ ⊤)).op).hom P = 0 :=
    (preimageSectionsRingEquiv n U.2).injective (by rw [← hres, map_zero])
  have hcoeff := congrArg (fun Q : MvPolynomial n Γ(S, U.1) ↦ Q.coeff m) hmap
  rw [MvPolynomial.coeff_map] at hcoeff; exact hcoeff.trans (map_zero _).symm

section QCQS

/-- Over any QCQS scheme `S` and index type `n`, `globalPolyRingHom n S` is bijective. -/
theorem bijective_globalPolyRingHom (n : Type u) (S : Scheme.{u})
    [CompactSpace S] [QuasiSeparatedSpace S] : Function.Bijective (globalPolyRingHom n S) := by
  refine ⟨injective_globalPolyRingHom n S, fun g ↦ ?_⟩
  classical
  obtain ⟨I, hI_fin, -, hU_cov⟩ :=
    Scheme.exists_finite_affineOpens_cover (U := (⊤ : S.Opens)) isCompact_univ
  let _ : Fintype I := Fintype.ofFinite I
  let P : ∀ i : I, MvPolynomial n Γ(S, i.1.1) := fun i ↦ (preimageSectionsRingEquiv n i.1.2).symm
    (𝔸(n; S).presheaf.map (homOfLE (le_top : (𝔸(n; S) ↘ S) ⁻¹ᵁ i.1.1 ≤ ⊤)).op g)
  have hP_overlap : ∀ (m : n →₀ ℕ) (i j : I),
      S.presheaf.map (homOfLE (inf_le_left : i.1.1 ⊓ j.1.1 ≤ i.1.1)).op ((P i).coeff m) =
        S.presheaf.map (homOfLE (inf_le_right : i.1.1 ⊓ j.1.1 ≤ j.1.1)).op ((P j).coeff m) := by
    intro m i j
    obtain ⟨J, -, hJ_le, hJ_cov⟩ := Scheme.exists_finite_affineOpens_cover (U := i.1.1 ⊓ j.1.1)
      (isQuasiSeparated_univ (i.1.1 : Set S) (j.1.1 : Set S) (Set.subset_univ _) i.1.1.isOpen
        i.1.2.isCompact (Set.subset_univ _) j.1.1.isOpen j.1.2.isCompact)
    refine S.sheaf.eq_of_locally_eq' (fun w : J ↦ (w.1 : S.Opens)) (i.1.1 ⊓ j.1.1)
      (fun w ↦ homOfLE (hJ_le w)) hJ_cov _ _ fun w ↦ ?_
    have heq : MvPolynomial.map (S.presheaf.map (homOfLE ((hJ_le w).trans inf_le_left)).op).hom
          (P i) =
        MvPolynomial.map (S.presheaf.map (homOfLE ((hJ_le w).trans inf_le_right)).op).hom (P j) :=
      (preimageSectionsRingEquiv n w.1.2).injective (by
        rw [← presheaf_map_preimageSectionsRingEquiv n w.1.2 i.1.2,
          ← presheaf_map_preimageSectionsRingEquiv n w.1.2 j.1.2,
          RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, ← ConcreteCategory.comp_apply,
          ← 𝔸(n; S).presheaf.map_comp, ← ConcreteCategory.comp_apply, ← 𝔸(n; S).presheaf.map_comp]
        rfl)
    have hcoeff := congrArg (fun Q : MvPolynomial n Γ(S, (w.1 : S.Opens)) ↦ Q.coeff m) heq
    simp only [MvPolynomial.coeff_map] at hcoeff
    change S.presheaf.map (homOfLE (hJ_le w)).op (S.presheaf.map _ ((P i).coeff m)) =
      S.presheaf.map (homOfLE (hJ_le w)).op (S.presheaf.map _ ((P j).coeff m))
    rw [← ConcreteCategory.comp_apply, ← S.presheaf.map_comp, ← op_comp,
      ← ConcreteCategory.comp_apply, ← S.presheaf.map_comp, ← op_comp]; exact hcoeff
  choose c hc using fun m : n →₀ ℕ ↦
    let ⟨c, hc, _⟩ := S.sheaf.existsUnique_gluing' (fun i : I ↦ i.1.1) ⊤ (fun _ ↦ homOfLE le_top)
      hU_cov (fun i ↦ (P i).coeff m) (hP_overlap m)
    (⟨c, hc⟩ : ∃ c : Γ(S, ⊤), ∀ i : I,
      S.presheaf.map (homOfLE (le_top : i.1.1 ≤ ⊤)).op c = (P i).coeff m)
  let supp : Finset (n →₀ ℕ) := Finset.univ.biUnion fun i : I ↦ (P i).support
  let P₀ : MvPolynomial n Γ(S, ⊤) := ∑ m ∈ supp, MvPolynomial.monomial m (c m)
  refine ⟨P₀, 𝔸(n; S).sheaf.eq_of_locally_eq' (fun i : I ↦ (𝔸(n; S) ↘ S) ⁻¹ᵁ i.1.1) ⊤
    (fun _ ↦ homOfLE le_top) (fun y _ ↦ by
      obtain ⟨i, hyi⟩ := Opens.mem_iSup.mp (hU_cov (Opens.mem_top ((𝔸(n; S) ↘ S) y)))
      exact Opens.mem_iSup.mpr ⟨i, hyi⟩) _ _ fun i ↦ ?_⟩
  change 𝔸(n; S).presheaf.map _ (globalPolyRingHom n S P₀) = 𝔸(n; S).presheaf.map _ g
  rw [presheaf_map_globalPolyRingHom_eq_preimageSectionsRingEquiv n i.1.2, show
    MvPolynomial.map (S.presheaf.map (homOfLE (le_top : i.1.1 ≤ ⊤)).op).hom P₀ = P i from by
      ext m; rw [MvPolynomial.coeff_map]
      change S.presheaf.map (homOfLE (le_top : i.1.1 ≤ ⊤)).op (P₀.coeff m) = (P i).coeff m
      simp only [P₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      by_cases hm : m ∈ supp
      · simp only [hm, ↓reduceIte, hc m i]
      · simp only [hm, ↓reduceIte, map_zero]
        exact (MvPolynomial.notMem_support_iff.mp fun hmi ↦
          hm (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmi⟩)).symm,
    RingEquiv.apply_symm_apply]

variable (n : Type u) (S : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S]

/-- Ring isomorphism `MvPolynomial n Γ(S, ⊤) ≃+* Γ(𝔸(n; S), ⊤)` over a QCQS base scheme `S`. -/
noncomputable def globalPolyRingEquiv : MvPolynomial n Γ(S, ⊤) ≃+* Γ(𝔸(n; S), ⊤) :=
  RingEquiv.ofBijective (globalPolyRingHom n S) (bijective_globalPolyRingHom n S)

lemma globalPolyRingEquiv_def :
    (globalPolyRingEquiv n S).toRingHom = globalPolyRingHom n S := by rfl

@[simp, grind =] theorem globalPolyRingEquiv_apply (P : MvPolynomial n Γ(S, ⊤)) :
    globalPolyRingEquiv n S P = globalPolyRingHom n S P := by rfl

@[simp] theorem globalPolyRingEquiv_symm_globalPolyRingHom (P : MvPolynomial n Γ(S, ⊤)) :
    (globalPolyRingEquiv n S).symm (globalPolyRingHom n S P) = P :=
  (globalPolyRingEquiv n S).symm_apply_apply P

@[simp] theorem globalPolyRingHom_globalPolyRingEquiv_symm (g : Γ(𝔸(n; S), ⊤)) :
    globalPolyRingHom n S ((globalPolyRingEquiv n S).symm g) = g :=
  (globalPolyRingEquiv n S).apply_symm_apply g

@[simp] theorem globalPolyRingEquiv_symm_coord (i : n) :
    (globalPolyRingEquiv n S).symm (coord S i) = MvPolynomial.X i := by
  rw [← globalPolyRingHom_X n S i, globalPolyRingEquiv_symm_globalPolyRingHom]

@[simp] theorem globalPolyRingEquiv_symm_over_appTop (r : Γ(S, ⊤)) :
    (globalPolyRingEquiv n S).symm ((𝔸(n; S) ↘ S).appTop r) = MvPolynomial.C r := by
  rw [← globalPolyRingHom_C n S r, globalPolyRingEquiv_symm_globalPolyRingHom]

end QCQS

end GlobalPoly

/-! ### 2. Global Units over Reduced Schemes and Non-Reduced Sharpness -/

section ReducedUnits

private lemma over_appTop_coordSection_appTop_unit_of_isAffine {n : Type u} {S : Scheme.{u}}
    [IsAffine S] [IsReduced S] (v : n → Γ(S, ⊤)) (u : Γ(𝔸(n; S), ⊤)ˣ) :
    (𝔸(n; S) ↘ S).appTop ((coordSection v).appTop (u : Γ(𝔸(n; S), ⊤))) = (u : Γ(𝔸(n; S), ⊤)) := by
  obtain ⟨r, -, hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp
    (Units.map (globalPolyRingEquivOfIsAffine n S).symm.toRingHom.toMonoidHom u).isUnit
  have hu : (u : Γ(𝔸(n; S), ⊤)) = (𝔸(n; S) ↘ S).appTop r :=
    (globalPolyRingHom_globalPolyRingEquivOfIsAffine_symm n S _).symm.trans
      ((congrArg (globalPolyRingHom n S) hr).trans (globalPolyRingHom_C n S r))
  rw [hu, coordSection_appTop_over_appTop]

/-- On any reduced scheme `S`, every global unit `u` on `𝔸(n; S)` equals
`(𝔸(n; S) ↘ S).appTop ((coordSection v).appTop u)`. -/
theorem over_appTop_coordSection_appTop_unit {n : Type u} {S : Scheme.{u}} [IsReduced S]
    (v : n → Γ(S, ⊤)) (u : Γ(𝔸(n; S), ⊤)ˣ) :
    (𝔸(n; S) ↘ S).appTop ((coordSection v).appTop (u : Γ(𝔸(n; S), ⊤))) = (u : Γ(𝔸(n; S), ⊤)) := by
  refine 𝔸(n; S).sheaf.eq_of_locally_eq' (fun U : S.affineOpens ↦ (𝔸(n; S) ↘ S) ⁻¹ᵁ U.1) ⊤
    (fun _ ↦ homOfLE le_top) (fun y _ ↦ by
      obtain ⟨U, hyU⟩ := Opens.mem_iSup.mp
        ((iSup_affineOpens_eq_top S).ge (Opens.mem_top ((𝔸(n; S) ↘ S) y)))
      exact Opens.mem_iSup.mpr ⟨U, hyU⟩) _ _ fun U ↦ ?_
  let _ : IsAffine (U.1 : Scheme.{u}) := U.2
  have hres (s : Γ(𝔸(n; S), ⊤)) :
      𝔸(n; S).sheaf.obj.map (homOfLE (le_top : (𝔸(n; S) ↘ S) ⁻¹ᵁ U.1 ≤ ⊤)).op s =
        (((𝔸(n; S) ↘ S) ⁻¹ᵁ U.1).topIso.hom)
          ((preimageIso n U.1).hom.appTop ((map n U.1.ι).appTop s)) := by
    change 𝔸(n; S).presheaf.map (homOfLE le_top).op s = _
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Category.assoc,
      ← Scheme.Hom.comp_appTop, preimageIso_hom_map_ι, ι_appTop_comp_topIso_hom]
  rw [hres, hres]; congr 2
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, map_over, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, ← CommRingCat.comp_apply (coordSection v).appTop,
    ← Scheme.Hom.comp_appTop, ← coordSection_map, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  exact over_appTop_coordSection_appTop_unit_of_isAffine (U.1.ι.appTop ∘ v)
    (Units.map (map n U.1.ι).appTop.hom.toMonoidHom u)

section IsReduced

variable (n : Type u) (S : Scheme.{u}) [IsReduced S]

/-- Multiplicative isomorphism `Γ(S, ⊤)ˣ ≃* Γ(𝔸(n; S), ⊤)ˣ` over any reduced scheme `S`. -/
noncomputable def globalUnitsMulEquiv : Γ(S, ⊤)ˣ ≃* Γ(𝔸(n; S), ⊤)ˣ where
  toFun := Units.map (𝔸(n; S) ↘ S).appTop.hom.toMonoidHom
  invFun := Units.map (zeroSection n S).appTop.hom.toMonoidHom
  left_inv u := Units.ext (zeroSection_appTop_over_appTop n S u)
  right_inv u := Units.ext (by
    change (𝔸(n; S) ↘ S).appTop ((zeroSection n S).appTop (u : Γ(𝔸(n; S), ⊤))) = u
    rw [zeroSection_def]; exact over_appTop_coordSection_appTop_unit 0 u)
  map_mul' := map_mul (Units.map (𝔸(n; S) ↘ S).appTop.hom.toMonoidHom)

/-- Over any reduced scheme `S`, global unit pullback along `𝔸(n; S) ↘ S` is bijective. -/
theorem bijective_unitsMap_over_appTop :
    Function.Bijective (Units.map (𝔸(n; S) ↘ S).appTop.hom.toMonoidHom) :=
  (globalUnitsMulEquiv n S).bijective

lemma globalUnitsMulEquiv_def :
    (globalUnitsMulEquiv n S).toMonoidHom = Units.map (↑(𝔸(n; S) ↘ S).appTop.hom) := by rfl

@[simp, grind =] theorem globalUnitsMulEquiv_apply (u : Γ(S, ⊤)ˣ) :
    globalUnitsMulEquiv n S u = Units.map (𝔸(n; S) ↘ S).appTop.hom.toMonoidHom u := by rfl

@[simp, grind =] theorem globalUnitsMulEquiv_symm_apply (u : Γ(𝔸(n; S), ⊤)ˣ) :
    (globalUnitsMulEquiv n S).symm u = Units.map (↑(zeroSection n S).appTop.hom) u := by rfl

variable {n S} in
/-- Unit pullback along `coordSection v` equals `(globalUnitsMulEquiv n S).symm`. -/
theorem unitsMap_coordSection_appTop_eq_symm (v : n → Γ(S, ⊤)) :
    Units.map (coordSection v).appTop.hom.toMonoidHom =
      (globalUnitsMulEquiv n S).symm.toMonoidHom := by
  ext u : 1; rw [MulEquiv.coe_toMonoidHom, globalUnitsMulEquiv_symm_apply]
  apply Units.ext; apply injective_over_appTop n S
  change (𝔸(n; S) ↘ S).appTop ((coordSection v).appTop (u : Γ(𝔸(n; S), ⊤))) =
    (𝔸(n; S) ↘ S).appTop ((zeroSection n S).appTop (u : Γ(𝔸(n; S), ⊤)))
  rw [zeroSection_def, over_appTop_coordSection_appTop_unit v u,
    over_appTop_coordSection_appTop_unit 0 u]

variable {n S} in
@[simp] theorem unitsMap_coordSection_appTop_apply (v : n → Γ(S, ⊤)) (u : Γ(𝔸(n; S), ⊤)ˣ) :
    Units.map (↑(coordSection v).appTop.hom) u = (globalUnitsMulEquiv n S).symm u :=
  DFunLike.congr_fun (unitsMap_coordSection_appTop_eq_symm v) u

variable {S} in
/-- Multiplicative isomorphism `Γ(S, V)ˣ ≃* Γ(𝔸(n; S), (𝔸(n; S) ↘ S) ⁻¹ᵁ V)ˣ` over any open `V`. -/
noncomputable def preimageUnitsMulEquiv (V : S.Opens) :
    Γ(S, V)ˣ ≃* Γ(𝔸(n; S), (𝔸(n; S) ↘ S) ⁻¹ᵁ V)ˣ :=
  MulEquiv.ofBijective (Units.map ((𝔸(n; S) ↘ S).app V).hom.toMonoidHom) (by
    let e₁ := Units.mapEquiv V.topIso.commRingCatIsoToRingEquiv.symm.toMulEquiv
    let e₃ := Units.mapEquiv ((appTopRingEquiv (preimageIso n V)).trans
      ((𝔸(n; S) ↘ S) ⁻¹ᵁ V).topIso.commRingCatIsoToRingEquiv).toMulEquiv
    have hcomp : (Units.map ((𝔸(n; S) ↘ S).app V).hom.toMonoidHom : Γ(S, V)ˣ → _) =
        e₃ ∘ globalUnitsMulEquiv n (V : Scheme.{u}) ∘ e₁ := funext fun u ↦ Units.ext (by
      dsimp only [Function.comp_apply, e₁, e₃]
      change ((𝔸(n; S) ↘ S).app V) u = (((𝔸(n; S) ↘ S) ⁻¹ᵁ V).topIso.hom)
        ((preimageIso n V).hom.appTop
          ((𝔸(n; (V : Scheme.{u})) ↘ (V : Scheme.{u})).appTop (V.topIso.inv u)))
      rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Category.assoc,
        ← Scheme.Hom.comp_appTop, preimageIso_hom_over, morphismRestrict_appTop_comp_topIso_hom,
        CommRingCat.comp_apply, Iso.inv_hom_id_apply])
    exact hcomp ▸ e₃.bijective.comp ((bijective_unitsMap_over_appTop n _).comp e₁.bijective))

variable {S} in
lemma preimageUnitsMulEquiv_def (V : S.Opens) :
    (preimageUnitsMulEquiv n V).toMonoidHom =
      Units.map ((𝔸(n; S) ↘ S).app V).hom.toMonoidHom := by rfl

variable {S} in
@[simp, grind =] theorem preimageUnitsMulEquiv_apply (V : S.Opens) (u : Γ(S, V)ˣ) :
    preimageUnitsMulEquiv n V u = Units.map ((𝔸(n; S) ↘ S).app V).hom.toMonoidHom u := by rfl

variable {S} in
@[simp] theorem preimageUnitsMulEquiv_symm_unitsMap (V : S.Opens) (u : Γ(S, V)ˣ) :
    (preimageUnitsMulEquiv n V).symm (Units.map (↑((𝔸(n; S) ↘ S).app V).hom) u) = u :=
  (preimageUnitsMulEquiv n V).symm_apply_apply u

end IsReduced

/-- If `ε ^ 2 = 0` in `R`, `1 + C ε * X i₀` is a unit in `MvPolynomial n R`. -/
theorem isUnit_one_add_C_mul_X_of_sq_eq_zero {R n : Type*} [CommRing R] {ε : R}
    (hε : ε ^ 2 = 0) (i₀ : n) :
    IsUnit (1 + MvPolynomial.C ε * MvPolynomial.X i₀ : MvPolynomial n R) :=
  IsUnit.of_mul_eq_one (1 - MvPolynomial.C ε * MvPolynomial.X i₀) (by
    calc (1 + MvPolynomial.C ε * MvPolynomial.X i₀) * (1 - MvPolynomial.C ε * MvPolynomial.X i₀)
        = 1 - MvPolynomial.C (ε ^ 2) * MvPolynomial.X i₀ ^ 2 := by rw [map_pow]; ring
      _ = 1 := by simp [hε])

/-- If `ε ≠ 0` in `R`, `1 + C ε * X i₀` does not lie in `Set.range MvPolynomial.C`. -/
theorem one_add_C_mul_X_notMem_range_C {R n : Type*} [CommRing R] {ε : R} (hε : ε ≠ 0) (i₀ : n) :
    (1 + MvPolynomial.C ε * MvPolynomial.X i₀ : MvPolynomial n R) ∉
      Set.range (MvPolynomial.C : R →+* MvPolynomial n R) := by
  rintro ⟨r, hr⟩
  have hr1 : r = 1 := by simpa using congrArg MvPolynomial.constantCoeff hr
  rw [hr1, map_one] at hr
  have hcoeff := congrArg (fun P : MvPolynomial n R ↦ P.coeff (Finsupp.single i₀ 1))
    (add_eq_left.mp hr.symm)
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_same, mul_one] at hcoeff; exact hε hcoeff

/-- `𝔸(ULift (Fin 1); Spec (.of (ZMod 4)))` is nontrivial. -/
instance instNontrivialAffineLineSpecZModFour :
    Nontrivial 𝔸(ULift.{0} (Fin 1); Spec (.of (ZMod 4))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e := (SpecIso (ULift.{0} (Fin 1)) (.of (ZMod 4))).inv.homeomorph
  let π : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  let ev (c : ULift.{0} (Fin 1) → ZMod 4) := π.comp (MvPolynomial.eval c)
  refine ⟨⟨e ⟨RingHom.ker (ev 0), RingHom.ker_isPrime _⟩,
    e ⟨RingHom.ker (ev 1), RingHom.ker_isPrime _⟩, fun h ↦ ?_⟩⟩
  have hmem : MvPolynomial.X (ULift.up (0 : Fin 1)) ∈
      (⟨RingHom.ker (ev 0), RingHom.ker_isPrime _⟩ : PrimeSpectrum _).asIdeal := by
    change (ev 0) (MvPolynomial.X (ULift.up 0)) = 0; simp [ev]
  rw [e.injective h] at hmem
  change (ev 1) (MvPolynomial.X (ULift.up 0)) = 0 at hmem; simp [ev, π] at hmem

/-- `Spec (.of (ZMod 4))` is not a reduced scheme. -/
theorem not_isReduced_Spec_zmod_four : ¬ IsReduced (Spec (.of (ZMod 4))) := by
  rw [affine_isReduced_iff]; intro _
  have hnil : IsNilpotent (2 : CommRingCat.of (ZMod 4)) := ⟨2, by decide⟩
  exact absurd hnil.eq_zero (by decide)

/-- Over `Spec (.of (ZMod 4))`, global unit pullback on `𝔸(ULift (Fin 1); Spec (.of (ZMod 4)))` is
not surjective. -/
theorem not_surjective_unitsMap_over_appTop_Spec_zmod_four :
    ¬ Function.Surjective (Units.map
      (𝔸(ULift.{0} (Fin 1); Spec (.of (ZMod 4))) ↘ Spec (.of (ZMod 4))).appTop.hom.toMonoidHom) :=
  fun hsurj ↦ by
    let S := Spec (.of (ZMod 4))
    let e := (Scheme.ΓSpecIso (.of (ZMod 4))).commRingCatIsoToRingEquiv.symm
    have hε_ne : e (2 : ZMod 4) ≠ 0 := by rw [Ne, RingEquiv.map_eq_zero_iff]; decide
    have hε_sq : e (2 : ZMod 4) ^ 2 = 0 := by
      rw [← map_pow, show (2 : ZMod 4) ^ 2 = 0 by decide, map_zero]
    let i₀ : ULift.{0} (Fin 1) := ULift.up 0
    obtain ⟨uS, huS⟩ := hsurj (Units.map (globalPolyRingHom (ULift.{0} (Fin 1)) S).toMonoidHom
      (isUnit_one_add_C_mul_X_of_sq_eq_zero hε_sq i₀).unit)
    have hval : (𝔸(ULift.{0} (Fin 1); S) ↘ S).appTop (uS : Γ(S, ⊤)) = globalPolyRingHom
        (ULift.{0} (Fin 1)) S (1 + MvPolynomial.C (e 2) * MvPolynomial.X i₀) := by
      simpa using congrArg Units.val huS
    rw [← globalPolyRingHom_C] at hval
    exact one_add_C_mul_X_notMem_range_C hε_ne i₀
      ⟨uS, injective_globalPolyRingHom (ULift.{0} (Fin 1)) S hval⟩

end ReducedUnits

/-! ### 3. Unconditional Flatness, Permanence, and Exact Krull Dimension -/

section PermanenceAndDimension

private lemma nontrivial_sections_of_nonempty_isAffine (X : Scheme.{u}) [IsAffine X]
    [Nonempty X] : Nontrivial Γ(X, ⊤) := by
  obtain ⟨x⟩ := ‹Nonempty X›; have : Nonempty (Spec Γ(X, ⊤)) := ⟨X.isoSpec.hom x⟩
  exact (subsingleton_or_nontrivial Γ(X, ⊤)).resolve_left fun _ ↦
    not_isEmpty_of_nonempty (Spec Γ(X, ⊤)) (inferInstanceAs (IsEmpty (PrimeSpectrum Γ(X, ⊤))))

private noncomputable def specMvPolyOpenImmersion (n : Type u) {S : Scheme.{u}} {U : S.Opens}
    (hU : IsAffineOpen U) : Spec (.of (MvPolynomial n Γ((U : Scheme.{u}), ⊤))) ⟶ 𝔸(n; S) :=
  let _ : IsAffine (U : Scheme.{u}) := hU
  (isoOfIsAffine n (U : Scheme.{u})).inv ≫ (preimageIso n U).inv ≫ ((𝔸(n; S) ↘ S) ⁻¹ᵁ U).ι

private instance isOpenImmersion_specMvPolyOpenImmersion (n : Type u) {S : Scheme.{u}}
    {U : S.Opens} (hU : IsAffineOpen U) : IsOpenImmersion (specMvPolyOpenImmersion n hU) :=
  let _ : IsAffine (U : Scheme.{u}) := hU
  inferInstanceAs (IsOpenImmersion
    ((isoOfIsAffine n (U : Scheme.{u})).inv ≫ (preimageIso n U).inv ≫ ((𝔸(n; S) ↘ S) ⁻¹ᵁ U).ι))

private lemma exists_specMvPolyOpenImmersion_eq (n : Type u) {S : Scheme.{u}} {U : S.Opens}
    (hU : IsAffineOpen U) {y : 𝔸(n; S)} (hy : (𝔸(n; S) ↘ S) y ∈ U) :
    ∃ p, specMvPolyOpenImmersion n hU p = y := by
  let _ : IsAffine (U : Scheme.{u}) := hU
  refine ⟨(isoOfIsAffine n (U : Scheme.{u})).hom ((preimageIso n U).hom ⟨y, hy⟩), ?_⟩
  change (((isoOfIsAffine n (U : Scheme.{u})).hom ≫ (isoOfIsAffine n (U : Scheme.{u})).inv) ≫ _)
    ((preimageIso n U).hom ⟨y, hy⟩) = y; rw [Iso.hom_inv_id, Category.id_comp]
  change (((preimageIso n U).hom ≫ (preimageIso n U).inv) ≫ _) ⟨y, hy⟩ = y
  rw [Iso.hom_inv_id, Category.id_comp]; rfl

private lemma eq_zero_of_eval₂_eq_zero_of_retract {A B : Type u} [CommRing A] [CommRing B]
    [IsDomain B] (φ : A →+* B) (ψ : B →+* A) (hret : ∀ a : A, ψ (φ a) = a) :
    ∀ (d : ℕ) (P : Polynomial A), P.Monic → P.natDegree = d →
      ∀ {c : B}, ψ c = 0 → P.eval₂ φ c = 0 → c = 0
  | 0, P, hPm, hd, _, _, hPc => by
    rw [Polynomial.eq_one_of_monic_natDegree_zero hPm hd, Polynomial.eval₂_one] at hPc
    exact absurd hPc one_ne_zero
  | d + 1, P, hPm, hd, c, hc, hPc => by
    have hψφ : ψ.comp φ = RingHom.id A := RingHom.ext hret
    have h0 : P.coeff 0 = 0 := by
      have h := congrArg ψ hPc
      rwa [map_zero, P.hom_eval₂ φ ψ c, hψφ, hc, Polynomial.eval₂_at_zero] at h
    have hdiv_eq : Polynomial.X * P.divX = P := by
      simpa only [h0, map_zero, add_zero] using Polynomial.X_mul_divX_add P
    rw [← hdiv_eq, Polynomial.eval₂_mul, Polynomial.eval₂_X] at hPc
    rcases mul_eq_zero.mp hPc with rfl | hdiv0
    · rfl
    · have hdeg : P.divX.natDegree = d := by
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, hd]; rfl
      have hmon : P.divX.Monic := by
        rw [Polynomial.Monic.def, ← Polynomial.coeff_natDegree, hdeg, Polynomial.coeff_divX, ← hd]
        exact hPm.leadingCoeff
      exact eq_zero_of_eval₂_eq_zero_of_retract φ ψ hret d P.divX hmon hdeg hc hdiv0

private lemma isDomain_and_isIntegrallyClosed_of_retract {A B : Type u} [CommRing A] [CommRing B]
    [IsDomain B] [IsIntegrallyClosed B] (φ : A →+* B) (ψ : B →+* A)
    (hret : ∀ a : A, ψ (φ a) = a) : IsDomain A ∧ IsIntegrallyClosed A := by
  let _ : Algebra A B := φ.toAlgebra
  have hinj : Function.Injective (algebraMap A B) := Function.LeftInverse.injective hret
  have : IsDomain A := hinj.isDomain (algebraMap A B)
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hinj
  have : IsIntegrallyClosedIn A B := isIntegrallyClosedIn_iff.mpr ⟨hinj, fun {x} hx ↦ by
    obtain ⟨P, hPm, hP⟩ := hx.sub (isIntegral_algebraMap (x := ψ x))
    refine ⟨ψ x, (sub_eq_zero.mp (eq_zero_of_eval₂_eq_zero_of_retract φ ψ hret P.natDegree P hPm
      rfl (by change ψ (x - φ (ψ x)) = 0; rw [map_sub, hret, sub_self]) hP)).symm⟩⟩
  exact ⟨‹IsDomain A›, IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn A B⟩

variable (n : Type u) (S : Scheme.{u})

/-- For every index type `n` (finite or infinite) and base scheme `S`, `𝔸(n; S) ↘ S` is flat. -/
instance flat_over : Flat (𝔸(n; S) ↘ S) := by
  refine Flat.of_stalkMap _ fun x ↦ ?_
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top ((𝔸(n; S) ↘ S) x))
  let _ : IsAffine (U : Scheme.{u}) := hU
  have h1 : Flat (Spec.map (CommRingCat.ofHom
      (MvPolynomial.C : Γ((U : Scheme.{u}), ⊤) →+* MvPolynomial n Γ((U : Scheme.{u}), ⊤)))) := by
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, ← MvPolynomial.algebraMap_eq,
      RingHom.flat_algebraMap_iff]; infer_instance
  have hFlatU : Flat (𝔸(n; (U : Scheme.{u})) ↘ (U : Scheme.{u})) := by
    rw [show (𝔸(n; (U : Scheme.{u})) ↘ (U : Scheme.{u})) = (isoOfIsAffine n (U : Scheme.{u})).hom ≫
      (Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ (U : Scheme.{u}).isoSpec.inv) by
      rw [← Iso.inv_comp_eq, isoOfIsAffine_inv_over]]; exact Flat.comp _ _
  have hFlatRes : Flat ((𝔸(n; S) ↘ S) ∣_ U) := by
    rw [← preimageIso_hom_over n U]; exact Flat.comp _ _
  exact ((Scheme.Hom.flat_restrict_iff (𝔸(n; S) ↘ S) U).mp hFlatRes) x hxU

/-- `𝔸(n; S)` is locally Noetherian when `S` is locally Noetherian and `n` is finite. -/
instance isLocallyNoetherian_of_finite [Finite n] [IsLocallyNoetherian S] :
    IsLocallyNoetherian 𝔸(n; S) := LocallyOfFiniteType.isLocallyNoetherian (𝔸(n; S) ↘ S)

/-- `𝔸(n; S)` is Noetherian when `S` is Noetherian and `n` is finite. -/
instance isNoetherian_of_finite [Finite n] [IsNoetherian S] : IsNoetherian 𝔸(n; S) :=
  isNoetherian_of_finiteType (𝔸(n; S) ↘ S)

variable {n S} in
/-- For any index type `n`, local Noetherianity descends from `𝔸(n; S)` to `S`. -/
theorem isLocallyNoetherian_base_of_affineSpace (h : IsLocallyNoetherian 𝔸(n; S)) :
    IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (zeroSection n S)

variable {n S} in
/-- For any index type `n`, Noetherianity descends from `𝔸(n; S)` to `S`. -/
theorem isNoetherian_base_of_affineSpace (h : IsNoetherian 𝔸(n; S)) : IsNoetherian S :=
  isNoetherian_of_finiteType (zeroSection n S)

/-- Over `[Nonempty S]`, `𝔸(n; S)` is locally Noetherian iff `S` is locally Noetherian and `n` is
finite. -/
theorem isLocallyNoetherian_iff [Nonempty S] :
    IsLocallyNoetherian 𝔸(n; S) ↔ IsLocallyNoetherian S ∧ Finite n := by
  refine ⟨fun h ↦ ⟨isLocallyNoetherian_base_of_affineSpace h, ?_⟩, fun ⟨_, _⟩ ↦ inferInstance⟩
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨U, hU, hsU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top s)
  let _ : IsAffine (U : Scheme.{u}) := hU; have : Nonempty (U : Scheme.{u}) := ⟨⟨s, hsU⟩⟩
  have := nontrivial_sections_of_nonempty_isAffine (U : Scheme.{u})
  exact ((MvPolynomial.isNoetherianRing_iff (R := Γ((U : Scheme.{u}), ⊤)) (σ := n)).mp
    (isLocallyNoetherian_Spec.mp
      (isLocallyNoetherian_of_isOpenImmersion (specMvPolyOpenImmersion n hU)))).2

/-- When `n` is finite, `𝔸(n; S)` is locally Noetherian iff `S` is locally Noetherian. -/
theorem isLocallyNoetherian_iff_of_finite [Finite n] :
    IsLocallyNoetherian 𝔸(n; S) ↔ IsLocallyNoetherian S :=
  ⟨isLocallyNoetherian_base_of_affineSpace, fun _ ↦ inferInstance⟩

/-- When `n` is finite, `𝔸(n; S)` is Noetherian iff `S` is Noetherian. -/
theorem isNoetherian_iff_of_finite [Finite n] : IsNoetherian 𝔸(n; S) ↔ IsNoetherian S :=
  ⟨isNoetherian_base_of_affineSpace, fun _ ↦ inferInstance⟩

variable {n S} in
/-- For any index type `n` and scheme `S`, normality descends from `𝔸(n; S)` to `S`. -/
theorem isNormalScheme_base_of_affineSpace (h : IsNormalScheme 𝔸(n; S)) : IsNormalScheme S := by
  refine isNormalScheme_iff_forall_stalk.mpr fun s ↦ ?_
  let z : 𝔸(n; S) := zeroSection n S s
  have hz : (𝔸(n; S) ↘ S) z = s := by
    change ((zeroSection n S ≫ 𝔸(n; S) ↘ S) : S ⟶ S) s = s; rw [zeroSection_over]; rfl
  let c := S.presheaf.stalkCongr (Inseparable.of_eq hz)
  have hcomp : c.inv ≫ ((𝔸(n; S) ↘ S).stalkMap z ≫ (zeroSection n S).stalkMap s) =
      𝟙 (S.presheaf.stalk s) := by
    rw [← Scheme.Hom.stalkMap_comp,
      Scheme.Hom.stalkMap_congr_hom _ (𝟙 S) (zeroSection_over n S) s, Scheme.Hom.stalkMap_id]
    apply TopCat.Presheaf.stalk_hom_ext; intro U hsU; simp
  exact isDomain_and_isIntegrallyClosed_of_retract (c.inv ≫ (𝔸(n; S) ↘ S).stalkMap z).hom
    ((zeroSection n S).stalkMap s).hom fun a ↦ by
      simpa only [Category.assoc, CommRingCat.comp_apply, CommRingCat.id_apply] using
        congrArg (fun f : S.presheaf.stalk s ⟶ S.presheaf.stalk s ↦ f a) hcomp

/-- Over any integral normal scheme `S` and index type `n`, `𝔸(n; S)` is normal. -/
instance isNormalScheme_of_isIntegral [IsIntegral S] [IsNormalScheme S] :
    IsNormalScheme 𝔸(n; S) := by
  refine IsNormalScheme.of_forall_exists_isOpenImmersion fun y ↦ ?_
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top ((𝔸(n; S) ↘ S) y))
  let _ : IsAffine (U : Scheme.{u}) := hU
  have : Nonempty (U : Scheme.{u}) := ⟨⟨(𝔸(n; S) ↘ S) y, hyU⟩⟩
  have : IsIntegral (U : Scheme.{u}) := isIntegral_of_isOpenImmersion U.ι
  have := IsNormalScheme.isIntegrallyClosed_of_isAffineOpen (isAffineOpen_top (U : Scheme.{u}))
  obtain ⟨p, hp⟩ := exists_specMvPolyOpenImmersion_eq n hU hyU
  exact ⟨_, specMvPolyOpenImmersion n hU, inferInstance, inferInstance, p, hp⟩

/-- Over any integral scheme `S` and index type `n`, `𝔸(n; S)` is normal iff `S` is normal. -/
theorem isNormalScheme_iff_of_isIntegral [IsIntegral S] :
    IsNormalScheme 𝔸(n; S) ↔ IsNormalScheme S :=
  ⟨isNormalScheme_base_of_affineSpace, fun _ ↦ inferInstance⟩

/-- Over any locally Noetherian normal scheme `S` and index type `n`, `𝔸(n; S)` is normal. -/
instance isNormalScheme_of_isLocallyNoetherian [IsLocallyNoetherian S] [IsNormalScheme S] :
    IsNormalScheme 𝔸(n; S) := by
  refine IsNormalScheme.of_forall_exists_isOpenImmersion fun y ↦ ?_
  let V : S.Opens := S.connectedComponentsOpen (ConnectedComponents.mk ((𝔸(n; S) ↘ S) y))
  have : IsIntegral (V : Scheme.{u}) :=
    (S.isIntegral_and_isNormalScheme_connectedComponentsOpen _).1
  refine ⟨𝔸(n; (V : Scheme.{u})), (preimageIso n V).inv ≫ ((𝔸(n; S) ↘ S) ⁻¹ᵁ V).ι,
    inferInstance, inferInstance, (preimageIso n V).hom ⟨y, rfl⟩, ?_⟩
  change (((preimageIso n V).hom ≫ (preimageIso n V).inv) ≫ ((𝔸(n; S) ↘ S) ⁻¹ᵁ V).ι) ⟨y, rfl⟩ = y
  rw [Iso.hom_inv_id, Category.id_comp]; rfl

/-- Over `[IsLocallyNoetherian S]`, `𝔸(n; S)` is normal iff `S` is normal. -/
theorem isNormalScheme_iff_of_isLocallyNoetherian [IsLocallyNoetherian S] :
    IsNormalScheme 𝔸(n; S) ↔ IsNormalScheme S :=
  ⟨isNormalScheme_base_of_affineSpace, fun _ ↦ inferInstance⟩

/-- `𝔸(n; S)` is Cohen–Macaulay when `S` is Cohen–Macaulay and `n` is finite. -/
instance isCohenMacaulay_of_finite [Finite n] [S.IsCohenMacaulay] : 𝔸(n; S).IsCohenMacaulay :=
  .of_smooth (𝔸(n; S) ↘ S)

variable {n S} in
/-- For any index type `n`, Cohen–Macaulayness descends from `𝔸(n; S)` to `S`. -/
theorem isCohenMacaulay_base_of_affineSpace (h : 𝔸(n; S).IsCohenMacaulay) : S.IsCohenMacaulay := by
  have : IsLocallyNoetherian S := isLocallyNoetherian_base_of_affineSpace h.toIsLocallyNoetherian
  refine ⟨fun s ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (𝔸(n; S) ↘ S).surjective s
  let _ : Algebra (S.presheaf.stalk ((𝔸(n; S) ↘ S) y)) (𝔸(n; S).presheaf.stalk y) :=
    ((𝔸(n; S) ↘ S).stalkMap y).hom.toAlgebra
  have : Module.Flat (S.presheaf.stalk ((𝔸(n; S) ↘ S) y)) (𝔸(n; S).presheaf.stalk y) :=
    RingHom.flat_algebraMap_iff.mp (Flat.stalkMap (𝔸(n; S) ↘ S) y)
  have : IsLocalHom (algebraMap (S.presheaf.stalk ((𝔸(n; S) ↘ S) y)) (𝔸(n; S).presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom ((𝔸(n; S) ↘ S).stalkMap y).hom)
  exact ((Module.isCohenMacaulay_self_iff_of_flat
    (R := S.presheaf.stalk ((𝔸(n; S) ↘ S) y)) (S := 𝔸(n; S).presheaf.stalk y)).mp
    (h.isCohenMacaulay_stalk y)).1

/-- When `n` is finite, `𝔸(n; S)` is Cohen–Macaulay iff `S` is Cohen–Macaulay. -/
theorem isCohenMacaulay_iff [Finite n] : 𝔸(n; S).IsCohenMacaulay ↔ S.IsCohenMacaulay :=
  ⟨isCohenMacaulay_base_of_affineSpace, fun _ ↦ inferInstance⟩

/-- `𝔸(n; S)` is regular when `S` is regular and `n` is finite. -/
instance isRegular_of_finite [Finite n] [IsRegular S] : IsRegular 𝔸(n; S) :=
  .of_smooth (𝔸(n; S) ↘ S)

variable {n S} in
/-- For any index type `n`, regularity descends from `𝔸(n; S)` to `S`. -/
theorem isRegular_base_of_affineSpace (h : IsRegular 𝔸(n; S)) : IsRegular S := by
  have := isLocallyNoetherian_base_of_affineSpace h.toIsLocallyNoetherian
  exact IsRegular.of_flat_of_surjective (𝔸(n; S) ↘ S)

/-- When `n` is finite, `𝔸(n; S)` is regular iff `S` is regular. -/
theorem isRegular_iff [Finite n] : IsRegular 𝔸(n; S) ↔ IsRegular S :=
  ⟨isRegular_base_of_affineSpace, fun _ ↦ inferInstance⟩

/-- Over an empty base scheme `S`, `𝔸(n; S)` is empty for every index type `n`. -/
instance isEmpty_of_isEmpty [IsEmpty S] : IsEmpty 𝔸(n; S) := Function.isEmpty (𝔸(n; S) ↘ S)

/-- Over an empty base scheme `S`, `topologicalKrullDim 𝔸(n; S) = ⊥`. -/
theorem topologicalKrullDim_of_isEmpty [IsEmpty S] : topologicalKrullDim 𝔸(n; S) = ⊥ := by
  have : IsEmpty (IrreducibleCloseds 𝔸(n; S)) := ⟨fun Z ↦ isEmptyElim Z.2.nonempty.some⟩
  exact Order.krullDim_eq_bot

/-- Over any nonempty locally Noetherian scheme `S` and finite `n`,
`topologicalKrullDim 𝔸(n; S) = topologicalKrullDim S + Nat.card n`. -/
theorem topologicalKrullDim_eq [Finite n] [IsLocallyNoetherian S] [Nonempty S] :
    topologicalKrullDim 𝔸(n; S) = topologicalKrullDim S + Nat.card n := by
  let ι := { U : S.affineOpens // Nonempty (U.1 : Scheme.{u}) }
  have : Nonempty ι := by
    obtain ⟨s⟩ := ‹Nonempty S›
    obtain ⟨U, hU, hsU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top s)
    exact ⟨⟨⟨U, hU⟩, ⟨⟨s, hsU⟩⟩⟩⟩
  have hS : topologicalKrullDim S = ⨆ i : ι, topologicalKrullDim (i.1.1 : Scheme.{u}) :=
    topologicalKrullDim_eq_iSup_of_isOpenEmbedding (fun i : ι ↦ i.1.1.ι)
      (fun i ↦ i.1.1.ι.isOpenEmbedding) fun x ↦ by
        obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
        exact ⟨⟨⟨U, hU⟩, ⟨⟨x, hxU⟩⟩⟩, ⟨x, hxU⟩, rfl⟩
  have hA : topologicalKrullDim 𝔸(n; S) =
      ⨆ i : ι, topologicalKrullDim (Spec (.of (MvPolynomial n Γ((i.1.1 : Scheme.{u}), ⊤)))) :=
    topologicalKrullDim_eq_iSup_of_isOpenEmbedding (fun i : ι ↦ specMvPolyOpenImmersion n i.1.2)
      (fun i ↦ @Scheme.Hom.isOpenEmbedding _ _ _ (isOpenImmersion_specMvPolyOpenImmersion n i.1.2))
      fun y ↦ by
        obtain ⟨U, hU, hyU, -⟩ :=
          exists_isAffineOpen_mem_and_subset (Opens.mem_top ((𝔸(n; S) ↘ S) y))
        exact ⟨⟨⟨U, hU⟩, ⟨⟨_, hyU⟩⟩⟩, exists_specMvPolyOpenImmersion_eq n hU hyU⟩
  have hne_bot : ∀ i : ι, ringKrullDim Γ((i.1.1 : Scheme.{u}), ⊤) ≠ ⊥ := fun i ↦ by
    let _ : IsAffine (i.1.1 : Scheme.{u}) := i.1.2; have := i.2
    have := nontrivial_sections_of_nonempty_isAffine (i.1.1 : Scheme.{u})
    exact ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe 0) ringKrullDim_nonneg_of_nontrivial)
  let e : ι → ℕ∞ := fun i ↦ (ringKrullDim Γ((i.1.1 : Scheme.{u}), ⊤)).unbot (hne_bot i)
  have hdimS : ∀ i : ι, topologicalKrullDim (i.1.1 : Scheme.{u}) = ((e i : ℕ∞) : WithBot ℕ∞) :=
    fun i ↦ by
      let _ : IsAffine (i.1.1 : Scheme.{u}) := i.1.2
      exact ((i.1.1 : Scheme.{u}).isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq).trans
        ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans
          (WithBot.coe_unbot _ (hne_bot i)).symm)
  have hdimA : ∀ i : ι,
      topologicalKrullDim (Spec (.of (MvPolynomial n Γ((i.1.1 : Scheme.{u}), ⊤)))) =
        (((e i + Nat.card n : ℕ∞)) : WithBot ℕ∞) := fun i ↦ by
    let U₀ : Scheme.{u} := i.1.1; let _ : IsAffine U₀ := i.1.2
    have : IsNoetherianRing Γ(U₀, ⊤) :=
      IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top U₀⟩
    refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans ?_
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ← WithBot.coe_unbot _ (hne_bot i)]
    rfl
  rw [hA, hS, iSup_congr hdimA, iSup_congr hdimS, ← WithBot.coe_iSup (OrderTop.bddAbove _),
    ← ENat.iSup_add, ← WithBot.coe_iSup (OrderTop.bddAbove _)]; rfl

/-- Over any nonempty scheme `S` and infinite `n`, `topologicalKrullDim 𝔸(n; S) = ⊤`. -/
theorem topologicalKrullDim_of_infinite [Infinite n] [Nonempty S] :
    topologicalKrullDim 𝔸(n; S) = ⊤ := by
  obtain ⟨s⟩ := ‹Nonempty S›
  obtain ⟨U, hU, hsU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top s)
  let _ : IsAffine (U : Scheme.{u}) := hU; have : Nonempty (U : Scheme.{u}) := ⟨⟨s, hsU⟩⟩
  have := nontrivial_sections_of_nonempty_isAffine (U : Scheme.{u})
  have hle : topologicalKrullDim (PrimeSpectrum (MvPolynomial n Γ((U : Scheme.{u}), ⊤))) ≤
      topologicalKrullDim 𝔸(n; S) :=
    (specMvPolyOpenImmersion n hU).isOpenEmbedding.isInducing.topologicalKrullDim_le
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_mvPolynomial_of_infinite]
    at hle
  exact top_unique hle

end PermanenceAndDimension

/-! ### 4. Concrete Nontrivial Witnesses over `Spec (.of ℤ)` -/

section Witnesses

private lemma nontrivial_affineSpace_Spec_int (n : Type) [Nonempty n] :
    Nontrivial 𝔸(n; Spec (.of ℤ)) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›; let e := (SpecIso n (.of ℤ)).inv.homeomorph
  let p₀ : PrimeSpectrum (MvPolynomial n ℤ) := ⊥
  let ev : MvPolynomial n ℤ →+* ℤ := MvPolynomial.eval 0
  let p₁ : PrimeSpectrum (MvPolynomial n ℤ) := ⟨RingHom.ker ev, RingHom.ker_isPrime ev⟩
  refine ⟨⟨e p₀, e p₁, fun h ↦ ?_⟩⟩
  have hmem : MvPolynomial.X i₀ ∈ p₁.asIdeal := by
    change MvPolynomial.eval (0 : n → ℤ) (MvPolynomial.X i₀) = 0; exact MvPolynomial.eval_X i₀
  rw [← e.injective h] at hmem; exact MvPolynomial.X_ne_zero i₀ (Ideal.mem_bot.mp hmem)

/-- The arithmetic affine plane `𝔸(ULift (Fin 2); Spec (.of ℤ))` is nontrivial. -/
instance instNontrivialAffinePlaneSpecInt : Nontrivial 𝔸(ULift.{0} (Fin 2); Spec (.of ℤ)) :=
  nontrivial_affineSpace_Spec_int (ULift.{0} (Fin 2))

/-- Infinite-dimensional arithmetic affine space `𝔸(ℕ; Spec (.of ℤ))` is nontrivial. -/
instance instNontrivialAffineSpaceNatSpecInt : Nontrivial 𝔸(ℕ; Spec (.of ℤ)) :=
  nontrivial_affineSpace_Spec_int ℕ

/-- `𝔸(ULift (Fin 2); Spec (.of ℤ))` is Noetherian, regular, Cohen–Macaulay, and normal. -/
theorem isNoetherian_and_isRegular_affinePlane_Spec_int :
    IsNoetherian 𝔸(ULift.{0} (Fin 2); Spec (.of ℤ)) ∧
      IsRegular 𝔸(ULift.{0} (Fin 2); Spec (.of ℤ)) ∧
      𝔸(ULift.{0} (Fin 2); Spec (.of ℤ)).IsCohenMacaulay ∧
      IsNormalScheme 𝔸(ULift.{0} (Fin 2); Spec (.of ℤ)) := by
  have : IsRegular (Spec (.of ℤ)) := by
    refine IsRegular.of_isNormalScheme_of_topologicalKrullDim_le_one ?_
    change topologicalKrullDim (PrimeSpectrum ℤ) ≤ 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact Ring.krullDimLE_iff.mp (inferInstanceAs (Ring.KrullDimLE 1 ℤ))
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- `𝔸(ULift (Fin 2); Spec (.of ℤ))` has topological Krull dimension `3`. -/
theorem topologicalKrullDim_affinePlane_Spec_int :
    topologicalKrullDim 𝔸(ULift.{0} (Fin 2); Spec (.of ℤ)) = 3 := by
  rw [topologicalKrullDim_eq]
  have hZ : topologicalKrullDim (Spec (.of ℤ)) = 1 := by
    change topologicalKrullDim (PrimeSpectrum ℤ) = 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField
  rw [hZ, (Nat.card_congr Equiv.ulift).trans (Nat.card_fin 2)]; rfl

/-- `𝔸(ℕ; Spec (.of ℤ))` is normal, not locally Noetherian, and has Krull dimension `⊤`. -/
theorem isNormalScheme_and_not_isLocallyNoetherian_affineSpace_nat_Spec_int :
    IsNormalScheme 𝔸(ℕ; Spec (.of ℤ)) ∧ ¬ IsLocallyNoetherian 𝔸(ℕ; Spec (.of ℤ)) ∧
      topologicalKrullDim 𝔸(ℕ; Spec (.of ℤ)) = ⊤ :=
  ⟨inferInstance, fun h ↦ by
    have := ((isLocallyNoetherian_iff ℕ (Spec (.of ℤ))).mp h).2; exact not_finite ℕ,
    topologicalKrullDim_of_infinite ℕ (Spec (.of ℤ))⟩

end Witnesses

end AlgebraicGeometry.AffineSpace
