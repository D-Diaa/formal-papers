/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Affine-Chart Basic Opens, Section Localizations, and Open-Immersion Transport

Given a scheme $X$ and an affine chart $\iota : \mathrm{Spec}(B) \hookrightarrow X$ (an open
immersion from the spectrum of a commutative ring $B$), the pullback on sections over
$V := \iota(\top)$ is a ring isomorphism
$\iota^\sharp_\top : \Gamma(X, V) \xrightarrow{\sim} \Gamma(\mathrm{Spec}(B), \top)$, which
combines with the canonical global-sections isomorphism $\Gamma\mathrm{Spec}_B$ to send every
element $r \in B$ to a section $s_r := (\iota^\sharp_\top)^{-1}(\Gamma\mathrm{Spec}_B^{-1}(r)) \in
\Gamma(X, V)$.

This module develops the basic correspondence between distinguished opens $D(f) \subseteq
\mathrm{Spec}(B)$ and basic opens $X_{s_f} \subseteq X$, localization isomorphisms on sections of
chart basic opens, compatibility of chart sections with morphisms into affine schemes, and the
functorial transport of sections, affine opens, and Mayer–Vietoris splittings along spans of open
immersions. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicGeometry.openImmersionSectionsIso`: canonical isomorphism
  $\Gamma(Y, W) \cong \Gamma(Z, \varphi(\psi^{-1}(W)))$ induced by a span of open immersions
  $Z \xleftarrow{\varphi} X \xrightarrow{\psi} Y$ for any open $W \subseteq \mathrm{im}(\psi)$.

## Main results

- `PaperLib.AlgebraicGeometry.image_primeSpectrum_basicOpen`: identifies the chart image
  $\iota(D(f))$ with the distinguished basic open $X_{s_f}$ in $X$.
- `PaperLib.AlgebraicGeometry.isAffineOpen_image_primeSpectrum_basicOpen`: affineness of
  $\iota(D(f))$ in $X$.
- `PaperLib.AlgebraicGeometry.exists_awayEquiv_of_chart_basicOpen`: localization isomorphism
  $B[1/u] \simeq+* \Gamma(X, U)$ compatible with restriction from the chart image when
  $U = X_{s_u}$.
- `PaperLib.AlgebraicGeometry.appIso_inv_comp_eq_appLE`,
  `PaperLib.AlgebraicGeometry.res_appIso_inv_eq_of_comm`,
  `PaperLib.AlgebraicGeometry.app_res_chart_mk'`: compatibility of chart sections, overlap
  restrictions, and localized fractions with morphisms $f : X \to \mathrm{Spec}(A)$ factoring on
  charts as $\mathrm{Spec}(\varphi)$.
- `PaperLib.AlgebraicGeometry.isIso_app_of_isOpenImmersion_of_le`,
  `PaperLib.AlgebraicGeometry.openImmersionSectionsIso_naturality`,
  `PaperLib.AlgebraicGeometry.isIso_app_of_commSq_openImmersion`: section isomorphisms along open
  immersions, naturality under open inclusions, and transfer across commutative squares.
- `PaperLib.AlgebraicGeometry.isAffineOpen_image_of_isOpenImmersion`,
  `PaperLib.AlgebraicGeometry.isAffineOpen_preimage_of_isOpenImmersion`,
  `PaperLib.AlgebraicGeometry.exists_split_of_openImmersion`: transport of affine opens and
  Mayer–Vietoris section splittings along open immersions.

## References

- [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der Mathematischen Wissenschaften 166, Ch. I,
  §§2–3, ISBN 978-3-540-05113-8.
- [R. Hartshorne, *Algebraic Geometry*][har77] (1977), Graduate Texts in Mathematics 52, xvi+496,
  Ch. II, §2, ISBN 0-387-90244-9, MR463157.

## Tags

scheme, affine chart, basic open, localization, open immersion, affine open, section transport
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace PaperLib.AlgebraicGeometry

section ChartBasicOpen

/-- The image of a distinguished open $D(f) \subseteq \mathrm{Spec}(B)$ under an affine chart
`ch : Spec (.of B) ⟶ X` equals the basic open of the corresponding section on `ch ''ᵁ ⊤`. -/
theorem image_primeSpectrum_basicOpen {X : Scheme.{u}} {B : Type u} [CommRing B]
    (ch : Spec (.of B) ⟶ X) [IsOpenImmersion ch] (f : B) :
    ch ''ᵁ PrimeSpectrum.basicOpen f =
      X.basicOpen ((ch.appIso ⊤).inv ((Scheme.ΓSpecIso (.of B)).inv f)) := by
  set s : Γ(X, ch ''ᵁ ⊤) := (ch.appIso ⊤).inv ((Scheme.ΓSpecIso (.of B)).inv f)
  have hpre : ch ⁻¹ᵁ X.basicOpen s = PrimeSpectrum.basicOpen f := by
    rw [ch.preimage_basicOpen s, ← basicOpen_eq_of_affine (R := .of B) f]
    have hres : (Spec (.of B)).basicOpen ((ch.appIso ⊤).hom s) =
        (Spec (.of B)).basicOpen (ch.app (ch ''ᵁ ⊤) s) := by
      rw [ch.appIso_hom ⊤, ConcreteCategory.comp_apply, Scheme.basicOpen_res, top_inf_eq]
    have hhs : (ch.appIso ⊤).hom s = (Scheme.ΓSpecIso (.of B)).inv f := by
      change ((ch.appIso ⊤).inv ≫ (ch.appIso ⊤).hom) ((Scheme.ΓSpecIso (.of B)).inv f) = _
      simp
    rw [← hres, hhs]
  rw [← hpre, ch.image_preimage_eq_opensRange_inf, inf_eq_right]
  exact (X.basicOpen_le s).trans ch.image_top_eq_opensRange.le

/-- The image of a distinguished open $D(f) \subseteq \mathrm{Spec}(B)$ under an affine chart
`ch : Spec (.of B) ⟶ X` is an affine open of $X$. -/
theorem isAffineOpen_image_primeSpectrum_basicOpen {X : Scheme.{u}} {B : Type u} [CommRing B]
    (ch : Spec (.of B) ⟶ X) [IsOpenImmersion ch] (f : B) :
    IsAffineOpen (ch ''ᵁ PrimeSpectrum.basicOpen f) := by
  rw [image_primeSpectrum_basicOpen]
  exact (ch.image_top_eq_opensRange ▸ isAffineOpen_opensRange ch).basicOpen _

/-- On an open subset `U ≤ ch ''ᵁ ⊤` equal to the basic open of the chart section of `u : B`,
there is a ring isomorphism `Localization.Away u ≃+* Γ(X, U)` intertwining the localization map
with restriction from `ch ''ᵁ ⊤`. -/
theorem exists_awayEquiv_of_chart_basicOpen {X : Scheme.{u}} {B : Type u} [CommRing B]
    (ch : Spec (.of B) ⟶ X) [IsOpenImmersion ch] (u : B) {U : X.Opens} (hUV : U ≤ ch ''ᵁ ⊤)
    (heq : U = X.basicOpen ((ch.appIso ⊤).inv ((Scheme.ΓSpecIso (.of B)).inv u))) :
    ∃ e : Localization.Away u ≃+* Γ(X, U),
      ∀ r : B, e (algebraMap B (Localization.Away u) r) =
        X.presheaf.map (homOfLE hUV).op ((ch.appIso ⊤).inv ((Scheme.ΓSpecIso (.of B)).inv r)) := by
  subst heq
  set s : Γ(X, ch ''ᵁ ⊤) := (ch.appIso ⊤).inv ((Scheme.ΓSpecIso (.of B)).inv u)
  have htop : IsAffineOpen (ch ''ᵁ ⊤) :=
    ch.image_top_eq_opensRange ▸ isAffineOpen_opensRange ch
  have : IsLocalization.Away s Γ(X, X.basicOpen s) := htop.isLocalization_basicOpen s
  let iso : CommRingCat.of B ≅ Γ(X, ch ''ᵁ ⊤) :=
    (Scheme.ΓSpecIso (.of B)).symm ≪≫ (ch.appIso ⊤).symm
  let eB : B ≃+* Γ(X, ch ''ᵁ ⊤) :=
    { toFun := iso.hom
      invFun := iso.inv
      left_inv := fun r ↦ by
        change (iso.hom ≫ iso.inv) r = r
        simp
      right_inv := fun t ↦ by
        change (iso.inv ≫ iso.hom) t = t
        simp
      map_mul' := fun a b ↦ map_mul iso.hom.hom a b
      map_add' := fun a b ↦ map_add iso.hom.hom a b }
  have hmap : Submonoid.map eB.toMonoidHom (Submonoid.powers u) = Submonoid.powers s := by
    rw [Submonoid.map_powers]
    rfl
  refine ⟨IsLocalization.ringEquivOfRingEquiv (Localization.Away u) Γ(X, X.basicOpen s) eB hmap,
    fun r ↦ ?_⟩
  rw [IsLocalization.ringEquivOfRingEquiv_eq]
  rfl

end ChartBasicOpen

section ChartSectionCompatibility

/-- If `f : X ⟶ Spec (.of A)` restricts along an affine chart `ch : Spec (.of B) ⟶ X` to
`Spec.map (CommRingCat.ofHom φ)`, then the chart section of `φ r` coincides with the pullback of
the global section of `r` along `f`. -/
theorem appIso_inv_comp_eq_appLE {X : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]
    (f : X ⟶ Spec (.of A)) (ch : Spec (.of B) ⟶ X) [IsOpenImmersion ch]
    (φ : A →+* B) (hφ : ch ≫ f = Spec.map (CommRingCat.ofHom φ)) (r : A) :
    (ch.appIso ⊤).inv ((Scheme.ΓSpecIso (.of B)).inv (φ r)) =
      f.appLE ⊤ (ch ''ᵁ ⊤) (le_top.trans (Scheme.Hom.preimage_top f).ge)
        ((Scheme.ΓSpecIso (.of A)).inv r) := by
  have h1 : (ch.appIso ⊤).hom
      (f.appLE ⊤ (ch ''ᵁ ⊤) (le_top.trans (Scheme.Hom.preimage_top f).ge)
        ((Scheme.ΓSpecIso (.of A)).inv r)) =
      (Scheme.ΓSpecIso (.of B)).inv (φ r) := by
    change ((Scheme.ΓSpecIso (.of A)).inv ≫
        f.appLE ⊤ (ch ''ᵁ ⊤) (le_top.trans (Scheme.Hom.preimage_top f).ge) ≫
        (ch.appIso ⊤).hom) r =
      (CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of B)).inv) r
    have hcomp : f.appLE ⊤ (ch ''ᵁ ⊤) (le_top.trans (Scheme.Hom.preimage_top f).ge) ≫
        (ch.appIso ⊤).hom = (Spec.map (CommRingCat.ofHom φ)).appTop := by
      rw [ch.appIso_hom' ⊤, Scheme.Hom.appLE_comp_appLE]
      have htop : (ch ≫ f).appLE ⊤ ⊤ (le_top.trans (Scheme.Hom.preimage_top (ch ≫ f)).ge) =
          (ch ≫ f).appTop := rfl
      rw [htop, hφ]
    rw [hcomp, ← Scheme.ΓSpecIso_inv_naturality]
  rw [← h1]
  change ((ch.appIso ⊤).hom ≫ (ch.appIso ⊤).inv) _ = _
  simp

/-- Two affine charts on $X$ over `f : X ⟶ Spec (.of A)` given by `φ₁ : A →+* B₁` and
`φ₂ : A →+* B₂` produce sections of `φ₁ r` and `φ₂ r` that agree on the overlap of the charts. -/
theorem res_appIso_inv_eq_of_comm {X : Scheme.{u}} {A B₁ B₂ : Type u}
    [CommRing A] [CommRing B₁] [CommRing B₂]
    (f : X ⟶ Spec (.of A)) (ch₁ : Spec (.of B₁) ⟶ X) (ch₂ : Spec (.of B₂) ⟶ X)
    [IsOpenImmersion ch₁] [IsOpenImmersion ch₂]
    (φ₁ : A →+* B₁) (φ₂ : A →+* B₂)
    (h₁ : ch₁ ≫ f = Spec.map (CommRingCat.ofHom φ₁))
    (h₂ : ch₂ ≫ f = Spec.map (CommRingCat.ofHom φ₂)) (r : A) :
    X.presheaf.map (homOfLE inf_le_right).op
        ((ch₂.appIso ⊤).inv ((Scheme.ΓSpecIso (.of B₂)).inv (φ₂ r))) =
      X.presheaf.map (homOfLE inf_le_left).op
        ((ch₁.appIso ⊤).inv ((Scheme.ΓSpecIso (.of B₁)).inv (φ₁ r))) := by
  rw [appIso_inv_comp_eq_appLE f ch₂ φ₂ h₂ r, appIso_inv_comp_eq_appLE f ch₁ φ₁ h₁ r]
  change (f.appLE ⊤ (ch₂ ''ᵁ ⊤) _ ≫ X.presheaf.map (homOfLE inf_le_right).op)
      ((Scheme.ΓSpecIso (.of A)).inv r) =
    (f.appLE ⊤ (ch₁ ''ᵁ ⊤) _ ≫ X.presheaf.map (homOfLE inf_le_left).op)
      ((Scheme.ΓSpecIso (.of A)).inv r)
  rw [Scheme.Hom.appLE_map, Scheme.Hom.appLE_map]

/-- Pulling back a localized fraction $r / g^m \in A[1/g]$ along `f : X ⟶ Spec (.of A)` and
restricting to an open `U_c` inside an affine chart `ch : Spec (.of B) ⟶ X` with
`ch ≫ f = Spec.map φ` recovers the localized fraction
$\varphi(r) / \varphi(g)^m \in B[1/\varphi(g)]$ under compatible localization identifications. -/
theorem app_res_chart_mk' {X : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]
    (f : X ⟶ Spec (.of A)) (ch : Spec (.of B) ⟶ X) [IsOpenImmersion ch]
    (φ : A →+* B) (hφ : ch ≫ f = Spec.map (CommRingCat.ofHom φ)) (g : A)
    {U : (Spec (.of A)).Opens} {U_c : X.Opens}
    (hUc_le : U_c ≤ f ⁻¹ᵁ U) (hUc_top : U_c ≤ ch ''ᵁ ⊤)
    (hU_top : U ≤ (𝟙 (Spec (.of A))) ''ᵁ ⊤)
    (eU : Localization.Away g ≃+* Γ(Spec (.of A), U))
    (heU : ∀ r : A, eU (algebraMap A (Localization.Away g) r) =
      (Spec (.of A)).presheaf.map (homOfLE hU_top).op
        ((Scheme.Hom.appIso (𝟙 (Spec (.of A))) ⊤).inv ((Scheme.ΓSpecIso (.of A)).inv r)))
    (eUc : Localization.Away (φ g) ≃+* Γ(X, U_c))
    (heUc : ∀ b : B, eUc (algebraMap B (Localization.Away (φ g)) b) =
      X.presheaf.map (homOfLE hUc_top).op ((ch.appIso ⊤).inv ((Scheme.ΓSpecIso (.of B)).inv b)))
    (r : A) (m : ℕ) :
    X.presheaf.map (homOfLE hUc_le).op
      (f.app U (eU (IsLocalization.mk' (Localization.Away g) r
        (⟨g ^ m, m, rfl⟩ : Submonoid.powers g)))) =
      eUc (IsLocalization.mk' (Localization.Away (φ g)) (φ r)
        (⟨φ g ^ m, m, rfl⟩ : Submonoid.powers (φ g))) := by
  let ψ : Localization.Away g →+* Γ(X, U_c) :=
    (X.presheaf.map (homOfLE hUc_le).op).hom.comp ((f.app U).hom.comp eU.toRingHom)
  have h_alg : ∀ a : A, ψ (algebraMap A (Localization.Away g) a) =
      eUc (algebraMap B (Localization.Away (φ g)) (φ a)) := by
    intro a
    change X.presheaf.map (homOfLE hUc_le).op
      (f.app U (eU (algebraMap A (Localization.Away g) a))) = _
    rw [heU a, heUc (φ a)]
    have hid : 𝟙 (Spec (.of A)) ≫ 𝟙 (Spec (.of A)) =
        Spec.map (CommRingCat.ofHom (RingHom.id A)) := by simp
    have hA := appIso_inv_comp_eq_appLE (𝟙 (Spec (.of A))) (𝟙 (Spec (.of A))) (RingHom.id A) hid a
    have hB := appIso_inv_comp_eq_appLE f ch φ hφ a
    dsimp only [RingHom.id_apply] at hA
    rw [hA, hB]
    change ((Scheme.Hom.appLE (𝟙 (Spec (.of A))) ⊤ ((𝟙 (Spec (.of A))) ''ᵁ ⊤) _ ≫
        (Spec (.of A)).presheaf.map (homOfLE hU_top).op) ≫
        f.app U ≫ X.presheaf.map (homOfLE hUc_le).op) ((Scheme.ΓSpecIso (.of A)).inv a) =
      (f.appLE ⊤ (ch ''ᵁ ⊤) _ ≫ X.presheaf.map (homOfLE hUc_top).op)
        ((Scheme.ΓSpecIso (.of A)).inv a)
    rw [Scheme.Hom.appLE_map, f.app_eq_appLE, Scheme.Hom.appLE_map, Scheme.Hom.appLE_map,
      Scheme.Hom.appLE_comp_appLE]
    simp only [Category.comp_id]
  have hunit : IsUnit (eUc (algebraMap B (Localization.Away (φ g)) (φ g ^ m))) := by
    have hu : IsUnit (algebraMap B (Localization.Away (φ g)) (φ g)) :=
      IsLocalization.Away.algebraMap_isUnit (φ g)
    rw [map_pow, map_pow]
    exact (hu.map eUc.toMonoidHom).pow m
  apply hunit.mul_left_cancel
  change eUc (algebraMap B (Localization.Away (φ g)) (φ g ^ m)) *
      ψ (IsLocalization.mk' (Localization.Away g) r (⟨g ^ m, m, rfl⟩ : Submonoid.powers g)) = _
  have hgm : eUc (algebraMap B (Localization.Away (φ g)) (φ g ^ m)) =
      ψ (algebraMap A (Localization.Away g) (g ^ m)) := by
    rw [← map_pow φ g m, h_alg (g ^ m)]
  rw [← map_mul eUc,
    IsLocalization.mk'_spec' (Localization.Away (φ g)) (φ r)
      (⟨φ g ^ m, m, rfl⟩ : Submonoid.powers (φ g)),
    hgm, ← map_mul ψ,
    IsLocalization.mk'_spec' (Localization.Away g) r (⟨g ^ m, m, rfl⟩ : Submonoid.powers g),
    h_alg r]

end ChartSectionCompatibility

section OpenImmersionTransport

/-- For an open immersion `f : X ⟶ Y` and an open `U ≤ f.opensRange`, the section map
`f.app U : Γ(Y, U) ⟶ Γ(X, f ⁻¹ᵁ U)` is an isomorphism. -/
theorem isIso_app_of_isOpenImmersion_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {U : Y.Opens} (hU : U ≤ f.opensRange) : IsIso (f.app U) := by
  have heq : U = f ''ᵁ (f ⁻¹ᵁ U) := by
    rw [f.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hU]
  rw [f.app_eq_appLE,
    f.appLE_congr le_rfl heq rfl (fun {_ _} g ↦ IsIso g), ← f.appIso_hom' (f ⁻¹ᵁ U)]
  infer_instance

/-- Canonical isomorphism of section rings $\Gamma(Y, W) \cong \Gamma(Z, \varphi(\psi^{-1}(W)))$
induced by a span of open immersions `φ : X ⟶ Z` and `ψ : X ⟶ Y` for `W ≤ ψ.opensRange`. -/
noncomputable def openImmersionSectionsIso {X Y Z : Scheme.{u}} (φ : X ⟶ Z) (ψ : X ⟶ Y)
    [IsOpenImmersion φ] [IsOpenImmersion ψ] (W : Y.Opens) (hW : W ≤ ψ.opensRange) :
    Γ(Y, W) ≅ Γ(Z, φ ''ᵁ (ψ ⁻¹ᵁ W)) :=
  @asIso _ _ _ _ (ψ.app W) (isIso_app_of_isOpenImmersion_of_le ψ hW) ≪≫ (φ.appIso (ψ ⁻¹ᵁ W)).symm

/-- Naturality of `openImmersionSectionsIso` with respect to open inclusions `W₁ ≤ W₂`. -/
theorem openImmersionSectionsIso_naturality {X Y Z : Scheme.{u}} (φ : X ⟶ Z) (ψ : X ⟶ Y)
    [IsOpenImmersion φ] [IsOpenImmersion ψ] {W₁ W₂ : Y.Opens}
    (h₁ : W₁ ≤ ψ.opensRange) (h₂ : W₂ ≤ ψ.opensRange) (hle : W₁ ≤ W₂) (s : Γ(Y, W₂)) :
    Z.presheaf.map (homOfLE (Scheme.Hom.image_mono φ (fun _ hx ↦ hle hx))).op
        ((openImmersionSectionsIso φ ψ W₂ h₂).hom s) =
      (openImmersionSectionsIso φ ψ W₁ h₁).hom (Y.presheaf.map (homOfLE hle).op s) := by
  apply (ConcreteCategory.bijective_of_isIso (φ.appIso (ψ ⁻¹ᵁ W₁)).hom).1
  have h1 : (φ.appIso (ψ ⁻¹ᵁ W₁)).hom
      (Z.presheaf.map (homOfLE (Scheme.Hom.image_mono φ (fun _ hx ↦ hle hx))).op
        ((openImmersionSectionsIso φ ψ W₂ h₂).hom s)) =
      X.presheaf.map (homOfLE (fun _ hx ↦ hle hx)).op (ψ.app W₂ s) := by
    change ((openImmersionSectionsIso φ ψ W₂ h₂).hom ≫
        Z.presheaf.map (homOfLE (Scheme.Hom.image_mono φ (fun _ hx ↦ hle hx))).op ≫
        (φ.appIso (ψ ⁻¹ᵁ W₁)).hom) s = _
    have hcomm : Z.presheaf.map (homOfLE (Scheme.Hom.image_mono φ (fun _ hx ↦ hle hx))).op ≫
        (φ.appIso (ψ ⁻¹ᵁ W₁)).hom =
        (φ.appIso (ψ ⁻¹ᵁ W₂)).hom ≫ X.presheaf.map (homOfLE (fun _ hx ↦ hle hx)).op := by
      rw [φ.appIso_hom' (ψ ⁻¹ᵁ W₁), φ.appIso_hom' (ψ ⁻¹ᵁ W₂),
        Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
    rw [hcomm, openImmersionSectionsIso]
    simp
  have h2 : (φ.appIso (ψ ⁻¹ᵁ W₁)).hom
      ((openImmersionSectionsIso φ ψ W₁ h₁).hom (Y.presheaf.map (homOfLE hle).op s)) =
      X.presheaf.map (homOfLE (fun _ hx ↦ hle hx)).op (ψ.app W₂ s) := by
    change (Y.presheaf.map (homOfLE hle).op ≫
        (openImmersionSectionsIso φ ψ W₁ h₁).hom ≫ (φ.appIso (ψ ⁻¹ᵁ W₁)).hom) s = _
    rw [openImmersionSectionsIso]
    simp only [Iso.trans_hom, asIso_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    exact ConcreteCategory.congr_hom (ψ.naturality (homOfLE hle).op) s
  rw [h1, h2]

/-- In a commutative square `g ≫ f = h ≫ p` where `g` and `h` are open immersions covering
`f ⁻¹ᵁ U` and `p ⁻¹ᵁ U` respectively, `p.app U` being an isomorphism implies `f.app U` is an
isomorphism. -/
theorem isIso_app_of_commSq_openImmersion {X Y Z W : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ X)
    (h : Z ⟶ W) (p : W ⟶ Y) [IsOpenImmersion g] [IsOpenImmersion h]
    (hsq : g ≫ f = h ≫ p) (U : Y.Opens)
    (hU_g : f ⁻¹ᵁ U ≤ g.opensRange) (hU_h : p ⁻¹ᵁ U ≤ h.opensRange) (hp : IsIso (p.app U)) :
    IsIso (f.app U) := by
  have hg : IsIso (g.app (f ⁻¹ᵁ U)) := isIso_app_of_isOpenImmersion_of_le g hU_g
  have hh : IsIso (h.app (p ⁻¹ᵁ U)) := isIso_app_of_isOpenImmersion_of_le h hU_h
  have hcomp : IsIso ((g ≫ f).app U) := by
    have h' : IsIso ((h ≫ p).app U) := by
      rw [Scheme.Hom.comp_app]
      exact @IsIso.comp_isIso _ _ _ _ _ (p.app U) (h.app (p ⁻¹ᵁ U)) hp hh
    rwa [hsq]
  rw [Scheme.Hom.comp_app] at hcomp
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (f.app U) (g.app (f ⁻¹ᵁ U)) hg hcomp

/-- The image of an affine open under an open immersion is an affine open. -/
theorem isAffineOpen_image_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {U : X.Opens} (hU : IsAffineOpen U) : IsAffineOpen (f ''ᵁ U) :=
  hU.image_of_isOpenImmersion f

/-- The preimage of an affine open contained in the image of an open immersion is an affine
open. -/
theorem isAffineOpen_preimage_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] {V : Y.Opens} (hV : IsAffineOpen V) (hVle : V ≤ f.opensRange) :
    IsAffineOpen (f ⁻¹ᵁ V) :=
  hV.preimage_of_isOpenImmersion f hVle

/-- Surjectivity of the Mayer–Vietoris difference map on two opens `U₁, U₂ ≤ ψ.opensRange`
transports along a span of open immersions `φ : Z ⟶ X`, `ψ : Z ⟶ Y` to the transported opens
`φ ''ᵁ (ψ ⁻¹ᵁ U₁)` and `φ ''ᵁ (ψ ⁻¹ᵁ U₂)`. -/
theorem exists_split_of_openImmersion {X Y Z : Scheme.{u}} (φ : Z ⟶ X) (ψ : Z ⟶ Y)
    [IsOpenImmersion φ] [IsOpenImmersion ψ] {U₁ U₂ : Y.Opens}
    (h₁ : U₁ ≤ ψ.opensRange) (h₂ : U₂ ≤ ψ.opensRange)
    (hsplit : ∀ c : Γ(Y, U₁ ⊓ U₂), ∃ (a : Γ(Y, U₁)) (b : Γ(Y, U₂)),
      Y.presheaf.map (homOfLE inf_le_left).op a -
        Y.presheaf.map (homOfLE inf_le_right).op b = c)
    (c : Γ(X, (φ ''ᵁ (ψ ⁻¹ᵁ U₁)) ⊓ (φ ''ᵁ (ψ ⁻¹ᵁ U₂)))) :
    ∃ (a : Γ(X, φ ''ᵁ (ψ ⁻¹ᵁ U₁))) (b : Γ(X, φ ''ᵁ (ψ ⁻¹ᵁ U₂))),
      X.presheaf.map (homOfLE inf_le_left).op a -
        X.presheaf.map (homOfLE inf_le_right).op b = c := by
  have heq : φ ''ᵁ (ψ ⁻¹ᵁ (U₁ ⊓ U₂)) = (φ ''ᵁ (ψ ⁻¹ᵁ U₁)) ⊓ (φ ''ᵁ (ψ ⁻¹ᵁ U₂)) := by
    ext x
    constructor
    · rintro ⟨z, ⟨hz₁, hz₂⟩, rfl⟩
      exact ⟨⟨z, hz₁, rfl⟩, ⟨z, hz₂, rfl⟩⟩
    · rintro ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, hz⟩⟩
      have hzz : z₂ = z₁ := φ.isOpenEmbedding.injective hz
      subst hzz
      exact ⟨z₂, ⟨hz₁, hz₂⟩, rfl⟩
  have h₁₂ : U₁ ⊓ U₂ ≤ ψ.opensRange := inf_le_left.trans h₁
  let τ : Γ(X, φ ''ᵁ (ψ ⁻¹ᵁ (U₁ ⊓ U₂))) ≅ Γ(X, (φ ''ᵁ (ψ ⁻¹ᵁ U₁)) ⊓ (φ ''ᵁ (ψ ⁻¹ᵁ U₂))) :=
    X.presheaf.mapIso (eqToIso heq.symm).op
  let c' : Γ(Y, U₁ ⊓ U₂) := (openImmersionSectionsIso φ ψ (U₁ ⊓ U₂) h₁₂).inv (τ.inv c)
  obtain ⟨a', b', hab'⟩ := hsplit c'
  refine ⟨(openImmersionSectionsIso φ ψ U₁ h₁).hom a',
    (openImmersionSectionsIso φ ψ U₂ h₂).hom b', ?_⟩
  have hle₁ : φ ''ᵁ (ψ ⁻¹ᵁ (U₁ ⊓ U₂)) ≤ φ ''ᵁ (ψ ⁻¹ᵁ U₁) :=
    Scheme.Hom.image_mono φ (fun _ hx ↦ hx.1)
  have hle₂ : φ ''ᵁ (ψ ⁻¹ᵁ (U₁ ⊓ U₂)) ≤ φ ''ᵁ (ψ ⁻¹ᵁ U₂) :=
    Scheme.Hom.image_mono φ (fun _ hx ↦ hx.2)
  have hL : X.presheaf.map (homOfLE inf_le_left).op ((openImmersionSectionsIso φ ψ U₁ h₁).hom a') =
      τ.hom ((openImmersionSectionsIso φ ψ (U₁ ⊓ U₂) h₁₂).hom
        (Y.presheaf.map (homOfLE inf_le_left).op a')) := by
    rw [← openImmersionSectionsIso_naturality φ ψ h₁₂ h₁ inf_le_left a']
    change (X.presheaf.map (homOfLE inf_le_left).op) _ =
      (X.presheaf.map (homOfLE hle₁).op ≫ X.presheaf.map (eqToIso heq.symm).hom.op) _
    rw [← Functor.map_comp]
    rfl
  have hR : X.presheaf.map (homOfLE inf_le_right).op ((openImmersionSectionsIso φ ψ U₂ h₂).hom b') =
      τ.hom ((openImmersionSectionsIso φ ψ (U₁ ⊓ U₂) h₁₂).hom
        (Y.presheaf.map (homOfLE inf_le_right).op b')) := by
    rw [← openImmersionSectionsIso_naturality φ ψ h₁₂ h₂ inf_le_right b']
    change (X.presheaf.map (homOfLE inf_le_right).op) _ =
      (X.presheaf.map (homOfLE hle₂).op ≫ X.presheaf.map (eqToIso heq.symm).hom.op) _
    rw [← Functor.map_comp]
    rfl
  rw [hL, hR, ← map_sub τ.hom.hom, ← map_sub (openImmersionSectionsIso φ ψ (U₁ ⊓ U₂) h₁₂).hom.hom,
    hab']
  change τ.hom (((openImmersionSectionsIso φ ψ (U₁ ⊓ U₂) h₁₂).inv ≫
      (openImmersionSectionsIso φ ψ (U₁ ⊓ U₂) h₁₂).hom) (τ.inv c)) = c
  simp only [Iso.inv_hom_id, ConcreteCategory.id_apply]
  change (τ.inv ≫ τ.hom) c = c
  simp

end OpenImmersionTransport

section Examples

example : IsAffineOpen ((𝟙 (Spec (.of ℤ))) ''ᵁ PrimeSpectrum.basicOpen (2 : ℤ)) ∧
    ∃ e : Localization.Away (2 : ℤ) ≃+*
        Γ(Spec (.of ℤ), (𝟙 (Spec (.of ℤ))) ''ᵁ PrimeSpectrum.basicOpen (2 : ℤ)),
      ∀ r : ℤ, e (algebraMap ℤ (Localization.Away (2 : ℤ)) r) =
        (Spec (.of ℤ)).presheaf.map
          (homOfLE (Scheme.Hom.image_mono (𝟙 (Spec (.of ℤ))) le_top)).op
          ((Scheme.Hom.appIso (𝟙 (Spec (.of ℤ))) ⊤).inv ((Scheme.ΓSpecIso (.of ℤ)).inv r)) :=
  ⟨isAffineOpen_image_primeSpectrum_basicOpen (𝟙 (Spec (.of ℤ))) (2 : ℤ),
    exists_awayEquiv_of_chart_basicOpen (𝟙 (Spec (.of ℤ))) (2 : ℤ)
      (Scheme.Hom.image_mono (𝟙 (Spec (.of ℤ))) le_top)
      (image_primeSpectrum_basicOpen (𝟙 (Spec (.of ℤ))) (2 : ℤ))⟩

end Examples

end PaperLib.AlgebraicGeometry
