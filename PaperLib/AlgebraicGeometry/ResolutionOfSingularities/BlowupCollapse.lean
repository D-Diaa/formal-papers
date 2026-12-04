module

public import PaperLib.AlgebraicGeometry.Blowup.CenterAlgebra
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Purity.BlowupProjectivity
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Purity.RegularNormalCrossings
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.Purity.VanDerWaerden
public import TauCeti.AlgebraicGeometry.Blowup.Product

import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.RingTheory.Ideal.Cotangent.LinearIndependent
import TauCeti.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Blowup Collapse on Noetherian Schemes and RNC Subdivisor Stability

This module establishes two general (under standard Lean axioms) infrastructure results used
throughout Lipman's
resolution and log resolution of excellent surfaces:

1. **Blowup collapse on Noetherian schemes (Stacks Project Tag `080B`)**: for any Noetherian scheme
   `Y`, any ideal sheaf `I` on `Y`, and any ideal sheaf `J` on `I.blowup`, there exists an ideal
   sheaf `K` on `Y` with `J.blowup ≅ K.blowup` over `Y` and
   `K.support = I.support ∪ I.blowupToBase '' J.support`.
2. **Regular normal crossings subdivisor stability and open-immersion functoriality**: if `D` is a
   regular normal crossings divisor (`IsRegularNormalCrossings`), `B` is an effective Cartier
   divisor, and `D ≤ B.radical`, then `B.radical.IsRegularNormalCrossings`; moreover,
   `IsRegularNormalCrossings` pulls back along open immersions and is invariant under isomorphisms.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open IsLocalRing TopologicalSpace

namespace AlgebraicGeometry

noncomputable section

/-! ### Part 1: Blowup Collapse on Noetherian Schemes (Stacks 080B) -/

section BlowupCollapse

open Scheme.IdealSheafData

/-- Regularity is preserved under localization at any submonoid. -/
private lemma isRegular_algebraMap_of_isLocalization {B T : Type*} [CommRing B] [CommRing T]
    [Algebra B T] (M : Submonoid B) [IsLocalization M T] {a : B} (ha : IsRegular a) :
    IsRegular (algebraMap B T a) := by
  have hleft : IsLeftRegular (algebraMap B T a) := by
    intro x y h
    dsimp only at h
    obtain ⟨⟨b₁, s₁⟩, hx⟩ := IsLocalization.surj M x
    obtain ⟨⟨b₂, s₂⟩, hy⟩ := IsLocalization.surj M y
    dsimp only at hx hy
    have hmul : algebraMap B T (a * (b₁ * s₂)) = algebraMap B T (a * (b₂ * s₁)) := by
      calc algebraMap B T (a * (b₁ * s₂))
          = (algebraMap B T a * (x * algebraMap B T s₁)) * algebraMap B T s₂ := by
            rw [map_mul, map_mul, ← hx]; ring
        _ = (algebraMap B T a * x) * (algebraMap B T s₁ * algebraMap B T s₂) := by ring
        _ = (algebraMap B T a * y) * (algebraMap B T s₁ * algebraMap B T s₂) := by rw [h]
        _ = (algebraMap B T a * (y * algebraMap B T s₂)) * algebraMap B T s₁ := by ring
        _ = algebraMap B T (a * (b₂ * s₁)) := by rw [hy, map_mul, map_mul]; ring
    obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists M T).mp hmul
    have ht' : a * ((t : B) * (b₁ * s₂)) = a * ((t : B) * (b₂ * s₁)) := by
      linear_combination ht
    have hcancel : (t : B) * (b₁ * s₂) = (t : B) * (b₂ * s₁) := ha.left ht'
    have hmul2 : x * algebraMap B T (s₁ * s₂) = y * algebraMap B T (s₁ * s₂) := by
      calc x * algebraMap B T (s₁ * s₂)
          = (x * algebraMap B T s₁) * algebraMap B T s₂ := by rw [map_mul, mul_assoc]
        _ = algebraMap B T (b₁ * s₂) := by rw [hx, map_mul]
        _ = algebraMap B T (b₂ * s₁) := (IsLocalization.eq_iff_exists M T).mpr ⟨t, hcancel⟩
        _ = (y * algebraMap B T s₂) * algebraMap B T s₁ := by rw [hy, map_mul]
        _ = y * algebraMap B T (s₁ * s₂) := by rw [map_mul]; ring
    exact (IsLocalization.map_units T (s₁ * s₂)).mul_right_cancel hmul2
  exact ⟨hleft, fun x y h ↦ hleft (by simpa [mul_comm] using h)⟩

/-- On an affine scheme, order between quasi-coherent ideal sheaves is checked on global
sections. -/
private lemma idealSheafData_le_of_ideal_top_le {Z : Scheme.{u}} [IsAffine Z]
    {K₁ K₂ : Z.IdealSheafData}
    (h : K₁.ideal ⟨⊤, isAffineOpen_top Z⟩ ≤ K₂.ideal ⟨⊤, isAffineOpen_top Z⟩) : K₁ ≤ K₂ := by
  intro U
  have hle : U ≤ ⟨⊤, isAffineOpen_top Z⟩ := fun _ _ ↦ trivial
  rw [← K₁.map_ideal hle, ← K₂.map_ideal hle]
  exact Ideal.map_mono h

/-- Transporting `blowupToBase` across an equality of ideal sheaves. -/
private lemma eqToIso_blowup_hom_blowupToBase {X : Scheme.{u}} {I J : X.IdealSheafData}
    (h : I = J) :
    (eqToIso (congrArg Scheme.IdealSheafData.blowup h)).hom ≫ J.blowupToBase = I.blowupToBase := by
  subst h
  simp

/-- On an affine scheme, `f.appLE ⊤ ⊤ le_rfl = f.appTop`. -/
private lemma appLE_top_top {X Y : Scheme.{u}} (f : X ⟶ Y) :
    f.appLE ⊤ ⊤ le_rfl = f.appTop := by
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

/-- Pure ring-theoretic denominator clearing along an away localization `r₂ : B₂ →+* Γ`. -/
private lemma exists_pow_mul_mem_of_isLocalization_away {R B₁ B₂ Γ : Type u}
    [CommRing R] [CommRing B₁] [CommRing B₂] [CommRing Γ]
    (φ₁ : R →+* B₁) (φ₂ : R →+* B₂) (r₁ : B₁ →+* Γ) (r₂ : B₂ →+* Γ)
    (hr : r₂.comp φ₂ = r₁.comp φ₁)
    {a₁ a₂ y₀ : R} {t z : B₂} {g : B₁} {k : ℕ} {J₁ : Ideal B₁} {J₂ : Ideal B₂}
    (ht : φ₂ a₁ = φ₂ a₂ * t) (hJ : J₂.map r₂ = J₁.map r₁)
    (hloc : let _ : Algebra B₂ Γ := r₂.toAlgebra; IsLocalization.Away t Γ)
    (hreg : IsRegular (φ₂ a₂)) (hg : g ∈ J₁)
    (hky₀ : φ₁ a₁ ^ k * g = φ₁ y₀) (hz : φ₂ a₂ ^ k * z = φ₂ y₀) :
    ∃ m : ℕ, t ^ m * z ∈ J₂ := by
  let _ : Algebra B₂ Γ := r₂.toAlgebra
  have hloc' : IsLocalization.Away t Γ := hloc
  have hreg_a₂ : IsRegular (r₂ (φ₂ a₂)) :=
    isRegular_algebraMap_of_isLocalization (Submonoid.powers t) hreg
  have hy₀_eq : r₂ (φ₂ y₀) = r₁ (φ₁ y₀) := congrFun (congrArg DFunLike.coe hr) y₀
  have ha₁_eq : r₂ (φ₂ a₁) = r₁ (φ₁ a₁) := congrFun (congrArg DFunLike.coe hr) a₁
  have hmul_eq : r₂ (φ₂ a₂) ^ k * r₂ z = r₂ (φ₂ a₂) ^ k * (r₂ (t ^ k) * r₁ g) := by
    calc r₂ (φ₂ a₂) ^ k * r₂ z
        = r₂ (φ₂ a₂ ^ k * z) := by rw [map_mul, map_pow]
      _ = r₂ (φ₂ y₀) := by rw [hz]
      _ = r₁ (φ₁ y₀) := hy₀_eq
      _ = r₁ (φ₁ a₁ ^ k * g) := by rw [hky₀]
      _ = r₁ (φ₁ a₁) ^ k * r₁ g := by rw [map_mul, map_pow]
      _ = r₂ (φ₂ a₁) ^ k * r₁ g := by rw [← ha₁_eq]
      _ = r₂ (φ₂ a₂ * t) ^ k * r₁ g := by rw [ht]
      _ = r₂ (φ₂ a₂) ^ k * (r₂ (t ^ k) * r₁ g) := by rw [map_mul, mul_pow, map_pow, mul_assoc]
  have hz_eq : r₂ z = r₂ (t ^ k) * r₁ g := (hreg_a₂.pow k).left hmul_eq
  have hz_mem : r₂ z ∈ J₂.map r₂ := by
    rw [hz_eq, hJ]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem r₁ hg)
  obtain ⟨⟨⟨c, hc⟩, ⟨_, ⟨m, rfl⟩⟩⟩, hcm⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers t) Γ).mp hz_mem
  have hcm' : algebraMap B₂ Γ (t ^ m * z) = algebraMap B₂ Γ c := by
    rw [map_mul, mul_comm]
    exact hcm
  obtain ⟨⟨_, ⟨l, rfl⟩⟩, hl⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers t) Γ).mp hcm'
  refine ⟨l + m, ?_⟩
  have hmul_c : t ^ (l + m) * z = t ^ l * c := by
    rw [pow_add, mul_assoc]
    exact hl
  rw [hmul_c]
  exact Ideal.mul_mem_left _ _ hc

/-- Pullback of an ideal sheaf on global sections of affine schemes is ideal map along `appTop`. -/
private lemma ideal_comap_top {X Z : Scheme.{u}} [IsAffine X] [IsAffine Z]
    (f : X ⟶ Z) (K : Z.IdealSheafData) :
    (K.comap f).ideal ⟨⊤, isAffineOpen_top X⟩ =
      (K.ideal ⟨⊤, isAffineOpen_top Z⟩).map f.appTop.hom := by
  rw [K.ideal_comap_of_le f ⟨⊤, isAffineOpen_top Z⟩ ⟨⊤, isAffineOpen_top X⟩ le_rfl,
    appLE_top_top]

/-- Abstract equality of ideal maps induced by a commutative square of affine charts. -/
private lemma ideal_comap_eq_of_comp_eq {W Z₁ Z₂ X : Scheme.{u}}
    [IsAffine W] [IsAffine Z₁] [IsAffine Z₂]
    (J : X.IdealSheafData) (ψ₁ : Z₁ ⟶ X) (ψ₂ : Z₂ ⟶ X)
    (f₁ : W ⟶ Z₁) (f₂ : W ⟶ Z₂) (h : f₁ ≫ ψ₁ = f₂ ≫ ψ₂) :
    ((J.comap ψ₂).ideal ⟨⊤, isAffineOpen_top Z₂⟩).map f₂.appTop.hom =
      ((J.comap ψ₁).ideal ⟨⊤, isAffineOpen_top Z₁⟩).map f₁.appTop.hom := by
  rw [← ideal_comap_top f₂ (J.comap ψ₂), ← ideal_comap_top f₁ (J.comap ψ₁),
    ← comap_comp, ← comap_comp, h]

/-- Abstract equality of ideal maps on `Spec` charts over a common affine overlap `W`. -/
private lemma ideal_comap_Spec_eq_of_comp_eq {W X : Scheme.{u}} {B₁ B₂ : Type u}
    [CommRing B₁] [CommRing B₂] [IsAffine W]
    (J : X.IdealSheafData) (ψ₁ : Spec (.of B₁) ⟶ X) (ψ₂ : Spec (.of B₂) ⟶ X)
    (f₁ : W ⟶ Spec (.of B₁)) (f₂ : W ⟶ Spec (.of B₂)) (h : f₁ ≫ ψ₁ = f₂ ≫ ψ₂) :
    (((J.comap ψ₂).ideal ⟨⊤, isAffineOpen_top _⟩).comap
        (Scheme.ΓSpecIso (.of B₂)).inv.hom).map
      ((Scheme.ΓSpecIso (.of B₂)).inv ≫ f₂.appTop).hom =
    (((J.comap ψ₁).ideal ⟨⊤, isAffineOpen_top _⟩).comap
        (Scheme.ΓSpecIso (.of B₁)).inv.hom).map
      ((Scheme.ΓSpecIso (.of B₁)).inv ≫ f₁.appTop).hom := by
  have hJ₂ : (((J.comap ψ₂).ideal ⟨⊤, isAffineOpen_top _⟩).comap
        (Scheme.ΓSpecIso (.of B₂)).inv.hom).map (Scheme.ΓSpecIso (.of B₂)).inv.hom =
      (J.comap ψ₂).ideal ⟨⊤, isAffineOpen_top _⟩ :=
    Ideal.map_comap_of_surjective (Scheme.ΓSpecIso (.of B₂)).inv.hom
      (Scheme.ΓSpecIso (.of B₂)).symm.commRingCatIsoToRingEquiv.surjective _
  have hJ₁ : (((J.comap ψ₁).ideal ⟨⊤, isAffineOpen_top _⟩).comap
        (Scheme.ΓSpecIso (.of B₁)).inv.hom).map (Scheme.ΓSpecIso (.of B₁)).inv.hom =
      (J.comap ψ₁).ideal ⟨⊤, isAffineOpen_top _⟩ :=
    Ideal.map_comap_of_surjective (Scheme.ΓSpecIso (.of B₁)).inv.hom
      (Scheme.ΓSpecIso (.of B₁)).symm.commRingCatIsoToRingEquiv.surjective _
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp, ← Ideal.map_map, ← Ideal.map_map, hJ₂, hJ₁]
  exact ideal_comap_eq_of_comp_eq J ψ₁ ψ₂ f₁ f₂ h

/-- The global sections of `W = PrimeSpectrum.basicOpen t` inside `Spec B` form the away
localization `B_t` along `(ΓSpecIso B).inv ≫ W.ι.appTop`. -/
private lemma isLocalization_away_basicOpen_sections (B : Type u) [CommRing B] (t : B) :
    let W : (Spec (.of B)).Opens := PrimeSpectrum.basicOpen t
    let _ : Algebra B Γ(W, ⊤) := ((Scheme.ΓSpecIso (.of B)).inv ≫ W.ι.appTop).hom.toAlgebra
    IsLocalization.Away t Γ(W, ⊤) := by
  intro W _
  let e0 : B ≃+* Γ(Spec (.of B), ⊤) := (Scheme.ΓSpecIso (.of B)).symm.commRingCatIsoToRingEquiv
  have hW_basic : W = (Spec (.of B)).basicOpen (e0 t) :=
    (AlgebraicGeometry.basicOpen_eq_of_affine (R := .of B) t).symm
  have hloc_basic : IsLocalization.Away (e0 t)
      Γ(Spec (.of B), (Spec (.of B)).basicOpen (e0 t)) :=
    (isAffineOpen_top (Spec (.of B))).isLocalization_basicOpen (e0 t)
  have hW_im : W.ι ''ᵁ ⊤ = (Spec (.of B)).basicOpen (e0 t) := by
    rw [← hW_basic]
    ext x
    simp
  let eW : Γ(Spec (.of B), (Spec (.of B)).basicOpen (e0 t)) ≃+* Γ(W, ⊤) :=
    ((Spec (.of B)).presheaf.mapIso (eqToIso hW_im).op ≪≫ W.ι.appIso ⊤).commRingCatIsoToRingEquiv
  have heq (c : B) : algebraMap B Γ(W, ⊤) c =
      eW (algebraMap Γ(Spec (.of B), ⊤)
        Γ(Spec (.of B), (Spec (.of B)).basicOpen (e0 t)) (e0 c)) := by
    change ((Scheme.ΓSpecIso (.of B)).inv ≫ W.ι.appTop) c =
      ((Scheme.ΓSpecIso (.of B)).inv ≫
        (Spec (.of B)).presheaf.map (homOfLE le_top).op ≫
        (Spec (.of B)).presheaf.map (eqToHom hW_im).op ≫
        (W.ι.appIso ⊤).hom) c
    congr 1
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.map_appLE, appLE_top_top]
  refine ⟨fun ⟨_, ⟨n, rfl⟩⟩ ↦ ?_, fun x ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · have hu : IsUnit (algebraMap Γ(Spec (.of B), ⊤)
        Γ(Spec (.of B), (Spec (.of B)).basicOpen (e0 t)) (e0 t ^ n)) := by
      rw [map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit (e0 t)).pow n
    rw [heq, map_pow]
    exact hu.map eW
  · obtain ⟨⟨b, ⟨_, ⟨n, rfl⟩⟩⟩, hb⟩ :=
      IsLocalization.surj (Submonoid.powers (e0 t)) (eW.symm x)
    refine ⟨⟨e0.symm b, ⟨t ^ n, ⟨n, rfl⟩⟩⟩, ?_⟩
    have h1 := congrArg eW hb
    simp only [map_mul, RingEquiv.apply_symm_apply] at h1
    rw [heq, heq, map_pow, RingEquiv.apply_symm_apply]
    exact h1
  · rw [heq, heq] at hxy
    have hxy' := eW.injective hxy
    obtain ⟨⟨_, ⟨n, rfl⟩⟩, hn⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers (e0 t)) _).mp hxy'
    refine ⟨⟨t ^ n, ⟨n, rfl⟩⟩, e0.injective ?_⟩
    simpa [map_mul, map_pow] using hn

/-- Every point of `Proj (reesAlgebra.grade I₀)` lies in some standard affine blowup chart. -/
private lemma exists_mem_range_affineBlowupι {R : Type u} [CommRing R] (I₀ : Ideal R)
    (z : Proj (reesAlgebra.grade I₀)) :
    ∃ (a : R) (ha : a ∈ I₀),
      z ∈ Set.range (TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away a) ha) := by
  let s : ↥I₀ → R := Subtype.val
  have hs : Ideal.span (Set.range s) = I₀ := by rw [Subtype.range_coe, Ideal.span_eq]
  have htop := TauCeti.AlgebraicGeometry.iSup_opensRange_affineBlowupι hs
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (htop.ge (Set.mem_univ z))
  exact ⟨a.1, a.2, ha⟩

/-- Abstract monotonicity helper for `((I.comap π)^N * J).comap φ ≤ (KN.comap π).comap φ`. -/
private lemma comap_pow_mul_le_of_le {Z Y X : Scheme.{u}} (φ : Z ⟶ Y) (π : Y ⟶ X)
    (I KN : X.IdealSheafData) (J : Y.IdealSheafData) {n N : ℕ} (hle : n ≤ N)
    (hmono : I ^ (N - n) * (((I.comap π) ^ n * J).map π) ≤ KN)
    (hbase : (((I.comap π) ^ n * J).map π).comap (φ ≫ π) = ((I.comap π) ^ n * J).comap φ) :
    ((I.comap π) ^ N * J).comap φ ≤ (KN.comap π).comap φ := by
  have hpow : (I.comap π) ^ N * J = (I.comap π) ^ (N - n) * ((I.comap π) ^ n * J) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  rw [hpow, comap_mul, ← hbase, ← comap_pow, ← comap_comp, ← comap_mul, ← comap_comp]
  exact comap_mono (φ ≫ π) hmono

/-- Membership in `(L.map π).ideal U` is tested on any family of affine open charts covering
`π ⁻¹ᵁ U`. -/
private lemma mem_ideal_map_iff_of_openCover {X Y : Scheme.{u}} (π : X ⟶ Y) [QuasiCompact π]
    (L : X.IdealSheafData) (U : Y.affineOpens) {ι : Type*} {B : ι → Type u}
    [∀ i, CommRing (B i)] (φ : ∀ i, Γ(Y, U) →+* B i)
    (ψ : ∀ i, Spec (.of (B i)) ⟶ X) [∀ i, IsOpenImmersion (ψ i)]
    (hcomp : ∀ i, ψ i ≫ π = Spec.map (CommRingCat.ofHom (φ i)) ≫ U.2.fromSpec)
    (hcov : ⨆ i, (ψ i).opensRange = π ⁻¹ᵁ U.1) (y : Γ(Y, U)) :
    y ∈ (L.map π).ideal U ↔
      ∀ i, φ i y ∈ ((L.comap (ψ i)).ideal ⟨⊤, isAffineOpen_top _⟩).comap
        (Scheme.ΓSpecIso (.of (B i))).inv.hom := by
  have hle (i : ι) : (ψ i).opensRange ≤ π ⁻¹ᵁ U.1 := hcov ▸ le_iSup (fun j ↦ (ψ j).opensRange) i
  have hchar : y ∈ (L.map π).ideal U ↔
      ∀ i, (π.appLE U.1 (ψ i).opensRange (hle i)).hom y ∈
        L.ideal ⟨(ψ i).opensRange, isAffineOpen_opensRange (ψ i)⟩ := by
    rw [Scheme.IdealSheafData.map, Scheme.Hom.ker_apply, RingHom.mem_ker]
    change L.subschemeι.app (π ⁻¹ᵁ U.1) (π.app U.1 y) = 0 ↔ _
    constructor
    · intro hy i
      have hres : L.subscheme.presheaf.map
            (homOfLE (Scheme.Hom.preimage_mono L.subschemeι (hle i))).op
            (L.subschemeι.app (π ⁻¹ᵁ U.1) (π.app U.1 y)) = 0 := by
        rw [hy, map_zero]
      have hnat := ConcreteCategory.congr_hom
        (L.subschemeι.naturality (homOfLE (hle i)).op) (π.app U.1 y)
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hnat
      have heq : (L.subschemeι.app (ψ i).opensRange)
            ((π.appLE U.1 (ψ i).opensRange (hle i)).hom y) = 0 := by
        change (L.subschemeι.app (ψ i).opensRange)
          (X.presheaf.map (homOfLE (hle i)).op (π.app U.1 y)) = 0
        exact hnat.trans hres
      rw [← L.ker_subschemeι, Scheme.Hom.ker_apply, RingHom.mem_ker]
      exact heq
    · intro hy
      refine L.subscheme.IsSheaf.section_ext fun z hz ↦ ?_
      have hz' : L.subschemeι z ∈ π ⁻¹ᵁ U.1 := hz
      rw [← hcov] at hz'
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hz'
      refine ⟨L.subschemeι ⁻¹ᵁ (ψ i).opensRange,
        Scheme.Hom.preimage_mono L.subschemeι (hle i), hi, ?_⟩
      rw [map_zero]
      have hyi : (L.subschemeι.app (ψ i).opensRange)
            (X.presheaf.map (homOfLE (hle i)).op (π.app U.1 y)) = 0 := by
        have hmem := hy i
        rw [← L.ker_subschemeι, Scheme.Hom.ker_apply, RingHom.mem_ker] at hmem
        exact hmem
      have hnat := ConcreteCategory.congr_hom
        (L.subschemeι.naturality (homOfLE (hle i)).op) (π.app U.1 y)
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hnat
      exact hnat.symm.trans hyi
  rw [hchar]
  refine forall_congr' fun i ↦ ?_
  have hpre : (⊤ : (Spec (.of (B i))).Opens) ≤ ψ i ⁻¹ᵁ (ψ i).opensRange := fun x _ ↦ ⟨x, rfl⟩
  have hmap_eq : (ψ i).appLE (ψ i).opensRange ⊤ hpre =
      (X.presheaf.map (eqToHom (Scheme.Hom.image_top_eq_opensRange (ψ i))).op) ≫
        ((ψ i).appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
  have hiso : IsIso ((ψ i).appLE (ψ i).opensRange ⊤ hpre) := by
    rw [hmap_eq]; infer_instance
  let e : Γ(X, (ψ i).opensRange) ≃+* Γ(Spec (.of (B i)), ⊤) :=
    (asIso ((ψ i).appLE (ψ i).opensRange ⊤ hpre)).commRingCatIsoToRingEquiv
  have hid : (L.comap (ψ i)).ideal ⟨⊤, isAffineOpen_top _⟩ =
      (L.ideal ⟨(ψ i).opensRange, isAffineOpen_opensRange (ψ i)⟩).map e.toRingHom :=
    L.ideal_comap_of_le (ψ i) ⟨(ψ i).opensRange, isAffineOpen_opensRange (ψ i)⟩
      ⟨⊤, isAffineOpen_top _⟩ hpre
  have hmem_iff (z : Γ(X, (ψ i).opensRange)) :
      z ∈ L.ideal ⟨(ψ i).opensRange, isAffineOpen_opensRange (ψ i)⟩ ↔
        e z ∈ (L.comap (ψ i)).ideal ⟨⊤, isAffineOpen_top _⟩ := by
    rw [hid]
    exact ⟨fun hz ↦ Ideal.mem_map_of_mem e.toRingHom hz, fun hz ↦ by
      have h1 := Ideal.mem_map_of_mem e.symm.toRingHom hz
      have hid_e : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ := by ext w; simp
      rw [Ideal.map_map, hid_e, Ideal.map_id] at h1
      simpa using h1⟩
  rw [hmem_iff]
  have happ : e ((π.appLE U.1 (ψ i).opensRange (hle i)).hom y) =
      (Scheme.ΓSpecIso (.of (B i))).inv.hom (φ i y) := by
    change ((π.appLE U.1 (ψ i).opensRange (hle i) ≫
      (ψ i).appLE (ψ i).opensRange ⊤ hpre).hom) y = _
    rw [Scheme.Hom.appLE_comp_appLE]
    have hcomp_app : (ψ i ≫ π).appLE U.1 ⊤ (by
        rw [Scheme.Hom.comp_preimage]
        exact hpre.trans (Scheme.Hom.preimage_mono (ψ i) (hle i))) =
        (Spec.map (CommRingCat.ofHom (φ i)) ≫ U.2.fromSpec).appLE U.1 ⊤ (by
          rw [Scheme.Hom.comp_preimage, U.2.fromSpec_preimage_self]; exact le_rfl) := by
      congr 1
      exact hcomp i
    rw [hcomp_app]
    have hpre_from : (⊤ : (Spec Γ(Y, U)).Opens) ≤ U.2.fromSpec ⁻¹ᵁ U.1 :=
      U.2.fromSpec_preimage_self.ge
    have hpre_spec : (⊤ : (Spec (.of (B i))).Opens) ≤
        Spec.map (CommRingCat.ofHom (φ i)) ⁻¹ᵁ ⊤ := le_rfl
    rw [← Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom (φ i))) U.2.fromSpec
      U.1 ⊤ ⊤ hpre_from hpre_spec, U.2.fromSpec_appLE_self hpre_from,
      appLE_top_top, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  rw [happ, Ideal.mem_comap]

/-- Clearing denominators on the overlap of two affine blowup charts over an affine open `U`. -/
private lemma exists_pow_mul_mem_ideal_on_chart {Y : Scheme.{u}}
    (I : Y.IdealSheafData) (J : I.blowup.IdealSheafData) (U : Y.affineOpens)
    {a₁ a₂ : Γ(Y, U)} (ha₁ : a₁ ∈ I.ideal U) (ha₂ : a₂ ∈ I.ideal U)
    {k : ℕ} {y₀ : Γ(Y, U)}
    {g : (I.ideal U).affineBlowup a₁ (Localization.Away a₁)}
    {z : (I.ideal U).affineBlowup a₂ (Localization.Away a₂)}
    (hg : g ∈ ((J.comap (TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away a₁) ha₁ ≫
        I.blowupChart (U.2 : IsAffineOpen U.1))).ideal ⟨⊤, isAffineOpen_top _⟩).comap
      (Scheme.ΓSpecIso (.of ((I.ideal U).affineBlowup a₁ (Localization.Away a₁)))).inv.hom)
    (hky₀ : algebraMap Γ(Y, U) ((I.ideal U).affineBlowup a₁ (Localization.Away a₁)) a₁ ^ k * g =
      algebraMap Γ(Y, U) ((I.ideal U).affineBlowup a₁ (Localization.Away a₁)) y₀)
    (hz : algebraMap Γ(Y, U) ((I.ideal U).affineBlowup a₂ (Localization.Away a₂)) a₂ ^ k * z =
      algebraMap Γ(Y, U) ((I.ideal U).affineBlowup a₂ (Localization.Away a₂)) y₀) :
    ∃ m : ℕ,
      (⟨TauCeti.Localization.divBy a₁ a₂, Ideal.divBy_mem_affineBlowup ha₁⟩ :
          (I.ideal U).affineBlowup a₂ (Localization.Away a₂)) ^ m * z ∈
        ((J.comap (TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away a₂) ha₂ ≫
            I.blowupChart (U.2 : IsAffineOpen U.1))).ideal ⟨⊤, isAffineOpen_top _⟩).comap
          (Scheme.ΓSpecIso (.of ((I.ideal U).affineBlowup a₂ (Localization.Away a₂)))).inv.hom := by
  let hU : IsAffineOpen U.1 := U.2
  let R := Γ(Y, U)
  let I₀ : Ideal R := I.ideal U
  let S₁ := Localization.Away a₁
  let S₂ := Localization.Away a₂
  let B₁ := I₀.affineBlowup a₁ S₁
  let B₂ := I₀.affineBlowup a₂ S₂
  let φ₁ : R →+* B₁ := algebraMap R B₁
  let φ₂ : R →+* B₂ := algebraMap R B₂
  let ψ₁ : Spec (.of B₁) ⟶ I.blowup :=
    TauCeti.AlgebraicGeometry.affineBlowupι S₁ ha₁ ≫ I.blowupChart hU
  let ψ₂ : Spec (.of B₂) ⟶ I.blowup :=
    TauCeti.AlgebraicGeometry.affineBlowupι S₂ ha₂ ≫ I.blowupChart hU
  let J₁ : Ideal B₁ :=
    ((J.comap ψ₁).ideal ⟨⊤, isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso (.of B₁)).inv.hom
  let J₂ : Ideal B₂ :=
    ((J.comap ψ₂).ideal ⟨⊤, isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso (.of B₂)).inv.hom
  let t : B₂ := ⟨TauCeti.Localization.divBy a₁ a₂, Ideal.divBy_mem_affineBlowup ha₁⟩
  have ht_eq : φ₂ a₁ = φ₂ a₂ * t :=
    Subtype.ext (TauCeti.Localization.algebraMap_mul_divBy a₁ a₂ (S := S₂)).symm
  have hcomp₁ : ψ₁ ≫ I.blowupToBase = Spec.map (CommRingCat.ofHom φ₁) ≫ hU.fromSpec := by
    dsimp only [ψ₁, φ₁]
    rw [Category.assoc, I.blowupChart_blowupToBase hU,
      TauCeti.AlgebraicGeometry.toSpecCoeff_reesAlgebra, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [Category.assoc]
    exact TauCeti.AlgebraicGeometry.affineBlowupι_toSpecZero S₁ ha₁
  have hcomp₂ : ψ₂ ≫ I.blowupToBase = Spec.map (CommRingCat.ofHom φ₂) ≫ hU.fromSpec := by
    dsimp only [ψ₂, φ₂]
    rw [Category.assoc, I.blowupChart_blowupToBase hU,
      TauCeti.AlgebraicGeometry.toSpecCoeff_reesAlgebra, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [Category.assoc]
    exact TauCeti.AlgebraicGeometry.affineBlowupι_toSpecZero S₂ ha₂
  let W : (Spec (.of B₂)).Opens := PrimeSpectrum.basicOpen t
  have hW_eq : ψ₂ ⁻¹ᵁ ψ₁.opensRange = W := by
    dsimp only [ψ₁, ψ₂]
    rw [Scheme.Hom.comp_preimage]
    have him : I.blowupChart hU ⁻¹ᵁ (TauCeti.AlgebraicGeometry.affineBlowupι S₁ ha₁ ≫
          I.blowupChart hU).opensRange =
        (TauCeti.AlgebraicGeometry.affineBlowupι S₁ ha₁).opensRange := by
      ext p
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨q, (I.blowupChart hU).isOpenEmbedding.injective hq⟩
      · rintro ⟨q, rfl⟩
        exact ⟨q, rfl⟩
    rw [him, TauCeti.AlgebraicGeometry.opensRange_affineBlowupι S₁ ha₁,
      TauCeti.AlgebraicGeometry.affineBlowupι_preimage_basicOpen S₂ ha₂ ha₁]
  have hrange_le : Set.range (W.ι ≫ ψ₂) ⊆ Set.range ψ₁ := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    have hx' : x ∈ ψ₂ ⁻¹ᵁ ψ₁.opensRange := hW_eq.symm ▸ hx
    exact hx'
  let β : (W : Scheme.{u}) ⟶ Spec (.of B₁) := IsOpenImmersion.lift ψ₁ (W.ι ≫ ψ₂) hrange_le
  have hβ : β ≫ ψ₁ = W.ι ≫ ψ₂ := IsOpenImmersion.lift_fac _ _ _
  have hW_basic : W = (Spec (.of B₂)).basicOpen ((Scheme.ΓSpecIso (.of B₂)).inv t) := by
    simpa [W] using (AlgebraicGeometry.basicOpen_eq_of_affine (R := .of B₂) t).symm
  have hW_aff : IsAffineOpen W := hW_basic ▸ (isAffineOpen_top _).basicOpen _
  have _ : IsAffine (W : Scheme.{u}) := hW_aff
  let r₂ : B₂ →+* Γ(W, ⊤) := ((Scheme.ΓSpecIso (.of B₂)).inv ≫ W.ι.appTop).hom
  let r₁ : B₁ →+* Γ(W, ⊤) := ((Scheme.ΓSpecIso (.of B₁)).inv ≫ β.appTop).hom
  have hr_comm : r₂.comp φ₂ = r₁.comp φ₁ := by
    have hspec : W.ι ≫ Spec.map (CommRingCat.ofHom φ₂) = β ≫ Spec.map (CommRingCat.ofHom φ₁) := by
      refine (cancel_mono hU.fromSpec).mp ?_
      calc (W.ι ≫ Spec.map (CommRingCat.ofHom φ₂)) ≫ hU.fromSpec
          = W.ι ≫ Spec.map (CommRingCat.ofHom φ₂) ≫ hU.fromSpec := Category.assoc _ _ _
        _ = W.ι ≫ ψ₂ ≫ I.blowupToBase := by rw [hcomp₂]
        _ = (W.ι ≫ ψ₂) ≫ I.blowupToBase := (Category.assoc _ _ _).symm
        _ = (β ≫ ψ₁) ≫ I.blowupToBase := by rw [hβ]
        _ = β ≫ ψ₁ ≫ I.blowupToBase := Category.assoc _ _ _
        _ = β ≫ Spec.map (CommRingCat.ofHom φ₁) ≫ hU.fromSpec := by rw [hcomp₁]
        _ = (β ≫ Spec.map (CommRingCat.ofHom φ₁)) ≫ hU.fromSpec := (Category.assoc _ _ _).symm
    have htop := congrArg (fun f ↦ (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) hspec
    simp only [Scheme.Hom.comp_appTop] at htop
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      ← Category.assoc ((Scheme.ΓSpecIso (.of R)).inv), ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc, Category.assoc] at htop
    ext x
    exact ConcreteCategory.congr_hom htop x
  have hJmap : J₂.map r₂ = J₁.map r₁ :=
    ideal_comap_Spec_eq_of_comp_eq J ψ₁ ψ₂ β W.ι hβ
  exact exists_pow_mul_mem_of_isLocalization_away φ₁ φ₂ r₁ r₂ hr_comm ht_eq hJmap
    (isLocalization_away_basicOpen_sections B₂ t)
    (Ideal.isRegular_algebraMap_affineBlowup (I := I₀) (a := a₂) (S := S₂))
    hg hky₀ hz

/-- An affine blowup ring of a finitely generated ideal over a Noetherian ring is Noetherian. -/
private lemma isNoetherianRing_affineBlowup {R : Type u} [CommRing R] [IsNoetherianRing R]
    {I₀ : Ideal R} {r : ℕ} {a : Fin r → R} (ha_span : Ideal.span (Set.range a) = I₀)
    (ha : ∀ i, a i ∈ I₀) (i : Fin r) :
    IsNoetherianRing (I₀.affineBlowup (a i) (Localization.Away (a i))) := by
  classical
  let S := Localization.Away (a i)
  let B := I₀.affineBlowup (a i) S
  have hfin : Algebra.FiniteType R B := by
    refine ⟨⟨(Finset.univ.image fun j : Fin r ↦
      (⟨TauCeti.Localization.divBy (a j) (a i),
        Ideal.divBy_mem_affineBlowup (ha j)⟩ : B)), ?_⟩⟩
    apply Subalgebra.ext
    intro x
    simp only [Algebra.mem_top, iff_true]
    have hx : x.1 ∈ Algebra.adjoin R
        ((fun b ↦ (TauCeti.Localization.divBy b (a i) : S)) '' Set.range a) := by
      rw [← Ideal.affineBlowup_eq_adjoin_of_span_eq (a := a i) (S := S) ha_span]
      exact x.2
    have hsub : Subalgebra.map (I₀.affineBlowup (a i) S).val
        (Algebra.adjoin R ((Finset.univ.image fun j : Fin r ↦
          (⟨TauCeti.Localization.divBy (a j) (a i),
            Ideal.divBy_mem_affineBlowup (ha j)⟩ : B)) : Set B)) =
        Algebra.adjoin R
          ((fun b ↦ (TauCeti.Localization.divBy b (a i) : S)) '' Set.range a) := by
      rw [AlgHom.map_adjoin]
      congr 1
      ext s
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨a j, ⟨j, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [← hsub] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    exact (Subtype.ext hyx) ▸ hy
  exact Algebra.FiniteType.isNoetherianRing R B

/-- Ring-level pullback of `(L ^ n * J)` to an affine chart `ψ : Spec B ⟶ X` on which `L`
is principal, generated by `b`. -/
private lemma ideal_comap_pow_mul_spec {X : Scheme.{u}} {B : Type u} [CommRing B]
    (L J : X.IdealSheafData) (ψ : Spec (.of B) ⟶ X) {b : B}
    (hL : L.comap ψ = ofIdealTop ((Ideal.span {b}).map (Scheme.ΓSpecIso (.of B)).inv.hom))
    (n : ℕ) :
    (((L ^ n * J).comap ψ).ideal ⟨⊤, isAffineOpen_top _⟩).comap
        (Scheme.ΓSpecIso (.of B)).inv.hom =
      Ideal.span {b ^ n} *
        (((J.comap ψ).ideal ⟨⊤, isAffineOpen_top _⟩).comap
          (Scheme.ΓSpecIso (.of B)).inv.hom) := by
  have hpow_eq : (L ^ n * J).comap ψ =
      ofIdealTop ((Ideal.span {b ^ n}).map (Scheme.ΓSpecIso (.of B)).inv.hom) *
        (J.comap ψ) := by
    rw [comap_mul, comap_pow, hL, ← ofIdealTop_pow, ← Ideal.map_pow, Ideal.span_singleton_pow]
  rw [hpow_eq, ideal_mul, Pi.mul_apply, ofIdealTop_ideal]
  have htop_id : ((Spec (.of B)).presheaf.map
      (homOfLE (le_rfl : (⊤ : (Spec (.of B)).Opens) ≤ ⊤)).op).hom = RingHom.id _ := by
    simp
  rw [htop_id, Ideal.map_id]
  let e : B ≃+* Γ(Spec (.of B), ⊤) := (Scheme.ΓSpecIso (.of B)).symm.commRingCatIsoToRingEquiv
  change ((Ideal.span {b ^ n}).map e.toRingHom *
    (J.comap ψ).ideal ⟨⊤, isAffineOpen_top _⟩).comap e.toRingHom =
      Ideal.span {b ^ n} * ((J.comap ψ).ideal ⟨⊤, isAffineOpen_top _⟩).comap e.toRingHom
  have hrew (K : Ideal Γ(Spec (.of B), ⊤)) : K.comap e.toRingHom = K.map e.symm.toRingHom := by
    ext z
    rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective e.symm.toRingHom e.symm.surjective]
    constructor
    · intro hz; exact ⟨e z, hz, e.symm_apply_apply z⟩
    · rintro ⟨w, hw, rfl⟩; simpa using hw
  have hid_e : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ := by ext w; simp
  rw [hrew, Ideal.map_mul, Ideal.map_map, hid_e, Ideal.map_id, ← hrew]

/-- If two ideal sheaves on `X` agree after pullback along a family of open immersions `ψ i`
whose ranges cover the range of an open immersion `ψ'`, then they agree after pullback along `ψ'`.
-/
private lemma comap_eq_of_opensRange_le_iSup {X Z : Scheme.{u}} {ι : Type*}
    {Zᵢ : ι → Scheme.{u}} (ψ : ∀ i, Zᵢ i ⟶ X) [∀ i, IsOpenImmersion (ψ i)]
    (ψ' : Z ⟶ X) [IsOpenImmersion ψ'] (hle : ψ'.opensRange ≤ ⨆ i, (ψ i).opensRange)
    {L₁ L₂ : X.IdealSheafData} (h : ∀ i, L₁.comap (ψ i) = L₂.comap (ψ i)) :
    L₁.comap ψ' = L₂.comap ψ' := by
  let 𝒰 : Z.OpenCover :=
    { I₀ := ι
      X := fun i ↦ ((ψ' ⁻¹ᵁ (ψ i).opensRange : Z.Opens) : Scheme.{u})
      f := fun i ↦ (ψ' ⁻¹ᵁ (ψ i).opensRange).ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun x ↦ ?_, inferInstance⟩
        obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hle ⟨x, rfl⟩)
        exact ⟨i, ⟨x, hi⟩, rfl⟩ }
  refine Scheme.IdealSheafData.ext_of_comap_openCover 𝒰 fun i ↦ ?_
  have hrange : Set.range ((ψ' ⁻¹ᵁ (ψ i).opensRange).ι ≫ ψ') ⊆ Set.range (ψ i) := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    exact hx
  let β := IsOpenImmersion.lift (ψ i) ((ψ' ⁻¹ᵁ (ψ i).opensRange).ι ≫ ψ') hrange
  have hβ : β ≫ ψ i = (ψ' ⁻¹ᵁ (ψ i).opensRange).ι ≫ ψ' := IsOpenImmersion.lift_fac _ _ _
  change (L₁.comap ψ').comap (ψ' ⁻¹ᵁ (ψ i).opensRange).ι =
    (L₂.comap ψ').comap (ψ' ⁻¹ᵁ (ψ i).opensRange).ι
  rw [← comap_comp, ← hβ, comap_comp, h i, ← comap_comp, hβ, comap_comp]

private lemma affineOpenProp {Y : Scheme.{u}} (U : Y.affineOpens) : IsAffineOpen U.1 := U.2

/-- Standard affine blowup chart morphism into `I.blowup` over an affine open `U` and `a ∈ I(U)`. -/
private noncomputable def blowupAffineChartMap {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {U : Y.Opens} (hU : IsAffineOpen U) {a : Γ(Y, U)} (ha : a ∈ I.ideal ⟨U, hU⟩) :
    Spec (.of ((I.ideal ⟨U, hU⟩).affineBlowup a (Localization.Away a))) ⟶ I.blowup :=
  TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away a) ha ≫ I.blowupChart hU

private lemma isOpenImmersion_blowupAffineChartMap {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {U : Y.Opens} (hU : IsAffineOpen U) {a : Γ(Y, U)} (ha : a ∈ I.ideal ⟨U, hU⟩) :
    IsOpenImmersion (blowupAffineChartMap I hU ha) :=
  IsOpenImmersion.comp (TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away a) ha)
    (I.blowupChart hU)

/-- Local step of Stacks 080B: over a single affine open `U` of a Noetherian scheme `Y`,
there exists `n_U : ℕ` such that on every affine blowup chart over `U`,
`(((I.comap π) ^ n_U * J).map π).comap (ψ ≫ π) = ((I.comap π) ^ n_U * J).comap ψ`. -/
private lemma exists_nat_comap_map_eq_on_affine {Y : Scheme.{u}} [IsNoetherian Y]
    (I : Y.IdealSheafData) (J : I.blowup.IdealSheafData) (U : Y.affineOpens) :
    ∃ n : ℕ, ∀ (a : Γ(Y, U.1)) (ha : a ∈ I.ideal ⟨U.1, affineOpenProp U⟩),
      let ψ := blowupAffineChartMap I (affineOpenProp U) ha
      (((I.comap I.blowupToBase) ^ n * J).map I.blowupToBase).comap (ψ ≫ I.blowupToBase) =
        ((I.comap I.blowupToBase) ^ n * J).comap ψ := by
  classical
  let hU : IsAffineOpen U.1 := affineOpenProp U
  set π := I.blowupToBase
  let R := Γ(Y, U.1)
  have _ : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U.1, hU⟩
  let I₀ : Ideal R := I.ideal ⟨U.1, hU⟩
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian I₀ : I₀.FG)
  let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
  let r : ℕ := G.card
  let a : Fin r → R := fun i ↦ (eG i).1
  have ha_span : Ideal.span (Set.range a) = I₀ := by
    have hrange : Set.range a = (G : Set R) := by
      ext x
      simp only [Set.mem_range, a, Finset.mem_coe]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eG i).2, fun hx ↦ ⟨eG.symm ⟨x, hx⟩, by simp⟩⟩
    rw [hrange, ← Ideal.submodule_span_eq, hG]
  have ha (i : Fin r) : a i ∈ I₀ := ha_span ▸ Ideal.subset_span ⟨i, rfl⟩
  let S : Fin r → Type u := fun i ↦ Localization.Away (a i)
  let B : Fin r → Type u := fun i ↦ I₀.affineBlowup (a i) (S i)
  let φ : ∀ i : Fin r, R →+* B i := fun i ↦ algebraMap R (B i)
  let ψ : ∀ i : Fin r, Spec (.of (B i)) ⟶ I.blowup :=
    fun i ↦ TauCeti.AlgebraicGeometry.affineBlowupι (S i) (ha i) ≫ I.blowupChart hU
  have _ (i : Fin r) : IsOpenImmersion (ψ i) :=
    IsOpenImmersion.comp (TauCeti.AlgebraicGeometry.affineBlowupι (S i) (ha i)) (I.blowupChart hU)
  have hcomp (i : Fin r) : ψ i ≫ π = Spec.map (CommRingCat.ofHom (φ i)) ≫ hU.fromSpec := by
    dsimp only [ψ, π, φ]
    rw [Category.assoc, I.blowupChart_blowupToBase hU,
      TauCeti.AlgebraicGeometry.toSpecCoeff_reesAlgebra, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [Category.assoc]
    exact TauCeti.AlgebraicGeometry.affineBlowupι_toSpecZero (S i) (ha i)
  have hcov : ⨆ i : Fin r, (ψ i).opensRange = π ⁻¹ᵁ U.1 := by
    apply le_antisymm
    · refine iSup_le fun i ↦ ?_
      rw [← I.opensRange_blowupChart hU]
      rintro _ ⟨x, rfl⟩
      exact ⟨TauCeti.AlgebraicGeometry.affineBlowupι (S i) (ha i) x, rfl⟩
    · intro x hx
      rw [← I.opensRange_blowupChart hU] at hx
      obtain ⟨z, rfl⟩ := hx
      have htop := TauCeti.AlgebraicGeometry.iSup_opensRange_affineBlowupι (I := I₀) ha_span
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (htop.ge (Set.mem_univ z))
      obtain ⟨w, rfl⟩ := hi
      exact Opens.mem_iSup.mpr ⟨i, ⟨w, rfl⟩⟩
  have hBnoeth (i : Fin r) : IsNoetherianRing (B i) :=
    isNoetherianRing_affineBlowup ha_span ha i
  let Ji : ∀ i : Fin r, Ideal (B i) := fun i ↦
    ((J.comap (ψ i)).ideal ⟨⊤, isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso (.of (B i))).inv.hom
  have hIcomap (i : Fin r) :
      (I.comap π).comap (ψ i) =
        ofIdealTop ((Ideal.span {φ i (a i)}).map (Scheme.ΓSpecIso (.of (B i))).inv.hom) := by
    rw [← comap_comp, hcomp i, comap_comp, I.comap_fromSpec_eq_ofIdealTop hU,
      comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom,
      Ideal.map_algebraMap_affineBlowup (S := S i) (ha i)]
  have hpowJ_ideal (n : ℕ) (i : Fin r) :
      ((((I.comap π) ^ n * J).comap (ψ i)).ideal ⟨⊤, isAffineOpen_top _⟩).comap
          (Scheme.ΓSpecIso (.of (B i))).inv.hom =
        Ideal.span {φ i (a i) ^ n} * Ji i :=
    ideal_comap_pow_mul_spec (I.comap π) J (ψ i) (hIcomap i) n
  have hlift (i : Fin r) (g : B i) (hg : g ∈ Ji i) :
      ∃ (n : ℕ) (y : R), y ∈ (((I.comap π) ^ n * J).map π).ideal U ∧
        φ i y = φ i (a i) ^ n * g := by
    obtain ⟨k, y₀, hy₀, hky₀⟩ := (Ideal.mem_affineBlowup_iff (ha i)).mp g.2
    have hky₀_Bi : φ i (a i) ^ k * g = φ i y₀ := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow]
      exact hky₀
    have hz_ex (j : Fin r) : ∃ z : B j, φ j (a j) ^ k * z = φ j y₀ := by
      have hmem : φ j y₀ ∈ (I₀ ^ k).map (φ j) := Ideal.mem_map_of_mem (φ j) hy₀
      rw [Ideal.map_pow, Ideal.map_algebraMap_affineBlowup (S := S j) (ha j),
        Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
      obtain ⟨z, hz⟩ := hmem
      exact ⟨z, hz.symm⟩
    choose z hz using hz_ex
    let t : Fin r → (j : Fin r) → B j := fun i j ↦
      ⟨TauCeti.Localization.divBy (a i) (a j), Ideal.divBy_mem_affineBlowup (ha i)⟩
    have htj_eq (j : Fin r) : φ j (a i) = φ j (a j) * t i j :=
      Subtype.ext (TauCeti.Localization.algebraMap_mul_divBy (a i) (a j) (S := S j)).symm
    have hm_ex (j : Fin r) : ∃ m : ℕ, t i j ^ m * z j ∈ Ji j :=
      exists_pow_mul_mem_ideal_on_chart I J U (ha i) (ha j) hg hky₀_Bi (hz j)
    choose m hm using hm_ex
    let M : ℕ := Finset.univ.sup m
    refine ⟨k + M, a i ^ M * y₀, ?_, ?_⟩
    · rw [mem_ideal_map_iff_of_openCover π ((I.comap π) ^ (k + M) * J) U φ ψ hcomp hcov]
      intro j
      rw [hpowJ_ideal (k + M) j]
      have hleM : m j ≤ M := Finset.le_sup (f := m) (Finset.mem_univ j)
      have hval : φ j (a i ^ M * y₀) =
          φ j (a j) ^ (k + M) * (t i j ^ (M - m j) * (t i j ^ m j * z j)) := by
        calc φ j (a i ^ M * y₀)
            = φ j (a i) ^ M * φ j y₀ := by rw [map_mul, map_pow]
          _ = (φ j (a j) * t i j) ^ M * (φ j (a j) ^ k * z j) := by rw [htj_eq j, hz j]
          _ = φ j (a j) ^ (k + M) * (t i j ^ M * z j) := by rw [mul_pow, pow_add]; ring
          _ = φ j (a j) ^ (k + M) * (t i j ^ (M - m j) * (t i j ^ m j * z j)) := by
            congr 1
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hleM]
      rw [hval]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
        (Ideal.mul_mem_left _ _ (hm j))
    · rw [map_mul, map_pow, ← hky₀_Bi, pow_add]; ring
  have hN_chart (i : Fin r) : ∃ N : ℕ, ∀ g ∈ Ji i,
      φ i (a i) ^ N * g ∈ ((((I.comap π) ^ N * J).map π).ideal U).map (φ i) := by
    have _ : IsNoetherianRing (B i) := hBnoeth i
    obtain ⟨F, hF⟩ := (IsNoetherian.noetherian (Ji i) : (Ji i).FG)
    have hF_lift (g : F) : ∃ (n : ℕ) (y : R),
        y ∈ (((I.comap π) ^ n * J).map π).ideal U ∧ φ i y = φ i (a i) ^ n * g.1 :=
      hlift i g.1 (hF ▸ Ideal.subset_span g.2)
    choose n_g y_g hy_g hφ_g using hF_lift
    let N : ℕ := Finset.univ.sup n_g
    refine ⟨N, fun g hg ↦ ?_⟩
    rw [← hF] at hg
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [mul_add]; exact Ideal.add_mem _ hx hy)
      (fun c x _ hx ↦ by
        rw [smul_eq_mul, mul_left_comm]
        exact Ideal.mul_mem_left _ c hx) hg
    let gx : F := ⟨x, hx⟩
    have hle : n_g gx ≤ N := Finset.le_sup (f := n_g) (Finset.mem_univ gx)
    let d : ℕ := N - n_g gx
    have hy_mem : a i ^ d * y_g gx ∈ (((I.comap π) ^ N * J).map π).ideal U := by
      have hmono : I ^ d * (((I.comap π) ^ n_g gx * J).map π) ≤
          (((I.comap π) ^ N * J).map π) := by
        rw [le_map_iff_comap_le, comap_mul, comap_pow]
        have h1 : (I.comap π) ^ d * ((((I.comap π) ^ n_g gx * J).map π).comap π) ≤
            (I.comap π) ^ d * ((I.comap π) ^ n_g gx * J) :=
          fun V ↦ Ideal.mul_mono_right (comap_map_le _ _ V)
        refine h1.trans (le_of_eq ?_)
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      have hmul : a i ^ d * y_g gx ∈ (I ^ d * (((I.comap π) ^ n_g gx * J).map π)).ideal U := by
        rw [ideal_mul, Pi.mul_apply, ideal_pow, Pi.pow_apply]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (ha i) d) (hy_g gx)
      exact hmono U hmul
    have hval : φ i (a i) ^ N * x = φ i (a i ^ d * y_g gx) := by
      rw [map_mul, map_pow, hφ_g gx, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    rw [hval]
    exact Ideal.mem_map_of_mem (φ i) hy_mem
  choose N_i hN_i using hN_chart
  let N : ℕ := Finset.univ.sup N_i
  have hN_all (i : Fin r) :
      ((((I.comap π) ^ N * J).map π).comap π).comap (ψ i) = ((I.comap π) ^ N * J).comap (ψ i) := by
    apply le_antisymm
    · exact comap_mono (ψ i) (comap_map_le _ _)
    · have hNi : N_i i ≤ N := Finset.le_sup (f := N_i) (Finset.mem_univ i)
      let d : ℕ := N - N_i i
      have hK_le : I ^ d * (((I.comap π) ^ N_i i * J).map π) ≤ (((I.comap π) ^ N * J).map π) := by
        rw [le_map_iff_comap_le, comap_mul, comap_pow]
        have h1 : (I.comap π) ^ d * ((((I.comap π) ^ N_i i * J).map π).comap π) ≤
            (I.comap π) ^ d * ((I.comap π) ^ N_i i * J) :=
          fun V ↦ Ideal.mul_mono_right (comap_map_le _ _ V)
        refine h1.trans (le_of_eq ?_)
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hNi]
      have hid_le : Ideal.span {φ i (a i) ^ N} * Ji i ≤
          ((((I.comap π) ^ N * J).map π).ideal U).map (φ i) := by
        rw [Ideal.mul_le]
        intro u hu v hv
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hu
        have hv' : φ i (a i) ^ N_i i * v ∈
            ((((I.comap π) ^ N_i i * J).map π).ideal U).map (φ i) := hN_i i v hv
        have hmul : φ i (a i) ^ d * (φ i (a i) ^ N_i i * v) ∈
            (I₀ ^ d).map (φ i) * ((((I.comap π) ^ N_i i * J).map π).ideal U).map (φ i) :=
          Ideal.mul_mem_mul (by
            rw [← map_pow]
            exact Ideal.mem_map_of_mem (φ i) (Ideal.pow_mem_pow (ha i) d)) hv'
        rw [← Ideal.map_mul] at hmul
        have hle_map : (I₀ ^ d * (((I.comap π) ^ N_i i * J).map π).ideal U).map (φ i) ≤
            ((((I.comap π) ^ N * J).map π).ideal U).map (φ i) := by
          refine Ideal.map_mono ?_
          have h := hK_le U
          simpa [I₀, ideal_mul, ideal_pow] using h
        have htarget : φ i (a i) ^ N * v ∈ ((((I.comap π) ^ N * J).map π).ideal U).map (φ i) := by
          have : φ i (a i) ^ N * v = φ i (a i) ^ d * (φ i (a i) ^ N_i i * v) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hNi]
          rw [this]
          exact hle_map hmul
        have : φ i (a i) ^ N * c * v = c * (φ i (a i) ^ N * v) := by ring
        rw [this]
        exact Ideal.mul_mem_left _ c htarget
      refine idealSheafData_le_of_ideal_top_le ?_
      have hLHS : (((((I.comap π) ^ N * J).map π).comap π).comap (ψ i)).ideal
            ⟨⊤, isAffineOpen_top _⟩ =
          (((((I.comap π) ^ N * J).map π).ideal U).map (φ i)).map
            (Scheme.ΓSpecIso (.of (B i))).inv.hom := by
        rw [← comap_comp, hcomp i, comap_comp,
          (((I.comap π) ^ N * J).map π).comap_fromSpec_eq_ofIdealTop hU,
          comap_ofIdealTop_map_ΓSpecIso_inv, CommRingCat.hom_ofHom, ofIdealTop_ideal]
        have htop_id : ((Spec (.of (B i))).presheaf.map
            (homOfLE (le_rfl : (⊤ : (Spec (.of (B i))).Opens) ≤ ⊤)).op).hom =
            RingHom.id _ := by simp
        rw [htop_id, Ideal.map_id]
      have hRHS : (((I.comap π) ^ N * J).comap (ψ i)).ideal ⟨⊤, isAffineOpen_top _⟩ =
          (Ideal.span {φ i (a i) ^ N} * Ji i).map (Scheme.ΓSpecIso (.of (B i))).inv.hom := by
        rw [← hpowJ_ideal N i]
        exact (Ideal.map_comap_of_surjective _
          (Scheme.ΓSpecIso (.of (B i))).symm.commRingCatIsoToRingEquiv.surjective _).symm
      rw [hLHS, hRHS]
      exact Ideal.map_mono hid_le
  refine ⟨N, fun a' ha' ↦ ?_⟩
  let ψ' := blowupAffineChartMap I hU ha'
  have _ : IsOpenImmersion ψ' := isOpenImmersion_blowupAffineChartMap I hU ha'
  have hle' : ψ'.opensRange ≤ ⨆ i : Fin r, (ψ i).opensRange := by
    rw [hcov, ← I.opensRange_blowupChart hU]
    rintro _ ⟨x, rfl⟩
    exact ⟨TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away a') ha' x, rfl⟩
  dsimp only
  rw [comap_comp]
  exact comap_eq_of_opensRange_le_iSup ψ ψ' hle' hN_all

/-- **Blowup collapse on Noetherian schemes (Stacks Project Tag `080B`)**:
given a Noetherian scheme `Y`, an ideal sheaf `I` on `Y`, and an ideal sheaf `J` on `I.blowup`,
there exists an ideal sheaf `K` on `Y` and a `Y`-isomorphism `J.blowup ≅ K.blowup` such that
`K.support = I.support ∪ I.blowupToBase '' J.support`. -/
public theorem exists_blowup_collapse {Y : Scheme.{u}} [IsNoetherian Y]
    (I : Y.IdealSheafData) (J : I.blowup.IdealSheafData) :
    ∃ (K : Y.IdealSheafData) (e : J.blowup ≅ K.blowup),
      e.hom ≫ K.blowupToBase = J.blowupToBase ≫ I.blowupToBase ∧
      (K.support : Set Y) = (I.support : Set Y) ∪ I.blowupToBase '' (J.support : Set I.blowup) := by
  classical
  set π := I.blowupToBase
  choose n_U hn_U using fun U : Y.affineOpens ↦ exists_nat_comap_map_eq_on_affine I J U
  have hcov_Y : (Set.univ : Set Y) ⊆ ⋃ U : Y.affineOpens, (U.1 : Set Y) := by
    intro y _
    obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top y)
    exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hyU⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun U : Y.affineOpens ↦ (U.1 : Set Y))
    (fun U ↦ U.1.isOpen) hcov_Y
  let N : ℕ := s.sup n_U
  let KN : Y.IdealSheafData := ((I.comap π) ^ N * J).map π
  have hKN : KN.comap π = (I.comap π) ^ N * J := by
    have hcov_top : Scheme.Hom.opensRange (𝟙 I.blowup) ≤
        ⨆ U : s, (I.blowupChart (affineOpenProp U.1)).opensRange := by
      intro x _
      have hx := hs (Set.mem_univ (π x))
      simp only [Set.mem_iUnion] at hx
      obtain ⟨U, hUs, hxU⟩ := hx
      refine Opens.mem_iSup.mpr ⟨⟨U, hUs⟩, ?_⟩
      rw [I.opensRange_blowupChart (affineOpenProp U)]
      exact hxU
    rw [← comap_id (KN.comap π), ← comap_id ((I.comap π) ^ N * J)]
    refine comap_eq_of_opensRange_le_iSup
      (fun U : s ↦ I.blowupChart (affineOpenProp U.1)) (𝟙 I.blowup) hcov_top fun U ↦ ?_
    have hU := affineOpenProp U.1
    let I₀ := I.ideal ⟨U.1.1, hU⟩
    have hcov_U : Scheme.Hom.opensRange (𝟙 (Proj (reesAlgebra.grade I₀))) ≤
        ⨆ a : I₀,
          (TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away a.1) a.2).opensRange := by
      intro z _
      obtain ⟨a, ha, hz⟩ := exists_mem_range_affineBlowupι I₀ z
      exact Opens.mem_iSup.mpr ⟨⟨a, ha⟩, hz⟩
    rw [← comap_id ((KN.comap π).comap _), ← comap_id (((I.comap π) ^ N * J).comap _)]
    refine comap_eq_of_opensRange_le_iSup
      (fun a : I₀ ↦ TauCeti.AlgebraicGeometry.affineBlowupι (Localization.Away a.1) a.2)
      (𝟙 (Proj (reesAlgebra.grade I₀))) hcov_U fun a ↦ ?_
    rw [← comap_comp (KN.comap π), ← comap_comp ((I.comap π) ^ N * J)]
    let φ := blowupAffineChartMap I hU a.2
    change (KN.comap π).comap φ = ((I.comap π) ^ N * J).comap φ
    have hle : n_U U.1 ≤ N := Finset.le_sup (f := n_U) U.2
    let d : ℕ := N - n_U U.1
    have hmono : I ^ d * (((I.comap π) ^ n_U U.1 * J).map π) ≤ KN := by
      rw [le_map_iff_comap_le, comap_mul, comap_pow]
      have h1 : (I.comap π) ^ d * ((((I.comap π) ^ n_U U.1 * J).map π).comap π) ≤
          (I.comap π) ^ d * ((I.comap π) ^ n_U U.1 * J) :=
        fun V ↦ Ideal.mul_mono_right (comap_map_le _ _ V)
      refine h1.trans (le_of_eq ?_)
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    apply le_antisymm
    · exact comap_mono φ (comap_map_le _ _)
    · exact comap_pow_mul_le_of_le φ π I KN J hle hmono (hn_U U.1 a.1 a.2)
  let K : Y.IdealSheafData := I * KN
  have hcart : ((I.comap π) ^ N).IsEffectiveCartier :=
    TauCeti.isEffectiveCartier_pow I.isEffectiveCartier_comap_blowupToBase N
  let e1 : J.blowup ≅ ((I.comap π) ^ N * J).blowup :=
    (blowupMulLeftIsoOfIsEffectiveCartier hcart J).symm
  let e2 : ((I.comap π) ^ N * J).blowup ≅ (KN.comap π).blowup :=
    eqToIso (congrArg Scheme.IdealSheafData.blowup hKN.symm)
  let e3 : (KN.comap π).blowup ≅ K.blowup :=
    I.iteratedBlowupIsoMul KN
  let e : J.blowup ≅ K.blowup := e1 ≪≫ e2 ≪≫ e3
  refine ⟨K, e, ?_, ?_⟩
  · have h23 : e2.hom ≫ e3.hom ≫ K.blowupToBase =
        ((I.comap π) ^ N * J).blowupToBase ≫ π := by
      rw [I.iteratedBlowupIsoMul_hom_blowupToBase KN, ← Category.assoc,
        eqToIso_blowup_hom_blowupToBase hKN.symm]
    calc e.hom ≫ K.blowupToBase
        = e1.hom ≫ e2.hom ≫ e3.hom ≫ K.blowupToBase := by simp [e, Category.assoc]
      _ = e1.hom ≫ ((I.comap π) ^ N * J).blowupToBase ≫ π := by rw [h23]
      _ = (e1.hom ≫ ((I.comap π) ^ N * J).blowupToBase) ≫ π := by rw [Category.assoc]
      _ = J.blowupToBase ≫ π := by
        dsimp only [e1, Iso.symm_hom]
        rw [blowupMulLeftIsoOfIsEffectiveCartier_inv_blowupToBase hcart J]
  · have hclosed : IsClosed (π '' (((I.comap π) ^ N * J).support : Set I.blowup)) :=
      π.isClosedMap _ ((I.comap π) ^ N * J).support.isClosed
    have hKN_supp : (KN.support : Set Y) =
        π '' (((I.comap π) ^ N * J).support : Set I.blowup) := by
      change ((((I.comap π) ^ N * J).map π).support : Set Y) = _
      rw [support_map, TopologicalSpace.Closeds.coe_closure, hclosed.closure_eq]
    have hK_supp : (K.support : Set Y) = (I.support : Set Y) ∪ (KN.support : Set Y) := by
      change ((I * KN).support : Set Y) = _
      rw [support_mul]
      rfl
    rw [hK_supp, hKN_supp]
    rcases eq_or_ne N 0 with hN0 | hN0
    · rw [hN0, pow_zero, one_mul]
    · have hpow_supp : (((I.comap π) ^ N * J).support : Set I.blowup) =
          π ⁻¹' (I.support : Set Y) ∪ (J.support : Set I.blowup) := by
        rw [support_mul, support_pow (I.comap π) N hN0, support_comap]
        rfl
      rw [hpow_supp, Set.image_union]
      ext y
      simp only [Set.mem_union, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro (h | ⟨_, hx, rfl⟩ | h)
        · exact Or.inl h
        · exact Or.inl hx
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

end BlowupCollapse

/-! ### Part 2: Regular Normal Crossings Subdivisor Stability and Functoriality -/

section RegularNormalCrossingsStability

private lemma exists_pow_mul_of_dvd_prime_pow_mul {R : Type*} [CommRing R] [IsDomain R]
    {p g b : R} (hp : Prime p) :
    ∀ n : ℕ, g ∣ p ^ n * b → ∃ k : ℕ, ∃ g' : R, g = p ^ k * g' ∧ g' ∣ b
  | 0, h => ⟨0, g, by simp, by simpa using h⟩
  | n + 1, h => by
    rw [pow_succ', mul_assoc] at h
    by_cases hpg : p ∣ g
    · obtain ⟨g₁, rfl⟩ := hpg
      obtain ⟨q, hq⟩ := h
      have hg₁ : g₁ ∣ p ^ n * b := ⟨q, mul_left_cancel₀ hp.ne_zero (by linear_combination hq)⟩
      obtain ⟨k, g', rfl, hg'⟩ := exists_pow_mul_of_dvd_prime_pow_mul hp n hg₁
      exact ⟨k + 1, g', by rw [pow_succ', mul_assoc], hg'⟩
    · obtain ⟨q, hq⟩ := h
      obtain ⟨q', rfl⟩ := (hp.dvd_or_dvd ⟨p ^ n * b, hq.symm⟩).resolve_left hpg
      have hg : g ∣ p ^ n * b := ⟨q', mul_left_cancel₀ hp.ne_zero (by linear_combination hq)⟩
      exact exists_pow_mul_of_dvd_prime_pow_mul hp n hg

private lemma exists_associated_prod_pow_of_dvd_prod_pow {R ι : Type*} [CommRing R] [IsDomain R]
    (f : ι → R) :
    ∀ (s : Finset ι), (∀ i ∈ s, Prime (f i)) →
      ∀ (m : ℕ) (g : R), g ∣ (∏ i ∈ s, f i) ^ m →
        ∃ e : ι → ℕ, Associated g (∏ i ∈ s, f i ^ e i) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ _ g hg
    rw [Finset.prod_empty, one_pow] at hg
    exact ⟨fun _ ↦ 0, associated_one_iff_isUnit.mpr (isUnit_of_dvd_one hg)⟩
  | insert a s has ih =>
    intro hfa m g hg
    rw [Finset.prod_insert has, mul_pow] at hg
    have hfa' : ∀ i ∈ s, Prime (f i) := fun i hi ↦ hfa i (Finset.mem_insert_of_mem hi)
    have hp : Prime (f a) := hfa a (Finset.mem_insert_self a s)
    obtain ⟨k, g', rfl, hg'⟩ := exists_pow_mul_of_dvd_prime_pow_mul hp m hg
    obtain ⟨e, he⟩ := ih hfa' m g' hg'
    refine ⟨Function.update e a k, ?_⟩
    rw [Finset.prod_insert has, Function.update_self]
    exact (Associated.mul_left (f a ^ k) he).trans (Associated.of_eq (congrArg (f a ^ k * ·)
      (Finset.prod_congr rfl fun i hi ↦
        by rw [Function.update_of_ne (by rintro rfl; exact has hi)])))

private lemma isRadical_span_singleton_of_dvd {R : Type*} [CommRing R] [IsDomain R]
    {a b : R} (hb : b ≠ 0) (hab : a ∣ b) (hrad : (Ideal.span {b}).IsRadical) :
    (Ideal.span {a}).IsRadical := by
  obtain ⟨c, rfl⟩ := hab
  intro z ⟨k, hk⟩
  rw [Ideal.mem_span_singleton] at hk ⊢
  cases k with
  | zero => exact (pow_zero z ▸ hk).trans (one_dvd z)
  | succ n =>
    obtain ⟨q, hq⟩ := hk
    have hmul : a * c ∣ (z * c) ^ (n + 1) := ⟨q * c ^ n, by rw [mul_pow, hq, pow_succ']; ring⟩
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (hrad ⟨n + 1, Ideal.mem_span_singleton.mpr hmul⟩)
    exact ⟨r, mul_right_cancel₀ (right_ne_zero_of_mul hb) (by linear_combination hr)⟩

/-- Pulling back a regular normal crossings divisor along an open immersion preserves the regular
normal crossings property. -/
public theorem Scheme.IdealSheafData.IsRegularNormalCrossings.comap_of_isOpenImmersion
    {X Y : Scheme.{u}} {D : Y.IdealSheafData} (hD : D.IsRegularNormalCrossings)
    (f : X ⟶ Y) [IsOpenImmersion f] : (D.comap f).IsRegularNormalCrossings := by
  have _ : TauCeti.AlgebraicGeometry.IsRegular Y := hD.isRegular
  have hregX : TauCeti.AlgebraicGeometry.IsRegular X :=
    TauCeti.AlgebraicGeometry.IsRegular.of_isOpenImmersion f
  have hcart : (D.comap f).IsEffectiveCartier := hD.isEffectiveCartier.comap f
  have hred : IsReduced (D.comap f).subscheme := by
    rw [Scheme.IdealSheafData.isReduced_subscheme_iff_isRadical_ideal]
    intro U
    have hUim : IsAffineOpen (f ''ᵁ U.1) := U.2.image_of_isOpenImmersion f
    have hradY : (D.ideal ⟨f ''ᵁ U.1, hUim⟩).IsRadical :=
      (Scheme.IdealSheafData.isReduced_subscheme_iff_isRadical_ideal D).mp hD.isReduced_subscheme
        ⟨f ''ᵁ U.1, hUim⟩
    have hle : U.1 ≤ f ⁻¹ᵁ (f ''ᵁ U.1) := fun x hx ↦ ⟨x, hx, rfl⟩
    have hiso : IsIso (f.appLE (f ''ᵁ U.1) U.1 hle) := by
      have heq : f.appLE (f ''ᵁ U.1) U.1 hle = (f.appIso U.1).hom := (f.appIso_hom' U.1).symm
      rw [heq]; infer_instance
    let e : Γ(Y, f ''ᵁ U.1) ≃+* Γ(X, U.1) :=
      (asIso (f.appLE (f ''ᵁ U.1) U.1 hle)).commRingCatIsoToRingEquiv
    have hid : (D.comap f).ideal U = (D.ideal ⟨f ''ᵁ U.1, hUim⟩).map e.toRingHom :=
      D.ideal_comap_of_le f ⟨f ''ᵁ U.1, hUim⟩ U hle
    rw [hid]
    intro z ⟨k, hk⟩
    have hpre : e.symm z ^ k ∈ D.ideal ⟨f ''ᵁ U.1, hUim⟩ := by
      have hk' : e.symm.toRingHom (z ^ k) ∈
          ((D.ideal ⟨f ''ᵁ U.1, hUim⟩).map e.toRingHom).map e.symm.toRingHom :=
        Ideal.mem_map_of_mem e.symm.toRingHom hk
      have hid_e : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ := by ext w; simp
      rw [Ideal.map_map, hid_e, Ideal.map_id] at hk'
      simpa [map_pow] using hk'
    have hmem := hradY ⟨k, hpre⟩
    have := Ideal.mem_map_of_mem e.toRingHom hmem
    simpa using this
  refine ⟨hregX, hcart, hred, fun x ↦ ?_⟩
  obtain ⟨r, t, ht, hli, hspan⟩ := hD.2.2.2 (f x)
  have _ : IsIso (f.stalkMap x) := inferInstance
  let e : Y.presheaf.stalk (f x) ≃+* X.presheaf.stalk x :=
    (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  have hmax : ∀ z : Y.presheaf.stalk (f x),
      z ∈ maximalIdeal (Y.presheaf.stalk (f x)) ↔ e z ∈ maximalIdeal (X.presheaf.stalk x) := by
    intro z
    simp only [mem_maximalIdeal, mem_nonunits_iff, not_iff_not]
    exact ⟨fun hu ↦ hu.map e, fun hu ↦ by simpa using hu.map e.symm⟩
  have hmax_sq : ∀ z : Y.presheaf.stalk (f x),
      z ∈ maximalIdeal (Y.presheaf.stalk (f x)) ^ 2 ↔
        e z ∈ maximalIdeal (X.presheaf.stalk x) ^ 2 := by
    have hmap_max : (maximalIdeal (Y.presheaf.stalk (f x))).map e.toRingHom =
        maximalIdeal (X.presheaf.stalk x) := by
      ext w
      rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact (hmax z).mp hz
      · intro hw
        exact ⟨e.symm w, (hmax (e.symm w)).mpr (by simpa using hw), e.apply_symm_apply w⟩
    intro z
    rw [← hmap_max, ← Ideal.map_pow]
    constructor
    · exact Ideal.mem_map_of_mem e.toRingHom
    · intro hz
      have h1 : e.symm.toRingHom (e z) ∈
          ((maximalIdeal (Y.presheaf.stalk (f x)) ^ 2).map e.toRingHom).map e.symm.toRingHom :=
        Ideal.mem_map_of_mem e.symm.toRingHom hz
      have hid_e : e.symm.toRingHom.comp e.toRingHom = RingHom.id _ := by ext w; simp
      rw [Ideal.map_map, hid_e, Ideal.map_id] at h1
      simpa using h1
  refine ⟨r, fun i ↦ e (t i), fun i ↦ (hmax (t i)).mp (ht i), ?_, ?_⟩
  · change LinearIndependent (X.presheaf.stalk x ⧸ maximalIdeal (X.presheaf.stalk x))
      (fun i ↦ (maximalIdeal (X.presheaf.stalk x)).toCotangent ⟨e (t i), (hmax (t i)).mp (ht i)⟩)
    rw [Ideal.linearIndependent_toCotangent_iff]
    intro c hc
    have hli' : ∀ d : Fin r → Y.presheaf.stalk (f x),
        ∑ i, d i * t i ∈ maximalIdeal (Y.presheaf.stalk (f x)) ^ 2 →
          ∀ i, d i ∈ maximalIdeal (Y.presheaf.stalk (f x)) :=
      (Ideal.linearIndependent_toCotangent_iff (I := maximalIdeal (Y.presheaf.stalk (f x)))
        (x := fun i ↦ ⟨t i, ht i⟩)).mp hli
    have hc' : ∑ i, e.symm (c i) * t i ∈ maximalIdeal (Y.presheaf.stalk (f x)) ^ 2 := by
      rw [hmax_sq, map_sum]
      simpa [map_mul] using hc
    intro i
    have hmem := (hmax (e.symm (c i))).mp (hli' (fun j ↦ e.symm (c j)) hc' i)
    simpa using hmem
  · rw [Scheme.IdealSheafData.stalkIdeal_comap, hspan, Ideal.map_span, Set.image_singleton]
    change Ideal.span {e (∏ i, t i)} = _
    rw [map_prod]

/-- Regular normal crossings is invariant under scheme isomorphisms. -/
public theorem Scheme.IdealSheafData.IsRegularNormalCrossings.of_isIso
    {X Y : Scheme.{u}} {D : Y.IdealSheafData} (hD : D.IsRegularNormalCrossings)
    (f : X ⟶ Y) [IsIso f] : (D.comap f).IsRegularNormalCrossings :=
  hD.comap_of_isOpenImmersion f

/-- Pulling back along an isomorphism preserves and reflects `IsRegularNormalCrossings`. -/
public theorem Scheme.IdealSheafData.isRegularNormalCrossings_comap_iff_of_isIso
    {X Y : Scheme.{u}} (D : Y.IdealSheafData) (f : X ⟶ Y) [IsIso f] :
    (D.comap f).IsRegularNormalCrossings ↔ D.IsRegularNormalCrossings := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.of_isIso f⟩
  have h' := h.of_isIso (inv f)
  rwa [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id] at h'

/-- **Regular normal crossings subdivisor stability**: if `D` is a regular normal crossings divisor
on `X`, `B` is an effective Cartier divisor on `X`, and `D ≤ B.radical` (geometrically,
`B.support ⊆ D.support`), then `B.radical` is also a regular normal crossings divisor. -/
public theorem
    Scheme.IdealSheafData.IsRegularNormalCrossings.radical_of_isEffectiveCartier_of_le_radical
    {X : Scheme.{u}} {D B : X.IdealSheafData} (hD : D.IsRegularNormalCrossings)
    (hB : B.IsEffectiveCartier) (hDB : D ≤ B.radical) :
    B.radical.IsRegularNormalCrossings := by
  classical
  have hreg : TauCeti.AlgebraicGeometry.IsRegular X := hD.isRegular
  have hred : IsReduced B.radical.subscheme := Scheme.IdealSheafData.isReduced_subscheme_radical B
  have hstalk : ∀ x : X, ∃ (r : ℕ) (t : Fin r → X.presheaf.stalk x)
      (ht : ∀ i, t i ∈ maximalIdeal (X.presheaf.stalk x)),
      LinearIndependent (ResidueField (X.presheaf.stalk x))
        (fun i ↦ toCotangentSpace (X.presheaf.stalk x) ⟨t i, ht i⟩) ∧
      B.radical.stalkIdeal x = Ideal.span {∏ i, t i} := by
    intro x
    let S := X.presheaf.stalk x
    have _ : IsRegularLocalRing S := hreg.isRegularLocalRing_stalk x
    obtain ⟨r, t, ht, hli, hDspan⟩ := hD.2.2.2 x
    have ht_prime (i : Fin r) : Prime (t i) := by
      have hnot_sq : t i ∉ maximalIdeal S ^ 2 := by
        intro hsq
        have hzero : toCotangentSpace S ⟨t i, ht i⟩ = 0 :=
          (Ideal.toCotangent_eq_zero _ _).mpr hsq
        exact hli.ne_zero i hzero
      have hP : (Ideal.span {t i}).IsPrime :=
        TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq (ht i) hnot_sq
      have hne : t i ≠ 0 := fun h0 ↦ hnot_sq (by rw [h0]; exact (maximalIdeal S ^ 2).zero_mem)
      exact (Ideal.span_singleton_prime hne).mp hP
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    have hDrad : (Ideal.span {∏ i, t i}).IsRadical := by
      have hDrad_eq : D.radical.stalkIdeal x = (D.stalkIdeal x).radical := by
        rw [D.radical.stalkIdeal_eq_map_germ ⟨U, hU⟩ x hxU,
          D.stalkIdeal_eq_map_germ ⟨U, hU⟩ x hxU]
        exact Scheme.IdealSheafData.map_radical_ideal_germ D ⟨U, hU⟩ x hxU
      have hEq : (D.stalkIdeal x).radical = D.stalkIdeal x := by
        rw [← hDrad_eq,
          (Scheme.IdealSheafData.isReduced_subscheme_iff_radical_eq D).mp hD.isReduced_subscheme]
      rw [← hDspan]
      exact Ideal.radical_eq_iff.mp hEq
    obtain ⟨g, _, hg_eq⟩ := hB.exists_map_germ_eq_span_singleton ⟨U, hU⟩ hxU
    have hBspan : B.stalkIdeal x = Ideal.span {g} := by
      rw [B.stalkIdeal_eq_map_germ ⟨U, hU⟩ x hxU]; exact hg_eq
    have hBrad_eq : B.radical.stalkIdeal x = (B.stalkIdeal x).radical := by
      rw [B.radical.stalkIdeal_eq_map_germ ⟨U, hU⟩ x hxU,
        B.stalkIdeal_eq_map_germ ⟨U, hU⟩ x hxU]
      exact Scheme.IdealSheafData.map_radical_ideal_germ B ⟨U, hU⟩ x hxU
    have hprod_mem : ∏ i, t i ∈ (Ideal.span {g}).radical := by
      rw [← hBspan, ← hBrad_eq]
      exact (Scheme.IdealSheafData.stalkIdeal_mono hDB x)
        (hDspan ▸ Ideal.mem_span_singleton_self _)
    obtain ⟨m, hm⟩ := hprod_mem
    have hdvd : g ∣ (∏ i : Fin r, t i) ^ m := Ideal.mem_span_singleton.mp hm
    obtain ⟨e, he⟩ := exists_associated_prod_pow_of_dvd_prod_pow t Finset.univ
      (fun i _ ↦ ht_prime i) m g hdvd
    let J : Finset (Fin r) := Finset.univ.filter fun i ↦ 0 < e i
    let pJ : S := ∏ i ∈ J, t i
    have hprod_ne : (∏ i : Fin r, t i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (ht_prime i).ne_zero
    have hpJ_dvd_prod : pJ ∣ ∏ i : Fin r, t i :=
      Finset.prod_dvd_prod_of_subset J Finset.univ t (Finset.subset_univ J)
    have hpJ_rad : (Ideal.span {pJ}).IsRadical :=
      isRadical_span_singleton_of_dvd hprod_ne hpJ_dvd_prod hDrad
    have hrad_span : (Ideal.span {g}).radical = Ideal.span {pJ} := by
      have hg_span : Ideal.span {g} = Ideal.span {∏ i : Fin r, t i ^ e i} :=
        Ideal.span_singleton_eq_span_singleton.mpr he
      rw [hg_span]
      apply le_antisymm
      · rw [hpJ_rad.radical_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        have hprod_split : ∏ i : Fin r, t i ^ e i =
            (∏ i ∈ J, t i ^ e i) * ∏ i ∈ Jᶜ, t i ^ e i :=
          (Finset.prod_mul_prod_compl J (fun i ↦ t i ^ e i)).symm
        rw [hprod_split]
        refine dvd_mul_of_dvd_left ?_ _
        refine Finset.prod_dvd_prod_of_dvd t (fun i ↦ t i ^ e i) fun i hi ↦ ?_
        have hpos : 0 < e i := (Finset.mem_filter.mp hi).2
        exact dvd_pow_self (t i) (Nat.ne_of_gt hpos)
      · rw [Ideal.span_singleton_le_iff_mem]
        let M : ℕ := J.sup e
        refine ⟨M, ?_⟩
        rw [Ideal.mem_span_singleton]
        have hsplit : ∏ i : Fin r, t i ^ e i = ∏ i ∈ J, t i ^ e i := by
          symm
          refine Finset.prod_subset (Finset.subset_univ J) fun i _ hi ↦ ?_
          have h0 : e i = 0 := Nat.eq_zero_of_not_pos
            (fun hpos ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩))
          rw [h0, pow_zero]
        rw [hsplit, ← Finset.prod_pow]
        refine Finset.prod_dvd_prod_of_dvd (fun i ↦ t i ^ e i) (fun i ↦ t i ^ M) fun i hi ↦ ?_
        exact pow_dvd_pow (t i) (Finset.le_sup hi)
    let equivJ : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
    let t' : Fin J.card → S := fun k ↦ t (equivJ k).1
    have ht' (k : Fin J.card) : t' k ∈ maximalIdeal S := ht (equivJ k).1
    have hli' : LinearIndependent (ResidueField S)
        (fun k ↦ toCotangentSpace S ⟨t' k, ht' k⟩) :=
      hli.comp (fun k ↦ (equivJ k).1) (Subtype.val_injective.comp equivJ.injective)
    have hprod_eq : ∏ k : Fin J.card, t' k = pJ := by
      dsimp only [t', pJ]
      rw [← Finset.prod_attach J t]
      exact Fintype.prod_equiv equivJ (fun k ↦ t (equivJ k).1) (fun j ↦ t j.1) (fun _ ↦ rfl)
    refine ⟨J.card, t', ht', hli', ?_⟩
    rw [hBrad_eq, hBspan, hrad_span, hprod_eq]
  have hcart : B.radical.IsEffectiveCartier := by
    refine Scheme.IdealSheafData.isEffectiveCartier_of_exists_map_germ_eq_span_singleton fun x ↦ ?_
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
    obtain ⟨r, t, ht, hli, hspan⟩ := hstalk x
    let S := X.presheaf.stalk x
    have _ : IsRegularLocalRing S := hreg.isRegularLocalRing_stalk x
    have hne : (∏ i, t i) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      intro h0
      exact hli.ne_zero i ((Ideal.toCotangent_eq_zero _ _).mpr
        (by change t i ∈ maximalIdeal S ^ 2; rw [h0]; exact (maximalIdeal S ^ 2).zero_mem))
    refine ⟨⟨U, hU⟩, hxU, ∏ i, t i, fun _ _ h ↦ mul_left_cancel₀ hne h, ?_⟩
    rw [← B.radical.stalkIdeal_eq_map_germ ⟨U, hU⟩ x hxU]
    exact hspan
  exact ⟨hreg, hcart, hred, hstalk⟩

end RegularNormalCrossingsStability

end

end AlgebraicGeometry
