/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Charts
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EtaleYonedaCup
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Module
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Relative
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.RingTheory.Kaehler.Conormal
import TauCeti.RingTheory.Kaehler.FormallyEtale
/-! # Étale Excision, Smooth-Pair Rectification, and Graded-Commutative Tate Cup Products
Étale excision, Milne VI.5.1 rectification, Koszul Tate cup, `(𝔸², 𝔸¹)`, `(ℙⁿ, ℙ^{n-c})` & node. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.MonoidalCategory
  CategoryTheory.BraidedCategory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TauCeti
  TauCeti.CategoryTheory TauCeti.AlgebraicGeometry.Scheme Category TensorProduct AffineSpace
  PaperLib.NumberTheory.Iwasawa.SouleChernTower MvPolynomial CommRingCat KaehlerDifferential Fintype
  EquivEtaleSite EtaleYonedaCup
open IsScalarTower (algebraMap_apply toAlgHom)
open pullback (fst snd lift condition lift_fst lift_snd hom_ext diagonal)
open scoped TensorProduct
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale
universe u w
local notation "sET" => smallEtaleTopology
local notation "IST" => IsScalarTower
local notation "MvP" => MvPolynomial
local notation "fMC" => Functor.map_comp
local notation "fLI" => _root_.Fintype.linearIndependent_iff
local notation "ii" => inferInstance
local notation "cA" => CategoryTheory.comp_apply
local notation "rSSa" => RingHom.isStandardSmoothOfRelativeDimension_algebraMap
local notation "rSSi" => RingHom.isStandardSmoothOfRelativeDimension_respectsIso
private abbrev FinU (n : ℕ) : Type u := ULift.{u} (Fin n)

/-! ### Section 1: Étale-Neighborhood Excision for `relativeH'` -/

/-- Étale excision square for `i : Z ↪ Y` (Milne Ch. III Prop. 1.27; SGA 4). -/
structure EtaleExcisionSquare (Y : Scheme.{u}) where
  /-- Closed subscheme. -/ Z : Scheme.{u}
  /-- Closed immersion. -/ i : Z ⟶ Y
  [isClosedImmersion : IsClosedImmersion i]
  /-- Étale neighborhood. -/ W : Scheme.{u}
  /-- Étale morphism. -/ f : W ⟶ Y
  [etale : Etale f]
  /-- Pullback subscheme. -/ Z' : Scheme.{u}
  /-- Pullback immersion. -/ i' : Z' ⟶ W
  /-- Iso `Z' ≃ Z`. -/ g : Z' ⟶ Z
  /-- Cartesian square. -/ isPullback : IsPullback i' g f i
  [isIso_g : IsIso g]
namespace EtaleExcisionSquare
open MorphismProperty Scheme.Hom
local notation "cS" => Scheme.Hom.comp_apply
attribute [instance] isClosedImmersion etale isIso_g
variable {Y : Scheme.{u}} (D : EtaleExcisionSquare Y)
/-- Open complement `U = Y \ Z`. -/
@[expose] def openCompl : Y.Opens := ⟨(Set.range D.i)ᶜ,
  D.i.isClosedEmbedding.isClosed_range.isOpen_compl⟩

/-- Pullback open complement `U' = f⁻¹(U)`. -/
@[expose] def openComplPullback : D.W.Opens := D.f ⁻¹ᵁ D.openCompl

/-- Inclusion `U ↪ Y` in `Y.Etale`. -/
@[expose] def openComplHom : Etale.mk D.openCompl.ι ⟶ Etale.mk (𝟙 Y) := Over.homMk _ (comp_id _)

/-- Inclusion `U' ↪ W` in `Y.Etale`. -/
@[expose] def openComplPullbackHom : Etale.mk (D.openComplPullback.ι ≫ D.f) ⟶ Etale.mk D.f :=
  Over.homMk D.openComplPullback.ι rfl

/-- Restriction `f|_{U'} : U' ⟶ U` in `Y.Etale`. -/
@[expose] def openComplRestrictHom : Etale.mk (D.openComplPullback.ι ≫ D.f) ⟶ Etale.mk D.openCompl.ι
  := Over.homMk (D.f.resLE D.openCompl D.openComplPullback le_rfl) (resLE_comp_ι D.f le_rfl)

/-- Étale neighborhood `f : W ⟶ Y` in `Y.Etale`. -/
@[expose] def nbhdHom : Etale.mk D.f ⟶ Etale.mk (𝟙 Y) := Over.homMk D.f (comp_id _)

/-- Commutativity of `(U' ↪ W) ⟶ (U ↪ Y)`. -/
theorem excisionSquare_comm : D.openComplPullbackHom ≫ D.nbhdHom = D.openComplRestrictHom ≫
  D.openComplHom := Over.Hom.ext (resLE_comp_ι D.f le_rfl).symm

private lemma exU_ev {A : Type*} [Category* A] [HasZeroMorphisms A] (F : Sheaf (sET Y) A) (E : A) (U
  : A → Type*) (mk : ∀ M, U M → (E ⟶ M)) (ev : ∀ M, (E ⟶ M) → U M) (h1 : ∀ M m, ev M (mk M m) = m)
  (h2 : ∀ M (φ ψ : E ⟶ M), ev M φ = ev M ψ → φ = ψ) (s : U (F.obj.obj (op (Etale.mk D.f)))) (hs : ev
  _ (mk _ s ≫ F.obj.map D.openComplPullbackHom.op) = ev _ 0) : ∃! t : U (F.obj.obj (op (Etale.mk (𝟙
  Y)))), ev _ (mk _ t ≫ F.obj.map D.openComplHom.op) = ev _ 0 ∧ ev _ (mk _ t ≫ F.obj.map
  D.nbhdHom.op) = s := by
  let U₀ := D.openCompl; let U' := D.openComplPullback; let f := D.f; let M {X₁ X₂} (h : X₁ ⟶ X₂) :=
    F.obj.map h.op; let EW := Etale.mk f; let EU := Etale.mk U₀.ι; let EY := Etale.mk (𝟙 Y); let sH
    := mk _ s; have hsH : sH ≫ M D.openComplPullbackHom = 0 := h2 _ _ _ hs; have hdg {x : (pullback
    f f : Scheme.{u})} {z : D.Z} (hx : (fst f f ≫ f) x = D.i z) : x ∈ Set.range (diagonal f) := (by
    let P : Scheme.{u} := pullback f f; let p₁ := fst f f; let rf := P.fromSpecResidueField x; let
      α₁ := rf ≫ p₁; let α₂ := rf ≫ snd f f; let c := Spec.map ((p₁ ≫ f).residueFieldMap x) ≫
      Spec.map (Y.residueFieldCongr hx.symm).hom; let β := c ≫ Spec.map (inv (D.i.residueFieldMap
      z)) ≫ D.Z.fromSpecResidueField z; have hβ : β ≫ D.i = α₁ ≫ f := (by
      rw [show α₁ ≫ f = c ≫ Y.fromSpecResidueField (D.i z) by
        dsimp only [α₁, c, rf]; rw [assoc, assoc, Y.residueFieldCongr_fromSpecResidueField hx.symm,
          SpecMap_residueFieldMap_fromSpecResidueField]]; simp only [β, assoc, ←
        SpecMap_residueFieldMap_fromSpecResidueField, ← Spec.map_comp_assoc, IsIso.hom_inv_id,
        Spec.map_id, id_comp]); have hα : α₁ = α₂ := (by
        have heq : α₁ ≫ f = α₂ ≫ f := (by simp only [α₁, α₂, p₁, assoc, condition]); have hγ :=
          (cancel_mono D.g).1 (show D.isPullback.lift α₁ β hβ.symm ≫ D.g = D.isPullback.lift α₂ β
          (heq.symm.trans hβ.symm) ≫ D.g by simp); rw [← D.isPullback.lift_fst α₁ β hβ.symm, ←
          D.isPullback.lift_fst α₂ β _, hγ]); let p0 : Spec (P.residueField x) := ⟨⊥, ii⟩; exact ⟨α₁
      p0, (cS α₁ _ p0).symm.trans ((congrArg (· p0) (hom_ext (by simp [α₁, p₁]) (by
      simp [α₁, hα, α₂]) : rf = α₁ ≫ diagonal f)).symm.trans (P.fromSpecResidueField_apply x p0))⟩);
    let cO : Bool → Y.Etale := Bool.rec EU EW; let cH : ∀ b, cO b ⟶ EY := Bool.rec D.openComplHom
    D.nbhdHom; have hcov : Sieve.ofArrows cO cH ∈ sET Y EY := (ofArrows_mem_smallEtaleTopology_iff
    ..).mpr <| Set.eq_univ_iff_forall.mpr fun y ↦ (em (y ∈ Set.range D.i)).elim (fun ⟨z, hz⟩ ↦
    Set.mem_iUnion.mpr ⟨true, D.i' (inv D.g z), by
    change f (D.i' (inv D.g z)) = y; rw [← hz, ← cS, D.isPullback.w, cS, ← cS (inv D.g),
      IsIso.inv_hom_id]; rfl⟩) fun hy ↦ Set.mem_iUnion.mpr ⟨false, ⟨y, hy⟩, rfl⟩; let xf : ∀ b, E ⟶
    F.obj.obj (op (cO b)) := Bool.rec 0 sH; have hl {T : Y.Etale} (v : T ⟶ EW) (hv : Set.range
    (v.left : T.left ⟶ D.W) ⊆ (U' : Set D.W)) : sH ≫ M v = 0 := (by
    let vL := IsOpenImmersion.lift U'.ι v.left (by
      rw [Opens.range_ι]; rintro _ ⟨t, rfl⟩; exact hv ⟨t, rfl⟩); have hf : vL ≫ U'.ι = v.left :=
      IsOpenImmersion.lift_fac _ _ _; let v' : T ⟶ Etale.mk (U'.ι ≫ f) := Over.homMk vL (by
      change vL ≫ U'.ι ≫ f = T.hom; rw [← assoc, hf]; exact v.w); rw [← (Over.Hom.ext hf : v' ≫
      D.openComplPullbackHom = v)]; dsimp only [M]; rw [op_comp, fMC, ← assoc, hsH, zero_comp])
  have hc {T : Y.Etale} (u : T ⟶ EU) (v : T ⟶ EW) (hwL : (u.left : T.left ⟶ U₀.toScheme) ≫ U₀.ι =
    (v.left : T.left ⟶ D.W) ≫ f) : sH ≫ M v = 0 := hl v fun _ ⟨t, ht⟩ ↦ ht ▸ (by
    let uL : T.left ⟶ U₀.toScheme := u.left; let vL : T.left ⟶ D.W := v.left; change f (vL t) ∈ U₀;
      rw [← cS vL f t, show vL ≫ f = uL ≫ U₀.ι from hwL.symm, cS uL U₀.ι t]; exact (uL t).2)
  have hcp : ∀ ⦃T : Y.Etale⦄ ⦃b₁ b₂ : Bool⦄ (u : T ⟶ cO b₁) (v : T ⟶ cO b₂), u ≫ cH b₁ = v ≫ cH b₂ →
    xf b₁ ≫ M u = xf b₂ ≫ M v := by
    intro T b₁ b₂ u v hw; have hwL := congrArg (·.left) hw
    cases b₁ <;> cases b₂
    · simp [xf]
    · simpa [xf] using (hc u v hwL).symm
    · simpa [xf] using hc v u hwL.symm
    · let uL : T.left ⟶ D.W := u.left; let vL : T.left ⟶ D.W := v.left; have hwF : uL ≫ f = vL ≫ f
        := hwL; let d := diagonal f; let q := lift uL vL hwF; let TU := (uL ≫ f) ⁻¹ᵁ U₀; let Teq :=
        q ⁻¹ᵁ d.opensRange
      let tO (c : Bool) : Y.Etale := cond c (Etale.mk (Teq.ι ≫ T.hom)) (Etale.mk (TU.ι ≫ T.hom));
        let tH : ∀ c, tO c ⟶ T := Bool.rec (Over.homMk TU.ι rfl) (Over.homMk Teq.ι rfl); have hTc :
        Sieve.ofArrows tO tH ∈ sET Y T := (ofArrows_mem_smallEtaleTopology_iff ..).mpr <|
        Set.eq_univ_iff_forall.mpr fun t ↦ (em ((uL ≫ f) t ∈ Set.range D.i)).elim (fun ⟨z, hz⟩ ↦
        Set.mem_iUnion.mpr ⟨true, ⟨t, hdg (by rw [← cS, ← assoc, lift_fst]; exact hz.symm)⟩, rfl⟩)
        fun ht ↦ Set.mem_iUnion.mpr ⟨false, ⟨t, ht⟩, rfl⟩; apply F.2.hom_ext_ofArrows tH hTc; intro
        c; dsimp only [M]; rw [assoc, assoc, ← fMC, ← fMC, ← op_comp, ← op_comp]
      cases c
      · rw [hl _ (by rintro _ ⟨t, rfl⟩; exact t.2), hl _ (by
          rintro _ ⟨t, rfl⟩; change f (vL (TU.ι t)) ∈ U₀; rw [← cS vL f, ← hwF]; exact t.2)]
      · rw [show tH true ≫ u = tH true ≫ v by
          apply Over.Hom.ext; change Teq.ι ≫ uL = Teq.ι ≫ vL; have hd := IsOpenImmersion.lift_fac d
            (Teq.ι ≫ q) (by rintro _ ⟨t, rfl⟩; exact t.2); have h1 := congrArg (· ≫ fst f f) hd;
            have h2 := congrArg (· ≫ snd f f) hd; simp only [d, q, assoc, pullback.diagonal_fst,
            pullback.diagonal_snd, comp_id, lift_fst, lift_snd] at h1 h2; exact h1.symm.trans h2]
  obtain ⟨tH, ht, hu⟩ := F.2.existsUnique_amalgamation_ofArrows cH hcov xf hcp; have hm := h2 _ (mk
    _ (ev _ tH)) tH (h1 _ _); exact ⟨ev _ tH, ⟨(by rw [hm, ht false]), (by rw [hm, ht true, h1])⟩,
    fun t' ⟨h₀, h₁⟩ ↦ (h1 _ t').symm.trans (congrArg (ev _) (hu (mk _ t') fun b ↦ Bool.rec (h2 _ _ _
    h₀) (h2 _ _ _ (h₁.trans (h1 _ s).symm)) b))⟩

/-- Étale excision for relative free abelian sheaves (Milne Ch. III Prop. 1.27). -/
instance isIso_relativeFreeYonedaSheafMap : IsIso (relativeFreeYonedaSheafMap (sET Y) _ _ _ _
  D.excisionSquare_comm) := (isIso_relativeFreeYonedaSheafMap_iff ..).mpr fun F s hs ↦ (by
  simpa [AddMonoidHom.mem_ker, one_zsmul] using D.exU_ev F (AddCommGrpCat.of (ULift.{u} ℤ)) (fun M ↦
    (M : Type u)) (fun M m ↦ AddCommGrpCat.ofHom ((zmultiplesHom M m).comp (AddMonoidHom.mk'
    ULift.down fun _ _ ↦ rfl))) (fun _ φ ↦ φ (ULift.up 1)) (fun _ m ↦ one_zsmul m) (fun _ _ _ h ↦ by
    ext ⟨k⟩; rw [show ULift.up k = k • ULift.up (1 : ℤ) from ULift.ext (by simp), map_zsmul,
      map_zsmul, h]) s (by simpa [one_zsmul] using hs))

/-- **Étale Excision on `relativeH'`** (Milne Ch. III Prop. 1.27). -/
@[expose] def relativeH'ExcisionEquiv (F : Sheaf (sET Y) AddCommGrpCat.{u}) (n : ℕ) : F.relativeH'
  D.openComplHom n ≃+ F.relativeH' D.openComplPullbackHom n := Sheaf.relativeH'.mapAddEquiv F _ _ _
  _ D.excisionSquare_comm n

/-- Étale excision for relative free `Λ`-module sheaves. -/
instance isIso_relativeFreeModuleYonedaSheafMap (Λ : Type u) [CommRing Λ] : IsIso
  (relativeFreeModuleYonedaSheafMap (sET Y) Λ _ _ _ _ D.excisionSquare_comm) :=
  (isIso_relativeFreeModuleYonedaSheafMap_iff ..).mpr fun F s hs ↦ (by
  simpa [LinearMap.mem_ker, one_smul] using D.exU_ev F (ModuleCat.of Λ Λ) (fun M ↦ (M : Type u))
    (fun M m ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton Λ M m)) (fun _ φ ↦ φ 1) (fun _ m ↦
    one_smul Λ m) (fun _ _ _ h ↦ ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
    rw [← mul_one r, ← smul_eq_mul, map_smul, map_smul, h]) s (by simpa [one_smul] using hs))

/-- **`Λ`-Linear Étale Excision** on relative `Ext`. -/
@[expose] def relativeModuleExtExcisionEquiv (Λ : Type u) [CommRing Λ] (F : Sheaf (sET Y)
  (ModuleCat.{u} Λ)) (n : ℕ) : Ext.{u} (relativeFreeModuleYonedaSheaf (sET Y) Λ D.openComplHom) F n
  ≃ₗ[Λ] Ext.{u} (relativeFreeModuleYonedaSheaf (sET Y) Λ D.openComplPullbackHom) F n :=
  TauCeti.extLinearEquivOfIso Λ (asIso (relativeFreeModuleYonedaSheafMap (sET Y) Λ _ _ _ _
    D.excisionSquare_comm)).symm (Iso.refl F) n
end EtaleExcisionSquare
/-! ### Section 2: Milne Ch. VI Thm. 5.1 Local Smooth-Pair Rectification Roof -/
section SmoothPairRectification
open IsLocalization Submodule Module
open LinearMap (baseChange_tmul baseChange_comp baseChange_id restrictScalars_apply range_eq_top
  finrank_range_of_inj lTensor_surjective mk₂')
open Algebra.IsStandardSmoothOfRelativeDimension (isStandardSmooth localization_away of_algEquiv)
open MorphismProperty (of_isPullback pullback_fst pullback_snd)
local notation "qKE" => RingHom.quotientKerEquivOfSurjective
local notation "qKEs" => RingHom.quotientKerEquivOfSurjective_symm_apply
local notation "LA" => Localization.Away
local notation "SS[" n ", " R ", " S "]" => Algebra.IsStandardSmoothOfRelativeDimension n R S
local notation "aM[" A ", " B "]" => algebraMap A B
local notation "exSm" =>
  SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension_appLE_top
/-- Zero section `X ⟶ 𝔸(ULift.{u} (Fin c); X)`. -/
@[expose] def affineSpaceZeroSection (c : ℕ) (X : Scheme.{u}) : X ⟶ 𝔸(ULift.{u} (Fin c); X) :=
  homOfVector (𝟙 X) 0
local notation "z0" => affineSpaceZeroSection
/-- `z0 c X` is a section of `𝔸^c_X ↘ X`. -/
@[simp, reassoc] lemma affineSpaceZeroSection_over (c : ℕ) (X : Scheme.{u}) : z0 c X ≫ 𝔸(ULift.{u}
  (Fin c); X) ↘ X = 𝟙 X := homOfVector_over _ _
local notation "z0o" => affineSpaceZeroSection_over
/-- Naturality of `z0 c` under base change. -/
@[reassoc] lemma affineSpaceZeroSection_map (c : ℕ) {X Y : Scheme.{u}} (f : X ⟶ Y) : z0 c X ≫
  AffineSpace.map (ULift.{u} (Fin c)) f = f ≫ z0 c Y := AffineSpace.hom_ext (by
  rw [assoc, map_over, affineSpaceZeroSection_over_assoc, assoc, z0o, comp_id]) fun i ↦ (by
    change (z0 c X).appTop ((AffineSpace.map _ f).appTop (coord Y i)) = f.appTop ((z0 c Y).appTop
      (coord Y i)); simp only [affineSpaceZeroSection, map_appTop_coord, homOfVector_appTop_coord,
      Pi.zero_apply, map_zero])
local notation "z0m" => affineSpaceZeroSection_map
/-- Pullback stability of `z0 c`. -/
theorem isPullback_affineSpaceZeroSection (c : ℕ) {X Y : Scheme.{u}} (f : X ⟶ Y) : IsPullback (z0 c
  X) f (AffineSpace.map (ULift.{u} (Fin c)) f) (z0 c Y) := IsPullback.of_right (t := (isPullback_map
  (n := ULift.{u} (Fin c)) f).flip) (by rw [z0o, z0o]; exact IsPullback.of_id_fst) (z0m c f)

private lemma spCC_inv (c : ℕ) (R : CommRingCat.{u}) : Spec.map (ofHom (constantCoeff (σ := FinU.{u}
  c) (R := R))) ≫ (SpecIso (FinU.{u} c) R).inv = z0 c (Spec R) := AffineSpace.hom_ext (by
  rw [z0o c (Spec R), assoc, SpecIso_inv_over, ← Spec.map_comp, ← ofHom_comp, show (constantCoeff (σ
    := FinU.{u} c) (R := R)).comp C = RingHom.id R from RingHom.ext (constantCoeff_C _), ofHom_id,
    Spec.map_id]; rfl) fun _ ↦ (by rw [Scheme.Hom.comp_appTop, cA, SpecIso_inv_appTop_coord,
                                     affineSpaceZeroSection, homOfVector_appTop_coord,
                                     Pi.zero_apply, ← cA, ← ΓSpecIso_inv_naturality, cA]; simp)

/-- `z0 c X` is a closed immersion. -/
instance isClosedImmersion_affineSpaceZeroSection (c : ℕ) (X : Scheme.{u}) : IsClosedImmersion (z0 c
  X) := of_isPullback (isPullback_affineSpaceZeroSection c (specULiftZIsTerminal.{u}.from
  X)).flip <| (by rw [← spCC_inv c (of (ULift.{u} ℤ))]; have := IsClosedImmersion.spec_of_surjective
                    (ofHom (constantCoeff (σ := FinU.{u} c) (R := ULift.{u} ℤ))) fun r ↦ ⟨C r,
                    constantCoeff_C _ r⟩; infer_instance)

/-- Local smooth-pair rectification roof around `z : Z` (Milne Ch. VI Thm. 5.1). -/
structure SmoothPairRectificationRoof {Y Z : Scheme.{u}} (i : Z ⟶ Y) (c : ℕ) (z : Z) where
  /-- Open `V ⊆ Y`. -/ V : Y.Opens
  /-- `i z ∈ V`. -/ mem_V : i z ∈ V
  /-- `Z' ≃ Z ∩ V`. -/ Z' : Scheme.{u}
  /-- `Z' ↪ Z`. -/ iZ' : Z' ⟶ Z
  [isOpenImmersion_iZ' : IsOpenImmersion iZ']
  /-- `range iZ' = i⁻¹(V)`. -/ range_iZ' : Set.range iZ' = (i ⁻¹ᵁ V : Set Z)
  /-- `Z' ↪ V`. -/ iV : Z' ⟶ V.toScheme
  [isClosedImmersion_iV : IsClosedImmersion iV]
  /-- `Z' ≃ V ×_Y Z`. -/ isPullback_V : IsPullback iV iZ' V.ι i
  /-- Neighborhood `W`. -/ W : Scheme.{u}
  /-- `Z' ↪ W`. -/ iW : Z' ⟶ W
  [isClosedImmersion_iW : IsClosedImmersion iW]
  /-- `W ⟶ V`. -/ f₁ : W ⟶ V.toScheme
  [etale_f₁ : Etale f₁]
  /-- `W ⟶ Z' × 𝔸^c`. -/ f₂ : W ⟶ 𝔸(ULift.{u} (Fin c); Z')
  [etale_f₂ : Etale f₂]
  /-- Left square. -/ isPullback_left : IsPullback iW (𝟙 Z') f₁ iV
  /-- Right square. -/ isPullback_right : IsPullback iW (𝟙 Z') f₂ (z0 c Z')
namespace SmoothPairRectificationRoof
attribute [instance] isOpenImmersion_iZ' isClosedImmersion_iV isClosedImmersion_iW etale_f₁ etale_f₂
variable {Y Z : Scheme.{u}} {i : Z ⟶ Y} {c : ℕ} {z : Z} (R : SmoothPairRectificationRoof i c z)
/-- Composite étale map `W ⟶ V ↪ Y`. -/
@[expose] def toAmbient : R.W ⟶ Y := R.f₁ ≫ R.V.ι

/-- `toAmbient` is étale. -/
instance etale_toAmbient : Etale R.toAmbient := MorphismProperty.comp_mem _ _ _ ii ii

/-- Ambient left square is Cartesian. -/
theorem isPullback_ambient : IsPullback R.iW R.iZ' R.toAmbient i := by
  simpa only [toAmbient, id_comp] using R.isPullback_left.paste_vert R.isPullback_V

/-- Left-wing `EtaleExcisionSquare`. -/
@[expose] def leftExcisionSquare : EtaleExcisionSquare R.V.toScheme := ⟨R.Z', R.iV, R.W, R.f₁, R.Z',
  R.iW, 𝟙 _, R.isPullback_left⟩

/-- Right-wing `EtaleExcisionSquare`. -/
@[expose] def rightExcisionSquare : EtaleExcisionSquare 𝔸(ULift.{u} (Fin c); R.Z') := ⟨R.Z', z0 c
  R.Z', R.W, R.f₂, R.Z', R.iW, 𝟙 _, R.isPullback_right⟩
end SmoothPairRectificationRoof
private lemma mulSpan {A : Type u} [CommRing A] (I P : Ideal A) [P.IsPrime] (hIP : I ≤ P) (hIfg :
  I.FG) {c : ℕ} (t : FinU.{u} c → A) (ht : ∀ j, t j ∈ I) (hsp : span P.ResidueField (Set.range fun j
  ↦ (1 : P.ResidueField) ⊗ₜ[A] I.toCotangent ⟨t j, ht j⟩) = ⊤) : ∃ r₁ : A, r₁ ∉ P ∧ ∀ x ∈ I, r₁ * x
  ∈ Ideal.span (Set.range t) := by
  classical
  let κ := P.ResidueField; let J := Ideal.span (Set.range t); let R := Localization.AtPrime P; let
    fP := aM[A, R]; let m := IsLocalRing.maximalIdeal R; let IP := I.map fP; let JP := J.map fP; let
    K : Submodule R IP := comap IP.subtype (JP ⊔ m * IP); let M := IP ⧸ K; let qK := K.mkQ; let rS
    := P.primeCompl; have q0 {x : IP} : qK x = 0 ↔ x ∈ K := Quotient.mk_eq_zero K; have mI {x : A}
    {L : Ideal A} (h : x ∈ L) := Ideal.mem_map_of_mem fP h; let sR {x : IP} (h : (x : R) ∈ m * IP) :
    qK x = 0 := q0.mpr (mem_comap.mpr (mem_sup_right h)); let _ : Module κ M := Module.compHom M <|
    Ideal.Quotient.lift m (toAddMonoidEnd R M) fun r hr ↦ AddMonoidHom.ext fun q ↦ (by
    obtain ⟨⟨x, hx⟩, rfl⟩ := mkQ_surjective K q; exact sR (Ideal.mul_mem_mul hr hx)); have : IST A κ
    M := .of_algebraMap_smul fun a q ↦ algebraMap_smul R a q; have : SMulCommClass A κ M := ⟨fun a _
    q ↦ by rw [← algebraMap_smul κ a q, smul_comm, algebraMap_smul]⟩; let φ : I.Cotangent →ₗ[A] M :=
    liftQ _ ⟨⟨fun x : I ↦ qK ⟨fP x.1, mI x.2⟩, fun _ _ ↦ (congrArg qK (Subtype.ext (map_add fP _
    _))).trans (map_add qK _ _)⟩, fun a x ↦ (congrArg qK (Subtype.ext (map_mul fP a x.1))).trans
    ((map_smul qK _ _).trans (algebraMap_smul R a (qK _)))⟩ fun x hx ↦ sR <| (by
    have hPI : x.1 ∈ P * I := (pow_two I ▸ Ideal.mul_mono_left hIP) ((Ideal.toCotangent_eq_zero I
      x).mp ((Quotient.mk_eq_zero _).mpr hx)); dsimp only [m]; rw [← AtPrime.map_eq_maximalIdeal P
      R]; exact (Ideal.map_mul fP P I).symm ▸ mI hPI); let φκ : κ ⊗[A] I.Cotangent →ₗ[κ] M :=
    AlgebraTensorModule.lift <| mk₂' κ A (fun k q ↦ k • φ q) (fun _ _ _ ↦ add_smul ..) (fun _ _ _ ↦
    mul_smul ..) (fun _ _ _ ↦ by rw [map_add, smul_add]) (fun _ _ _ ↦ by rw [map_smul, smul_comm]);
    have h0 (z) : φκ z = 0 := span_induction (p := fun y _ ↦ φκ y = 0) (fun _ hy ↦ by
    rcases hy with ⟨j, rfl⟩; change (1 : κ) • qK ⟨fP (t j), _⟩ = 0; rw [one_smul]; exact q0.mpr
      (mem_comap.mpr <| mem_sup_left (mI (Ideal.subset_span ⟨j, rfl⟩)))) (map_zero _) (fun _ _ _ _
    ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) (hsp ▸ mem_top : z ∈ _); obtain ⟨Sf,
    hSf⟩ := hIfg; have hle : IP ≤ JP := le_of_le_smul_of_le_jacobson (I := m) ⟨Sf.image fP, by
    simp [IP, ← hSf, Ideal.map_span]⟩ (IsLocalRing.ringJacobson_eq_maximalIdeal (R := R)).ge <|
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (by
    simpa [φκ, φ, K, smul_eq_mul] using q0.mp (h0 ((1 : κ) ⊗ₜ[A] I.toCotangent ⟨x, hx⟩)))
  choose u hP hJ using fun g : Sf ↦ show ∃ u : A, u ∉ P ∧ u * g.1 ∈ J by
    obtain ⟨⟨⟨j, hj⟩, m1⟩, hm1⟩ := (mem_map_algebraMap_iff rS R).mp (hle (mI (hSf ▸
      Ideal.subset_span g.2))); obtain ⟨m2, hm2⟩ := (eq_iff_exists rS R).mp (by
      simpa [fP, map_mul] using hm1 : fP (g.1 * m1) = fP j); exact ⟨(m2 : A) * m1, rS.mul_mem m2.2
      m1.2, (by rw [mul_assoc, mul_comm (m1 : A) g.1, hm2]; exact J.mul_mem_left _ hj)⟩
  exact ⟨∏ g : Sf, u g, rS.prod_mem fun g _ ↦ hP g, fun x hx ↦ span_induction (p := fun y _ ↦ (∏ g :
    Sf, u g) * y ∈ J) (fun g hg ↦ by rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ ⟨g,
                                       hg⟩), mul_right_comm]; exact J.mul_mem_right _ (hJ ⟨g, hg⟩))
    (by simp) (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact J.add_mem ha hb) (fun a _ _ hb ↦ by
    rw [smul_eq_mul, mul_left_comm]; exact J.mul_mem_left a hb) (hSf.symm ▸ hx)⟩

private def tEqS {A B κ : Type u} [CommRing A] [CommRing B] [CommRing κ] [Algebra A B] [Algebra A κ]
  [Algebra B κ] [IST A B κ] (hπ : Function.Surjective aM[A, B]) (N : Type u) [AddCommGroup N]
  [Module A N] [Module B N] [IST A B N] : (κ ⊗[A] N) ≃ₗ[κ] (κ ⊗[B] N) := LinearEquiv.ofLinearMap
  (AlgebraTensorModule.lift <| mk₂' κ A (fun k n ↦ k ⊗ₜ[B] n) (fun _ _ _ ↦ add_tmul ..) (fun _ _ _ ↦
  smul_tmul' ..) (fun _ _ _ ↦ tmul_add ..) (fun a _ n ↦ by
  rw [← algebraMap_smul B a n, ← smul_tmul, smul_tmul', algebraMap_smul])) (AlgebraTensorModule.lift
  <| mk₂' κ B (fun k n ↦ k ⊗ₜ[A] n) (fun _ _ _ ↦ add_tmul ..) (fun _ _ _ ↦ smul_tmul' ..) (fun _ _ _
  ↦ tmul_add ..) (fun b _ _ ↦ by obtain ⟨a, rfl⟩ := hπ b; rw [algebraMap_smul, ← smul_tmul,
                                   smul_tmul', algebraMap_smul])) (LinearMap.ext fun z ↦
  TensorProduct.inductionOn z (fun _ _ ↦ rfl) fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂])
  (LinearMap.ext fun z ↦ TensorProduct.inductionOn z (fun _ _ ↦ rfl) fun _ _ h₁ h₂ ↦ by
  rw [map_add, map_add, h₁, h₂])

private lemma etCoords {Ω A B : Type u} [Field Ω] [CommRing A] [CommRing B] [Algebra Ω A] [Algebra Ω
  B] {d c : ℕ} [SS[d + c, Ω, A]] [SS[d, Ω, B]] (π : A →ₐ[Ω] B) (hπ : Function.Surjective π) (p :
  Ideal B) [p.IsPrime] : ∃ (r : A) (_ : r ∉ p.comap π.toRingHom) (s : FinU.{u} d → A) (t : FinU.{u}
  c → A), (∀ j, π (t j) = 0) ∧ (∀ a, π a = 0 → r * a ∈ Ideal.span (Set.range t)) ∧ (aeval (R := Ω)
  (fun k ↦ π (s k))).toRingHom.Etale ∧ (aeval (R := Ω) (Sum.elim (fun j ↦ aM[A, LA r] (t j)) (fun k
  ↦ aM[A, LA r] (s k)))).toRingHom.Etale := by
  classical
  let Fc := FinU.{u} c; let Fd := FinU.{u} d; let ΩA := Ω[A⁄Ω]; let ΩB := Ω[B⁄Ω]; let DA := D Ω A;
    let _ : Algebra A B := π.toRingHom.toAlgebra; have : IST Ω A B := .of_algebraMap_eq fun x ↦
    (π.commutes x).symm; have := isStandardSmooth (d + c) (R := Ω) (S := A); have :=
    isStandardSmooth d (R := Ω) (S := B); let P := p.comap π.toRingHom; have : P.IsPrime :=
    Ideal.IsPrime.comap π.toRingHom; have : Nontrivial B := ⟨0, 1, fun h ↦ ‹p.IsPrime›.ne_top
    (p.eq_top_iff_one.mpr (h ▸ p.zero_mem))⟩; have : Nontrivial A := ⟨0, 1, fun h ↦
    ‹P.IsPrime›.ne_top (P.eq_top_iff_one.mpr (h ▸ P.zero_mem))⟩; obtain ⟨ιA, σA, _, _, PA, hPA⟩ :=
    (ii : SS[d + c, Ω, A]).out; obtain ⟨ιB, σB, _, _, PB, hPB⟩ := (ii : SS[d, Ω, B]).out; have :=
    ofFinite ιA; have := ofFinite σA; have := ofFinite ιB; have := ofFinite σB; have hcA : card
    ((Set.range PA.map)ᶜ : Set ιA) = card (Fc ⊕ Fd) := (by
    rw [card_compl_set, Set.card_range_of_injective PA.map_inj, card_sum, card_ulift, card_ulift,
      card_fin, card_fin, add_comm]; simpa [Algebra.Presentation.dimension,
      Nat.card_eq_fintype_card] using hPA); have hcB : card ((Set.range PB.map)ᶜ : Set ιB) = card
    Fd := (by rw [card_compl_set, Set.card_range_of_injective PB.map_inj, card_ulift, card_fin];
                simpa [Algebra.Presentation.dimension, Nat.card_eq_fintype_card] using hPB); let bA
    := PA.basisKaehler.reindex (equivOfCardEq hcA); let eB := equivOfCardEq hcB; let bB :=
    PB.basisKaehler.reindex eB; choose s hs using fun k : Fd ↦ hπ (PB.val (eB.symm k)); have hbB (k)
    : bB k = D Ω B (π (s k)) := (by simp [bB, hs k]); let κ := P.ResidueField; let oK : κ := 1; let
    I := RingHom.ker aM[A, B]; have hIP : I ≤ P := fun _ ha ↦ (by
    change π _ = 0 at ha; change π _ ∈ p; rw [ha]; exact p.zero_mem); let qK := qKE (hf := hπ); let
    liftκ := Ideal.Quotient.lift I aM[A, κ] fun _ ha ↦ Ideal.algebraMap_residueField_eq_zero.mpr
    (hIP ha); let _ : Algebra B κ := (liftκ.comp qK.symm.toRingHom).toAlgebra; have : IST A B κ :=
    .of_algebraMap_eq fun a ↦ Eq.symm <| (by
    change liftκ (qK.symm (π.toRingHom a)) = _; rw [qKEs hπ]; rfl); let fC := kerCotangentToTensor Ω
    A B; let gM := (mapBaseChange Ω A B).restrictScalars A; have hfg : Function.Exact fC gM :=
    exact_kerCotangentToTensor_mapBaseChange Ω A B hπ; have hgS : Function.Surjective gM :=
    mapBaseChange_surjective Ω A B hπ; obtain ⟨rA, hret⟩ :=
    (Algebra.FormallySmooth.iff_split_injection (R := Ω) (P := A) (A := B) hπ).mp ii; let fκ :=
    fC.baseChange κ; let gκ := gM.baseChange κ; have hfκI : Function.Injective fκ :=
    Function.LeftInverse.injective (g := rA.baseChange κ) fun x ↦ congrArg (· x) (by
    rw [← baseChange_comp, hret, baseChange_id] : (rA.baseChange κ).comp fκ = LinearMap.id); have
    hgκS : Function.Surjective gκ := lTensor_surjective κ hgS; have hfgκ : Function.Exact fκ gκ :=
    lTensor_exact κ hfg hgS; let eBκ := tEqS (A := A) (B := B) (κ := κ) hπ ΩB; let eM := (tEqS (A :=
    A) (B := B) (κ := κ) hπ (B ⊗[A] ΩA)).trans (AlgebraTensorModule.cancelBaseChange A B κ κ ΩA);
    let bAκ := bA.baseChange κ; let bBκ := bB.baseChange κ; have : Module.Finite κ (κ ⊗[A] (B ⊗[A]
    ΩA)) := Module.Finite.equiv eM.symm; have : Module.Finite κ (κ ⊗[A] I.Cotangent) :=
    Module.Finite.of_injective fκ hfκI; have hdm : finrank κ (κ ⊗[A] I.Cotangent) = c := (by
    have h1 := gκ.finrank_range_add_finrank_ker; rw [range_eq_top.mpr hgκS, finrank_top,
      eBκ.finrank_eq, finrank_eq_card_basis bBκ, card_ulift, card_fin, eM.finrank_eq,
      finrank_eq_card_basis bAκ, card_sum, card_ulift, card_ulift, card_fin, card_fin,
      hfgκ.linearMap_ker_eq, finrank_range_of_inj hfκI] at h1; dsimp only [I] at h1 ⊢; omega); let
    Ss := Set.range fun x : I ↦ oK ⊗ₜ[A] I.toCotangent x; have hTp : span κ Ss = ⊤ :=
    eq_top_iff'.mpr fun v ↦ TensorProduct.inductionOn v (fun a m ↦ by
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective I m; rw [← mul_one a, ← smul_eq_mul, ←
      smul_tmul']; exact smul_mem _ a (subset_span ⟨x, rfl⟩)) fun _ _ ↦ add_mem; obtain ⟨ιT, hTs,
    bT⟩ := exists_linearIndependent κ Ss; let bC : Basis ιT κ (κ ⊗[A] I.Cotangent) := Basis.mk bT.2
    (by rw [Subtype.range_coe_subtype]; exact (bT.1.trans hTp).ge); have :=
    Module.Finite.finite_basis bC; have := ofFinite ιT; let eT : Fc ≃ ιT := (equivOfCardEq (by
    simp [Fc, FinU, ← finrank_eq_card_basis bC, hdm])).symm; choose tS htS using fun j : Fc ↦ hTs
    (eT j).2; let t : Fc → A := fun j ↦ (tS j).1; let bF := bC.reindex eT.symm; have :
    IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing Ω A; have hbF (j) : bF j = oK ⊗ₜ[A]
    I.toCotangent (tS j) := (by simp [bF, bC, htS j]); obtain ⟨r₁, hr₁, hrM⟩ := mulSpan I P hIP
    (IsNoetherian.noetherian I) t (fun j ↦ (tS j).2) (by
    convert bF.span_eq using 2; ext v; exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, (hbF j).trans hj⟩, fun ⟨j, hj⟩ ↦ ⟨j,
      (hbF j).symm.trans hj⟩⟩); let st : Fc ⊕ Fd → A := Sum.elim t s; let r₂ : A := bA.det fun idx ↦
    DA (st idx)
  have hr₂ : r₂ ∉ P := fun hP2 ↦ by
    let sK (ω : ΩA) := oK ⊗ₜ[A] ω; let w : Fc ⊕ Fd → κ ⊗[A] ΩA := fun idx ↦ sK (DA (st idx)); have
      hdt : bAκ.det w = 0 := (show bAκ.det w = aM[A, κ] r₂ by
      simp only [r₂, bAκ, w, sK, Basis.det_apply, RingHom.map_det]; congr 1; ext i j;
        simp [Basis.toMatrix_apply, Basis.baseChange_repr_tmul, oK, Algebra.smul_def]).trans
      (Ideal.algebraMap_residueField_eq_zero.mpr hP2); have hli : LinearIndependent κ w := (fLI).mpr
      fun a ha ↦ (by
      let em := eM.symm; have ha' := congrArg em ha; rw [map_zero, map_sum] at ha'; have hmg :=
        congrArg (eBκ.toLinearMap ∘ₗ gκ) ha'; rw [map_zero, map_sum, sum_sum_type] at hmg; have heM
        (ω : ΩA) : em (sK ω) = oK ⊗ₜ[A] ((1 : B) ⊗ₜ[A] ω) := eM.injective (by
        rw [show eM (em (sK _)) = sK _ from eM.apply_symm_apply _]; change _ =
          AlgebraTensorModule.cancelBaseChange A B κ κ ΩA (oK ⊗ₜ[B] ((1 : B) ⊗ₜ[A] _)); simp [sK]);
        have hft (j) : em (w (Sum.inl j)) = fκ (bF j) := (by
        change em (sK (DA (t j))) = fκ (bF j); rw [heM, hbF j]; dsimp only [fκ, fC, t];
          rw [baseChange_tmul, kerCotangentToTensor_toCotangent]); have ht0 (j) : eBκ (gκ (em (w
        (Sum.inl j)))) = 0 := (by rw [hft j, hfgκ.apply_apply_eq_zero _, map_zero]); have hsI (k) :
        eBκ (gκ (em (w (Sum.inr k)))) = bBκ k := (by
        change eBκ (gκ (em (sK (DA (s k))))) = bBκ k; rw [heM]; dsimp only [gκ, gM, bBκ, DA, oK];
          rw [baseChange_tmul, restrictScalars_apply, mapBaseChange_tmul, one_smul,
          KaehlerDifferential.map_D, show eBκ _ = (1 : κ) ⊗ₜ[B] _ from rfl, Basis.baseChange_apply,
          show aM[A, B] (s k) = π (s k) from rfl, ← hbB k]); simp only [map_smul,
        LinearMap.comp_apply, LinearEquiv.coe_coe, ht0, smul_zero, Finset.sum_const_zero, zero_add,
        hsI] at hmg; have haR := (fLI).mp bBκ.linearIndependent _ hmg; rw [sum_sum_type] at ha';
        simp only [map_smul, haR, zero_smul, map_zero, Finset.sum_const_zero, add_zero] at ha'; have
        hfs : fκ (∑ j : Fc, a (Sum.inl j) • bF j) = 0 := (by
        rw [map_sum]; convert ha' using 2 with j; rw [map_smul, ← hft j]); exact Sum.rec ((fLI).mp
        bF.linearIndependent _ (hfκI (hfs.trans (map_zero fκ).symm))) haR); exact
      (isEmpty_or_nonempty (Fc ⊕ Fd)).elim (fun _ ↦ one_ne_zero (by
      rwa [Basis.det_apply, Matrix.det_isEmpty] at hdt)) fun _ ↦ (bAκ.isUnit_det (Basis.mk hli
      (hli.span_eq_top_of_card_eq_finrank (finrank_eq_card_basis bAκ).symm).ge)).ne_zero (by
      simpa using hdt)
  let L₂ := LA r₂; let L₁₂ := LA (r₁ * r₂); let Ls := LA (aM[A, L₂] r₁); refine ⟨r₁ * r₂,
    P.primeCompl.mul_mem hr₁ hr₂, s, t, fun j ↦ (tS j).2, fun a ha ↦ (by
    rw [mul_comm r₁ r₂, mul_assoc]; exact Ideal.mul_mem_left _ r₂ (hrM a ha)),
    TauCeti.etale_aeval_of_basis (fun k ↦ π (s k)) bB hbB, ?_⟩; let eL : Ls ≃ₐ[A] L₁₂ := algEquiv
    (Submonoid.powers (r₁ * r₂)) Ls L₁₂; convert RingHom.Etale.respectsIso.left _ eL.toRingEquiv
    (RingHom.Etale.stableUnderComposition _ _ (bA.etale_aeval_localization_away_det st r₂ rfl)
    (RingHom.etale_algebraMap.mpr (ii : Algebra.Etale L₂ Ls))) using 1; have hA (a : A) : aM[A, L₁₂]
    a = eL (aM[L₂, Ls] (aM[A, L₂] a)) := (by rw [← algebraMap_apply A L₂ Ls a, eL.commutes]); exact
    ringHom_ext (fun idx ↦ by
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]; exact
      (algebraMap_apply Ω A L₁₂ idx).trans ((hA _).trans (congrArg (fun x ↦ eL (aM[L₂, Ls] x))
      (algebraMap_apply Ω A L₂ idx).symm))) (Sum.rec (fun j ↦ by simpa [st] using hA (t j)) (fun
    k ↦ by simpa [st] using hA (s k)))

private lemma roofOfC {Y Z : Scheme.{u}} {i : Z ⟶ Y} [IsClosedImmersion i] {c : ℕ} {z : Z} (V :
  Y.Opens) (hzV : i z ∈ V) {Ad : Scheme.{u}} (φZ : (i ⁻¹ᵁ V).toScheme ⟶ Ad) [Etale φZ] (φ :
  V.toScheme ⟶ 𝔸(FinU.{u} c; Ad)) [Etale φ] (hpV : IsPullback (i ∣_ V) φZ φ (z0 c Ad)) : Nonempty
  (SmoothPairRectificationRoof i c z) := by
  let Z' := (i ⁻¹ᵁ V).toScheme; let mφ := AffineSpace.map (FinU.{u} c) φZ; let iV := i ∣_ V; have :
    Etale mφ := of_isPullback (isPullback_map (n := FinU.{u} c) φZ).flip ii; let W₀ := pullback φ
    mφ; let p₁ := fst φ mφ; let f₂ := snd φ mφ; have : Etale p₁ := pullback_fst φ mφ ii; have :
    Etale f₂ := pullback_snd φ mφ ii; let Z₂ := pullback φZ φZ; let q₁ := fst φZ φZ; let q₂ := snd
    φZ φZ; let ι₂ : Z₂ ⟶ W₀ := lift (q₁ ≫ iV) (q₂ ≫ z0 c Z') (by
    rw [assoc, hpV.w, assoc, z0m, pullback.condition_assoc]); have hR : IsPullback ι₂ q₂ f₂ (z0 c
    Z') := IsPullback.of_isLimit (PullbackCone.IsLimit.mk (lift_snd _ _ _) (fun s ↦ lift (hpV.lift
    (s.fst ≫ p₁) (s.snd ≫ φZ) (by rw [assoc, condition, ← assoc, s.condition, assoc, z0m, assoc]))
    s.snd (hpV.lift_snd _ _ _)) (fun s ↦ hom_ext (by
    simp only [p₁, q₁, assoc, lift_fst]; rw [← assoc, lift_fst, hpV.lift_fst]) (by
      simp [q₂, s.condition])) (fun _ ↦ lift_snd _ _ _) (fun _ _ m₁ m₂ ↦ hom_ext ((cancel_mono iV).1
    (by have h := congrArg (· ≫ p₁) m₁; simp only [p₁, assoc, lift_fst] at h; rw [assoc, lift_fst,
          hpV.lift_fst]; exact h)) (m₂.trans (lift_snd _ _ _).symm))); have hL : IsPullback ι₂ q₁ p₁
    iV := (by have hO := hR.flip.paste_horiz (isPullback_affineSpaceZeroSection c φZ).flip; rw [←
                condition, ← condition (f := φ)] at hO; exact (IsPullback.of_right (t := hpV.flip)
                hO (lift_fst _ _ _).symm).flip); have : IsClosedImmersion ι₂ := of_isPullback
    hR.flip ii; let Δ : Z' ⟶ Z₂ := diagonal φZ; let UW : W₀.Opens := ⟨(ι₂ '' (Set.range Δ)ᶜ)ᶜ,
    (ι₂.isClosedEmbedding.isClosedMap _
    Δ.isOpenEmbedding.isOpen_range.isClosed_compl).isOpen_compl⟩; let iW : Z' ⟶ UW.toScheme :=
    IsOpenImmersion.lift UW.ι (Δ ≫ ι₂) (by
    rw [Opens.range_ι]; rintro _ ⟨x, rfl⟩ ⟨_, hy, hxy⟩; exact hy ⟨x, ι₂.isClosedEmbedding.injective
      hxy.symm⟩); have hiW : iW ≫ UW.ι = Δ ≫ ι₂ := IsOpenImmersion.lift_fac UW.ι (Δ ≫ ι₂) _; have hW
    : IsPullback iW Δ UW.ι ι₂ := (by
    have hp : ι₂ ⁻¹ᵁ UW = Δ.opensRange := (by
      ext y; change ι₂ y ∉ ι₂ '' (Set.range Δ)ᶜ ↔ y ∈ Set.range Δ; exact ⟨fun h ↦ by_contra fun hy ↦
        h ⟨y, hy, rfl⟩, fun hy h ↦ by
        rcases h with ⟨_, hy', he⟩; exact hy' (ι₂.isClosedEmbedding.injective he ▸ hy)⟩); let eΔ :=
      Δ.isoOpensRange ≪≫ Z₂.isoOfEq hp.symm; have heΔ : eΔ.hom ≫ (ι₂ ⁻¹ᵁ UW).ι = Δ := (by
      simp [eΔ, Scheme.Hom.isoOpensRange]); exact (isPullback_morphismRestrict ι₂ UW).of_iso eΔ.symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _) ((cancel_mono UW.ι).1 (by
      simp only [Iso.symm_hom, Iso.refl_hom, id_comp, assoc]; rw [morphismRestrict_ι, hiW, ← heΔ,
        assoc, Iso.inv_hom_id_assoc])) (by simp [← heΔ]) (by simp) (by simp)); have :
    IsClosedImmersion iW := of_isPullback hW.flip ii; exact ⟨⟨V, hzV, Z', (i ⁻¹ᵁ V).ι, (i ⁻¹ᵁ
    V).range_ι, iV, isPullback_morphismRestrict i V, UW.toScheme, iW, UW.ι ≫ p₁, UW.ι ≫ f₂, (by
    simpa only [Δ, q₁, pullback.diagonal_fst] using hW.paste_vert hL), (by
      simpa only [Δ, q₂, pullback.diagonal_snd] using hW.paste_vert hR)⟩⟩

/-- **Milne Ch. VI Thm. 5.1**: local smooth-pair rectification roof around every `z : Z`. -/
theorem exists_smoothPairRectificationRoof {Ω : Type u} [Field Ω] {Y Z : Scheme.{u}} (fY : Y ⟶ Spec
  (.of Ω)) (fZ : Z ⟶ Spec (.of Ω)) (i : Z ⟶ Y) [IsClosedImmersion i] (hi : i ≫ fY = fZ) (d c : ℕ)
  [SmoothOfRelativeDimension (d + c) fY] [SmoothOfRelativeDimension d fZ] (z : Z) : Nonempty
  (SmoothPairRectificationRoof i c z) := by
  classical
  let γ := (ΓSpecIso (.of Ω)).inv; have sB {X : Scheme.{u}} (f : X ⟶ Spec (.of Ω)) (n : ℕ) {U :
    X.Opens} (hU : IsAffineOpen U) (hstd : (f.appLE ⊤ U
    le_top).hom.IsStandardSmoothOfRelativeDimension n) (a : Γ(X, U)) [Algebra Ω Γ(X, X.basicOpen a)]
    (hAlg : aM[Ω, Γ(X, X.basicOpen a)] = (γ ≫ f.appLE ⊤ (X.basicOpen a) le_top).hom) : SS[n, Ω, Γ(X,
    X.basicOpen a)] := (by
    let G := Γ(X, U); let B := Γ(X, X.basicOpen a); let _ : Algebra Ω G := (γ ≫ f.appLE ⊤ U
      le_top).hom.toAlgebra; have : SS[n, Ω, G] := (rSSa n).mp ((rSSi).right _ (ΓSpecIso (.of
      Ω)).symm.commRingCatIsoToRingEquiv hstd); have := hU.isLocalization_basicOpen a; have : IST Ω
      G B := .of_algebraMap_eq fun x ↦ (by
      rw [hAlg]; exact (congrArg (·.hom (γ.hom x)) (f.appLE_map le_top (homOfLE (X.basicOpen_le
        a)).op)).symm); have := localization_away (R := G) (S := B) a; simpa only [zero_add] using
      Algebra.IsStandardSmoothOfRelativeDimension.trans (n := n) (m := 0) Ω G B); obtain ⟨V₀, hzV₀,
    hVs⟩ := exSm fY (d + c) (i z); obtain ⟨W₀, hzW₀, hWs⟩ := exSm fZ d z; obtain ⟨b₁, b₂, hbq, hzb₁⟩
    := exists_basicOpen_le_affine_inter (V₀.2.preimage i) W₀.2 z ⟨hzV₀, hzW₀⟩; obtain ⟨a₁, ha₁⟩ :=
    i.app_surjective V₀.1 V₀.2 b₁; let V₁ := Y.basicOpen a₁; have hV₁a := V₀.2.basicOpen a₁; let iV₁
    := i ⁻¹ᵁ V₁; have hZ₁ : iV₁ = Z.basicOpen b₁ := (i.preimage_basicOpen a₁).trans (congrArg
    Z.basicOpen ha₁); have hzV₁ : i z ∈ V₁ := (by change z ∈ iV₁; rw [hZ₁]; exact hzb₁); let A :
    Type u := Γ(Y, V₁); let B : Type u := Γ(Z, iV₁); let _ : Algebra Ω A := (γ ≫ fY.appLE ⊤ V₁
    le_top).hom.toAlgebra; let _ : Algebra Ω B := (γ ≫ fZ.appLE ⊤ iV₁ le_top).hom.toAlgebra; have :
    SS[d + c, Ω, A] := sB fY (d + c) V₀.2 hVs a₁ rfl; let eqO {U₁ U₂} (h : U₁ = U₂) :=
    (Z.presheaf.mapIso (eqToIso (congrArg op h))).commRingCatIsoToRingEquiv; have : SS[d, Ω,
    B] := (by
    let _ : Algebra Ω Γ(Z, Z.basicOpen b₂) := (γ ≫ fZ.appLE ⊤ (Z.basicOpen b₂)
      le_top).hom.toAlgebra; have := sB fZ d W₀.2 hWs b₂ rfl; have hU : Z.basicOpen b₂ = iV₁ :=
      (hZ₁.trans hbq).symm; exact of_algEquiv d (AlgEquiv.ofRingEquiv (f := eqO hU) fun x ↦ congrArg
      (·.hom (γ.hom x)) (fZ.appLE_map le_top (eqToHom (congrArg op hU))))); have hcπ : fY.appLE ⊤ V₁
    le_top ≫ i.app V₁ = fZ.appLE ⊤ iV₁ le_top := (by
    rw [← hi, i.app_eq_appLE, i.appLE_comp_appLE fY ⊤ V₁ iV₁ le_top le_rfl])
  let π : A →ₐ[Ω] B := {(i.app V₁).hom with commutes' := fun x ↦ congrArg (·.hom (γ.hom x)) hcπ};
    have hZa := hV₁a.preimage i
  obtain ⟨r, hrP, s, t, ht0, hrM, hEtB, hEtA⟩ := etCoords (d := d) (c := c) π (i.app_surjective V₁
    hV₁a) (hZa.primeIdealOf ⟨z, hzV₁⟩).asIdeal; let V := Y.basicOpen r; have hVa := hV₁a.basicOpen
    r; let iV := i ⁻¹ᵁ V; let Zb := Z.basicOpen (π r); have hZV : iV = Zb := i.preimage_basicOpen r;
    have hzV : i z ∈ V := (by change z ∈ iV; rw [hZV]; exact
                                (hZa.mem_basicOpen_iff_notMem_primeIdealOf ⟨z, hzV₁⟩ (π r)).mpr
                                hrP); have hZv := hVa.preimage i; let A' : Type u := Γ(Y, V); let B'
    : Type u := Γ(Z, iV); let Bz := Γ(Z, Zb); have : Away r A' := hV₁a.isLocalization_basicOpen r;
    let eA' : LA r ≃ₐ[A] A' := algEquiv (Submonoid.powers r) _ _; have : Away (π r) Bz :=
    hZa.isLocalization_basicOpen (π r); let Fc := FinU.{u} c; let Fd := FinU.{u} d; let eB' : Bz ≃+*
    B' := eqO hZV.symm; let fA := aM[A, A']; let fB := aM[B, Bz]; let t' : Fc → A' := fun j ↦ fA (t
    j); let π' := i.app V; have hπS := i.app_surjective V hVa; have hπn (a : A) : π'.hom (fA a) =
    eB' (fB (π a)) := (congrArg (·.hom a) (i.naturality (homOfLE (Y.basicOpen_le r)).op)).trans
    (congrArg (·.hom (π a)) (by rw [← fMC]; rfl : (Z.presheaf.map (homOfLE (Z.basicOpen_le (π
                                  r))).op ≫ Z.presheaf.map (eqToHom (congrArg op hZV.symm))) =
                                  _).symm); have hπt (j) : π'.hom (t' j) = 0 := (by
                                  rw [hπn, ht0 j, map_zero, map_zero]); have hkr : RingHom.ker
    π'.hom = Ideal.span (Set.range t') := (by
    refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hπt j));
      obtain ⟨⟨a, m⟩, hm⟩ := surj (Submonoid.powers r) x; obtain ⟨k, hk⟩ := m.2; have haB : fB (π a)
      = 0 := eB'.injective (by rw [map_zero, ← hπn, ← hm, map_mul, RingHom.mem_ker.mp hx,
                                 zero_mul]); obtain ⟨m2, hl⟩ := (map_eq_zero_iff (Submonoid.powers
      (π r)) _ _).mp haB; obtain ⟨l, hl0⟩ := m2.2; dsimp only at hk hl0; have hrl := hrM (r ^ l * a)
      (by rw [map_mul, map_pow, hl0]; exact hl); have hu := (Away.algebraMap_isUnit (S := A') r).pow
      (l + k + 1); have hx' : fA r ^ (l + k + 1) * x = fA (r * (r ^ l * a)) := (by
      rw [pow_succ, pow_add, show fA r ^ l * fA r ^ k * fA r * x = fA r * fA r ^ l * (x * fA r ^ k)
        by ring, ← map_pow fA r k, hk, hm]; simp only [map_mul, map_pow]; ring); have hx2 : x =
      ↑hu.unit⁻¹ * fA (r * (r ^ l * a)) := (by
      rw [← one_mul x, ← hu.unit.inv_mul, mul_assoc, hu.unit_spec, hx']); rw [hx2]; refine
      Ideal.mul_mem_left _ _ ?_; have h' := Ideal.mem_map_of_mem fA hrl; rwa [Ideal.map_span, ←
      Set.range_comp] at h'); let Ad := 𝔸(Fd; Spec (.of Ω)); let Adc := 𝔸(Fc; Ad); let Rd := MvP Fd
    Ω; let Rdc := MvP Fc Rd; let aB := aeval (R := Ω) (fun k ↦ π (s k)); let ψZ : of Rd ⟶ Γ(Z, iV)
    := ofHom ((eB'.toRingHom.comp fB).comp aB.toRingHom); have hZe : ψZ.hom.Etale :=
    RingHom.Etale.respectsIso.left _ eB' (RingHom.Etale.stableUnderComposition _ _ hEtB
    (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway (π r)))); let eSI :=
    (sumAlgEquiv Ω Fc Fd).symm; let Lr := LA r; let aA := aeval (R := Ω) (Sum.elim (fun j ↦ aM[A,
    Lr] (t j)) (fun k ↦ aM[A, Lr] (s k))); let ψY : of Rdc ⟶ Γ(Y, V) := ofHom ((eA'.toRingHom.comp
    aA.toRingHom).comp eSI.toRingHom); have hYe : ψY.hom.Etale := RingHom.Etale.respectsIso.right _
    eSI.toRingEquiv (RingHom.Etale.respectsIso.left _ eA'.toRingEquiv hEtA); have hYX (j : Fc) :
    ψY.hom (X j) = t' j := (by change eA' (aA (eSI (X j))) = t' j; simp [eSI, aA, Lr, t', fA,
                                 eA'.commutes]); let ev0 : of Rdc ⟶ of Rd := ofHom constantCoeff;
    let Lh (x : Rdc) := π'.hom (eA' (aA (eSI x))); let Rh (x : Rdc) := eB' (fB (aB (constantCoeff
    x))); have hcm : ψY ≫ π' = ev0 ≫ ψZ := hom_ext <| ringHom_ext (fun q ↦ congrArg (· q) (show (ψY
    ≫ π').hom.comp C = (ev0 ≫ ψZ).hom.comp C from ringHom_ext (fun ω ↦ by
    change Lh (C (C ω)) = Rh (C (C ω)); dsimp only [Lh, Rh]; rw [show eSI (C (C ω)) = C ω from
      sumAlgEquiv_symm_C_C Ω Fc Fd ω, constantCoeff_C, aeval_C, aeval_C, algebraMap_apply Ω A Lr ω,
      eA'.commutes, hπn, π.commutes]) fun k ↦ by
      change Lh (C (X k)) = Rh (C (X k)); dsimp only [Lh, Rh]; rw [show eSI (C (X k)) = X (.inr k)
        from sumAlgEquiv_symm_C_X Ω Fc Fd k, constantCoeff_C, aeval_X, aeval_X, Sum.elim_inr,
        eA'.commutes, hπn])) fun j ↦ (by simp [hYX, hπt, ev0]); have hPu : IsPushout ψY ev0 π'
    ψZ := (by
    let K := RingHom.ker π'.hom; let eQ := qKE hπS; have heQ : ∀ x, eQ.symm (π'.hom x) =
      Ideal.Quotient.mk K x := qKEs hπS; exact IsPushout.of_isColimit (PushoutCocone.IsColimit.mk
      hcm (fun s ↦ ofHom ((Ideal.Quotient.lift K s.inl.hom fun a ha ↦ span_induction (s := Set.range
      t') (p := fun y _ ↦ s.inl.hom y = 0) (fun _ hy ↦ by
      rcases hy with ⟨j, rfl⟩; simpa [ev0, hYX, constantCoeff_X (R := Rd) j] using congrArg (·.hom
        (X j)) s.condition) (map_zero _) (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by
        rw [smul_eq_mul, map_mul, hx, mul_zero]) (by
          change a ∈ Ideal.span (Set.range t'); rw [← hkr]; exact ha)).comp eQ.symm.toRingHom)) (fun
      _ ↦ hom_ext <| RingHom.ext fun _ ↦ by simp [eQ, π', heQ]) (fun s ↦ hom_ext <| RingHom.ext fun
      q ↦ by
      have hc : s.inl.hom (ψY.hom (C q)) = s.inr.hom q := (by
        simpa [ev0, constantCoeff_C (σ := Fc)] using congrArg (·.hom (C q)) s.condition); have h1 :
        π'.hom (ψY.hom (C q)) = ψZ.hom q := (by
        simpa [ev0, constantCoeff_C (σ := Fc)] using congrArg (·.hom (C q)) hcm);
        simp only [CommRingCat.hom_comp, ConcreteCategory.hom_ofHom, RingHom.coe_comp,
        Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]; rw [← h1, heQ]; exact hc)
      (fun _ _ hm _ ↦ hom_ext <| RingHom.ext fun b ↦ by
      obtain ⟨a, rfl⟩ := hπS b; simpa [eQ, π', heQ] using congrArg (·.hom a) hm))); let eAd :=
    SpecIso Fd (.of Ω); let eAdc : Adc ≅ Spec (.of Rdc) := (AffineSpace.functor.obj (op Fc)).mapIso
    eAd ≪≫ SpecIso Fc (.of Rd); let iz := hZv.isoSpec; let iy := hVa.isoSpec; let φZ : iV.toScheme ⟶
    Ad := iz.hom ≫ Spec.map ψZ ≫ eAd.inv; let φ : V.toScheme ⟶ Adc := iy.hom ≫ Spec.map ψY ≫
    eAdc.inv; have := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hZe; have :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hYe; have hSZ : Spec.map ev0 ≫ eAdc.inv =
    eAd.inv ≫ z0 c Ad := (by change Spec.map ev0 ≫ (SpecIso Fc (.of Rd)).inv ≫ AffineSpace.map Fc
                               eAd.inv = _; dsimp only [ev0]; rw [← assoc, spCC_inv c (of Rd),
                               z0m]); have hpV : IsPullback (i ∣_ V) φZ φ (z0 c Ad) := (by
                               have hiV : iz.hom ≫ Spec.map π' = (i ∣_ V) ≫ iy.hom := (by
                                 rw [← cancel_mono iy.inv, assoc, assoc, Iso.hom_inv_id, comp_id, ←
                                   cancel_mono V.ι, assoc, assoc, morphismRestrict_ι]; change iz.hom
                                   ≫ Spec.map (i.app V) ≫ hVa.fromSpec = iV.ι ≫ i;
                                   rw [i.app_eq_appLE, hVa.SpecMap_appLE_fromSpec i hZv le_rfl,
                                   hZv.isoSpec_hom_fromSpec_assoc]); exact
                                 (isPullback_SpecMap_of_isPushout ψY ev0 π' ψZ hPu).of_iso iz.symm
                                 iy.symm eAd.symm eAdc.symm ((cancel_epi iz.hom).1 (by
                                 simp only [Iso.symm_hom]; rw [← assoc, hiV, assoc, Iso.hom_inv_id,
                                   comp_id, Iso.hom_inv_id_assoc])) (by simp [φZ]) (by simp [φ])
                                 hSZ); exact roofOfC V hzV φZ φ hpV
end SmoothPairRectification
/-! ### Section 3: Koszul Graded-Commutativity & Relative-Support Compatibility -/
section KoszulGradedComm
open ShortComplex ModuleCat HomologicalComplex DerivedCategory Functor.LaxMonoidal Functor.Monoidal
  MonoidalPreadditive Limits.biprod MorphismProperty
open Functor.OplaxMonoidal (δ η)
open Ext (comp_assoc mk₀_comp_mk₀ comp_neg add_comp comp_add smul_comp precompOfLinear)
local notation "PFL" => PreservesFiniteLimits
local notation "PFC" => PreservesFiniteColimits
local notation "tL" => tensorLeft
local notation "tR" => tensorRight
local notation "m₀" => Ext.mk₀
local notation "mE" => Ext.mapExactFunctor
local notation "Z[" n "]" => ZModULift n
local notation "meNat" => Ext.mapExactFunctor_comp_mk₀_natTransApp
local notation "exTL" => exact_tensorLeft_of_isStalkwiseFlat
local notation "sfTT" => isStalkwiseFlat_tateTwistEtaleSheaf
local notation "tMul" => tateTwistMulIsoOfEq
local notation "tTw" => tateTwistEtaleSheaf
local notation "tD" => tensorHom_def
local notation "tD'" => tensorHom_def'
local notation "mE0" => Ext.mapExactFunctor_mk₀
local notation "hNR" => Adjunction.homEquiv_naturality_right
private abbrev MC (Λ : Type u) [CommRing Λ] := ModuleCat.{u} Λ

private abbrev EtMod (S : Scheme.{u}) (Λ : Type u) [CommRing Λ] := Sheaf (sET S) (MC Λ)
section AbstractExt
variable {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]
private lemma zsmul_c {X Y Z : C} {a b c : ℕ} (k : ℤ) (α : Ext.{w} X Y a) (β : Ext.{w} Y Z b) (h : a
  + b = c) : (k • α).comp β h = k • (α.comp β h) := (AddMonoidHom.mk' (fun γ : Ext.{w} X Y a ↦
  γ.comp β h) (fun γ₁ γ₂ ↦ add_comp γ₁ γ₂ β h)).map_zsmul k α

private lemma c_zsmul {X Y Z : C} {a b c : ℕ} (k : ℤ) (α : Ext.{w} X Y a) (β : Ext.{w} Y Z b) (h : a
  + b = c) : α.comp (k • β) h = k • (α.comp β h) := (AddMonoidHom.mk' (fun γ : Ext.{w} Y Z b ↦
  α.comp γ h) (fun γ₁ γ₂ ↦ comp_add α γ₁ γ₂ h)).map_zsmul k β

private lemma epiKill {X Y : C} {p : ℕ} (α : Ext.{w} X Y (p + 1)) : ∃ (Q : C) (q : Q ⟶ X), Epi q ∧
  (m₀ q).comp α (zero_add (p + 1)) = 0 := by
  let _ : HasDerivedCategory C := HasDerivedCategory.standard C; let n' : ℤ := -(p + 1 : ℤ); let sf
    := CochainComplex.singleFunctor C; let Q := DerivedCategory.Q (C := C); let up :=
    ComplexShape.up ℤ; let sI := ((DerivedCategory.singleFunctors C).shiftIso (p + 1) n' 0 (by
    lia)).hom.app Y; let φ : Q.obj ((sf 0).obj X) ⟶ Q.obj ((sf n').obj Y) := α.hom ≫ sI; obtain ⟨K,
    _, π, hπ, g, hφ⟩ := right_fac_of_isStrictlyLE φ 0; have : QuasiIso π :=
    (isIso_Q_map_iff_quasiIso C π).mp hπ; have : QuasiIsoAt π 0 := ii; let z0 :=
    K.isZero_of_isStrictlyLE 0 1 (by simp); let e := K.iCyclesIso 0 1 (by simp) (z0.eq_of_tgt _ _);
    let q : K.X 0 ⟶ X := e.inv ≫ K.homologyπ 0 ≫ homologyMap π 0 ≫ (singleObjHomologySelfIso _ _
    _).hom; have hπ0 : π.f 0 = q ≫ (singleObjXSelf up 0 X).inv := (by
    rw [← cancel_epi e.hom]; dsimp only [q, e]; rw [assoc, assoc, assoc, Iso.hom_inv_id_assoc,
      iCyclesIso_hom, HomologicalComplex.homologyπ_naturality_assoc]; dsimp [sf,
      CochainComplex.singleFunctor, CochainComplex.singleFunctors];
      rw [homologyπ_singleObjHomologySelfIso_hom_assoc, ← singleObjCyclesSelfIso_inv_iCycles,
      Iso.hom_inv_id_assoc, ← HomologicalComplex.cyclesMap_i]); let ι : (sf 0).obj (K.X 0) ⟶ K :=
    mkHomFromSingle (𝟙 (K.X 0)) (by rintro _ rfl; exact z0.eq_of_tgt _ _); have hιπ : ι ≫ π = (sf
    0).map q := from_single_hom_ext (by
    rw [comp_f, mkHomFromSingle_f, assoc, id_comp, hπ0]; exact (single_map_f_self up 0 q).symm);
    have hιg : ι ≫ g = 0 := from_single_hom_ext ((((sf n').obj Y).isZero_of_isStrictlyLE n' 0 (by
    lia)).eq_of_tgt _ _); exact ⟨K.X 0, q, ii, Ext.ext ((cancel_mono sI).1 (by
      rw [Ext.zero_hom, zero_comp, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp, assoc]; change
        (DerivedCategory.singleFunctor C 0).map q ≫ φ = 0; rw [show (DerivedCategory.singleFunctor C
        0).map q = Q.map (ι ≫ π) by rw [hιπ]; rfl, hφ, fMC, assoc, IsIso.hom_inv_id_assoc, ← fMC,
                                      hιg, Functor.map_zero]))⟩

private lemma preZero {P Q X Y : C} {p : ℕ} (r : P ⟶ Q) (q : Q ⟶ X) (α : Ext.{w} X Y p) (h : (m₀
  q).comp α (zero_add p) = 0) : (m₀ (r ≫ q)).comp α (zero_add p) = 0 := by
  rw [← mk₀_comp_mk₀, comp_assoc _ _ _ (zero_add 0) (zero_add p) (zero_add p), h, Ext.comp_zero]

private lemma cupPost {X Y Z W : C} {r : ℕ} {α : Ext.{w} X Y r} {β : Ext.{w} X Z r} {f : Y ⟶ Z} {m₁
  : Y ⟶ W} {m₂ : Z ⟶ W} {k : ℤ} (hm : f ≫ m₂ = m₁) (hc : α.comp (m₀ f) (add_zero r) = k • β) :
  α.comp (m₀ m₁) (add_zero r) = k • (β.comp (m₀ m₂) (add_zero r)) := by
  rw [← hm, ← mk₀_comp_mk₀, ← comp_assoc _ _ _ (add_zero r) (add_zero 0) (by lia), hc, zsmul_c]
variable [MonoidalCategory C] [MonoidalPreadditive C]
private abbrev bSC (S₁ S₂ : ShortComplex C) : ShortComplex C := ShortComplex.mk (biprod.lift (S₁.f ▷
  S₂.X₁) (-(S₁.X₁ ◁ S₂.f))) (kernel.lift (S₁.g ⊗ₘ S₂.g) (desc (S₁.X₂ ◁ S₂.f) (S₁.f ▷ S₂.X₂))
  (hom_ext' _ _ (by simp [tD', ← whiskerLeft_comp_assoc, S₂.zero]) (by
  simp [tD, ← comp_whiskerRight_assoc, S₁.zero]))) (equalizer.hom_ext (by simp [← tD, ← tD']))

private lemma ext1AntiAbs {S₁ S₂ : ShortComplex C} (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) [PFL
  (tR S₂.X₂)] [PFC (tR S₂.X₂)] [PFL (tR S₂.X₃)] [PFC (tR S₂.X₃)] [PFL (tL S₁.X₁)] [PFC (tL S₁.X₁)]
  [PFL (tL S₁.X₃)] [PFC (tL S₁.X₃)] [PFL (tR S₂.X₁)] [PFC (tR S₂.X₁)] (hDb : (bSC S₁ S₂).ShortExact)
  : (mE (tR S₂.X₃) hS₁.extClass).comp (mE (tL S₁.X₁) hS₂.extClass) rfl = -((mE (tL S₁.X₃)
  hS₂.extClass).comp (mE (tR S₂.X₁) hS₁.extClass) rfl) := by
  let f13 := S₁.f ▷ S₂.X₃; let g12 := S₁.g ▷ S₂.X₂; let g13 := S₁.g ▷ S₂.X₃; let f23 := S₁.X₃ ◁
    S₂.f; let g22 := S₁.X₂ ◁ S₂.g; let g23 := S₁.X₃ ◁ S₂.g; let gg := S₁.g ⊗ₘ S₂.g; let kι :=
    kernel.ι gg; let eR (X) [PFL (tR X)] [PFC (tR X)] := hS₁.map_of_exact (tR X); let eL (X) [PFL
    (tL X)] [PFC (tL X)] := hS₂.map_of_exact (tL X); have e13 := eR S₂.X₃; have e12 := eR S₂.X₂;
    have e23 := eL S₁.X₃; have hgg : Epi gg := (by
    rw [show gg = g12 ≫ g23 from tD _ _]; have : Epi g12 := e12.epi_g; have : Epi g23 := e23.epi_g;
      exact epi_comp _ _); let Dt : ShortComplex C := ShortComplex.mk kι gg (kernel.condition gg);
    have hDt : Dt.ShortExact := ShortComplex.ShortExact.mk (exact_of_f_is_kernel Dt (kernelIsKernel
    gg)); have := e13.mono_f; have := e23.mono_f; have : Mono f13 := e13.mono_f; have : Mono f23 :=
    e23.mono_f; let pR := e13.1.fIsKernel.lift (KernelFork.ofι (kι ≫ g22) ((assoc kι g22 g13).trans
    ((congrArg (kι ≫ ·) (tD' S₁.g S₂.g).symm).trans (kernel.condition gg)))); have hpR : pR ≫ f13 =
    kι ≫ g22 := e13.1.fIsKernel.fac _ .zero; let pL := e23.1.fIsKernel.lift (KernelFork.ofι (kι ≫
    g12) ((assoc kι g12 g23).trans ((congrArg (kι ≫ ·) (tD S₁.g S₂.g).symm).trans (kernel.condition
    gg)))); have hpL : pL ≫ f23 = kι ≫ g12 := e23.1.fIsKernel.fac _ .zero; let φR : Dt ⟶ S₁.map (tR
    S₂.X₃) := ⟨pR, g22, 𝟙 _, hpR, (tD' S₁.g S₂.g).symm.trans (comp_id gg).symm⟩; let ψR : bSC S₁ S₂
    ⟶ S₂.map (tL S₁.X₁) := ⟨-𝟙 _, biprod.snd, pR, (by simp), (cancel_mono f13).1 (hom_ext' _ _ (by
    simp [hpR, g22, kι, gg, ← whiskerLeft_comp, S₂.zero]) (by
      simp [hpR, g22, f13, kι, gg, ← tD, tD']))⟩; let φL : Dt ⟶ S₂.map (tL S₁.X₃) := ⟨pL, g12, 𝟙 _,
    hpL, (tD S₁.g S₂.g).symm.trans (comp_id gg).symm⟩; let ψL : bSC S₁ S₂ ⟶ S₁.map (tR S₂.X₁) := ⟨𝟙
    _, biprod.fst, pL, (by simp), (cancel_mono f23).1 (hom_ext' _ _ (by
    simp [hpL, g12, f23, kι, gg, ← tD', tD]) (by
      simp [hpL, g12, kι, gg, ← comp_whiskerRight, S₁.zero]))⟩; have h1 := hDt.extClass_naturality
    e13 φR; have h2 := hDb.extClass_naturality (eL S₁.X₁) ψR; have h3 := hDt.extClass_naturality e23
    φL; have h4 := hDb.extClass_naturality (eR S₂.X₁) ψL; simp only [φR, ψR, φL, ψL,
    Ext.mk₀_id_comp, Ext.mk₀_neg, comp_neg, Ext.mapExactFunctor_extClass] at h1 h2 h3 h4 ⊢; rw [←
    h1, comp_assoc _ _ _ (add_zero 1) (zero_add 1) rfl, ← h2, comp_neg, h4, ← comp_assoc _ _ _
    (add_zero 1) (zero_add 1) rfl, h3]

private lemma extInter (P : C → Prop) (hEx : ∀ {F : C}, P F → PFL (tL F) ∧ PFC (tL F) ∧ PFL (tR F) ∧
  PFC (tR F)) (hFac : ∀ {X Y : C}, P X → ∀ {p : ℕ} (α : Ext.{w} X Y (p + 1)), ∃ (K Q : C) (f : K ⟶
  Q) (g : Q ⟶ X) (hfg : f ≫ g = 0) (hT : (ShortComplex.mk f g hfg).ShortExact), P K ∧ P Q ∧ ∃ α' :
  Ext.{w} K Y p, hT.extClass.comp α' (add_comm 1 p) = α) (hAnti : ∀ {S₁ S₂ : ShortComplex C} (hS₁ :
  S₁.ShortExact) (hS₂ : S₂.ShortExact), P S₁.X₂ → P S₂.X₂ → [PFL (tR S₂.X₃)] → [PFC (tR S₂.X₃)] →
  [PFL (tL S₁.X₁)] → [PFC (tL S₁.X₁)] → [PFL (tL S₁.X₃)] → [PFC (tL S₁.X₃)] → [PFL (tR S₂.X₁)] →
  [PFC (tR S₂.X₁)] → (mE (tR S₂.X₃) hS₁.extClass).comp (mE (tL S₁.X₁) hS₂.extClass) rfl = -((mE (tL
  S₁.X₃) hS₂.extClass).comp (mE (tR S₂.X₁) hS₁.extClass) rfl)) {p q r : ℕ} (hpq : p + q = r) (hqp :
  q + p = r) {X₁ Y₁ X₂ Y₂ : C} (hX₁ : P X₁) (hX₂ : P X₂) [PFL (tL X₁)] [PFC (tL X₁)] [PFL (tL Y₁)]
  [PFC (tL Y₁)] [PFL (tR X₂)] [PFC (tR X₂)] [PFL (tR Y₂)] [PFC (tR Y₂)] (α : Ext.{w} X₁ Y₁ p) (β :
  Ext.{w} X₂ Y₂ q) : (mE (tR X₂) α).comp (mE (tL Y₁) β) hpq = ((-1 : ℤ) ^ (p * q)) • ((mE (tL X₁)
  β).comp (mE (tR Y₂) α) hqp) := by
  have hd1 : ∀ {S₁ : ShortComplex C} (hS₁ : S₁.ShortExact) (_ : P S₁.X₂) [PFL (tL S₁.X₁)] [PFC (tL
    S₁.X₁)] [PFL (tL S₁.X₃)] [PFC (tL S₁.X₃)] {q : ℕ} {X₂ Y₂ : C} (_ : P X₂) [PFL (tR X₂)] [PFC (tR
    X₂)] [PFL (tR Y₂)] [PFC (tR Y₂)] (β : Ext.{w} X₂ Y₂ q),
      (mE (tR X₂) hS₁.extClass).comp (mE (tL S₁.X₁) β) (add_comm 1 q) = ((-1 : ℤ) ^ q) • ((mE (tL
        S₁.X₃) β).comp (mE (tR Y₂) hS₁.extClass) rfl) := by
    intro S₁ hS₁ h₁₂ _ _ _ _ q
    induction q with
    | zero =>
      intro X₂ Y₂ _ _ _ _ _ β; obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective X₂ Y₂).2 β; let τ : tR X₂ ⟶ tR
        Y₂ := ⟨fun Z ↦ Z ◁ g, fun _ _ f ↦ by
        change (f ▷ X₂) ≫ (_ ◁ g) = (_ ◁ g) ≫ (f ▷ Y₂); rw [← tD, ← tD']⟩; rw [mE0, mE0, pow_zero,
        one_zsmul]; exact meNat hS₁.extClass τ
    | succ q ih =>
      intro X₂ Y₂ hX₂ _ _ _ _ β; obtain ⟨_, _, _, _, _, hT₂, h₂₁, h₂₂, β', rfl⟩ := hFac hX₂ β; have
        ⟨_, _, _, _⟩ := hEx h₂₁; rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, ←
        comp_assoc _ _ _ rfl (add_comm 1 q) (by lia), hAnti hS₁ hT₂ h₁₂ h₂₂, Ext.neg_comp,
        comp_assoc _ _ _ rfl (add_comm 1 q) (by lia), ih h₂₁ β', c_zsmul, ← comp_assoc _ _ _
        (add_comm 1 q) rfl (by lia), ← neg_one_zsmul, smul_smul, ← pow_succ']
  induction p generalizing X₁ r with
  | zero =>
    obtain rfl : r = q := (by lia); obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X₁ Y₁).2 α; let τ : tL X₁
      ⟶ tL Y₁ := ⟨fun Z ↦ f ▷ Z, fun _ _ g ↦ by
      change (X₁ ◁ g) ≫ (f ▷ _) = (f ▷ _) ≫ (Y₁ ◁ g); rw [← tD', ← tD]⟩; rw [mE0, mE0, zero_mul,
      pow_zero, one_zsmul]; exact (meNat β τ).symm
  | succ p ih =>
    obtain ⟨_, _, _, _, _, hT₁, h₁₁, h₁₂, α', rfl⟩ := hFac hX₁ α; have ⟨_, _, _, _⟩ := hEx h₁₁;
      rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, comp_assoc _ _ _ (add_comm 1 p) rfl
      (by lia), ih rfl (add_comm q p) h₁₁ α', c_zsmul, ← comp_assoc _ _ _ (add_comm 1 q) (add_comm q
      p) (by lia), hd1 hT₁ h₁₂ hX₂ β, zsmul_c, smul_smul, ← pow_add, show p * q + q = (p + 1) * q by
      ring, comp_assoc _ _ _ rfl (add_comm 1 p) (by lia)]

private lemma cupAbs [BraidedCategory C] (Λ : Type*) [CommRing Λ] [Linear Λ C] [MonoidalLinear Λ C]
  {F G : C} {p q r : ℕ} (hpq : p + q = r) (hqp : q + p = r) [PFL (tL (𝟙_ C))] [PFC (tL (𝟙_ C))] [PFL
  (tL F)] [PFC (tL F)] [PFL (tL G)] [PFC (tL G)] [PFL (tR (𝟙_ C))] [PFC (tR (𝟙_ C))] [PFL (tR G)]
  [PFC (tR G)] (α : Ext.{w} (𝟙_ C) F p) (β : Ext.{w} (𝟙_ C) G q) (hI : (mE (tR (𝟙_ C)) α).comp (mE
  (tL F) β) hpq = ((-1 : ℤ) ^ (p * q)) • ((mE (tL (𝟙_ C)) β).comp (mE (tR G) α) hqp)) :
  (yonedaExtCup Λ F G hpq α β).comp (m₀ (β_ F G).hom) (add_zero r) = ((-1 : ℤ) ^ (p * q)) •
  yonedaExtCup Λ G F hqp β α := by
  let u := 𝟙_ C; let ρ1 := m₀ (ρ_ u).inv; let ρI : 𝟭 C ⟶ tR u := ⟨fun _ ↦ (ρ_ _).inv, fun _ _ ↦
    rightUnitor_inv_naturality⟩; let m1 := mE (tL u) β; let rF := m₀ (ρ_ F).inv; let rG := m₀ (ρ_
    G).inv; have hρA : α.comp rF (add_zero p) = ρ1.comp (mE (tR u) α) (zero_add p) := (by
    have h := meNat α ρI; rwa [Ext.id_mapExactFunctor] at h); have hρB : β.comp rG (add_zero q) =
    ρ1.comp (mE (tR u) β) (zero_add q) := (by
    have h := meNat β ρI; rwa [Ext.id_mapExactFunctor] at h); have hβ1 := meNat α (⟨fun _ ↦ (β_ _
    G).hom, fun _ _ f ↦ braiding_naturality_left f G⟩ : tR G ⟶ tL G); have hβ2 := meNat β (⟨fun _ ↦
    (β_ u _).hom, fun _ _ f ↦ braiding_naturality_right _ f⟩ : tL u ⟶ tR u); have hu : (ρ_ u).inv ≫
    (β_ u u).hom = (ρ_ u).inv := (by rw [Iso.inv_comp_eq, Iso.eq_comp_inv, ← unitors_equal,
                                       braiding_leftUnitor, unitors_equal]); change (α.comp (rF.comp
    (mE (tL F) β) (zero_add q)) hpq).comp (m₀ (β_ F G).hom) (add_zero r) = ((-1 : ℤ) ^ (p * q)) •
    (β.comp (rG.comp (mE (tL G) α) (zero_add p)) hqp); rw [← comp_assoc α rF _ (add_zero p)
    (zero_add q) (by lia), hρA, comp_assoc ρ1 _ _ (zero_add p) hpq (by lia), hI, c_zsmul, zsmul_c,
    comp_assoc ρ1 _ _ (zero_add r) (add_zero r) (by lia), comp_assoc m1 _ _ hqp (add_zero p) (by
    lia), hβ1, ← comp_assoc m1 _ _ (add_zero q) (zero_add p) (by lia), hβ2, ← comp_assoc ρ1 _ _
    (zero_add q) hqp (by lia), ← comp_assoc ρ1 (m₀ (β_ u u).hom) _ (zero_add 0) (zero_add q) (by
    lia), mk₀_comp_mk₀, hu, ← hρB, comp_assoc β rG _ (add_zero q) (zero_add p) (by lia)]

/-- Postcomposed left relative Yoneda `Ext` cup product along `m : F ⊗ G ⟶ H`. -/
@[expose] def relativeYonedaExtCupPost (Λ : Type*) [CommRing Λ] [Linear Λ C] [MonoidalLinear Λ C] (K
  F G H : C) (m : F ⊗ G ⟶ H) [PFL (tL F)] [PFC (tL F)] {p q r : ℕ} (h : p + q = r) : Ext.{w} K F p
  →ₗ[Λ] Ext.{w} (𝟙_ C) G q →ₗ[Λ] Ext.{w} K H r := ⟨⟨fun α ↦ (Ext.postcompOfLinear (m₀ m) Λ _
  (add_zero r)).comp <| (precompOfLinear α Λ (F ⊗ G) h).comp <| (precompOfLinear (m₀ (ρ_ F).inv) Λ
  (F ⊗ G) (zero_add q)).comp <| (tL F).mapExtLinearMap Λ (𝟙_ C) G q, fun α₁ α₂ ↦ LinearMap.ext fun _
  ↦ (congrArg (·.comp (m₀ m) (add_zero r)) (add_comp α₁ α₂ _ h)).trans (add_comp _ _ (m₀ m)
  (add_zero r))⟩, fun c α ↦ LinearMap.ext fun _ ↦ (congrArg (·.comp (m₀ m) (add_zero r)) (smul_comp
  α _ h c)).trans (smul_comp _ (m₀ m) (add_zero r) c)⟩

private lemma relPre {Λ : Type*} [CommRing Λ] [Linear Λ C] [MonoidalLinear Λ C] {K' K F G H : C} (f
  : K' ⟶ K) (m : F ⊗ G ⟶ H) [PFL (tL F)] [PFC (tL F)] {p q r : ℕ} (h : p + q = r) (α : Ext.{w} K F
  p) (β : Ext.{w} (𝟙_ C) G q) : (m₀ f).comp (relativeYonedaExtCupPost Λ K F G H m h α β) (zero_add
  r) = relativeYonedaExtCupPost Λ K' F G H m h ((m₀ f).comp α (zero_add p)) β := by
  let γ := (m₀ (ρ_ F).inv).comp (mE (tL F) β) (zero_add q); exact (comp_assoc (m₀ f) (α.comp γ h)
    (m₀ m) (zero_add r) (add_zero r) (by lia)).symm.trans (congrArg (·.comp (m₀ m) (add_zero r))
    (comp_assoc (m₀ f) α γ (zero_add p) h (by lia)).symm)
end AbstractExt
section StalkFlatExt
variable {S : Scheme.{u}} (Λ : Type u) [CommRing Λ]
private abbrev SFlat (F : EtMod S Λ) : Prop := ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec
  (.of Ω) ⟶ S), Module.Flat Λ ((etaleStalk Λ s).obj F)

private lemma exFlat {F : EtMod S Λ} (hF : SFlat Λ F) : PFL (tL F) ∧ PFC (tL F) ∧ PFL (tR F) ∧ PFC
  (tR F) := by
  have ⟨_, _⟩ : PFL (tL F) ∧ PFC (tL F) := ((Functor.exact_tfae (tL F)).out 2 4).mp fun K hK ↦
    (exact_iff_forall_exact_map_etaleStalk _).mpr fun Ω _ _ s ↦ (by
    have := hF Ω s; let Fs := etaleStalk Λ s; exact (exact_iff_of_iso (isoMk (μIso Fs F K.X₁) (μIso
      Fs F K.X₂) (μIso Fs F K.X₃) (μ_natural_right Fs F K.f).symm (μ_natural_right Fs F
      K.g).symm)).mp (Module.Flat.lTensor_shortComplex_exact (Fs.obj F) _ (hK.map Fs))); exact ⟨ii,
    ii, preservesFiniteLimits_of_natIso (tensorLeftIsoTensorRight F),
    preservesFiniteColimits_of_natIso (tensorLeftIsoTensorRight F)⟩

private lemma epiFlat (F : EtMod S Λ) : ∃ (P : EtMod S Λ) (p : P ⟶ F), SFlat Λ P ∧ Epi p := by
  let L := presheafToSheaf (sET S) (MC Λ); let ad := sheafificationAdjunction (sET S) (MC Λ); let fL
    := free Λ; let SM := SmallModel.{u} S.AffineEtale; let eS := equivSmallModel.{u} S.AffineEtale;
    let fA := AffineEtale.Spec S; let ob (A : SM) := fA.obj (eS.inverse.obj A); let ι := Σ A : SM,
    F.obj.obj (op (ob A)); let Rp (x : ι) := yoneda.obj (ob x.1) ⋙ fL; let aW :=
    Adjunction.whiskerRight S.Etaleᵒᵖ (ModuleCat.adj Λ); let mkH (x : ι) : Rp x ⟶ F.obj :=
    (aW.homEquiv (yoneda.obj (ob x.1)) F.obj).symm (yonedaEquiv.symm x.2); let P := L.obj (∐ Rp);
    let p : P ⟶ F := (ad.homEquiv (∐ Rp) F).symm (Sigma.desc mkH); have hPf : SFlat Λ P := fun Ω _ _
    s ↦ (by
    let Φ := pointSmallEtale s; have := (ModuleCat.adj Λ).isLeftAdjoint; have :
      PreservesFilteredColimitsOfSize.{u, u} fL := ⟨fun _ _ _ ↦ ii⟩; let T (x : ι) :=
      Φ.presheafFiber.obj (yoneda.obj (ob x.1)); let iso : (etaleStalk Λ s).obj P ≅ fL.obj (∐ T) :=
      (Φ.presheafToSheafCompSheafFiberIso (MC Λ)).app (∐ Rp) ≪≫ PreservesCoproduct.iso
      Φ.presheafFiber Rp ≪≫ (Sigma.mapIso fun x ↦ (Φ.presheafFiberCompIso fL).app (yoneda.obj (ob
      x.1))) ≪≫ (PreservesCoproduct.iso fL T).symm; have : Module.Flat Λ (fL.obj (∐ T)) :=
      @Module.Flat.of_free Λ ((∐ T) →₀ Λ) _ _ _ (Module.Free.finsupp _ _ _); exact
      Module.Flat.of_linearEquiv iso.toLinearEquiv); refine ⟨P, p, hPf, ⟨fun {G} g₁ g₂ hg ↦ ?_⟩⟩;
    have hA (A₀ : SM) : g₁.hom.app (op (ob A₀)) = g₂.hom.app (op (ob A₀)) := hom_ext <|
    LinearMap.ext fun s ↦ (by
    let x : ι := ⟨A₀, s⟩; have h1 : mkH x ≫ g₁.hom = mkH x ≫ g₂.hom := (by
      have h := congrArg (fun φ ↦ ad.homEquiv (Rp x) G (L.map (Sigma.ι Rp x) ≫ φ)) hg; rw [← assoc,
        ← assoc, hNR _ _ g₁, hNR _ _ g₂, Adjunction.homEquiv_naturality_left] at h; simpa [p,
        Sigma.ι_comp_desc] using h); have h2 := congrArg (fun ψ ↦ yonedaEquiv (aW.homEquiv
      (yoneda.obj (ob A₀)) G.obj ψ)) h1; rwa [hNR, hNR, yonedaEquiv_comp, yonedaEquiv_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2); exact Sheaf.hom_ext <| NatTrans.ext <|
    funext fun U ↦ G.2.hom_ext ⟨_, fA.is_cover_of_isCoverDense (sET S) U.unop⟩ (g₁.hom.app U)
    (g₂.hom.app U) fun I ↦ (by
    rcases I.hf with ⟨A, f₁, f₂, hgf⟩; let eA := fA.mapIso (eS.unitIso.app A).symm; rw [←
      g₁.hom.naturality, ← g₂.hom.naturality, show I.f = (f₁ ≫ eA.inv) ≫ (eA.hom ≫ f₂) by
      rw [assoc, Iso.inv_hom_id_assoc, hgf], op_comp, fMC, assoc, assoc, g₁.hom.naturality,
        g₂.hom.naturality]; exact congrArg (F.obj.map (eA.hom ≫ f₂).op ≫ · ≫ G.obj.map (f₁ ≫
      eA.inv).op) (hA (eS.functor.obj A)))

private lemma flatFac {X Y : EtMod S Λ} (hX : SFlat Λ X) {p : ℕ} (α : Ext.{u} X Y (p + 1)) : ∃ (K P
  : EtMod S Λ) (f : K ⟶ P) (g : P ⟶ X) (w : f ≫ g = 0) (hT : (ShortComplex.mk f g w).ShortExact),
  SFlat Λ K ∧ SFlat Λ P ∧ ∃ α' : Ext.{u} K Y p, hT.extClass.comp α' (add_comm 1 p) = α := by
  obtain ⟨Q, q, hq, hq0⟩ := epiKill α; obtain ⟨P, r, hP, hr⟩ := epiFlat Λ Q; let T :=
    ShortComplex.mk (kernel.ι (r ≫ q)) (r ≫ q) (kernel.condition (r ≫ q)); have : Epi (r ≫ q) :=
    epi_comp r q; have hT : T.ShortExact := ShortComplex.ShortExact.mk (exact_of_f_is_kernel T
    (kernelIsKernel (r ≫ q))); obtain ⟨α', hα'⟩ := Ext.contravariant_sequence_exact₃ hT Y α (preZero
    r q α hq0) (add_comm 1 p); have hK : SFlat Λ T.X₁ := fun Ω _ _ s ↦ (by
    have hS := shortExact_map_etaleStalk s hT; let t := T.map (etaleStalk Λ s); have : Module.Flat Λ
      t.X₂ := hP Ω s; have : Module.Flat Λ t.X₃ := hX Ω s; exact
      Module.Flat.iff_rTensor_preserves_injective_linearMap.mpr fun A B _ _ _ _ h hh ↦
      Function.Injective.of_comp (f := t.f.hom.lTensor B) (by
      change Function.Injective ((t.f.hom.lTensor B).comp (h.rTensor t.X₁)); rw [show
        (t.f.hom.lTensor B).comp (h.rTensor t.X₁) = (h.rTensor t.X₂).comp (t.f.hom.lTensor A) by
        ext; rfl, LinearMap.coe_comp]; exact (Module.Flat.rTensor_preserves_injective_linearMap h
        hh).comp (LinearMap.lTensor_injective_of_exact_of_flat t.g.hom
        ((ModuleCat.epi_iff_surjective _).mp hS.epi_g) t.f.hom ((ModuleCat.mono_iff_injective _).mp
        hS.mono_f) ((ShortExact.moduleCat_exact_iff_function_exact _).mp hS.exact) A))); exact ⟨_,
    P, _, _, _, hT, hK, hP, α', hα'⟩

private lemma ext1Anti {S₁ S₂ : ShortComplex (EtMod S Λ)} (hS₁ : S₁.ShortExact) (hS₂ :
  S₂.ShortExact) (h₁₂ : SFlat Λ S₁.X₂) (h₂₂ : SFlat Λ S₂.X₂) [PFL (tR S₂.X₃)] [PFC (tR S₂.X₃)] [PFL
  (tL S₁.X₁)] [PFC (tL S₁.X₁)] [PFL (tL S₁.X₃)] [PFC (tL S₁.X₃)] [PFL (tR S₂.X₁)] [PFC (tR S₂.X₁)] :
  (mE (tR S₂.X₃) hS₁.extClass).comp (mE (tL S₁.X₁) hS₂.extClass) rfl = -((mE (tL S₁.X₃)
  hS₂.extClass).comp (mE (tR S₂.X₁) hS₁.extClass) rfl) := by
  have ⟨_, _, _, _⟩ := exFlat Λ h₁₂; have ⟨_, _, _, _⟩ := exFlat Λ h₂₂; let f11 := S₁.f ▷ S₂.X₁; let
    f12 := S₁.f ▷ S₂.X₂; let g11 := S₁.g ▷ S₂.X₁; let g12 := S₁.g ▷ S₂.X₂; let f21 := S₁.X₁ ◁ S₂.f;
    let f22 := S₁.X₂ ◁ S₂.f; let f23 := S₁.X₃ ◁ S₂.f; let g23 := S₁.X₃ ◁ S₂.g; let kι := kernel.ι
    (S₁.g ⊗ₘ S₂.g); let fb := (bSC S₁ S₂).f; let gr := desc f22 f12; let gb := (bSC S₁ S₂).g
  have hDb : (bSC S₁ S₂).ShortExact := (shortExact_iff_forall_shortExact_map_etaleStalk _).mpr fun Ω
    _ _ s ↦ by
    let F := etaleStalk Λ s; let M {A B} (h : A ⟶ B) := F.map h; let T := (S₁.X₂ ⊗ S₂.X₁) ⊞ (S₁.X₁ ⊗
      S₂.X₂); let p1 : T ⟶ _ := biprod.fst; let p2 : T ⟶ _ := biprod.snd; let i1 : _ ⟶ T := inl; let
      i2 : _ ⟶ T := inr; have hc {A B C} (f : A ⟶ B) (g : B ⟶ C) (x) : M g (M f x) = M (f ≫ g)
      x := (by dsimp only [M]; rw [fMC, cA]); let st {K : ShortComplex (EtMod S Λ)} (h :
      K.ShortExact) := shortExact_map_etaleStalk s h; have s12 := st (hS₁.map_of_exact (tR S₂.X₂));
      have s11 := st (hS₁.map_of_exact (tR S₂.X₁)); have s23 := st (hS₂.map_of_exact (tL S₁.X₃));
      have inj {K : ShortComplex (MC Λ)} (h : K.ShortExact) := (ModuleCat.mono_iff_injective K.f).mp
      h.mono_f; have ex {K : ShortComplex (MC Λ)} (h : K.ShortExact) :=
      (ShortExact.moduleCat_exact_iff_function_exact K).mp h.exact; have hM0 : ∀ {A B}, M (0 : A ⟶
      B) = 0 := fun {_ _} ↦ F.map_zero _ _; have hgf : f22 ≫ g12 = g11 ≫ f23 := (tD' S₁.g
      S₂.f).symm.trans (tD S₁.g S₂.f); refine shortComplex_shortExact _ (fun z ↦ ⟨fun hz ↦ ?_, fun
      ⟨a, ha⟩ ↦ (by change M gb z = 0; change M fb a = z at ha; rw [← ha, hc, (bSC S₁ S₂).zero,
                      hM0]; rfl)⟩) (fun a b hab ↦ inj s11 <| by
                      have h : M p1 (M fb a) = M p1 (M fb b) := congrArg (M p1) hab; change M f11 a
                        = M f11 b; rwa [hc, hc, show fb ≫ p1 = f11 by simp [fb, p1, f11]] at h) (fun
      k ↦ ?_)
    · have hz0 : M gr z = 0 := (by have h1 : M kι (M gb z) = M kι 0 := congrArg (M kι) hz;
                                     rwa [map_zero, hc, kernel.lift_ι] at h1); let z₁ := M p1 z; let
        z₂ := M p2 z; have hze : M f22 z₁ + M f12 z₂ = 0 := (by
        simpa [show gr = p1 ≫ f22 + p2 ≫ f12 from hom_ext' _ _ (by simp [gr, p1, p2]) (by
          simp [gr, p1, p2]), M, z₁, z₂] using hz0); have hz₁g : M g11 z₁ = 0 := inj s23 <| (by
            rw [map_zero]; change M f23 (M g11 z₁) = 0; rw [hc, ← hgf, ← hc]; simpa [hc f12, show
              f12 ≫ g12 = 0 by rw [← comp_whiskerRight, S₁.zero, zero_whiskerRight], hM0] using
              congrArg (M g12) hze); obtain ⟨a, ha⟩ := (ex s11 z₁).mp hz₁g; refine ⟨a, ?_⟩; change M
        f11 a = z₁ at ha; change M fb a = z; have hz₂e : z₂ = -M f21 a :=
        eq_neg_of_add_eq_zero_right <| inj s12 (by
        rw [map_zero]; change M f12 (M f21 a + z₂) = 0; rw [map_add, hc, show f21 ≫ f12 = f11 ≫ f22
          by rw [← tD', tD], ← hc, ha, hze]); have hid (v : F.obj T) : M i1 (M p1 v) + M i2 (M p2 v)
        = v := (by rw [hc, hc]; exact congrArg (· v) (show M (p1 ≫ i1) + M (p2 ≫ i2) = 𝟙 _ by
                     rw [← Functor.map_add, total, F.map_id])); rw [← hid (M fb a), ← hid z, show M
        p1 (M fb a) = z₁ by rw [hc]; simpa [fb, p1] using ha, show M p2 (M fb a) = z₂ by
                              rw [hc]; simp [M, fb, p2, hz₂e, f21]]
    · let w := M kι k; have hwg : M g23 (M g12 w) = 0 := (by
        rw [hc, ← tD, hc, kernel.condition, hM0]; rfl); obtain ⟨u, hu⟩ := (ex s23 _).mp hwg; obtain
        ⟨v₁, hv₁⟩ := (ModuleCat.epi_iff_surjective _).mp s11.epi_g u; change M f23 u = M g12
        w at hu; change M g11 v₁ = u at hv₁; obtain ⟨v₂, hv₂⟩ := (ex s12 (w - M f22 v₁)).mp (by
        change M g12 (w - M f22 v₁) = 0; rw [map_sub, hc f22, hgf, ← hc, hv₁, hu, sub_self]); change
        M f12 v₂ = w - M f22 v₁ at hv₂; refine ⟨M i1 v₁ + M i2 v₂, (ModuleCat.mono_iff_injective
        (F.map kι)).mp ii ?_⟩; change M kι (M gb (M i1 v₁ + M i2 v₂)) = M kι k; rw [map_add,
        map_add, hc, hc, hc, hc, kernel.lift_ι, inl_desc, inr_desc, hv₂]; abel
  exact ext1AntiAbs hS₁ hS₂ hDb
end StalkFlatExt
/-- **Koszul Graded-Commutativity of `yonedaExtCup`**. -/
theorem yonedaExtCup_gradedComm {S : Scheme.{u}} (Λ : Type u) [CommRing Λ] {F G : Sheaf (sET S)
  (ModuleCat.{u} Λ)} {p q r : ℕ} (hpq : p + q = r) (hqp : q + p = r) [PFL (tL F)] [PFC (tL F)] [PFL
  (tL G)] [PFC (tL G)] (α : Ext.{u} (𝟙_ _) F p) (β : Ext.{u} (𝟙_ _) G q) : (yonedaExtCup Λ F G hpq α
  β).comp (m₀ (β_ F G).hom) (add_zero r) = ((-1 : ℤ) ^ (p * q)) • yonedaExtCup Λ G F hqp β α := by
  have h1 : SFlat Λ (𝟙_ (EtMod S Λ)) := fun _ _ _ s ↦ Module.Flat.of_linearEquiv (εIso (etaleStalk Λ
    s)).symm.toLinearEquiv; have ⟨_, _, _, _⟩ := exFlat Λ h1; have :=
    preservesFiniteLimits_of_natIso (tensorLeftIsoTensorRight G); have :=
    preservesFiniteColimits_of_natIso (tensorLeftIsoTensorRight G); exact cupAbs Λ hpq hqp α β
    (extInter (SFlat Λ) (exFlat Λ) (flatFac Λ) (ext1Anti Λ) hpq hqp h1 h1 α β)

/-- Braiding on Tate-twist sheaves commutes with `tateTwistMulIsoOfEq`. -/
theorem tateTwist_braiding_comp_mulIso (S : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) {a b c :
  ℕ} (h : a + b = c) (h' : b + a = c) : (β_ (tTw S n a) (tTw S n b)).hom ≫ (tMul S n h').hom = (tMul
  S n h).hom := by
  subst h; let Λ := Z[n]; let T := tTw S n; let M := muModEtaleSheaf S n; apply
    hom_ext_of_forall_etaleStalk Λ; intro Ω _ _ s; let Fs := etaleStalk Λ s; let G (k) := Fs.obj (T
    k); let μF := μ Fs; let δF := δ Fs; let mT (x y) := (tateTwistMulIso S n x y).hom; let u1 := 𝟙_
    (MC Λ); let eM : Fs.obj M ≅ u1 := etaleStalkMuModEtaleSheafIsoSelf S n hn s; let eT : ∀ k, G k ≅
    u1 := Nat.rec (εIso Fs).symm fun k ih ↦ (μIso Fs (T k) M).symm ≪≫ (ih ⊗ᵢ eM) ≪≫ λ_ u1; have hu :
    (β_ u1 u1).hom = 𝟙 _ := (by rw [← cancel_mono (λ_ u1).hom, braiding_leftUnitor, id_comp,
                                  unitors_equal]); have eH {X Y : MC Λ} (e : X ≅ Y) : Epi e.hom :=
    ii
  have hbr : μF (T a) (T b) ≫ Fs.map (β_ _ _).hom = (β_ (G a) (G b)).hom ≫ μF (T b) (T a) := by
    let L := presheafToSheaf (sET S) (MC Λ); let _ : L.Monoidal := inferInstanceAs
      (Localization.Monoidal.toMonoidalCategory (L := L) (W := (sET S).W) (Iso.refl _)).Monoidal;
      have hB : μ L (T a).obj (T b).obj ≫ L.map (β_ _ _).hom = (β_ _ _).hom ≫ μ L (T b).obj (T
      a).obj := (by let _ : L.Braided := inferInstanceAs (Localization.Monoidal.toMonoidalCategory
                      (L := L) (W := (sET S).W) (Iso.refl _)).Braided; exact
                      Functor.LaxBraided.braided (F := L) _ _); let Φ := pointSmallEtale s; let Fp
      := Φ.presheafFiber (A := MC Λ); let Xo := (T a).obj; let Yo := (T b).obj; let e :=
      Φ.presheafToSheafCompSheafFiberIso (MC Λ); have hpr : μ Fp Xo Yo ≫ Fp.map (β_ Xo Yo).hom = (β_
      (Fp.obj Xo) (Fp.obj Yo)).hom ≫ μ Fp Yo Xo := (by
      rw [← cancel_mono (δ Fp Yo Xo), assoc, ← cancel_epi (δ Fp Xo Yo), δ_μ_assoc]; apply
        Φ.presheafFiber_hom_ext; intro U u; rw [assoc, μ_δ, comp_id, ← assoc,
        Φ.toPresheafFiber_naturality, assoc, Φ.toPresheafFiber_δ]; change (β_ (Xo.obj (op U))
        (Yo.obj (op U))).hom ≫ (Φ.toPresheafFiber U u Yo ⊗ₘ Φ.toPresheafFiber U u Xo) = _; rw [←
        braiding_naturality, ← assoc, Φ.toPresheafFiber_δ]; rfl); have hL : μF (L.obj Xo) (L.obj Yo)
      ≫ Fs.map (β_ (L.obj Xo) (L.obj Yo)).hom = (β_ (Fs.obj (L.obj Xo)) (Fs.obj (L.obj Yo))).hom ≫
      μF (L.obj Yo) (L.obj Xo) := (by
      have hc : μ (L ⋙ Fs) Xo Yo ≫ Fs.map (L.map (β_ Xo Yo).hom) = (β_ ((L ⋙ Fs).obj Xo) ((L ⋙
        Fs).obj Yo)).hom ≫ μ (L ⋙ Fs) Yo Xo := (by
        rw [← cancel_mono (e.hom.app (Yo ⊗ Xo)), assoc, assoc, show Fs.map (L.map _) ≫ _ = _ from
          e.hom.naturality _, ← assoc (μ _ Xo Yo), NatTrans.IsMonoidal.tensor (τ := e.hom) Xo Yo,
          assoc, hpr, ← assoc, braiding_naturality, assoc, ← NatTrans.IsMonoidal.tensor (τ := e.hom)
          Yo Xo]); rw [comp_μ, comp_μ, assoc, ← fMC, hB, fMC, ← assoc] at hc; rw [← cancel_mono
        (Fs.map (μ L Yo Xo))]; simpa only [assoc, Functor.comp_obj] using hc); let cX : L.obj Xo ≅ T
      a := asIso ((sheafificationAdjunction _ _).counit.app (T a)); let cY : L.obj Yo ≅ T b := asIso
      ((sheafificationAdjunction _ _).counit.app (T b)); have : Epi (Fs.map cX.hom ⊗ₘ Fs.map cY.hom)
      := eH (Fs.mapIso cX ⊗ᵢ Fs.mapIso cY); rw [← cancel_epi (Fs.map cX.hom ⊗ₘ Fs.map cY.hom), ←
      assoc, μ_natural, assoc, ← fMC, braiding_naturality, fMC, ← assoc, hL, assoc, ← μ_natural, ←
      assoc, ← braiding_naturality, assoc]
  have hM : ∀ x y, μF (T x) (T y) ≫ Fs.map (mT x y) ≫ (eT (x + y)).hom = ((eT x).hom ⊗ₘ (eT y).hom)
    ≫ (λ_ u1).hom := fun x ↦ Nat.rec (by
    change μF (T x) (𝟙_ _) ≫ Fs.map (ρ_ (T x)).hom ≫ (eT x).hom = ((eT x).hom ⊗ₘ η Fs) ≫ (λ_
      u1).hom; have : Epi (G x ◁ ε Fs) := eH (whiskerLeftIso (G x) (εIso Fs)); rw [← cancel_epi (G x
      ◁ ε Fs), ← assoc (G x ◁ _), ← assoc (G x ◁ _ ≫ _), assoc (G x ◁ _), ← right_unitality, ←
      rightUnitor_naturality, unitors_equal, tD', assoc, ← whiskerLeft_comp_assoc, ε_η,
      whiskerLeft_id, id_comp]) fun y ih ↦ (by
      let eX := (eT x).hom; let eY := (eT y).hom; let eZ := (eT (x + y)).hom; have : Epi (G x ◁ μF
        (T y) M) := eH (whiskerLeftIso (G x) (μIso Fs (T y) M)); rw [← cancel_epi (G x ◁ μF (T y)
        M)]; have hmS : mT x (y + 1) = (α_ (T x) (T y) M).inv ≫ (mT x y ▷ M) := rfl; have heS : (eT
        (x + (y + 1))).hom = δF (T (x + y)) M ≫ (eZ ⊗ₘ eM.hom) ≫ (λ_ u1).hom := rfl; have heY : (eT
        (y + 1)).hom = δF (T y) M ≫ (eY ⊗ₘ eM.hom) ≫ (λ_ u1).hom := rfl; have hα : (G x ◁ μF (T y)
        M) ≫ μF (T x) (T y ⊗ M) ≫ Fs.map (α_ (T x) (T y) M).inv = (α_ (G x) (G y) (Fs.obj M)).inv ≫
        (μF (T x) (T y) ▷ Fs.obj M) ≫ μF (T x ⊗ T y) M := (by
        rw [Iso.eq_inv_comp, ← associativity_assoc, ← fMC, Iso.hom_inv_id, Fs.map_id, comp_id]);
        rw [hmS, heS, heY]; simp only [fMC, assoc]; rw [← assoc (G x ◁ _) (μF (T x) _), ← assoc _
        (Fs.map (α_ _ _ _).inv), assoc (G x ◁ _), hα, assoc, assoc, ← assoc (μF _ _), ←
        μ_natural_left, assoc, μ_δ_assoc, ← comp_whiskerRight_assoc, tD eZ, assoc, ←
        comp_whiskerRight_assoc, assoc (μF _ _), ih, comp_whiskerRight_assoc, ←
        whisker_exchange_assoc, ← tensorHom_def_assoc, ← associator_inv_naturality_assoc, tD' eX (δF
        (T y) M ≫ _), assoc, ← whiskerLeft_comp_assoc, μ_δ_assoc, ← tensorHom_def'_assoc, show eX ⊗ₘ
        (eY ⊗ₘ eM.hom) ≫ (λ_ u1).hom = (eX ⊗ₘ (eY ⊗ₘ eM.hom)) ≫ (u1 ◁ (λ_ u1).hom) by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, comp_id], assoc]; congr 1;
        rw [Iso.inv_comp_eq, ← assoc, triangle, unitors_equal]); have heq {x y} (hxy : x = y) :
    Fs.map (eqToHom (congrArg T hxy)) ≫ (eT y).hom = (eT x).hom := (by subst hxy; simp); change
    Fs.map ((β_ (T a) (T b)).hom ≫ (tMul S n h').hom) = Fs.map (tMul S n rfl).hom; have : Epi (μF (T
    a) (T b)) := eH (μIso Fs (T a) (T b)); rw [← cancel_epi (μF (T a) (T b)), ←
    Iso.cancel_iso_hom_right _ _ (eT (a + b)), show (tMul S n h').hom = mT b a ≫ eqToHom (congrArg T
    h') from rfl, show (tMul S n rfl).hom = mT a b ≫ eqToHom (congrArg T rfl) from rfl];
    simp only [fMC, assoc]; rw [heq h', heq rfl, ← assoc (μF (T a) (T b)), hbr, assoc, hM b a, hM a
    b, ← braiding_naturality_assoc, hu, id_comp]

/-- **Koszul Graded-Commutativity of `etaleTateCup`**: `a ∪ b = (-1)^{pq} b ∪ a`. -/
theorem etaleTateCup_gradedComm (S : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) {p q r a b c :
  ℕ} (hdeg : p + q = r) (hdeg' : q + p = r) (htw : a + b = c) (htw' : b + a = c) (α : EtaleTateCohom
  S n p a) (β : EtaleTateCohom S n q b) : etaleTateCup S n hn hdeg htw α β = ((-1 : ℤ) ^ (p * q)) •
  etaleTateCup S n hn hdeg' htw' β α := by
  have ⟨_, _⟩ := exTL Z[n] (sfTT S n hn a); have ⟨_, _⟩ := exTL Z[n] (sfTT S n hn b);
    rw [etaleTateCup_apply, etaleTateCup_apply]; exact cupPost (tateTwist_braiding_comp_mulIso S n
    hn htw htw') (yonedaExtCup_gradedComm Z[n] hdeg hdeg' α β)

/-- Canonical morphism `𝟙_ ⟶ Λ_S` to the free sheaf on `S`. -/
@[expose] def etaleUnitToFreeTop (S : Scheme.{u}) (Λ : Type u) [CommRing Λ] : 𝟙_ (Sheaf (sET S)
  (ModuleCat.{u} Λ)) ⟶ (freeModuleYonedaSheafFunctor (sET S) Λ).obj (Etale.mk (𝟙 S)) := by
  let L := presheafToSheaf (sET S) (ModuleCat.{u} Λ); have : L.Monoidal := inferInstanceAs
    (Localization.Monoidal.toMonoidalCategory (L := L) (W := (sET S).W) (Iso.refl _)).Monoidal; let
    t1 := Etale.mk (𝟙 S); let th (U : S.Etale) : U ⟶ t1 := Over.homMk U.hom (comp_id _); let F₀ :=
    (freeModuleYonedaSheafFunctor (sET S) Λ).obj t1; let s₀ := freeModuleYonedaSheafSectionsEquiv
    (sET S) Λ _ F₀ (𝟙 F₀); exact (εIso L).hom ≫ ((sheafificationAdjunction (sET S) (ModuleCat.{u}
    Λ)).homEquiv _ F₀).symm ⟨fun U ↦ ofHom (LinearMap.toSpanSingleton Λ _ (F₀.obj.map (th U.unop).op
    s₀)), fun {U V} g ↦ hom_ext <| LinearMap.ext fun (r : Λ) ↦ by
    change r • F₀.obj.map (th V.unop).op s₀ = F₀.obj.map g (r • F₀.obj.map (th U.unop).op s₀);
      rw [map_smul, ← cA, ← fMC, show (th U.unop).op ≫ g = (th V.unop).op from congrArg
      Quiver.Hom.op (Over.Hom.ext ((comp_id _).symm.trans ((g.unop ≫ th U.unop).w)))]⟩

/-- Relative étale Tate-twist cohomology `H^p_{V \ U}(V, μ_n^{⊗ a})`. -/
abbrev RelativeEtaleTateCohom (S : Scheme.{u}) (n : ℕ) {U V : S.Etale} (i : U ⟶ V) (p a : ℕ) : Type
  u := Ext.{u} (relativeFreeModuleYonedaSheaf (sET S) Z[n] i) (tTw S n a) p

/-- Forget-support map `H^p_Z(S, μ_n^{⊗ a}) →ₗ H^p(S, μ_n^{⊗ a})`. -/
@[expose] def relativeEtaleTateForget (S : Scheme.{u}) (n : ℕ) {U : S.Etale} (i : U ⟶ Etale.mk (𝟙
  S)) (p a : ℕ) : RelativeEtaleTateCohom S n i p a →ₗ[Z[n]] EtaleTateCohom S n p a :=
  precompOfLinear (m₀ (etaleUnitToFreeTop S Z[n] ≫ cokernel.π ((freeModuleYonedaSheafFunctor _
  Z[n]).map i))) Z[n] (tTw S n a) (zero_add p)

/-- Left relative-support étale Tate-twist cup product. -/
@[expose] def relativeEtaleTateCup (S : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) {U V :
  S.Etale} (i : U ⟶ V) {p q r a b c : ℕ} (hdeg : p + q = r) (htw : a + b = c) :
  RelativeEtaleTateCohom S n i p a →ₗ[Z[n]] EtaleTateCohom S n q b →ₗ[Z[n]] RelativeEtaleTateCohom S
  n i r c := by
  have ⟨_, _⟩ := exTL Z[n] (sfTT S n hn a); exact relativeYonedaExtCupPost Z[n] _ _ _ _ (tMul S n
    htw).hom hdeg

/-- **Forget-Support Compatibility of `etaleTateCup`**. -/
theorem relativeEtaleTateForget_cup (S : Scheme.{u}) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤))) {U :
  S.Etale} (i : U ⟶ Etale.mk (𝟙 S)) {p q r a b c : ℕ} (hdeg : p + q = r) (htw : a + b = c) (α :
  RelativeEtaleTateCohom S n i p a) (β : EtaleTateCohom S n q b) : relativeEtaleTateForget S n i r c
  (relativeEtaleTateCup S n hn i hdeg htw α β) = etaleTateCup S n hn hdeg htw
  (relativeEtaleTateForget S n i p a α) β := by
  have ⟨_, _⟩ := exTL Z[n] (sfTT S n hn a); rw [etaleTateCup_apply]; exact relPre _ (tMul S n
    htw).hom hdeg α β

/-- **Excision Compatibility of `relativeEtaleTateCup`**. -/
theorem EtaleExcisionSquare.relativeEtaleTateCup_excision {Y : Scheme.{u}} (D : EtaleExcisionSquare
  Y) (n : ℕ) (hn : IsUnit (n : Γ(Y, ⊤))) {p q r a b c : ℕ} (hdeg : p + q = r) (htw : a + b = c) (α :
  RelativeEtaleTateCohom Y n D.openComplHom p a) (β : EtaleTateCohom Y n q b) :
  D.relativeModuleExtExcisionEquiv Z[n] (tTw Y n c) r (relativeEtaleTateCup Y n hn D.openComplHom
  hdeg htw α β) = relativeEtaleTateCup Y n hn D.openComplPullbackHom hdeg htw
  (D.relativeModuleExtExcisionEquiv Z[n] (tTw Y n a) p α) β := by
  have ⟨_, _⟩ := exTL Z[n] (sfTT Y n hn a); simp only [relativeModuleExtExcisionEquiv,
    TauCeti.extLinearEquivOfIso_apply, Iso.symm_inv, Iso.refl_hom, Ext.comp_mk₀_id, asIso_hom];
    exact relPre _ (tMul Y n htw).hom hdeg α β
end KoszulGradedComm
/-! ### Section 4: Closed Witnesses & Drop-One Sharpness Counterexamples -/
open HasRingHomProperty (of_source_openCover appTop Spec_iff comp_of_isOpenImmersion)
local notation "ℚ̄" => AlgebraicClosure ℚ
local notation "cP" => coordProjectiveSpace
local notation "aSD" => Algebra.smul_def
/-- Projective `m`-space `ℙᵐ_R` is smooth of relative dimension `m` over `Spec R`. -/
instance smoothOfRelativeDimension_coordProjectiveSpace (R : Type u) [CommRing R] (m : ℕ) :
  SmoothOfRelativeDimension m (cP R (Fin (m + 1)) ↘ Spec (.of R)) := by
  let eC := projectiveSpaceChartIsoSpec R m; let S := Spec (.of R); let Pm := projectiveSpace R m;
    let ch := projectiveSpaceChartι R m; let P : MorphismProperty Scheme :=
    @SmoothOfRelativeDimension m; let 𝒰 : Pm.OpenCover := Scheme.Cover.mkOfCovers (Fin (m + 1)) (fun
    _ ↦ Spec (.of (MvP (Fin m) R))) (fun j ↦ (eC j).inv ≫ ch j) fun x ↦ (by
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (show x ∈ ⨆ j, projectiveSpaceBasicOpen R m
      j by rw [iSup_projectiveSpaceBasicOpen]; trivial); exact ⟨j, (eC j).hom ⟨x, hj⟩, by
      change ((eC j).hom ≫ (eC j).inv ≫ ch j) ⟨x, hj⟩ = x; rw [Iso.hom_inv_id_assoc]; rfl⟩); have :
    ∀ j, IsAffine (𝒰.X j) := fun _ ↦ inferInstanceAs (IsAffine (Spec _)); rw [← comp_over
    (coordProjectiveSpaceFinIsoProjectiveSpace R m).hom S]; refine comp_of_isOpenImmersion P _ _
    (of_source_openCover (P := P) 𝒰 fun j ↦ ?_); have hcp : 𝒰.f j ≫ (Pm ↘ S) = Spec.map (ofHom (C :
    R →+* MvP (Fin m) R)) := (by change ((eC j).inv ≫ ch j) ≫ _ = _; rw [assoc,
                                   (instIsOverProjectiveSpaceChartι R m j).comp_over]; exact
                                   (instIsOverProjectiveSpaceChartIsoSpecInv R m j).comp_over); have
    hpo := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R (Fin m);
    rw [Nat.card_eq_fintype_card, card_fin] at hpo; rw [hcp]; exact appTop P _ <| (Spec_iff (P :=
    P)).mpr <| RingHom.locally_of rSSi _ ((rSSa m).mpr hpo)

/-- Codimension-`c` projective linear subspace `ℙᵐ_R ↪ ℙᵐ⁺ᶜ_R`. -/
@[expose] def projLinearSubspace (R : Type u) [CommRing R] (m : ℕ) : ∀ c : ℕ, cP R (Fin (m + 1)) ⟶
  cP R (Fin (m + c + 1)) := Nat.rec (𝟙 _) fun c f ↦ f ≫ coordHyperplaneι R (m + c) 0

/-- `projLinearSubspace R m c` is a closed immersion. -/
instance isClosedImmersion_projLinearSubspace (R : Type u) [CommRing R] (m : ℕ) : ∀ c : ℕ,
  IsClosedImmersion (projLinearSubspace R m c) := Nat.rec (inferInstanceAs (IsClosedImmersion (𝟙
  _))) fun c _ ↦ inferInstanceAs (IsClosedImmersion (projLinearSubspace R m c ≫ coordHyperplaneι R
  (m + c) 0))

/-- `projLinearSubspace R m c` commutes over `Spec R`. -/
theorem projLinearSubspace_comp_over (R : Type u) [CommRing R] (m : ℕ) : ∀ c : ℕ, projLinearSubspace
  R m c ≫ (cP R (Fin (m + c + 1)) ↘ Spec (.of R)) = cP R (Fin (m + 1)) ↘ Spec (.of R) := Nat.rec
  (id_comp _) fun _ ih ↦ (assoc _ _ _).trans ((congrArg (_ ≫ ·) (comp_over _ _)).trans ih)

/-- **Ground Witness `(𝔸², 𝔸¹)` over `ℚ̄`**. -/
theorem groundWitness_affineLineInPlane : ∃ z : 𝔸(ULift.{0} (Fin 1); Spec (.of ℚ̄)), Nonempty
  (SmoothPairRectificationRoof (affineSpaceZeroSection 1 𝔸(ULift.{0} (Fin 1); Spec (.of ℚ̄))) 1
  z) := by
  let S := Spec (.of ℚ̄); let A1 := 𝔸(ULift.{0} (Fin 1); S); let A2 := 𝔸(ULift.{0} (Fin 1); A1);
    have h2 : A2 ↘ S = (A2 ↘ A1) ≫ (A1 ↘ S) := (comp_over _ _).symm; have :
    SmoothOfRelativeDimension (1 + 1) (A2 ↘ S) := (by rw [h2]; infer_instance); refine
    ⟨affineSpaceZeroSection 1 S ⟨⊥, ii⟩, exists_smoothPairRectificationRoof (A2 ↘ S) (A1 ↘ S)
    (affineSpaceZeroSection 1 A1) (by rw [h2, ← assoc, affineSpaceZeroSection_over, id_comp]) 1 1 _⟩

/-- **Ground Witness `(ℙⁿ, ℙ^{n-c})` over `ℚ̄`**. -/
theorem groundWitness_projLinearSubspace (m c : ℕ) : ∃ z : cP ℚ̄ (Fin (m + 1)), Nonempty
  (SmoothPairRectificationRoof (projLinearSubspace ℚ̄ m c) c z) := by
  obtain ⟨z⟩ := (nonempty_coordProjectiveSpace_iff ℚ̄ (Fin (m + 1))).mpr ⟨ii, ii⟩; exact ⟨z,
    exists_smoothPairRectificationRoof _ _ _ (projLinearSubspace_comp_over ℚ̄ m c) m c z⟩

/-- Coordinate ring `Ω[x, y] / (xy)` of the nodal crossing. -/
abbrev nodalCrossRing (Ω : Type u) [Field Ω] : Type u := MvP (Fin 2) Ω ⧸ Ideal.span (Set.singleton
  ((X 0 : MvP (Fin 2) Ω) * X 1))
local notation "NCR" => nodalCrossRing
/-- The nodal origin `(0, 0)` on `Spec (Ω[x, y] / (xy))`. -/
@[expose] def nodalCrossOriginAlgHom (Ω : Type u) [Field Ω] : NCR Ω →ₐ[Ω] Ω := Ideal.Quotient.liftₐ
  _ (aeval (0 : Fin 2 → Ω)) fun _ hp ↦ by obtain ⟨_, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp

/-- **Drop-One Sharpness (Nodal Singularity)**: no local smooth-pair rectification at `(0, 0)`. -/
theorem not_exists_nodalCross_etaleRectification (Ω : Type u) [Field Ω] {c : ℕ} (hc : 1 ≤ c) (A B :
  Type u) [CommRing A] [CommRing B] [Algebra Ω A] [Algebra Ω B] [Algebra (NCR Ω) A] [IST Ω (NCR Ω)
  A] [Algebra.FormallyEtale (NCR Ω) A] [Algebra (MvP (Fin 2) Ω) B] [IST Ω (MvP (Fin 2) Ω) B]
  [Algebra.FormallyEtale (MvP (Fin 2) Ω) B] [Algebra (MvP (Fin c) A) B] [IST Ω (MvP (Fin c) A) B]
  [Algebra.FormallyEtale (MvP (Fin c) A) B] (εB : B →ₐ[Ω] Ω) : εB.comp ((toAlgHom Ω (MvP (Fin c) A)
  B).comp ((toAlgHom Ω A (MvP (Fin c) A)).comp (toAlgHom Ω (NCR Ω) A))) ≠ nodalCrossOriginAlgHom
  Ω := by
  intro hεZ; let R₀ := NCR Ω; let P₂ := MvP (Fin 2) Ω; let P := MvP (Fin c) A; let tA := toAlgHom Ω;
    let εP := εB.comp (tA P B); let εA := εP.comp (tA A P); let _ : Algebra P Ω :=
    εP.toRingHom.toAlgebra; let TP := Ω ⊗[P] Ω[P⁄Ω]; let cEq {X Y : Type u} [CommRing X] [CommRing
    Y] [Algebra Ω X] [Algebra Ω Y] [Algebra X Y] [IST Ω X Y] [Algebra.FormallyEtale X Y] [Algebra Y
    Ω] [Algebra X Ω] [IST X Y Ω] : (Ω ⊗[Y] Ω[Y⁄Ω]) ≃ₗ[Ω] (Ω ⊗[X] Ω[X⁄Ω]) :=
    (AlgebraTensorModule.congr (LinearEquiv.refl Ω Ω) (tensorKaehlerEquivOfFormallyEtale Ω X
    Y).symm).trans (AlgebraTensorModule.cancelBaseChange X Y Ω Ω Ω[X⁄Ω]); let eK0 {R : Type u}
    [CommRing R] [Algebra Ω R] [Algebra R Ω] [IST Ω R Ω] (d : Derivation Ω R Ω) : (Ω ⊗[R] Ω[R⁄Ω])
    →ₗ[Ω] Ω := AlgebraTensorModule.lift <| LinearMap.mk₂' Ω R (fun ω m ↦ ω *
    ((linearMapEquivDerivation Ω R).symm d) m) (fun _ _ _ ↦ add_mul ..) (fun _ _ _ ↦ mul_assoc ..)
    (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by rw [map_smul, aSD, aSD, mul_left_comm]); have
    eKD {R : Type u} [CommRing R] [Algebra Ω R] [Algebra R Ω] [IST Ω R Ω] (d : Derivation Ω R Ω) (r
    : R) : eK0 d ((1 : Ω) ⊗ₜ[R] D Ω R r) = d r := (by
    change 1 * ((linearMapEquivDerivation Ω R).symm d) (D Ω R r) = d r; rw [one_mul]; exact congrArg
      (· r) ((linearMapEquivDerivation Ω R).apply_symm_apply d)); have hPd : Module.finrank Ω TP = 2
    ∧ Module.Finite Ω TP := (by
    let _ : Algebra B Ω := εB.toRingHom.toAlgebra; have _ : IST P B Ω := .of_algebraMap_eq fun _ ↦
      rfl; let _ : Algebra P₂ Ω := (εB.comp (tA P₂ B)).toRingHom.toAlgebra; have _ : IST P₂ B Ω :=
      .of_algebraMap_eq fun _ ↦ rfl; let e := (cEq (X := P) (Y := B)).symm.trans (cEq (X := P₂) (Y
      := B)); exact ⟨(by rw [e.finrank_eq, Module.finrank_eq_card_basis ((mvPolynomialBasis Ω (Fin
                           2)).baseChange (R := P₂) (S := Ω)), card_fin]), Module.Finite.equiv
      e.symm⟩); have := hPd.2; let _ : Algebra A Ω := εA.toRingHom.toAlgebra; let _ : Algebra R₀ Ω
    := (nodalCrossOriginAlgHom Ω).toRingHom.toAlgebra; have _ : IST R₀ A Ω := .of_algebraMap_eq fun
    x ↦ (by change nodalCrossOriginAlgHom Ω x = εA (algebraMap R₀ A x); rw [← hεZ]; rfl); let h3 :=
    cEq (X := R₀) (Y := A); let ev : P →ₐ[A] A := aeval (R := A) (fun i ↦ algebraMap Ω A (εP (X
    i))); let o1 : Ω := 1; let aR := algebraMap R₀ A; let DA := D Ω A; let DP0 := D Ω P; have hId {R
    : Type u} [CommRing R] (x : R) : algebraMap R R x = x := rfl; have hC (r : Ω) : algebraMap Ω P r
    = C (algebraMap Ω A r) := (by rw [algebraMap_apply Ω A P r, algebraMap_eq]); have hE (p : P) :
    εA (ev p) = εP p := MvPolynomial.induction_on (motive := fun p ↦ εA (ev p) = εP p) p (fun _ ↦ by
    rw [aeval_C]; rfl) (fun _ _ hp hq ↦ by simp only [map_add, hp, hq]) (fun _ _ hp ↦ by
      rw [map_mul, map_mul, map_mul, hp, aeval_X, εA.commutes, hId]); let ev0 := aeval (R := Ω) (0 :
    Fin 2 → Ω); let nD (j : Fin 2) : Derivation Ω R₀ Ω := let d₀ := ev0.toLinearMap ∘ₗ (pderiv
    j).toLinearMap; ⟨⟨⟨Quotient.lift d₀ fun p q' (h : Submodule.quotientRel _ p q') ↦ (by
    obtain ⟨_, hr⟩ := Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp h); exact
      sub_eq_zero.mp (by rw [← map_sub, hr]; simp [d₀, ev0])), fun a b ↦ Quotient.inductionOn₂' a b
    (map_add d₀)⟩, fun r a ↦ Quotient.inductionOn' a (map_smul d₀ r)⟩, (by
    change d₀ 1 = 0; simp [d₀]), fun a b ↦ Quotient.inductionOn₂' a b fun p r ↦ by
      change d₀ (p * r) = _ • d₀ r + _ • d₀ p; rw [aSD, aSD]; change ev0 (pderiv j (p * r)) = ev0 p
        * ev0 (pderiv j r) + ev0 r * ev0 (pderiv j p); rw [pderiv_mul, map_add, map_mul, map_mul];
        ring⟩; let fDP (j : Fin 2) (p : P) := eK0 (nD j) (h3 (o1 ⊗ₜ[A] DA (ev p))); let DP (j : Fin
    2) : Derivation Ω P Ω := ⟨⟨⟨fDP j, fun _ _ ↦ by simp [fDP, map_add, tmul_add]⟩, fun r p ↦ by
    dsimp only [fDP]; rw [aSD, hC, map_mul, aeval_C, hId, ← aSD, DA.map_smul, tmul_smul, map_smul,
      map_smul]; rfl⟩, (by change fDP j 1 = 0; simp [fDP]), fun p q ↦ by
      change fDP j (p * q) = p • fDP j q + q • fDP j p; dsimp only [fDP]; have hs (x : P) : ev x •
        o1 = εA (ev x) • o1 := (by rw [aSD, smul_eq_mul]; rfl); rw [map_mul, Derivation.leibniz,
        tmul_add, ← smul_tmul, ← smul_tmul, hs p, hs q, ← smul_tmul', ← smul_tmul', map_add,
        map_add, map_smul, map_smul, map_smul, map_smul, hE p, hE q]; rw [aSD, aSD]; rfl⟩; let i0 :
    Fin c := ⟨0, hc⟩; let D₂ : Derivation Ω P Ω := ⟨⟨⟨fun p ↦ εP (pderiv i0 p), fun _ _ ↦ by simp⟩,
    fun r p ↦ by dsimp only; rw [aSD, hC, pderiv_mul, pderiv_C, zero_mul, zero_add, map_mul, ← hC,
                   εP.commutes]; rfl⟩, (by change εP (pderiv i0 1) = 0; simp), fun _ _ ↦ by
                   simp [aSD]; rfl⟩; let xZ (j : Fin 2) : R₀ := Ideal.Quotient.mk _ (X j); let tP
    (p) : TP := o1 ⊗ₜ[P] DP0 p; let v : Fin 3 → TP := ![tP (C (aR (xZ 0))), tP (C (aR (xZ 1))), tP
    (X i0)]; have hDx (j k) : DP j (C (aR (xZ k))) = if j = k then 1 else 0 := (by
    change fDP j (C _) = _; dsimp only [fDP]; let eK := tensorKaehlerEquivOfFormallyEtale Ω R₀ A;
      have hD : eK.symm (DA (aR (xZ k))) = (1 : A) ⊗ₜ[R₀] D Ω R₀ (xZ k) := eK.injective (by
      simp [eK, DA, aR]); rw [aeval_C, hId, show h3 (o1 ⊗ₜ[A] DA (aR (xZ k))) = o1 ⊗ₜ[R₀] D Ω R₀ (xZ
      k) by change AlgebraTensorModule.cancelBaseChange R₀ A Ω Ω Ω[R₀⁄Ω] (o1 ⊗ₜ[A] eK.symm _) = _;
              rw [hD, AlgebraTensorModule.cancelBaseChange_tmul, one_smul], eKD]; change aeval (0 :
      Fin 2 → Ω) (pderiv j (X k)) = _; fin_cases j <;> fin_cases k <;> simp [pderiv_X]); have hD2
    (j) : DP j (X i0) = 0 := (by change fDP j (X i0) = 0; dsimp only [fDP, ev, DA]; rw [aeval_X,
                                   Derivation.map_algebraMap, tmul_zero, map_zero, map_zero]); have
    hli : LinearIndependent Ω v := (fLI).mpr fun g hg ↦ (by
    have he (d) := congrArg (eK0 d) hg; have h0 := he (DP 0); have h1 := he (DP 1); have h2 := he
      D₂; simp [Fin.sum_univ_three, v, tP, DP0, o1, eKD, hDx, hD2, D₂] at h0 h1 h2; intro i;
      fin_cases i <;> simp_all); have hle := hli.fintype_card_le_finrank; rw [card_fin,
    hPd.1] at hle; omega
end PaperLib.AlgebraicGeometry.Cohomology.Etale
