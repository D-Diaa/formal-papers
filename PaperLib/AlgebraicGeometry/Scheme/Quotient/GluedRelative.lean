module

public import PaperLib.AlgebraicGeometry.Scheme.GroupAction.InvariantOpen
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Relative.Basic

import Mathlib.Algebra.DualNumber
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Relative.Fppf

/-!
# Glued and Relative Finite-Group Quotients, Hereditary Opens, and Comparison Isomorphisms

For a scheme $X$ with a finite-group action $\sigma \colon G \to \mathrm{Aut}(X)$ admitting a
$G$-invariant affine open cover, and for a quasi-coherent commutative $\mathcal{O}_S$-algebra
$\mathcal{A}$ over $S$ with finite-group action $\rho \colon G \to \mathrm{Aut}(\mathcal{A})$, this
module proves: (1) equivariant functoriality and congruence for glued and relative quotients; (2)
universal Hom equivalences, orbit fibers, quotient-map topology, and without separatedness,
hereditary invariant affine covers, open immersions, and Cartesian squares $W/G \hookrightarrow
X/G$ for $G$-invariant opens $W \subseteq X$; (3) Affine--Glued and Relative--Glued comparison
isomorphisms, fppf sheaf descent, and étale atlases for free actions; and (4) reflection witnesses
on $X = \mathrm{Spec}\,\mathbb{Q}[T]$ ($T \mapsto -T$) and $W = D(T)$.

## Main declarations

- Functoriality & Hom equivalences: `PaperLib.InvariantQuotient.map`,
  `PaperLib.InvariantQuotient.congr`, `PaperLib.InvariantQuotient.homEquiv`,
  `PaperLib.CategoryTheory.CommMon.invariantSectionsMap`,
  `PaperLib.CategoryTheory.CommMon.invariantSubalgebraPresheafMap`,
  `PaperLib.CategoryTheory.CommMon.invariantQuotientMap`,
  `PaperLib.CategoryTheory.CommMon.invariantQuotientCongr`,
  `PaperLib.CategoryTheory.CommMon.invariantQuotientHomEquiv`.
- Topology & hereditary opens: `PaperLib.InvariantQuotient.projection_eq_iff_exists_apply_eq`,
  `PaperLib.InvariantQuotient.isQuotientMap_projection`,
  `PaperLib.InvariantQuotient.hasInvariantAffineCover_restrictAction`,
  `PaperLib.InvariantQuotient.isOpenImmersion_map_ι`,
  `PaperLib.InvariantQuotient.isPullback_map_ι`.
- Comparisons, fppf descent & étale atlases: `PaperLib.InvariantQuotient.quotientIsoAffine`,
  `PaperLib.InvariantQuotient.quotientSpecActionIso`,
  `PaperLib.CategoryTheory.CommMon.relativeSpecAutAction`,
  `PaperLib.CategoryTheory.CommMon.relativeQuotientIsoGlued`,
  `PaperLib.InvariantQuotient.existsUnique_fppfYoneda_comp_eq`,
  `PaperLib.CategoryTheory.CommMon.existsUnique_invariantQuotient_fppfYoneda_comp_eq`,
  `PaperLib.InvariantQuotient.etaleAtlas_yoneda_projection_of_free`,
  `PaperLib.CategoryTheory.CommMon.etaleAtlas_yoneda_relativeSpecπ_of_free`.
- Reflection witnesses: `PaperLib.InvariantQuotient.nontrivial_basicOpenXPolynomialRat`,
  `PaperLib.InvariantQuotient.not_surjective_map_ι_basicOpenXPolynomialRat`,
  `PaperLib.InvariantQuotient.not_etale_projection_reflectionRat`,
  `PaperLib.InvariantQuotient.etale_projection_basicOpenXPolynomialRat`,
  `PaperLib.InvariantQuotient.isFinite_projection_basicOpenXPolynomialRat`,
  `PaperLib.InvariantQuotient.etaleAtlas_yoneda_projection_basicOpenXPolynomialRat`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace PaperLib.InvariantQuotient

open TauCeti.InvariantQuotient
open PaperLib.AlgebraicGeometry.Scheme.Opens.IsInvariant
  (restrictAction restrictAction_asIso_hom_ι ι_apply_restrictAction)
open PaperLib.AlgebraicGeometry
  (exists_invariantAffineOpen_mem etale_projection_of_forall_inertia_eq_bot
    reflectionRatMulSemiringAction reflectionRatMulSemiringAction_smul_def
    originPrimePolynomialRat originPrimePolynomialRat_def
    basicOpenXPolynomialRat basicOpenXPolynomialRat_def
    isInvariant_basicOpenXPolynomialRat inertia_restrictAction_basicOpenXRat_eq_bot)

universe u v

/-! ### Equivariant functoriality and congruence for glued quotients -/

section Helpers
variable {G : Type v} [Group G]

private lemma inv_intertwines {X₁ X₂ : Scheme.{u}} {σ₁ : G →* Aut X₁} {σ₂ : G →* Aut X₂}
    (e : X₁ ≅ X₂) (he : ∀ g : G, (σ₁ g).asIso.hom ≫ e.hom = e.hom ≫ (σ₂ g).asIso.hom) (g : G) :
    (σ₂ g).asIso.hom ≫ e.inv = e.inv ≫ (σ₁ g).asIso.hom := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, he g]

private lemma specComap_isoSpec_inv {X : Scheme.{u}} [IsAffine X] (σ : G →* Aut X) (g : G) :
    let _ := Scheme.sectionsMulSemiringAction σ (.top σ)
    TauCeti.AffineInvariantQuotient.specComap Γ(X, ⊤) G g ≫ X.isoSpec.inv =
      X.isoSpec.inv ≫ (σ g⁻¹).asIso.hom := by
  let _ := Scheme.sectionsMulSemiringAction σ (.top σ)
  have h := specComap_fromSpec (isAffineOpen_top X) (.top σ) g; rwa [IsAffineOpen.fromSpec_top] at h

private lemma isoSpec_hom_projection_invariant {X : Scheme.{u}} [IsAffine X]
    (σ : G →* Aut X) (g : G) :
    let _ := Scheme.sectionsMulSemiringAction σ (.top σ)
    (σ g).asIso.hom ≫ X.isoSpec.hom ≫ TauCeti.AffineInvariantQuotient.projection Γ(X, ⊤) G =
      X.isoSpec.hom ≫ TauCeti.AffineInvariantQuotient.projection Γ(X, ⊤) G := by
  let _ := Scheme.sectionsMulSemiringAction σ (.top σ)
  rw [← cancel_epi X.isoSpec.inv]; have h := specComap_isoSpec_inv σ g⁻¹; rw [inv_inv] at h
  rw [← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id_assoc,
    TauCeti.AffineInvariantQuotient.specComap_projection]

end Helpers
section Functoriality
variable {G : Type v} [Group G] [Finite G] {X₁ X₂ X₃ : Scheme.{u}}
  {σ₁ : G →* Aut X₁} {σ₂ : G →* Aut X₂} {σ₃ : G →* Aut X₃}

/-- An equivariant morphism `f : X₁ ⟶ X₂` descends to `quotient σ₁ ⟶ quotient σ₂`. -/
noncomputable def map (σ₁ : G →* Aut X₁) (hσ₂ : HasInvariantAffineCover σ₂) (f : X₁ ⟶ X₂)
    (hf : ∀ g : G, (σ₁ g).asIso.hom ≫ f = f ≫ (σ₂ g).asIso.hom) : quotient σ₁ ⟶ quotient σ₂ :=
  desc σ₁ (f ≫ projection σ₂ hσ₂) fun g ↦ by
    rw [← Category.assoc, hf g, Category.assoc, asIso_hom_projection]

/-- Unfolding lemma for `PaperLib.InvariantQuotient.map`. -/
theorem map_def (σ₁ : G →* Aut X₁) (hσ₂ : HasInvariantAffineCover σ₂) (f : X₁ ⟶ X₂)
    (hf : ∀ g : G, (σ₁ g).asIso.hom ≫ f = f ≫ (σ₂ g).asIso.hom) :
    map σ₁ hσ₂ f hf = desc σ₁ (f ≫ projection σ₂ hσ₂) (fun g ↦ by
      rw [← Category.assoc, hf g, Category.assoc, asIso_hom_projection]) := (rfl)

/-- Naturality of glued quotient projections with respect to `map`. -/
@[reassoc (attr := simp)]
theorem projection_map (hσ₁ : HasInvariantAffineCover σ₁) (hσ₂ : HasInvariantAffineCover σ₂)
    (f : X₁ ⟶ X₂) (hf : ∀ g : G, (σ₁ g).asIso.hom ≫ f = f ≫ (σ₂ g).asIso.hom) :
    projection σ₁ hσ₁ ≫ map σ₁ hσ₂ f hf = f ≫ projection σ₂ hσ₂ := projection_desc hσ₁ _ _

/-- `map` of the identity morphism is the identity on `quotient σ₁`. -/
@[simp] theorem map_id (hσ₁ : HasInvariantAffineCover σ₁)
    (hid : ∀ g : G, (σ₁ g).asIso.hom ≫ 𝟙 X₁ = 𝟙 X₁ ≫ (σ₁ g).asIso.hom :=
      fun g ↦ by rw [Category.comp_id, Category.id_comp]) :
    map σ₁ hσ₁ (𝟙 X₁) hid = 𝟙 (quotient σ₁) := by
  apply hom_ext hσ₁; rw [projection_map hσ₁ hσ₁, Category.id_comp, Category.comp_id]

/-- Composition of `G`-equivariant morphisms induces composition on glued quotients. -/
theorem map_comp (hσ₁ : HasInvariantAffineCover σ₁) (hσ₂ : HasInvariantAffineCover σ₂)
    (hσ₃ : HasInvariantAffineCover σ₃) (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃)
    (hf₁ : ∀ g : G, (σ₁ g).asIso.hom ≫ f₁ = f₁ ≫ (σ₂ g).asIso.hom)
    (hf₂ : ∀ g : G, (σ₂ g).asIso.hom ≫ f₂ = f₂ ≫ (σ₃ g).asIso.hom)
    (hf₁₂ : ∀ g : G, (σ₁ g).asIso.hom ≫ (f₁ ≫ f₂) = (f₁ ≫ f₂) ≫ (σ₃ g).asIso.hom :=
      fun g ↦ by rw [← Category.assoc, hf₁ g, Category.assoc, hf₂ g, Category.assoc]) :
    map σ₁ hσ₃ (f₁ ≫ f₂) hf₁₂ = map σ₁ hσ₂ f₁ hf₁ ≫ map σ₂ hσ₃ f₂ hf₂ :=
  hom_ext hσ₁ <| by rw [projection_map hσ₁ hσ₃, projection_map_assoc hσ₁ hσ₂,
    projection_map hσ₂ hσ₃, Category.assoc]

/-- A `G`-equivariant scheme isomorphism `e : X₁ ≅ X₂` induces `quotient σ₁ ≅ quotient σ₂`. -/
noncomputable def congr (hσ₁ : HasInvariantAffineCover σ₁) (hσ₂ : HasInvariantAffineCover σ₂)
    (e : X₁ ≅ X₂) (he : ∀ g : G, (σ₁ g).asIso.hom ≫ e.hom = e.hom ≫ (σ₂ g).asIso.hom) :
    quotient σ₁ ≅ quotient σ₂ where
  hom := map σ₁ hσ₂ e.hom he
  inv := map σ₂ hσ₁ e.inv (inv_intertwines e he)
  hom_inv_id := by rw [← map_comp hσ₁ hσ₂ hσ₁ e.hom e.inv he (inv_intertwines e he)]; simp
  inv_hom_id := by rw [← map_comp hσ₂ hσ₁ hσ₂ e.inv e.hom (inv_intertwines e he) he]; simp

/-- Forward morphism of `congr hσ₁ hσ₂ e he` is `map σ₁ hσ₂ e.hom he`. -/
theorem congr_hom (hσ₁ : HasInvariantAffineCover σ₁) (hσ₂ : HasInvariantAffineCover σ₂)
    (e : X₁ ≅ X₂) (he : ∀ g : G, (σ₁ g).asIso.hom ≫ e.hom = e.hom ≫ (σ₂ g).asIso.hom) :
    (congr hσ₁ hσ₂ e he).hom = map σ₁ hσ₂ e.hom he := (rfl)

/-- Inverse morphism of `congr hσ₁ hσ₂ e he` is `map` of `e.inv`. -/
theorem congr_inv (hσ₁ : HasInvariantAffineCover σ₁) (hσ₂ : HasInvariantAffineCover σ₂)
    (e : X₁ ≅ X₂) (he : ∀ g : G, (σ₁ g).asIso.hom ≫ e.hom = e.hom ≫ (σ₂ g).asIso.hom) :
    (congr hσ₁ hσ₂ e he).inv = map σ₂ hσ₁ e.inv
      (fun g ↦ by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, he g]) := (rfl)

/-- Naturality of glued quotient projections with respect to `(congr hσ₁ hσ₂ e he).hom`. -/
@[reassoc (attr := simp)]
theorem projection_congr_hom (hσ₁ : HasInvariantAffineCover σ₁) (hσ₂ : HasInvariantAffineCover σ₂)
    (e : X₁ ≅ X₂) (he : ∀ g : G, (σ₁ g).asIso.hom ≫ e.hom = e.hom ≫ (σ₂ g).asIso.hom) :
    projection σ₁ hσ₁ ≫ (congr hσ₁ hσ₂ e he).hom = e.hom ≫ projection σ₂ hσ₂ :=
  projection_map hσ₁ hσ₂ e.hom he

/-- Naturality of glued quotient projections with respect to `(congr hσ₁ hσ₂ e he).inv`. -/
@[reassoc (attr := simp)]
theorem projection_congr_inv (hσ₁ : HasInvariantAffineCover σ₁) (hσ₂ : HasInvariantAffineCover σ₂)
    (e : X₁ ≅ X₂) (he : ∀ g : G, (σ₁ g).asIso.hom ≫ e.hom = e.hom ≫ (σ₂ g).asIso.hom) :
    projection σ₂ hσ₂ ≫ (congr hσ₁ hσ₂ e he).inv = e.inv ≫ projection σ₁ hσ₁ :=
  projection_map hσ₂ hσ₁ e.inv (inv_intertwines e he)

/-- `congr` of `Iso.refl X₁` is `Iso.refl (quotient σ₁)`. -/
@[simp] theorem congr_refl (hσ₁ : HasInvariantAffineCover σ₁)
    (hrefl : ∀ g : G, (σ₁ g).asIso.hom ≫ (Iso.refl X₁).hom = (Iso.refl X₁).hom ≫ (σ₁ g).asIso.hom :=
      fun g ↦ by rw [Iso.refl_hom, Category.comp_id, Category.id_comp]) :
    congr hσ₁ hσ₁ (Iso.refl X₁) hrefl = Iso.refl (quotient σ₁) := Iso.ext (map_id hσ₁ hrefl)

/-- Inverting `congr hσ₁ hσ₂ e he` equals `congr` of `e.symm`. -/
@[simp] theorem congr_symm (hσ₁ : HasInvariantAffineCover σ₁) (hσ₂ : HasInvariantAffineCover σ₂)
    (e : X₁ ≅ X₂) (he : ∀ g : G, (σ₁ g).asIso.hom ≫ e.hom = e.hom ≫ (σ₂ g).asIso.hom)
    (hesymm : ∀ g : G, (σ₂ g).asIso.hom ≫ e.symm.hom = e.symm.hom ≫ (σ₁ g).asIso.hom :=
      fun g ↦ by rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, he g]) :
    congr hσ₂ hσ₁ e.symm hesymm = (congr hσ₁ hσ₂ e he).symm :=
  Iso.ext <| hom_ext hσ₂ <| by
    rw [projection_congr_hom, Iso.symm_hom, Iso.symm_hom, projection_congr_inv]

/-- Congruence along `e₁ ≪≫ e₂` is the composite of congruences. -/
theorem congr_trans (hσ₁ : HasInvariantAffineCover σ₁) (hσ₂ : HasInvariantAffineCover σ₂)
    (hσ₃ : HasInvariantAffineCover σ₃) (e₁ : X₁ ≅ X₂) (e₂ : X₂ ≅ X₃)
    (he₁ : ∀ g : G, (σ₁ g).asIso.hom ≫ e₁.hom = e₁.hom ≫ (σ₂ g).asIso.hom)
    (he₂ : ∀ g : G, (σ₂ g).asIso.hom ≫ e₂.hom = e₂.hom ≫ (σ₃ g).asIso.hom)
    (he₁₂ : ∀ g : G, (σ₁ g).asIso.hom ≫ (e₁ ≪≫ e₂).hom = (e₁ ≪≫ e₂).hom ≫ (σ₃ g).asIso.hom :=
      fun g ↦ by rw [Iso.trans_hom, ← Category.assoc, he₁ g, Category.assoc, he₂ g,
        Category.assoc]) :
    congr hσ₁ hσ₃ (e₁ ≪≫ e₂) he₁₂ = congr hσ₁ hσ₂ e₁ he₁ ≪≫ congr hσ₂ hσ₃ e₂ he₂ :=
  Iso.ext (map_comp hσ₁ hσ₂ hσ₃ e₁.hom e₂.hom he₁ he₂ he₁₂)

end Functoriality

/-! ### Universal equivalence, orbit fibers, quotient topology, and hereditary opens -/

section TopologyAndOpens
variable {X : Scheme.{u}} {G : Type v} [Group G] [Finite G] {σ : G →* Aut X}

/-- **Universal morphism equivalence of the glued finite-group quotient.** -/
noncomputable def homEquiv (hσ : HasInvariantAffineCover σ) {Z : Scheme.{u}} :
    (quotient σ ⟶ Z) ≃ {f : X ⟶ Z // ∀ g : G, (σ g).asIso.hom ≫ f = f} :=
  ⟨fun h ↦ ⟨projection σ hσ ≫ h, fun g ↦ by rw [asIso_hom_projection_assoc]⟩,
    fun f ↦ desc σ f.1 f.2, fun h ↦ desc_projection_comp hσ h,
    fun f ↦ Subtype.ext (projection_desc hσ f.1 f.2)⟩

/-- Unfolding lemma for `PaperLib.InvariantQuotient.homEquiv`. -/
theorem homEquiv_def (hσ : HasInvariantAffineCover σ) {Z : Scheme.{u}} :
    (homEquiv hσ : (quotient σ ⟶ Z) ≃ _) =
      ⟨fun h ↦ ⟨projection σ hσ ≫ h, fun g ↦ by rw [asIso_hom_projection_assoc]⟩,
        fun f ↦ desc σ f.1 f.2, fun h ↦ desc_projection_comp hσ h,
        fun f ↦ Subtype.ext (projection_desc hσ f.1 f.2)⟩ := (rfl)

/-- Underlying morphism of `homEquiv hσ h` is `projection σ hσ ≫ h`. -/
@[simp, grind =] theorem homEquiv_apply_coe (hσ : HasInvariantAffineCover σ) {Z : Scheme.{u}}
    (h : quotient σ ⟶ Z) : (homEquiv hσ h : X ⟶ Z) = projection σ hσ ≫ h := (rfl)

/-- Inverse of `homEquiv hσ` is given by `desc σ`. -/
@[simp, grind =] theorem homEquiv_symm_apply (hσ : HasInvariantAffineCover σ) {Z : Scheme.{u}}
    (f : {f : X ⟶ Z // ∀ g : G, (σ g).asIso.hom ≫ f = f}) :
    (homEquiv hσ).symm f = desc σ f.1 f.2 := (rfl)

/-- **Topological fibers of the glued quotient projection are `G`-orbits.** -/
theorem projection_eq_iff_exists_apply_eq (hσ : HasInvariantAffineCover σ) (x y : X) :
    projection σ hσ x = projection σ hσ y ↔ ∃ g : G, y = (σ g).asIso.hom x := by
  refine ⟨fun hxy ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · obtain ⟨U, hxU⟩ := exists_invariantAffineOpen_mem hσ x
    let _ := Scheme.sectionsMulSemiringAction σ U.2.2
    obtain ⟨p, rfl⟩ := U.2.1.range_fromSpec.ge hxU; have hpb := isPullback_projection_fromSpec hσ U
    obtain ⟨z, hzp, hzy⟩ := Scheme.Pullback.exists_preimage_pullback
      (TauCeti.AffineInvariantQuotient.projection Γ(X, U.1) G p) y
      (congr($(fromSpec_projection hσ U) p).symm.trans hxy)
    let q := hpb.isoPullback.inv z
    have hqy : U.2.1.fromSpec q = y := by rw [← Scheme.Hom.comp_apply, hpb.isoPullback_inv_snd, hzy]
    have hpq : TauCeti.AffineInvariantQuotient.projection Γ(X, U.1) G p =
        TauCeti.AffineInvariantQuotient.projection Γ(X, U.1) G q := by
      rw [← hzp, ← Scheme.Hom.comp_apply, hpb.isoPullback_inv_fst]
    rw [← hqy]; exact (affineProjection_eq_iff_exists_fromSpec_eq U p q).mp hpq
  · rw [hg, ← Scheme.Hom.comp_apply, asIso_hom_projection]

/-- **The glued quotient projection is a topological quotient map.** -/
theorem isQuotientMap_projection (hσ : HasInvariantAffineCover σ) :
    Topology.IsQuotientMap (projection σ hσ) := by
  rw [Topology.isQuotientMap_iff]
  refine ⟨.of_isOpen_preimage_iff_isOpen fun s ↦
    ⟨fun hs ↦ isOpen_iff_forall_mem_open.mpr fun z hz ↦ ?_,
      fun hs ↦ hs.preimage (projection σ hσ).continuous⟩, (projection σ hσ).surjective⟩
  obtain ⟨x, rfl⟩ := (projection σ hσ).surjective z
  obtain ⟨U, hxU⟩ := exists_invariantAffineOpen_mem hσ x
  obtain ⟨p₀, rfl⟩ := U.2.1.range_fromSpec.ge hxU
  let _ := Scheme.sectionsMulSemiringAction σ U.2.2
  have hz' : chartι σ U (TauCeti.AffineInvariantQuotient.projection Γ(X, U.1) G p₀) ∈ s := by
    rwa [← Scheme.Hom.comp_apply, ← fromSpec_projection hσ U, Scheme.Hom.comp_apply]
  have hcomp : chartι σ U ∘ TauCeti.AffineInvariantQuotient.projection Γ(X, U.1) G =
      projection σ hσ ∘ U.2.1.fromSpec := funext fun p ↦ congr($(fromSpec_projection hσ U) p).symm
  have hopen : IsOpen ((chartι σ U) ⁻¹' s) := by
    rw [← (TauCeti.AffineInvariantQuotient.isQuotientMap_projection Γ(X, U.1) G).isOpen_preimage,
      ← Set.preimage_comp, hcomp, Set.preimage_comp]
    exact hs.preimage U.2.1.fromSpec.continuous
  exact ⟨chartι σ U '' (chartι σ U ⁻¹' s), Set.image_preimage_subset _ _,
    (chartι σ U).isOpenEmbedding.isOpenMap _ hopen,
    ⟨TauCeti.AffineInvariantQuotient.projection Γ(X, U.1) G p₀, hz',
      congr($(fromSpec_projection hσ U) p₀).symm⟩⟩

/-- **Hereditary invariant affine covers** on `G`-invariant opens (without separatedness). -/
theorem hasInvariantAffineCover_restrictAction (hσ : HasInvariantAffineCover σ)
    {W : X.Opens} (hW : W.IsInvariant σ) : HasInvariantAffineCover (restrictAction hW) := by
  have hpre_set : projection σ hσ ⁻¹' (projection σ hσ '' (W : Set X)) = (W : Set X) := by
    ext x; refine ⟨fun ⟨y, hyW, hyx⟩ ↦ ?_, fun hxW ↦ ⟨x, hxW, rfl⟩⟩
    obtain ⟨g, rfl⟩ := (projection_eq_iff_exists_apply_eq hσ y x).mp hyx
    exact (hW.apply_mem_iff g).mpr hyW
  have hOpen : IsOpen (projection σ hσ '' (W : Set X)) := by
    rw [← (isQuotientMap_projection hσ).isOpen_preimage, hpre_set]; exact W.isOpen
  let Q : (quotient σ).Opens := ⟨projection σ hσ '' (W : Set X), hOpen⟩
  have hpre : projection σ hσ ⁻¹ᵁ Q = W := SetLike.ext' hpre_set
  let πW : W.toScheme ⟶ Q.toScheme := (projection σ hσ).resLE Q W hpre.ge
  have hpb : IsPullback πW W.ι Q.ι (projection σ hσ) :=
    (projection σ hσ).isPullback_resLE_of_eq Q hpre.symm
  have : IsAffineHom πW := MorphismProperty.of_isPullback hpb.flip inferInstance
  refine hasInvariantAffineCover_of_isAffineHom πW fun g ↦ ?_
  rw [← cancel_mono Q.ι, Category.assoc, hpb.w, ← Category.assoc,
    restrictAction_asIso_hom_ι hW, Category.assoc, asIso_hom_projection]

/-- For a `G`-invariant open `W` of `X`, the induced morphism `W/G ⟶ X/G` is injective on points. -/
theorem map_ι_injective (hσ : HasInvariantAffineCover σ) {W : X.Opens} (hW : W.IsInvariant σ) :
    Function.Injective (map (restrictAction hW) hσ W.ι (restrictAction_asIso_hom_ι hW)) := by
  have hσW := hasInvariantAffineCover_restrictAction hσ hW; intro z₁ z₂ hz
  obtain ⟨w₁, rfl⟩ := (projection (restrictAction hW) hσW).surjective z₁
  obtain ⟨w₂, rfl⟩ := (projection (restrictAction hW) hσW).surjective z₂
  have heq : projection σ hσ (W.ι w₁) = projection σ hσ (W.ι w₂) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
      ← projection_map hσW hσ W.ι (restrictAction_asIso_hom_ι hW),
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz]
  obtain ⟨g, hg⟩ := (projection_eq_iff_exists_apply_eq hσ (W.ι w₁) (W.ι w₂)).mp heq
  refine (projection_eq_iff_exists_apply_eq hσW w₁ w₂).mpr ⟨g, ?_⟩
  apply W.ι.isOpenEmbedding.injective; rw [ι_apply_restrictAction hW, hg]

/-- The set-theoretic image of `W/G ⟶ X/G` equals `(projection σ hσ) '' W` in `X/G`. -/
theorem range_map_ι (hσ : HasInvariantAffineCover σ) {W : X.Opens} (hW : W.IsInvariant σ) :
    Set.range (map (restrictAction hW) hσ W.ι (restrictAction_asIso_hom_ι hW)) =
      projection σ hσ '' (W : Set X) := by
  have hσW := hasInvariantAffineCover_restrictAction hσ hW
  ext z; refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨x, hxW, hxz⟩ ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := (projection (restrictAction hW) hσW).surjective y
    refine ⟨W.ι w, w.2, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← projection_map hσW hσ W.ι (restrictAction_asIso_hom_ι hW),
      Scheme.Hom.comp_apply, hy]
  · obtain ⟨w, rfl⟩ : x ∈ Set.range W.ι := by rwa [Scheme.Opens.range_ι]
    refine ⟨projection (restrictAction hW) hσW w, ?_⟩
    rw [← Scheme.Hom.comp_apply, projection_map hσW hσ W.ι (restrictAction_asIso_hom_ι hW),
      Scheme.Hom.comp_apply, hxz]

/-- **Quotients commute with `G`-invariant opens**: `W/G ⟶ X/G` is an open immersion. -/
theorem isOpenImmersion_map_ι (hσ : HasInvariantAffineCover σ) {W : X.Opens}
    (hW : W.IsInvariant σ) :
    IsOpenImmersion (map (restrictAction hW) hσ W.ι (restrictAction_asIso_hom_ι hW)) := by
  refine IsOpenImmersion.of_forall_source_exists _ (map_ι_injective hσ hW) fun y ↦ ?_
  have hσW := hasInvariantAffineCover_restrictAction hσ hW
  obtain ⟨w, rfl⟩ := (projection (restrictAction hW) hσW).surjective y
  obtain ⟨U, hwU⟩ := exists_invariantAffineOpen_mem hσ (W.ι w)
  let _ := Scheme.sectionsMulSemiringAction σ U.2.2
  obtain ⟨r, hwr, hrW⟩ := exists_basicOpen_le U hW hwU w.2
  have hle : X.basicOpen (r : Γ(X, U.1)) ≤ W.ι.opensRange := by rwa [Scheme.Opens.opensRange_ι]
  let VW : InvariantAffineOpens (restrictAction hW) :=
    ⟨W.ι ⁻¹ᵁ X.basicOpen (r : Γ(X, U.1)), (U.2.1.basicOpen _).preimage_of_isOpenImmersion W.ι hle,
      Scheme.Opens.isInvariant_iff.mpr fun g ↦ by
        rw [← Scheme.Hom.comp_preimage, restrictAction_asIso_hom_ι hW, Scheme.Hom.comp_preimage,
          (U.2.2.basicOpen _ r.2).preimage_eq g]⟩
  let VX : InvariantAffineOpens σ := U.basicOpen r
  let AW : Type u := Γ(W.toScheme, VW.1); let AX : Type u := Γ(X, VX.1)
  let _ : MulSemiringAction G AW := Scheme.sectionsMulSemiringAction (restrictAction hW) VW.2.2
  let _ : MulSemiringAction G AX := Scheme.sectionsMulSemiringAction σ VX.2.2
  have hrange : Set.range (VW.2.1.fromSpec ≫ W.ι) = Set.range VX.2.1.fromSpec := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, VW.2.1.range_fromSpec,
      VX.2.1.range_fromSpec, InvariantAffineOpens.coe_basicOpen]
    change W.ι '' (W.ι ⁻¹' (X.basicOpen (r : Γ(X, U.1)) : Set X)) = X.basicOpen (r : Γ(X, U.1))
    rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
    exact Set.inter_eq_self_of_subset_left hrW
  let e := IsOpenImmersion.isoOfRangeEq (VW.2.1.fromSpec ≫ W.ι) VX.2.1.fromSpec hrange
  have he_fac : e.hom ≫ VX.2.1.fromSpec = VW.2.1.fromSpec ≫ W.ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange
  have he_equiv (g : G) : TauCeti.AffineInvariantQuotient.specComap AW G g ≫ e.hom =
      e.hom ≫ TauCeti.AffineInvariantQuotient.specComap AX G g := by
    rw [← cancel_mono VX.2.1.fromSpec, Category.assoc, Category.assoc, he_fac,
      ← Category.assoc, specComap_fromSpec VW.2.1 VW.2.2 g, Category.assoc,
      restrictAction_asIso_hom_ι hW, ← Category.assoc, ← he_fac, Category.assoc,
      specComap_fromSpec VX.2.1 VX.2.2 g]
  let h₁ : TauCeti.AffineInvariantQuotient.quotient AW G ⟶
      TauCeti.AffineInvariantQuotient.quotient AX G :=
    TauCeti.AffineInvariantQuotient.descOfFinite
      (e.hom ≫ TauCeti.AffineInvariantQuotient.projection AX G)
      fun g ↦ by rw [← Category.assoc, he_equiv g, Category.assoc,
        TauCeti.AffineInvariantQuotient.specComap_projection]
  let h₂ : TauCeti.AffineInvariantQuotient.quotient AX G ⟶
      TauCeti.AffineInvariantQuotient.quotient AW G :=
    TauCeti.AffineInvariantQuotient.descOfFinite
      (e.inv ≫ TauCeti.AffineInvariantQuotient.projection AW G)
      fun g ↦ by
        have hi : TauCeti.AffineInvariantQuotient.specComap AX G g ≫ e.inv = e.inv ≫
            TauCeti.AffineInvariantQuotient.specComap AW G g := by
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, he_equiv g]
        rw [← Category.assoc, hi, Category.assoc,
          TauCeti.AffineInvariantQuotient.specComap_projection]
  have : IsIso h₁ := ⟨⟨h₂, TauCeti.AffineInvariantQuotient.hom_ext_of_finite <| by
      rw [← Category.assoc, TauCeti.AffineInvariantQuotient.projection_descOfFinite, Category.assoc,
        TauCeti.AffineInvariantQuotient.projection_descOfFinite, Iso.hom_inv_id_assoc,
          Category.comp_id],
    TauCeti.AffineInvariantQuotient.hom_ext_of_finite <| by
      rw [← Category.assoc, TauCeti.AffineInvariantQuotient.projection_descOfFinite, Category.assoc,
        TauCeti.AffineInvariantQuotient.projection_descOfFinite, Iso.inv_hom_id_assoc,
          Category.comp_id]⟩⟩
  have hcomm : chartι (restrictAction hW) VW ≫
      map (restrictAction hW) hσ W.ι (restrictAction_asIso_hom_ι hW) = h₁ ≫ chartι σ VX :=
    TauCeti.AffineInvariantQuotient.hom_ext_of_finite (A := AW) (G := G) <| by
      rw [← Category.assoc, ← fromSpec_projection hσW VW, Category.assoc, projection_map hσW hσ,
        ← Category.assoc, ← he_fac, Category.assoc, fromSpec_projection hσ VX]
      change (e.hom ≫ TauCeti.AffineInvariantQuotient.projection AX G) ≫ chartι σ VX = _
      rw [← Category.assoc, TauCeti.AffineInvariantQuotient.projection_descOfFinite]
  obtain ⟨p, hp⟩ : w ∈ Set.range VW.2.1.fromSpec := VW.2.1.range_fromSpec.ge hwr
  refine ⟨(chartDiagram (restrictAction hW)).obj VW, chartι (restrictAction hW) VW, inferInstance,
    ⟨TauCeti.AffineInvariantQuotient.projection AW G p,
      congr($(fromSpec_projection hσW VW) p).symm.trans
      (congrArg (projection (restrictAction hW) hσW) hp)⟩, hcomm ▸ inferInstance⟩

/-- **Cartesian square of an invariant open subscheme quotient.** -/
theorem isPullback_map_ι (hσ : HasInvariantAffineCover σ) {W : X.Opens} (hW : W.IsInvariant σ) :
    IsPullback (projection (restrictAction hW) (hasInvariantAffineCover_restrictAction hσ hW)) W.ι
      (map (restrictAction hW) hσ W.ι (restrictAction_asIso_hom_ι hW)) (projection σ hσ) := by
  have hσW := hasInvariantAffineCover_restrictAction hσ hW
  have := isOpenImmersion_map_ι hσ hW
  refine IsOpenImmersion.isPullback _ _ _ _
    (projection_map hσW hσ W.ι (restrictAction_asIso_hom_ι hW)).symm ?_
  ext x; rw [Scheme.Opens.opensRange_ι]
  change projection σ hσ x ∈ Set.range (map (restrictAction hW) hσ W.ι _) ↔ x ∈ W
  rw [range_map_ι hσ hW]; refine ⟨fun ⟨y, hyW, hyx⟩ ↦ ?_, fun hxW ↦ ⟨x, hxW, rfl⟩⟩
  obtain ⟨g, rfl⟩ := (projection_eq_iff_exists_apply_eq hσ y x).mp hyx
  exact (hW.apply_mem_iff g).mpr hyW

end TopologyAndOpens

/-! ### Affine--Glued comparison, fppf sheaf descent, and étale atlases -/

section AffineComparison
variable {G : Type v} [Group G] [Finite G]

/-- **Affine--Glued comparison isomorphism** for an affine scheme `X` with action `σ`. -/
noncomputable def quotientIsoAffine {X : Scheme.{u}} [IsAffine X] (σ : G →* Aut X) :
    let _ := Scheme.sectionsMulSemiringAction σ (.top σ)
    quotient σ ≅ TauCeti.AffineInvariantQuotient.quotient Γ(X, ⊤) G :=
  let _ := Scheme.sectionsMulSemiringAction σ (.top σ)
  { hom := desc σ (X.isoSpec.hom ≫ TauCeti.AffineInvariantQuotient.projection Γ(X, ⊤) G)
      (isoSpec_hom_projection_invariant σ)
    inv := TauCeti.AffineInvariantQuotient.descOfFinite
      (X.isoSpec.inv ≫ projection σ hasInvariantAffineCover_of_isAffine) (fun g ↦ by
        rw [← Category.assoc, specComap_isoSpec_inv σ g, Category.assoc, asIso_hom_projection])
    hom_inv_id := hom_ext hasInvariantAffineCover_of_isAffine <| by
      rw [← Category.assoc, projection_desc, Category.assoc,
        TauCeti.AffineInvariantQuotient.projection_descOfFinite, Iso.hom_inv_id_assoc,
          Category.comp_id]
    inv_hom_id := TauCeti.AffineInvariantQuotient.hom_ext_of_finite <| by
      rw [← Category.assoc, TauCeti.AffineInvariantQuotient.projection_descOfFinite, Category.assoc,
        projection_desc, Iso.inv_hom_id_assoc, Category.comp_id] }

/-- Compatibility of `(quotientIsoAffine σ).hom` with quotient projections. -/
@[reassoc (attr := simp)]
theorem projection_quotientIsoAffine_hom {X : Scheme.{u}} [IsAffine X] (σ : G →* Aut X)
    (hσ : HasInvariantAffineCover σ := hasInvariantAffineCover_of_isAffine) :
    let _ := Scheme.sectionsMulSemiringAction σ (.top σ)
    projection σ hσ ≫ (quotientIsoAffine σ).hom =
      X.isoSpec.hom ≫ TauCeti.AffineInvariantQuotient.projection Γ(X, ⊤) G := projection_desc hσ _ _

/-- Compatibility of `(quotientIsoAffine σ).inv` with quotient projections. -/
@[reassoc (attr := simp)]
theorem projection_quotientIsoAffine_inv {X : Scheme.{u}} [IsAffine X] (σ : G →* Aut X) :
    let _ := Scheme.sectionsMulSemiringAction σ (.top σ)
    TauCeti.AffineInvariantQuotient.projection Γ(X, ⊤) G ≫ (quotientIsoAffine σ).inv =
      X.isoSpec.inv ≫ projection σ hasInvariantAffineCover_of_isAffine :=
  let _ := Scheme.sectionsMulSemiringAction σ (.top σ)
  TauCeti.AffineInvariantQuotient.projection_descOfFinite _ _

end AffineComparison
section SpecActionComparison
/-- **Specialization of the Affine--Glued comparison to `Spec A`.** -/
noncomputable def quotientSpecActionIso (A : Type u) (G : Type v) [CommRing A] [Group G] [Finite G]
    [MulSemiringAction G A] :
    quotient (TauCeti.AffineInvariantQuotient.specAction A G) ≅
      TauCeti.AffineInvariantQuotient.quotient A G where
  hom := desc (TauCeti.AffineInvariantQuotient.specAction A G)
    (TauCeti.AffineInvariantQuotient.projection A G)
    (fun g ↦ by rw [TauCeti.AffineInvariantQuotient.specAction_asIso_hom,
      TauCeti.AffineInvariantQuotient.specComap_projection])
  inv := TauCeti.AffineInvariantQuotient.descOfFinite
    (projection (TauCeti.AffineInvariantQuotient.specAction A G)
      hasInvariantAffineCover_of_isAffine)
    (fun g ↦ by
      have h := asIso_hom_projection (σ := TauCeti.AffineInvariantQuotient.specAction A G)
        hasInvariantAffineCover_of_isAffine g⁻¹
      rwa [TauCeti.AffineInvariantQuotient.specAction_asIso_hom, inv_inv] at h)
  hom_inv_id := hom_ext hasInvariantAffineCover_of_isAffine <| by
    rw [← Category.assoc, projection_desc, TauCeti.AffineInvariantQuotient.projection_descOfFinite,
      Category.comp_id]
  inv_hom_id := TauCeti.AffineInvariantQuotient.hom_ext_of_finite <| by
    rw [← Category.assoc, TauCeti.AffineInvariantQuotient.projection_descOfFinite, projection_desc,
      Category.comp_id]

/-- Compatibility of `(quotientSpecActionIso A G).hom` with quotient projections. -/
@[reassoc (attr := simp)]
theorem projection_quotientSpecActionIso_hom (A : Type u) (G : Type v) [CommRing A] [Group G]
    [Finite G] [MulSemiringAction G A]
    (hσ : HasInvariantAffineCover (TauCeti.AffineInvariantQuotient.specAction A G) :=
      hasInvariantAffineCover_of_isAffine) :
    projection (TauCeti.AffineInvariantQuotient.specAction A G) hσ ≫
      (quotientSpecActionIso A G).hom =
      TauCeti.AffineInvariantQuotient.projection A G := projection_desc hσ _ _

/-- Compatibility of `(quotientSpecActionIso A G).inv` with quotient projections. -/
@[reassoc (attr := simp)]
theorem projection_quotientSpecActionIso_inv (A : Type u) (G : Type v) [CommRing A] [Group G]
    [Finite G] [MulSemiringAction G A] :
    TauCeti.AffineInvariantQuotient.projection A G ≫ (quotientSpecActionIso A G).inv =
      projection (TauCeti.AffineInvariantQuotient.specAction A G)
        hasInvariantAffineCover_of_isAffine :=
  TauCeti.AffineInvariantQuotient.projection_descOfFinite _ _

end SpecActionComparison
section FreeGlued
variable {G : Type v} [Group G] [Finite G] {X : Scheme.{u}} {σ : G →* Aut X}
  (hσ : HasInvariantAffineCover σ)
  (hG : ∀ x : X, ∃ U : InvariantAffineOpens σ, x ∈ U.1 ∧
    let _ := Scheme.sectionsMulSemiringAction σ U.2.2
    ∀ g : G, g ≠ 1 → Ideal.span (Set.range fun a : Γ(X, U.1) ↦ g • a - a) = ⊤)

include hG

/-- **Universal fppf sheaf descent for free glued finite-group quotients.** -/
theorem existsUnique_fppfYoneda_comp_eq {F : Sheaf Scheme.fppfTopology (Type u)}
    (f : Scheme.fppfTopology.yoneda.obj X ⟶ F)
    (hf : ∀ g : G, Scheme.fppfTopology.yoneda.map (σ g).asIso.hom ≫ f = f) :
    ∃! l : Scheme.fppfTopology.yoneda.obj (quotient σ) ⟶ F,
      Scheme.fppfTopology.yoneda.map (projection σ hσ) ≫ l = f := by
  let _ := Fintype.ofFinite G
  refine Cofork.IsColimit.existsUnique (isColimitFppfYonedaCofork hσ hG) f ?_
  have hsep : Presieve.IsSeparatedFor F.obj (Presieve.ofArrows _ (Sigma.ι fun _ : G ↦ X)) :=
    (((isSheaf_iff_isSheaf_of_type _ _).mp F.property).isSheafFor _
      (Precoverage.generate_mem_toGrothendieck (Scheme.zariskiPrecoverage_le_fppfPrecoverage _
        (sigmaOpenCover _).mem₀))).isSeparatedFor
  apply Scheme.fppfTopology.yonedaEquiv.injective
  rw [← GrothendieckTopology.yonedaEquiv_naturality, ← GrothendieckTopology.yonedaEquiv_naturality]
  refine hsep.ext fun Z i ⟨g⟩ ↦ ?_
  simp only [← Functor.map_comp_apply, ← op_comp, Sigma.ι_comp_desc, op_id, Functor.map_id_apply]
  rw [GrothendieckTopology.yonedaEquiv_naturality, hf]

/-- For a free glued finite-group action, `yoneda.map (projection σ hσ)` is an étale atlas. -/
theorem etaleAtlas_yoneda_projection_of_free :
    TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas (yoneda.map (projection σ hσ)) :=
  (TauCeti.AlgebraicGeometry.Spaces.etaleAtlas_yoneda_map_iff _).mpr
    ⟨etale_projection_of_free hσ hG, inferInstance⟩

end FreeGlued

/-! ### Concrete reflection witnesses on the affine line over `ℚ` -/

section ReflectionWitnesses
open Polynomial DualNumber TauCeti.AffineInvariantQuotient

/-- The punctured affine line `D(X) ⊆ Spec (Polynomial ℚ)` is nontrivial. -/
theorem nontrivial_basicOpenXPolynomialRat : Nontrivial (basicOpenXPolynomialRat : Scheme) := by
  let P₀ : PrimeSpectrum (Polynomial ℚ) := ⟨⊥, Ideal.isPrime_bot⟩
  let P₁ : PrimeSpectrum (Polynomial ℚ) :=
    ⟨RingHom.ker (Polynomial.evalRingHom (1 : ℚ)), RingHom.ker_isPrime _⟩
  have hP₀ : (P₀ : Spec (.of (Polynomial ℚ))) ∈ basicOpenXPolynomialRat := by
    rw [basicOpenXPolynomialRat_def]
    exact fun h : (X : Polynomial ℚ) ∈ (⊥ : Ideal _) ↦ Polynomial.X_ne_zero (Ideal.mem_bot.mp h)
  have hP₁ : (P₁ : Spec (.of (Polynomial ℚ))) ∈ basicOpenXPolynomialRat := by
    rw [basicOpenXPolynomialRat_def]
    change (X : Polynomial ℚ) ∉ RingHom.ker (Polynomial.evalRingHom (1 : ℚ)); simp
  refine ⟨⟨P₀, hP₀⟩, ⟨P₁, hP₁⟩, fun h ↦ ?_⟩
  have hmem : (X - 1 : Polynomial ℚ) ∈ P₁.asIdeal := by
    change Polynomial.eval (1 : ℚ) (X - 1) = 0; simp
  have heq : P₀ = P₁ := congrArg Subtype.val h; rw [← heq] at hmem
  exact Polynomial.X_sub_C_ne_zero (1 : ℚ) (Ideal.mem_bot.mp hmem)

/-- `basicOpenXPolynomialRat` admits a `G`-invariant affine open cover under `X ↦ -X`. -/
theorem hasInvariantAffineCover_basicOpenXPolynomialRat : let _ := reflectionRatMulSemiringAction
    HasInvariantAffineCover (restrictAction isInvariant_basicOpenXPolynomialRat) :=
  let _ := reflectionRatMulSemiringAction
  hasInvariantAffineCover_restrictAction hasInvariantAffineCover_of_isAffine
    isInvariant_basicOpenXPolynomialRat

/-- The induced morphism `D(X)/G ⟶ (Spec ℚ[X])/G` under `X ↦ -X` is an open immersion. -/
theorem isOpenImmersion_map_ι_basicOpenXPolynomialRat : let _ := reflectionRatMulSemiringAction
    IsOpenImmersion (map (restrictAction isInvariant_basicOpenXPolynomialRat)
      hasInvariantAffineCover_of_isAffine basicOpenXPolynomialRat.ι
      (restrictAction_asIso_hom_ι isInvariant_basicOpenXPolynomialRat)) :=
  let _ := reflectionRatMulSemiringAction
  isOpenImmersion_map_ι hasInvariantAffineCover_of_isAffine isInvariant_basicOpenXPolynomialRat

/-- The open immersion `D(X)/G ⟶ (Spec ℚ[X])/G` is not surjective, missing `(X)`. -/
theorem not_surjective_map_ι_basicOpenXPolynomialRat : let _ := reflectionRatMulSemiringAction
    ¬ Function.Surjective (map (restrictAction isInvariant_basicOpenXPolynomialRat)
      hasInvariantAffineCover_of_isAffine basicOpenXPolynomialRat.ι
      (restrictAction_asIso_hom_ι isInvariant_basicOpenXPolynomialRat)) := by
  dsimp only; let _ := reflectionRatMulSemiringAction; intro hsurj
  have hmem : projection (specAction (Polynomial ℚ) (Multiplicative (ZMod 2)))
      hasInvariantAffineCover_of_isAffine originPrimePolynomialRat ∈
      Set.range (map (restrictAction isInvariant_basicOpenXPolynomialRat)
        hasInvariantAffineCover_of_isAffine basicOpenXPolynomialRat.ι
        (restrictAction_asIso_hom_ι isInvariant_basicOpenXPolynomialRat)) := hsurj _
  rw [range_map_ι] at hmem; obtain ⟨y, hyW, hy0⟩ := hmem
  obtain ⟨g, hg⟩ := (projection_eq_iff_exists_apply_eq hasInvariantAffineCover_of_isAffine
    y originPrimePolynomialRat).mp hy0
  have h0W : originPrimePolynomialRat ∈ basicOpenXPolynomialRat := by
    rw [hg]; exact (isInvariant_basicOpenXPolynomialRat.apply_mem_iff g).mpr hyW
  rw [originPrimePolynomialRat_def, basicOpenXPolynomialRat_def] at h0W
  exact (h0W : (X : Polynomial ℚ) ∉ Ideal.span {X}) (Ideal.subset_span rfl)

private lemma not_etale_affine_projection_reflectionRat : let _ := reflectionRatMulSemiringAction
    ¬ Etale (TauCeti.AffineInvariantQuotient.projection (Polynomial ℚ) (Multiplicative (ZMod 2)))
      := by
  dsimp only; let _ := reflectionRatMulSemiringAction; intro het
  rw [TauCeti.AffineInvariantQuotient.projection_def, HasRingHomProperty.Spec_iff (P := @Etale),
    RingHom.Etale.iff_flat_and_formallyUnramified] at het
  let R := FixedPoints.subring (Polynomial ℚ) (Multiplicative (ZMod 2))
  let _ : Algebra R (Polynomial ℚ) := (algebraMap R (Polynomial ℚ)).toAlgebra
  have _ : Algebra.FormallyUnramified R (Polynomial ℚ) := het.2.1; let B := DualNumber ℚ
  let φ : Polynomial ℚ →+* B := Polynomial.eval₂RingHom (algebraMap ℚ B) eps
  let ψ : Polynomial ℚ →+* B := Polynomial.eval₂RingHom (algebraMap ℚ B) (-eps)
  let _ : Algebra R B := (φ.comp (algebraMap R (Polynomial ℚ))).toAlgebra
  have hcomm (r : R) : ψ r.1 = φ r.1 := by
    have hr : r.1.comp (-X) = r.1 := by
      have h := r.2 (Multiplicative.ofAdd (1 : ZMod 2)); have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have hg : (Multiplicative.ofAdd (1 : ZMod 2)).toAdd = 1 := rfl
      rwa [reflectionRatMulSemiringAction_smul_def, hg,
        ite_eq_right_iff.mpr fun h0 ↦ False.elim (h10 h0), map_neg, map_one, neg_one_mul] at h
    change Polynomial.eval₂ (algebraMap ℚ B) (-eps) r.1 = Polynomial.eval₂ (algebraMap ℚ B) eps r.1
    conv_lhs => rw [← hr]
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_neg, Polynomial.eval₂_X, neg_neg]
  let g₁ : Polynomial ℚ →ₐ[R] B := { φ with commutes' := fun _ ↦ rfl }
  let g₂ : Polynomial ℚ →ₐ[R] B := { ψ with commutes' := hcomm }
  let fstHom : B →+* ℚ := (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom
  have hnil : IsNilpotent (RingHom.ker fstHom) := ⟨2, eq_bot_iff.mpr <| by
    rw [_root_.pow_two (RingHom.ker fstHom), Ideal.mul_le]; intro x hx y hy
    rw [RingHom.mem_ker] at hx hy; rw [Submodule.mem_bot]; have hx' : x.fst = 0 := hx
    have hy' : y.fst = 0 := hy; ext
    · change fstHom (x * y) = 0; rw [map_mul, hx, zero_mul]
    · change x.fst * y.snd + x.snd * y.fst = 0; rw [hx', hy', zero_mul, mul_zero, add_zero]⟩
  have heq : g₁ = g₂ := Algebra.FormallyUnramified.ext' fstHom hnil g₁ g₂ fun p ↦ by
    have heval (d : B) (hd : fstHom d = 0) :
        fstHom.comp (Polynomial.eval₂RingHom (algebraMap ℚ B) d) = Polynomial.evalRingHom 0 := by
      ext a
      · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
          Polynomial.coe_evalRingHom, Polynomial.eval_C]; rfl
      · simp [hd]
    exact congr($(heval eps rfl) p).trans
      congr($(heval (-eps) (by rw [map_neg]; rfl)) p).symm
  have hX : (φ X).snd = (ψ X).snd := congrArg (fun (f : Polynomial ℚ →ₐ[R] B) ↦ (f X).snd) heq
  simp only [φ, ψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, DualNumber.snd_eps,
    TrivSqZeroExt.snd_neg] at hX; norm_num at hX

/-- Globally on `Spec (Polynomial ℚ)`, the glued projection under `X ↦ -X` is **not** étale. -/
theorem not_etale_projection_reflectionRat (hσ : let _ := reflectionRatMulSemiringAction
      HasInvariantAffineCover (specAction (Polynomial ℚ) (Multiplicative (ZMod 2))) :=
      let _ := reflectionRatMulSemiringAction; hasInvariantAffineCover_of_isAffine) :
    let _ := reflectionRatMulSemiringAction
    ¬ Etale (projection (specAction (Polynomial ℚ) (Multiplicative (ZMod 2))) hσ) := by
  dsimp only; let _ := reflectionRatMulSemiringAction; intro het
  have : MorphismProperty.RespectsIso @Etale.{0} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have het' : Etale (projection (specAction (Polynomial ℚ) (Multiplicative (ZMod 2))) hσ ≫
      (quotientSpecActionIso (Polynomial ℚ) (Multiplicative (ZMod 2))).hom) :=
    MorphismProperty.RespectsIso.postcomp (@Etale)
      (quotientSpecActionIso (Polynomial ℚ) (Multiplicative (ZMod 2))).hom _ het
  rw [projection_quotientSpecActionIso_hom (Polynomial ℚ) (Multiplicative (ZMod 2)) hσ] at het'
  exact not_etale_affine_projection_reflectionRat het'

/-- On `D(X) ⊆ Spec (Polynomial ℚ)`, the glued quotient projection under `X ↦ -X` **is** étale. -/
theorem etale_projection_basicOpenXPolynomialRat (hσW : let _ := reflectionRatMulSemiringAction
      HasInvariantAffineCover (restrictAction isInvariant_basicOpenXPolynomialRat) :=
      hasInvariantAffineCover_basicOpenXPolynomialRat) :
    let _ := reflectionRatMulSemiringAction
    Etale (projection (restrictAction isInvariant_basicOpenXPolynomialRat) hσW) :=
  let _ := reflectionRatMulSemiringAction
  etale_projection_of_forall_inertia_eq_bot hσW inertia_restrictAction_basicOpenXRat_eq_bot

/-- On `D(X) ⊆ Spec (Polynomial ℚ)`, the glued quotient projection under `X ↦ -X` is finite. -/
theorem isFinite_projection_basicOpenXPolynomialRat (hσW : let _ := reflectionRatMulSemiringAction
      HasInvariantAffineCover (restrictAction isInvariant_basicOpenXPolynomialRat) :=
      hasInvariantAffineCover_basicOpenXPolynomialRat) :
    let _ := reflectionRatMulSemiringAction
    IsFinite (projection (restrictAction isInvariant_basicOpenXPolynomialRat) hσW) := by
  dsimp only; let _ := reflectionRatMulSemiringAction
  have := etale_projection_basicOpenXPolynomialRat hσW
  exact (IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _).mpr ⟨inferInstance, inferInstance⟩

/-- On `D(X) ⊆ Spec (Polynomial ℚ)`, `yoneda.map` of the glued projection is an étale atlas. -/
theorem etaleAtlas_yoneda_projection_basicOpenXPolynomialRat (hσW :
      let _ := reflectionRatMulSemiringAction
      HasInvariantAffineCover (restrictAction isInvariant_basicOpenXPolynomialRat) :=
      hasInvariantAffineCover_basicOpenXPolynomialRat) :
    let _ := reflectionRatMulSemiringAction
    TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas
      (yoneda.map (projection (restrictAction isInvariant_basicOpenXPolynomialRat) hσW)) :=
  let _ := reflectionRatMulSemiringAction
  (TauCeti.AlgebraicGeometry.Spaces.etaleAtlas_yoneda_map_iff _).mpr
    ⟨etale_projection_basicOpenXPolynomialRat hσW, inferInstance⟩

end ReflectionWitnesses
end PaperLib.InvariantQuotient

/-! ### Relative finite-group quotient functoriality, comparison, and fppf descent -/

namespace PaperLib.CategoryTheory.CommMon

open _root_.CategoryTheory.CommMon

universe u v

noncomputable section

private lemma alg_inv_intertwines {S : Scheme.{u}} {G : Type v} [Group G]
    {A B : CommMon S.Modules} {ρA : G →* Aut A} {ρB : G →* Aut B}
    (e : A ≅ B) (he : ∀ g : G, (ρA g).asIso.hom ≫ e.hom = e.hom ≫ (ρB g).asIso.hom) (g : G) :
    (ρB g).asIso.hom ≫ e.inv = e.inv ≫ (ρA g).asIso.hom := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, he g]

section InvariantSectionsFunctoriality
variable {S : Scheme.{u}} {G : Type v} [Group G] {A B C : CommMon S.Modules}

/-- A `G`-equivariant `𝒪_S`-algebra morphism maps `G`-invariant sections to `G`-invariant
sections. -/
theorem sectionsAlgHom_mem_invariantSections (ρA : G →* Aut A) (ρB : G →* Aut B) (φ : A ⟶ B)
    (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom) (U : S.Opens) {x : Γ(A.X, U)}
    (hx : x ∈ invariantSections ρA U) : sectionsAlgHom φ U x ∈ invariantSections ρB U := by
  rw [mem_invariantSections] at hx ⊢; intro g
  rw [← AlgHom.comp_apply, ← sectionsAlgHom_comp, ← hφ g, sectionsAlgHom_comp, AlgHom.comp_apply,
    hx g]

/-- Sectionwise invariance of `invariantSubalgebraPresheaf` under an equivariant morphism. -/
theorem sectionsAlgHom_mem_invariantSubalgebraPresheaf (ρA : G →* Aut A) (ρB : G →* Aut B)
    (φ : A ⟶ B) (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom) (U : S.Opens)
    {x : Γ(A.X, U)} (hx : x ∈ (invariantSubalgebraPresheaf ρA).sections U) :
    sectionsAlgHom φ U x ∈ (invariantSubalgebraPresheaf ρB).sections U := by
  rw [invariantSubalgebraPresheaf_sections] at hx ⊢
  exact sectionsAlgHom_mem_invariantSections ρA ρB φ hφ U hx

/-- Sectionwise restriction of a `G`-equivariant `𝒪_S`-algebra morphism `φ : A ⟶ B` to the
`Γ(S, U)`-subalgebras of `G`-invariant sections over `U`. -/
def invariantSectionsMap (ρA : G →* Aut A) (ρB : G →* Aut B) (φ : A ⟶ B)
    (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom) (U : S.Opens) :
    invariantSections ρA U →ₐ[Γ(S, U)] invariantSections ρB U :=
  ((sectionsAlgHom φ U).comp (invariantSections ρA U).val).codRestrict (invariantSections ρB U)
    fun x ↦ sectionsAlgHom_mem_invariantSections ρA ρB φ hφ U x.2

/-- Unfolding lemma for `invariantSectionsMap`. -/
theorem invariantSectionsMap_def (ρA : G →* Aut A) (ρB : G →* Aut B) (φ : A ⟶ B)
    (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom) (U : S.Opens) :
    invariantSectionsMap ρA ρB φ hφ U =
      ((sectionsAlgHom φ U).comp (invariantSections ρA U).val).codRestrict (invariantSections ρB U)
        (fun x ↦ sectionsAlgHom_mem_invariantSections ρA ρB φ hφ U x.2) := (rfl)

/-- Underlying section of `invariantSectionsMap ρA ρB φ hφ U x`. -/
@[simp, grind =] theorem coe_invariantSectionsMap_apply (ρA : G →* Aut A) (ρB : G →* Aut B)
    (φ : A ⟶ B) (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom) (U : S.Opens)
    (x : invariantSections ρA U) :
    (invariantSectionsMap ρA ρB φ hφ U x : Γ(B.X, U)) = sectionsAlgHom φ U x := (rfl)

/-- Compatibility of `invariantSectionsMap` with inclusions of invariant sections. -/
@[simp] theorem val_comp_invariantSectionsMap (ρA : G →* Aut A) (ρB : G →* Aut B) (φ : A ⟶ B)
    (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom) (U : S.Opens) :
    (invariantSections ρB U).val.comp (invariantSectionsMap ρA ρB φ hφ U) =
      (sectionsAlgHom φ U).comp (invariantSections ρA U).val := by ext x; rfl

/-- `invariantSectionsMap` of the identity morphism is the identity algebra map. -/
@[simp] theorem invariantSectionsMap_id (ρA : G →* Aut A) (U : S.Opens)
    (hid : ∀ g : G, (ρA g).asIso.hom ≫ 𝟙 A = 𝟙 A ≫ (ρA g).asIso.hom :=
      fun g ↦ by rw [Category.comp_id, Category.id_comp]) :
    invariantSectionsMap ρA ρA (𝟙 A) hid U = AlgHom.id Γ(S, U) (invariantSections ρA U) := by
  ext x; exact AlgHom.congr_fun (sectionsAlgHom_id A U) x.1

/-- Composition of `G`-equivariant algebra morphisms restricts to composition on
`invariantSections`. -/
theorem invariantSectionsMap_comp (ρA : G →* Aut A) (ρB : G →* Aut B) (ρC : G →* Aut C)
    (φ : A ⟶ B) (ψ : B ⟶ C) (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom)
    (hψ : ∀ g : G, (ρB g).asIso.hom ≫ ψ = ψ ≫ (ρC g).asIso.hom) (U : S.Opens)
    (hφψ : ∀ g : G, (ρA g).asIso.hom ≫ (φ ≫ ψ) = (φ ≫ ψ) ≫ (ρC g).asIso.hom :=
      fun g ↦ by rw [← Category.assoc, hφ g, Category.assoc, hψ g, Category.assoc]) :
    invariantSectionsMap ρA ρC (φ ≫ ψ) hφψ U =
      (invariantSectionsMap ρB ρC ψ hψ U).comp (invariantSectionsMap ρA ρB φ hφ U) := by
  ext x; exact AlgHom.congr_fun (sectionsAlgHom_comp φ ψ U) x.1

/-- Sectionwise restriction of a `G`-equivariant `𝒪_S`-algebra morphism `φ : A ⟶ B` to the
presheaves of `G`-invariant subalgebras `(invariantSubalgebraPresheaf ρA).sectionsPresheaf ⟶
(invariantSubalgebraPresheaf ρB).sectionsPresheaf`. -/
def invariantSubalgebraPresheafMap (ρA : G →* Aut A) (ρB : G →* Aut B) (φ : A ⟶ B)
    (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom) :
    (invariantSubalgebraPresheaf ρA).sectionsPresheaf ⟶
      (invariantSubalgebraPresheaf ρB).sectionsPresheaf where
  app U := CommRingCat.ofHom (((sectionsAlgHom φ U.unop).comp
    ((invariantSubalgebraPresheaf ρA).sections U.unop).val).codRestrict
      ((invariantSubalgebraPresheaf ρB).sections U.unop)
      fun x ↦ sectionsAlgHom_mem_invariantSubalgebraPresheaf ρA ρB φ hφ U.unop x.2).toRingHom
  naturality {U V} i := by ext x; exact Subtype.ext (sectionsAlgHom_restrictSections φ i.unop x.1)

/-- Unfolding lemma for `invariantSubalgebraPresheafMap`. -/
theorem invariantSubalgebraPresheafMap_def (ρA : G →* Aut A) (ρB : G →* Aut B) (φ : A ⟶ B)
    (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom) :
    invariantSubalgebraPresheafMap ρA ρB φ hφ =
      { app U := CommRingCat.ofHom (((sectionsAlgHom φ U.unop).comp
          ((invariantSubalgebraPresheaf ρA).sections U.unop).val).codRestrict
            ((invariantSubalgebraPresheaf ρB).sections U.unop)
            fun x ↦ sectionsAlgHom_mem_invariantSubalgebraPresheaf ρA ρB φ hφ U.unop x.2).toRingHom
        naturality {U V} i := by
          ext x; exact Subtype.ext (sectionsAlgHom_restrictSections φ i.unop x.1) } := (rfl)

/-- Evaluation of `invariantSubalgebraPresheafMap` on sections over an open `U`. -/
@[simp, grind =] theorem coe_invariantSubalgebraPresheafMap_app_apply (ρA : G →* Aut A)
    (ρB : G →* Aut B) (φ : A ⟶ B) (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom)
    (U : S.Opensᵒᵖ) (x : (invariantSubalgebraPresheaf ρA).sections U.unop) :
    ((invariantSubalgebraPresheafMap ρA ρB φ hφ).app U x).1 =
      sectionsAlgHom φ U.unop x.1 := (rfl)

/-- Over `op U`, `invariantSubalgebraPresheafMap` identifies with `invariantSectionsMap`. -/
theorem invariantSubalgebraPresheafMap_app_op_eq (ρA : G →* Aut A) (ρB : G →* Aut B) (φ : A ⟶ B)
    (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom) (U : S.Opens) :
    (invariantSubalgebraPresheafMap ρA ρB φ hφ).app (op U) =
      (Subalgebra.equivOfEq _ _
        (invariantSubalgebraPresheaf_sections ρA U)).toRingEquiv.toCommRingCatIso.hom ≫
      CommRingCat.ofHom (invariantSectionsMap ρA ρB φ hφ U).toRingHom ≫
      (Subalgebra.equivOfEq _ _
        (invariantSubalgebraPresheaf_sections ρB U)).toRingEquiv.toCommRingCatIso.inv := by
  ext x; rfl

/-- Compatibility of `invariantSubalgebraPresheafMap` with `toSectionsPresheaf`. -/
@[reassoc (attr := simp)]
theorem toSectionsPresheaf_invariantSubalgebraPresheafMap (ρA : G →* Aut A) (ρB : G →* Aut B)
    (φ : A ⟶ B) (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom) :
    (invariantSubalgebraPresheaf ρA).toSectionsPresheaf ≫
        invariantSubalgebraPresheafMap ρA ρB φ hφ =
      (invariantSubalgebraPresheaf ρB).toSectionsPresheaf := by
  apply NatTrans.ext; funext U; ext r
  rw [NatTrans.comp_app, SubalgebraPresheaf.toSectionsPresheaf_app,
    SubalgebraPresheaf.toSectionsPresheaf_app]
  exact Subtype.ext ((sectionsAlgHom φ U.unop).commutes r)

/-- Compatibility of `invariantSubalgebraPresheafMap` with `sectionsPresheafι`. -/
@[reassoc (attr := simp)]
theorem invariantSubalgebraPresheafMap_sectionsPresheafι (ρA : G →* Aut A) (ρB : G →* Aut B)
    (φ : A ⟶ B) (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom) :
    invariantSubalgebraPresheafMap ρA ρB φ hφ ≫
        (invariantSubalgebraPresheaf ρB).sectionsPresheafι =
      (invariantSubalgebraPresheaf ρA).sectionsPresheafι ≫ sectionsPresheafMap φ := by
  apply NatTrans.ext; funext U; ext x
  rw [NatTrans.comp_app, NatTrans.comp_app, SubalgebraPresheaf.sectionsPresheafι_app,
    SubalgebraPresheaf.sectionsPresheafι_app, sectionsPresheafMap_app]
  rfl

/-- `invariantSubalgebraPresheafMap` of the identity morphism is the identity. -/
@[simp] theorem invariantSubalgebraPresheafMap_id (ρA : G →* Aut A)
    (hid : ∀ g : G, (ρA g).asIso.hom ≫ 𝟙 A = 𝟙 A ≫ (ρA g).asIso.hom :=
      fun g ↦ by rw [Category.comp_id, Category.id_comp]) :
    invariantSubalgebraPresheafMap ρA ρA (𝟙 A) hid =
      𝟙 (invariantSubalgebraPresheaf ρA).sectionsPresheaf := by
  apply NatTrans.ext; funext U; ext x
  exact Subtype.ext ((coe_invariantSubalgebraPresheafMap_app_apply ρA ρA (𝟙 A) hid U x).trans
    (AlgHom.congr_fun (sectionsAlgHom_id A U.unop) x.1))

/-- Composition of `G`-equivariant algebra morphisms induces composition on invariant subalgebra
presheaves. -/
theorem invariantSubalgebraPresheafMap_comp (ρA : G →* Aut A) (ρB : G →* Aut B) (ρC : G →* Aut C)
    (φ : A ⟶ B) (ψ : B ⟶ C) (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom)
    (hψ : ∀ g : G, (ρB g).asIso.hom ≫ ψ = ψ ≫ (ρC g).asIso.hom)
    (hφψ : ∀ g : G, (ρA g).asIso.hom ≫ (φ ≫ ψ) = (φ ≫ ψ) ≫ (ρC g).asIso.hom :=
      fun g ↦ by rw [← Category.assoc, hφ g, Category.assoc, hψ g, Category.assoc]) :
    invariantSubalgebraPresheafMap ρA ρC (φ ≫ ψ) hφψ =
      invariantSubalgebraPresheafMap ρA ρB φ hφ ≫ invariantSubalgebraPresheafMap ρB ρC ψ hψ := by
  apply NatTrans.ext; funext U; ext x; rw [NatTrans.comp_app, CommRingCat.comp_apply]
  exact Subtype.ext (AlgHom.congr_fun (sectionsAlgHom_comp φ ψ U.unop) x.1)

end InvariantSectionsFunctoriality
section RelativeFunctoriality
open Scheme.AffineZariskiSite
variable {S : Scheme.{u}} {G : Type v} [Group G] [Finite G]
  {A B C : CommMon S.Modules} [A.X.IsQuasicoherent] [B.X.IsQuasicoherent] [C.X.IsQuasicoherent]

/-- A `G`-equivariant morphism `φ : A ⟶ B` induces `Spec_S(B)/G ⟶ Spec_S(A)/G` over `S`. -/
def invariantQuotientMap (ρA : G →* Aut A) (ρB : G →* Aut B) (φ : A ⟶ B)
    (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom) :
    (invariantSubalgebraPresheaf ρB).relativeSpec ⟶ (invariantSubalgebraPresheaf ρA).relativeSpec :=
  invariantQuotientDesc (ρ := ρB)
    (relativeSpecMap φ ≫ (invariantSubalgebraPresheaf ρA).relativeSpecπ) fun g ↦ by
      rw [← Category.assoc, ← relativeSpecMap_comp, ← hφ g, relativeSpecMap_comp, Category.assoc,
        relativeSpecMap_invariantSubalgebraPresheaf_relativeSpecπ]

/-- Unfolding lemma for `invariantQuotientMap`. -/
theorem invariantQuotientMap_def (ρA : G →* Aut A) (ρB : G →* Aut B) (φ : A ⟶ B)
    (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom) :
    invariantQuotientMap ρA ρB φ hφ = invariantQuotientDesc (ρ := ρB)
      (relativeSpecMap φ ≫ (invariantSubalgebraPresheaf ρA).relativeSpecπ) (fun g ↦ by
        rw [← Category.assoc, ← relativeSpecMap_comp, ← hφ g, relativeSpecMap_comp,
          Category.assoc, relativeSpecMap_invariantSubalgebraPresheaf_relativeSpecπ]) := (rfl)

/-- Naturality of relative quotient projections with respect to `invariantQuotientMap`. -/
@[reassoc (attr := simp)]
theorem relativeSpecπ_invariantQuotientMap (ρA : G →* Aut A) (ρB : G →* Aut B) (φ : A ⟶ B)
    (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom) :
    (invariantSubalgebraPresheaf ρB).relativeSpecπ ≫ invariantQuotientMap ρA ρB φ hφ =
      relativeSpecMap φ ≫ (invariantSubalgebraPresheaf ρA).relativeSpecπ :=
  relativeSpecπ_invariantQuotientDesc _ _

/-- `invariantQuotientMap ρA ρB φ hφ` equals the glued relative-spectrum morphism induced by the
sectionwise invariant restriction `invariantSubalgebraPresheafMap ρA ρB φ hφ`. -/
theorem invariantQuotientMap_eq_colimMap (ρA : G →* Aut A) (ρB : G →* Aut B) (φ : A ⟶ B)
    (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom) :
    invariantQuotientMap ρA ρB φ hφ = colimMap
      (G := (invariantSubalgebraPresheaf ρB).relativeSpecGluingData.functor)
      (F := (invariantSubalgebraPresheaf ρA).relativeSpecGluingData.functor)
      (Functor.whiskerRight (((toOpensFunctor S).op.whiskerLeft
        (invariantSubalgebraPresheafMap ρA ρB φ hφ)).rightOp) Scheme.Spec) := by
  let α : (invariantSubalgebraPresheaf ρB).relativeSpecGluingData.functor ⟶
      (invariantSubalgebraPresheaf ρA).relativeSpecGluingData.functor :=
    Functor.whiskerRight (((toOpensFunctor S).op.whiskerLeft
      (invariantSubalgebraPresheafMap ρA ρB φ hφ)).rightOp) Scheme.Spec
  refine invariantQuotient_hom_ext (ρ := ρB) ?_
  rw [relativeSpecπ_invariantQuotientMap]; apply B.relativeSpec_hom_ext; intro U
  let ιA : Spec (CommRingCat.of Γ(A.X, U.1)) ⟶ A.relativeSpec := A.relativeSpecCover.f U
  let ιB : Spec (CommRingCat.of Γ(B.X, U.1)) ⟶ B.relativeSpec := B.relativeSpecCover.f U
  let ιQA : Spec (CommRingCat.of ((invariantSubalgebraPresheaf ρA).sections U.1)) ⟶
      (invariantSubalgebraPresheaf ρA).relativeSpec :=
    (invariantSubalgebraPresheaf ρA).relativeSpecCover.f U
  let ιQB : Spec (CommRingCat.of ((invariantSubalgebraPresheaf ρB).sections U.1)) ⟶
      (invariantSubalgebraPresheaf ρB).relativeSpec :=
    (invariantSubalgebraPresheaf ρB).relativeSpecCover.f U
  let iUA : CommRingCat.of ((invariantSubalgebraPresheaf ρA).sections U.1) ⟶
      CommRingCat.of Γ(A.X, U.1) := (invariantSubalgebraPresheaf ρA).sectionsPresheafι.app (op U.1)
  let iUB : CommRingCat.of ((invariantSubalgebraPresheaf ρB).sections U.1) ⟶
      CommRingCat.of Γ(B.X, U.1) := (invariantSubalgebraPresheaf ρB).sectionsPresheafι.app (op U.1)
  let φU : CommRingCat.of Γ(A.X, U.1) ⟶ CommRingCat.of Γ(B.X, U.1) :=
    CommRingCat.ofHom (sectionsAlgHom φ U.1).toRingHom
  let ψU : CommRingCat.of ((invariantSubalgebraPresheaf ρA).sections U.1) ⟶
      CommRingCat.of ((invariantSubalgebraPresheaf ρB).sections U.1) :=
    (invariantSubalgebraPresheafMap ρA ρB φ hφ).app (op U.1)
  have hπA : ιA ≫ (invariantSubalgebraPresheaf ρA).relativeSpecπ = Spec.map iUA ≫ ιQA :=
    (invariantSubalgebraPresheaf ρA).relativeSpecCover_f_relativeSpecπ U
  have hπB : ιB ≫ (invariantSubalgebraPresheaf ρB).relativeSpecπ = Spec.map iUB ≫ ιQB :=
    (invariantSubalgebraPresheaf ρB).relativeSpecCover_f_relativeSpecπ U
  have hφU : ιB ≫ relativeSpecMap φ = Spec.map φU ≫ ιA := relativeSpecCover_f_relativeSpecMap φ U
  let m : (invariantSubalgebraPresheaf ρB).relativeSpec ⟶
      (invariantSubalgebraPresheaf ρA).relativeSpec := colimMap α
  have hm : ιQB ≫ m = Spec.map ψU ≫ ιQA := ι_colimMap α U
  have hsq : ψU ≫ iUB = iUA ≫ φU := by
    have h := NatTrans.congr_app (invariantSubalgebraPresheafMap_sectionsPresheafι ρA ρB φ hφ)
      (op U.1)
    rwa [NatTrans.comp_app, NatTrans.comp_app, sectionsPresheafMap_app] at h
  change (ιB ≫ relativeSpecMap φ) ≫ (invariantSubalgebraPresheaf ρA).relativeSpecπ =
    (ιB ≫ (invariantSubalgebraPresheaf ρB).relativeSpecπ) ≫ m
  rw [hφU, Category.assoc, hπA, ← Spec.map_comp_assoc, ← hsq, Spec.map_comp_assoc, ← hm, hπB,
    Category.assoc]

/-- Over every affine open `U` of `S`, `invariantQuotientMap ρA ρB φ hφ` restricts to `Spec` of
`(invariantSubalgebraPresheafMap ρA ρB φ hφ).app (op U.1)`. -/
@[reassoc (attr := simp)]
theorem relativeSpecCover_f_invariantQuotientMap (ρA : G →* Aut A) (ρB : G →* Aut B) (φ : A ⟶ B)
    (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom) (U : S.AffineZariskiSite) :
    (invariantSubalgebraPresheaf ρB).relativeSpecCover.f U ≫ invariantQuotientMap ρA ρB φ hφ =
      Spec.map ((invariantSubalgebraPresheafMap ρA ρB φ hφ).app (op U.1)) ≫
        (invariantSubalgebraPresheaf ρA).relativeSpecCover.f U := by
  let α : (invariantSubalgebraPresheaf ρB).relativeSpecGluingData.functor ⟶
      (invariantSubalgebraPresheaf ρA).relativeSpecGluingData.functor :=
    Functor.whiskerRight (((toOpensFunctor S).op.whiskerLeft
      (invariantSubalgebraPresheafMap ρA ρB φ hφ)).rightOp) Scheme.Spec
  rw [invariantQuotientMap_eq_colimMap]
  exact ι_colimMap α U

/-- `invariantQuotientMap ρA ρB φ hφ` is a morphism of `S`-schemes. -/
@[reassoc (attr := simp)]
theorem invariantQuotientMap_relativeSpecToBase (ρA : G →* Aut A) (ρB : G →* Aut B) (φ : A ⟶ B)
    (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom) :
    invariantQuotientMap ρA ρB φ hφ ≫ (invariantSubalgebraPresheaf ρA).relativeSpecToBase =
      (invariantSubalgebraPresheaf ρB).relativeSpecToBase :=
  invariantQuotient_hom_ext (ρ := ρB) <| by
    rw [relativeSpecπ_invariantQuotientMap_assoc,
      SubalgebraPresheaf.relativeSpecπ_relativeSpecToBase, relativeSpecMap_relativeSpecToBase,
      SubalgebraPresheaf.relativeSpecπ_relativeSpecToBase]

/-- `invariantQuotientMap` of the identity morphism is the identity. -/
@[simp] theorem invariantQuotientMap_id (ρA : G →* Aut A)
    (hid : ∀ g : G, (ρA g).asIso.hom ≫ 𝟙 A = 𝟙 A ≫ (ρA g).asIso.hom :=
      fun g ↦ by rw [Category.comp_id, Category.id_comp]) :
    invariantQuotientMap ρA ρA (𝟙 A) hid = 𝟙 (invariantSubalgebraPresheaf ρA).relativeSpec :=
  invariantQuotient_hom_ext (ρ := ρA) <| by
    rw [relativeSpecπ_invariantQuotientMap, relativeSpecMap_id, Category.id_comp, Category.comp_id]

/-- Contravariant functoriality of `invariantQuotientMap` under composition. -/
theorem invariantQuotientMap_comp (ρA : G →* Aut A) (ρB : G →* Aut B) (ρC : G →* Aut C)
    (φ : A ⟶ B) (ψ : B ⟶ C) (hφ : ∀ g : G, (ρA g).asIso.hom ≫ φ = φ ≫ (ρB g).asIso.hom)
    (hψ : ∀ g : G, (ρB g).asIso.hom ≫ ψ = ψ ≫ (ρC g).asIso.hom)
    (hφψ : ∀ g : G, (ρA g).asIso.hom ≫ (φ ≫ ψ) = (φ ≫ ψ) ≫ (ρC g).asIso.hom :=
      fun g ↦ by rw [← Category.assoc, hφ g, Category.assoc, hψ g, Category.assoc]) :
    invariantQuotientMap ρA ρC (φ ≫ ψ) hφψ =
      invariantQuotientMap ρB ρC ψ hψ ≫ invariantQuotientMap ρA ρB φ hφ :=
  invariantQuotient_hom_ext (ρ := ρC) <| by
    rw [relativeSpecπ_invariantQuotientMap, relativeSpecπ_invariantQuotientMap_assoc,
      relativeSpecπ_invariantQuotientMap, relativeSpecMap_comp, Category.assoc]

/-- A `G`-equivariant algebra isomorphism `e : A ≅ B` induces `Spec_S(B)/G ≅ Spec_S(A)/G`. -/
def invariantQuotientCongr (ρA : G →* Aut A) (ρB : G →* Aut B) (e : A ≅ B)
    (he : ∀ g : G, (ρA g).asIso.hom ≫ e.hom = e.hom ≫ (ρB g).asIso.hom) :
    (invariantSubalgebraPresheaf ρB).relativeSpec ≅
      (invariantSubalgebraPresheaf ρA).relativeSpec where
  hom := invariantQuotientMap ρA ρB e.hom he
  inv := invariantQuotientMap ρB ρA e.inv (alg_inv_intertwines e he)
  hom_inv_id := by
    rw [← invariantQuotientMap_comp ρB ρA ρB e.inv e.hom (alg_inv_intertwines e he) he]; simp
  inv_hom_id := by
    rw [← invariantQuotientMap_comp ρA ρB ρA e.hom e.inv he (alg_inv_intertwines e he)]; simp

/-- Forward morphism of `invariantQuotientCongr` is `invariantQuotientMap` of `e.hom`. -/
theorem invariantQuotientCongr_hom (ρA : G →* Aut A) (ρB : G →* Aut B) (e : A ≅ B)
    (he : ∀ g : G, (ρA g).asIso.hom ≫ e.hom = e.hom ≫ (ρB g).asIso.hom) :
    (invariantQuotientCongr ρA ρB e he).hom = invariantQuotientMap ρA ρB e.hom he := (rfl)

/-- Inverse morphism of `invariantQuotientCongr` is `invariantQuotientMap` of `e.inv`. -/
theorem invariantQuotientCongr_inv (ρA : G →* Aut A) (ρB : G →* Aut B) (e : A ≅ B)
    (he : ∀ g : G, (ρA g).asIso.hom ≫ e.hom = e.hom ≫ (ρB g).asIso.hom) :
    (invariantQuotientCongr ρA ρB e he).inv = invariantQuotientMap ρB ρA e.inv
      (fun g ↦ by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, he g]) := (rfl)

/-- Naturality of relative quotient projections with `(invariantQuotientCongr ...).hom`. -/
@[reassoc (attr := simp)]
theorem relativeSpecπ_invariantQuotientCongr_hom (ρA : G →* Aut A) (ρB : G →* Aut B) (e : A ≅ B)
    (he : ∀ g : G, (ρA g).asIso.hom ≫ e.hom = e.hom ≫ (ρB g).asIso.hom) :
    (invariantSubalgebraPresheaf ρB).relativeSpecπ ≫ (invariantQuotientCongr ρA ρB e he).hom =
      relativeSpecMap e.hom ≫ (invariantSubalgebraPresheaf ρA).relativeSpecπ :=
  relativeSpecπ_invariantQuotientMap ρA ρB e.hom he

/-- Naturality of relative quotient projections with `(invariantQuotientCongr ...).inv`. -/
@[reassoc (attr := simp)]
theorem relativeSpecπ_invariantQuotientCongr_inv (ρA : G →* Aut A) (ρB : G →* Aut B) (e : A ≅ B)
    (he : ∀ g : G, (ρA g).asIso.hom ≫ e.hom = e.hom ≫ (ρB g).asIso.hom) :
    (invariantSubalgebraPresheaf ρA).relativeSpecπ ≫ (invariantQuotientCongr ρA ρB e he).inv =
      relativeSpecMap e.inv ≫ (invariantSubalgebraPresheaf ρB).relativeSpecπ :=
  relativeSpecπ_invariantQuotientMap ρB ρA e.inv (alg_inv_intertwines e he)

/-- `invariantQuotientCongr` of `Iso.refl A` is `Iso.refl`. -/
@[simp] theorem invariantQuotientCongr_refl (ρA : G →* Aut A)
    (hrefl : ∀ g : G, (ρA g).asIso.hom ≫ (Iso.refl A).hom = (Iso.refl A).hom ≫ (ρA g).asIso.hom :=
      fun g ↦ by rw [Iso.refl_hom, Category.comp_id, Category.id_comp]) :
    invariantQuotientCongr ρA ρA (Iso.refl A) hrefl =
      Iso.refl (invariantSubalgebraPresheaf ρA).relativeSpec :=
  Iso.ext (invariantQuotientMap_id ρA hrefl)

/-- Inverting `invariantQuotientCongr` equals `invariantQuotientCongr` of `e.symm`. -/
@[simp] theorem invariantQuotientCongr_symm (ρA : G →* Aut A) (ρB : G →* Aut B) (e : A ≅ B)
    (he : ∀ g : G, (ρA g).asIso.hom ≫ e.hom = e.hom ≫ (ρB g).asIso.hom)
    (hesymm : ∀ g : G, (ρB g).asIso.hom ≫ e.symm.hom = e.symm.hom ≫ (ρA g).asIso.hom :=
      fun g ↦ by rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, he g]) :
    invariantQuotientCongr ρB ρA e.symm hesymm = (invariantQuotientCongr ρA ρB e he).symm :=
  Iso.ext <| invariantQuotient_hom_ext (ρ := ρA) <| by
    rw [relativeSpecπ_invariantQuotientCongr_hom, Iso.symm_hom, Iso.symm_hom,
      relativeSpecπ_invariantQuotientCongr_inv]

/-- Contravariant transitivity of `invariantQuotientCongr` along `e₁ ≪≫ e₂`. -/
theorem invariantQuotientCongr_trans (ρA : G →* Aut A) (ρB : G →* Aut B) (ρC : G →* Aut C)
    (e₁ : A ≅ B) (e₂ : B ≅ C)
    (he₁ : ∀ g : G, (ρA g).asIso.hom ≫ e₁.hom = e₁.hom ≫ (ρB g).asIso.hom)
    (he₂ : ∀ g : G, (ρB g).asIso.hom ≫ e₂.hom = e₂.hom ≫ (ρC g).asIso.hom)
    (he₁₂ : ∀ g : G, (ρA g).asIso.hom ≫ (e₁ ≪≫ e₂).hom = (e₁ ≪≫ e₂).hom ≫ (ρC g).asIso.hom :=
      fun g ↦ by rw [Iso.trans_hom, ← Category.assoc, he₁ g, Category.assoc, he₂ g,
        Category.assoc]) :
    invariantQuotientCongr ρA ρC (e₁ ≪≫ e₂) he₁₂ =
      invariantQuotientCongr ρB ρC e₂ he₂ ≪≫ invariantQuotientCongr ρA ρB e₁ he₁ :=
  Iso.ext (invariantQuotientMap_comp ρA ρB ρC e₁.hom e₂.hom he₁ he₂ he₁₂)

/-- **Universal morphism equivalence of the relative invariant quotient.** -/
def invariantQuotientHomEquiv (ρ : G →* Aut A) {Z : Scheme.{u}} :
    ((invariantSubalgebraPresheaf ρ).relativeSpec ⟶ Z) ≃
      {f : A.relativeSpec ⟶ Z // ∀ g : G, relativeSpecMap (ρ g).asIso.hom ≫ f = f} :=
  ⟨fun h ↦ ⟨(invariantSubalgebraPresheaf ρ).relativeSpecπ ≫ h, fun g ↦ by
      rw [relativeSpecMap_invariantSubalgebraPresheaf_relativeSpecπ_assoc]⟩,
    fun f ↦ invariantQuotientDesc f.1 f.2, fun h ↦ invariantQuotientDesc_relativeSpecπ_comp h,
    fun f ↦ Subtype.ext (relativeSpecπ_invariantQuotientDesc f.1 f.2)⟩

/-- Unfolding lemma for `invariantQuotientHomEquiv`. -/
theorem invariantQuotientHomEquiv_def (ρ : G →* Aut A) {Z : Scheme.{u}} :
    (invariantQuotientHomEquiv ρ : ((invariantSubalgebraPresheaf ρ).relativeSpec ⟶ Z) ≃ _) =
      ⟨fun h ↦ ⟨(invariantSubalgebraPresheaf ρ).relativeSpecπ ≫ h, fun g ↦ by
          rw [relativeSpecMap_invariantSubalgebraPresheaf_relativeSpecπ_assoc]⟩,
        fun f ↦ invariantQuotientDesc f.1 f.2, fun h ↦ invariantQuotientDesc_relativeSpecπ_comp h,
        fun f ↦ Subtype.ext (relativeSpecπ_invariantQuotientDesc f.1 f.2)⟩ := (rfl)

/-- Underlying morphism of `invariantQuotientHomEquiv ρ h`. -/
@[simp, grind =] theorem invariantQuotientHomEquiv_apply_coe (ρ : G →* Aut A) {Z : Scheme.{u}}
    (h : (invariantSubalgebraPresheaf ρ).relativeSpec ⟶ Z) :
    (invariantQuotientHomEquiv ρ h : A.relativeSpec ⟶ Z) =
      (invariantSubalgebraPresheaf ρ).relativeSpecπ ≫ h := (rfl)

/-- Inverse of `invariantQuotientHomEquiv ρ` is given by `invariantQuotientDesc`. -/
@[simp, grind =] theorem invariantQuotientHomEquiv_symm_apply (ρ : G →* Aut A) {Z : Scheme.{u}}
    (f : {f : A.relativeSpec ⟶ Z // ∀ g : G, relativeSpecMap (ρ g).asIso.hom ≫ f = f}) :
    (invariantQuotientHomEquiv ρ).symm f = invariantQuotientDesc f.1 f.2 := (rfl)

end RelativeFunctoriality

/-! ### Relative--Glued comparison isomorphism and fppf sheaf descent -/

section RelativeAction
variable {S : Scheme.{u}} {A : CommMon S.Modules} [A.X.IsQuasicoherent] {G : Type v} [Group G]
  (ρ : G →* Aut A)

/-- The scheme action `G →* Aut A.relativeSpec` via `g ↦ relativeSpecMap (ρ g⁻¹).asIso.hom`. -/
def relativeSpecAutAction : G →* Aut A.relativeSpec where
  toFun g := .of
    { hom := relativeSpecMap (ρ g⁻¹).asIso.hom, inv := relativeSpecMap (ρ g).asIso.hom
      hom_inv_id := by rw [← relativeSpecMap_comp, ← Iso.trans_hom, ← Aut.mul_asIso, ← map_mul,
        inv_mul_cancel, map_one, Aut.one_asIso, Iso.refl_hom, relativeSpecMap_id]
      inv_hom_id := by rw [← relativeSpecMap_comp, ← Iso.trans_hom, ← Aut.mul_asIso, ← map_mul,
        mul_inv_cancel, map_one, Aut.one_asIso, Iso.refl_hom, relativeSpecMap_id] }
  map_one' := Aut.ext <| Iso.ext <| by change relativeSpecMap (ρ 1⁻¹).asIso.hom = _; simp
  map_mul' g k := Aut.ext <| Iso.ext <| by
    change relativeSpecMap (ρ (g * k)⁻¹).asIso.hom = _ ≫ _
    rw [mul_inv_rev, map_mul, Aut.mul_asIso, Iso.trans_hom, relativeSpecMap_comp]

/-- Forward morphism of `(relativeSpecAutAction ρ g).asIso` is `relativeSpecMap (ρ g⁻¹)`. -/
@[simp] theorem relativeSpecAutAction_asIso_hom (g : G) :
    (relativeSpecAutAction ρ g).asIso.hom = relativeSpecMap (ρ g⁻¹).asIso.hom := (rfl)

/-- Inverse morphism of `(relativeSpecAutAction ρ g).asIso` is `relativeSpecMap (ρ g)`. -/
@[simp] theorem relativeSpecAutAction_asIso_inv (g : G) :
    (relativeSpecAutAction ρ g).asIso.inv = relativeSpecMap (ρ g).asIso.hom := (rfl)

/-- Every `relativeSpecAutAction ρ` over `S` admits a `G`-invariant affine open cover. -/
theorem hasInvariantAffineCover_relativeSpecAutAction :
    TauCeti.InvariantQuotient.HasInvariantAffineCover (relativeSpecAutAction ρ) :=
  TauCeti.InvariantQuotient.hasInvariantAffineCover_of_isAffineHom A.relativeSpecToBase fun g ↦ by
    rw [relativeSpecAutAction_asIso_hom, relativeSpecMap_relativeSpecToBase]

end RelativeAction
section RelativeComparisonAndFppf
variable {S : Scheme.{u}} {A : CommMon S.Modules} [A.X.IsQuasicoherent] {G : Type v} [Group G]
  [Finite G]

/-- **Relative--Glued comparison isomorphism** for `ρ : G →* Aut A` over `S`. -/
def relativeQuotientIsoGlued (ρ : G →* Aut A) :
    (invariantSubalgebraPresheaf ρ).relativeSpec ≅
      TauCeti.InvariantQuotient.quotient (relativeSpecAutAction ρ) where
  hom := invariantQuotientDesc
    (TauCeti.InvariantQuotient.projection (relativeSpecAutAction ρ)
      (hasInvariantAffineCover_relativeSpecAutAction ρ)) fun g ↦ by
    have h := TauCeti.InvariantQuotient.asIso_hom_projection
      (hasInvariantAffineCover_relativeSpecAutAction ρ) g⁻¹
    rwa [relativeSpecAutAction_asIso_hom, inv_inv] at h
  inv := TauCeti.InvariantQuotient.desc (relativeSpecAutAction ρ)
    (invariantSubalgebraPresheaf ρ).relativeSpecπ fun g ↦ by
    rw [relativeSpecAutAction_asIso_hom, relativeSpecMap_invariantSubalgebraPresheaf_relativeSpecπ]
  hom_inv_id := invariantQuotient_hom_ext <| by
    rw [← Category.assoc, relativeSpecπ_invariantQuotientDesc,
      TauCeti.InvariantQuotient.projection_desc, Category.comp_id]
  inv_hom_id := TauCeti.InvariantQuotient.hom_ext
      (hasInvariantAffineCover_relativeSpecAutAction ρ) <| by
    rw [← Category.assoc, TauCeti.InvariantQuotient.projection_desc,
      relativeSpecπ_invariantQuotientDesc, Category.comp_id]

/-- Compatibility of `(relativeQuotientIsoGlued ρ).hom` with quotient projections. -/
@[reassoc (attr := simp)]
theorem relativeSpecπ_relativeQuotientIsoGlued_hom (ρ : G →* Aut A) :
    (invariantSubalgebraPresheaf ρ).relativeSpecπ ≫ (relativeQuotientIsoGlued ρ).hom =
      TauCeti.InvariantQuotient.projection (relativeSpecAutAction ρ)
        (hasInvariantAffineCover_relativeSpecAutAction ρ) := relativeSpecπ_invariantQuotientDesc _ _

/-- Compatibility of `(relativeQuotientIsoGlued ρ).inv` with quotient projections. -/
@[reassoc (attr := simp)]
theorem projection_relativeQuotientIsoGlued_inv (ρ : G →* Aut A)
    (hσ : TauCeti.InvariantQuotient.HasInvariantAffineCover (relativeSpecAutAction ρ) :=
      hasInvariantAffineCover_relativeSpecAutAction ρ) :
    TauCeti.InvariantQuotient.projection (relativeSpecAutAction ρ) hσ ≫
      (relativeQuotientIsoGlued ρ).inv = (invariantSubalgebraPresheaf ρ).relativeSpecπ :=
  TauCeti.InvariantQuotient.projection_desc hσ _ _

section FreeRelative
variable {ρ : G →* Aut A}
  (hG : ∀ (U : S.affineOpens) (g : G), g ≠ 1 →
    Ideal.span (Set.range fun x : Γ(A.X, U) ↦ sectionsAlgHom (ρ g).asIso.hom U x - x) = ⊤)

include hG

/-- **Universal fppf sheaf descent for free relative finite-group quotients.** -/
theorem existsUnique_invariantQuotient_fppfYoneda_comp_eq {F : Sheaf Scheme.fppfTopology (Type u)}
    (f : Scheme.fppfTopology.yoneda.obj A.relativeSpec ⟶ F)
    (hf : ∀ g : G, Scheme.fppfTopology.yoneda.map (relativeSpecMap (ρ g).asIso.hom) ≫ f = f) :
    ∃! l : Scheme.fppfTopology.yoneda.obj (invariantSubalgebraPresheaf ρ).relativeSpec ⟶ F,
      Scheme.fppfTopology.yoneda.map (invariantSubalgebraPresheaf ρ).relativeSpecπ ≫ l = f := by
  let _ := Fintype.ofFinite G
  refine Cofork.IsColimit.existsUnique (isColimitInvariantQuotientFppfYonedaCofork hG) f ?_
  have hsep : Presieve.IsSeparatedFor F.obj
      (Presieve.ofArrows _ (Sigma.ι fun _ : G ↦ A.relativeSpec)) :=
    (((isSheaf_iff_isSheaf_of_type _ _).mp F.property).isSheafFor _
      (Precoverage.generate_mem_toGrothendieck (Scheme.zariskiPrecoverage_le_fppfPrecoverage _
        (sigmaOpenCover _).mem₀))).isSeparatedFor
  apply Scheme.fppfTopology.yonedaEquiv.injective
  rw [← GrothendieckTopology.yonedaEquiv_naturality, ← GrothendieckTopology.yonedaEquiv_naturality]
  refine hsep.ext fun Z i ⟨g⟩ ↦ ?_
  simp only [← Functor.map_comp_apply, ← op_comp, Sigma.ι_comp_desc, op_id, Functor.map_id_apply]
  rw [GrothendieckTopology.yonedaEquiv_naturality, hf]

/-- For a free relative finite-group action, `yoneda.map` of `relativeSpecπ` is an étale atlas. -/
theorem etaleAtlas_yoneda_relativeSpecπ_of_free : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas
    (yoneda.map (invariantSubalgebraPresheaf ρ).relativeSpecπ) :=
  (TauCeti.AlgebraicGeometry.Spaces.etaleAtlas_yoneda_map_iff _).mpr
    ⟨etale_invariantSubalgebraPresheaf_relativeSpecπ_of_free hG, inferInstance⟩

end FreeRelative
end RelativeComparisonAndFppf
end
end PaperLib.CategoryTheory.CommMon
