module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Fppf
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine

/-!
# Section Splitting, Change of Rigidification, and Functoriality of Relative Picard

For `f : X ⟶ S` and `T : Over S` with `X_T = T ×_S X`, the relative Picard presheaf sends `T` to
`Pic(X_T) / p_T^* Pic(T)`. This file establishes:

1. **Contravariant functoriality (`def:ag-pf-relative-map`(a), `thm:ag-pf-change-section`(c))**: an
   `S`-morphism `h : X' ⟶ X` (`h ≫ f = f'`) induces `baseChangeHom` and pullbacks
   `relativePicardPresheafMap`, `relativePicardAddPresheafMap`, `relativePicardFppfSheafMap`, and
   `rigidifiedPicardFunctorMap`, with `relativePicardPresheaf f` trivial when `[IsIso f]`.
2. **Section splitting (`def:ag-pf-relative-map`(b), `prop:ag-pf-section-splitting`)**: a section
   `x₀ : S ⟶ X` splits `p_T^*`, normalizes classes into `ker(x_{0,T}^*)` (`sectionNormalizeHom`),
   identifies `ker(x_{0,T}^*) ≃* Pic_{X/S}(T)` (`sectionKerMulEquivRelativePicard`), and gives a
   natural decomposition `Pic(X_T) ≃* Pic(T) × Pic_{X/S}(T)` (`picardBaseChangeSplitMulEquiv`).
3. **Change of section and local-ring points (`thm:ag-pf-change-section`(a,b,d))**: two sections
   `x₀, x₁` of `f` are related by a unique comparison-compatible natural isomorphism
   `changeSectionIso` twisting `[L]` by `p_T^*([x_{1,T}^* L]⁻¹)` and satisfying the cocycle laws;
   over local rings and fields `p_T^* Pic(T)` vanishes (`relativePicardLocalRingMulEquiv`,
   `relativePicardSpecFieldMulEquiv`), yielding a nontrivial witness on `ℙ¹_ℚ`.

## Main declarations

* `TauCeti.AlgebraicGeometry.baseChangeHom`, `TauCeti.AlgebraicGeometry.relativePicardPresheafMap`,
  `TauCeti.AlgebraicGeometry.relativePicardAddPresheafMap`,
  `TauCeti.AlgebraicGeometry.relativePicardFppfSheafMap`,
  `TauCeti.AlgebraicGeometry.rigidifiedPicardFunctorMap`: contravariant functoriality in
  `S`-morphisms.
* `TauCeti.AlgebraicGeometry.sectionNormalizeHom`,
  `TauCeti.AlgebraicGeometry.sectionKerMulEquivRelativePicard`,
  `TauCeti.AlgebraicGeometry.picardBaseChangeSplitMulEquiv`: section normalization and natural split
  decomposition of `Pic(X_T)`.
* `TauCeti.AlgebraicGeometry.changeSectionIso`,
  `TauCeti.AlgebraicGeometry.toLineBundleClass_changeSectionIso_hom_app_apply`: unique
  change-of-section isomorphism, twist formula, and cocycle laws.
* `TauCeti.AlgebraicGeometry.relativePicardLocalRingMulEquiv`,
  `TauCeti.AlgebraicGeometry.relativePicardSpecFieldMulEquiv`,
  `TauCeti.AlgebraicGeometry.subsingleton_relativePicardPresheaf_obj_of_isIso`: local-ring/field
  evaluations and isomorphism triviality.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

/-! ### Contravariant functoriality in `S`-morphisms -/

section BaseChangeHom

variable {S X X' X'' : Scheme.{u}}

/-- Given `S`-schemes `f : X ⟶ S` and `f' : X' ⟶ S` and `h : X' ⟶ X` satisfying `h ≫ f = f'`, the
base-changed morphism `𝟙_T ×_S h : T ×_S X' ⟶ T ×_S X` for an `S`-scheme `T`. -/
def baseChangeHom (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f') (T : Over S) :
    pullback T.hom f' ⟶ pullback T.hom f :=
  pullback.map T.hom f' T.hom f (𝟙 T.left) h (𝟙 S) (by simp) (by simp [wh])

/-- Explicit `pullback.map` presentation of `baseChangeHom`. -/
lemma baseChangeHom_def (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f') (T : Over S) :
    baseChangeHom f f' h wh T =
      pullback.map T.hom f' T.hom f (𝟙 T.left) h (𝟙 S)
        (by rw [Category.id_comp, Category.comp_id]) (by rw [Category.comp_id, wh]) := by rfl

/-- `baseChangeHom` commutes with the first projections to `T`. -/
@[reassoc (attr := simp), grind =]
lemma baseChangeHom_fst (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f') (T : Over S) :
    baseChangeHom f f' h wh T ≫ pullback.fst T.hom f = pullback.fst T.hom f' := by
  simp [baseChangeHom]

/-- `baseChangeHom` intertwines the second projections with `h : X' ⟶ X`. -/
@[reassoc (attr := simp), grind =]
lemma baseChangeHom_snd (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f') (T : Over S) :
    baseChangeHom f f' h wh T ≫ pullback.snd T.hom f = pullback.snd T.hom f' ≫ h := by
  simp [baseChangeHom]

/-- Base-changing the identity `S`-morphism `𝟙 X` gives the identity on `T ×_S X`. -/
@[simp, grind =]
lemma baseChangeHom_id (f : X ⟶ S) (wh : 𝟙 X ≫ f = f) (T : Over S) :
    baseChangeHom f f (𝟙 X) wh T = 𝟙 (pullback T.hom f) := by
  apply pullback.hom_ext <;> simp

/-- Base-changing a composite `h' ≫ h` of `S`-morphisms commutes with composition. -/
@[reassoc (attr := simp), grind =]
lemma baseChangeHom_comp (f : X ⟶ S) (f' : X' ⟶ S) (f'' : X'' ⟶ S)
    (h : X' ⟶ X) (wh : h ≫ f = f') (h' : X'' ⟶ X') (wh' : h' ≫ f' = f'') (T : Over S) :
    baseChangeHom f' f'' h' wh' T ≫ baseChangeHom f f' h wh T =
      baseChangeHom f f'' (h' ≫ h) (by rw [Category.assoc, wh, wh']) T := by
  apply pullback.hom_ext <;> simp

/-- `baseChangeHom` is natural with respect to `S`-morphisms `φ : T' ⟶ T` of test schemes. -/
@[reassoc]
lemma pullback_map_comp_baseChangeHom (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f')
    {T' T : Over S} (φ : T' ⟶ T) :
    ((Over.pullback f').map φ).left ≫ baseChangeHom f f' h wh T =
      baseChangeHom f f' h wh T' ≫ ((Over.pullback f).map φ).left := by
  apply pullback.hom_ext <;> simp

/-- Pullback along `baseChangeHom` maps `p_T^* Pic(T)` into `(p'_T)^* Pic(T)`. -/
lemma range_pullbackHom_fst_le_comap_baseChangeHom (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X)
    (wh : h ≫ f = f') (T : Over S) :
    (LineBundleClass.pullbackHom (pullback.fst T.hom f)).range ≤
      (LineBundleClass.pullbackHom (pullback.fst T.hom f')).range.comap
        (LineBundleClass.pullbackHom (baseChangeHom f f' h wh T)) := by
  rintro _ ⟨b, rfl⟩
  exact ⟨b, by rw [← MonoidHom.comp_apply, LineBundleClass.pullbackHom_comp, baseChangeHom_fst]⟩

private lemma relativePicardPresheafMap_naturality_mk (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X)
    (wh : h ≫ f = f') {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (a : LineBundleClass (pullback T.unop.hom f)) :
    QuotientGroup.map _ _ (LineBundleClass.pullbackHom (baseChangeHom f f' h wh T'.unop))
        (range_pullbackHom_fst_le_comap_baseChangeHom f f' h wh T'.unop)
        ((relativePicardPresheaf f).map φ (QuotientGroup.mk a)) =
      (relativePicardPresheaf f').map φ
        (QuotientGroup.map _ _ (LineBundleClass.pullbackHom (baseChangeHom f f' h wh T.unop))
          (range_pullbackHom_fst_le_comap_baseChangeHom f f' h wh T.unop)
          (QuotientGroup.mk a)) := by
  rw [relativePicardPresheaf_map_mk, QuotientGroup.map_mk, QuotientGroup.map_mk,
    LineBundleClass.pullbackHom_apply, LineBundleClass.pullbackHom_apply,
    relativePicardPresheaf_map_mk, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
    pullback_map_comp_baseChangeHom]

/-- The **contravariant relative Picard presheaf morphism** induced by an `S`-morphism
`h : X' ⟶ X` (`h ≫ f = f'`), sending `[a] ∈ Pic_{X/S}(T)` to `[h_T^* a] ∈ Pic_{X'/S}(T)`. -/
def relativePicardPresheafMap (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f') :
    relativePicardPresheaf f ⟶ relativePicardPresheaf f' where
  app T := CommGrpCat.ofHom <| QuotientGroup.map _ _
    (LineBundleClass.pullbackHom (baseChangeHom f f' h wh T.unop))
    (range_pullbackHom_fst_le_comap_baseChangeHom f f' h wh T.unop)
  naturality T T' φ := by
    ext c; obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    exact relativePicardPresheafMap_naturality_mk f f' h wh φ a

/-- Componentwise `QuotientGroup.map` formula for `relativePicardPresheafMap`. -/
lemma relativePicardPresheafMap_def (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f')
    (T : (Over S)ᵒᵖ) :
    (relativePicardPresheafMap f f' h wh).app T =
      CommGrpCat.ofHom (QuotientGroup.map _ _
        (LineBundleClass.pullbackHom (baseChangeHom f f' h wh T.unop))
        (range_pullbackHom_fst_le_comap_baseChangeHom f f' h wh T.unop)) := by rfl

/-- `relativePicardPresheafMap` acts on `[a]` by pullback along `baseChangeHom`. -/
@[simp, grind =]
lemma relativePicardPresheafMap_app_mk (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f')
    (T : (Over S)ᵒᵖ) (a : LineBundleClass (pullback T.unop.hom f)) :
    (relativePicardPresheafMap f f' h wh).app T (QuotientGroup.mk a) =
      QuotientGroup.mk (LineBundleClass.pullback (baseChangeHom f f' h wh T.unop) a) :=
  (QuotientGroup.map_mk _ _ _ (range_pullbackHom_fst_le_comap_baseChangeHom f f' h wh T.unop)
    a).trans (by rw [LineBundleClass.pullbackHom_apply])

/-- The **contravariant additive relative Picard presheaf morphism** induced by `h : X' ⟶ X`
(`h ≫ f = f'`). -/
def relativePicardAddPresheafMap (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f') :
    relativePicardAddPresheaf f ⟶ relativePicardAddPresheaf f' :=
  eqToHom (relativePicardAddPresheaf_eq f) ≫
    Functor.whiskerRight (relativePicardPresheafMap f f' h wh) CommGrpCat.toAddCommGrp ≫
    eqToHom (relativePicardAddPresheaf_eq f').symm

/-- Presentation of `relativePicardAddPresheafMap` via `CommGrpCat.toAddCommGrp` whiskering. -/
lemma relativePicardAddPresheafMap_def (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f') :
    relativePicardAddPresheafMap f f' h wh =
      eqToHom (relativePicardAddPresheaf_eq f) ≫
        Functor.whiskerRight (relativePicardPresheafMap f f' h wh) CommGrpCat.toAddCommGrp ≫
        eqToHom (relativePicardAddPresheaf_eq f').symm := by rfl

/-- The **contravariant fppf relative Picard sheaf morphism** induced by `h : X' ⟶ X`
(`h ≫ f = f'`), defined via `relativePicardFppfSheafHomEquiv`. -/
def relativePicardFppfSheafMap (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f') :
    relativePicardFppfSheaf f ⟶ relativePicardFppfSheaf f' :=
  (relativePicardFppfSheafHomEquiv f (relativePicardFppfSheaf f')).symm
    (relativePicardAddPresheafMap f f' h wh ≫ relativePicardToFppfSheaf f')

/-- Characterization of `relativePicardFppfSheafMap` via `relativePicardFppfSheafHomEquiv`. -/
lemma relativePicardFppfSheafMap_def (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f') :
    relativePicardFppfSheafMap f f' h wh =
      (relativePicardFppfSheafHomEquiv f (relativePicardFppfSheaf f')).symm
        (relativePicardAddPresheafMap f f' h wh ≫ relativePicardToFppfSheaf f') := by rfl

/-- Sheafification intertwines `relativePicardAddPresheafMap` and `relativePicardFppfSheafMap`. -/
@[reassoc (attr := simp), grind =]
lemma relativePicardToFppfSheaf_comp_relativePicardFppfSheafMap_hom
    (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f') :
    relativePicardToFppfSheaf f ≫ (relativePicardFppfSheafMap f f' h wh).hom =
      relativePicardAddPresheafMap f f' h wh ≫ relativePicardToFppfSheaf f' := by
  rw [relativePicardFppfSheafMap]
  simpa only [relativePicardFppfSheafHomEquiv_apply] using
    (relativePicardFppfSheafHomEquiv f (relativePicardFppfSheaf f')).apply_symm_apply
      (relativePicardAddPresheafMap f f' h wh ≫ relativePicardToFppfSheaf f')

end BaseChangeHom

/-! ### Section normalization and split exact decomposition of `Pic(X_T)` -/

section SectionSplitting

variable {S X : Scheme.{u}} (f : X ⟶ S) (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)

/-- Pullback along `x_{0,T}` is a left inverse to `p_T^*` on `LineBundleClass`. -/
@[grind =]
lemma pullback_baseChangeSection_pullback_fst (T : Over S) (b : LineBundleClass T.left) :
    LineBundleClass.pullback (baseChangeSection f x₀ hx₀ T)
        (LineBundleClass.pullback (pullback.fst T.hom f) b) = b := by
  rw [LineBundleClass.pullback_comp, baseChangeSection_fst, LineBundleClass.pullback_id]

/-- `LineBundleClass.pullback (baseChangeSection f x₀ hx₀ T)` is a left inverse to `p_T^*`. -/
lemma leftInverse_pullback_baseChangeSection_pullback_fst (T : Over S) :
    Function.LeftInverse (LineBundleClass.pullback (baseChangeSection f x₀ hx₀ T))
      (LineBundleClass.pullback (pullback.fst T.hom f)) :=
  pullback_baseChangeSection_pullback_fst f x₀ hx₀ T

include hx₀ in
/-- When `f : X ⟶ S` admits a section `x₀`, pullback `p_T^* : Pic(T) →* Pic(X_T)` along the first
projection is injective for every `S`-scheme `T`. -/
theorem pullbackHom_fst_injective_of_section (T : Over S) :
    Function.Injective (LineBundleClass.pullbackHom (pullback.fst T.hom f)) :=
  Function.LeftInverse.injective
    (g := LineBundleClass.pullbackHom (baseChangeSection f x₀ hx₀ T)) fun b ↦ by simp

/-- Twisting `a ∈ Pic(X_T)` by `(p_T^* (x_{0,T}^* a))⁻¹` lands in `ker(x_{0,T}^*)`. -/
lemma mul_inv_pullback_mem_ker_baseChangeSection (T : Over S)
    (a : LineBundleClass (pullback T.hom f)) :
    a * (LineBundleClass.pullback (pullback.fst T.hom f)
      (LineBundleClass.pullback (baseChangeSection f x₀ hx₀ T) a))⁻¹ ∈
      (LineBundleClass.pullbackHom (baseChangeSection f x₀ hx₀ T)).ker := by
  rw [MonoidHom.mem_ker, LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_mul,
    LineBundleClass.pullback_inv, pullback_baseChangeSection_pullback_fst, mul_inv_cancel]

/-- The **section-normalization homomorphism** `ν_{x₀,T} : Pic(X_T) →* ker(x_{0,T}^*)` associated
to a section `x₀` of `f : X ⟶ S`, sending `a` to `a * (p_T^* (x_{0,T}^* a))⁻¹`. -/
def sectionNormalizeHom (T : Over S) :
    LineBundleClass (pullback T.hom f) →*
      (LineBundleClass.pullbackHom (baseChangeSection f x₀ hx₀ T)).ker where
  toFun a :=
    ⟨a * (LineBundleClass.pullback (pullback.fst T.hom f)
      (LineBundleClass.pullback (baseChangeSection f x₀ hx₀ T) a))⁻¹,
      mul_inv_pullback_mem_ker_baseChangeSection f x₀ hx₀ T a⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a₁ a₂ := Subtype.ext <| by
    simp only [LineBundleClass.pullback_mul, mul_inv, Subgroup.coe_mul]
    exact (mul_mul_mul_comm a₁ _ a₂ _).symm

/-- Explicit subtype formula for `sectionNormalizeHom`. -/
lemma sectionNormalizeHom_def (T : Over S) (a : LineBundleClass (pullback T.hom f)) :
    sectionNormalizeHom f x₀ hx₀ T a =
      ⟨a * (LineBundleClass.pullback (pullback.fst T.hom f)
        (LineBundleClass.pullback (baseChangeSection f x₀ hx₀ T) a))⁻¹,
        mul_inv_pullback_mem_ker_baseChangeSection f x₀ hx₀ T a⟩ := by rfl

/-- Underlying line-bundle class of `sectionNormalizeHom f x₀ hx₀ T a`. -/
@[simp, grind =]
lemma coe_sectionNormalizeHom_apply (T : Over S) (a : LineBundleClass (pullback T.hom f)) :
    (sectionNormalizeHom f x₀ hx₀ T a : LineBundleClass (pullback T.hom f)) =
      a * (LineBundleClass.pullback (pullback.fst T.hom f)
        (LineBundleClass.pullback (baseChangeSection f x₀ hx₀ T) a))⁻¹ := by rfl

/-- `sectionNormalizeHom` kills every line-bundle class pulled back from `T`. -/
@[simp, grind =]
lemma sectionNormalizeHom_pullback_fst (T : Over S) (b : LineBundleClass T.left) :
    sectionNormalizeHom f x₀ hx₀ T (LineBundleClass.pullback (pullback.fst T.hom f) b) = 1 :=
  Subtype.ext (by simp)

/-- `sectionNormalizeHom` fixes classes already trivialized along `x_{0,T}`. -/
@[simp, grind =]
lemma sectionNormalizeHom_of_mem_ker (T : Over S) {k : LineBundleClass (pullback T.hom f)}
    (hk : k ∈ (LineBundleClass.pullbackHom (baseChangeSection f x₀ hx₀ T)).ker) :
    sectionNormalizeHom f x₀ hx₀ T k = ⟨k, hk⟩ := by
  apply Subtype.ext
  have hk' : LineBundleClass.pullback (baseChangeSection f x₀ hx₀ T) k = 1 := by
    simpa only [MonoidHom.mem_ker, LineBundleClass.pullbackHom_apply] using hk
  simp [hk']

/-- `sectionNormalizeHom f x₀ hx₀ T a` represents the same relative Picard coset as `a`. -/
@[grind =]
lemma mk_coe_sectionNormalizeHom (T : Over S) (a : LineBundleClass (pullback T.hom f)) :
    (QuotientGroup.mk (sectionNormalizeHom f x₀ hx₀ T a : LineBundleClass (pullback T.hom f)) :
      (relativePicardPresheaf f).obj (Opposite.op T)) = QuotientGroup.mk a := by
  have hmk : QuotientGroup.mk (s := (LineBundleClass.pullbackHom (pullback.fst T.hom f)).range)
      (LineBundleClass.pullback (pullback.fst T.hom f)
        (LineBundleClass.pullback (baseChangeSection f x₀ hx₀ T) a)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨_, LineBundleClass.pullbackHom_apply _ _⟩
  change QuotientGroup.mk (s := (LineBundleClass.pullbackHom (pullback.fst T.hom f)).range)
      (sectionNormalizeHom f x₀ hx₀ T a : LineBundleClass (pullback T.hom f)) = QuotientGroup.mk a
  rw [coe_sectionNormalizeHom_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hmk, inv_one,
    mul_one]

private lemma range_pullbackHom_fst_le_ker_sectionNormalizeHom (T : Over S) :
    (LineBundleClass.pullbackHom (pullback.fst T.hom f)).range ≤
      (sectionNormalizeHom f x₀ hx₀ T).ker := by
  rintro _ ⟨b, rfl⟩
  rw [MonoidHom.mem_ker, LineBundleClass.pullbackHom_apply, sectionNormalizeHom_pullback_fst]

/-- **Kernel presentation of the relative Picard presheaf.** For a section `x₀` of `f : X ⟶ S` and
`T : Over S`, the quotient map `Pic(X_T) → Pic(X_T) / p_T^* Pic(T)` restricts to a group isomorphism
`ker(x_{0,T}^*) ≃* (relativePicardPresheaf f).obj (Opposite.op T)` with inverse descended from
`sectionNormalizeHom f x₀ hx₀ T`. -/
def sectionKerMulEquivRelativePicard (T : Over S) :
    (LineBundleClass.pullbackHom (baseChangeSection f x₀ hx₀ T)).ker ≃*
      (relativePicardPresheaf f).obj (Opposite.op T) where
  toFun k := QuotientGroup.mk k.1
  invFun := QuotientGroup.lift (LineBundleClass.pullbackHom (pullback.fst T.hom f)).range
    (sectionNormalizeHom f x₀ hx₀ T)
    (fun _ hu ↦ range_pullbackHom_fst_le_ker_sectionNormalizeHom f x₀ hx₀ T hu)
  left_inv k := sectionNormalizeHom_of_mem_ker f x₀ hx₀ T k.2
  right_inv c := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    exact mk_coe_sectionNormalizeHom f x₀ hx₀ T a
  map_mul' _ _ := rfl

/-- Underlying group homomorphism of `sectionKerMulEquivRelativePicard`. -/
lemma sectionKerMulEquivRelativePicard_def (T : Over S) :
    (sectionKerMulEquivRelativePicard f x₀ hx₀ T).toMonoidHom =
      (QuotientGroup.mk' (LineBundleClass.pullbackHom (pullback.fst T.hom f)).range).comp
        (LineBundleClass.pullbackHom (baseChangeSection f x₀ hx₀ T)).ker.subtype := by rfl

/-- `sectionKerMulEquivRelativePicard` maps `k ∈ ker(x_{0,T}^*)` to its relative coset. -/
@[simp, grind =]
lemma sectionKerMulEquivRelativePicard_apply (T : Over S)
    (k : (LineBundleClass.pullbackHom (baseChangeSection f x₀ hx₀ T)).ker) :
    sectionKerMulEquivRelativePicard f x₀ hx₀ T k =
      (QuotientGroup.mk (k : LineBundleClass (pullback T.hom f)) :
        (relativePicardPresheaf f).obj (Opposite.op T)) := by rfl

/-- `(sectionKerMulEquivRelativePicard _).symm` sends `[a]` to `sectionNormalizeHom _ a`. -/
@[simp, grind =]
lemma sectionKerMulEquivRelativePicard_symm_mk (T : Over S)
    (a : LineBundleClass (pullback T.hom f)) :
    (sectionKerMulEquivRelativePicard f x₀ hx₀ T).symm
        (QuotientGroup.mk (s := (LineBundleClass.pullbackHom (pullback.fst T.hom f)).range) a) =
      sectionNormalizeHom f x₀ hx₀ T a := by rfl

/-- **Split exact decomposition of `Pic(X_T)` along a section.** Every line-bundle class on
`X_T = T ×_S X` decomposes uniquely into its restriction along `x_{0,T}` in `Pic(T)` and its
vertical coset in `(relativePicardPresheaf f).obj (Opposite.op T)`. -/
def picardBaseChangeSplitMulEquiv (T : Over S) :
    LineBundleClass (pullback T.hom f) ≃*
      LineBundleClass T.left × (relativePicardPresheaf f).obj (Opposite.op T) where
  toFun a :=
    (LineBundleClass.pullback (baseChangeSection f x₀ hx₀ T) a,
      (QuotientGroup.mk a : (relativePicardPresheaf f).obj (Opposite.op T)))
  invFun bc :=
    LineBundleClass.pullback (pullback.fst T.hom f) bc.1 *
      ((sectionKerMulEquivRelativePicard f x₀ hx₀ T).symm bc.2 :
        LineBundleClass (pullback T.hom f))
  left_inv a := by
    change LineBundleClass.pullback (pullback.fst T.hom f)
        (LineBundleClass.pullback (baseChangeSection f x₀ hx₀ T) a) *
      (sectionNormalizeHom f x₀ hx₀ T a : LineBundleClass (pullback T.hom f)) = a
    rw [coe_sectionNormalizeHom_apply, mul_comm, inv_mul_cancel_right]
  right_inv := fun ⟨b, c⟩ ↦ by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    let k := sectionNormalizeHom f x₀ hx₀ T a
    have hk : LineBundleClass.pullback (baseChangeSection f x₀ hx₀ T) k.1 = 1 := by
      simpa only [MonoidHom.mem_ker, LineBundleClass.pullbackHom_apply] using k.2
    have hmk_fst : (QuotientGroup.mk (s :=
        (LineBundleClass.pullbackHom (pullback.fst T.hom f)).range)
        (LineBundleClass.pullback (pullback.fst T.hom f) b)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨b, LineBundleClass.pullbackHom_apply _ b⟩
    refine Prod.ext ?_ ?_
    · change LineBundleClass.pullback (baseChangeSection f x₀ hx₀ T)
          (LineBundleClass.pullback (pullback.fst T.hom f) b * k.1) = b
      rw [LineBundleClass.pullback_mul, pullback_baseChangeSection_pullback_fst, hk, mul_one]
    · change QuotientGroup.mk (s := (LineBundleClass.pullbackHom (pullback.fst T.hom f)).range)
          (LineBundleClass.pullback (pullback.fst T.hom f) b * k.1) = QuotientGroup.mk a
      rw [QuotientGroup.mk_mul, hmk_fst, one_mul]
      exact mk_coe_sectionNormalizeHom f x₀ hx₀ T a
  map_mul' a₁ a₂ := Prod.ext (LineBundleClass.pullback_mul _ a₁ a₂) rfl

/-- Underlying group homomorphism of `picardBaseChangeSplitMulEquiv`. -/
lemma picardBaseChangeSplitMulEquiv_def (T : Over S) :
    (picardBaseChangeSplitMulEquiv f x₀ hx₀ T).toMonoidHom =
      (LineBundleClass.pullbackHom (baseChangeSection f x₀ hx₀ T)).prod
        (QuotientGroup.mk' (LineBundleClass.pullbackHom (pullback.fst T.hom f)).range :
          LineBundleClass (pullback T.hom f) →*
            (relativePicardPresheaf f).obj (Opposite.op T)) := by
  ext a : 2
  · exact (LineBundleClass.pullbackHom_apply _ a).symm
  · rfl

/-- Forward formula for `picardBaseChangeSplitMulEquiv`. -/
@[simp, grind =]
lemma picardBaseChangeSplitMulEquiv_apply (T : Over S)
    (a : LineBundleClass (pullback T.hom f)) :
    picardBaseChangeSplitMulEquiv f x₀ hx₀ T a =
      (LineBundleClass.pullback (baseChangeSection f x₀ hx₀ T) a,
        (QuotientGroup.mk a : (relativePicardPresheaf f).obj (Opposite.op T))) := by rfl

/-- Inverse formula for `picardBaseChangeSplitMulEquiv`. -/
@[simp, grind =]
lemma picardBaseChangeSplitMulEquiv_symm_apply (T : Over S)
    (bc : LineBundleClass T.left × (relativePicardPresheaf f).obj (Opposite.op T)) :
    (picardBaseChangeSplitMulEquiv f x₀ hx₀ T).symm bc =
      LineBundleClass.pullback (pullback.fst T.hom f) bc.1 *
        ((sectionKerMulEquivRelativePicard f x₀ hx₀ T).symm bc.2 :
          LineBundleClass (pullback T.hom f)) := by rfl

/-- Naturality of `picardBaseChangeSplitMulEquiv` under morphisms `φ : T' ⟶ T` in `Over S`. -/
theorem picardBaseChangeSplitMulEquiv_pullback {T' T : Over S} (φ : T' ⟶ T)
    (a : LineBundleClass (pullback T.hom f)) :
    picardBaseChangeSplitMulEquiv f x₀ hx₀ T'
        (LineBundleClass.pullback ((Over.pullback f).map φ).left a) =
      Prod.map (LineBundleClass.pullback φ.left) ((relativePicardPresheaf f).map φ.op)
        (picardBaseChangeSplitMulEquiv f x₀ hx₀ T a) := by
  rw [picardBaseChangeSplitMulEquiv_apply, picardBaseChangeSplitMulEquiv_apply]
  ext
  · dsimp only [Prod.map]
    rw [LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
      baseChangeSection_comp_pullback_map]
  · dsimp only [Prod.map]
    exact (relativePicardPresheaf_map_mk f φ.op a).symm

/-- Naturality of `(picardBaseChangeSplitMulEquiv f x₀ hx₀ _).symm` under `φ : T' ⟶ T`. -/
theorem picardBaseChangeSplitMulEquiv_symm_map {T' T : Over S} (φ : T' ⟶ T)
    (bc : LineBundleClass T.left × (relativePicardPresheaf f).obj (Opposite.op T)) :
    (picardBaseChangeSplitMulEquiv f x₀ hx₀ T').symm
        (Prod.map (LineBundleClass.pullback φ.left) ((relativePicardPresheaf f).map φ.op) bc) =
      LineBundleClass.pullback ((Over.pullback f).map φ).left
        ((picardBaseChangeSplitMulEquiv f x₀ hx₀ T).symm bc) := by
  apply (picardBaseChangeSplitMulEquiv f x₀ hx₀ T').injective
  rw [MulEquiv.apply_symm_apply, picardBaseChangeSplitMulEquiv_pullback,
    MulEquiv.apply_symm_apply]

end SectionSplitting

/-! ### Change-of-section isomorphism and cocycle coherence -/

section ChangeOfSection

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- For a section `x₀` of `f`, `(rigidifiedPicardFunctorIso f x₀ hx₀).inv` sends `[c]` to the
rigidified class along `x_{0,T}` with underlying class `c * (p_T^* (x_{0,T}^* c))⁻¹`. -/
@[simp, grind =]
lemma toLineBundleClass_rigidifiedPicardFunctorIso_inv_app_mk
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) (T : (Over S)ᵒᵖ)
    (c : LineBundleClass (pullback T.unop.hom f)) :
    RigidifiedLineBundleClass.toLineBundleClass
        ((rigidifiedPicardFunctorIso f x₀ hx₀).inv.app T (QuotientGroup.mk c)) =
      c * (LineBundleClass.pullback (pullback.fst T.unop.hom f)
        (LineBundleClass.pullback (baseChangeSection f x₀ hx₀ T.unop) c))⁻¹ := by
  let r := (rigidifiedPicardFunctorIso f x₀ hx₀).inv.app T (QuotientGroup.mk c)
  have hr_ker : RigidifiedLineBundleClass.toLineBundleClass r ∈
      (LineBundleClass.pullbackHom (baseChangeSection f x₀ hx₀ T.unop)).ker := by
    have hmem := Set.mem_range_self (f := RigidifiedLineBundleClass.toLineBundleClass) r
    rwa [RigidifiedLineBundleClass.range_toLineBundleClass, Set.mem_ofPred_eq,
      ← LineBundleClass.pullbackHom_apply, ← MonoidHom.mem_ker] at hmem
  have hmk : sectionKerMulEquivRelativePicard f x₀ hx₀ T.unop ⟨_, hr_ker⟩ =
      (QuotientGroup.mk c : (relativePicardPresheaf f).obj (Opposite.op T.unop)) :=
    (rigidifiedPicardFunctorIso_hom_app_apply f x₀ hx₀ T r).symm.trans
      ((rigidifiedPicardFunctorIso f x₀ hx₀).inv_hom_id_app_apply T (QuotientGroup.mk c))
  have hsymm := congrArg Subtype.val
    ((sectionKerMulEquivRelativePicard f x₀ hx₀ T.unop).eq_symm_apply.mpr hmk)
  exact hsymm.trans
    (by rw [sectionKerMulEquivRelativePicard_symm_mk, coe_sectionNormalizeHom_apply])

/-- **Change-of-section natural isomorphism** between `rigidifiedPicardFunctor f x₀ hx₀` and
`rigidifiedPicardFunctor f x₁ hx₁` for sections `x₀, x₁ : S ⟶ X` of `f : X ⟶ S`. -/
def changeSectionIso (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) (x₁ : S ⟶ X) (hx₁ : x₁ ≫ f = 𝟙 S) :
    rigidifiedPicardFunctor f x₀ hx₀ ≅ rigidifiedPicardFunctor f x₁ hx₁ :=
  rigidifiedPicardFunctorIso f x₀ hx₀ ≪≫ (rigidifiedPicardFunctorIso f x₁ hx₁).symm

/-- Explicit factorization of `changeSectionIso` through `rigidifiedPicardFunctorIso`. -/
lemma changeSectionIso_def (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) (x₁ : S ⟶ X) (hx₁ : x₁ ≫ f = 𝟙 S) :
    changeSectionIso f x₀ hx₀ x₁ hx₁ =
      rigidifiedPicardFunctorIso f x₀ hx₀ ≪≫ (rigidifiedPicardFunctorIso f x₁ hx₁).symm := by rfl

/-- `changeSectionIso` commutes with `rigidifiedPicardFunctorIso`. -/
@[reassoc (attr := simp), grind =]
theorem changeSectionIso_hom_comp_rigidifiedPicardFunctorIso
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) (x₁ : S ⟶ X) (hx₁ : x₁ ≫ f = 𝟙 S) :
    (changeSectionIso f x₀ hx₀ x₁ hx₁).hom ≫ (rigidifiedPicardFunctorIso f x₁ hx₁).hom =
      (rigidifiedPicardFunctorIso f x₀ hx₀).hom := by simp [changeSectionIso]

/-- **Uniqueness of the change-of-section transformation.** Any natural transformation commuting
with the forgetful comparisons to `relativePicardPresheaf f` equals
`(changeSectionIso f x₀ hx₀ x₁ hx₁).hom`. -/
theorem eq_changeSectionIso_hom_of_comp_rigidifiedPicardFunctorIso
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) (x₁ : S ⟶ X) (hx₁ : x₁ ≫ f = 𝟙 S)
    {τ : rigidifiedPicardFunctor f x₀ hx₀ ⟶ rigidifiedPicardFunctor f x₁ hx₁}
    (hτ : τ ≫ (rigidifiedPicardFunctorIso f x₁ hx₁).hom =
      (rigidifiedPicardFunctorIso f x₀ hx₀).hom) :
    τ = (changeSectionIso f x₀ hx₀ x₁ hx₁).hom :=
  (Iso.eq_comp_inv _).mpr hτ

/-- Compatibility with `rigidifiedPicardFunctorIso` characterizes `changeSectionIso` uniquely. -/
theorem comp_rigidifiedPicardFunctorIso_eq_iff
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) (x₁ : S ⟶ X) (hx₁ : x₁ ≫ f = 𝟙 S)
    {τ : rigidifiedPicardFunctor f x₀ hx₀ ⟶ rigidifiedPicardFunctor f x₁ hx₁} :
    τ ≫ (rigidifiedPicardFunctorIso f x₁ hx₁).hom =
      (rigidifiedPicardFunctorIso f x₀ hx₀).hom ↔
      τ = (changeSectionIso f x₀ hx₀ x₁ hx₁).hom :=
  ⟨eq_changeSectionIso_hom_of_comp_rigidifiedPicardFunctorIso f x₀ hx₀ x₁ hx₁,
    fun h ↦ h ▸ changeSectionIso_hom_comp_rigidifiedPicardFunctorIso f x₀ hx₀ x₁ hx₁⟩

/-- There is a unique natural isomorphism `rigidifiedPicardFunctor f x₀ hx₀ ≅
rigidifiedPicardFunctor f x₁ hx₁` compatible with `rigidifiedPicardFunctorIso`. -/
theorem existsUnique_natIso_comp_rigidifiedPicardFunctorIso
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) (x₁ : S ⟶ X) (hx₁ : x₁ ≫ f = 𝟙 S) :
    ∃! e : rigidifiedPicardFunctor f x₀ hx₀ ≅ rigidifiedPicardFunctor f x₁ hx₁,
      e.hom ≫ (rigidifiedPicardFunctorIso f x₁ hx₁).hom =
        (rigidifiedPicardFunctorIso f x₀ hx₀).hom :=
  ⟨changeSectionIso f x₀ hx₀ x₁ hx₁,
    changeSectionIso_hom_comp_rigidifiedPicardFunctorIso f x₀ hx₀ x₁ hx₁,
    fun _ he ↦ Iso.ext (eq_changeSectionIso_hom_of_comp_rigidifiedPicardFunctorIso
      f x₀ hx₀ x₁ hx₁ he)⟩

/-- **Explicit line-bundle twist formula for `changeSectionIso`.** Changing rigidification from
`x₀` to `x₁` twists the underlying line-bundle class `[L]` on `X_T` by `p_T^*([x_{1,T}^* L]⁻¹)`. -/
@[simp, grind =]
theorem toLineBundleClass_changeSectionIso_hom_app_apply
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) (x₁ : S ⟶ X) (hx₁ : x₁ ≫ f = 𝟙 S)
    (T : (Over S)ᵒᵖ) (a : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T.unop)) :
    RigidifiedLineBundleClass.toLineBundleClass
        ((changeSectionIso f x₀ hx₀ x₁ hx₁).hom.app T a) =
      RigidifiedLineBundleClass.toLineBundleClass a *
        (LineBundleClass.pullback (pullback.fst T.unop.hom f)
          (LineBundleClass.pullback (baseChangeSection f x₁ hx₁ T.unop)
            (RigidifiedLineBundleClass.toLineBundleClass a)))⁻¹ := by
  have happ :
      (changeSectionIso f x₀ hx₀ x₁ hx₁).hom.app T a =
        (rigidifiedPicardFunctorIso f x₁ hx₁).inv.app T
          ((rigidifiedPicardFunctorIso f x₀ hx₀).hom.app T a) := rfl
  rw [happ, rigidifiedPicardFunctorIso_hom_app_apply,
    toLineBundleClass_rigidifiedPicardFunctorIso_inv_app_mk]

/-- Reflexivity cocycle law: changing a section to itself is `Iso.refl`. -/
@[simp, grind =]
theorem changeSectionIso_refl (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) :
    changeSectionIso f x₀ hx₀ x₀ hx₀ = Iso.refl (rigidifiedPicardFunctor f x₀ hx₀) := by
  simp [changeSectionIso]

/-- Transitivity cocycle law: `τ_{x₀,x₁} ≪≫ τ_{x₁,x₂} = τ_{x₀,x₂}` for any three sections of `f`. -/
@[simp, grind =]
theorem changeSectionIso_trans (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)
    (x₁ : S ⟶ X) (hx₁ : x₁ ≫ f = 𝟙 S) (x₂ : S ⟶ X) (hx₂ : x₂ ≫ f = 𝟙 S) :
    changeSectionIso f x₀ hx₀ x₁ hx₁ ≪≫ changeSectionIso f x₁ hx₁ x₂ hx₂ =
      changeSectionIso f x₀ hx₀ x₂ hx₂ := by simp [changeSectionIso]

/-- Morphism-level transitivity cocycle law for `changeSectionIso`. -/
@[reassoc (attr := simp), grind =]
theorem changeSectionIso_hom_comp_changeSectionIso_hom (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)
    (x₁ : S ⟶ X) (hx₁ : x₁ ≫ f = 𝟙 S) (x₂ : S ⟶ X) (hx₂ : x₂ ≫ f = 𝟙 S) :
    (changeSectionIso f x₀ hx₀ x₁ hx₁).hom ≫ (changeSectionIso f x₁ hx₁ x₂ hx₂).hom =
      (changeSectionIso f x₀ hx₀ x₂ hx₂).hom := by simp [changeSectionIso]

/-- Symmetry cocycle law: `(τ_{x₀,x₁}).symm = τ_{x₁,x₀}`. -/
@[simp, grind =]
theorem changeSectionIso_symm
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) (x₁ : S ⟶ X) (hx₁ : x₁ ≫ f = 𝟙 S) :
    (changeSectionIso f x₀ hx₀ x₁ hx₁).symm = changeSectionIso f x₁ hx₁ x₀ hx₀ := by
  simp [changeSectionIso]

/-- Inverse morphism of `changeSectionIso`: `(τ_{x₀,x₁}).inv = (τ_{x₁,x₀}).hom`. -/
@[simp, grind =]
theorem changeSectionIso_inv
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) (x₁ : S ⟶ X) (hx₁ : x₁ ≫ f = 𝟙 S) :
    (changeSectionIso f x₀ hx₀ x₁ hx₁).inv = (changeSectionIso f x₁ hx₁ x₀ hx₀).hom := by
  simp [changeSectionIso]

end ChangeOfSection

/-! ### Functoriality laws, isomorphism invariance, pointed compatibility, and triviality -/

section FunctorialityLaws

variable {S X X' X'' : Scheme.{u}}

private lemma relativePicardPresheafMap_congr_hom (f : X ⟶ S) (f' : X' ⟶ S) {h₁ h₂ : X' ⟶ X}
    (hh : h₁ = h₂) (wh₁ : h₁ ≫ f = f') (wh₂ : h₂ ≫ f = f') :
    relativePicardPresheafMap f f' h₁ wh₁ = relativePicardPresheafMap f f' h₂ wh₂ := by
  subst hh; rfl

/-- Contravariant relative Picard pullback along `𝟙 X` is the identity natural transformation. -/
@[simp, grind =]
theorem relativePicardPresheafMap_id (f : X ⟶ S) (wh : 𝟙 X ≫ f = f) :
    relativePicardPresheafMap f f (𝟙 X) wh = 𝟙 (relativePicardPresheaf f) := by
  ext T c; obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  change (relativePicardPresheafMap f f (𝟙 X) wh).app T (QuotientGroup.mk a) = QuotientGroup.mk a
  rw [relativePicardPresheafMap_app_mk, baseChangeHom_id, LineBundleClass.pullback_id]

/-- Contravariant functoriality of `relativePicardPresheafMap`: `(h' ≫ h)^* = h^* ≫ (h')^*`. -/
@[reassoc (attr := simp), grind =]
theorem relativePicardPresheafMap_comp (f : X ⟶ S) (f' : X' ⟶ S) (f'' : X'' ⟶ S)
    (h : X' ⟶ X) (wh : h ≫ f = f') (h' : X'' ⟶ X') (wh' : h' ≫ f' = f'') :
    relativePicardPresheafMap f f' h wh ≫ relativePicardPresheafMap f' f'' h' wh' =
      relativePicardPresheafMap f f'' (h' ≫ h) (by rw [Category.assoc, wh, wh']) := by
  ext T c; obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  change (relativePicardPresheafMap f' f'' h' wh').app T
      ((relativePicardPresheafMap f f' h wh).app T (QuotientGroup.mk a)) =
    (relativePicardPresheafMap f f'' (h' ≫ h) _).app T (QuotientGroup.mk a)
  rw [relativePicardPresheafMap_app_mk, relativePicardPresheafMap_app_mk,
    relativePicardPresheafMap_app_mk, LineBundleClass.pullback_comp, baseChangeHom_comp]

/-- Contravariant additive relative Picard pullback along `𝟙 X` is the identity. -/
@[simp, grind =]
theorem relativePicardAddPresheafMap_id (f : X ⟶ S) (wh : 𝟙 X ≫ f = f) :
    relativePicardAddPresheafMap f f (𝟙 X) wh = 𝟙 (relativePicardAddPresheaf f) := by
  simp [relativePicardAddPresheafMap]

/-- Contravariant functoriality of `relativePicardAddPresheafMap` under composition. -/
@[reassoc (attr := simp), grind =]
theorem relativePicardAddPresheafMap_comp (f : X ⟶ S) (f' : X' ⟶ S) (f'' : X'' ⟶ S)
    (h : X' ⟶ X) (wh : h ≫ f = f') (h' : X'' ⟶ X') (wh' : h' ≫ f' = f'') :
    relativePicardAddPresheafMap f f' h wh ≫ relativePicardAddPresheafMap f' f'' h' wh' =
      relativePicardAddPresheafMap f f'' (h' ≫ h) (by rw [Category.assoc, wh, wh']) := by
  rw [relativePicardAddPresheafMap, relativePicardAddPresheafMap, relativePicardAddPresheafMap]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← Functor.whiskerRight_comp_assoc, relativePicardPresheafMap_comp]

private lemma relativePicardFppfSheafMap_congr_hom (f : X ⟶ S) (f' : X' ⟶ S) {h₁ h₂ : X' ⟶ X}
    (hh : h₁ = h₂) (wh₁ : h₁ ≫ f = f') (wh₂ : h₂ ≫ f = f') :
    relativePicardFppfSheafMap f f' h₁ wh₁ = relativePicardFppfSheafMap f f' h₂ wh₂ := by
  subst hh; rfl

/-- Contravariant fppf relative Picard pullback along `𝟙 X` is the identity sheaf morphism. -/
@[simp, grind =]
theorem relativePicardFppfSheafMap_id (f : X ⟶ S) (wh : 𝟙 X ≫ f = f) :
    relativePicardFppfSheafMap f f (𝟙 X) wh = 𝟙 (relativePicardFppfSheaf f) := by
  apply (relativePicardFppfSheafHomEquiv f (relativePicardFppfSheaf f)).injective; simp

/-- Contravariant functoriality of `relativePicardFppfSheafMap` under composition. -/
@[reassoc (attr := simp), grind =]
theorem relativePicardFppfSheafMap_comp (f : X ⟶ S) (f' : X' ⟶ S) (f'' : X'' ⟶ S)
    (h : X' ⟶ X) (wh : h ≫ f = f') (h' : X'' ⟶ X') (wh' : h' ≫ f' = f'') :
    relativePicardFppfSheafMap f f' h wh ≫ relativePicardFppfSheafMap f' f'' h' wh' =
      relativePicardFppfSheafMap f f'' (h' ≫ h) (by rw [Category.assoc, wh, wh']) := by
  apply (relativePicardFppfSheafHomEquiv f (relativePicardFppfSheaf f'')).injective; simp

/-- An `S`-isomorphism `h : X' ⟶ X` (`[IsIso h]`, `h ≫ f = f'`) induces a natural isomorphism
`relativePicardPresheaf f ≅ relativePicardPresheaf f'`. -/
def relativePicardPresheafIsoOfIso (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f')
    [IsIso h] : relativePicardPresheaf f ≅ relativePicardPresheaf f' where
  hom := relativePicardPresheafMap f f' h wh
  inv := relativePicardPresheafMap f' f (inv h) (by rw [IsIso.inv_comp_eq, wh])
  hom_inv_id := by
    rw [relativePicardPresheafMap_comp,
      relativePicardPresheafMap_congr_hom f f (IsIso.inv_hom_id h) _ (Category.id_comp f),
      relativePicardPresheafMap_id]
  inv_hom_id := by
    rw [relativePicardPresheafMap_comp,
      relativePicardPresheafMap_congr_hom f' f' (IsIso.hom_inv_id h) _ (Category.id_comp f'),
      relativePicardPresheafMap_id]

/-- Forward natural transformation of `relativePicardPresheafIsoOfIso`. -/
@[simp, grind =]
lemma relativePicardPresheafIsoOfIso_hom (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f')
    [IsIso h] :
    (relativePicardPresheafIsoOfIso f f' h wh).hom = relativePicardPresheafMap f f' h wh := by rfl

/-- Inverse natural transformation of `relativePicardPresheafIsoOfIso`. -/
@[simp, grind =]
lemma relativePicardPresheafIsoOfIso_inv (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f')
    [IsIso h] :
    (relativePicardPresheafIsoOfIso f f' h wh).inv =
      relativePicardPresheafMap f' f (inv h) (by rw [IsIso.inv_comp_eq, wh]) := by rfl

/-- An `S`-isomorphism `h : X' ⟶ X` (`[IsIso h]`, `h ≫ f = f'`) induces a natural isomorphism
`relativePicardFppfSheaf f ≅ relativePicardFppfSheaf f'`. -/
def relativePicardFppfSheafIsoOfIso (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f')
    [IsIso h] : relativePicardFppfSheaf f ≅ relativePicardFppfSheaf f' where
  hom := relativePicardFppfSheafMap f f' h wh
  inv := relativePicardFppfSheafMap f' f (inv h) (by rw [IsIso.inv_comp_eq, wh])
  hom_inv_id := by
    rw [relativePicardFppfSheafMap_comp,
      relativePicardFppfSheafMap_congr_hom f f (IsIso.inv_hom_id h) _ (Category.id_comp f),
      relativePicardFppfSheafMap_id]
  inv_hom_id := by
    rw [relativePicardFppfSheafMap_comp,
      relativePicardFppfSheafMap_congr_hom f' f' (IsIso.hom_inv_id h) _ (Category.id_comp f'),
      relativePicardFppfSheafMap_id]

/-- Forward sheaf morphism of `relativePicardFppfSheafIsoOfIso`. -/
@[simp, grind =]
lemma relativePicardFppfSheafIsoOfIso_hom (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f')
    [IsIso h] :
    (relativePicardFppfSheafIsoOfIso f f' h wh).hom = relativePicardFppfSheafMap f f' h wh := by rfl

/-- Inverse sheaf morphism of `relativePicardFppfSheafIsoOfIso`. -/
@[simp, grind =]
lemma relativePicardFppfSheafIsoOfIso_inv (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f')
    [IsIso h] :
    (relativePicardFppfSheafIsoOfIso f f' h wh).inv =
      relativePicardFppfSheafMap f' f (inv h) (by rw [IsIso.inv_comp_eq, wh]) := by rfl

/-- When `x₀' ≫ h = x₀`, the base-changed sections `x'_{0,T}` and `x_{0,T}` form a commutative
square with `baseChangeHom f f' h wh T` and `𝟙 T.left`. -/
@[reassoc]
lemma baseChangeSection_comp_baseChangeHom (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X)
    (wh : h ≫ f = f') (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)
    (x₀' : S ⟶ X') (hx₀' : x₀' ≫ f' = 𝟙 S) (wx₀ : x₀' ≫ h = x₀) (T : Over S) :
    baseChangeSection f' x₀' hx₀' T ≫ baseChangeHom f f' h wh T =
      𝟙 T.left ≫ baseChangeSection f x₀ hx₀ T := by
  apply pullback.hom_ext <;> simp [wx₀]

private lemma rigidifiedPicardFunctorMap_naturality_apply (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X)
    (wh : h ≫ f = f') (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)
    (x₀' : S ⟶ X') (hx₀' : x₀' ≫ f' = 𝟙 S) (wx₀ : x₀' ≫ h = x₀)
    {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (a : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T.unop)) :
    RigidifiedLineBundleClass.pullbackHom
        (baseChangeSection_comp_baseChangeHom f f' h wh x₀ hx₀ x₀' hx₀' wx₀ T'.unop)
        ((rigidifiedPicardFunctor f x₀ hx₀).map φ a) =
      (rigidifiedPicardFunctor f' x₀' hx₀').map φ
        (RigidifiedLineBundleClass.pullbackHom
          (baseChangeSection_comp_baseChangeHom f f' h wh x₀ hx₀ x₀' hx₀' wx₀ T.unop) a) := by
  apply (Iso.commGroupIsoToMulEquiv ((rigidifiedPicardFunctorIso f' x₀' hx₀').app T')).injective
  have hlhs :
      (rigidifiedPicardFunctorIso f' x₀' hx₀').hom.app T'
          (RigidifiedLineBundleClass.pullbackHom
            (baseChangeSection_comp_baseChangeHom f f' h wh x₀ hx₀ x₀' hx₀' wx₀ T'.unop)
            ((rigidifiedPicardFunctor f x₀ hx₀).map φ a)) =
        (QuotientGroup.mk (LineBundleClass.pullback (baseChangeHom f f' h wh T'.unop)
          (LineBundleClass.pullback ((Over.pullback f).map φ.unop).left
            (RigidifiedLineBundleClass.toLineBundleClass a))) :
          (relativePicardPresheaf f').obj T') := by
    rw [rigidifiedPicardFunctor_map_apply, RigidifiedLineBundleClass.pullbackHom_apply,
      rigidifiedPicardFunctorIso_hom_app_apply,
      RigidifiedLineBundleClass.toLineBundleClass_pullback,
      RigidifiedLineBundleClass.toLineBundleClass_pullback]
  have hrhs :
      (rigidifiedPicardFunctorIso f' x₀' hx₀').hom.app T'
          ((rigidifiedPicardFunctor f' x₀' hx₀').map φ
            (RigidifiedLineBundleClass.pullbackHom
              (baseChangeSection_comp_baseChangeHom f f' h wh x₀ hx₀ x₀' hx₀' wx₀ T.unop) a)) =
        (QuotientGroup.mk (LineBundleClass.pullback ((Over.pullback f').map φ.unop).left
          (LineBundleClass.pullback (baseChangeHom f f' h wh T.unop)
            (RigidifiedLineBundleClass.toLineBundleClass a))) :
          (relativePicardPresheaf f').obj T') := by
    rw [RigidifiedLineBundleClass.pullbackHom_apply, rigidifiedPicardFunctor_map_apply,
      rigidifiedPicardFunctorIso_hom_app_apply,
      RigidifiedLineBundleClass.toLineBundleClass_pullback,
      RigidifiedLineBundleClass.toLineBundleClass_pullback]
  refine hlhs.trans ((congrArg QuotientGroup.mk ?_).trans hrhs.symm)
  rw [LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, pullback_map_comp_baseChangeHom]

/-- **Contravariant pullback of rigidified Picard functors** along a pointed `S`-morphism
`h : X' ⟶ X` satisfying `h ≫ f = f'` and `x₀' ≫ h = x₀`. -/
def rigidifiedPicardFunctorMap (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f')
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) (x₀' : S ⟶ X') (hx₀' : x₀' ≫ f' = 𝟙 S)
    (wx₀ : x₀' ≫ h = x₀) :
    rigidifiedPicardFunctor f x₀ hx₀ ⟶ rigidifiedPicardFunctor f' x₀' hx₀' where
  app T := CommGrpCat.ofHom <| RigidifiedLineBundleClass.pullbackHom
    (baseChangeSection_comp_baseChangeHom f f' h wh x₀ hx₀ x₀' hx₀' wx₀ T.unop)
  naturality T T' φ := by
    ext a; exact rigidifiedPicardFunctorMap_naturality_apply f f' h wh x₀ hx₀ x₀' hx₀' wx₀ φ a

/-- Componentwise `pullbackHom` presentation of `rigidifiedPicardFunctorMap`. -/
lemma rigidifiedPicardFunctorMap_def (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f')
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) (x₀' : S ⟶ X') (hx₀' : x₀' ≫ f' = 𝟙 S)
    (wx₀ : x₀' ≫ h = x₀) (T : (Over S)ᵒᵖ) :
    (rigidifiedPicardFunctorMap f f' h wh x₀ hx₀ x₀' hx₀' wx₀).app T =
      CommGrpCat.ofHom (RigidifiedLineBundleClass.pullbackHom
        (baseChangeSection_comp_baseChangeHom f f' h wh x₀ hx₀ x₀' hx₀' wx₀ T.unop)) := by rfl

/-- `rigidifiedPicardFunctorMap` acts by `RigidifiedLineBundleClass.pullback`. -/
@[simp, grind =]
lemma rigidifiedPicardFunctorMap_app_apply (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X)
    (wh : h ≫ f = f') (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)
    (x₀' : S ⟶ X') (hx₀' : x₀' ≫ f' = 𝟙 S) (wx₀ : x₀' ≫ h = x₀) (T : (Over S)ᵒᵖ)
    (a : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T.unop)) :
    (rigidifiedPicardFunctorMap f f' h wh x₀ hx₀ x₀' hx₀' wx₀).app T a =
      RigidifiedLineBundleClass.pullback
        (baseChangeSection_comp_baseChangeHom f f' h wh x₀ hx₀ x₀' hx₀' wx₀ T.unop) a :=
  RigidifiedLineBundleClass.pullbackHom_apply _ a

private lemma rigidifiedPicardFunctorMap_comp_iso_apply (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X)
    (wh : h ≫ f = f') (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)
    (x₀' : S ⟶ X') (hx₀' : x₀' ≫ f' = 𝟙 S) (wx₀ : x₀' ≫ h = x₀) (T : (Over S)ᵒᵖ)
    (a : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T.unop)) :
    (rigidifiedPicardFunctorIso f' x₀' hx₀').hom.app T
        ((rigidifiedPicardFunctorMap f f' h wh x₀ hx₀ x₀' hx₀' wx₀).app T a) =
      (relativePicardPresheafMap f f' h wh).app T
        ((rigidifiedPicardFunctorIso f x₀ hx₀).hom.app T a) := by
  rw [rigidifiedPicardFunctorMap_app_apply, rigidifiedPicardFunctorIso_hom_app_apply,
    rigidifiedPicardFunctorIso_hom_app_apply, relativePicardPresheafMap_app_mk,
    RigidifiedLineBundleClass.toLineBundleClass_pullback]

/-- `rigidifiedPicardFunctorIso` intertwines `rigidifiedPicardFunctorMap` with pullback. -/
@[reassoc (attr := simp), grind =]
theorem rigidifiedPicardFunctorMap_comp_rigidifiedPicardFunctorIso
    (f : X ⟶ S) (f' : X' ⟶ S) (h : X' ⟶ X) (wh : h ≫ f = f')
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) (x₀' : S ⟶ X') (hx₀' : x₀' ≫ f' = 𝟙 S)
    (wx₀ : x₀' ≫ h = x₀) :
    rigidifiedPicardFunctorMap f f' h wh x₀ hx₀ x₀' hx₀' wx₀ ≫
        (rigidifiedPicardFunctorIso f' x₀' hx₀').hom =
      (rigidifiedPicardFunctorIso f x₀ hx₀).hom ≫ relativePicardPresheafMap f f' h wh := by
  ext T a; exact rigidifiedPicardFunctorMap_comp_iso_apply f f' h wh x₀ hx₀ x₀' hx₀' wx₀ T a

/-- Pointed pullback along `𝟙 X` is the identity on `rigidifiedPicardFunctor f x₀ hx₀`. -/
@[simp, grind =]
theorem rigidifiedPicardFunctorMap_id (f : X ⟶ S) (wh : 𝟙 X ≫ f = f)
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S) (wx₀ : x₀ ≫ 𝟙 X = x₀) :
    rigidifiedPicardFunctorMap f f (𝟙 X) wh x₀ hx₀ x₀ hx₀ wx₀ =
      𝟙 (rigidifiedPicardFunctor f x₀ hx₀) := by
  rw [← cancel_mono (rigidifiedPicardFunctorIso f x₀ hx₀).hom]; simp

/-- `rigidifiedPicardFunctorMap` respects composition of pointed `S`-morphisms. -/
@[reassoc (attr := simp), grind =]
theorem rigidifiedPicardFunctorMap_comp (f : X ⟶ S) (f' : X' ⟶ S) (f'' : X'' ⟶ S)
    (h : X' ⟶ X) (wh : h ≫ f = f') (h' : X'' ⟶ X') (wh' : h' ≫ f' = f'')
    (x₀ : S ⟶ X) (hx₀ : x₀ ≫ f = 𝟙 S)
    (x₀' : S ⟶ X') (hx₀' : x₀' ≫ f' = 𝟙 S) (wx₀ : x₀' ≫ h = x₀)
    (x₀'' : S ⟶ X'') (hx₀'' : x₀'' ≫ f'' = 𝟙 S) (wx₀' : x₀'' ≫ h' = x₀') :
    rigidifiedPicardFunctorMap f f' h wh x₀ hx₀ x₀' hx₀' wx₀ ≫
        rigidifiedPicardFunctorMap f' f'' h' wh' x₀' hx₀' x₀'' hx₀'' wx₀' =
      rigidifiedPicardFunctorMap f f'' (h' ≫ h) (by rw [Category.assoc, wh, wh'])
        x₀ hx₀ x₀'' hx₀'' (by rw [← Category.assoc, wx₀', wx₀]) := by
  rw [← cancel_mono (rigidifiedPicardFunctorIso f'' x₀'' hx₀'').hom]; simp

/-- **Triviality of the relative Picard presheaf of an isomorphism.** When `[IsIso f]`,
`p_T : X_T ⟶ T` is an isomorphism for every `T : (Over S)ᵒᵖ`, so `(relativePicardPresheaf f).obj T`
is trivial. -/
instance subsingleton_relativePicardPresheaf_obj_of_isIso (f : X ⟶ S) [IsIso f]
    (T : (Over S)ᵒᵖ) : Subsingleton ((relativePicardPresheaf f).obj T) := by
  have heq_one : ∀ a : LineBundleClass (pullback T.unop.hom f),
      (QuotientGroup.mk a : (relativePicardPresheaf f).obj T) = 1 := fun a ↦
    (QuotientGroup.eq_one_iff a).mpr
      ⟨LineBundleClass.pullback (inv (pullback.fst T.unop.hom f)) a, by
        rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp,
          IsIso.hom_inv_id, LineBundleClass.pullback_id]⟩
  refine ⟨fun c₁ c₂ ↦ ?_⟩
  obtain ⟨a₁, rfl⟩ := QuotientGroup.mk_surjective c₁
  obtain ⟨a₂, rfl⟩ := QuotientGroup.mk_surjective c₂
  rw [heq_one a₁, heq_one a₂]

/-- In particular, `relativePicardPresheaf (𝟙 S)` evaluates to a trivial group on every `T`. -/
theorem subsingleton_relativePicardPresheaf_id (S : Scheme.{u}) (T : (Over S)ᵒᵖ) :
    Subsingleton ((relativePicardPresheaf (𝟙 S)).obj T) :=
  inferInstance

end FunctorialityLaws

/-! ### Local-ring and field test points, and nontriviality on `ℙ¹` -/

section LocalRingAndField

variable {S X : Scheme.{u}}

private lemma ker_trivial_pullbackHom_fst_spec_localRing (f : X ⟶ S) {R : Type u} [CommRing R]
    [IsLocalRing R] (g : Spec (.of R) ⟶ S) :
    (LineBundleClass.pullbackHom (pullback.fst (Over.mk g).hom f)).range ≤
      (MonoidHom.id (LineBundleClass (pullback (Over.mk g).hom f))).ker := by
  rintro _ ⟨b, rfl⟩
  have hb : (b : LineBundleClass (Spec (.of R))) = 1 :=
    @Subsingleton.elim (LineBundleClass (Spec (.of R))) inferInstance b 1
  change LineBundleClass.pullbackHom (pullback.fst g f) b = 1
  rw [hb, map_one]

/-- **Evaluation of the relative Picard presheaf on a local ring.** For `g : Spec R ⟶ S` with `R` a
local ring, the quotient map induces `Pic(Spec R ×_S X) ≃*
(relativePicardPresheaf f).obj (Opposite.op (Over.mk g))`. -/
def relativePicardLocalRingMulEquiv (f : X ⟶ S) {R : Type u} [CommRing R] [IsLocalRing R]
    (g : Spec (.of R) ⟶ S) :
    LineBundleClass (pullback g f) ≃*
      (relativePicardPresheaf f).obj (Opposite.op (Over.mk g)) where
  toFun a := QuotientGroup.mk a
  invFun := QuotientGroup.lift
    (LineBundleClass.pullbackHom (pullback.fst (Over.mk g).hom f)).range
    (MonoidHom.id (LineBundleClass (pullback (Over.mk g).hom f)))
    (fun _ hu ↦ ker_trivial_pullbackHom_fst_spec_localRing f g hu)
  left_inv _ := rfl
  right_inv c := by obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c; rfl
  map_mul' _ _ := rfl

/-- Underlying group homomorphism of `relativePicardLocalRingMulEquiv`. -/
lemma relativePicardLocalRingMulEquiv_def (f : X ⟶ S) {R : Type u} [CommRing R] [IsLocalRing R]
    (g : Spec (.of R) ⟶ S) :
    (relativePicardLocalRingMulEquiv f g).toMonoidHom =
      QuotientGroup.mk'
        (LineBundleClass.pullbackHom (pullback.fst (Over.mk g).hom f)).range := by rfl

/-- `relativePicardLocalRingMulEquiv` maps `a` to its coset in `Pic_{X/S}(Spec R)`. -/
@[simp, grind =]
lemma relativePicardLocalRingMulEquiv_apply (f : X ⟶ S) {R : Type u} [CommRing R] [IsLocalRing R]
    (g : Spec (.of R) ⟶ S) (a : LineBundleClass (pullback g f)) :
    relativePicardLocalRingMulEquiv f g a =
      (QuotientGroup.mk a : (relativePicardPresheaf f).obj (Opposite.op (Over.mk g))) := by rfl

/-- Inverse of `relativePicardLocalRingMulEquiv` on represented cosets. -/
@[simp, grind =]
lemma relativePicardLocalRingMulEquiv_symm_mk (f : X ⟶ S) {R : Type u} [CommRing R] [IsLocalRing R]
    (g : Spec (.of R) ⟶ S) (a : LineBundleClass (pullback g f)) :
    (relativePicardLocalRingMulEquiv f g).symm
        (QuotientGroup.mk (s := (LineBundleClass.pullbackHom (pullback.fst g f)).range) a) =
      a := by rfl

private def lineBundleClassPullbackIdLeftMulEquiv (f : X ⟶ S) :
    LineBundleClass X ≃* LineBundleClass (pullback (𝟙 S) f) where
  toFun := LineBundleClass.pullback (pullback.snd (𝟙 S) f)
  invFun := LineBundleClass.pullback (pullback.lift f (𝟙 X) (by simp))
  left_inv a := by
    rw [LineBundleClass.pullback_comp, pullback.lift_snd, LineBundleClass.pullback_id]
  right_inv b := by
    have hcomp : pullback.snd (𝟙 S) f ≫ pullback.lift f (𝟙 X) (by simp) = 𝟙 (pullback (𝟙 S) f) := by
      apply pullback.hom_ext
      · simp [← pullback.condition]
      · simp
    rw [LineBundleClass.pullback_comp, hcomp, LineBundleClass.pullback_id]
  map_mul' := LineBundleClass.pullback_mul (pullback.snd (𝟙 S) f)

/-- **Field-base evaluation of the relative Picard presheaf.** For `f : X ⟶ Spec K` over a field
`K`, evaluating `relativePicardPresheaf f` at `𝟙 (Spec K)` recovers `Pic(X)` up to canonical group
isomorphism. -/
def relativePicardSpecFieldMulEquiv {K : Type u} [Field K] (f : X ⟶ Spec (.of K)) :
    LineBundleClass X ≃*
      (relativePicardPresheaf f).obj (Opposite.op (Over.mk (𝟙 (Spec (.of K))))) :=
  (lineBundleClassPullbackIdLeftMulEquiv f).trans
    (relativePicardLocalRingMulEquiv f (𝟙 (Spec (.of K))))

/-- Underlying group homomorphism of `relativePicardSpecFieldMulEquiv`. -/
lemma relativePicardSpecFieldMulEquiv_def {K : Type u} [Field K] (f : X ⟶ Spec (.of K)) :
    (relativePicardSpecFieldMulEquiv f).toMonoidHom =
      ((relativePicardLocalRingMulEquiv f (𝟙 (Spec (.of K)))).toMonoidHom).comp
        (LineBundleClass.pullbackHom (pullback.snd (𝟙 (Spec (.of K))) f)) := by
  ext a : 1
  change QuotientGroup.mk (LineBundleClass.pullback (pullback.snd (𝟙 (Spec (.of K))) f) a) =
    QuotientGroup.mk (LineBundleClass.pullbackHom (pullback.snd (𝟙 (Spec (.of K))) f) a)
  rw [LineBundleClass.pullbackHom_apply]

/-- `relativePicardSpecFieldMulEquiv` sends `a ∈ Pic(X)` to the coset of its base change. -/
@[simp, grind =]
lemma relativePicardSpecFieldMulEquiv_apply {K : Type u} [Field K] (f : X ⟶ Spec (.of K))
    (a : LineBundleClass X) :
    relativePicardSpecFieldMulEquiv f a =
      (QuotientGroup.mk (LineBundleClass.pullback (pullback.snd (𝟙 (Spec (.of K))) f) a) :
        (relativePicardPresheaf f).obj (Opposite.op (Over.mk (𝟙 (Spec (.of K)))))) := by rfl

/-- Inverse of `relativePicardSpecFieldMulEquiv` on represented cosets. -/
@[simp, grind =]
lemma relativePicardSpecFieldMulEquiv_symm_mk {K : Type u} [Field K] (f : X ⟶ Spec (.of K))
    (b : LineBundleClass (pullback (𝟙 (Spec (.of K))) f)) :
    (relativePicardSpecFieldMulEquiv f).symm
        (QuotientGroup.mk (s := (LineBundleClass.pullbackHom
          (pullback.fst (𝟙 (Spec (.of K))) f)).range) b) =
      LineBundleClass.pullback (pullback.lift f (𝟙 X) (by simp)) b := by rfl

/-- Over any field `K`, the relative Picard presheaf of `ℙ¹_K → Spec K` evaluated at `𝟙 (Spec K)`
is nontrivial (isomorphic to `ℤ` via `projectiveLine.picardDegreeEquiv K`). -/
scoped instance instNontrivialRelativePicardPresheafProjectiveLine (K : Type u) [Field K] :
    Nontrivial ((relativePicardPresheaf (projectiveLine K ↘ Spec (.of K))).obj
      (Opposite.op (Over.mk (𝟙 (Spec (.of K)))))) :=
  ((relativePicardSpecFieldMulEquiv (projectiveLine K ↘ Spec (.of K))).symm.toEquiv.trans
    (Additive.ofMul.trans (projectiveLine.picardDegreeEquiv K).toEquiv)).nontrivial

/-- Concrete non-vacuity witness: the relative Picard presheaf of `ℙ¹_ℚ → Spec ℚ` evaluated at
`𝟙 (Spec ℚ)` is nontrivial, contrasting with `subsingleton_relativePicardPresheaf_id`. -/
theorem nontrivial_relativePicardPresheaf_projectiveLine_rat :
    Nontrivial ((relativePicardPresheaf (projectiveLine ℚ ↘ Spec (.of ℚ))).obj
      (Opposite.op (Over.mk (𝟙 (Spec (.of ℚ)))))) :=
  inferInstance

end LocalRingAndField

end

end TauCeti.AlgebraicGeometry
