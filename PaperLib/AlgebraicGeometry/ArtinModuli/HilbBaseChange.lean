module

public import PaperLib.AlgebraicGeometry.ArtinModuli.HilbProjMorphism
public import PaperLib.AlgebraicGeometry.Grassmannian.Functoriality

import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.RingTheory.IsTensorProduct
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap

/-!
# Base Change of Hilbert Schemes of Points and the Projective Grassmannian Morphism

This module establishes:

1. **Universal base change for `HilbPointsRep`** (`hilbRepBaseChangeHom`,
   `isPullback_hilbRepBaseChangeHom`): any Cartesian square of schemes `X₂ ⟶ X₁` over `S₂ ⟶ S₁`
   induces a canonical Cartesian square between representing Hilbert schemes `R₂.scheme ⟶ R₁.scheme`
   over `S₂ ⟶ S₁`.
2. **Base-change compatibility of `hilbProjToGrass`**
   (`hilbProjBaseChangeHom_comp_hilbProjToGrass`):
   for any ring homomorphism `R → S`, the canonical morphism `hilbProjToGrass` from
   `Hilb^{m+1}(ℙ^N)` to `Gr(m + 1, H^0(ℙ^N, O(m + 1)))` commutes with base change along
   `Spec S ⟶ Spec R`.

## Main declarations

* `TauCeti.AlgebraicGeometry.baseChangePullbackIso`,
  `TauCeti.AlgebraicGeometry.baseChangePullbackIso_nat`
* `TauCeti.AlgebraicGeometry.hilbRepBaseChangeHom`,
  `TauCeti.AlgebraicGeometry.hilbRepBaseChangeHom_toBase`,
  `TauCeti.AlgebraicGeometry.comap_hilbRepBaseChangeHom_univIdeal`,
  `TauCeti.AlgebraicGeometry.isPullback_hilbRepBaseChangeHom`
* `TauCeti.AlgebraicGeometry.mvPolyMapGraded`,
  `TauCeti.AlgebraicGeometry.projBaseChangeMap`,
  `TauCeti.AlgebraicGeometry.isPullback_projBaseChangeMap`
* `TauCeti.AlgebraicGeometry.hilbProjBaseChangeHom`,
  `TauCeti.AlgebraicGeometry.isPullback_hilbProjBaseChangeHom`
* `TauCeti.AlgebraicGeometry.grassProjBaseChangeHom`,
  `TauCeti.AlgebraicGeometry.isPullback_grassProjBaseChangeHom`,
  `TauCeti.AlgebraicGeometry.hilbProjBaseChangeHom_comp_hilbProjToGrass`
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HomogeneousLocalization TensorProduct
open scoped Module.Grassmannian

namespace TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-! ### 1. Universal Base Change Morphism for `HilbPointsRep` -/

section UniversalBaseChange

/-- Given a Cartesian square `IsPullback pX f₂ f₁ b`, the canonical isomorphism
`T ×_{S₂} X₂ ≅ T ×_{S₁} X₁` for any `T : Over S₂`. -/
noncomputable def baseChangePullbackIso {X₁ X₂ S₁ S₂ : Scheme.{u}}
    {pX : X₂ ⟶ X₁} {f₂ : X₂ ⟶ S₂} {f₁ : X₁ ⟶ S₁} {b : S₂ ⟶ S₁}
    (hpb : IsPullback pX f₂ f₁ b) (T : Over S₂) :
    pullback T.hom f₂ ≅ pullback (T.hom ≫ b) f₁ :=
  pullback.congrHom rfl hpb.isoPullback_hom_snd.symm ≪≫
    asIso (pullback.map T.hom (hpb.isoPullback.hom ≫ pullback.snd f₁ b) T.hom (pullback.snd f₁ b)
      (𝟙 T.left) hpb.isoPullback.hom (𝟙 S₂) (by simp) (by simp)) ≪≫
    pullbackSymmetry T.hom (pullback.snd f₁ b) ≪≫
    pullbackLeftPullbackSndIso f₁ b T.hom ≪≫
    pullbackSymmetry f₁ (T.hom ≫ b)

/-- The forward isomorphism `baseChangePullbackIso` intertwines first projections to `T`. -/
@[reassoc (attr := simp)]
lemma baseChangePullbackIso_hom_fst {X₁ X₂ S₁ S₂ : Scheme.{u}}
    {pX : X₂ ⟶ X₁} {f₂ : X₂ ⟶ S₂} {f₁ : X₁ ⟶ S₁} {b : S₂ ⟶ S₁}
    (hpb : IsPullback pX f₂ f₁ b) (T : Over S₂) :
    (baseChangePullbackIso hpb T).hom ≫ pullback.fst (T.hom ≫ b) f₁ = pullback.fst T.hom f₂ := by
  simp [baseChangePullbackIso]

/-- The forward isomorphism `baseChangePullbackIso` composes with the second projection to
`pullback.snd T.hom f₂ ≫ pX`. -/
@[reassoc (attr := simp)]
lemma baseChangePullbackIso_hom_snd {X₁ X₂ S₁ S₂ : Scheme.{u}}
    {pX : X₂ ⟶ X₁} {f₂ : X₂ ⟶ S₂} {f₁ : X₁ ⟶ S₁} {b : S₂ ⟶ S₁}
    (hpb : IsPullback pX f₂ f₁ b) (T : Over S₂) :
    (baseChangePullbackIso hpb T).hom ≫ pullback.snd (T.hom ≫ b) f₁ =
      pullback.snd T.hom f₂ ≫ pX := by
  simp [baseChangePullbackIso]

/-- The inverse isomorphism `(baseChangePullbackIso hpb T).inv` intertwines first projections to
`T`. -/
@[reassoc (attr := simp)]
lemma baseChangePullbackIso_inv_fst {X₁ X₂ S₁ S₂ : Scheme.{u}}
    {pX : X₂ ⟶ X₁} {f₂ : X₂ ⟶ S₂} {f₁ : X₁ ⟶ S₁} {b : S₂ ⟶ S₁}
    (hpb : IsPullback pX f₂ f₁ b) (T : Over S₂) :
    (baseChangePullbackIso hpb T).inv ≫ pullback.fst T.hom f₂ = pullback.fst (T.hom ≫ b) f₁ := by
  rw [← baseChangePullbackIso_hom_fst hpb T, Iso.inv_hom_id_assoc]

/-- Composing `(baseChangePullbackIso hpb T).inv` with `pullback.snd T.hom f₂ ≫ pX` recovers
`pullback.snd (T.hom ≫ b) f₁`. -/
@[reassoc (attr := simp)]
lemma baseChangePullbackIso_inv_snd_pX {X₁ X₂ S₁ S₂ : Scheme.{u}}
    {pX : X₂ ⟶ X₁} {f₂ : X₂ ⟶ S₂} {f₁ : X₁ ⟶ S₁} {b : S₂ ⟶ S₁}
    (hpb : IsPullback pX f₂ f₁ b) (T : Over S₂) :
    (baseChangePullbackIso hpb T).inv ≫ pullback.snd T.hom f₂ ≫ pX =
      pullback.snd (T.hom ≫ b) f₁ := by
  rw [← baseChangePullbackIso_hom_snd hpb T, Iso.inv_hom_id_assoc]

@[reassoc]
private lemma overPullback_map_left_snd' {X S : Scheme.{u}} (f : X ⟶ S) {T' T : Over S}
    (φ : T' ⟶ T) :
    ((Over.pullback f).map φ).left ≫ pullback.snd T.hom f = pullback.snd T'.hom f :=
  pullback.lift_snd _ _ _

/-- Naturality of `baseChangePullbackIso` with respect to morphisms `φ : T' ⟶ T` over `S₂`. -/
lemma baseChangePullbackIso_nat {X₁ X₂ S₁ S₂ : Scheme.{u}}
    {pX : X₂ ⟶ X₁} {f₂ : X₂ ⟶ S₂} {f₁ : X₁ ⟶ S₁} {b : S₂ ⟶ S₁}
    (hpb : IsPullback pX f₂ f₁ b) {T' T : Over S₂} (φ : T' ⟶ T) :
    ((Over.pullback f₂).map φ).left ≫ (baseChangePullbackIso hpb T).hom =
      (baseChangePullbackIso hpb T').hom ≫
        ((Over.pullback f₁).map (Over.homMk φ.left (by simp [Over.w_assoc φ]) :
          Over.mk (T'.hom ≫ b) ⟶ Over.mk (T.hom ≫ b))).left := by
  let ψ : Over.mk (T'.hom ≫ b) ⟶ Over.mk (T.hom ≫ b) :=
    Over.homMk φ.left (by simp [Over.w_assoc φ])
  have hfst : ((Over.pullback f₁).map ψ).left ≫ pullback.fst (T.hom ≫ b) f₁ =
      pullback.fst (T'.hom ≫ b) f₁ ≫ φ.left := overPullback_map_left_fst f₁ ψ
  have hsnd : ((Over.pullback f₁).map ψ).left ≫ pullback.snd (T.hom ≫ b) f₁ =
      pullback.snd (T'.hom ≫ b) f₁ := overPullback_map_left_snd' f₁ ψ
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, baseChangePullbackIso_hom_fst,
      overPullback_map_left_fst, hfst, baseChangePullbackIso_hom_fst_assoc]
  · rw [Category.assoc, Category.assoc, baseChangePullbackIso_hom_snd,
      overPullback_map_left_snd'_assoc, hsnd, baseChangePullbackIso_hom_snd]

private lemma isFiniteFlatLengthN_comap_baseChangePullbackIso_inv {X₁ X₂ S₁ S₂ : Scheme.{u}}
    {pX : X₂ ⟶ X₁} {f₂ : X₂ ⟶ S₂} {f₁ : X₁ ⟶ S₁} {b : S₂ ⟶ S₁}
    (hpb : IsPullback pX f₂ f₁ b) {n : ℕ} {T : Over S₂}
    (J : (pullback T.hom f₂).IdealSheafData) (hJ : IsFiniteFlatLengthN f₂ n J) :
    IsFiniteFlatLengthN (T := Over.mk (T.hom ≫ b)) f₁ n
      (J.comap (baseChangePullbackIso hpb T).inv) := by
  let e := baseChangePullbackIso hpb T
  have hsq : IsPullback ((J.comapIso e.inv).hom ≫ pullback.snd _ _)
      ((J.comap e.inv).subschemeι ≫ pullback.fst (T.hom ≫ b) f₁)
      (J.subschemeι ≫ pullback.fst T.hom f₂) (𝟙 T.left) := by
    have h0 : IsPullback (J.comapIso e.inv).hom (J.comap e.inv).subschemeι
        (pullback.fst e.inv J.subschemeι) (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
    have h1 : IsPullback ((J.comapIso e.inv).hom ≫ pullback.snd _ _)
        (J.comap e.inv).subschemeι J.subschemeι e.inv := by
      simpa only [Category.id_comp] using
        h0.paste_horiz (IsPullback.of_hasPullback e.inv J.subschemeι).flip
    have h2 : IsPullback e.inv (pullback.fst (T.hom ≫ b) f₁)
        (pullback.fst T.hom f₂) (𝟙 T.left) :=
      IsPullback.of_horiz_isIso ⟨by simp [e]⟩
    exact h1.paste_vert h2
  have : IsFinite (J.subschemeι ≫ pullback.fst T.hom f₂) := hJ.1
  have : Flat (J.subschemeι ≫ pullback.fst T.hom f₂) := hJ.2.1
  have : LocallyOfFinitePresentation (J.subschemeι ≫ pullback.fst T.hom f₂) := hJ.2.2.1
  refine ⟨MorphismProperty.of_isPullback hsq inferInstance,
    MorphismProperty.of_isPullback hsq inferInstance,
    MorphismProperty.of_isPullback hsq inferInstance, fun t ↦ ?_⟩
  dsimp only [Over.mk_hom]
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hsq t]
  exact hJ.2.2.2 t

private lemma isFiniteFlatLengthN_comap_baseChangePullbackIso_hom {X₁ X₂ S₁ S₂ : Scheme.{u}}
    {pX : X₂ ⟶ X₁} {f₂ : X₂ ⟶ S₂} {f₁ : X₁ ⟶ S₁} {b : S₂ ⟶ S₁}
    (hpb : IsPullback pX f₂ f₁ b) {n : ℕ} {T : Over S₂}
    (I : (pullback (T.hom ≫ b) f₁).IdealSheafData)
    (hI : IsFiniteFlatLengthN (T := Over.mk (T.hom ≫ b)) f₁ n I) :
    IsFiniteFlatLengthN f₂ n (I.comap (baseChangePullbackIso hpb T).hom) := by
  let e := baseChangePullbackIso hpb T
  have hsq : IsPullback ((I.comapIso e.hom).hom ≫ pullback.snd _ _)
      ((I.comap e.hom).subschemeι ≫ pullback.fst T.hom f₂)
      (I.subschemeι ≫ pullback.fst (T.hom ≫ b) f₁) (𝟙 T.left) := by
    have h0 : IsPullback (I.comapIso e.hom).hom (I.comap e.hom).subschemeι
        (pullback.fst e.hom I.subschemeι) (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
    have h1 : IsPullback ((I.comapIso e.hom).hom ≫ pullback.snd _ _)
        (I.comap e.hom).subschemeι I.subschemeι e.hom := by
      simpa only [Category.id_comp] using
        h0.paste_horiz (IsPullback.of_hasPullback e.hom I.subschemeι).flip
    have h2 : IsPullback e.hom (pullback.fst T.hom f₂)
        (pullback.fst (T.hom ≫ b) f₁) (𝟙 T.left) :=
      IsPullback.of_horiz_isIso ⟨by simp [e]⟩
    exact h1.paste_vert h2
  have : IsFinite (I.subschemeι ≫ pullback.fst (T.hom ≫ b) f₁) := hI.1
  have : Flat (I.subschemeι ≫ pullback.fst (T.hom ≫ b) f₁) := hI.2.1
  have : LocallyOfFinitePresentation (I.subschemeι ≫ pullback.fst (T.hom ≫ b) f₁) := hI.2.2.1
  refine ⟨MorphismProperty.of_isPullback hsq inferInstance,
    MorphismProperty.of_isPullback hsq inferInstance,
    MorphismProperty.of_isPullback hsq inferInstance, fun t ↦ ?_⟩
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hsq t]
  exact hI.2.2.2 t

private noncomputable def hilbRepBaseChangeOver {X₁ X₂ S₁ S₂ : Scheme.{u}}
    {pX : X₂ ⟶ X₁} {f₂ : X₂ ⟶ S₂} {f₁ : X₁ ⟶ S₁} {b : S₂ ⟶ S₁}
    (hpb : IsPullback pX f₂ f₁ b) {n : ℕ}
    (R₁ : HilbPointsRep f₁ n) (R₂ : HilbPointsRep f₂ n) :
    Over.mk (R₂.toBase ≫ b) ⟶ Over.mk R₁.toBase :=
  R₁.classify (T := Over.mk (R₂.toBase ≫ b))
    (R₂.univIdeal.comap (baseChangePullbackIso hpb (Over.mk R₂.toBase)).inv)
    (isFiniteFlatLengthN_comap_baseChangePullbackIso_inv hpb (T := Over.mk R₂.toBase)
      R₂.univIdeal R₂.univ_valid)

/-- Canonical base-change morphism `R₂.scheme ⟶ R₁.scheme` between representing Hilbert schemes
associated to a Cartesian square `IsPullback pX f₂ f₁ b`. -/
noncomputable def hilbRepBaseChangeHom {X₁ X₂ S₁ S₂ : Scheme.{u}}
    {pX : X₂ ⟶ X₁} {f₂ : X₂ ⟶ S₂} {f₁ : X₁ ⟶ S₁} {b : S₂ ⟶ S₁}
    (hpb : IsPullback pX f₂ f₁ b) {n : ℕ}
    (R₁ : HilbPointsRep f₁ n) (R₂ : HilbPointsRep f₂ n) :
    R₂.scheme ⟶ R₁.scheme :=
  (hilbRepBaseChangeOver hpb R₁ R₂).left

/-- The base-change morphism `hilbRepBaseChangeHom hpb R₁ R₂` commutes with the structure
morphisms to `S₁` and `S₂`. -/
@[reassoc (attr := simp)]
theorem hilbRepBaseChangeHom_toBase {X₁ X₂ S₁ S₂ : Scheme.{u}}
    {pX : X₂ ⟶ X₁} {f₂ : X₂ ⟶ S₂} {f₁ : X₁ ⟶ S₁} {b : S₂ ⟶ S₁}
    (hpb : IsPullback pX f₂ f₁ b) {n : ℕ}
    (R₁ : HilbPointsRep f₁ n) (R₂ : HilbPointsRep f₂ n) :
    hilbRepBaseChangeHom hpb R₁ R₂ ≫ R₁.toBase = R₂.toBase ≫ b :=
  Over.w (hilbRepBaseChangeOver hpb R₁ R₂)

/-- Pulling back the universal ideal sheaf `R₁.univIdeal` along `hilbRepBaseChangeHom hpb R₁ R₂`
agrees with transporting `R₂.univIdeal` across `(baseChangePullbackIso hpb _).inv`. -/
theorem comap_hilbRepBaseChangeHom_univIdeal {X₁ X₂ S₁ S₂ : Scheme.{u}}
    {pX : X₂ ⟶ X₁} {f₂ : X₂ ⟶ S₂} {f₁ : X₁ ⟶ S₁} {b : S₂ ⟶ S₁}
    (hpb : IsPullback pX f₂ f₁ b) {n : ℕ}
    (R₁ : HilbPointsRep f₁ n) (R₂ : HilbPointsRep f₂ n) :
    R₁.univIdeal.comap
        ((Over.pullback f₁).map (Over.homMk (hilbRepBaseChangeHom hpb R₁ R₂)
          (hilbRepBaseChangeHom_toBase hpb R₁ R₂) :
          Over.mk (R₂.toBase ≫ b) ⟶ Over.mk R₁.toBase)).left =
      R₂.univIdeal.comap (baseChangePullbackIso hpb (Over.mk R₂.toBase)).inv := by
  have heq : (Over.homMk (hilbRepBaseChangeHom hpb R₁ R₂)
      (hilbRepBaseChangeHom_toBase hpb R₁ R₂) :
      Over.mk (R₂.toBase ≫ b) ⟶ Over.mk R₁.toBase) = hilbRepBaseChangeOver hpb R₁ R₂ :=
    Over.OverMorphism.ext rfl
  rw [heq]
  exact R₁.comap_classify _ _

/-- **Base-change square for Hilbert schemes of points**: `hilbRepBaseChangeHom hpb R₁ R₂`
exhibits `R₂.scheme` as the fiber product `R₁.scheme ×_{S₁} S₂`. -/
theorem isPullback_hilbRepBaseChangeHom {X₁ X₂ S₁ S₂ : Scheme.{u}}
    {pX : X₂ ⟶ X₁} {f₂ : X₂ ⟶ S₂} {f₁ : X₁ ⟶ S₁} {b : S₂ ⟶ S₁}
    (hpb : IsPullback pX f₂ f₁ b) {n : ℕ}
    (R₁ : HilbPointsRep f₁ n) (R₂ : HilbPointsRep f₂ n) :
    IsPullback (hilbRepBaseChangeHom hpb R₁ R₂) R₂.toBase R₁.toBase b := by
  let π := hilbRepBaseChangeHom hpb R₁ R₂
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk π R₂.toBase (hilbRepBaseChangeHom_toBase hpb R₁ R₂)) fun s ↦ ?_)
  let T : Over S₂ := Over.mk s.snd
  let φ₁ : Over.mk (T.hom ≫ b) ⟶ Over.mk R₁.toBase := Over.homMk s.fst s.condition
  let J : (pullback T.hom f₂).IdealSheafData :=
    (R₁.univIdeal.comap ((Over.pullback f₁).map φ₁).left).comap
      (baseChangePullbackIso hpb T).hom
  have hJ : IsFiniteFlatLengthN f₂ n J :=
    isFiniteFlatLengthN_comap_baseChangePullbackIso_hom hpb (T := T) _ (R₁.univ_valid.comap φ₁)
  let l : T ⟶ Over.mk R₂.toBase := R₂.classify J hJ
  let φπ : Over.mk (R₂.toBase ≫ b) ⟶ Over.mk R₁.toBase :=
    Over.homMk π (hilbRepBaseChangeHom_toBase hpb R₁ R₂)
  have hl_comap : ∀ (m : T ⟶ Over.mk R₂.toBase),
      R₁.univIdeal.comap ((Over.pullback f₁).map
        (Over.homMk (m.left ≫ π) (by
          have hm : m.left ≫ R₂.toBase = T.hom := Over.w m
          dsimp only [Over.mk_hom, π]
          rw [Category.assoc, hilbRepBaseChangeHom_toBase, ← Category.assoc, hm]) :
          Over.mk (T.hom ≫ b) ⟶ Over.mk R₁.toBase)).left =
      (R₂.univIdeal.comap ((Over.pullback f₂).map m).left).comap
        (baseChangePullbackIso hpb T).inv := fun m ↦ by
    have hm : m.left ≫ R₂.toBase = T.hom := Over.w m
    let φm : Over.mk (T.hom ≫ b) ⟶ Over.mk (R₂.toBase ≫ b) :=
      Over.homMk m.left (by dsimp only [Over.mk_hom]; rw [← Category.assoc, hm])
    have hfac : (Over.homMk (m.left ≫ π) (by
          dsimp only [Over.mk_hom, π]
          rw [Category.assoc, hilbRepBaseChangeHom_toBase, ← Category.assoc, hm]) :
          Over.mk (T.hom ≫ b) ⟶ Over.mk R₁.toBase) = φm ≫ φπ :=
      Over.OverMorphism.ext rfl
    have hcomp : ((Over.pullback f₁).map (φm ≫ φπ)).left =
        ((Over.pullback f₁).map φm).left ≫ ((Over.pullback f₁).map φπ).left := by
      rw [CategoryTheory.Functor.map_comp]; rfl
    have hnat_inv :
        (baseChangePullbackIso hpb T).inv ≫ ((Over.pullback f₂).map m).left =
          ((Over.pullback f₁).map φm).left ≫
            (baseChangePullbackIso hpb (Over.mk R₂.toBase)).inv := by
      dsimp only [φm]
      rw [Iso.inv_comp_eq, ← Category.assoc, ← baseChangePullbackIso_nat hpb m,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hfac, hcomp, Scheme.IdealSheafData.comap_comp]
    dsimp only [φπ, π]
    rw [comap_hilbRepBaseChangeHom_univIdeal hpb R₁ R₂, ← Scheme.IdealSheafData.comap_comp,
      ← hnat_inv, Scheme.IdealSheafData.comap_comp]
  refine ⟨l.left, ?_, Over.w l, fun {m} hm₁ hm₂ ↦ ?_⟩
  · have hl_w : l.left ≫ R₂.toBase = T.hom := Over.w l
    have heq : (Over.homMk (l.left ≫ π) (by
        dsimp only [Over.mk_hom, π]
        rw [Category.assoc, hilbRepBaseChangeHom_toBase, ← Category.assoc, hl_w]) :
        Over.mk (T.hom ≫ b) ⟶ Over.mk R₁.toBase) = φ₁ := by
      refine R₁.hom_ext ?_
      rw [hl_comap l, R₂.comap_classify]
      dsimp only [J]
      rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
    exact congrArg CommaMorphism.left heq
  · let mOver : T ⟶ Over.mk R₂.toBase := Over.homMk m hm₂
    have hm_eq : mOver = l := by
      refine R₂.hom_ext ?_
      rw [R₂.comap_classify]
      have h1 := hl_comap mOver
      have hm_w : mOver.left ≫ R₂.toBase = T.hom := Over.w mOver
      have hm_over : (Over.homMk (mOver.left ≫ π) (by
          dsimp only [Over.mk_hom, π]
          rw [Category.assoc, hilbRepBaseChangeHom_toBase, ← Category.assoc, hm_w]) :
          Over.mk (T.hom ≫ b) ⟶ Over.mk R₁.toBase) = φ₁ := Over.OverMorphism.ext hm₁
      rw [hm_over] at h1
      dsimp only [J]
      rw [h1, ← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]
    exact congrArg CommaMorphism.left hm_eq

end UniversalBaseChange

/-! ### 2. Base Change Square for `hilbProjToGrass` -/

section ProjBaseChange

/-- Graded ring homomorphism `R[X₀, ..., X_N] →+*ᵍ S[X₀, ..., X_N]` induced by `algebraMap R S`. -/
noncomputable def mvPolyMapGraded (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (N : ℕ) :
    ProjHomog R N →+*ᵍ ProjHomog S N where
  __ := MvPolynomial.map (algebraMap R S)
  map_mem hP := map_mem_projHomog (algebraMap R S) hP

/-- `mvPolyMapGraded R S N` commutes with the structure maps from `R`. -/
lemma mvPolyMapGraded_algebraMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (N : ℕ) (r : R) :
    mvPolyMapGraded R S N (algebraMap R (MvPolynomial (Fin (N + 1)) R) r) =
      algebraMap R (MvPolynomial (Fin (N + 1)) S) r := by
  change MvPolynomial.map (algebraMap R S) (MvPolynomial.C r) =
    MvPolynomial.C (algebraMap R S r)
  exact MvPolynomial.map_C _ r

/-- `mvPolyMapGraded R S N` exhibits `S[X₀, ..., X_N]` as the base change of `R[X₀, ..., X_N]`
along `R → S`. -/
lemma isBaseChange_mvPolyMapGraded (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (N : ℕ) :
    IsBaseChange S
      (AlgHom.mk (R := R) (mvPolyMapGraded R S N).toRingHom
        (mvPolyMapGraded_algebraMap R S N)).toLinearMap := by
  let e : S ⊗[R] MvPolynomial (Fin (N + 1)) R ≃ₗ[R] MvPolynomial (Fin (N + 1)) S :=
    (mvPolyBaseChangeEquiv R S N).toLinearEquiv.restrictScalars R
  refine IsTensorProduct.of_equiv e fun s P ↦ ?_
  change mvPolyBaseChangeEquiv R S N (s ⊗ₜ[R] P) = s • MvPolynomial.map (algebraMap R S) P
  rw [mvPolyBaseChangeEquiv_tmul, Algebra.smul_def]
  rfl

/-- Base-change morphism `ℙ^N_S ⟶ ℙ^N_R` along `Spec S ⟶ Spec R`. -/
noncomputable def projBaseChangeMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (N : ℕ) : Proj (ProjHomog S N) ⟶ Proj (ProjHomog R N) :=
  Proj.map (mvPolyMapGraded R S N)
    (HomogeneousIdeal.irrelevant_le_map_of_isBaseChange (ProjHomog R N) (mvPolyMapGraded R S N)
      (mvPolyMapGraded_algebraMap R S N) (isBaseChange_mvPolyMapGraded R S N))

/-- `projBaseChangeMap R S N` exhibits `ℙ^N_S` as the fiber product `ℙ^N_R ×_{Spec R} Spec S`. -/
theorem isPullback_projBaseChangeMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (N : ℕ) :
    IsPullback (projBaseChangeMap R S N)
      (Proj.toSpecCoeff (ProjHomog S N)) (Proj.toSpecCoeff (ProjHomog R N))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  Proj.isPullback_map_of_isBaseChange (ProjHomog R N) (mvPolyMapGraded R S N)
    (mvPolyMapGraded_algebraMap R S N) (isBaseChange_mvPolyMapGraded R S N)

/-- Base-change morphism `Hilb^n(ℙ^N_S) ⟶ Hilb^n(ℙ^N_R)`. -/
noncomputable def hilbProjBaseChangeHom (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (N n : ℕ) :
    (hilbPointsRepProj S N n).scheme ⟶ (hilbPointsRepProj R N n).scheme :=
  hilbRepBaseChangeHom (isPullback_projBaseChangeMap R S N)
    (hilbPointsRepProj R N n) (hilbPointsRepProj S N n)

/-- `hilbProjBaseChangeHom R S N n` exhibits `Hilb^n(ℙ^N_S)` as the fiber product
`Hilb^n(ℙ^N_R) ×_{Spec R} Spec S`. -/
theorem isPullback_hilbProjBaseChangeHom (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (N n : ℕ) :
    IsPullback (hilbProjBaseChangeHom R S N n)
      (hilbPointsRepProj S N n).toBase (hilbPointsRepProj R N n).toBase
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  isPullback_hilbRepBaseChangeHom (isPullback_projBaseChangeMap R S N)
    (hilbPointsRepProj R N n) (hilbPointsRepProj S N n)

/-- Base-change morphism
`Gr(m + 1, H^0(ℙ^N_S, O(m + 1))) ⟶ Gr(m + 1, H^0(ℙ^N_R, O(m + 1)))`. -/
noncomputable def grassProjBaseChangeHom (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (N m : ℕ) :
    Module.Grassmannian.scheme S (ProjHomog S N (m + 1)) (m + 1) ⟶
      Module.Grassmannian.scheme R (ProjHomog R N (m + 1)) (m + 1) :=
  (Module.Grassmannian.schemeCongr (m + 1) (projHomogBaseChangeEquiv R S N (m + 1))).inv ≫
    Module.Grassmannian.baseChangeProj R S (ProjHomog R N (m + 1)) (m + 1)

/-- Definitional unfolding of `grassProjBaseChangeHom` as `schemeCongr.inv ≫ baseChangeProj`. -/
theorem grassProjBaseChangeHom_def (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (N m : ℕ) :
    grassProjBaseChangeHom R S N m =
      (Module.Grassmannian.schemeCongr (m + 1) (projHomogBaseChangeEquiv R S N (m + 1))).inv ≫
        Module.Grassmannian.baseChangeProj R S (ProjHomog R N (m + 1)) (m + 1) := by
  rfl

/-- `grassProjBaseChangeHom R S N m` exhibits `Gr(m + 1, H^0(ℙ^N_S, O(m + 1)))` as the fiber
product `Gr(m + 1, H^0(ℙ^N_R, O(m + 1))) ×_{Spec R} Spec S`. -/
theorem isPullback_grassProjBaseChangeHom (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (N m : ℕ) :
    IsPullback (grassProjBaseChangeHom R S N m)
      (Module.Grassmannian.toSpec S (ProjHomog S N (m + 1)) (m + 1))
      (Module.Grassmannian.toSpec R (ProjHomog R N (m + 1)) (m + 1))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  let e := Module.Grassmannian.schemeCongr (m + 1) (projHomogBaseChangeEquiv R S N (m + 1))
  refine (Module.Grassmannian.isPullback_baseChangeProj R S (ProjHomog R N (m + 1)) (m + 1)).of_iso
    e (.refl _) (.refl _) (.refl _) ?_ ?_ (by simp) (by simp)
  · dsimp only [grassProjBaseChangeHom, Iso.refl_hom]
    rw [Category.comp_id, Iso.hom_inv_id_assoc]
  · simp only [Iso.refl_hom, Category.comp_id, e, Module.Grassmannian.schemeCongr_hom]
    exact (Module.Grassmannian.schemeCongrHom_toSpec
      (projHomogBaseChangeEquiv R S N (m + 1))).symm

/-- Two ideal sheaves on `X` whose supports both lie inside an open `U` coincide whenever their
pullbacks to `U` coincide. -/
private lemma idealSheafData_eq_of_support_subset {X : Scheme.{u}} {I₁ I₂ : X.IdealSheafData}
    {U : X.Opens} (h₁ : (I₁.support : Set X) ⊆ U) (h₂ : (I₂.support : Set X) ⊆ U)
    (heq : I₁.comap U.ι = I₂.comap U.ι) : I₁ = I₂ := by
  let V : X.Opens :=
    ⟨((I₁.support : Set X) ∪ (I₂.support : Set X))ᶜ,
      (I₁.support.isClosed.union I₂.support.isClosed).isOpen_compl⟩
  let obj : Bool → Scheme.{u} := fun b ↦ match b with | true => U | false => V
  let f : ∀ b : Bool, obj b ⟶ X := fun b ↦ match b with | true => U.ι | false => V.ι
  have : ∀ b : Bool, IsOpenImmersion (f b) := fun b ↦ by
    cases b <;> dsimp only [f] <;> infer_instance
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers Bool obj f
    (fun x ↦ by
      by_cases hx : x ∈ (I₁.support : Set X) ∪ (I₂.support : Set X)
      · have hxU : x ∈ U := hx.elim (fun h ↦ h₁ h) (fun h ↦ h₂ h)
        exact ⟨true, ⟨x, hxU⟩, rfl⟩
      · exact ⟨false, ⟨x, hx⟩, rfl⟩)
  refine Scheme.IdealSheafData.ext_of_comap_openCover 𝒰 fun b ↦ ?_
  cases b with
  | true => exact heq
  | false =>
    have htop₁ : I₁.comap V.ι = ⊤ := (Scheme.IdealSheafData.comap_eq_top_iff I₁ V.ι).mpr <| by
      ext ⟨x, hxV⟩
      exact iff_of_true (fun hmem ↦ hxV (Or.inl hmem)) trivial
    have htop₂ : I₂.comap V.ι = ⊤ := (Scheme.IdealSheafData.comap_eq_top_iff I₂ V.ι).mpr <| by
      ext ⟨x, hxV⟩
      exact iff_of_true (fun hmem ↦ hxV (Or.inr hmem)) trivial
    exact htop₁.trans htop₂.symm

/-- On pure tensors `1 ⊗ₜ s`, `awayBaseChangeEquiv` agrees with `HomogeneousLocalization.Away.map`
along `mvPolyMapGraded`. -/
private lemma awayBaseChangeEquiv_one_tmul (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    {N d : ℕ} {F : MvPolynomial (Fin (N + 1)) R} (hF : F ∈ ProjHomog R N d)
    (s : Away (ProjHomog R N) F) :
    awayBaseChangeEquiv R S hF rfl ((1 : S) ⊗ₜ[R] s) =
      HomogeneousLocalization.Away.map (mvPolyMapGraded R S N) F s := by
  obtain ⟨k, P, hP, rfl⟩ := s.mk_surjective _ hF
  apply HomogeneousLocalization.val_injective
  refine (val_awayBaseChangeEquiv_tmul_mk R S hF rfl 1 k P hP).trans ?_
  rw [map_one, one_mul]
  exact ((congrArg HomogeneousLocalization.val
    (HomogeneousLocalization.Away.map_mk (mvPolyMapGraded R S N) F hF k P hP)).trans
    (HomogeneousLocalization.Away.val_mk (ProjHomog S N) k
      (Graded.map_mem (mvPolyMapGraded R S N) hF) _
      (Graded.map_mem (mvPolyMapGraded R S N) hP))).symm

private lemma awayι_comp_projBaseChangeMap (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    {N d : ℕ} {F : MvPolynomial (Fin (N + 1)) R} (hF : F ∈ ProjHomog R N d) (hd : 0 < d)
    {F' : MvPolynomial (Fin (N + 1)) S} (hF' : F' ∈ ProjHomog S N d)
    (hFmap : F' = MvPolynomial.map (algebraMap R S) F) :
    Proj.awayι (ProjHomog S N) F' hF' hd ≫ projBaseChangeMap R S N =
      Spec.map (CommRingCat.ofHom
        ((awayBaseChangeEquiv R S hF hFmap).toRingHom.comp
          Algebra.TensorProduct.includeRight.toRingHom)) ≫
        Proj.awayι (ProjHomog R N) F hF hd := by
  subst hFmap
  refine (Proj.awayι_comp_map (mvPolyMapGraded R S N) _ hd F hF).trans ?_
  congr 2
  apply CommRingCat.hom_ext
  ext s
  exact congrArg HomogeneousLocalization.val (awayBaseChangeEquiv_one_tmul R S hF s).symm

/-- Pullback of the coprime open cover of `Hilb^{m+1}(ℙ^N_R)` covers `Hilb^{m+1}(ℙ^N_S)`:
for every point `h`, there exists `idx : CoprimeProjIdx R N` whose base-changed chart contains `h`.
-/
private lemma hilbProjChart_baseChange_covers (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (N m : ℕ) (h : (hilbPointsRepProj S N (m + 1)).scheme) :
    ∃ (idx : CoprimeProjIdx R N)
      (x : Module.Grassmannian.hilbScheme S
        (Away (ProjHomog S N) (MvPolynomial.map (algebraMap R S) idx.F₁ *
          MvPolynomial.map (algebraMap R S) idx.F₂)) (m + 1)),
      hilbProjChartι S
        (coprime_mul_deg (map_mem_projHomog (algebraMap R S) idx.hF₁)
          (map_mem_projHomog (algebraMap R S) idx.hF₂))
        (Nat.succ_pos _) (m + 1) x = h := by
  let R_R := hilbPointsRepProj R N (m + 1)
  let R_S := hilbPointsRepProj S N (m + 1)
  let π_H := hilbProjBaseChangeHom R S N (m + 1)
  let hpb := isPullback_projBaseChangeMap R S N
  let 𝒰 := hilbProjCoprimeOpenCover R N m
  obtain ⟨(idx : CoprimeProjIdx R N), y, hy⟩ := 𝒰.exists_eq (π_H h)
  have hmemR : π_H h ∈ Set.range (hilbProjChartι R (coprime_mul_deg idx.hF₁ idx.hF₂)
      (Nat.succ_pos _) (m + 1)) := ⟨y, hy⟩
  rw [range_hilbProjChartι, mem_openSubfunctorOpen_iff] at hmemR
  let hF₁' := map_mem_projHomog (algebraMap R S) idx.hF₁
  let hF₂' := map_mem_projHomog (algebraMap R S) idx.hF₂
  have hmemS : h ∈ Set.range (hilbProjChartι S (coprime_mul_deg hF₁' hF₂')
      (Nat.succ_pos _) (m + 1)) := by
    rw [range_hilbProjChartι, mem_openSubfunctorOpen_iff]
    intro z hz
    -- Map `z` along the base-change pullback square to a point of `R_R.univIdeal.subscheme`
    -- lying over `π_H h`.
    let e := baseChangePullbackIso hpb (Over.mk R_S.toBase)
    let φπ : Over.mk (R_S.toBase ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) ⟶
        Over.mk R_R.toBase :=
      Over.homMk π_H (hilbRepBaseChangeHom_toBase hpb R_R R_S)
    let g := e.hom ≫ ((Over.pullback (Proj.toSpecCoeff (ProjHomog R N))).map φπ).left
    have hg_ideal : R_R.univIdeal.comap g = R_S.univIdeal := by
      dsimp only [g, φπ, π_H, hilbProjBaseChangeHom]
      rw [Scheme.IdealSheafData.comap_comp, comap_hilbRepBaseChangeHom_univIdeal hpb R_R R_S,
        ← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]
    have hgz_supp : g (R_S.univIdeal.subschemeι z) ∈ R_R.univIdeal.support := by
      have h1 : R_S.univIdeal.subschemeι z ∈ (R_R.univIdeal.comap g).support := by
        rw [hg_ideal]
        change R_S.univIdeal.subschemeι z ∈ (R_S.univIdeal.support : Set _)
        rw [← Scheme.IdealSheafData.range_subschemeι]
        exact ⟨z, rfl⟩
      rwa [Scheme.IdealSheafData.support_comap] at h1
    obtain ⟨w, hw⟩ : g (R_S.univIdeal.subschemeι z) ∈ Set.range R_R.univIdeal.subschemeι := by
      rwa [Scheme.IdealSheafData.range_subschemeι]
    have hw_over : (R_R.univIdeal.subschemeι ≫ pullback.fst R_R.toBase _) w = π_H h := by
      change pullback.fst R_R.toBase _ (R_R.univIdeal.subschemeι w) = π_H h
      rw [hw]
      change (g ≫ pullback.fst R_R.toBase _) (R_S.univIdeal.subschemeι z) = π_H h
      have hgfst : g ≫ pullback.fst R_R.toBase _ = pullback.fst R_S.toBase _ ≫ π_H := by
        have hfst : ((Over.pullback (Proj.toSpecCoeff (ProjHomog R N))).map φπ).left ≫
            pullback.fst R_R.toBase _ =
            pullback.fst (R_S.toBase ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) _ ≫ π_H :=
          overPullback_map_left_fst (Proj.toSpecCoeff (ProjHomog R N)) φπ
        dsimp only [g, e]
        rw [Category.assoc, hfst]
        exact baseChangePullbackIso_hom_fst_assoc hpb (Over.mk R_S.toBase) π_H
      rw [hgfst]
      change π_H ((R_S.univIdeal.subschemeι ≫ pullback.fst R_S.toBase _) z) = π_H h
      rw [hz]
    have hw_in_F := hmemR w hw_over
    rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι] at hw_in_F ⊢
    have hgsnd : g ≫ pullback.snd R_R.toBase _ =
        pullback.snd R_S.toBase _ ≫ projBaseChangeMap R S N := by
      have hsnd : ((Over.pullback (Proj.toSpecCoeff (ProjHomog R N))).map φπ).left ≫
          pullback.snd R_R.toBase _ =
          pullback.snd (R_S.toBase ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) _ :=
        overPullback_map_left_snd' (Proj.toSpecCoeff (ProjHomog R N)) φπ
      dsimp only [g, e]
      rw [Category.assoc, hsnd]
      exact baseChangePullbackIso_hom_snd hpb (Over.mk R_S.toBase)
    have hproj_eq :
        projBaseChangeMap R S N ((R_S.univIdeal.subschemeι ≫ pullback.snd R_S.toBase _) z) =
          (R_R.univIdeal.subschemeι ≫ pullback.snd R_R.toBase _) w := by
      change (pullback.snd R_S.toBase _ ≫ projBaseChangeMap R S N)
        (R_S.univIdeal.subschemeι z) = pullback.snd R_R.toBase _ (R_R.univIdeal.subschemeι w)
      rw [← hgsnd, Scheme.Hom.comp_apply, ← hw]
    have hpre : (R_S.univIdeal.subschemeι ≫ pullback.snd R_S.toBase _) z ∈
        projBaseChangeMap R S N ⁻¹ᵁ Proj.basicOpen (ProjHomog R N) (idx.F₁ * idx.F₂) := by
      change projBaseChangeMap R S N _ ∈ Proj.basicOpen (ProjHomog R N) (idx.F₁ * idx.F₂)
      rw [hproj_eq]
      exact hw_in_F
    rw [projBaseChangeMap, Proj.map_preimage_basicOpen] at hpre
    change _ ∈ Proj.basicOpen (ProjHomog S N)
      (MvPolynomial.map (algebraMap R S) idx.F₁ * MvPolynomial.map (algebraMap R S) idx.F₂)
    rwa [← map_mul]
  obtain ⟨x, hx⟩ := hmemS
  exact ⟨idx, x, hx⟩

/-- Auxiliary chart compatibility for `hilbProjBaseChangeHom`: pulling back the affine Grassmannian
point `N_S` along `e_away_B : B ⊗[R] Away R F ≃ₐ[B] B ⊗[S] Away S F'` matches the base-change
morphism `hilbProjBaseChangeHom` on the chart `hilbProjChartι`. -/
private lemma hilbProjBaseChangeHom_chart_comm (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] {N m D : ℕ}
    {F : MvPolynomial (Fin (N + 1)) R} {F' : MvPolynomial (Fin (N + 1)) S}
    (hF : F ∈ ProjHomog R N (2 * D + 1)) (hF' : F' ∈ ProjHomog S N (2 * D + 1))
    (hFmap : F' = MvPolynomial.map (algebraMap R S) F)
    {B : CommRingCat.{u}} [Algebra S B] [Algebra R B] [IsScalarTower R S B]
    (N_S : G(m + 1, B ⊗[S] Away (ProjHomog S N) F'; B)) (hN_S : N_S.hilbIdealLocus = ⊥)
    (N_R : G(m + 1, B ⊗[R] Away (ProjHomog R N) F; B)) (hN_R : N_R.hilbIdealLocus = ⊥)
    (hmem_NR : ∀ z : B ⊗[R] Away (ProjHomog R N) F,
      z ∈ N_R.toSubmodule ↔
        ((Algebra.TensorProduct.cancelBaseChange R S B B (Away (ProjHomog R N) F)).symm.trans
          (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[B] B)
            (awayBaseChangeEquiv R S hF hFmap))) z ∈ N_S.toSubmodule) :
    (Module.Grassmannian.schemeHilbIdealLocusHomEquiv S _ (m + 1) B ⟨N_S, hN_S⟩).1 ≫
        hilbProjChartι S hF' (Nat.succ_pos _) (m + 1) ≫ hilbProjBaseChangeHom R S N (m + 1) =
      (Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ (m + 1) B ⟨N_R, hN_R⟩).1 ≫
        hilbProjChartι R hF (Nat.succ_pos _) (m + 1) := by
  let R_R := hilbPointsRepProj R N (m + 1)
  let R_S := hilbPointsRepProj S N (m + 1)
  let π_H := hilbProjBaseChangeHom R S N (m + 1)
  let hpb := isPullback_projBaseChangeMap R S N
  let e_away_S : S ⊗[R] Away (ProjHomog R N) F ≃ₐ[S] Away (ProjHomog S N) F' :=
    awayBaseChangeEquiv R S hF hFmap
  let e_away_B : B ⊗[R] Away (ProjHomog R N) F ≃ₐ[B] B ⊗[S] Away (ProjHomog S N) F' :=
    (Algebra.TensorProduct.cancelBaseChange R S B B (Away (ProjHomog R N) F)).symm.trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[B] B) e_away_S)
  let g_S := Module.Grassmannian.schemeHilbIdealLocusHomEquiv S _ (m + 1) B ⟨N_S, hN_S⟩
  let g_R := Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ (m + 1) B ⟨N_R, hN_R⟩
  let fB_S := Spec.map (CommRingCat.ofHom (algebraMap S B))
  let fB_R := Spec.map (CommRingCat.ofHom (algebraMap R B))
  have hfB_eq : fB_S ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) = fB_R := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  let ψ_S : Over.mk fB_S ⟶ Over.mk R_S.toBase :=
    Over.homMk (g_S.1 ≫ hilbProjChartι S hF' (Nat.succ_pos _) (m + 1))
      (by dsimp only [Over.mk_hom]; rw [Category.assoc, hilbProjChartι_toBase, g_S.2])
  have hψS_w : ψ_S.left ≫ R_S.toBase = fB_S := Over.w ψ_S
  have hπ_toBase : π_H ≫ R_R.toBase =
      R_S.toBase ≫ Spec.map (CommRingCat.ofHom (algebraMap R S)) :=
    hilbRepBaseChangeHom_toBase hpb R_R R_S
  let ψ_lhs : Over.mk fB_R ⟶ Over.mk R_R.toBase :=
    Over.homMk (g_S.1 ≫ hilbProjChartι S hF' (Nat.succ_pos _) (m + 1) ≫ π_H)
      (by
        dsimp only [Over.mk_hom]
        rw [Category.assoc g_S.1, Category.assoc (hilbProjChartι S hF' (Nat.succ_pos _) (m + 1)),
          hπ_toBase, ← Category.assoc (hilbProjChartι S hF' (Nat.succ_pos _) (m + 1)),
          hilbProjChartι_toBase, ← Category.assoc g_S.1, g_S.2, hfB_eq])
  let ψ_rhs : Over.mk fB_R ⟶ Over.mk R_R.toBase :=
    Over.homMk (g_R.1 ≫ hilbProjChartι R hF (Nat.succ_pos _) (m + 1))
      (by dsimp only [Over.mk_hom]; rw [Category.assoc, hilbProjChartι_toBase, g_R.2])
  suffices hψ : ψ_lhs = ψ_rhs from congrArg CommaMorphism.left hψ
  refine R_R.hom_ext ?_
  let f_proj_R := Proj.toSpecCoeff (ProjHomog R N)
  let f_proj_S := Proj.toSpecCoeff (ProjHomog S N)
  let P_R : Scheme.{u} := pullback fB_R f_proj_R
  let P_S : Scheme.{u} := pullback fB_S f_proj_S
  let I_lhs : P_R.IdealSheafData :=
    R_R.univIdeal.comap ((Over.pullback f_proj_R).map ψ_lhs).left
  let I_rhs : P_R.IdealSheafData :=
    R_R.univIdeal.comap ((Over.pullback f_proj_R).map ψ_rhs).left
  let u_R := specTensorAwayToProjPullback (A := B) hF (Nat.succ_pos _)
  let u_S := specTensorAwayToProjPullback (A := B) hF' (Nat.succ_pos _)
  -- First identify `I_lhs` with `R_S.univIdeal` transported via `baseChangePullbackIso`.
  let eB : P_S ≅ P_R :=
    baseChangePullbackIso hpb (Over.mk fB_S) ≪≫ pullback.congrHom hfB_eq rfl
  have hI_lhs : I_lhs = (R_S.univIdeal.comap ((Over.pullback f_proj_S).map ψ_S).left).comap
      eB.inv := by
    let ψ_lhs_mid : Over.mk (fB_S ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) ⟶
        Over.mk R_R.toBase :=
      Over.homMk (ψ_S.left ≫ π_H)
        (by dsimp only [Over.mk_hom]; rw [Category.assoc, hπ_toBase, ← Category.assoc, hψS_w])
    have hmid_fac :
        (pullback.congrHom hfB_eq rfl).inv ≫
            ((Over.pullback f_proj_R).map ψ_lhs_mid).left =
          ((Over.pullback f_proj_R).map ψ_lhs).left := by
      refine pullback.hom_ext ?_ ?_ <;> simp [ψ_lhs, ψ_lhs_mid, ψ_S]
    have hmid_comap :
        R_R.univIdeal.comap ((Over.pullback f_proj_R).map ψ_lhs_mid).left =
          (R_S.univIdeal.comap ((Over.pullback f_proj_S).map ψ_S).left).comap
            (baseChangePullbackIso hpb (Over.mk fB_S)).inv := by
      let q_S : Over.mk (fB_S ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) ⟶
          Over.mk (R_S.toBase ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
        Over.homMk ψ_S.left (by dsimp only [Over.mk_hom]; rw [← Category.assoc, hψS_w])
      let q_π : Over.mk (R_S.toBase ≫ Spec.map (CommRingCat.ofHom (algebraMap R S))) ⟶
          Over.mk R_R.toBase :=
        Over.homMk π_H hπ_toBase
      have hcomp : ((Over.pullback f_proj_R).map ψ_lhs_mid).left =
          ((Over.pullback f_proj_R).map q_S).left ≫
            ((Over.pullback f_proj_R).map q_π).left := by
        have hq : ψ_lhs_mid = q_S ≫ q_π := Over.OverMorphism.ext rfl
        rw [hq, CategoryTheory.Functor.map_comp]; rfl
      have hnat_inv :
          (baseChangePullbackIso hpb (Over.mk fB_S)).inv ≫
              ((Over.pullback f_proj_S).map ψ_S).left =
            ((Over.pullback f_proj_R).map q_S).left ≫
              (baseChangePullbackIso hpb (Over.mk R_S.toBase)).inv := by
        dsimp only [f_proj_S, f_proj_R, q_S]
        rw [Iso.inv_comp_eq, ← Category.assoc, ← baseChangePullbackIso_nat hpb ψ_S,
          Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [hcomp, Scheme.IdealSheafData.comap_comp]
      dsimp only [q_π, π_H, hilbProjBaseChangeHom, f_proj_R]
      rw [comap_hilbRepBaseChangeHom_univIdeal hpb R_R R_S, ← Scheme.IdealSheafData.comap_comp,
        ← hnat_inv, Scheme.IdealSheafData.comap_comp]
    change R_R.univIdeal.comap ((Over.pullback f_proj_R).map ψ_lhs).left = _
    rw [← hmid_fac, Scheme.IdealSheafData.comap_comp, hmid_comap,
      ← Scheme.IdealSheafData.comap_comp]
    rfl
  -- Compatibility of `u_S`, `u_R`, `eB`, and `Spec.map e_away_B`.
  have hu_comm : u_S ≫ eB.hom = Spec.map (CommRingCat.ofHom e_away_B.toRingHom) ≫ u_R := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, specTensorAwayToProjPullback_fst]
      have heB_fst : eB.hom ≫ pullback.fst fB_R f_proj_R = pullback.fst fB_S f_proj_S := by
        dsimp only [eB]
        rw [Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.lift_fst,
          Category.comp_id]
        exact baseChangePullbackIso_hom_fst hpb (Over.mk fB_S)
      rw [heB_fst, specTensorAwayToProjPullback_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1; apply CommRingCat.hom_ext; ext b; exact (e_away_B.commutes b).symm
    · have heB_snd : eB.hom ≫ pullback.snd fB_R f_proj_R =
          pullback.snd fB_S f_proj_S ≫ projBaseChangeMap R S N := by
        dsimp only [eB]
        rw [Iso.trans_hom, Category.assoc, pullback.congrHom_hom, pullback.lift_snd,
          Category.comp_id]
        exact baseChangePullbackIso_hom_snd hpb (Over.mk fB_S)
      rw [Category.assoc, heB_snd, specTensorAwayToProjPullback_snd_assoc,
        Category.assoc, specTensorAwayToProjPullback_snd,
        ← Category.assoc (Spec.map (CommRingCat.ofHom e_away_B.toRingHom)),
        ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        awayι_comp_projBaseChangeMap R S hF (Nat.succ_pos _) hF' hFmap,
        ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1
  -- Both `I_lhs` and `I_rhs` are supported in `u_R.opensRange`.
  have hrange_uR : (u_R.opensRange : Set P_R) =
      (pullback.snd fB_R f_proj_R) ⁻¹' Set.range (Proj.awayι (ProjHomog R N) F hF
        (Nat.succ_pos _)) :=
    range_specTensorAwayToProjPullback (A := B) hF (Nat.succ_pos _)
  have hsupp_rhs : (I_rhs.support : Set P_R) ⊆ (u_R.opensRange : Set P_R) := by
    rw [hrange_uR, ← Scheme.IdealSheafData.range_subschemeι]
    rintro _ ⟨z, rfl⟩
    exact (range_subset_openSubfunctorOpen_iff R_R
      (Proj.awayι (ProjHomog R N) F hF (Nat.succ_pos _)) ψ_rhs).mp
      (by
        rw [← range_hilbProjChartι R hF (Nat.succ_pos _) (m + 1)]
        rintro _ ⟨t, rfl⟩
        exact ⟨g_R.1 t, rfl⟩) z
  have hsupp_lhs : (I_lhs.support : Set P_R) ⊆ (u_R.opensRange : Set P_R) := by
    rw [hrange_uR, hI_lhs, Scheme.IdealSheafData.support_comap]
    intro x hx
    rw [TopologicalSpace.Closeds.coe_preimage, Set.mem_preimage] at hx
    rw [← Scheme.IdealSheafData.range_subschemeι] at hx
    obtain ⟨z, hz⟩ := hx
    have hz_in_S := (range_subset_openSubfunctorOpen_iff R_S
      (Proj.awayι (ProjHomog S N) F' hF' (Nat.succ_pos _)) ψ_S).mp
      (by
        rw [← range_hilbProjChartι S hF' (Nat.succ_pos _) (m + 1)]
        rintro _ ⟨t, rfl⟩
        exact ⟨g_S.1 t, rfl⟩) z
    rw [← Scheme.Hom.coe_opensRange, Proj.opensRange_awayι] at hz_in_S ⊢
    have heB_snd : eB.inv ≫ pullback.snd fB_S f_proj_S ≫ projBaseChangeMap R S N =
        pullback.snd fB_R f_proj_R := by
      dsimp only [eB, f_proj_S, f_proj_R]
      have h1 := baseChangePullbackIso_inv_snd_pX hpb (Over.mk fB_S)
      dsimp only [Over.mk_hom] at h1
      rw [Iso.trans_inv, Category.assoc, h1, pullback.congrHom_inv, pullback.lift_snd,
        Category.comp_id]
    change pullback.snd fB_R f_proj_R x ∈ Proj.basicOpen (ProjHomog R N) F
    rw [← heB_snd]
    change projBaseChangeMap R S N (pullback.snd fB_S f_proj_S (eB.inv x)) ∈
      Proj.basicOpen (ProjHomog R N) F
    rw [← hz]
    change pullback.snd fB_S f_proj_S _ ∈
      projBaseChangeMap R S N ⁻¹ᵁ Proj.basicOpen (ProjHomog R N) F
    rw [projBaseChangeMap, Proj.map_preimage_basicOpen]
    change _ ∈ Proj.basicOpen (ProjHomog S N) (MvPolynomial.map (algebraMap R S) F)
    rwa [← hFmap]
  refine idealSheafData_eq_of_support_subset hsupp_lhs hsupp_rhs ?_
  have huR_fac : u_R.isoOpensRange.hom ≫ u_R.opensRange.ι = u_R := by simp
  suffices hcomap : I_lhs.comap u_R = I_rhs.comap u_R by
    rw [← Category.id_comp u_R.opensRange.ι, ← Iso.inv_hom_id u_R.isoOpensRange, Category.assoc,
      huR_fac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hcomap]
  have hR_ker : I_rhs.comap u_R =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (N_R.hilbIdeal hN_R)))).ker :=
    comap_hilbProj_univIdeal_chart hF (Nat.succ_pos _) N_R hN_R
  have hS_ker : (R_S.univIdeal.comap ((Over.pullback f_proj_S).map ψ_S).left).comap u_S =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (N_S.hilbIdeal hN_S)))).ker :=
    comap_hilbProj_univIdeal_chart hF' (Nat.succ_pos _) N_S hN_S
  have hL_ker : I_lhs.comap u_R =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (N_S.hilbIdeal hN_S)))).ker.comap
        (Spec.map (CommRingCat.ofHom e_away_B.symm.toRingHom)) := by
    have hu_inv : Spec.map (CommRingCat.ofHom e_away_B.symm.toRingHom) ≫ u_S =
        u_R ≫ eB.inv := by
      rw [Iso.eq_comp_inv, Category.assoc, hu_comm, ← Category.assoc, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      have hid : CommRingCat.ofHom (e_away_B.symm.toRingHom.comp e_away_B.toRingHom) = 𝟙 _ := by
        apply CommRingCat.hom_ext
        exact RingHom.ext fun x ↦ e_away_B.symm_apply_apply x
      rw [hid, Spec.map_id, Category.id_comp]
    rw [hI_lhs, ← Scheme.IdealSheafData.comap_comp, ← hu_inv, Scheme.IdealSheafData.comap_comp,
      hS_ker]
  rw [hL_ker, hR_ker]
  -- Compare the two affine kernels via the ring isomorphism `e_away_B`.
  let q_R := Ideal.Quotient.mk (N_R.hilbIdeal hN_R)
  let q_S := Ideal.Quotient.mk (N_S.hilbIdeal hN_S)
  have hIdeq : N_R.hilbIdeal hN_R = (N_S.hilbIdeal hN_S).comap e_away_B.toRingHom := by
    ext z; exact hmem_NR z
  let qIso : ((B ⊗[R] Away (ProjHomog R N) F) ⧸ N_R.hilbIdeal hN_R) ≃+*
      ((B ⊗[S] Away (ProjHomog S N) F') ⧸ N_S.hilbIdeal hN_S) :=
    Ideal.quotientEquiv (N_R.hilbIdeal hN_R) (N_S.hilbIdeal hN_S) e_away_B.toRingEquiv
      (by
        rw [hIdeq]
        exact (Ideal.map_comap_of_surjective e_away_B.toRingEquiv.toRingHom
          e_away_B.toRingEquiv.surjective _).symm)
  have : IsIso (CommRingCat.ofHom qIso.symm.toRingHom) :=
    inferInstanceAs (IsIso qIso.symm.toCommRingCatIso.hom)
  have : IsIso (CommRingCat.ofHom e_away_B.symm.toRingHom) :=
    inferInstanceAs (IsIso e_away_B.symm.toRingEquiv.toCommRingCatIso.hom)
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom q_S)) :=
    .spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hpb_q : IsPullback (Spec.map (CommRingCat.ofHom qIso.symm.toRingHom))
      (Spec.map (CommRingCat.ofHom q_R))
      (Spec.map (CommRingCat.ofHom q_S))
      (Spec.map (CommRingCat.ofHom e_away_B.symm.toRingHom)) := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 1
  exact (Scheme.IdealSheafData.ker_eq_comap_of_isPullback
    (Spec.map (CommRingCat.ofHom q_S)) hpb_q.flip).symm

/-- **Base-change compatibility of `hilbProjToGrass`**: for any commutative `R`-algebra `S`,
`hilbProjToGrass` commutes with base change along `Spec S ⟶ Spec R`. -/
theorem hilbProjBaseChangeHom_comp_hilbProjToGrass (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (N m : ℕ) :
    hilbProjBaseChangeHom R S N (m + 1) ≫ hilbProjToGrass R N m =
      hilbProjToGrass S N m ≫ grassProjBaseChangeHom R S N m := by
  let R_S := hilbPointsRepProj S N (m + 1)
  let π_H := hilbProjBaseChangeHom R S N (m + 1)
  let π_G := grassProjBaseChangeHom R S N m
  let 𝒰_S : R_S.scheme.OpenCover := Scheme.Cover.mkOfCovers (CoprimeProjIdx R N)
    (fun idx ↦ Module.Grassmannian.hilbScheme S
      (Away (ProjHomog S N) (MvPolynomial.map (algebraMap R S) idx.F₁ *
        MvPolynomial.map (algebraMap R S) idx.F₂)) (m + 1))
    (fun idx ↦ hilbProjChartι S
      (coprime_mul_deg (map_mem_projHomog (algebraMap R S) idx.hF₁)
        (map_mem_projHomog (algebraMap R S) idx.hF₂))
      (Nat.succ_pos _) (m + 1))
    (hilbProjChart_baseChange_covers R S N m)
  refine 𝒰_S.hom_ext _ _ fun (idx : CoprimeProjIdx R N) ↦ ?_
  let hF₁' := map_mem_projHomog (algebraMap R S) idx.hF₁
  let hF₂' := map_mem_projHomog (algebraMap R S) idx.hF₂
  let F := idx.F₁ * idx.F₂
  let F' := MvPolynomial.map (algebraMap R S) idx.F₁ * MvPolynomial.map (algebraMap R S) idx.F₂
  have hF : F ∈ ProjHomog R N (2 * idx.D + 1) := coprime_mul_deg idx.hF₁ idx.hF₂
  have hF' : F' ∈ ProjHomog S N (2 * idx.D + 1) := coprime_mul_deg hF₁' hF₂'
  have hFmap : F' = MvPolynomial.map (algebraMap R S) F := (map_mul _ idx.F₁ idx.F₂).symm
  let H_S := Module.Grassmannian.hilbScheme S (Away (ProjHomog S N) F') (m + 1)
  change hilbProjChartι S hF' (Nat.succ_pos _) (m + 1) ≫ π_H ≫ hilbProjToGrass R N m =
    hilbProjChartι S hF' (Nat.succ_pos _) (m + 1) ≫ hilbProjToGrass S N m ≫ π_G
  refine H_S.affineCover.hom_ext _ _ fun l ↦ ?_
  let C := H_S.affineCover.X l
  let B : CommRingCat.{u} := Γ(C, ⊤)
  let g : Spec B ⟶ H_S := C.isoSpec.inv ≫ H_S.affineCover.f l
  refine (cancel_epi C.isoSpec.inv).mp ?_
  change g ≫ hilbProjChartι S hF' (Nat.succ_pos _) (m + 1) ≫ π_H ≫ hilbProjToGrass R N m =
    g ≫ hilbProjChartι S hF' (Nat.succ_pos _) (m + 1) ≫ hilbProjToGrass S N m ≫ π_G
  let _ : Algebra S B :=
    (Spec.preimage (g ≫ Module.Grassmannian.hilbToSpec S _ (m + 1))).hom.toAlgebra
  let _ : Algebra R B := (RingHom.comp (algebraMap S B) (algebraMap R S)).toAlgebra
  have _ : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hgS : g ≫ Module.Grassmannian.hilbToSpec S _ (m + 1) =
      Spec.map (CommRingCat.ofHom (algebraMap S B)) := (Spec.map_preimage _).symm
  let N_S := (Module.Grassmannian.schemeHilbIdealLocusHomEquiv S _ (m + 1) B).symm ⟨g, hgS⟩
  have hg_eq : (Module.Grassmannian.schemeHilbIdealLocusHomEquiv S _ (m + 1) B
      ⟨N_S.1, N_S.2⟩).1 = g := by
    rw [Subtype.coe_eta, Equiv.apply_symm_apply]
  -- Transport `N_S` along `e_away_B : B ⊗[R] Away R F ≃ₐ[B] B ⊗[S] Away S F'`.
  let e_away_S : S ⊗[R] Away (ProjHomog R N) F ≃ₐ[S] Away (ProjHomog S N) F' :=
    awayBaseChangeEquiv R S hF hFmap
  let e_away_B : B ⊗[R] Away (ProjHomog R N) F ≃ₐ[B] B ⊗[S] Away (ProjHomog S N) F' :=
    (Algebra.TensorProduct.cancelBaseChange R S B B (Away (ProjHomog R N) F)).symm.trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[B] B) e_away_S)
  let N_R : G(m + 1, B ⊗[R] Away (ProjHomog R N) F; B) :=
    Module.Grassmannian.baseChangePointEquiv (R := R) (S := S)
      (Module.Grassmannian.mapLinearEquiv e_away_S.symm.toLinearEquiv N_S.1)
  have hmem_NR : ∀ z : B ⊗[R] Away (ProjHomog R N) F,
      z ∈ N_R.toSubmodule ↔ e_away_B z ∈ N_S.1.toSubmodule := fun z ↦ by
    dsimp only [N_R]
    rw [Module.Grassmannian.toSubmodule_baseChangePointEquiv,
      Module.Grassmannian.toSubmodule_mapLinearEquiv, ← Submodule.map_comp]
    have hinv : (AlgebraTensorModule.cancelBaseChange R S B B _).toLinearMap.comp
        (e_away_S.symm.toLinearEquiv.baseChange S B _ _).toLinearMap =
        e_away_B.symm.toLinearMap := by
      refine LinearMap.ext fun z ↦ ?_
      induction z using TensorProduct.inductionOn with
      | add u v hu hv => rw [map_add, map_add, hu, hv]
      | tmul b x =>
        change (AlgebraTensorModule.cancelBaseChange R S B B _) (b ⊗ₜ[S] e_away_S.symm x) =
          (Algebra.TensorProduct.cancelBaseChange R S B B _) (b ⊗ₜ[S] e_away_S.symm x)
        generalize e_away_S.symm x = w
        induction w using TensorProduct.inductionOn with
        | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
        | tmul s a =>
          rw [Algebra.TensorProduct.cancelBaseChange_tmul,
            AlgebraTensorModule.cancelBaseChange_tmul]
    rw [hinv, Submodule.mem_map_equiv]
    rfl
  have hN_R : N_R.hilbIdealLocus = ⊥ := by
    rw [Module.Grassmannian.hilbIdealLocus_eq_bot_iff]
    refine ⟨(N_S.1.hilbIdeal N_S.2).comap e_away_B.toRingHom, ?_⟩
    ext z
    exact (hmem_NR z).symm
  have hchart_comm : g ≫ hilbProjChartι S hF' (Nat.succ_pos _) (m + 1) ≫ π_H =
      (Module.Grassmannian.schemeHilbIdealLocusHomEquiv R _ (m + 1) B ⟨N_R, hN_R⟩).1 ≫
        hilbProjChartι R hF (Nat.succ_pos _) (m + 1) := by
    rw [← hg_eq]
    exact hilbProjBaseChangeHom_chart_comm R S hF hF' hFmap N_S.1 N_S.2 N_R hN_R hmem_NR
  -- Compare images in `Gr(m + 1, H^0(ℙ^N_R, O(m + 1)))`.
  rw [← Category.assoc (hilbProjChartι S hF' (Nat.succ_pos _) (m + 1)) π_H,
    ← Category.assoc g, hchart_comm, Category.assoc,
    hilbProjChartι_comp_hilbProjToGrass R idx.hF₁ idx.hF₂,
    ← Category.assoc (hilbProjChartι S hF' (Nat.succ_pos _) (m + 1)) (hilbProjToGrass S N m),
    hilbProjChartι_comp_hilbProjToGrass S hF₁' hF₂',
    schemeHilbIdealLocusHomEquiv_comp_hilbProjChartToGrass]
  conv_rhs => rw [← hg_eq]
  rw [schemeHilbIdealLocusHomEquiv_comp_hilbProjChartToGrass_assoc]
  dsimp only [π_G, grassProjBaseChangeHom]
  rw [Module.Grassmannian.schemeCongr_inv, Module.Grassmannian.toSchemeHom_schemeCongrHom_assoc,
    Module.Grassmannian.toSchemeHom_baseChangeProj]
  congr 1
  -- Check equality of Grassmannian points via submodule inclusion.
  ext z
  rw [mem_toSubmodule_hilbProjGrassPoint_iff]
  let e_M := projHomogBaseChangeEquiv R S N (m + 1)
  let e_MB : B ⊗[R] ProjHomog R N (m + 1) ≃ₗ[B] B ⊗[S] ProjHomog S N (m + 1) :=
    (AlgebraTensorModule.cancelBaseChange R S B B (ProjHomog R N (m + 1))).symm.trans
      (e_M.baseChange S B _ _)
  have hsec : e_away_B (LinearMap.baseChange B (projSectionMap R N (m + 1) idx.hF₁ idx.hF₂) z) =
      LinearMap.baseChange B (projSectionMap S N (m + 1) hF₁' hF₂') (e_MB z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul b P =>
      simp only [LinearMap.baseChange_tmul]
      change b ⊗ₜ[S] e_away_S ((1 : S) ⊗ₜ[R] projSectionMap R N (m + 1) idx.hF₁ idx.hF₂ P) =
        b ⊗ₜ[S] projSectionMap S N (m + 1) hF₁' hF₂' (e_M ((1 : S) ⊗ₜ[R] P))
      congr 1
      exact awayBaseChangeEquiv_tmul_projSectionMap R S idx.hF₁ idx.hF₂ 1 P
  have hmem_rhs : z ∈ (Module.Grassmannian.baseChangePointEquiv (R := R) (S := S)
      (Module.Grassmannian.mapLinearEquiv e_M.symm
        (hilbProjGrassPoint hF₁' hF₂' N_S.1 N_S.2))).toSubmodule ↔
      e_MB z ∈ (hilbProjGrassPoint hF₁' hF₂' N_S.1 N_S.2).toSubmodule := by
    rw [Module.Grassmannian.toSubmodule_baseChangePointEquiv,
      Module.Grassmannian.toSubmodule_mapLinearEquiv, ← Submodule.map_comp]
    have hinv : (AlgebraTensorModule.cancelBaseChange R S B B _).toLinearMap.comp
        (e_M.symm.baseChange S B _ _).toLinearMap = e_MB.symm.toLinearMap := by
      ext P; simp [e_MB, e_M]
    rw [hinv, Submodule.mem_map_equiv]
    rfl
  rw [hmem_rhs, mem_toSubmodule_hilbProjGrassPoint_iff, hmem_NR, hsec]

end ProjBaseChange

end TauCeti.AlgebraicGeometry
