module

public import PaperLib.AlgebraicGeometry.ArtinModuli.ArtinAxioms
public import PaperLib.AlgebraicGeometry.ArtinModuli.SmallExtension

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Stack Rim–Schlessinger Gluing and Framed Infinitesimal Deformations over `ℤ`

Pseudofunctor coherence and deformation-functor foundations for Schlessinger's formal versal
hull of a groupoid-valued scheme pseudofunctor `𝒳 : SchPseudofunctor.{u}` satisfying
Rim–Schlessinger homogeneity (`HasStackRimSchlessinger 𝒳`) and finite-dimensional tangent
spaces (`HasFiniteDimStackTangentSpaces 𝒳`).

## Main declarations

- `TauCeti.AlgebraicGeometry.mcIso`, `preimage_of_schemeIso`, `commRingCatPullbackIso`.
- `TauCeti.AlgebraicGeometry.stackRS_glue`, `stackRS_glue_iso`, `stackRS_glue_right`,
  `stackRS_glue_iso_right`.
- `TauCeti.AlgebraicGeometry.framedStackDeformSetoidZ`, `stackDeformFunctorZ`,
  `hasSchlessingerH0_stackDeformFunctorZ`, `hasSchlessingerH2_stackDeformFunctorZ`,
  `tangentSpaceZEquiv`, `hasSchlessingerH3_stackDeformFunctorZ`.
-/

@[expose] public section

open CategoryTheory Limits Opposite IsLocalRing DualNumber TrivSqZeroExt

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry
open PaperLib.CategoryTheory.Pseudofunctor (IsInGroupoids)
open scoped PaperLib.CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open PaperLib.AlgebraicGeometry.ArtinModuli
open TauCeti.Deformation
open TauCeti.Deformation.ArtinLocalAlg

attribute [local instance] uliftCategory

/-! ### 1. Pseudofunctor Coherence and Explicit Rim–Schlessinger Gluing -/

section RingPullbackGluing

/-- Canonical composition isomorphism `(𝒳.map gf)^* M ≅ (𝒳.map g)^* ((𝒳.map f)^* M)` for
`g ≫ f = gf`. -/
noncomputable abbrev mcIso {𝒳 : SchPseudofunctor.{u}} {X Y Z : Scheme.{u}}
    (M : 𝒳.obj (.mk (op X))) (f : Y ⟶ X) (g : Z ⟶ Y) (gf : Z ⟶ X) (h : g ≫ f = gf) :
    (𝒳.map gf.op.toLoc).toFunctor.obj M ≅
      (𝒳.map g.op.toLoc).toFunctor.obj ((𝒳.map f.op.toLoc).toFunctor.obj M) :=
  (Cat.Hom.toNatIso (𝒳.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, h]))).app M

/-- Naturality of `(mcIso _ f g gf h).hom` with respect to morphisms in `𝒳(X)`. -/
lemma mcIso_naturality {𝒳 : SchPseudofunctor.{u}} {X Y Z : Scheme.{u}}
    {M N : 𝒳.obj (.mk (op X))} (φ : M ⟶ N) (f : Y ⟶ X) (g : Z ⟶ Y) (gf : Z ⟶ X)
    (h : g ≫ f = gf) :
    (𝒳.map gf.op.toLoc).toFunctor.map φ ≫ (mcIso N f g gf h).hom =
      (mcIso M f g gf h).hom ≫
        (𝒳.map g.op.toLoc).toFunctor.map ((𝒳.map f.op.toLoc).toFunctor.map φ) :=
  (Cat.Hom.toNatIso (𝒳.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, h]))).hom.naturality φ

/-- Naturality of `(mcIso _ f g gf h).inv` with respect to morphisms in `𝒳(X)`. -/
lemma mcIso_inv_naturality {𝒳 : SchPseudofunctor.{u}} {X Y Z : Scheme.{u}}
    {M N : 𝒳.obj (.mk (op X))} (φ : M ⟶ N) (f : Y ⟶ X) (g : Z ⟶ Y) (gf : Z ⟶ X)
    (h : g ≫ f = gf) :
    (𝒳.map g.op.toLoc).toFunctor.map ((𝒳.map f.op.toLoc).toFunctor.map φ) ≫
        (mcIso N f g gf h).inv =
      (mcIso M f g gf h).inv ≫ (𝒳.map gf.op.toLoc).toFunctor.map φ :=
  (Cat.Hom.toNatIso (𝒳.mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, h]))).inv.naturality φ

/-- Associativity (pentagon) coherence for `mcIso` on a triple of composable scheme morphisms. -/
lemma mcIso_pentagon {𝒳 : SchPseudofunctor.{u}} {X Y Z W : Scheme.{u}}
    (M : 𝒳.obj (.mk (op X))) (f : Y ⟶ X) (g : Z ⟶ Y) (h : W ⟶ Z)
    (gf : Z ⟶ X) (hg : W ⟶ Y) (hgf : W ⟶ X)
    (h₁ : g ≫ f = gf) (h₂ : h ≫ g = hg) (h₃ : h ≫ gf = hgf) :
    (mcIso M gf h hgf h₃).hom ≫
        (𝒳.map h.op.toLoc).toFunctor.map (mcIso M f g gf h₁).hom =
      (mcIso M f hg hgf (by rw [← h₂, Category.assoc, h₁, h₃])).hom ≫
        (mcIso ((𝒳.map f.op.toLoc).toFunctor.obj M) g h hg h₂).hom :=
  𝒳.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app
    f.op.toLoc g.op.toLoc h.op.toLoc gf.op.toLoc hg.op.toLoc hgf.op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, h₁])
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, h₂])
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, h₃]) M

/-- Left unitality coherence relating `mcIso` with `𝒳.mapId` on `𝟙 X`. -/
lemma mcIso_id_left {𝒳 : SchPseudofunctor.{u}} {X Y : Scheme.{u}}
    (M : 𝒳.obj (.mk (op X))) (f : Y ⟶ X) :
    (mcIso M (𝟙 X) f f (Category.comp_id f)).hom ≫
        (𝒳.map f.op.toLoc).toFunctor.map
          ((Cat.Hom.toNatIso (𝒳.mapId (.mk (op X)))).hom.app M) =
      𝟙 _ := by
  have h := 𝒳.mapComp'_id_comp_hom_app f.op.toLoc M
  have hmc : (mcIso M (𝟙 X) f f (Category.comp_id f)).hom =
      (𝒳.mapComp' (𝟙 (LocallyDiscrete.mk (op X))) f.op.toLoc f.op.toLoc
        (Category.id_comp _)).hom.toNatTrans.app M := rfl
  rw [hmc, h]
  have h1 : (𝒳.mapId (.mk (op X))).inv.toNatTrans.app M ≫
      ((Cat.Hom.toNatIso (𝒳.mapId (.mk (op X)))).hom.app M) = 𝟙 M :=
    ((Cat.Hom.toNatIso (𝒳.mapId (.mk (op X)))).app M).inv_hom_id
  exact (CategoryTheory.Functor.map_comp _ _ _).symm.trans
    ((congrArg (𝒳.map f.op.toLoc).toFunctor.map h1).trans (CategoryTheory.Functor.map_id _ _))

/-- Right unitality coherence relating `mcIso` with `𝒳.mapId` on `𝟙 Y`. -/
lemma mcIso_id_right {𝒳 : SchPseudofunctor.{u}} {X Y : Scheme.{u}}
    (M : 𝒳.obj (.mk (op X))) (f : Y ⟶ X) :
    (mcIso M f (𝟙 Y) f (Category.id_comp f)).hom ≫
        ((Cat.Hom.toNatIso (𝒳.mapId (.mk (op Y)))).hom.app
          ((𝒳.map f.op.toLoc).toFunctor.obj M)) =
      𝟙 _ := by
  have h := 𝒳.mapComp'_comp_id_hom_app f.op.toLoc M
  have hmc : (mcIso M f (𝟙 Y) f (Category.id_comp f)).hom =
      (𝒳.mapComp' f.op.toLoc (𝟙 (LocallyDiscrete.mk (op Y))) f.op.toLoc
        (Category.comp_id _)).hom.toNatTrans.app M := rfl
  rw [hmc, h]
  exact ((Cat.Hom.toNatIso (𝒳.mapId (.mk (op Y)))).app
    ((𝒳.map f.op.toLoc).toFunctor.obj M)).inv_hom_id

/-- Pulling back along a scheme isomorphism `e : X ≅ Y` is full on morphisms. -/
lemma preimage_of_schemeIso {𝒳 : SchPseudofunctor.{u}} [IsInGroupoids 𝒳] {X Y : Scheme.{u}}
    (e : X ≅ Y) {w₁ w₂ : 𝒳.obj (.mk (op Y))}
    (ψ : (𝒳.map e.hom.op.toLoc).toFunctor.obj w₁ ⟶
      (𝒳.map e.hom.op.toLoc).toFunctor.obj w₂) :
    ∃ φ : w₁ ≅ w₂, (𝒳.map e.hom.op.toLoc).toFunctor.map φ.hom = ψ := by
  let idIso (Z : Scheme.{u}) (w : 𝒳.obj (.mk (op Z))) :
      (𝒳.map (𝟙 Z).op.toLoc).toFunctor.obj w ≅ w :=
    (Cat.Hom.toNatIso (𝒳.mapId (.mk (op Z)))).app w
  let dIso (w : 𝒳.obj (.mk (op Y))) :
      w ≅ (𝒳.map e.inv.op.toLoc).toFunctor.obj ((𝒳.map e.hom.op.toLoc).toFunctor.obj w) :=
    (idIso Y w).symm ≪≫ mcIso w e.hom e.inv (𝟙 Y) e.inv_hom_id
  let φHom : w₁ ⟶ w₂ :=
    (dIso w₁).hom ≫ (𝒳.map e.inv.op.toLoc).toFunctor.map ψ ≫ (dIso w₂).inv
  refine ⟨asIso φHom, ?_⟩
  let mX (w : 𝒳.obj (.mk (op Y))) :=
    mcIso ((𝒳.map e.hom.op.toLoc).toFunctor.obj w) e.inv e.hom (𝟙 X) e.hom_inv_id
  have hp : ∀ w : 𝒳.obj (.mk (op Y)),
      (𝒳.map e.hom.op.toLoc).toFunctor.map (dIso w).hom =
        (idIso X ((𝒳.map e.hom.op.toLoc).toFunctor.obj w)).inv ≫ (mX w).hom := by
    intro w
    have hd : (dIso w).hom =
        (idIso Y w).inv ≫ (mcIso w e.hom e.inv (𝟙 Y) e.inv_hom_id).hom := rfl
    rw [hd, CategoryTheory.Functor.map_comp]
    have hpent := mcIso_pentagon w e.hom e.inv e.hom (𝟙 Y) (𝟙 X) e.hom
      e.inv_hom_id e.hom_inv_id (Category.comp_id e.hom)
    have hL : (mcIso w (𝟙 Y) e.hom e.hom (Category.comp_id e.hom)).hom ≫
        (𝒳.map e.hom.op.toLoc).toFunctor.map (idIso Y w).hom = 𝟙 _ := mcIso_id_left w e.hom
    have hR : (mcIso w e.hom (𝟙 X) e.hom (Category.id_comp e.hom)).hom ≫
        (idIso X ((𝒳.map e.hom.op.toLoc).toFunctor.obj w)).hom = 𝟙 _ := mcIso_id_right w e.hom
    have hL' : (𝒳.map e.hom.op.toLoc).toFunctor.map (idIso Y w).inv =
        (mcIso w (𝟙 Y) e.hom e.hom (Category.comp_id e.hom)).hom := by
      have := congrArg (· ≫ (𝒳.map e.hom.op.toLoc).toFunctor.map (idIso Y w).inv) hL
      simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at this
      exact this.symm
    have hR' : (mcIso w e.hom (𝟙 X) e.hom (Category.id_comp e.hom)).hom =
        (idIso X ((𝒳.map e.hom.op.toLoc).toFunctor.obj w)).inv := by
      have := congrArg (· ≫ (idIso X ((𝒳.map e.hom.op.toLoc).toFunctor.obj w)).inv) hR
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp] at this
      exact this
    rw [hL', hpent, hR']
  have hpinv : ∀ w : 𝒳.obj (.mk (op Y)),
      (𝒳.map e.hom.op.toLoc).toFunctor.map (dIso w).inv =
        (mX w).inv ≫ (idIso X ((𝒳.map e.hom.op.toLoc).toFunctor.obj w)).hom := by
    intro w
    have h1 := hp w
    have h2 : (𝒳.map e.hom.op.toLoc).toFunctor.map (dIso w).hom ≫
        (𝒳.map e.hom.op.toLoc).toFunctor.map (dIso w).inv = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    rw [h1] at h2
    have h3 := congrArg (fun f ↦
      (mX w).inv ≫ (idIso X ((𝒳.map e.hom.op.toLoc).toFunctor.obj w)).hom ≫ f) h2
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      Category.comp_id] using h3
  dsimp only [asIso_hom, φHom]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hp w₁, hpinv w₂,
    Category.assoc]
  have hnat := mcIso_naturality ψ e.inv e.hom (𝟙 X) e.hom_inv_id
  dsimp only [mX]
  rw [← Category.assoc _ ((𝒳.map e.hom.op.toLoc).toFunctor.map _), ← hnat]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hnatId : (idIso X ((𝒳.map e.hom.op.toLoc).toFunctor.obj w₁)).inv ≫
      (𝒳.map (𝟙 X).op.toLoc).toFunctor.map ψ ≫
      (idIso X ((𝒳.map e.hom.op.toLoc).toFunctor.obj w₂)).hom = ψ := by
    have hn : (𝒳.map (𝟙 X).op.toLoc).toFunctor.map ψ ≫
        (idIso X ((𝒳.map e.hom.op.toLoc).toFunctor.obj w₂)).hom =
        (idIso X ((𝒳.map e.hom.op.toLoc).toFunctor.obj w₁)).hom ≫ ψ :=
      (Cat.Hom.toNatIso (𝒳.mapId (.mk (op X)))).hom.naturality ψ
    rw [hn, Iso.inv_hom_id_assoc]
  exact hnatId

/-- Any commutative ring `P` with jointly injective, fiber-surjective projections `p₁ : P ⟶ A'`
and `p₂ : P ⟶ B` over `π : A' ⟶ A ← B : g` is a categorical pullback in `CommRingCat`. -/
noncomputable def commRingCatPullbackIso {P A' B A : CommRingCat.{u}}
    (p₁ : P ⟶ A') (p₂ : P ⟶ B) (π : A' ⟶ A) (g : B ⟶ A)
    (hcomm : p₁ ≫ π = p₂ ≫ g)
    (hinj : ∀ x y : P, p₁.hom x = p₁.hom y → p₂.hom x = p₂.hom y → x = y)
    (hsurj : ∀ (a' : A') (b : B), π.hom a' = g.hom b →
      ∃ x : P, p₁.hom x = a' ∧ p₂.hom x = b) :
    P ≅ Limits.pullback π g := by
  have hLim : IsLimit (PullbackCone.mk p₁ p₂ hcomm) :=
    PullbackCone.IsLimit.mk hcomm
      (fun s ↦
        have hex : ∀ z : s.pt,
            ∃ x : P, p₁.hom x = s.fst.hom z ∧ p₂.hom x = s.snd.hom z := fun z ↦
          hsurj (s.fst.hom z) (s.snd.hom z)
            (congrArg (fun φ : s.pt ⟶ A ↦ φ.hom z) s.condition)
        let f : s.pt → P := fun z ↦ (hex z).choose
        have hf₁ : ∀ z, p₁.hom (f z) = s.fst.hom z := fun z ↦ (hex z).choose_spec.1
        have hf₂ : ∀ z, p₂.hom (f z) = s.snd.hom z := fun z ↦ (hex z).choose_spec.2
        CommRingCat.ofHom
          { toFun := f
            map_one' := hinj _ _ (by rw [hf₁, map_one, map_one]) (by rw [hf₂, map_one, map_one])
            map_mul' := fun x y ↦ hinj _ _
              (by rw [hf₁, map_mul, map_mul, hf₁, hf₁])
              (by rw [hf₂, map_mul, map_mul, hf₂, hf₂])
            map_zero' := hinj _ _
              (by rw [hf₁, map_zero, map_zero]) (by rw [hf₂, map_zero, map_zero])
            map_add' := fun x y ↦ hinj _ _
              (by rw [hf₁, map_add, map_add, hf₁, hf₁])
              (by rw [hf₂, map_add, map_add, hf₂, hf₂]) })
      (fun s ↦ CommRingCat.hom_ext <| RingHom.ext fun z ↦ by
        change p₁.hom _ = s.fst.hom z
        exact (hsurj (s.fst.hom z) (s.snd.hom z)
          (congrArg (fun φ : s.pt ⟶ A ↦ φ.hom z) s.condition)).choose_spec.1)
      (fun s ↦ CommRingCat.hom_ext <| RingHom.ext fun z ↦ by
        change p₂.hom _ = s.snd.hom z
        exact (hsurj (s.fst.hom z) (s.snd.hom z)
          (congrArg (fun φ : s.pt ⟶ A ↦ φ.hom z) s.condition)).choose_spec.2)
      (fun s m hm₁ hm₂ ↦ CommRingCat.hom_ext <| RingHom.ext fun z ↦ hinj _ _
        (by
          have h1 := congrArg (fun φ : s.pt ⟶ A' ↦ φ.hom z) hm₁
          exact h1.trans (hsurj (s.fst.hom z) (s.snd.hom z)
            (congrArg (fun φ : s.pt ⟶ A ↦ φ.hom z) s.condition)).choose_spec.1.symm)
        (by
          have h2 := congrArg (fun φ : s.pt ⟶ B ↦ φ.hom z) hm₂
          exact h2.trans (hsurj (s.fst.hom z) (s.snd.hom z)
            (congrArg (fun φ : s.pt ⟶ A ↦ φ.hom z) s.condition)).choose_spec.2.symm))
  exact IsLimit.conePointUniqueUpToIso hLim (limit.isLimit (cospan π g))

/-- First pullback projection identity for `commRingCatPullbackIso`. -/
@[simp]
lemma commRingCatPullbackIso_hom_fst {P A' B A : CommRingCat.{u}}
    (p₁ : P ⟶ A') (p₂ : P ⟶ B) (π : A' ⟶ A) (g : B ⟶ A)
    (hcomm : p₁ ≫ π = p₂ ≫ g)
    (hinj : ∀ x y : P, p₁.hom x = p₁.hom y → p₂.hom x = p₂.hom y → x = y)
    (hsurj : ∀ (a' : A') (b : B), π.hom a' = g.hom b →
      ∃ x : P, p₁.hom x = a' ∧ p₂.hom x = b) :
    (commRingCatPullbackIso p₁ p₂ π g hcomm hinj hsurj).hom ≫ pullback.fst π g = p₁ :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.left

/-- Second pullback projection identity for `commRingCatPullbackIso`. -/
@[simp]
lemma commRingCatPullbackIso_hom_snd {P A' B A : CommRingCat.{u}}
    (p₁ : P ⟶ A') (p₂ : P ⟶ B) (π : A' ⟶ A) (g : B ⟶ A)
    (hcomm : p₁ ≫ π = p₂ ≫ g)
    (hinj : ∀ x y : P, p₁.hom x = p₁.hom y → p₂.hom x = p₂.hom y → x = y)
    (hsurj : ∀ (a' : A') (b : B), π.hom a' = g.hom b →
      ∃ x : P, p₁.hom x = a' ∧ p₂.hom x = b) :
    (commRingCatPullbackIso p₁ p₂ π g hcomm hinj hsurj).hom ≫ pullback.snd π g = p₂ :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.right

/-- **Rim–Schlessinger gluing on an explicit ring fiber product**: given `P ≃ A' ×_A B` with
`π : A' ⟶ A` surjective and square-zero, any pair `(y', z)` with
`α : (Spec π)^* y' ≅ (Spec g)^* z` glues to `w ∈ 𝒳(Spec P)` with compatible projection
isomorphisms `e₁ : (Spec p₁)^* w ≅ y'` and `e₂ : (Spec p₂)^* w ≅ z`. -/
theorem stackRS_glue (𝒳 : SchPseudofunctor.{u}) [HasStackRimSchlessinger 𝒳]
    {P A' B A : CommRingCat.{u}} (p₁ : P ⟶ A') (p₂ : P ⟶ B) (π : A' ⟶ A) (g : B ⟶ A)
    (hcomm : p₁ ≫ π = p₂ ≫ g)
    (hinj : ∀ x y : P, p₁.hom x = p₁.hom y → p₂.hom x = p₂.hom y → x = y)
    (hsurj : ∀ (a' : A') (b : B), π.hom a' = g.hom b →
      ∃ x : P, p₁.hom x = a' ∧ p₂.hom x = b)
    (hπ_surj : Function.Surjective π.hom) (hπ_sq : RingHom.ker π.hom ^ 2 = ⊥)
    (y' : 𝒳.obj (.mk (op (Spec A')))) (z : 𝒳.obj (.mk (op (Spec B))))
    (α : (𝒳.map (Spec.map π).op.toLoc).toFunctor.obj y' ≅
      (𝒳.map (Spec.map g).op.toLoc).toFunctor.obj z) :
    ∃ (w : 𝒳.obj (.mk (op (Spec P))))
      (e₁ : (𝒳.map (Spec.map p₁).op.toLoc).toFunctor.obj w ≅ y')
      (e₂ : (𝒳.map (Spec.map p₂).op.toLoc).toFunctor.obj w ≅ z),
      (mcIso w (Spec.map p₁) (Spec.map π) (Spec.map (p₁ ≫ π))
        (by rw [← Spec.map_comp])).hom ≫
        (𝒳.map (Spec.map π).op.toLoc).toFunctor.map e₁.hom ≫ α.hom =
      (mcIso w (Spec.map p₂) (Spec.map g) (Spec.map (p₁ ≫ π))
        (by rw [← Spec.map_comp, hcomm])).hom ≫
        (𝒳.map (Spec.map g).op.toLoc).toFunctor.map e₂.hom := by
  have : (stackRSComparison 𝒳 π g).IsEquivalence :=
    HasStackRimSchlessinger.isEquivalence π g hπ_surj hπ_sq
  let eRing : P ≅ pullback π g := commRingCatPullbackIso p₁ p₂ π g hcomm hinj hsurj
  have he₁ : eRing.hom ≫ pullback.fst π g = p₁ :=
    commRingCatPullbackIso_hom_fst p₁ p₂ π g hcomm hinj hsurj
  have he₂ : eRing.hom ≫ pullback.snd π g = p₂ :=
    commRingCatPullbackIso_hom_snd p₁ p₂ π g hcomm hinj hsurj
  let t : CategoricalPullback (𝒳.map (Spec.map π).op.toLoc).toFunctor
      (𝒳.map (Spec.map g).op.toLoc).toFunctor := .mk y' z α
  let u := (stackRSComparison 𝒳 π g).objPreimage t
  let eu : (stackRSComparison 𝒳 π g).obj u ≅ t :=
    (stackRSComparison 𝒳 π g).objObjPreimageIso t
  let w : 𝒳.obj (.mk (op (Spec P))) := (𝒳.map (Spec.map eRing.inv).op.toLoc).toFunctor.obj u
  have h₁ : Spec.map p₁ ≫ Spec.map eRing.inv = Spec.map (pullback.fst π g) := by
    rw [← Spec.map_comp, ← he₁, Iso.inv_hom_id_assoc]
  have h₂ : Spec.map p₂ ≫ Spec.map eRing.inv = Spec.map (pullback.snd π g) := by
    rw [← Spec.map_comp, ← he₂, Iso.inv_hom_id_assoc]
  have h₁π : Spec.map (p₁ ≫ π) ≫ Spec.map eRing.inv =
      Spec.map (pullback.fst π g ≫ π) := by
    rw [← Spec.map_comp, ← he₁, ← Category.assoc, Iso.inv_hom_id_assoc]
  let i₁ := mcIso u (Spec.map eRing.inv) (Spec.map p₁) (Spec.map (pullback.fst π g)) h₁
  let i₂ := mcIso u (Spec.map eRing.inv) (Spec.map p₂) (Spec.map (pullback.snd π g)) h₂
  let e₁ : (𝒳.map (Spec.map p₁).op.toLoc).toFunctor.obj w ≅ y' :=
    i₁.symm ≪≫ (CategoricalPullback.π₁ _ _).mapIso eu
  let e₂ : (𝒳.map (Spec.map p₂).op.toLoc).toFunctor.obj w ≅ z :=
    i₂.symm ≪≫ (CategoricalPullback.π₂ _ _).mapIso eu
  refine ⟨w, e₁, e₂, ?_⟩
  let fL : (𝒳.map (Spec.map (pullback.fst π g)).op.toLoc).toFunctor.obj u ⟶ y' := eu.hom.fst
  let fR : (𝒳.map (Spec.map (pullback.snd π g)).op.toLoc).toFunctor.obj u ⟶ z := eu.hom.snd
  have hcomm_u : (𝒳.map (Spec.map π).op.toLoc).toFunctor.map fL ≫ α.hom =
      ((mcIso u (Spec.map (pullback.fst π g)) (Spec.map π)
        (Spec.map (pullback.fst π g ≫ π)) (by rw [← Spec.map_comp])).inv ≫
      (mcIso u (Spec.map (pullback.snd π g)) (Spec.map g)
        (Spec.map (pullback.fst π g ≫ π))
        (by rw [← Spec.map_comp, pullback.condition])).hom) ≫
      (𝒳.map (Spec.map g).op.toLoc).toFunctor.map fR := eu.hom.w
  have hp1 := mcIso_pentagon u (Spec.map eRing.inv) (Spec.map p₁) (Spec.map π)
    (Spec.map (pullback.fst π g)) (Spec.map (p₁ ≫ π))
    (Spec.map (pullback.fst π g ≫ π)) h₁ (by rw [← Spec.map_comp])
    (by rw [← Spec.map_comp])
  have hp2 := mcIso_pentagon u (Spec.map eRing.inv) (Spec.map p₂) (Spec.map g)
    (Spec.map (pullback.snd π g)) (Spec.map (p₁ ≫ π))
    (Spec.map (pullback.fst π g ≫ π)) h₂ (by rw [← Spec.map_comp, hcomm])
    (by rw [← Spec.map_comp, pullback.condition])
  have hp1' :
      (mcIso w (Spec.map p₁) (Spec.map π) (Spec.map (p₁ ≫ π))
          (by rw [← Spec.map_comp])).hom ≫
        (𝒳.map (Spec.map π).op.toLoc).toFunctor.map i₁.inv =
      (mcIso u (Spec.map eRing.inv) (Spec.map (p₁ ≫ π))
        (Spec.map (pullback.fst π g ≫ π)) h₁π).inv ≫
      (mcIso u (Spec.map (pullback.fst π g)) (Spec.map π)
        (Spec.map (pullback.fst π g ≫ π)) (by rw [← Spec.map_comp])).hom := by
    have := congrArg (fun f ↦
      (mcIso u (Spec.map eRing.inv) (Spec.map (p₁ ≫ π))
        (Spec.map (pullback.fst π g ≫ π)) h₁π).inv ≫ f ≫
      (𝒳.map (Spec.map π).op.toLoc).toFunctor.map i₁.inv) hp1.symm
    dsimp only [i₁, w] at this ⊢
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id] at this
    exact this
  have hp2' :
      (mcIso w (Spec.map p₂) (Spec.map g) (Spec.map (p₁ ≫ π))
          (by rw [← Spec.map_comp, hcomm])).hom ≫
        (𝒳.map (Spec.map g).op.toLoc).toFunctor.map i₂.inv =
      (mcIso u (Spec.map eRing.inv) (Spec.map (p₁ ≫ π))
        (Spec.map (pullback.fst π g ≫ π)) h₁π).inv ≫
      (mcIso u (Spec.map (pullback.snd π g)) (Spec.map g)
        (Spec.map (pullback.fst π g ≫ π))
        (by rw [← Spec.map_comp, pullback.condition])).hom := by
    have := congrArg (fun f ↦
      (mcIso u (Spec.map eRing.inv) (Spec.map (p₁ ≫ π))
        (Spec.map (pullback.fst π g ≫ π)) h₁π).inv ≫ f ≫
      (𝒳.map (Spec.map g).op.toLoc).toFunctor.map i₂.inv) hp2.symm
    dsimp only [i₂, w] at this ⊢
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← CategoryTheory.Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id] at this
    exact this
  have he1_map : (𝒳.map (Spec.map π).op.toLoc).toFunctor.map e₁.hom =
      (𝒳.map (Spec.map π).op.toLoc).toFunctor.map i₁.inv ≫
        (𝒳.map (Spec.map π).op.toLoc).toFunctor.map fL :=
    CategoryTheory.Functor.map_comp _ i₁.inv fL
  have he2_map : (𝒳.map (Spec.map g).op.toLoc).toFunctor.map e₂.hom =
      (𝒳.map (Spec.map g).op.toLoc).toFunctor.map i₂.inv ≫
        (𝒳.map (Spec.map g).op.toLoc).toFunctor.map fR :=
    CategoryTheory.Functor.map_comp _ i₂.inv fR
  rw [he1_map, he2_map, Category.assoc, reassoc_of% hp1', reassoc_of% hp2',
    hcomm_u, Category.assoc, Iso.hom_inv_id_assoc]

/-- **Rim–Schlessinger isomorphism descent on an explicit ring fiber product**: given
`P ≃ A' ×_A B` with `π : A' ⟶ A` surjective and square-zero, compatible isomorphisms
`e₁ : (Spec p₁)^* w₁ ≅ (Spec p₁)^* w₂` and
`e₂ : (Spec p₂)^* w₁ ≅ (Spec p₂)^* w₂` descend to `e : w₁ ≅ w₂`. -/
theorem stackRS_glue_iso (𝒳 : SchPseudofunctor.{u}) [IsInGroupoids 𝒳]
    [HasStackRimSchlessinger 𝒳]
    {P A' B A : CommRingCat.{u}} (p₁ : P ⟶ A') (p₂ : P ⟶ B) (π : A' ⟶ A) (g : B ⟶ A)
    (hcomm : p₁ ≫ π = p₂ ≫ g)
    (hinj : ∀ x y : P, p₁.hom x = p₁.hom y → p₂.hom x = p₂.hom y → x = y)
    (hsurj : ∀ (a' : A') (b : B), π.hom a' = g.hom b →
      ∃ x : P, p₁.hom x = a' ∧ p₂.hom x = b)
    (hπ_surj : Function.Surjective π.hom) (hπ_sq : RingHom.ker π.hom ^ 2 = ⊥)
    {w₁ w₂ : 𝒳.obj (.mk (op (Spec P)))}
    (e₁ : (𝒳.map (Spec.map p₁).op.toLoc).toFunctor.obj w₁ ≅
      (𝒳.map (Spec.map p₁).op.toLoc).toFunctor.obj w₂)
    (e₂ : (𝒳.map (Spec.map p₂).op.toLoc).toFunctor.obj w₁ ≅
      (𝒳.map (Spec.map p₂).op.toLoc).toFunctor.obj w₂)
    (hcompat :
      (𝒳.map (Spec.map π).op.toLoc).toFunctor.map e₁.hom ≫
        (mcIso w₂ (Spec.map p₁) (Spec.map π) (Spec.map (p₁ ≫ π))
          (by rw [← Spec.map_comp])).inv ≫
        (mcIso w₂ (Spec.map p₂) (Spec.map g) (Spec.map (p₁ ≫ π))
          (by rw [← Spec.map_comp, hcomm])).hom =
      (mcIso w₁ (Spec.map p₁) (Spec.map π) (Spec.map (p₁ ≫ π))
          (by rw [← Spec.map_comp])).inv ≫
        (mcIso w₁ (Spec.map p₂) (Spec.map g) (Spec.map (p₁ ≫ π))
          (by rw [← Spec.map_comp, hcomm])).hom ≫
        (𝒳.map (Spec.map g).op.toLoc).toFunctor.map e₂.hom) :
    ∃ e : w₁ ≅ w₂,
      (𝒳.map (Spec.map p₁).op.toLoc).toFunctor.map e.hom = e₁.hom ∧
      (𝒳.map (Spec.map p₂).op.toLoc).toFunctor.map e.hom = e₂.hom := by
  have : (stackRSComparison 𝒳 π g).IsEquivalence :=
    HasStackRimSchlessinger.isEquivalence π g hπ_surj hπ_sq
  let eRing : P ≅ pullback π g := commRingCatPullbackIso p₁ p₂ π g hcomm hinj hsurj
  have he₁ : eRing.hom ≫ pullback.fst π g = p₁ :=
    commRingCatPullbackIso_hom_fst p₁ p₂ π g hcomm hinj hsurj
  have he₂ : eRing.hom ≫ pullback.snd π g = p₂ :=
    commRingCatPullbackIso_hom_snd p₁ p₂ π g hcomm hinj hsurj
  let u₁ := (𝒳.map (Spec.map eRing.hom).op.toLoc).toFunctor.obj w₁
  let u₂ := (𝒳.map (Spec.map eRing.hom).op.toLoc).toFunctor.obj w₂
  have h₁ : Spec.map (pullback.fst π g) ≫ Spec.map eRing.hom = Spec.map p₁ := by
    rw [← Spec.map_comp, he₁]
  have h₂ : Spec.map (pullback.snd π g) ≫ Spec.map eRing.hom = Spec.map p₂ := by
    rw [← Spec.map_comp, he₂]
  have h₁₂ : Spec.map (pullback.fst π g ≫ π) ≫ Spec.map eRing.hom =
      Spec.map (p₁ ≫ π) := by
    rw [← Spec.map_comp, ← Category.assoc, he₁]
  let c₁ (w : 𝒳.obj (.mk (op (Spec P)))) :=
    mcIso w (Spec.map eRing.hom) (Spec.map (pullback.fst π g)) (Spec.map p₁) h₁
  let c₂ (w : 𝒳.obj (.mk (op (Spec P)))) :=
    mcIso w (Spec.map eRing.hom) (Spec.map (pullback.snd π g)) (Spec.map p₂) h₂
  let cMid (w : 𝒳.obj (.mk (op (Spec P)))) :=
    mcIso w (Spec.map eRing.hom) (Spec.map (pullback.fst π g ≫ π))
      (Spec.map (p₁ ≫ π)) h₁₂
  let b₁ (w : 𝒳.obj (.mk (op (Spec P)))) :=
    mcIso w (Spec.map p₁) (Spec.map π) (Spec.map (p₁ ≫ π)) (by rw [← Spec.map_comp])
  let b₂ (w : 𝒳.obj (.mk (op (Spec P)))) :=
    mcIso w (Spec.map p₂) (Spec.map g) (Spec.map (p₁ ≫ π)) (by rw [← Spec.map_comp, hcomm])
  let a₁ (w : 𝒳.obj (.mk (op (Spec P)))) :=
    mcIso ((𝒳.map (Spec.map eRing.hom).op.toLoc).toFunctor.obj w)
      (Spec.map (pullback.fst π g)) (Spec.map π)
      (Spec.map (pullback.fst π g ≫ π)) (by rw [← Spec.map_comp])
  let a₂ (w : 𝒳.obj (.mk (op (Spec P)))) :=
    mcIso ((𝒳.map (Spec.map eRing.hom).op.toLoc).toFunctor.obj w)
      (Spec.map (pullback.snd π g)) (Spec.map g)
      (Spec.map (pullback.fst π g ≫ π)) (by rw [← Spec.map_comp, pullback.condition])
  have hp1 : ∀ w, (b₁ w).hom ≫ (𝒳.map (Spec.map π).op.toLoc).toFunctor.map (c₁ w).hom =
      (cMid w).hom ≫ (a₁ w).hom := fun w ↦
    mcIso_pentagon w (Spec.map eRing.hom) (Spec.map (pullback.fst π g)) (Spec.map π)
      (Spec.map p₁) (Spec.map (pullback.fst π g ≫ π)) (Spec.map (p₁ ≫ π))
      h₁ (by rw [← Spec.map_comp]) (by rw [← Spec.map_comp])
  have hp2 : ∀ w, (b₂ w).hom ≫ (𝒳.map (Spec.map g).op.toLoc).toFunctor.map (c₂ w).hom =
      (cMid w).hom ≫ (a₂ w).hom := fun w ↦
    mcIso_pentagon w (Spec.map eRing.hom) (Spec.map (pullback.snd π g)) (Spec.map g)
      (Spec.map p₂) (Spec.map (pullback.fst π g ≫ π)) (Spec.map (p₁ ≫ π))
      h₂ (by rw [← Spec.map_comp, pullback.condition]) (by rw [← Spec.map_comp, hcomm])
  let Fπ := (𝒳.map (Spec.map π).op.toLoc).toFunctor
  let Fg := (𝒳.map (Spec.map g).op.toLoc).toFunctor
  have h12 : ∀ w, Fπ.map (c₁ w).hom ≫ (a₁ w).inv ≫ (a₂ w).hom =
      (b₁ w).inv ≫ (b₂ w).hom ≫ Fg.map (c₂ w).hom := fun w ↦ by
    have hL : Fπ.map (c₁ w).hom ≫ (a₁ w).inv = (b₁ w).inv ≫ (cMid w).hom := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]; exact hp1 w
    rw [← Category.assoc, hL, Category.assoc, ← hp2 w]
  let φ : (stackRSComparison 𝒳 π g).obj u₁ ⟶ (stackRSComparison 𝒳 π g).obj u₂ :=
    { fst := (c₁ w₁).inv ≫ e₁.hom ≫ (c₁ w₂).hom
      snd := (c₂ w₁).inv ≫ e₂.hom ≫ (c₂ w₂).hom
      w := by
        have hstep : Fπ.map ((c₁ w₁).inv ≫ e₁.hom ≫ (c₁ w₂).hom) ≫
              (a₁ w₂).inv ≫ (a₂ w₂).hom =
            (a₁ w₁).inv ≫ (a₂ w₁).hom ≫
              Fg.map ((c₂ w₁).inv ≫ e₂.hom ≫ (c₂ w₂).hom) := by
          simp only [CategoryTheory.Functor.map_comp, Category.assoc]
          rw [h12 w₂, reassoc_of% hcompat]
          have h12_inv : Fπ.map (c₁ w₁).inv ≫ (b₁ w₁).inv ≫ (b₂ w₁).hom =
              (a₁ w₁).inv ≫ (a₂ w₁).hom ≫ Fg.map (c₂ w₁).inv := by
            have := congrArg (fun f ↦
              Fπ.map (c₁ w₁).inv ≫ f ≫ Fg.map (c₂ w₁).inv) (h12 w₁).symm
            simp only [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
              CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
              ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id] at this
            rw [Category.comp_id] at this
            exact this
          dsimp only [b₁, b₂] at h12_inv
          rw [reassoc_of% h12_inv]
        change Fπ.map ((c₁ w₁).inv ≫ e₁.hom ≫ (c₁ w₂).hom) ≫
            (a₁ w₂).inv ≫ (a₂ w₂).hom =
          ((a₁ w₁).inv ≫ (a₂ w₁).hom) ≫
            Fg.map ((c₂ w₁).inv ≫ e₂.hom ≫ (c₂ w₂).hom)
        rw [Category.assoc]; exact hstep }
  let ψ : u₁ ⟶ u₂ := (stackRSComparison 𝒳 π g).preimage φ
  have hψ : (stackRSComparison 𝒳 π g).map ψ = φ :=
    (stackRSComparison 𝒳 π g).map_preimage φ
  let eSpec : Spec (pullback π g) ≅ Spec P :=
    { hom := Spec.map eRing.hom
      inv := Spec.map eRing.inv
      hom_inv_id := by rw [← Spec.map_comp, eRing.inv_hom_id, Spec.map_id]
      inv_hom_id := by rw [← Spec.map_comp, eRing.hom_inv_id, Spec.map_id] }
  obtain ⟨e, he⟩ := preimage_of_schemeIso eSpec ψ
  have he_hom : (𝒳.map (Spec.map eRing.hom).op.toLoc).toFunctor.map e.hom = ψ := he
  refine ⟨e, ?_, ?_⟩
  · have hnat := mcIso_naturality e.hom (Spec.map eRing.hom)
      (Spec.map (pullback.fst π g)) (Spec.map p₁) h₁
    have hψ₁ : (𝒳.map (Spec.map (pullback.fst π g)).op.toLoc).toFunctor.map ψ =
        (c₁ w₁).inv ≫ e₁.hom ≫ (c₁ w₂).hom := congrArg CategoricalPullback.Hom.fst hψ
    rw [he_hom, hψ₁] at hnat
    have := congrArg (· ≫ (c₁ w₂).inv) hnat
    dsimp only [c₁] at this
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc] using this
  · have hnat := mcIso_naturality e.hom (Spec.map eRing.hom)
      (Spec.map (pullback.snd π g)) (Spec.map p₂) h₂
    have hψ₂ : (𝒳.map (Spec.map (pullback.snd π g)).op.toLoc).toFunctor.map ψ =
        (c₂ w₁).inv ≫ e₂.hom ≫ (c₂ w₂).hom := congrArg CategoricalPullback.Hom.snd hψ
    rw [he_hom, hψ₂] at hnat
    have := congrArg (· ≫ (c₂ w₂).inv) hnat
    dsimp only [c₂] at this
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc] using this

/-- Symmetric Rim–Schlessinger gluing when the right leg `g : B ⟶ A` is surjective and
square-zero. -/
theorem stackRS_glue_right (𝒳 : SchPseudofunctor.{u})
    [HasStackRimSchlessinger 𝒳]
    {P A' B A : CommRingCat.{u}} (p₁ : P ⟶ A') (p₂ : P ⟶ B) (f : A' ⟶ A) (g : B ⟶ A)
    (hcomm : p₁ ≫ f = p₂ ≫ g)
    (hinj : ∀ x y : P, p₁.hom x = p₁.hom y → p₂.hom x = p₂.hom y → x = y)
    (hsurj : ∀ (a' : A') (b : B), f.hom a' = g.hom b →
      ∃ x : P, p₁.hom x = a' ∧ p₂.hom x = b)
    (hg_surj : Function.Surjective g.hom) (hg_sq : RingHom.ker g.hom ^ 2 = ⊥)
    (y' : 𝒳.obj (.mk (op (Spec A')))) (z : 𝒳.obj (.mk (op (Spec B))))
    (α : (𝒳.map (Spec.map f).op.toLoc).toFunctor.obj y' ≅
      (𝒳.map (Spec.map g).op.toLoc).toFunctor.obj z) :
    ∃ (w : 𝒳.obj (.mk (op (Spec P))))
      (e₁ : (𝒳.map (Spec.map p₁).op.toLoc).toFunctor.obj w ≅ y')
      (e₂ : (𝒳.map (Spec.map p₂).op.toLoc).toFunctor.obj w ≅ z),
      (mcIso w (Spec.map p₁) (Spec.map f) (Spec.map (p₁ ≫ f))
        (by rw [← Spec.map_comp])).hom ≫
        (𝒳.map (Spec.map f).op.toLoc).toFunctor.map e₁.hom ≫ α.hom =
      (mcIso w (Spec.map p₂) (Spec.map g) (Spec.map (p₁ ≫ f))
        (by rw [← Spec.map_comp, hcomm])).hom ≫
        (𝒳.map (Spec.map g).op.toLoc).toFunctor.map e₂.hom := by
  obtain ⟨w, e₂, e₁, hw⟩ := stackRS_glue 𝒳 p₂ p₁ g f hcomm.symm
    (fun x y h2 h1 ↦ hinj x y h1 h2)
    (fun b a' h ↦ (hsurj a' b h.symm).imp fun x hx ↦ ⟨hx.2, hx.1⟩)
    hg_surj hg_sq z y' α.symm
  refine ⟨w, e₁, e₂, ?_⟩
  have hw' := congrArg (· ≫ α.hom) hw
  simp only [Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id] at hw'
  suffices ∀ (q : P ⟶ A) (h1 : p₁ ≫ f = q) (h2 : p₂ ≫ g = q),
      (mcIso w (Spec.map p₂) (Spec.map g) (Spec.map q) (by rw [← Spec.map_comp, h2])).hom ≫
        (𝒳.map (Spec.map g).op.toLoc).toFunctor.map e₂.hom =
      (mcIso w (Spec.map p₁) (Spec.map f) (Spec.map q) (by rw [← Spec.map_comp, h1])).hom ≫
        (𝒳.map (Spec.map f).op.toLoc).toFunctor.map e₁.hom ≫ α.hom by
    exact (this (p₁ ≫ f) rfl hcomm.symm).symm
  intro q h1 h2
  subst h2
  exact hw'

/-- Symmetric Rim–Schlessinger isomorphism descent when the right leg `g : B ⟶ A` is surjective
and square-zero. -/
theorem stackRS_glue_iso_right (𝒳 : SchPseudofunctor.{u}) [IsInGroupoids 𝒳]
    [HasStackRimSchlessinger 𝒳]
    {P A' B A : CommRingCat.{u}} (p₁ : P ⟶ A') (p₂ : P ⟶ B) (f : A' ⟶ A) (g : B ⟶ A)
    (hcomm : p₁ ≫ f = p₂ ≫ g)
    (hinj : ∀ x y : P, p₁.hom x = p₁.hom y → p₂.hom x = p₂.hom y → x = y)
    (hsurj : ∀ (a' : A') (b : B), f.hom a' = g.hom b →
      ∃ x : P, p₁.hom x = a' ∧ p₂.hom x = b)
    (hg_surj : Function.Surjective g.hom) (hg_sq : RingHom.ker g.hom ^ 2 = ⊥)
    {w₁ w₂ : 𝒳.obj (.mk (op (Spec P)))}
    (e₁ : (𝒳.map (Spec.map p₁).op.toLoc).toFunctor.obj w₁ ≅
      (𝒳.map (Spec.map p₁).op.toLoc).toFunctor.obj w₂)
    (e₂ : (𝒳.map (Spec.map p₂).op.toLoc).toFunctor.obj w₁ ≅
      (𝒳.map (Spec.map p₂).op.toLoc).toFunctor.obj w₂)
    (hcompat :
      (𝒳.map (Spec.map f).op.toLoc).toFunctor.map e₁.hom ≫
        (mcIso w₂ (Spec.map p₁) (Spec.map f) (Spec.map (p₁ ≫ f))
          (by rw [← Spec.map_comp])).inv ≫
        (mcIso w₂ (Spec.map p₂) (Spec.map g) (Spec.map (p₁ ≫ f))
          (by rw [← Spec.map_comp, hcomm])).hom =
      (mcIso w₁ (Spec.map p₁) (Spec.map f) (Spec.map (p₁ ≫ f))
          (by rw [← Spec.map_comp])).inv ≫
        (mcIso w₁ (Spec.map p₂) (Spec.map g) (Spec.map (p₁ ≫ f))
          (by rw [← Spec.map_comp, hcomm])).hom ≫
        (𝒳.map (Spec.map g).op.toLoc).toFunctor.map e₂.hom) :
    ∃ e : w₁ ≅ w₂,
      (𝒳.map (Spec.map p₁).op.toLoc).toFunctor.map e.hom = e₁.hom ∧
      (𝒳.map (Spec.map p₂).op.toLoc).toFunctor.map e.hom = e₂.hom := by
  have hcompat' :
      (𝒳.map (Spec.map g).op.toLoc).toFunctor.map e₂.hom ≫
        (mcIso w₂ (Spec.map p₂) (Spec.map g) (Spec.map (p₂ ≫ g))
          (by rw [← Spec.map_comp])).inv ≫
        (mcIso w₂ (Spec.map p₁) (Spec.map f) (Spec.map (p₂ ≫ g))
          (by rw [← Spec.map_comp, hcomm])).hom =
      (mcIso w₁ (Spec.map p₂) (Spec.map g) (Spec.map (p₂ ≫ g))
          (by rw [← Spec.map_comp])).inv ≫
        (mcIso w₁ (Spec.map p₁) (Spec.map f) (Spec.map (p₂ ≫ g))
          (by rw [← Spec.map_comp, hcomm])).hom ≫
        (𝒳.map (Spec.map f).op.toLoc).toFunctor.map e₁.hom := by
    let Ff := (𝒳.map (Spec.map f).op.toLoc).toFunctor
    let Fg := (𝒳.map (Spec.map g).op.toLoc).toFunctor
    let mc (w : 𝒳.obj (.mk (op (Spec P)))) (q : P ⟶ A)
        (h1 : p₁ ≫ f = q) (h2 : p₂ ≫ g = q) :=
      (mcIso w (Spec.map p₁) (Spec.map f) (Spec.map q)
          (by rw [← Spec.map_comp, h1])).symm ≪≫
        mcIso w (Spec.map p₂) (Spec.map g) (Spec.map q) (by rw [← Spec.map_comp, h2])
    have hinv : ∀ (q : P ⟶ A) (h1 : p₁ ≫ f = q) (h2 : p₂ ≫ g = q),
        (Ff.map e₁.hom ≫ (mc w₂ q h1 h2).hom = (mc w₁ q h1 h2).hom ≫ Fg.map e₂.hom) →
        Fg.map e₂.hom ≫ (mc w₂ q h1 h2).inv = (mc w₁ q h1 h2).inv ≫ Ff.map e₁.hom := by
      intro q h1 h2 hc; rw [Iso.comp_inv_eq, Category.assoc, hc, Iso.inv_hom_id_assoc]
    have hmc : Ff.map e₁.hom ≫ (mc w₂ (p₂ ≫ g) hcomm rfl).hom =
        (mc w₁ (p₂ ≫ g) hcomm rfl).hom ≫ Fg.map e₂.hom := by
      suffices ∀ (q : P ⟶ A) (h1 : p₁ ≫ f = q) (h2 : p₂ ≫ g = q),
          Ff.map e₁.hom ≫ (mc w₂ q h1 h2).hom = (mc w₁ q h1 h2).hom ≫ Fg.map e₂.hom from
        this (p₂ ≫ g) hcomm rfl
      rintro _ rfl h2
      simpa only [Ff, Fg, mc, Iso.trans_hom, Iso.symm_hom, Category.assoc] using hcompat
    simpa only [Ff, Fg, mc, Iso.trans_inv, Iso.symm_inv, Category.assoc] using
      hinv (p₂ ≫ g) hcomm rfl hmc
  obtain ⟨e, he₂, he₁⟩ := stackRS_glue_iso 𝒳 p₂ p₁ g f hcomm.symm
    (fun x y h2 h1 ↦ hinj x y h1 h2)
    (fun b a' h ↦ (hsurj a' b h.symm).imp fun x hx ↦ ⟨hx.2, hx.1⟩)
    hg_surj hg_sq e₂ e₁ hcompat'
  exact ⟨e, he₁, he₂⟩

end RingPullbackGluing

/-! ### 2. Framed Infinitesimal Deformation Functor over `ℤ` and Tangent Space Comparison -/

section StackDeformFunctorZ

/-- Setoid of framed deformations `(x, α : aug^* x ≅ x₀)` over `ArtinLocalAlg.{0, u} ℤ k`. -/
def framedStackDeformSetoidZ (𝒳 : SchPseudofunctor.{u}) {k : Type u} [Field k]
    (x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k)))))
    (A : ArtinLocalAlg.{0, u} ℤ k) :
    Setoid (Σ x : 𝒳.obj (.mk (op (Spec (CommRingCat.of A.obj.left)))),
      (𝒳.map (artinAugSpec A).op.toLoc).toFunctor.obj x ≅ x₀) where
  r p q := ∃ e : p.1 ≅ q.1,
    (𝒳.map (artinAugSpec A).op.toLoc).toFunctor.map e.hom ≫ q.2.hom = p.2.hom
  iseqv :=
    { refl := fun p ↦ ⟨Iso.refl p.1, by simp⟩
      symm := fun {p q} ⟨e, he⟩ ↦ ⟨e.symm, by
        rw [← he, ← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.symm_hom,
          e.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]⟩
      trans := fun {p q r} ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ↦ ⟨e₁ ≪≫ e₂, by
        rw [Iso.trans_hom, CategoryTheory.Functor.map_comp, Category.assoc, h₂, h₁]⟩ }

/-- Explicit `Spec.map` formula for `artinAugSpec A`. -/
lemma artinAugSpec_eq {Λ : Type*} {k : Type u} [CommRing Λ] [Field k] [Algebra Λ k]
    (A : ArtinLocalAlg Λ k) :
    artinAugSpec A = Spec.map (CommRingCat.ofHom A.augmentation.toRingHom) := rfl

/-- Explicit `Spec.map` formula for `artinHomSpec f`. -/
lemma artinHomSpec_eq {Λ : Type*} {k : Type u} [CommRing Λ] [Field k] [Algebra Λ k]
    {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) :
    artinHomSpec f = Spec.map (CommRingCat.ofHom f.hom.left.hom.toRingHom) := rfl

/-- Compatibility of `artinAugSpec` with morphisms in `ArtinLocalAlg.{0, u} ℤ k`. -/
lemma artinAugSpec_comp_artinHomSpecZ {k : Type u} [Field k]
    {A B : ArtinLocalAlg.{0, u} ℤ k} (f : A ⟶ B) :
    artinAugSpec B ≫ artinHomSpec f = artinAugSpec A := by
  rw [artinAugSpec_eq, artinHomSpec_eq, artinAugSpec_eq, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext
    (RingHom.ext fun a ↦ augmentation_hom_apply f a))

/-- Compatibility of `artinAugSpec` with morphisms in `ArtinLocalAlg.{u, u} k k`. -/
lemma artinAugSpec_comp_artinHomSpecK {k : Type u} [Field k]
    {A B : ArtinLocalAlg.{u, u} k k} (f : A ⟶ B) :
    artinAugSpec B ≫ artinHomSpec f = artinAugSpec A := by
  rw [artinAugSpec_eq, artinHomSpec_eq, artinAugSpec_eq, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext
    (RingHom.ext fun a ↦ augmentation_hom_apply f a))

/-- Framed infinitesimal deformation functor `ArtinLocalAlg.{0, u} ℤ k ⥤ Type (u + 1)` at
`x₀ ∈ 𝒳(Spec k)`. -/
noncomputable def stackDeformFunctorZ (𝒳 : SchPseudofunctor.{u}) {k : Type u} [Field k]
    (x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))) :
    ArtinLocalAlg.{0, u} ℤ k ⥤ Type (u + 1) where
  obj A := _root_.Quotient (framedStackDeformSetoidZ 𝒳 x₀ A)
  map {A B} f := TypeCat.ofHom <| _root_.Quotient.lift (s := framedStackDeformSetoidZ 𝒳 x₀ A)
    (fun p ↦ _root_.Quotient.mk (framedStackDeformSetoidZ 𝒳 x₀ B)
      ⟨(𝒳.map (artinHomSpec f).op.toLoc).toFunctor.obj p.1,
        (mcIso p.1 (artinHomSpec f) (artinAugSpec B) (artinAugSpec A)
          (artinAugSpec_comp_artinHomSpecZ f)).symm ≪≫ p.2⟩)
    (fun p q ⟨e, he⟩ ↦ _root_.Quotient.sound
      ⟨(𝒳.map (artinHomSpec f).op.toLoc).toFunctor.mapIso e, by
        have hnat := mcIso_inv_naturality e.hom (artinHomSpec f) (artinAugSpec B) (artinAugSpec A)
          (artinAugSpec_comp_artinHomSpecZ f)
        dsimp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
        rw [← Category.assoc, hnat, Category.assoc, he]⟩)
  map_id A := ConcreteCategory.hom_ext _ _ fun q ↦ by
    induction q using _root_.Quotient.inductionOn with
    | h p =>
      apply _root_.Quotient.sound
      have hid : (artinHomSpec (𝟙 A)).op.toLoc =
          𝟙 (LocallyDiscrete.mk (op (Spec (CommRingCat.of A.obj.left)))) := by
        rw [← Quiver.Hom.id_toLoc, ← op_id, artinHomSpec_eq, ← Spec.map_id]; congr 1
      have hcomp0 : (artinHomSpec (𝟙 A)).op.toLoc ≫ (artinAugSpec A).op.toLoc =
          (artinAugSpec A).op.toLoc := by
        rw [← Quiver.Hom.comp_toLoc, ← op_comp, artinAugSpec_comp_artinHomSpecZ]
      suffices ∀ (u : LocallyDiscrete.mk (op (Spec (CommRingCat.of A.obj.left))) ⟶
          LocallyDiscrete.mk (op (Spec (CommRingCat.of A.obj.left))))
          (hcomp : u ≫ (artinAugSpec A).op.toLoc = (artinAugSpec A).op.toLoc), u = 𝟙 _ →
          (framedStackDeformSetoidZ 𝒳 x₀ A).r
            ⟨(𝒳.map u).toFunctor.obj p.1,
              (Cat.Hom.toNatIso (𝒳.mapComp' u (artinAugSpec A).op.toLoc
                (artinAugSpec A).op.toLoc hcomp)).symm.app p.1 ≪≫ p.2⟩ p from
        this _ hcomp0 hid
      rintro _ _ rfl
      refine ⟨(Cat.Hom.toNatIso (𝒳.mapId _)).app p.1, ?_⟩
      simpa only [Iso.trans_hom, Iso.symm_hom, Cat.Hom.toNatIso, Iso.app_hom, Iso.app_inv,
        Category.comp_id] using (congrArg (· ≫ p.2.hom)
          (𝒳.mapComp'_id_comp_inv_app (artinAugSpec A).op.toLoc p.1)).symm
  map_comp {A B C} f g := ConcreteCategory.hom_ext _ _ fun q ↦ by
    induction q using _root_.Quotient.inductionOn with
    | h p =>
      apply _root_.Quotient.sound
      have hfg : artinHomSpec g ≫ artinHomSpec f = artinHomSpec (f ≫ g) := by
        rw [artinHomSpec_eq, artinHomSpec_eq, artinHomSpec_eq, ← Spec.map_comp]; congr 1
      refine ⟨mcIso p.1 (artinHomSpec f) (artinHomSpec g) (artinHomSpec (f ≫ g)) hfg, ?_⟩
      have hco := 𝒳.mapComp'₀₂₃_inv_app_assoc
        (artinHomSpec f).op.toLoc (artinHomSpec g).op.toLoc (artinAugSpec C).op.toLoc
        (artinHomSpec (f ≫ g)).op.toLoc (artinAugSpec B).op.toLoc (artinAugSpec A).op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hfg])
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, artinAugSpec_comp_artinHomSpecZ])
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, artinAugSpec_comp_artinHomSpecZ])
        p.1 p.2.hom
      simpa only [mcIso, Iso.trans_hom, Iso.symm_hom, Cat.Hom.toNatIso, Iso.app_hom, Iso.app_inv,
        Category.id_comp, Category.assoc] using hco.symm

/-- `stackDeformFunctorZ 𝒳 x₀` satisfies Schlessinger's `(H0)`. -/
theorem hasSchlessingerH0_stackDeformFunctorZ (𝒳 : SchPseudofunctor.{u}) {k : Type u} [Field k]
    (x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))) :
    HasSchlessingerH0 (stackDeformFunctorZ 𝒳 x₀) := by
  have haug : artinAugSpec (residue ℤ k) = 𝟙 (Spec (CommRingCat.of k)) := by
    rw [artinAugSpec_eq, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ by
      change (residue ℤ k).augmentation a = a
      rw [augmentation_residue]; rfl))
  have haugLoc : (artinAugSpec (residue ℤ k)).op.toLoc =
      𝟙 (LocallyDiscrete.mk (op (Spec (CommRingCat.of k)))) := by
    rw [haug]; exact Quiver.Hom.id_toLoc _
  let eRes : ∀ y : 𝒳.obj (.mk (op (Spec (CommRingCat.of k)))),
      (𝒳.map (artinAugSpec (residue ℤ k)).op.toLoc).toFunctor.obj y ≅ y := fun y ↦
    (eqToIso (congrArg (fun u ↦ (𝒳.map u).toFunctor.obj y) haugLoc)) ≪≫
      ((Cat.Hom.toNatIso (𝒳.mapId (.mk (op (Spec (CommRingCat.of k)))))).app y)
  refine ⟨⟨{ default := _root_.Quotient.mk (framedStackDeformSetoidZ 𝒳 x₀ (residue ℤ k))
               ⟨x₀, eRes x₀⟩
             uniq := fun q ↦ ?_ }⟩⟩
  induction q using _root_.Quotient.inductionOn with
  | h p =>
    apply _root_.Quotient.sound
    have hnat : ∀ {y₁ y₂ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))}
        (φ : y₁ ⟶ y₂),
        (𝒳.map (artinAugSpec (residue ℤ k)).op.toLoc).toFunctor.map φ ≫ (eRes y₂).hom =
          (eRes y₁).hom ≫ φ := by
      intro y₁ y₂ φ
      dsimp only [eRes, Iso.trans_hom]
      have h1 : ∀ (u : LocallyDiscrete.mk (op (Spec (CommRingCat.of k))) ⟶
          LocallyDiscrete.mk (op (Spec (CommRingCat.of k)))) (hu : u = 𝟙 _),
          (𝒳.map u).toFunctor.map φ ≫
            eqToHom (congrArg (fun v ↦ (𝒳.map v).toFunctor.obj y₂) hu) ≫
            ((Cat.Hom.toNatIso (𝒳.mapId (.mk (op (Spec (CommRingCat.of k)))))).app y₂).hom =
          (eqToHom (congrArg (fun v ↦ (𝒳.map v).toFunctor.obj y₁) hu) ≫
            ((Cat.Hom.toNatIso (𝒳.mapId (.mk (op (Spec (CommRingCat.of k)))))).app y₁).hom) ≫
            φ := by
        rintro _ rfl
        simp only [eqToHom_refl, Category.id_comp]
        exact (Cat.Hom.toNatIso (𝒳.mapId _)).hom.naturality φ
      exact h1 _ haugLoc
    refine ⟨(eRes p.1).symm ≪≫ p.2, ?_⟩
    exact (hnat ((eRes p.1).inv ≫ p.2.hom)).trans (Iso.hom_inv_id_assoc (eRes p.1) p.2.hom)

/-- Any `ArtinLocalAlg` pullback along a surjective morphism `g : A'' ⟶ A` satisfies the
hypotheses of `commRingCatPullbackIso`. -/
lemma artinPullback_ringData {Λ : Type*} [CommRing Λ] {k : Type u} [Field k] [Algebra Λ k]
    {A' A'' A : ArtinLocalAlg Λ k} (f : A' ⟶ A) (g : A'' ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) :
    let P := ArtinLocalAlg.pullback f g hg
    let p₁ : CommRingCat.of P.obj.left ⟶ CommRingCat.of A'.obj.left :=
      CommRingCat.ofHom (pullbackFst f g hg).hom.left.hom.toRingHom
    let p₂ : CommRingCat.of P.obj.left ⟶ CommRingCat.of A''.obj.left :=
      CommRingCat.ofHom (pullbackSnd f g hg).hom.left.hom.toRingHom
    let fR : CommRingCat.of A'.obj.left ⟶ CommRingCat.of A.obj.left :=
      CommRingCat.ofHom f.hom.left.hom.toRingHom
    let gR : CommRingCat.of A''.obj.left ⟶ CommRingCat.of A.obj.left :=
      CommRingCat.ofHom g.hom.left.hom.toRingHom
    p₁ ≫ fR = p₂ ≫ gR ∧
    (∀ x y : P.obj.left, p₁.hom x = p₁.hom y → p₂.hom x = p₂.hom y → x = y) ∧
    (∀ (a' : A'.obj.left) (a'' : A''.obj.left), fR.hom a' = gR.hom a'' →
      ∃ x : P.obj.left, p₁.hom x = a' ∧ p₂.hom x = a'') := by
  refine ⟨?_, ?_, ?_⟩
  · apply CommRingCat.hom_ext; ext x
    have h := congrArg (fun φ : ArtinLocalAlg.pullback f g hg ⟶ A ↦ φ.hom.left.hom x)
      (pullback_condition f g hg)
    simpa [comp_hom_left_hom_apply] using h
  · intro x y h1 h2
    have h1' : (pullbackFst f g hg).hom.left.hom x = (pullbackFst f g hg).hom.left.hom y := h1
    have h2' : (pullbackSnd f g hg).hom.left.hom x = (pullbackSnd f g hg).hom.left.hom y := h2
    rw [pullbackFst_hom_left_hom_apply, pullbackFst_hom_left_hom_apply] at h1'
    rw [pullbackSnd_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply] at h2'
    exact Subtype.ext (Prod.ext h1' h2')
  · intro a' a'' h
    exact ⟨⟨(a', a''), h⟩, pullbackFst_hom_left_hom_apply f g hg _,
      pullbackSnd_hom_left_hom_apply f g hg _⟩

/-- The augmentation of `dualNumbers ℤ k` is square-zero. -/
lemma ker_toResidue_dualNumbers_sq (k : Type u) [Field k] :
    RingHom.ker (toResidue (dualNumbers ℤ k)).hom.left.hom.toRingHom ^ 2 = ⊥ := by
  rw [eq_bot_iff, pow_two, Ideal.mul_le]
  intro a ha b hb
  let a' : k[ε] := a
  let b' : k[ε] := b
  have hfa : a'.fst = 0 := by
    have h1 : (toResidue (dualNumbers ℤ k)).hom.left.hom a = 0 := ha
    rw [toResidue_hom_left_hom, augmentation_dualNumbers] at h1
    exact h1
  have hfb : b'.fst = 0 := by
    have h1 : (toResidue (dualNumbers ℤ k)).hom.left.hom b = 0 := hb
    rw [toResidue_hom_left_hom, augmentation_dualNumbers] at h1
    exact h1
  change a' * b' = 0
  exact TrivSqZeroExt.ext (by simp [hfa, hfb]) (by simp [hfa, hfb])

/-- `stackDeformFunctorZ 𝒳 x₀` satisfies Schlessinger's `(H2)`. -/
theorem hasSchlessingerH2_stackDeformFunctorZ (𝒳 : SchPseudofunctor.{u}) [IsInGroupoids 𝒳]
    [HasStackRimSchlessinger 𝒳] {k : Type u} [Field k]
    (x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))) :
    HasSchlessingerH2 (stackDeformFunctorZ 𝒳 x₀) := by
  have : HasSchlessingerH0 (stackDeformFunctorZ 𝒳 x₀) :=
    hasSchlessingerH0_stackDeformFunctorZ 𝒳 x₀
  refine ⟨fun A' ↦ ?_⟩
  let f := toResidue A'
  let g := toResidue (dualNumbers ℤ k)
  let hg := toResidue_surjective (dualNumbers ℤ k)
  let P := ArtinLocalAlg.pullback f g hg
  let p₁ : CommRingCat.of P.obj.left ⟶ CommRingCat.of A'.obj.left :=
    CommRingCat.ofHom (pullbackFst f g hg).hom.left.hom.toRingHom
  let p₂ : CommRingCat.of P.obj.left ⟶ CommRingCat.of (dualNumbers ℤ k).obj.left :=
    CommRingCat.ofHom (pullbackSnd f g hg).hom.left.hom.toRingHom
  let fR : CommRingCat.of A'.obj.left ⟶ CommRingCat.of k :=
    CommRingCat.ofHom A'.augmentation.toRingHom
  let gR : CommRingCat.of (dualNumbers ℤ k).obj.left ⟶ CommRingCat.of k :=
    CommRingCat.ofHom (dualNumbers ℤ k).augmentation.toRingHom
  have hcomm : p₁ ≫ fR = p₂ ≫ gR := by
    apply CommRingCat.hom_ext; ext x
    have h :=
      congrArg (fun φ : P ⟶ residue ℤ k ↦ φ.hom.left.hom x) (pullback_condition f g hg)
    rw [comp_hom_left_hom_apply, comp_hom_left_hom_apply, toResidue_hom_left_hom,
      toResidue_hom_left_hom] at h
    exact h
  have hinj : ∀ x y : P.obj.left, p₁.hom x = p₁.hom y → p₂.hom x = p₂.hom y → x = y :=
    (artinPullback_ringData f g hg).2.1
  have hsurj : ∀ (a' : A'.obj.left) (a'' : (dualNumbers ℤ k).obj.left),
      fR.hom a' = gR.hom a'' → ∃ x : P.obj.left, p₁.hom x = a' ∧ p₂.hom x = a'' :=
    fun a' a'' h ↦
      ⟨⟨(a', a''), by
        change (toResidue A').hom.left.hom a' = (toResidue (dualNumbers ℤ k)).hom.left.hom a''
        rw [toResidue_hom_left_hom, toResidue_hom_left_hom]
        exact h⟩,
        pullbackFst_hom_left_hom_apply f g hg _, pullbackSnd_hom_left_hom_apply f g hg _⟩
  have hg_surj : Function.Surjective gR.hom := (dualNumbers ℤ k).augmentation_surjective
  have hg_sq : RingHom.ker gR.hom ^ 2 = ⊥ := by
    rw [eq_bot_iff, pow_two, Ideal.mul_le]
    intro a ha b hb
    let a' : k[ε] := a
    let b' : k[ε] := b
    have hfa : a'.fst = 0 := by
      have h1 : (dualNumbers ℤ k).augmentation a = 0 := ha
      rw [augmentation_dualNumbers] at h1; exact h1
    have hfb : b'.fst = 0 := by
      have h1 : (dualNumbers ℤ k).augmentation b = 0 := hb
      rw [augmentation_dualNumbers] at h1; exact h1
    change a' * b' = 0
    exact TrivSqZeroExt.ext (by simp [hfa, hfb]) (by simp [hfa, hfb])
  have hp1f_aug : Spec.map (p₁ ≫ fR) = artinAugSpec P := by
    rw [Spec.map_comp]
    change artinAugSpec A' ≫ artinHomSpec (pullbackFst f g hg) = artinAugSpec P
    exact artinAugSpec_comp_artinHomSpecZ (pullbackFst f g hg)
  have hcast_eq : ∀ {w : 𝒳.obj (.mk (op (Spec (CommRingCat.of P.obj.left))))},
      (𝒳.map (Spec.map (p₁ ≫ fR)).op.toLoc).toFunctor.obj w =
        (𝒳.map (artinAugSpec P).op.toLoc).toFunctor.obj w := by
    intro w; rw [hp1f_aug]
  constructor
  · intro q₁ q₂ hq
    induction q₁ using _root_.Quotient.inductionOn with
    | h r₁ =>
      induction q₂ using _root_.Quotient.inductionOn with
      | h r₂ =>
        obtain ⟨e₁₀, he₁⟩ := _root_.Quotient.exact (congrArg (fun t ↦ t.1.1) hq)
        obtain ⟨e₂₀, he₂⟩ := _root_.Quotient.exact (congrArg (fun t ↦ t.1.2) hq)
        let e₁ : (𝒳.map (Spec.map p₁).op.toLoc).toFunctor.obj r₁.1 ≅
            (𝒳.map (Spec.map p₁).op.toLoc).toFunctor.obj r₂.1 := e₁₀
        let e₂ : (𝒳.map (Spec.map p₂).op.toLoc).toFunctor.obj r₁.1 ≅
            (𝒳.map (Spec.map p₂).op.toLoc).toFunctor.obj r₂.1 := e₂₀
        let hcomp1 (r : Σ x : 𝒳.obj (.mk (op (Spec (CommRingCat.of P.obj.left)))),
            (𝒳.map (artinAugSpec P).op.toLoc).toFunctor.obj x ≅ x₀) :
            (𝒳.map (Spec.map fR).op.toLoc).toFunctor.obj
              ((𝒳.map (Spec.map p₁).op.toLoc).toFunctor.obj r.1) ≅ x₀ :=
          (mcIso r.1 (Spec.map p₁) (Spec.map fR) (Spec.map (p₁ ≫ fR))
            (by rw [← Spec.map_comp])).symm ≪≫ eqToIso hcast_eq ≪≫ r.2
        let hcomp2 (r : Σ x : 𝒳.obj (.mk (op (Spec (CommRingCat.of P.obj.left)))),
            (𝒳.map (artinAugSpec P).op.toLoc).toFunctor.obj x ≅ x₀) :
            (𝒳.map (Spec.map gR).op.toLoc).toFunctor.obj
              ((𝒳.map (Spec.map p₂).op.toLoc).toFunctor.obj r.1) ≅ x₀ :=
          (mcIso r.1 (Spec.map p₂) (Spec.map gR) (Spec.map (p₁ ≫ fR))
            (by rw [← Spec.map_comp, hcomm])).symm ≪≫ eqToIso hcast_eq ≪≫ r.2
        have he₁_raw :
            (𝒳.map (Spec.map fR).op.toLoc).toFunctor.map e₁.hom ≫
              (mcIso r₂.1 (Spec.map p₁) (Spec.map fR) (artinAugSpec P)
                (by rw [← hp1f_aug, Spec.map_comp])).inv ≫ r₂.2.hom =
            (mcIso r₁.1 (Spec.map p₁) (Spec.map fR) (artinAugSpec P)
              (by rw [← hp1f_aug, Spec.map_comp])).inv ≫ r₁.2.hom := by
          simpa only [artinAugSpec_eq, artinHomSpec_eq, Iso.trans_hom, Iso.symm_hom,
            Category.assoc] using he₁
        have he₂_raw :
            (𝒳.map (Spec.map gR).op.toLoc).toFunctor.map e₂.hom ≫
              (mcIso r₂.1 (Spec.map p₂) (Spec.map gR) (artinAugSpec P)
                (by rw [← hp1f_aug, hcomm, Spec.map_comp])).inv ≫ r₂.2.hom =
            (mcIso r₁.1 (Spec.map p₂) (Spec.map gR) (artinAugSpec P)
              (by rw [← hp1f_aug, hcomm, Spec.map_comp])).inv ≫ r₁.2.hom := by
          simpa only [artinAugSpec_eq, artinHomSpec_eq, Iso.trans_hom, Iso.symm_hom,
            Category.assoc] using he₂
        have he₁' :
            (𝒳.map (Spec.map fR).op.toLoc).toFunctor.map e₁.hom ≫ (hcomp1 r₂).hom =
              (hcomp1 r₁).hom := by
          have hgen : ∀ (m : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of P.obj.left))
              (hm : Spec.map fR ≫ Spec.map p₁ = m) (hm' : m = artinAugSpec P),
              (𝒳.map (Spec.map fR).op.toLoc).toFunctor.map e₁.hom ≫
                (mcIso r₂.1 (Spec.map p₁) (Spec.map fR) m hm).inv ≫
                (eqToIso (by rw [hm'])).hom ≫ r₂.2.hom =
              (mcIso r₁.1 (Spec.map p₁) (Spec.map fR) m hm).inv ≫
                (eqToIso (by rw [hm'])).hom ≫ r₁.2.hom := by
            rintro _ _ rfl
            simpa only [eqToIso_refl, Iso.refl_hom, Category.id_comp] using he₁_raw
          exact hgen (Spec.map (p₁ ≫ fR)) (by rw [← Spec.map_comp]) hp1f_aug
        have he₂' :
            (𝒳.map (Spec.map gR).op.toLoc).toFunctor.map e₂.hom ≫ (hcomp2 r₂).hom =
              (hcomp2 r₁).hom := by
          have hgen : ∀ (m : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of P.obj.left))
              (hm : Spec.map gR ≫ Spec.map p₂ = m) (hm' : m = artinAugSpec P),
              (𝒳.map (Spec.map gR).op.toLoc).toFunctor.map e₂.hom ≫
                (mcIso r₂.1 (Spec.map p₂) (Spec.map gR) m hm).inv ≫
                (eqToIso (by rw [hm'])).hom ≫ r₂.2.hom =
              (mcIso r₁.1 (Spec.map p₂) (Spec.map gR) m hm).inv ≫
                (eqToIso (by rw [hm'])).hom ≫ r₁.2.hom := by
            rintro _ _ rfl
            simpa only [eqToIso_refl, Iso.refl_hom, Category.id_comp] using he₂_raw
          exact hgen (Spec.map (p₁ ≫ fR)) (by rw [← Spec.map_comp, hcomm]) hp1f_aug
        have hcompat :
            (𝒳.map (Spec.map fR).op.toLoc).toFunctor.map e₁.hom ≫
              (mcIso r₂.1 (Spec.map p₁) (Spec.map fR) (Spec.map (p₁ ≫ fR))
                (by rw [← Spec.map_comp])).inv ≫
              (mcIso r₂.1 (Spec.map p₂) (Spec.map gR) (Spec.map (p₁ ≫ fR))
                (by rw [← Spec.map_comp, hcomm])).hom =
            (mcIso r₁.1 (Spec.map p₁) (Spec.map fR) (Spec.map (p₁ ≫ fR))
              (by rw [← Spec.map_comp])).inv ≫
              (mcIso r₁.1 (Spec.map p₂) (Spec.map gR) (Spec.map (p₁ ≫ fR))
                (by rw [← Spec.map_comp, hcomm])).hom ≫
              (𝒳.map (Spec.map gR).op.toLoc).toFunctor.map e₂.hom := by
          apply (cancel_mono (hcomp2 r₂).hom).mp
          simp only [Category.assoc]
          rw [he₂']
          dsimp only [hcomp1, hcomp2, Iso.trans_hom, Iso.symm_hom] at he₁' ⊢
          simp only [Iso.hom_inv_id_assoc]
          exact he₁'
        obtain ⟨e, he1_eq, _⟩ := stackRS_glue_iso_right 𝒳 p₁ p₂ fR gR hcomm
          hinj hsurj hg_surj hg_sq e₁ e₂ hcompat
        apply _root_.Quotient.sound
        refine ⟨e, ?_⟩
        have hnat := mcIso_inv_naturality e.hom (Spec.map p₁) (Spec.map fR)
          (Spec.map (p₁ ≫ fR)) (by rw [← Spec.map_comp])
        have h1 : (mcIso r₁.1 (Spec.map p₁) (Spec.map fR) (Spec.map (p₁ ≫ fR))
            (by rw [← Spec.map_comp])).inv ≫
            (𝒳.map (Spec.map (p₁ ≫ fR)).op.toLoc).toFunctor.map e.hom ≫
              (eqToIso hcast_eq).hom ≫ r₂.2.hom =
            (mcIso r₁.1 (Spec.map p₁) (Spec.map fR) (Spec.map (p₁ ≫ fR))
              (by rw [← Spec.map_comp])).inv ≫ (eqToIso hcast_eq).hom ≫ r₁.2.hom := by
          rw [← Category.assoc, ← hnat, Category.assoc, he1_eq]
          exact he₁'
        have h2 := (cancel_epi (mcIso r₁.1 (Spec.map p₁) (Spec.map fR) (Spec.map (p₁ ≫ fR))
          (by rw [← Spec.map_comp])).inv).mp h1
        have hgen2 : ∀ (m : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of P.obj.left))
            (hm : m = artinAugSpec P),
            ((𝒳.map m.op.toLoc).toFunctor.map e.hom ≫
              (eqToIso (by rw [hm])).hom ≫ r₂.2.hom =
                (eqToIso (by rw [hm])).hom ≫ r₁.2.hom) →
            (𝒳.map (artinAugSpec P).op.toLoc).toFunctor.map e.hom ≫ r₂.2.hom =
              r₁.2.hom := by
          rintro _ rfl h
          simpa only [eqToIso_refl, Iso.refl_hom, Category.id_comp] using h
        exact hgen2 (Spec.map (p₁ ≫ fR)) hp1f_aug h2
  · rintro ⟨⟨q', q''⟩, _⟩
    induction q' using _root_.Quotient.inductionOn with
    | h r' =>
      induction q'' using _root_.Quotient.inductionOn with
      | h r'' =>
        let β' : (𝒳.map (Spec.map fR).op.toLoc).toFunctor.obj r'.1 ≅ x₀ := r'.2
        let β'' : (𝒳.map (Spec.map gR).op.toLoc).toFunctor.obj r''.1 ≅ x₀ := r''.2
        obtain ⟨w, e₁, e₂, hw⟩ :=
          stackRS_glue_right 𝒳 p₁ p₂ fR gR hcomm hinj hsurj hg_surj hg_sq r'.1 r''.1
            (β' ≪≫ β''.symm)
        let αw : (𝒳.map (artinAugSpec P).op.toLoc).toFunctor.obj w ≅ x₀ :=
          (eqToIso hcast_eq).symm ≪≫
            mcIso w (Spec.map p₁) (Spec.map fR) (Spec.map (p₁ ≫ fR))
              (by rw [← Spec.map_comp]) ≪≫
            (𝒳.map (Spec.map fR).op.toLoc).toFunctor.mapIso e₁ ≪≫ β'
        refine ⟨_root_.Quotient.mk (framedStackDeformSetoidZ 𝒳 x₀ P) ⟨w, αw⟩,
          Subtype.ext <| Prod.ext ?_ ?_⟩
        · apply _root_.Quotient.sound
          refine ⟨e₁, ?_⟩
          have hgen : ∀ (m : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of P.obj.left))
              (hm : Spec.map fR ≫ Spec.map p₁ = m) (hm' : m = artinAugSpec P),
              (𝒳.map (Spec.map fR).op.toLoc).toFunctor.map e₁.hom ≫ β'.hom =
                (mcIso w (Spec.map p₁) (Spec.map fR) (artinAugSpec P)
                  (by rw [hm, hm'])).inv ≫
                ((eqToIso (by rw [hm'])).symm ≪≫
                  mcIso w (Spec.map p₁) (Spec.map fR) m hm ≪≫
                  (𝒳.map (Spec.map fR).op.toLoc).toFunctor.mapIso e₁ ≪≫ β').hom := by
            rintro _ _ rfl
            simp only [eqToIso_refl, Iso.refl_symm, Iso.refl_hom, Category.id_comp, Iso.trans_hom,
              Iso.inv_hom_id_assoc]
            rfl
          exact hgen (Spec.map (p₁ ≫ fR)) (by rw [← Spec.map_comp]) hp1f_aug
        · apply _root_.Quotient.sound
          refine ⟨e₂, ?_⟩
          have hw' :
              (mcIso w (Spec.map p₁) (Spec.map fR) (Spec.map (p₁ ≫ fR))
                  (by rw [← Spec.map_comp])).hom ≫
                (𝒳.map (Spec.map fR).op.toLoc).toFunctor.map e₁.hom ≫ β'.hom =
              (mcIso w (Spec.map p₂) (Spec.map gR) (Spec.map (p₁ ≫ fR))
                  (by rw [← Spec.map_comp, hcomm])).hom ≫
                (𝒳.map (Spec.map gR).op.toLoc).toFunctor.map e₂.hom ≫ β''.hom := by
            have h := congrArg (· ≫ β''.hom) hw
            have hcancel : (β' ≪≫ β''.symm).hom ≫ β''.hom = β'.hom := by
              rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
            simp only [Category.assoc, hcancel] at h
            exact h
          have hgoal : (mcIso w (Spec.map p₂) (Spec.map gR) (Spec.map (p₁ ≫ fR))
              (by rw [← Spec.map_comp, hcomm])).inv ≫ (eqToIso hcast_eq).hom ≫ αw.hom =
              (𝒳.map (Spec.map gR).op.toLoc).toFunctor.map e₂.hom ≫ β''.hom := by
            dsimp only [αw, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
            simp only [Iso.hom_inv_id_assoc]
            rw [hw', Iso.inv_hom_id_assoc]
          have hgen : ∀ (m : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of P.obj.left))
              (hm : Spec.map gR ≫ Spec.map p₂ = m) (hm' : m = artinAugSpec P),
              ((mcIso w (Spec.map p₂) (Spec.map gR) m hm).inv ≫
                (eqToIso (by rw [hm'])).hom ≫ αw.hom =
                (𝒳.map (Spec.map gR).op.toLoc).toFunctor.map e₂.hom ≫ β''.hom) →
              (𝒳.map (Spec.map gR).op.toLoc).toFunctor.map e₂.hom ≫ β''.hom =
                (mcIso w (Spec.map p₂) (Spec.map gR) (artinAugSpec P)
                  (by rw [hm, hm'])).inv ≫ αw.hom := by
            rintro _ _ rfl h
            simpa only [eqToIso_refl, Iso.refl_hom, Category.id_comp] using h.symm
          exact hgen (Spec.map (p₁ ≫ fR)) (by rw [← Spec.map_comp, hcomm]) hp1f_aug hgoal

/-- Canonical `k`-linear isomorphism comparing the tangent space of `stackDeformFunctorZ 𝒳 x₀`
(over `ℤ`) with `TangentSpace (stackDeformFunctor k 𝒳 x₀)` (over `k`). -/
noncomputable def tangentSpaceZEquiv (𝒳 : SchPseudofunctor.{u}) [IsInGroupoids 𝒳]
    [HasStackRimSchlessinger 𝒳] {k : Type u} [Field k]
    (x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k)))))
    [HasSchlessingerH0 (stackDeformFunctor k 𝒳 x₀)]
    [HasSchlessingerH2 (stackDeformFunctor k 𝒳 x₀)] :
    have := hasSchlessingerH0_stackDeformFunctorZ 𝒳 x₀
    have := hasSchlessingerH2_stackDeformFunctorZ 𝒳 x₀
    TangentSpace (stackDeformFunctorZ 𝒳 x₀) ≃ₗ[k]
      TangentSpace (stackDeformFunctor k 𝒳 x₀) := by
  have : HasSchlessingerH0 (stackDeformFunctorZ 𝒳 x₀) :=
    hasSchlessingerH0_stackDeformFunctorZ 𝒳 x₀
  have : HasSchlessingerH2 (stackDeformFunctorZ 𝒳 x₀) :=
    hasSchlessingerH2_stackDeformFunctorZ 𝒳 x₀
  let Fz := stackDeformFunctorZ 𝒳 x₀
  let Fk := stackDeformFunctor k 𝒳 x₀
  let eD : (dualNumbers ℤ k).obj.left ≃+* (dualNumbers k k).obj.left :=
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  let sFwd : Spec (CommRingCat.of (dualNumbers k k).obj.left) ⟶
      Spec (CommRingCat.of (dualNumbers ℤ k).obj.left) :=
    Spec.map (CommRingCat.ofHom eD.toRingHom)
  let sBwd : Spec (CommRingCat.of (dualNumbers ℤ k).obj.left) ⟶
      Spec (CommRingCat.of (dualNumbers k k).obj.left) :=
    Spec.map (CommRingCat.ofHom eD.symm.toRingHom)
  have hsFwd_aug : artinAugSpec (dualNumbers k k) ≫ sFwd = artinAugSpec (dualNumbers ℤ k) := by
    rw [artinAugSpec_eq, artinAugSpec_eq, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; ext z
    change (dualNumbers k k).augmentation (eD z) = (dualNumbers ℤ k).augmentation z
    rw [augmentation_dualNumbers, augmentation_dualNumbers]; rfl
  have hsBwd_aug : artinAugSpec (dualNumbers ℤ k) ≫ sBwd = artinAugSpec (dualNumbers k k) := by
    rw [artinAugSpec_eq, artinAugSpec_eq, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; ext z
    change (dualNumbers ℤ k).augmentation (eD.symm z) = (dualNumbers k k).augmentation z
    rw [augmentation_dualNumbers, augmentation_dualNumbers]; rfl
  have hsFB : sBwd ≫ sFwd = 𝟙 (Spec (CommRingCat.of (dualNumbers ℤ k).obj.left)) := by
    rw [← Spec.map_comp, ← Spec.map_id]; congr 1
  have hsBF : sFwd ≫ sBwd = 𝟙 (Spec (CommRingCat.of (dualNumbers k k).obj.left)) := by
    rw [← Spec.map_comp, ← Spec.map_id]; congr 1
  let fwd : Fz.obj (dualNumbers ℤ k) → Fk.obj (dualNumbers k k) :=
    _root_.Quotient.lift
      (fun p ↦ _root_.Quotient.mk (framedStackDeformSetoid 𝒳 x₀ (dualNumbers k k))
        ⟨(𝒳.map sFwd.op.toLoc).toFunctor.obj p.1,
          (mcIso p.1 sFwd (artinAugSpec (dualNumbers k k))
            (artinAugSpec (dualNumbers ℤ k)) hsFwd_aug).symm ≪≫ p.2⟩)
      (fun p q ⟨e, he⟩ ↦ _root_.Quotient.sound
        ⟨(𝒳.map sFwd.op.toLoc).toFunctor.mapIso e, by
          have hnat := mcIso_inv_naturality e.hom sFwd (artinAugSpec (dualNumbers k k))
            (artinAugSpec (dualNumbers ℤ k)) hsFwd_aug
          dsimp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
          rw [← Category.assoc, hnat, Category.assoc, he]⟩)
  let bwd : Fk.obj (dualNumbers k k) → Fz.obj (dualNumbers ℤ k) :=
    _root_.Quotient.lift
      (fun p ↦ _root_.Quotient.mk (framedStackDeformSetoidZ 𝒳 x₀ (dualNumbers ℤ k))
        ⟨(𝒳.map sBwd.op.toLoc).toFunctor.obj p.1,
          (mcIso p.1 sBwd (artinAugSpec (dualNumbers ℤ k))
            (artinAugSpec (dualNumbers k k)) hsBwd_aug).symm ≪≫ p.2⟩)
      (fun p q ⟨e, he⟩ ↦ _root_.Quotient.sound
        ⟨(𝒳.map sBwd.op.toLoc).toFunctor.mapIso e, by
          have hnat := mcIso_inv_naturality e.hom sBwd (artinAugSpec (dualNumbers ℤ k))
            (artinAugSpec (dualNumbers k k)) hsBwd_aug
          dsimp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
          rw [← Category.assoc, hnat, Category.assoc, he]⟩)
  refine
    { toFun := fun v ↦ ⟨fwd v.val⟩
      invFun := fun v ↦ ⟨bwd v.val⟩
      left_inv := fun v ↦ TangentSpace.ext <| by
        change bwd (fwd v.val) = v.val
        induction hv : v.val using _root_.Quotient.inductionOn with
        | h p =>
          apply _root_.Quotient.sound
          refine ⟨(mcIso p.1 sFwd sBwd (𝟙 _) hsFB).symm ≪≫
              (Cat.Hom.toNatIso (𝒳.mapId _)).app p.1, ?_⟩
          have hp := mcIso_pentagon p.1 sFwd sBwd (artinAugSpec (dualNumbers ℤ k))
            (𝟙 _) (artinAugSpec (dualNumbers k k)) (artinAugSpec (dualNumbers ℤ k))
            hsFB hsBwd_aug (Category.comp_id _)
          have hid := mcIso_id_left p.1 (artinAugSpec (dualNumbers ℤ k))
          have hmap : (𝒳.map (artinAugSpec (dualNumbers ℤ k)).op.toLoc).toFunctor.map
              ((mcIso p.1 sFwd sBwd (𝟙 _) hsFB).symm ≪≫
                (Cat.Hom.toNatIso (𝒳.mapId _)).app p.1).hom =
              (𝒳.map (artinAugSpec (dualNumbers ℤ k)).op.toLoc).toFunctor.map
                (mcIso p.1 sFwd sBwd (𝟙 _) hsFB).inv ≫
              (𝒳.map (artinAugSpec (dualNumbers ℤ k)).op.toLoc).toFunctor.map
                ((Cat.Hom.toNatIso (𝒳.mapId _)).hom.app p.1) :=
            CategoryTheory.Functor.map_comp _ _ _
          have hstep : (𝒳.map (artinAugSpec (dualNumbers ℤ k)).op.toLoc).toFunctor.map
              (mcIso p.1 sFwd sBwd (𝟙 _) hsFB).inv ≫
              (𝒳.map (artinAugSpec (dualNumbers ℤ k)).op.toLoc).toFunctor.map
                ((Cat.Hom.toNatIso (𝒳.mapId _)).hom.app p.1) =
              (mcIso ((𝒳.map sFwd.op.toLoc).toFunctor.obj p.1) sBwd
                (artinAugSpec (dualNumbers ℤ k))
                (artinAugSpec (dualNumbers k k)) hsBwd_aug).inv ≫
              (mcIso p.1 sFwd (artinAugSpec (dualNumbers k k))
                (artinAugSpec (dualNumbers ℤ k)) hsFwd_aug).inv := by
            have hcan : (𝒳.map (artinAugSpec (dualNumbers ℤ k)).op.toLoc).toFunctor.map
                (mcIso p.1 sFwd sBwd (𝟙 _) hsFB).hom ≫
                (𝒳.map (artinAugSpec (dualNumbers ℤ k)).op.toLoc).toFunctor.map
                  (mcIso p.1 sFwd sBwd (𝟙 _) hsFB).inv = 𝟙 _ :=
              (CategoryTheory.Functor.map_comp _ _ _).symm.trans
                ((congrArg _ (Iso.hom_inv_id _)).trans (CategoryTheory.Functor.map_id _ _))
            rw [Iso.eq_inv_comp, ← Category.comp_id (mcIso p.1 sFwd _ _ hsFwd_aug).inv,
              Iso.eq_inv_comp, ← Category.assoc, ← hp, Category.assoc,
              ← Category.assoc ((𝒳.map _).toFunctor.map
                (mcIso p.1 sFwd sBwd (𝟙 _) hsFB).hom),
              hcan, Category.id_comp]
            exact hid
          change (𝒳.map (artinAugSpec (dualNumbers ℤ k)).op.toLoc).toFunctor.map
              ((mcIso p.1 sFwd sBwd (𝟙 _) hsFB).symm ≪≫
                (Cat.Hom.toNatIso (𝒳.mapId _)).app p.1).hom ≫ p.2.hom =
            (mcIso ((𝒳.map sFwd.op.toLoc).toFunctor.obj p.1) sBwd
              (artinAugSpec (dualNumbers ℤ k)) (artinAugSpec (dualNumbers k k)) hsBwd_aug).inv ≫
            (mcIso p.1 sFwd (artinAugSpec (dualNumbers k k))
              (artinAugSpec (dualNumbers ℤ k)) hsFwd_aug).inv ≫ p.2.hom
          rw [hmap, hstep, Category.assoc]
      right_inv := fun v ↦ TangentSpace.ext <| by
        change fwd (bwd v.val) = v.val
        induction hv : v.val using _root_.Quotient.inductionOn with
        | h p =>
          apply _root_.Quotient.sound
          refine ⟨(mcIso p.1 sBwd sFwd (𝟙 _) hsBF).symm ≪≫
              (Cat.Hom.toNatIso (𝒳.mapId _)).app p.1, ?_⟩
          have hp := mcIso_pentagon p.1 sBwd sFwd (artinAugSpec (dualNumbers k k))
            (𝟙 _) (artinAugSpec (dualNumbers ℤ k)) (artinAugSpec (dualNumbers k k))
            hsBF hsFwd_aug (Category.comp_id _)
          have hid := mcIso_id_left p.1 (artinAugSpec (dualNumbers k k))
          have hmap : (𝒳.map (artinAugSpec (dualNumbers k k)).op.toLoc).toFunctor.map
              ((mcIso p.1 sBwd sFwd (𝟙 _) hsBF).symm ≪≫
                (Cat.Hom.toNatIso (𝒳.mapId _)).app p.1).hom =
              (𝒳.map (artinAugSpec (dualNumbers k k)).op.toLoc).toFunctor.map
                (mcIso p.1 sBwd sFwd (𝟙 _) hsBF).inv ≫
              (𝒳.map (artinAugSpec (dualNumbers k k)).op.toLoc).toFunctor.map
                ((Cat.Hom.toNatIso (𝒳.mapId _)).hom.app p.1) :=
            CategoryTheory.Functor.map_comp _ _ _
          have hstep : (𝒳.map (artinAugSpec (dualNumbers k k)).op.toLoc).toFunctor.map
              (mcIso p.1 sBwd sFwd (𝟙 _) hsBF).inv ≫
              (𝒳.map (artinAugSpec (dualNumbers k k)).op.toLoc).toFunctor.map
                ((Cat.Hom.toNatIso (𝒳.mapId _)).hom.app p.1) =
              (mcIso ((𝒳.map sBwd.op.toLoc).toFunctor.obj p.1) sFwd
                (artinAugSpec (dualNumbers k k))
                (artinAugSpec (dualNumbers ℤ k)) hsFwd_aug).inv ≫
              (mcIso p.1 sBwd (artinAugSpec (dualNumbers ℤ k))
                (artinAugSpec (dualNumbers k k)) hsBwd_aug).inv := by
            have hcan : (𝒳.map (artinAugSpec (dualNumbers k k)).op.toLoc).toFunctor.map
                (mcIso p.1 sBwd sFwd (𝟙 _) hsBF).hom ≫
                (𝒳.map (artinAugSpec (dualNumbers k k)).op.toLoc).toFunctor.map
                  (mcIso p.1 sBwd sFwd (𝟙 _) hsBF).inv = 𝟙 _ :=
              (CategoryTheory.Functor.map_comp _ _ _).symm.trans
                ((congrArg _ (Iso.hom_inv_id _)).trans (CategoryTheory.Functor.map_id _ _))
            rw [Iso.eq_inv_comp, ← Category.comp_id (mcIso p.1 sBwd _ _ hsBwd_aug).inv,
              Iso.eq_inv_comp, ← Category.assoc, ← hp, Category.assoc,
              ← Category.assoc ((𝒳.map _).toFunctor.map
                (mcIso p.1 sBwd sFwd (𝟙 _) hsBF).hom),
              hcan, Category.id_comp]
            exact hid
          change (𝒳.map (artinAugSpec (dualNumbers k k)).op.toLoc).toFunctor.map
              ((mcIso p.1 sBwd sFwd (𝟙 _) hsBF).symm ≪≫
                (Cat.Hom.toNatIso (𝒳.mapId _)).app p.1).hom ≫ p.2.hom =
            (mcIso ((𝒳.map sBwd.op.toLoc).toFunctor.obj p.1) sFwd
              (artinAugSpec (dualNumbers k k)) (artinAugSpec (dualNumbers ℤ k)) hsFwd_aug).inv ≫
            (mcIso p.1 sBwd (artinAugSpec (dualNumbers ℤ k))
              (artinAugSpec (dualNumbers k k)) hsBwd_aug).inv ≫ p.2.hom
          rw [hmap, hstep, Category.assoc]
      map_add' := fun x y ↦ ?_
      map_smul' := fun c x ↦ ?_ }
  · let Pz := ArtinLocalAlg.pullback
      (toResidue (dualNumbers ℤ k)) (toResidue (dualNumbers ℤ k)) (toResidue_surjective _)
    let Pk := ArtinLocalAlg.pullback (toResidue (dualNumbers k k)) (toResidue (dualNumbers k k))
      (toResidue_surjective _)
    have hZ : ∀ z : (dualNumbers ℤ k).obj.left,
        (toResidue (dualNumbers ℤ k)).hom.left.hom z = (z : k[ε]).fst := fun z ↦ by
      rw [toResidue_hom_left_hom, augmentation_dualNumbers]; rfl
    have hK : ∀ z : (dualNumbers k k).obj.left,
        (toResidue (dualNumbers k k)).hom.left.hom z = (z : k[ε]).fst := fun z ↦ by
      rw [toResidue_hom_left_hom, augmentation_dualNumbers]; rfl
    have hmem : ∀ a : Pz.obj.left,
        (toResidue (dualNumbers k k)).hom.left.hom (eD a.1.1) =
          (toResidue (dualNumbers k k)).hom.left.hom (eD a.1.2) := fun a ↦ by
      have h : (toResidue (dualNumbers ℤ k)).hom.left.hom a.1.1 =
          (toResidue (dualNumbers ℤ k)).hom.left.hom a.1.2 := a.2
      rw [hK, hK]
      rw [hZ, hZ] at h
      exact h
    let eP : Pz.obj.left →+* Pk.obj.left :=
      { toFun := fun a ↦ ⟨(eD a.1.1, eD a.1.2), hmem a⟩
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have heP_aug : artinAugSpec Pk ≫ Spec.map (CommRingCat.ofHom eP) = artinAugSpec Pz := by
      rw [artinAugSpec_eq, artinAugSpec_eq, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; ext a
      change Pk.augmentation (eP a) = Pz.augmentation a
      have h1 : Pk.augmentation (eP a) = (dualNumbers k k).augmentation (eD a.1.1) := by
        rw [augmentation_pullback]
        exact pullbackAugmentation_apply (toResidue (dualNumbers k k))
          (toResidue (dualNumbers k k)) (eP a)
      have h2 : Pz.augmentation a = (dualNumbers ℤ k).augmentation a.1.1 := by
        rw [augmentation_pullback]
        exact pullbackAugmentation_apply (toResidue (dualNumbers ℤ k))
          (toResidue (dualNumbers ℤ k)) a
      rw [h1, h2, augmentation_dualNumbers, augmentation_dualNumbers]; rfl
    have heP_fst : artinHomSpec (pullbackFst (toResidue (dualNumbers k k)) _ _) ≫
        Spec.map (CommRingCat.ofHom eP) =
        sFwd ≫ artinHomSpec (pullbackFst (toResidue (dualNumbers ℤ k)) _ _) := by
      rw [artinHomSpec_eq, artinHomSpec_eq, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; ext a
      change (pullbackFst _ _ _).hom.left.hom (eP a) = eD ((pullbackFst _ _ _).hom.left.hom a)
      rw [pullbackFst_hom_left_hom_apply, pullbackFst_hom_left_hom_apply]; rfl
    have heP_snd : artinHomSpec (pullbackSnd (toResidue (dualNumbers k k)) _ _) ≫
        Spec.map (CommRingCat.ofHom eP) =
        sFwd ≫ artinHomSpec (pullbackSnd (toResidue (dualNumbers ℤ k)) _ _) := by
      rw [artinHomSpec_eq, artinHomSpec_eq, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; ext a
      change (pullbackSnd _ _ _).hom.left.hom (eP a) = eD ((pullbackSnd _ _ _).hom.left.hom a)
      rw [pullbackSnd_hom_left_hom_apply, pullbackSnd_hom_left_hom_apply]; rfl
    have heP_add : artinHomSpec (addDualNumbers k k) ≫ Spec.map (CommRingCat.ofHom eP) =
        sFwd ≫ artinHomSpec (addDualNumbers ℤ k) := by
      rw [artinHomSpec_eq, artinHomSpec_eq, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; ext a
      change (addDualNumbers k k).hom.left.hom (eP a) = eD ((addDualNumbers ℤ k).hom.left.hom a)
      let x₁ : k[ε] := a.1.1
      let x₂ : k[ε] := a.1.2
      have hL : ((addDualNumbers k k).hom.left.hom (eP a) : k[ε]) =
          x₁ + x₂ - inl (R := k) (M := k) x₁.fst := by
        rw [addDualNumbers_def, comp_hom_left_hom_apply,
          fromResidueDualNumbers_hom_left_hom_apply]
        change x₁ + x₂ -
          inl (R := k) (M := k) ((toResidue (dualNumbers k k)).hom.left.hom (eD a.1.1) : k) = _
        rw [hK]; rfl
      have hR : ((addDualNumbers ℤ k).hom.left.hom a : k[ε]) =
          x₁ + x₂ - inl (R := k) (M := k) x₁.fst := by
        rw [addDualNumbers_def, comp_hom_left_hom_apply,
          fromResidueDualNumbers_hom_left_hom_apply]
        change x₁ + x₂ -
          inl (R := k) (M := k) ((toResidue (dualNumbers ℤ k)).hom.left.hom a.1.1 : k) = _
        rw [hZ]
      change ((addDualNumbers k k).hom.left.hom (eP a) : k[ε]) =
        ((addDualNumbers ℤ k).hom.left.hom a : k[ε])
      rw [hL, hR]
    let z := (TangentSpace.pullbackEquiv Fz).symm (x, y)
    have hz := (TangentSpace.pullbackEquiv Fz).apply_symm_apply (x, y)
    have hz₁ : Fz.map (pullbackFst _ _ _) z = x.val := congrArg (fun p ↦ p.1.val) hz
    have hz₂ : Fz.map (pullbackSnd _ _ _) z = y.val := congrArg (fun p ↦ p.2.val) hz
    have haddZ : (x + y).val = Fz.map (addDualNumbers ℤ k) z :=
      TangentSpace.add_val_of_map Fz hz₁ hz₂
    induction hzq : z using _root_.Quotient.inductionOn with
    | h p =>
      rw [hzq] at hz₁ hz₂ haddZ
      let p' : Σ w : 𝒳.obj (.mk (op (Spec (CommRingCat.of Pk.obj.left)))),
          (𝒳.map (artinAugSpec Pk).op.toLoc).toFunctor.obj w ≅ x₀ :=
        ⟨(𝒳.map (Spec.map (CommRingCat.ofHom eP)).op.toLoc).toFunctor.obj p.1,
          (mcIso p.1 (Spec.map (CommRingCat.ofHom eP)) (artinAugSpec Pk) (artinAugSpec Pz)
            heP_aug).symm ≪≫ p.2⟩
      let z' : Fk.obj Pk := _root_.Quotient.mk (framedStackDeformSetoid 𝒳 x₀ Pk) p'
      have hleg : ∀ (fk : Pk ⟶ dualNumbers k k) (fz : Pz ⟶ dualNumbers ℤ k)
          (hfe : artinHomSpec fk ≫ Spec.map (CommRingCat.ofHom eP) = sFwd ≫ artinHomSpec fz),
          Fk.map fk z' =
            fwd (Fz.map fz (_root_.Quotient.mk (framedStackDeformSetoidZ 𝒳 x₀ Pz) p)) := by
        intro fk fz hfe
        apply _root_.Quotient.sound
        let m : Spec (CommRingCat.of (dualNumbers k k).obj.left) ⟶
            Spec (CommRingCat.of Pz.obj.left) := sFwd ≫ artinHomSpec fz
        refine ⟨(mcIso p.1 (Spec.map (CommRingCat.ofHom eP)) (artinHomSpec fk) m hfe).symm ≪≫
            mcIso p.1 (artinHomSpec fz) sFwd m rfl, ?_⟩
        have hpL := mcIso_pentagon p.1 (Spec.map (CommRingCat.ofHom eP)) (artinHomSpec fk)
          (artinAugSpec (dualNumbers k k)) m (artinAugSpec Pk) (artinAugSpec Pz)
          hfe (artinAugSpec_comp_artinHomSpecK fk)
          (by rw [← Category.assoc, hsFwd_aug, artinAugSpec_comp_artinHomSpecZ])
        have hpR := mcIso_pentagon p.1 (artinHomSpec fz) sFwd (artinAugSpec (dualNumbers k k))
          m (artinAugSpec (dualNumbers ℤ k)) (artinAugSpec Pz)
          rfl hsFwd_aug (by rw [← Category.assoc, hsFwd_aug, artinAugSpec_comp_artinHomSpecZ])
        have hstepR :
            (𝒳.map (artinAugSpec (dualNumbers k k)).op.toLoc).toFunctor.map
              (mcIso p.1 (artinHomSpec fz) sFwd m rfl).hom ≫
            (mcIso ((𝒳.map (artinHomSpec fz).op.toLoc).toFunctor.obj p.1) sFwd
              (artinAugSpec (dualNumbers k k)) (artinAugSpec (dualNumbers ℤ k)) hsFwd_aug).inv ≫
            (mcIso p.1 (artinHomSpec fz) (artinAugSpec (dualNumbers ℤ k)) (artinAugSpec Pz)
              (artinAugSpec_comp_artinHomSpecZ fz)).inv =
            (mcIso p.1 m (artinAugSpec (dualNumbers k k)) (artinAugSpec Pz)
              (by rw [← Category.assoc, hsFwd_aug, artinAugSpec_comp_artinHomSpecZ])).inv := by
          rw [← Category.assoc, Iso.comp_inv_eq, Iso.eq_inv_comp, ← Category.assoc, hpR,
            Category.assoc, Iso.hom_inv_id, Category.comp_id]
        have hstepL :
            (𝒳.map (artinAugSpec (dualNumbers k k)).op.toLoc).toFunctor.map
              (mcIso p.1 (Spec.map (CommRingCat.ofHom eP)) (artinHomSpec fk) m hfe).inv ≫
            (mcIso p.1 m (artinAugSpec (dualNumbers k k)) (artinAugSpec Pz)
              (by rw [← Category.assoc, hsFwd_aug, artinAugSpec_comp_artinHomSpecZ])).inv =
            (mcIso ((𝒳.map (Spec.map (CommRingCat.ofHom eP)).op.toLoc).toFunctor.obj p.1)
              (artinHomSpec fk) (artinAugSpec (dualNumbers k k)) (artinAugSpec Pk)
              (artinAugSpec_comp_artinHomSpecK fk)).inv ≫
            (mcIso p.1 (Spec.map (CommRingCat.ofHom eP)) (artinAugSpec Pk) (artinAugSpec Pz)
              heP_aug).inv := by
          rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, Iso.eq_inv_comp,
            ← Category.assoc, ← hpL, Category.assoc, ← CategoryTheory.Functor.map_comp,
            Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
        change (𝒳.map (artinAugSpec (dualNumbers k k)).op.toLoc).toFunctor.map
            ((mcIso p.1 (Spec.map (CommRingCat.ofHom eP)) (artinHomSpec fk) m hfe).inv ≫
              (mcIso p.1 (artinHomSpec fz) sFwd m rfl).hom) ≫
            ((mcIso ((𝒳.map (artinHomSpec fz).op.toLoc).toFunctor.obj p.1) sFwd
              (artinAugSpec (dualNumbers k k)) (artinAugSpec (dualNumbers ℤ k)) hsFwd_aug).inv ≫
            (mcIso p.1 (artinHomSpec fz) (artinAugSpec (dualNumbers ℤ k)) (artinAugSpec Pz)
              (artinAugSpec_comp_artinHomSpecZ fz)).inv ≫ p.2.hom) =
          (mcIso ((𝒳.map (Spec.map (CommRingCat.ofHom eP)).op.toLoc).toFunctor.obj p.1)
            (artinHomSpec fk) (artinAugSpec (dualNumbers k k)) (artinAugSpec Pk)
            (artinAugSpec_comp_artinHomSpecK fk)).inv ≫
          (mcIso p.1 (Spec.map (CommRingCat.ofHom eP)) (artinAugSpec Pk) (artinAugSpec Pz)
            heP_aug).inv ≫ p.2.hom
        rw [CategoryTheory.Functor.map_comp, Category.assoc, reassoc_of% hstepR,
          reassoc_of% hstepL]
      have hz'₁ : Fk.map (pullbackFst _ _ _) z' = fwd x.val := by
        rw [← hz₁]; exact hleg _ _ heP_fst
      have hz'₂ : Fk.map (pullbackSnd _ _ _) z' = fwd y.val := by
        rw [← hz₂]; exact hleg _ _ heP_snd
      apply TangentSpace.ext
      change fwd (x + y).val = ((⟨fwd x.val⟩ : TangentSpace Fk) + ⟨fwd y.val⟩).val
      rw [haddZ, TangentSpace.add_val_of_map Fk hz'₁ hz'₂]
      exact (hleg _ _ heP_add).symm
  · apply TangentSpace.ext
    change fwd (c • x).val = (c • (⟨fwd x.val⟩ : TangentSpace Fk)).val
    rw [TangentSpace.smul_val, TangentSpace.smul_val]
    have hsc : artinHomSpec (scaleDualNumbers k c) ≫ sFwd =
        sFwd ≫ artinHomSpec (scaleDualNumbers ℤ c) := by
      rw [artinHomSpec_eq, artinHomSpec_eq, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; ext z
      change (scaleDualNumbers k c).hom.left.hom (eD z) =
        eD ((scaleDualNumbers ℤ c).hom.left.hom z)
      rw [scaleDualNumbers_apply_inl_add_inr, scaleDualNumbers_apply_inl_add_inr]; rfl
    induction hx : x.val using _root_.Quotient.inductionOn with
    | h p =>
      apply _root_.Quotient.sound
      let m := sFwd ≫ artinHomSpec (scaleDualNumbers ℤ c)
      refine ⟨(mcIso p.1 (artinHomSpec (scaleDualNumbers ℤ c)) sFwd m rfl).symm ≪≫
          mcIso p.1 sFwd (artinHomSpec (scaleDualNumbers k c)) m hsc, ?_⟩
      have hpL := mcIso_pentagon p.1 (artinHomSpec (scaleDualNumbers ℤ c)) sFwd
        (artinAugSpec (dualNumbers k k)) m (artinAugSpec (dualNumbers ℤ k))
        (artinAugSpec (dualNumbers ℤ k)) rfl hsFwd_aug
        (by rw [← Category.assoc, hsFwd_aug, artinAugSpec_comp_artinHomSpecZ])
      have hpR := mcIso_pentagon p.1 sFwd (artinHomSpec (scaleDualNumbers k c))
        (artinAugSpec (dualNumbers k k)) m (artinAugSpec (dualNumbers k k))
        (artinAugSpec (dualNumbers ℤ k)) hsc (artinAugSpec_comp_artinHomSpecK _)
        (by rw [← Category.assoc, hsFwd_aug, artinAugSpec_comp_artinHomSpecZ])
      have hstepR :
          (𝒳.map (artinAugSpec (dualNumbers k k)).op.toLoc).toFunctor.map
            (mcIso p.1 sFwd (artinHomSpec (scaleDualNumbers k c)) m hsc).hom ≫
          (mcIso ((𝒳.map sFwd.op.toLoc).toFunctor.obj p.1)
            (artinHomSpec (scaleDualNumbers k c)) (artinAugSpec (dualNumbers k k))
            (artinAugSpec (dualNumbers k k)) (artinAugSpec_comp_artinHomSpecK _)).inv ≫
          (mcIso p.1 sFwd (artinAugSpec (dualNumbers k k)) (artinAugSpec (dualNumbers ℤ k))
            hsFwd_aug).inv =
          (mcIso p.1 m (artinAugSpec (dualNumbers k k)) (artinAugSpec (dualNumbers ℤ k))
            (by rw [← Category.assoc, hsFwd_aug, artinAugSpec_comp_artinHomSpecZ])).inv := by
        rw [← Category.assoc, Iso.comp_inv_eq, Iso.eq_inv_comp, ← Category.assoc, hpR,
          Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have hstepL :
          (𝒳.map (artinAugSpec (dualNumbers k k)).op.toLoc).toFunctor.map
            (mcIso p.1 (artinHomSpec (scaleDualNumbers ℤ c)) sFwd m rfl).inv ≫
          (mcIso p.1 m (artinAugSpec (dualNumbers k k)) (artinAugSpec (dualNumbers ℤ k))
            (by rw [← Category.assoc, hsFwd_aug, artinAugSpec_comp_artinHomSpecZ])).inv =
          (mcIso ((𝒳.map (artinHomSpec (scaleDualNumbers ℤ c)).op.toLoc).toFunctor.obj p.1)
            sFwd (artinAugSpec (dualNumbers k k)) (artinAugSpec (dualNumbers ℤ k))
            hsFwd_aug).inv ≫
          (mcIso p.1 (artinHomSpec (scaleDualNumbers ℤ c)) (artinAugSpec (dualNumbers ℤ k))
            (artinAugSpec (dualNumbers ℤ k)) (artinAugSpec_comp_artinHomSpecZ _)).inv := by
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, Iso.eq_inv_comp,
          ← Category.assoc, ← hpL, Category.assoc, ← CategoryTheory.Functor.map_comp,
          Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
      change (𝒳.map (artinAugSpec (dualNumbers k k)).op.toLoc).toFunctor.map
          ((mcIso p.1 (artinHomSpec (scaleDualNumbers ℤ c)) sFwd m rfl).inv ≫
            (mcIso p.1 sFwd (artinHomSpec (scaleDualNumbers k c)) m hsc).hom) ≫
          ((mcIso ((𝒳.map sFwd.op.toLoc).toFunctor.obj p.1)
            (artinHomSpec (scaleDualNumbers k c)) (artinAugSpec (dualNumbers k k))
            (artinAugSpec (dualNumbers k k)) (artinAugSpec_comp_artinHomSpecK _)).inv ≫
          (mcIso p.1 sFwd (artinAugSpec (dualNumbers k k)) (artinAugSpec (dualNumbers ℤ k))
            hsFwd_aug).inv ≫ p.2.hom) =
        (mcIso ((𝒳.map (artinHomSpec (scaleDualNumbers ℤ c)).op.toLoc).toFunctor.obj p.1)
          sFwd (artinAugSpec (dualNumbers k k)) (artinAugSpec (dualNumbers ℤ k))
          hsFwd_aug).inv ≫
        (mcIso p.1 (artinHomSpec (scaleDualNumbers ℤ c)) (artinAugSpec (dualNumbers ℤ k))
          (artinAugSpec (dualNumbers ℤ k)) (artinAugSpec_comp_artinHomSpecZ _)).inv ≫ p.2.hom
      rw [CategoryTheory.Functor.map_comp, Category.assoc, reassoc_of% hstepR,
        reassoc_of% hstepL]

/-- Finite-dimensionality of stack tangent spaces gives `(H3)` for
`stackDeformFunctorZ 𝒳 x₀`. -/
theorem hasSchlessingerH3_stackDeformFunctorZ (𝒳 : SchPseudofunctor.{u}) [IsInGroupoids 𝒳]
    [HasStackRimSchlessinger 𝒳] [HasFiniteDimStackTangentSpaces 𝒳] {k : Type u} [Field k]
    (x₀ : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))) :
    HasSchlessingerH3 (stackDeformFunctorZ 𝒳 x₀) := by
  have hH3 : HasSchlessingerH3 (stackDeformFunctor k 𝒳 x₀) :=
    HasFiniteDimStackTangentSpaces.hasSchlessingerH3 k x₀
  have : Module.Finite k (TangentSpace (stackDeformFunctor k 𝒳 x₀)) := hH3.finite_tangentSpace
  have : HasSchlessingerH0 (stackDeformFunctorZ 𝒳 x₀) :=
    hasSchlessingerH0_stackDeformFunctorZ 𝒳 x₀
  have : HasSchlessingerH2 (stackDeformFunctorZ 𝒳 x₀) :=
    hasSchlessingerH2_stackDeformFunctorZ 𝒳 x₀
  exact { finite_tangentSpace := Module.Finite.equiv (tangentSpaceZEquiv 𝒳 x₀).symm }

end StackDeformFunctorZ

end TauCeti.AlgebraicGeometry
