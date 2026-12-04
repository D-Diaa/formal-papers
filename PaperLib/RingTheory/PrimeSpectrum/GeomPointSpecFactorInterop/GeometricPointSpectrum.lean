/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Descent.Contraction
public import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint

/-!
# Geometric Points, Contraction Surjectivity, and Affine Prime Spectrum Factorizations

This module bridges the category `TauCeti.AlgebraicGeometry.Scheme.GeometricPoint` of étale
geometric points with contraction morphisms `AlgebraicGeometry.Scheme.Hom.IsContraction` and
the prime-spectrum description of geometric points on affine schemes `Spec R`.

All definitions and theorems live in `namespace PaperLib.RingTheory.PrimeSpectrum` and are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.RingTheory.PrimeSpectrum.geometricPointPushforward`,
  `PaperLib.RingTheory.PrimeSpectrum.geometricPointPushforwardCompForget`,
  `PaperLib.RingTheory.PrimeSpectrum.geometricPointPushforwardId`,
  `PaperLib.RingTheory.PrimeSpectrum.geometricPointPushforwardComp`: covariant pushforward functor
  on geometric points along a scheme morphism, with forgetful compatibility and unit/composition
  natural isomorphisms.
* `PaperLib.RingTheory.PrimeSpectrum.geometricPointOfAlgClosure`: geometric point of `X` centered
  at `x : X` via `AlgebraicClosure (X.residueField x)`.
* `PaperLib.RingTheory.PrimeSpectrum.specHomEquivSigmaResidueFieldHom`: equivalence between
  morphisms `Spec (.of Ω) ⟶ Spec (.of R)` and pairs `(p, ι)` with `p : PrimeSpectrum R` and
  `ι : p.asIdeal.ResidueField →+* Ω` (complementing `AlgebraicGeometry.Spec.homEquivRingHom`).
* `PaperLib.RingTheory.PrimeSpectrum.affineSpecGeometricPointHomEquiv` and
  `PaperLib.RingTheory.PrimeSpectrum.affineSpecGeometricPointIsoEquiv`: canonical equivalences
  for morphisms and isomorphisms of geometric points over `Spec (.of R)`.
* `PaperLib.RingTheory.PrimeSpectrum.geometricPointOfResidueEmbedding`,
  `PaperLib.RingTheory.PrimeSpectrum.geometricPointOfPrimeAlgClosure`, and
  `PaperLib.RingTheory.PrimeSpectrum.fieldSpecCanonicalGeometricPoint`: affine geometric points
  constructed from residue-field embeddings, prime ideals, and separably closed fields.

## Main results

* `PaperLib.RingTheory.PrimeSpectrum.geometricPoint_surj_apply`,
  `PaperLib.RingTheory.PrimeSpectrum.geometricPoint_comp_surj_iff`,
  `PaperLib.RingTheory.PrimeSpectrum.geometricPoint_comp_contraction_surj`,
  `PaperLib.RingTheory.PrimeSpectrum.exists_geometricPoint_morphism_over_contraction`,
  `PaperLib.RingTheory.PrimeSpectrum.nonempty_iso_toPointFunctor_pushforward_contraction`:
  surjectivity on underlying points and geometric-point lifting along contractions.
* `PaperLib.RingTheory.PrimeSpectrum.geometricPoint_homMk_isoMk_naturality`: naturality of
  `GeometricPoint.homMk` and `GeometricPoint.isoMk` under pushforward functors and the étale
  point functor `GeometricPoint.toPointFunctor`.
* `PaperLib.RingTheory.PrimeSpectrum.specMap_default_asIdeal`,
  `PaperLib.RingTheory.PrimeSpectrum.ker_specPreimage_hom`,
  `PaperLib.RingTheory.PrimeSpectrum.affineSpec_geometricPoint_primeIdeal_lift`: prime-ideal
  kernel formulas and lifting of arbitrary prime ideals of `R` to geometric points of `Spec R`.
* `PaperLib.RingTheory.PrimeSpectrum.subsingleton_end_fieldSpecCanonicalGeometricPoint` and
  `PaperLib.RingTheory.PrimeSpectrum.not_geometricPoint_comp_surj_chart`: triviality of
  endomorphisms of `fieldSpecCanonicalGeometricPoint` and non-surjectivity of the standard affine
  chart `𝔸¹_k ↪ ℙ¹_k` on geometric points over any field `k`.

## References

* [A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique: I. Le langage des
  schémas*][grothendieck-1971] (1971), Grundlehren der Mathematischen Wissenschaften 166, Ch. I,
  §§1–3, ISBN 978-3-540-05113-8.
* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52, xvi+496,
  Ch. II, §§2–3, ISBN 0-387-90244-9, MR463157.
* [U. Görtz and T. Wedhorn, *Algebraic geometry II: cohomology of schemes. With examples and
  exercises*][goertz-wedhorn-2] (2023), Springer Studium Mathematik -- Master, Ch. 21,
  doi:10.1007/978-3-658-43031-3, ISBN 978-3-658-43031-3, Zbl 7802900.
* [The Stacks Project Authors, *Stacks Project*][stacks-project] (2018), Tags 04FN, 03PO.

## Tags

geometric point, contraction, prime spectrum, residue field, étale site
-/

public section

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme

namespace PaperLib.RingTheory.PrimeSpectrum

section Pushforward

variable {X Y Z : Scheme.{u}}

/-- Covariant pushforward of geometric points along a scheme morphism `f : X ⟶ Y`, sending
`(Ω, s : Spec Ω ⟶ X)` to `(Ω, s ≫ f)` and acting identically on the underlying morphism of
spectra of separably closed fields. -/
@[expose]
def geometricPointPushforward (f : X ⟶ Y) : GeometricPoint X ⥤ GeometricPoint Y where
  obj s := ⟨s.Ω, s.hom ≫ f⟩
  map φ := GeometricPoint.homMk φ.hom (by rw [← Category.assoc, φ.w])
  map_id _ := GeometricPoint.hom_ext rfl
  map_comp _ _ := GeometricPoint.hom_ext rfl

/-- Underlying separably closed field of a pushed-forward geometric point. -/
@[simp]
theorem geometricPointPushforward_obj_field (f : X ⟶ Y) (s : GeometricPoint X) :
    ((geometricPointPushforward f).obj s).Ω = s.Ω := rfl

/-- Structure morphism of a pushed-forward geometric point. -/
@[simp]
theorem geometricPointPushforward_obj_hom (f : X ⟶ Y) (s : GeometricPoint X) :
    ((geometricPointPushforward f).obj s).hom = s.hom ≫ f := rfl

/-- Underlying spectrum morphism of a pushed-forward morphism of geometric points. -/
@[simp]
theorem geometricPointPushforward_map_hom (f : X ⟶ Y) {s₁ s₂ : GeometricPoint X}
    (φ : s₁ ⟶ s₂) : ((geometricPointPushforward f).map φ).hom = φ.hom := rfl

/-- Pushforward along a scheme morphism commutes with the forgetful functor to `Scheme`. -/
def geometricPointPushforwardCompForget (f : X ⟶ Y) :
    geometricPointPushforward f ⋙ GeometricPoint.forget Y ≅ GeometricPoint.forget X :=
  NatIso.ofComponents
    (fun s ↦ Iso.refl ((GeometricPoint.forget Y).obj ((geometricPointPushforward f).obj s)))
    (fun φ ↦ by
      change φ.hom ≫ 𝟙 _ = 𝟙 _ ≫ φ.hom
      rw [Category.comp_id, Category.id_comp])

/-- Forward component of `geometricPointPushforwardCompForget` at `s`. -/
@[simp]
theorem geometricPointPushforwardCompForget_hom_app (f : X ⟶ Y) (s : GeometricPoint X) :
    (geometricPointPushforwardCompForget f).hom.app s = 𝟙 (Spec (.of s.Ω)) := by
  rfl

/-- Inverse component of `geometricPointPushforwardCompForget` at `s`. -/
@[simp]
theorem geometricPointPushforwardCompForget_inv_app (f : X ⟶ Y) (s : GeometricPoint X) :
    (geometricPointPushforwardCompForget f).inv.app s = 𝟙 (Spec (.of s.Ω)) := by
  rfl

private def geometricPointIsoOfId {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {h₁ h₂ : Spec (.of Ω) ⟶ S} (hh : h₂ = h₁) :
    (⟨Ω, h₁⟩ : GeometricPoint S) ≅ ⟨Ω, h₂⟩ where
  hom := ⟨𝟙 (Spec (.of Ω)), (Category.id_comp h₂).trans hh⟩
  inv := ⟨𝟙 (Spec (.of Ω)), (Category.id_comp h₁).trans hh.symm⟩
  hom_inv_id := GeometricPoint.hom_ext (Category.id_comp _)
  inv_hom_id := GeometricPoint.hom_ext (Category.id_comp _)

/-- Pushforward along the identity morphism is naturally isomorphic to the identity functor. -/
def geometricPointPushforwardId (X : Scheme.{u}) :
    geometricPointPushforward (𝟙 X) ≅ 𝟭 (GeometricPoint X) :=
  NatIso.ofComponents
    (fun s ↦ geometricPointIsoOfId (Category.comp_id s.hom).symm)
    (fun φ ↦ GeometricPoint.hom_ext
      ((Category.comp_id φ.hom).trans (Category.id_comp φ.hom).symm))

/-- Underlying morphism of the forward component of `geometricPointPushforwardId`. -/
@[simp]
theorem geometricPointPushforwardId_hom_app_hom (X : Scheme.{u}) (s : GeometricPoint X) :
    ((geometricPointPushforwardId X).hom.app s).hom = 𝟙 (Spec (.of s.Ω)) := by
  rfl

/-- Underlying morphism of the inverse component of `geometricPointPushforwardId`. -/
@[simp]
theorem geometricPointPushforwardId_inv_app_hom (X : Scheme.{u}) (s : GeometricPoint X) :
    ((geometricPointPushforwardId X).inv.app s).hom = 𝟙 (Spec (.of s.Ω)) := by
  rfl

/-- Pushforward along a composition of scheme morphisms is naturally isomorphic to the
composition of the pushforward functors. -/
def geometricPointPushforwardComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    geometricPointPushforward (f ≫ g) ≅
      geometricPointPushforward f ⋙ geometricPointPushforward g :=
  NatIso.ofComponents
    (fun s ↦ geometricPointIsoOfId (Category.assoc s.hom f g))
    (fun φ ↦ GeometricPoint.hom_ext
      ((Category.comp_id φ.hom).trans (Category.id_comp φ.hom).symm))

/-- Underlying morphism of the forward component of `geometricPointPushforwardComp`. -/
@[simp]
theorem geometricPointPushforwardComp_hom_app_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (s : GeometricPoint X) :
    ((geometricPointPushforwardComp f g).hom.app s).hom = 𝟙 (Spec (.of s.Ω)) := by
  rfl

/-- Underlying morphism of the inverse component of `geometricPointPushforwardComp`. -/
@[simp]
theorem geometricPointPushforwardComp_inv_app_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (s : GeometricPoint X) :
    ((geometricPointPushforwardComp f g).inv.app s).hom = 𝟙 (Spec (.of s.Ω)) := by
  rfl

/-- The geometric point of `X` centered at `x : X` obtained from an algebraic closure of the
residue field `κ(x)`. -/
@[expose]
def geometricPointOfAlgClosure (X : Scheme.{u}) (x : X) : GeometricPoint X :=
  ⟨AlgebraicClosure (X.residueField x), X.fromSpecAlgebraicClosure x⟩

/-- Underlying algebraically closed field of `geometricPointOfAlgClosure X x`. -/
@[simp]
theorem geometricPointOfAlgClosure_field (X : Scheme.{u}) (x : X) :
    (geometricPointOfAlgClosure X x).Ω = AlgebraicClosure (X.residueField x) := rfl

/-- Structure morphism of `geometricPointOfAlgClosure X x`. -/
@[simp]
theorem geometricPointOfAlgClosure_hom (X : Scheme.{u}) (x : X) :
    (geometricPointOfAlgClosure X x).hom = X.fromSpecAlgebraicClosure x := rfl

/-- Every point of `Spec κ(x)ᵃˡᵍ` maps to `x` under `geometricPointOfAlgClosure X x`. -/
theorem geometricPointOfAlgClosure_hom_apply (X : Scheme.{u}) (x : X)
    (p : Spec (.of (geometricPointOfAlgClosure X x).Ω)) :
    (geometricPointOfAlgClosure X x).hom p = x :=
  X.fromSpecAlgebraicClosure_apply x p

/-- Every scheme-theoretic point of `X` is the image of the unique point of a geometric point. -/
theorem geometricPoint_surj_apply (X : Scheme.{u}) :
    Function.Surjective (fun s : GeometricPoint X ↦ s.hom default) :=
  fun x ↦ ⟨geometricPointOfAlgClosure X x, geometricPointOfAlgClosure_hom_apply X x default⟩

/-- Composition with geometric points hits every point of the target if and only if the scheme
morphism `f : X ⟶ Y` is surjective on underlying topological spaces. -/
theorem geometricPoint_comp_surj_iff (f : X ⟶ Y) :
    Function.Surjective (fun s : GeometricPoint X ↦ (s.hom ≫ f) default) ↔
      Function.Surjective f := by
  constructor
  · intro h y
    obtain ⟨s, hs⟩ := h y
    exact ⟨s.hom default, by simpa [Scheme.Hom.comp_apply] using hs⟩
  · intro hf y
    obtain ⟨x, rfl⟩ := hf y
    refine ⟨geometricPointOfAlgClosure X x, ?_⟩
    dsimp only
    rw [Scheme.Hom.comp_apply, geometricPointOfAlgClosure_hom_apply]

/-- Every contraction morphism `c : X ⟶ Y` is surjective on underlying points after composition
with geometric points of `X`. -/
theorem geometricPoint_comp_contraction_surj (c : X ⟶ Y) [Scheme.Hom.IsContraction c] :
    Function.Surjective (fun s : GeometricPoint X ↦ (s.hom ≫ c) default) :=
  (geometricPoint_comp_surj_iff c).mpr (Scheme.Hom.surjective c)

/-- Every geometric point `t` of the target of a contraction `c : X ⟶ Y` is dominated by the
pushforward of a geometric point `s` of `X` via a morphism in `GeometricPoint Y`. -/
theorem exists_geometricPoint_morphism_over_contraction (c : X ⟶ Y) [Scheme.Hom.IsContraction c]
    (t : GeometricPoint Y) :
    ∃ (s : GeometricPoint X), Nonempty ((geometricPointPushforward c).obj s ⟶ t) := by
  obtain ⟨z, -⟩ := (Scheme.Hom.surjective (pullback.snd c t.hom)) default
  let sPb : GeometricPoint (pullback c t.hom) := geometricPointOfAlgClosure (pullback c t.hom) z
  refine ⟨(geometricPointPushforward (pullback.fst c t.hom)).obj sPb, ?_⟩
  refine ⟨GeometricPoint.homMk (sPb.hom ≫ pullback.snd c t.hom) ?_⟩
  change (sPb.hom ≫ pullback.snd c t.hom) ≫ t.hom = (sPb.hom ≫ pullback.fst c t.hom) ≫ c
  rw [Category.assoc, Category.assoc, pullback.condition]

/-- Every geometric point of the target of a contraction `c : X ⟶ Y` induces an étale point
isomorphic to the étale point of the pushforward of some geometric point of `X`. -/
theorem nonempty_iso_toPointFunctor_pushforward_contraction (c : X ⟶ Y)
    [Scheme.Hom.IsContraction c] (t : GeometricPoint Y) :
    ∃ (s : GeometricPoint X),
      Nonempty ((GeometricPoint.toPointFunctor Y).obj ((geometricPointPushforward c).obj s) ≅
        (GeometricPoint.toPointFunctor Y).obj t) := by
  obtain ⟨s, ⟨φ⟩⟩ := exists_geometricPoint_morphism_over_contraction c t
  exact ⟨s, ⟨asIso ((GeometricPoint.toPointFunctor Y).map φ)⟩⟩

end Pushforward

section HomMkIsoMkNaturality

variable {S T : Scheme.{u}}

/-- `GeometricPoint.homMk` on the identity spectrum morphism equals the identity morphism. -/
theorem geometricPoint_homMk_id (s : GeometricPoint S) :
    GeometricPoint.homMk (𝟙 (Spec (.of s.Ω))) (Category.id_comp s.hom) = 𝟙 s :=
  GeometricPoint.hom_ext rfl

/-- `GeometricPoint.homMk` preserves composition of underlying spectrum morphisms. -/
theorem geometricPoint_homMk_comp {s₁ s₂ s₃ : GeometricPoint S}
    (φ : Spec (.of s₁.Ω) ⟶ Spec (.of s₂.Ω)) (w₁ : φ ≫ s₂.hom = s₁.hom)
    (ψ : Spec (.of s₂.Ω) ⟶ Spec (.of s₃.Ω)) (w₂ : ψ ≫ s₃.hom = s₂.hom) :
    GeometricPoint.homMk φ w₁ ≫ GeometricPoint.homMk ψ w₂ =
      GeometricPoint.homMk (φ ≫ ψ) (by rw [Category.assoc, w₂, w₁]) :=
  GeometricPoint.hom_ext rfl

/-- Forward morphism of `GeometricPoint.isoMk e w` as a `GeometricPoint.homMk`. -/
theorem geometricPoint_isoMk_hom {s₁ s₂ : GeometricPoint S}
    (e : Spec (.of s₁.Ω) ≅ Spec (.of s₂.Ω)) (w : e.hom ≫ s₂.hom = s₁.hom) :
    (GeometricPoint.isoMk e w).hom = GeometricPoint.homMk e.hom w :=
  GeometricPoint.hom_ext (GeometricPoint.isoMk_hom_hom e w)

/-- Inverse morphism of `GeometricPoint.isoMk e w` as a `GeometricPoint.homMk`. -/
theorem geometricPoint_isoMk_inv {s₁ s₂ : GeometricPoint S}
    (e : Spec (.of s₁.Ω) ≅ Spec (.of s₂.Ω)) (w : e.hom ≫ s₂.hom = s₁.hom) :
    (GeometricPoint.isoMk e w).inv =
      GeometricPoint.homMk e.inv (by rw [Iso.inv_comp_eq, w]) :=
  GeometricPoint.hom_ext (GeometricPoint.isoMk_inv_hom e w)

/-- `GeometricPoint.isoMk` on the identity isomorphism equals `Iso.refl`. -/
theorem geometricPoint_isoMk_refl (s : GeometricPoint S) :
    GeometricPoint.isoMk (Iso.refl (Spec (.of s.Ω))) (Category.id_comp s.hom) = Iso.refl s := by
  ext
  simp [GeometricPoint.isoMk_hom_hom]

/-- Symmetry of `GeometricPoint.isoMk` corresponds to symmetry of the spectrum isomorphism. -/
theorem geometricPoint_isoMk_symm {s₁ s₂ : GeometricPoint S}
    (e : Spec (.of s₁.Ω) ≅ Spec (.of s₂.Ω)) (w : e.hom ≫ s₂.hom = s₁.hom) :
    (GeometricPoint.isoMk e w).symm =
      GeometricPoint.isoMk e.symm (by rw [Iso.symm_hom, Iso.inv_comp_eq, w]) := by
  ext
  simp [GeometricPoint.isoMk_inv_hom, GeometricPoint.isoMk_hom_hom]

/-- Transitivity of `GeometricPoint.isoMk` corresponds to composition of spectrum isomorphisms. -/
theorem geometricPoint_isoMk_trans {s₁ s₂ s₃ : GeometricPoint S}
    (e₁ : Spec (.of s₁.Ω) ≅ Spec (.of s₂.Ω)) (w₁ : e₁.hom ≫ s₂.hom = s₁.hom)
    (e₂ : Spec (.of s₂.Ω) ≅ Spec (.of s₃.Ω)) (w₂ : e₂.hom ≫ s₃.hom = s₂.hom) :
    GeometricPoint.isoMk e₁ w₁ ≪≫ GeometricPoint.isoMk e₂ w₂ =
      GeometricPoint.isoMk (e₁ ≪≫ e₂) (by simp [Category.assoc, w₂, w₁]) := by
  ext
  simp [GeometricPoint.isoMk_hom_hom]

/-- `geometricPointPushforward` commutes with `GeometricPoint.homMk`. -/
theorem geometricPointPushforward_map_homMk (f : S ⟶ T) {s₁ s₂ : GeometricPoint S}
    (φ : Spec (.of s₁.Ω) ⟶ Spec (.of s₂.Ω)) (w : φ ≫ s₂.hom = s₁.hom) :
    (geometricPointPushforward f).map (GeometricPoint.homMk φ w) =
      GeometricPoint.homMk (s₁ := (geometricPointPushforward f).obj s₁)
        (s₂ := (geometricPointPushforward f).obj s₂) φ
        ((Category.assoc φ s₂.hom f).symm.trans (congrArg (· ≫ f) w)) :=
  GeometricPoint.hom_ext rfl

/-- `geometricPointPushforward` commutes with `GeometricPoint.isoMk`. -/
theorem geometricPointPushforward_mapIso_isoMk (f : S ⟶ T) {s₁ s₂ : GeometricPoint S}
    (e : Spec (.of s₁.Ω) ≅ Spec (.of s₂.Ω)) (w : e.hom ≫ s₂.hom = s₁.hom) :
    (geometricPointPushforward f).mapIso (GeometricPoint.isoMk e w) =
      GeometricPoint.isoMk (s₁ := (geometricPointPushforward f).obj s₁)
        (s₂ := (geometricPointPushforward f).obj s₂) e
        ((Category.assoc e.hom s₂.hom f).symm.trans (congrArg (· ≫ f) w)) := by
  ext
  exact (GeometricPoint.isoMk_hom_hom e w).trans
    (GeometricPoint.isoMk_hom_hom (s₁ := (geometricPointPushforward f).obj s₁)
      (s₂ := (geometricPointPushforward f).obj s₂) e _).symm

/-- Applying `GeometricPoint.toPointFunctor` to `GeometricPoint.isoMk` agrees with
`GeometricPoint.homMk`. -/
theorem toPointFunctor_mapIso_isoMk_hom {s₁ s₂ : GeometricPoint S}
    (e : Spec (.of s₁.Ω) ≅ Spec (.of s₂.Ω)) (w : e.hom ≫ s₂.hom = s₁.hom) :
    ((GeometricPoint.toPointFunctor S).mapIso (GeometricPoint.isoMk e w)).hom =
      (GeometricPoint.toPointFunctor S).map (GeometricPoint.homMk e.hom w) := by
  simp [geometricPoint_isoMk_hom]

/-- Naturality of `GeometricPoint.homMk` and `GeometricPoint.isoMk` under both scheme pushforward
`geometricPointPushforward f` and the étale point functor `GeometricPoint.toPointFunctor`. -/
theorem geometricPoint_homMk_isoMk_naturality (f : S ⟶ T) {s₁ s₂ : GeometricPoint S}
    (e : Spec (.of s₁.Ω) ≅ Spec (.of s₂.Ω)) (w : e.hom ≫ s₂.hom = s₁.hom) :
    (geometricPointPushforward f).map (GeometricPoint.homMk e.hom w) =
        GeometricPoint.homMk (s₁ := (geometricPointPushforward f).obj s₁)
          (s₂ := (geometricPointPushforward f).obj s₂) e.hom
          ((Category.assoc e.hom s₂.hom f).symm.trans (congrArg (· ≫ f) w)) ∧
      (geometricPointPushforward f).mapIso (GeometricPoint.isoMk e w) =
        GeometricPoint.isoMk (s₁ := (geometricPointPushforward f).obj s₁)
          (s₂ := (geometricPointPushforward f).obj s₂) e
          ((Category.assoc e.hom s₂.hom f).symm.trans (congrArg (· ≫ f) w)) ∧
      ((GeometricPoint.toPointFunctor S).mapIso (GeometricPoint.isoMk e w)).hom =
        (GeometricPoint.toPointFunctor S).map (GeometricPoint.homMk e.hom w) ∧
      ∀ (U : S.Etale) (u : Over.mk s₂.hom ⟶ (Scheme.Etale.forget S).obj U),
        (((GeometricPoint.toPointFunctor S).map (GeometricPoint.homMk e.hom w)).hom.app U u :
            Over.mk s₁.hom ⟶ _).left = e.hom ≫ u.left :=
  ⟨geometricPointPushforward_map_homMk f e.hom w,
    geometricPointPushforward_mapIso_isoMk f e w,
    toPointFunctor_mapIso_isoMk_hom e w,
    fun U u ↦ GeometricPoint.toPointFunctor_map_hom_app_left (GeometricPoint.homMk e.hom w) U u⟩

/-- Underlying morphism of `GeometricPoint.isoMk` on an affine `Scheme.Spec.mapIso`. -/
theorem geometricPoint_isoMk_SpecMapIso {s₁ s₂ : GeometricPoint S}
    (e : s₂.Ω ≃+* s₁.Ω)
    (w : (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom ≫ s₂.hom = s₁.hom) :
    (GeometricPoint.isoMk (Scheme.Spec.mapIso e.toCommRingCatIso.op) w).hom =
      GeometricPoint.homMk (Spec.map (CommRingCat.ofHom e.toRingHom)) w :=
  geometricPoint_isoMk_hom (Scheme.Spec.mapIso e.toCommRingCatIso.op) w

/-- Every morphism of geometric points preserves the underlying scheme-theoretic point. -/
theorem geometricPoint_hom_apply_default {s₁ s₂ : GeometricPoint S} (φ : s₁ ⟶ s₂) :
    s₁.hom default = s₂.hom default := by
  rw [← φ.w, Scheme.Hom.comp_apply]
  congr 1
  exact Subsingleton.elim _ _

/-- Two geometric points centered at distinct scheme-theoretic points admit no morphism between
them. -/
theorem isEmpty_geometricPoint_hom_of_ne_default {s₁ s₂ : GeometricPoint S}
    (h : s₁.hom default ≠ s₂.hom default) : IsEmpty (s₁ ⟶ s₂) :=
  ⟨fun φ ↦ h (geometricPoint_hom_apply_default φ)⟩

end HomMkIsoMkNaturality

section AffinePrimeSpectrum

/-- The image of the unique point of `Spec Ω` under `Spec.map α` is the prime ideal `ker α`. -/
theorem specMap_default_asIdeal {R Ω : Type u} [CommRing R] [Field Ω] (α : R →+* Ω) :
    (Spec.map (CommRingCat.ofHom α) default).asIdeal = RingHom.ker α := by
  change Ideal.comap α (default : Spec (.of Ω)).asIdeal = RingHom.ker α
  have hbot : (default : Spec (.of Ω)).asIdeal = ⊥ :=
    @Ideal.eq_bot_of_prime Ω _ (default : Spec (.of Ω)).asIdeal (default : Spec (.of Ω)).isPrime
  rw [hbot, RingHom.ker_eq_comap_bot]

/-- For any morphism `h : Spec Ω ⟶ Spec R`, the kernel of the induced ring homomorphism
`R →+* Ω` equals the prime ideal `h default`. -/
theorem ker_specPreimage_hom {R Ω : Type u} [CommRing R] [Field Ω]
    (h : Spec (.of Ω) ⟶ Spec (.of R)) :
    RingHom.ker (Spec.preimage h).hom = (h default).asIdeal := by
  conv_rhs => rw [← Spec.map_preimage h]
  exact (specMap_default_asIdeal (Spec.preimage h).hom).symm

private def specPointToPrime {R Ω : Type u} [CommRing R] [Field Ω]
    (h : Spec (.of Ω) ⟶ Spec (.of R)) : PrimeSpectrum R :=
  ⟨(h default).asIdeal, (h default).isPrime⟩

private lemma primeCompl_le_comap_isUnit {R Ω : Type u} [CommRing R] [Field Ω]
    (h : Spec (.of Ω) ⟶ Spec (.of R)) :
    (specPointToPrime h).asIdeal.primeCompl ≤ (IsUnit.submonoid Ω).comap (Spec.preimage h).hom := by
  intro r hr
  have hne : (Spec.preimage h).hom r ≠ 0 := by
    intro h0
    apply hr
    change r ∈ (h default).asIdeal
    rw [← ker_specPreimage_hom h]
    exact h0
  exact isUnit_iff_ne_zero.mpr hne

private def specResidueLift {R Ω : Type u} [CommRing R] [Field Ω]
    (h : Spec (.of Ω) ⟶ Spec (.of R)) : (specPointToPrime h).asIdeal.ResidueField →+* Ω :=
  Ideal.ResidueField.lift (specPointToPrime h).asIdeal (Spec.preimage h).hom
    (le_of_eq (ker_specPreimage_hom h).symm) (primeCompl_le_comap_isUnit h)

private lemma specResidueLift_algebraMap {R Ω : Type u} [CommRing R] [Field Ω]
    (h : Spec (.of Ω) ⟶ Spec (.of R)) (r : R) :
    specResidueLift h (algebraMap R (specPointToPrime h).asIdeal.ResidueField r) =
      (Spec.preimage h).hom r :=
  Ideal.ResidueField.lift_algebraMap (specPointToPrime h).asIdeal (Spec.preimage h).hom
    (le_of_eq (ker_specPreimage_hom h).symm) (primeCompl_le_comap_isUnit h) r

private lemma sigma_residueField_ext {R Ω : Type u} [CommRing R] [Field Ω]
    {p q : PrimeSpectrum R} {f : p.asIdeal.ResidueField →+* Ω}
    {g : q.asIdeal.ResidueField →+* Ω}
    (hp : p = q)
    (hfg : ∀ r : R, f (algebraMap R p.asIdeal.ResidueField r) =
      g (algebraMap R q.asIdeal.ResidueField r)) :
    (⟨p, f⟩ : Σ x : PrimeSpectrum R, x.asIdeal.ResidueField →+* Ω) = ⟨q, g⟩ := by
  subst hp
  congr 1
  apply Ideal.ResidueField.ringHom_ext
  ext r
  exact hfg r

/-- Morphisms `Spec Ω ⟶ Spec R` from the spectrum of a field `Ω` are canonically equivalent to
pairs consisting of a prime `p : PrimeSpectrum R` and a residue-field embedding
`κ(p) →+* Ω`. -/
def specHomEquivSigmaResidueFieldHom (R Ω : Type u) [CommRing R] [Field Ω] :
    (Spec (.of Ω) ⟶ Spec (.of R)) ≃ Σ p : PrimeSpectrum R, p.asIdeal.ResidueField →+* Ω where
  toFun h := ⟨specPointToPrime h, specResidueLift h⟩
  invFun x := Spec.map (CommRingCat.ofHom (x.2.comp (algebraMap R x.1.asIdeal.ResidueField)))
  left_inv h := by
    dsimp only
    have hcomp :
        (specResidueLift h).comp (algebraMap R (specPointToPrime h).asIdeal.ResidueField) =
          (Spec.preimage h).hom := by
      ext r
      exact specResidueLift_algebraMap h r
    rw [hcomp]
    exact Spec.map_preimage h
  right_inv x := by
    rcases x with ⟨p, ι⟩
    dsimp only
    apply sigma_residueField_ext
    · apply PrimeSpectrum.ext
      change (Spec.map (CommRingCat.ofHom (ι.comp (algebraMap R p.asIdeal.ResidueField)))
          default).asIdeal = p.asIdeal
      rw [specMap_default_asIdeal, RingHom.ker_comp_of_injective _ ι.injective,
        Ideal.ker_algebraMap_residueField]
    · intro r
      rw [specResidueLift_algebraMap]
      have h := Spec.preimage_map
        (CommRingCat.ofHom (ι.comp (algebraMap R p.asIdeal.ResidueField)))
      exact congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom h)) r

/-- First projection of `specHomEquivSigmaResidueFieldHom` is the image prime of the unique point
of `Spec Ω`. -/
@[simp]
theorem specHomEquivSigmaResidueFieldHom_fst (R Ω : Type u) [CommRing R] [Field Ω]
    (h : Spec (.of Ω) ⟶ Spec (.of R)) :
    (specHomEquivSigmaResidueFieldHom R Ω h).1 = (h default : PrimeSpectrum R) :=
  PrimeSpectrum.ext rfl

/-- Evaluation of the residue-field embedding of `specHomEquivSigmaResidueFieldHom R Ω h` on
`algebraMap R κ(p)`. -/
theorem specHomEquivSigmaResidueFieldHom_snd_algebraMap (R Ω : Type u) [CommRing R] [Field Ω]
    (h : Spec (.of Ω) ⟶ Spec (.of R)) (r : R) :
    (specHomEquivSigmaResidueFieldHom R Ω h).2
        (algebraMap R (specHomEquivSigmaResidueFieldHom R Ω h).1.asIdeal.ResidueField r) =
      (Spec.preimage h).hom r :=
  specResidueLift_algebraMap h r

/-- Inverse evaluation of `specHomEquivSigmaResidueFieldHom`. -/
@[simp]
theorem specHomEquivSigmaResidueFieldHom_symm_apply (R Ω : Type u) [CommRing R] [Field Ω]
    (x : Σ p : PrimeSpectrum R, p.asIdeal.ResidueField →+* Ω) :
    (specHomEquivSigmaResidueFieldHom R Ω).symm x =
      Spec.map (CommRingCat.ofHom (x.2.comp (algebraMap R x.1.asIdeal.ResidueField))) := by
  rfl

section ImplicitRing

variable {R : Type u} [CommRing R]

private lemma specMap_comp_preimage_eq {s₁ s₂ : GeometricPoint (Spec (.of R))}
    {σ : s₂.Ω →+* s₁.Ω} (hσ : σ.comp (Spec.preimage s₂.hom).hom = (Spec.preimage s₁.hom).hom) :
    Spec.map (CommRingCat.ofHom σ) ≫ s₂.hom = s₁.hom := by
  have hs : Spec.map (CommRingCat.ofHom σ) ≫ Spec.map (Spec.preimage s₂.hom) =
      Spec.map (Spec.preimage s₁.hom) := by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext hσ
  simpa only [Spec.map_preimage] using hs

/-- Morphisms between geometric points of `Spec R` correspond canonically to field homomorphisms
`σ : s₂.Ω →+* s₁.Ω` commuting with the induced ring homomorphisms from `R`. -/
def affineSpecGeometricPointHomEquiv (s₁ s₂ : GeometricPoint (Spec (.of R))) :
    (s₁ ⟶ s₂) ≃
      {σ : s₂.Ω →+* s₁.Ω // σ.comp (Spec.preimage s₂.hom).hom = (Spec.preimage s₁.hom).hom} where
  toFun φ :=
    ⟨(Spec.preimage φ.hom).hom, by
      have h : Spec.map (Spec.preimage s₂.hom ≫ Spec.preimage φ.hom) =
          Spec.map (Spec.preimage s₁.hom) := by
        rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Spec.map_preimage, φ.w]
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)⟩
  invFun σ := GeometricPoint.homMk (Spec.map (CommRingCat.ofHom σ.1)) (specMap_comp_preimage_eq σ.2)
  left_inv φ := GeometricPoint.hom_ext (Spec.map_preimage φ.hom)
  right_inv σ :=
    Subtype.ext (congrArg CommRingCat.Hom.hom (Spec.preimage_map (CommRingCat.ofHom σ.1)))

/-- Forward evaluation of `affineSpecGeometricPointHomEquiv`. -/
@[simp]
theorem affineSpecGeometricPointHomEquiv_apply (s₁ s₂ : GeometricPoint (Spec (.of R)))
    (φ : s₁ ⟶ s₂) :
    (affineSpecGeometricPointHomEquiv s₁ s₂ φ).1 = (Spec.preimage φ.hom).hom := by
  rfl

/-- Underlying spectrum morphism of the inverse of `affineSpecGeometricPointHomEquiv`. -/
@[simp]
theorem affineSpecGeometricPointHomEquiv_symm_apply (s₁ s₂ : GeometricPoint (Spec (.of R)))
    (σ : {σ : s₂.Ω →+* s₁.Ω // σ.comp (Spec.preimage s₂.hom).hom = (Spec.preimage s₁.hom).hom}) :
    ((affineSpecGeometricPointHomEquiv s₁ s₂).symm σ).hom =
      Spec.map (CommRingCat.ofHom σ.1) := by
  rfl

/-- Isomorphisms between geometric points of `Spec R` correspond canonically to field
isomorphisms `e : s₂.Ω ≃+* s₁.Ω` commuting with the induced ring homomorphisms from `R`. -/
def affineSpecGeometricPointIsoEquiv (s₁ s₂ : GeometricPoint (Spec (.of R))) :
    (s₁ ≅ s₂) ≃
      {e : s₂.Ω ≃+* s₁.Ω //
        (e : s₂.Ω →+* s₁.Ω).comp (Spec.preimage s₂.hom).hom = (Spec.preimage s₁.hom).hom} where
  toFun e :=
    ⟨RingEquiv.ofRingHom
        (Spec.preimage e.hom.hom).hom
        (Spec.preimage e.inv.hom).hom
        (by
          have h : Spec.preimage e.inv.hom ≫ Spec.preimage e.hom.hom = 𝟙 _ := by
            apply Spec.map_injective
            rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Spec.map_id,
              ← GeometricPoint.comp_hom, e.hom_inv_id, GeometricPoint.id_hom]
          exact congrArg CommRingCat.Hom.hom h)
        (by
          have h : Spec.preimage e.hom.hom ≫ Spec.preimage e.inv.hom = 𝟙 _ := by
            apply Spec.map_injective
            rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Spec.map_id,
              ← GeometricPoint.comp_hom, e.inv_hom_id, GeometricPoint.id_hom]
          exact congrArg CommRingCat.Hom.hom h),
      (affineSpecGeometricPointHomEquiv s₁ s₂ e.hom).2⟩
  invFun e :=
    GeometricPoint.isoMk (Scheme.Spec.mapIso e.1.toCommRingCatIso.op) (by
      change Spec.map (CommRingCat.ofHom (e.1 : s₂.Ω →+* s₁.Ω)) ≫ s₂.hom = s₁.hom
      exact specMap_comp_preimage_eq e.2)
  left_inv e := by
    ext
    simp only [GeometricPoint.isoMk_hom_hom, Functor.mapIso_hom, Iso.op_hom,
      RingEquiv.toCommRingCatIso_hom, Scheme.Spec_map, Quiver.Hom.unop_op]
    exact Spec.map_preimage e.hom.hom
  right_inv e := by
    apply Subtype.ext
    ext x
    change (Spec.preimage
      (GeometricPoint.isoMk (Scheme.Spec.mapIso e.1.toCommRingCatIso.op) _).hom.hom).hom x =
      e.1 x
    rw [GeometricPoint.isoMk_hom_hom]
    have h := Spec.preimage_map (CommRingCat.ofHom e.1.toRingHom)
    exact congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom h)) x

/-- Forward ring homomorphism underlying `affineSpecGeometricPointIsoEquiv`. -/
@[simp]
theorem affineSpecGeometricPointIsoEquiv_apply_coe
    (s₁ s₂ : GeometricPoint (Spec (.of R))) (e : s₁ ≅ s₂) :
    ((affineSpecGeometricPointIsoEquiv s₁ s₂ e).1 : s₂.Ω →+* s₁.Ω) =
      (Spec.preimage e.hom.hom).hom := by
  rfl

/-- Construct a geometric point of `Spec R` from a prime `p : PrimeSpectrum R` and an embedding
of its residue field `κ(p)` into a separably closed field `Ω`. -/
@[expose]
def geometricPointOfResidueEmbedding (p : PrimeSpectrum R) (Ω : Type u)
    [Field Ω] [IsSepClosed Ω] (ι : p.asIdeal.ResidueField →+* Ω) :
    GeometricPoint (Spec (.of R)) :=
  ⟨Ω, Spec.map (CommRingCat.ofHom (ι.comp (algebraMap R p.asIdeal.ResidueField)))⟩

/-- Underlying separably closed field of `geometricPointOfResidueEmbedding`. -/
@[simp]
theorem geometricPointOfResidueEmbedding_field (p : PrimeSpectrum R) (Ω : Type u)
    [Field Ω] [IsSepClosed Ω] (ι : p.asIdeal.ResidueField →+* Ω) :
    (geometricPointOfResidueEmbedding p Ω ι).Ω = Ω := rfl

/-- Structure morphism of `geometricPointOfResidueEmbedding`. -/
@[simp]
theorem geometricPointOfResidueEmbedding_hom (p : PrimeSpectrum R) (Ω : Type u)
    [Field Ω] [IsSepClosed Ω] (ι : p.asIdeal.ResidueField →+* Ω) :
    (geometricPointOfResidueEmbedding p Ω ι).hom =
      Spec.map (CommRingCat.ofHom (ι.comp (algebraMap R p.asIdeal.ResidueField))) := rfl

/-- The unique point of `Spec Ω` maps to `p` under `geometricPointOfResidueEmbedding p Ω ι`. -/
theorem geometricPointOfResidueEmbedding_hom_default (p : PrimeSpectrum R) (Ω : Type u)
    [Field Ω] [IsSepClosed Ω] (ι : p.asIdeal.ResidueField →+* Ω) :
    (geometricPointOfResidueEmbedding p Ω ι).hom default = p := by
  apply PrimeSpectrum.ext
  change (Spec.map (CommRingCat.ofHom (ι.comp (algebraMap R p.asIdeal.ResidueField)))
      default).asIdeal = p.asIdeal
  rw [specMap_default_asIdeal, RingHom.ker_comp_of_injective _ ι.injective,
    Ideal.ker_algebraMap_residueField]

/-- Kernel of the ring homomorphism induced by `geometricPointOfResidueEmbedding p Ω ι`. -/
theorem ker_preimage_geometricPointOfResidueEmbedding (p : PrimeSpectrum R) (Ω : Type u)
    [Field Ω] [IsSepClosed Ω] (ι : p.asIdeal.ResidueField →+* Ω) :
    RingHom.ker (Spec.preimage (geometricPointOfResidueEmbedding p Ω ι).hom).hom = p.asIdeal := by
  rw [ker_specPreimage_hom, geometricPointOfResidueEmbedding_hom_default]

/-- Factorization of `(geometricPointOfResidueEmbedding p Ω ι).hom` through `Spec κ(p)`. -/
theorem geometricPointOfResidueEmbedding_factor (p : PrimeSpectrum R) (Ω : Type u)
    [Field Ω] [IsSepClosed Ω] (ι : p.asIdeal.ResidueField →+* Ω) :
    (geometricPointOfResidueEmbedding p Ω ι).hom =
      Spec.map (CommRingCat.ofHom ι) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)) := by
  rw [geometricPointOfResidueEmbedding_hom, ← Spec.map_comp]
  rfl

/-- Canonical geometric point of `Spec R` over a prime ideal `𝔭 : Ideal R`, taking the algebraic
closure of the residue field `κ(𝔭)`. -/
@[expose]
def geometricPointOfPrimeAlgClosure (𝔭 : Ideal R) [𝔭.IsPrime] :
    GeometricPoint (Spec (.of R)) :=
  geometricPointOfResidueEmbedding ⟨𝔭, inferInstance⟩ (AlgebraicClosure 𝔭.ResidueField)
    (algebraMap 𝔭.ResidueField (AlgebraicClosure 𝔭.ResidueField))

/-- Underlying algebraically closed field of `geometricPointOfPrimeAlgClosure 𝔭`. -/
@[simp]
theorem geometricPointOfPrimeAlgClosure_field (𝔭 : Ideal R) [𝔭.IsPrime] :
    (geometricPointOfPrimeAlgClosure 𝔭).Ω = AlgebraicClosure 𝔭.ResidueField := rfl

/-- Underlying prime ideal of the image of `default` under `geometricPointOfPrimeAlgClosure 𝔭`. -/
theorem geometricPointOfPrimeAlgClosure_hom_default_asIdeal (𝔭 : Ideal R) [𝔭.IsPrime] :
    ((geometricPointOfPrimeAlgClosure 𝔭).hom default).asIdeal = 𝔭 := by
  change ((geometricPointOfResidueEmbedding ⟨𝔭, inferInstance⟩ _ _).hom default).asIdeal = 𝔭
  rw [geometricPointOfResidueEmbedding_hom_default]

/-- Kernel of the ring homomorphism induced by `geometricPointOfPrimeAlgClosure 𝔭`. -/
@[simp]
theorem ker_preimage_geometricPointOfPrimeAlgClosure (𝔭 : Ideal R) [𝔭.IsPrime] :
    RingHom.ker (Spec.preimage (geometricPointOfPrimeAlgClosure 𝔭).hom).hom = 𝔭 := by
  rw [ker_specPreimage_hom, geometricPointOfPrimeAlgClosure_hom_default_asIdeal]

end ImplicitRing

/-- Every prime ideal `𝔭` of a commutative ring `R` lifts to a geometric point `s` of `Spec R`
whose underlying point is `𝔭`, whose induced ring-homomorphism kernel is `𝔭`, and whose structure
morphism factors through `Spec κ(𝔭)` via a residue-field embedding `κ(𝔭) →+* s.Ω`. -/
theorem affineSpec_geometricPoint_primeIdeal_lift (R : Type u) [CommRing R]
    (𝔭 : Ideal R) [𝔭.IsPrime] :
    ∃ s : GeometricPoint (Spec (.of R)),
      (s.hom default).asIdeal = 𝔭 ∧
      RingHom.ker (Spec.preimage s.hom).hom = 𝔭 ∧
      ∃ ι : 𝔭.ResidueField →+* s.Ω,
        s.hom = Spec.map (CommRingCat.ofHom ι) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R 𝔭.ResidueField)) := by
  refine ⟨geometricPointOfPrimeAlgClosure 𝔭,
    geometricPointOfPrimeAlgClosure_hom_default_asIdeal 𝔭,
    ker_preimage_geometricPointOfPrimeAlgClosure 𝔭,
    algebraMap 𝔭.ResidueField (AlgebraicClosure 𝔭.ResidueField), ?_⟩
  exact geometricPointOfResidueEmbedding_factor ⟨𝔭, inferInstance⟩
    (AlgebraicClosure 𝔭.ResidueField)
    (algebraMap 𝔭.ResidueField (AlgebraicClosure 𝔭.ResidueField))

end AffinePrimeSpectrum

section FieldSpectrumAndCharts

/-- The canonical identity geometric point of the spectrum of a separably closed field `k`. -/
@[expose]
def fieldSpecCanonicalGeometricPoint (k : Type u) [Field k] [IsSepClosed k] :
    GeometricPoint (Spec (.of k)) :=
  ⟨k, 𝟙 (Spec (.of k))⟩

/-- Underlying separably closed field of `fieldSpecCanonicalGeometricPoint k`. -/
@[simp]
theorem fieldSpecCanonicalGeometricPoint_field (k : Type u) [Field k] [IsSepClosed k] :
    (fieldSpecCanonicalGeometricPoint k).Ω = k := rfl

/-- Structure morphism of `fieldSpecCanonicalGeometricPoint k`. -/
@[simp]
theorem fieldSpecCanonicalGeometricPoint_hom (k : Type u) [Field k] [IsSepClosed k] :
    (fieldSpecCanonicalGeometricPoint k).hom = 𝟙 (Spec (.of k)) := rfl

/-- The canonical identity geometric point of `Spec k` for a separably closed field `k` has a
unique endomorphism. -/
theorem subsingleton_end_fieldSpecCanonicalGeometricPoint (k : Type u) [Field k] [IsSepClosed k] :
    Subsingleton (fieldSpecCanonicalGeometricPoint k ⟶ fieldSpecCanonicalGeometricPoint k) :=
  ⟨fun f g ↦ GeometricPoint.hom_ext
    ((Category.comp_id f.hom).symm.trans (f.w.trans (g.w.symm.trans (Category.comp_id g.hom))))⟩

/-- Over any field `k`, the standard affine chart `𝔸¹_k ↪ ℙ¹_k` is not surjective on underlying
points of geometric points, missing the point at infinity. -/
theorem not_geometricPoint_comp_surj_chart (k : Type u) [Field k] :
    ¬ Function.Surjective
        (fun s : GeometricPoint (Spec (.of (Polynomial k))) ↦
          (s.hom ≫ projectiveLine.polynomialChartι k 0) default) := by
  intro hsurj
  obtain ⟨s, hs⟩ := hsurj (projectiveLine.infinity k)
  apply projectiveLine.infinity_notMem_range_polynomialChartι k
  exact ⟨s.hom default, by simpa [Scheme.Hom.comp_apply] using hs⟩

end FieldSpectrumAndCharts

section Examples

-- Positive spectrum-of-a-field example over `AlgebraicClosure ℚ`.
example :
    ∃ s₀ : GeometricPoint (Spec (.of (AlgebraicClosure ℚ))),
      s₀.Ω = AlgebraicClosure ℚ ∧
      Subsingleton (s₀ ⟶ s₀) ∧
      (s₀.hom default).asIdeal = ⊥ := by
  refine ⟨fieldSpecCanonicalGeometricPoint (AlgebraicClosure ℚ), rfl,
    subsingleton_end_fieldSpecCanonicalGeometricPoint (AlgebraicClosure ℚ), ?_⟩
  let s₀ := fieldSpecCanonicalGeometricPoint (AlgebraicClosure ℚ)
  have hprime : (s₀.hom default).asIdeal.IsPrime := (s₀.hom default).isPrime
  exact Ideal.eq_bot_of_prime _

-- Prime-spectrum separation example on `Spec ℤ`: the geometric points over `(0)` and `(2)`
-- have distinct underlying primes and admit no geometric-point morphisms in either direction.
example :
    ∃ s₀ s₂ : GeometricPoint (Spec (.of ℤ)),
      (s₀.hom default).asIdeal = ⊥ ∧
      (s₂.hom default).asIdeal = Ideal.span {(2 : ℤ)} ∧
      s₀.hom default ≠ s₂.hom default ∧
      IsEmpty (s₀ ⟶ s₂) ∧
      IsEmpty (s₂ ⟶ s₀) := by
  have h2 : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  let s₀ : GeometricPoint (Spec (.of ℤ)) := geometricPointOfPrimeAlgClosure (⊥ : Ideal ℤ)
  let s₂ : GeometricPoint (Spec (.of ℤ)) := geometricPointOfPrimeAlgClosure (Ideal.span {(2 : ℤ)})
  have hne : s₀.hom default ≠ s₂.hom default := by
    intro heq
    have hIdeal : (⊥ : Ideal ℤ) = Ideal.span {(2 : ℤ)} := by
      have h' := congrArg PrimeSpectrum.asIdeal heq
      dsimp only [s₀, s₂] at h'
      rw [geometricPointOfPrimeAlgClosure_hom_default_asIdeal,
        geometricPointOfPrimeAlgClosure_hom_default_asIdeal] at h'
      exact h'
    have hmem : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := hIdeal.symm ▸ Ideal.subset_span (Set.mem_singleton 2)
    exact (by decide : (2 : ℤ) ≠ 0) (Ideal.mem_bot.mp hmem)
  exact ⟨s₀, s₂,
    geometricPointOfPrimeAlgClosure_hom_default_asIdeal (⊥ : Ideal ℤ),
    geometricPointOfPrimeAlgClosure_hom_default_asIdeal (Ideal.span {(2 : ℤ)}),
    hne,
    isEmpty_geometricPoint_hom_of_ne_default hne,
    isEmpty_geometricPoint_hom_of_ne_default hne.symm⟩

-- Positive contraction example: composition with geometric points of `ℙ¹_ℚ` is surjective onto
-- `Spec ℚ`.
example :
    Function.Surjective
      (fun s : GeometricPoint (projectiveLine ℚ) ↦
        (s.hom ≫ (projectiveLine ℚ ↘ Spec (.of ℚ))) default) :=
  geometricPoint_comp_contraction_surj (projectiveLine ℚ ↘ Spec (.of ℚ))

-- Negative chart example over `ℚ`: the standard affine chart `𝔸¹_ℚ ↪ ℙ¹_ℚ` is not surjective
-- on underlying points of geometric points.
example :
    ¬ Function.Surjective
        (fun s : GeometricPoint (Spec (.of (Polynomial ℚ))) ↦
          (s.hom ≫ projectiveLine.polynomialChartι ℚ 0) default) :=
  not_geometricPoint_comp_surj_chart ℚ

end Examples

end PaperLib.RingTheory.PrimeSpectrum
