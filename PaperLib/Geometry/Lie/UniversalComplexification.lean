/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Geometry.Lie.Category
public import TauCeti.Geometry.Lie.RestrictScalars

/-!
# Complex Lie Groups and Hochschild Universal Complexification

This module develops the category of finite-dimensional complex Lie groups, its canonical
forgetful functor to real Lie groups (`TauCeti.LieGroupCat`), and Hochschild's universal
complexification of a real Lie group under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `ComplexLieGroupCat`: bundled finite-dimensional complex Lie groups modelled on `𝓘(ℂ, model)`
  with holomorphic group morphisms (`ComplexLieGroupCat.Hom`).
* `ComplexLieGroupCat.forgetToReal`: the faithful forgetful functor
  `ComplexLieGroupCat ⥤ TauCeti.LieGroupCat` restricting scalars from `ℂ` to `ℝ`.
* `LieGroup.IsUniversalComplexification`: Hochschild's universal property characterizing a
  complex Lie group $G_{\mathbb{C}}$ and real Lie group morphism $\eta : G \to G_{\mathbb{C}}$ via
  existence and uniqueness of holomorphic extensions $\Phi_{\mathbb{C}} : G_{\mathbb{C}} \to H$ for
  every complex Lie group $H$ and real Lie group morphism $\Phi : G \to H$.
* `LieGroup.IsUniversalComplexification.lift`, `LieGroup.IsUniversalComplexification.mapHom`:
  universal holomorphic extension and functorial action on real Lie group morphisms.
* `LieGroup.ComplexConjugationInvolution`, `LieGroup.ComplexConjugationInvolution.fixedSubgroup`:
  real-form conjugation involutions fixing $\eta(G)$ and their fixed-point subgroups.

## Main results

* `ComplexLieGroupCat.instFaithfulForgetToReal`: faithfulness of scalar restriction `forgetToReal`.
* `LieGroup.IsUniversalComplexification.canonicalIso`,
  `LieGroup.IsUniversalComplexification.canonicalIso_hom_unique`: uniqueness of the universal
  complexification up to unique holomorphic isomorphism.
* `LieGroup.IsUniversalComplexification.mapHom_id`,
  `LieGroup.IsUniversalComplexification.mapHom_comp`: functoriality on morphisms.
* `LieGroup.isUniversalComplexification_unit`: universal complexification of the trivial group.
* `LieGroup.ComplexConjugationInvolution.range_eta_le_fixedSubgroup`: inclusion of $\eta(G)$ in
  the fixed-point subgroup of any conjugation involution.

## References

* G. Hochschild, *Complexification of real analytic groups*, Trans. Amer. Math. Soc. (1966).
* J. Hilgert and K.-H. Neeb, *Structure and Geometry of Lie Groups*, Springer Monographs in
  Mathematics, Springer, New York, 2012, doi:10.1007/978-0-387-84794-8.
-/

public section

noncomputable section

open CategoryTheory Topology
open scoped ContDiff Manifold

universe u v

/-- Bundled finite-dimensional complex Lie groups modelled on a boundaryless complex vector space
`𝓘(ℂ, model)`, equipped with compatible real scalar tower instances for restriction to real Lie
groups. -/
structure ComplexLieGroupCat where
  /-- Underlying group type. -/
  carrier : Type u
  /-- Finite-dimensional complex model vector space. -/
  model : Type v
  [normedAddCommGroup : NormedAddCommGroup model]
  [normedSpaceReal : NormedSpace ℝ model]
  [normedSpaceComplex : NormedSpace ℂ model]
  [isScalarTower : IsScalarTower ℝ ℂ model]
  [finiteDimensionalComplex : FiniteDimensional ℂ model]
  [topologicalSpace : TopologicalSpace carrier]
  [chartedSpace : ChartedSpace model carrier]
  [group : Group carrier]
  [lieGroup : LieGroup 𝓘(ℂ, model) ∞ carrier]

attribute [instance] ComplexLieGroupCat.normedAddCommGroup ComplexLieGroupCat.normedSpaceReal
  ComplexLieGroupCat.normedSpaceComplex ComplexLieGroupCat.isScalarTower
  ComplexLieGroupCat.finiteDimensionalComplex ComplexLieGroupCat.topologicalSpace
  ComplexLieGroupCat.chartedSpace ComplexLieGroupCat.group ComplexLieGroupCat.lieGroup

instance : CoeSort (ComplexLieGroupCat.{u, v}) (Type u) := ⟨ComplexLieGroupCat.carrier⟩

namespace ComplexLieGroupCat

instance instFiniteDimensionalRealModel (H : ComplexLieGroupCat.{u, v}) :
    FiniteDimensional ℝ H.model :=
  FiniteDimensional.trans ℝ ℂ H.model

instance instT2Space (H : ComplexLieGroupCat.{u, v}) : T2Space H :=
  (𝓘(ℂ, H.model)).t2Space_of_lieGroup ∞

/-- Bundle a finite-dimensional complex Lie group modelled on `𝓘(ℂ, E)`. -/
abbrev of (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
    (H : Type u) [TopologicalSpace H] [ChartedSpace E H] [Group H] [LieGroup 𝓘(ℂ, E) ∞ H] :
    ComplexLieGroupCat.{u, v} where
  carrier := H
  model := E

/-- Holomorphic group homomorphism between bundled complex Lie groups. -/
@[ext]
structure Hom (H K : ComplexLieGroupCat.{u, v}) where
  /-- Underlying holomorphic group homomorphism. -/
  hom' : ContMDiffMonoidMorphism 𝓘(ℂ, H.model) 𝓘(ℂ, K.model) ∞ H K

instance : Category (ComplexLieGroupCat.{u, v}) where
  Hom H K := Hom H K
  id _ := ⟨ContMDiffMonoidMorphism.id⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩
  id_comp f := Hom.ext (ContMDiffMonoidMorphism.comp_id f.hom')
  comp_id f := Hom.ext (ContMDiffMonoidMorphism.id_comp f.hom')
  assoc f g h := Hom.ext (ContMDiffMonoidMorphism.comp_assoc h.hom' g.hom' f.hom').symm

/-- Construct an isomorphism in `ComplexLieGroupCat` from mutually inverse holomorphic group
morphisms. -/
@[expose]
def isoMk {H K : ComplexLieGroupCat.{u, v}}
    (f : ContMDiffMonoidMorphism 𝓘(ℂ, H.model) 𝓘(ℂ, K.model) ∞ H K)
    (g : ContMDiffMonoidMorphism 𝓘(ℂ, K.model) 𝓘(ℂ, H.model) ∞ K H)
    (hgf : Function.LeftInverse g f) (hfg : Function.RightInverse g f) :
    H ≅ K where
  hom := ⟨f⟩
  inv := ⟨g⟩
  hom_inv_id := by
    apply Hom.ext
    apply DFunLike.ext
    intro x
    change (g.comp f) x = (ContMDiffMonoidMorphism.id (I := 𝓘(ℂ, H.model)) (n := ∞) (G := H)) x
    simpa only [ContMDiffMonoidMorphism.coe_comp, Function.comp_apply,
      ContMDiffMonoidMorphism.coe_id, id_eq] using hgf x
  inv_hom_id := by
    apply Hom.ext
    apply DFunLike.ext
    intro y
    change (f.comp g) y = (ContMDiffMonoidMorphism.id (I := 𝓘(ℂ, K.model)) (n := ∞) (G := K)) y
    simpa only [ContMDiffMonoidMorphism.coe_comp, Function.comp_apply,
      ContMDiffMonoidMorphism.coe_id, id_eq] using hfg y

/-- Underlying real Lie group of a complex Lie group obtained by restricting scalars from `ℂ` to
`ℝ`. -/
abbrev toRealObj (H : ComplexLieGroupCat.{u, v}) : TauCeti.LieGroupCat.{u, v, v} where
  carrier := H.carrier
  model := H.model
  chartDomain := H.model
  modelWithCorners := 𝓘(ℝ, H.model)
  lieGroup := LieGroup.restrictScalars_self ℝ (𝕜 := ℂ) (E := H.model) (M := H.carrier) (n := ∞)

/-- Underlying smooth real Lie group morphism of a holomorphic Lie group morphism. -/
@[expose]
def toRealHom {H K : ComplexLieGroupCat.{u, v}} (f : H ⟶ K) :
    H.toRealObj ⟶ K.toRealObj :=
  TauCeti.LieGroupCat.ofHom
    { toMonoidHom := f.hom'.toMonoidHom
      contMDiff_toFun := by
        have h := f.hom'.contMDiff_toFun.restrictScalars ℝ
        simpa only [modelWithCornersSelf_restrictScalars] using h }

/-- Applying the underlying real morphism `toRealHom f` agrees pointwise with `f.hom'`. -/
@[simp]
theorem toRealHom_hom_apply {H K : ComplexLieGroupCat.{u, v}} (f : H ⟶ K) (x : H) :
    (toRealHom f).hom x = f.hom' x := by
  rw [toRealHom, TauCeti.LieGroupCat.hom_ofHom]
  rfl

/-- `toRealHom` preserves the identity morphism. -/
@[simp]
theorem toRealHom_id (H : ComplexLieGroupCat.{u, v}) :
    toRealHom (𝟙 H) = 𝟙 H.toRealObj := by
  apply TauCeti.LieGroupCat.hom_ext
  apply DFunLike.ext
  intro x
  rw [toRealHom_hom_apply, TauCeti.LieGroupCat.hom_id, ContMDiffMonoidMorphism.coe_id, id_eq]
  change (ContMDiffMonoidMorphism.id (I := 𝓘(ℂ, H.model)) (n := ∞) (G := H)) x = x
  simp only [ContMDiffMonoidMorphism.coe_id, id_eq]

/-- `toRealHom` preserves composition of morphisms. -/
@[simp]
theorem toRealHom_comp {H K L : ComplexLieGroupCat.{u, v}} (f : H ⟶ K) (g : K ⟶ L) :
    toRealHom (f ≫ g) = toRealHom f ≫ toRealHom g := by
  apply TauCeti.LieGroupCat.hom_ext
  apply DFunLike.ext
  intro x
  rw [toRealHom_hom_apply, TauCeti.LieGroupCat.hom_comp, ContMDiffMonoidMorphism.coe_comp,
    Function.comp_apply, toRealHom_hom_apply, toRealHom_hom_apply]
  change (g.hom'.comp f.hom') x = g.hom' (f.hom' x)
  simp only [ContMDiffMonoidMorphism.coe_comp, Function.comp_apply]

/-- Forgetful functor from complex Lie groups to real Lie groups. -/
@[expose]
def forgetToReal : ComplexLieGroupCat.{u, v} ⥤ TauCeti.LieGroupCat.{u, v, v} where
  obj := toRealObj
  map := toRealHom
  map_id := toRealHom_id
  map_comp := toRealHom_comp

/-- `forgetToReal` is faithful: two holomorphic morphisms agreeing as maps on the underlying group
coincide. -/
instance instFaithfulForgetToReal : forgetToReal.{u, v}.Faithful where
  map_injective {H K} f g h := by
    apply Hom.ext
    apply DFunLike.ext
    intro x
    have hx : (toRealHom f).hom x = (toRealHom g).hom x :=
      congrArg (fun φ : H.toRealObj ⟶ K.toRealObj ↦ φ.hom x) h
    rw [toRealHom_hom_apply, toRealHom_hom_apply] at hx
    exact hx

instance instLieGroupComplexPUnit : LieGroup 𝓘(ℂ, PUnit.{1}) ∞ PUnit.{1} where
  contMDiff_mul := contMDiff_const
  contMDiff_inv := contMDiff_const

/-- Trivial 0-dimensional complex Lie group `PUnit`. -/
abbrev unitObj : ComplexLieGroupCat.{0, 0} :=
  ComplexLieGroupCat.of PUnit PUnit

end ComplexLieGroupCat

namespace LieGroup

/-! ### Hochschild universal complexification of a real Lie group -/

/-- A pair $(G_{\mathbb{C}}, \eta)$ of a complex Lie group $G_{\mathbb{C}}$ and a smooth group
morphism $\eta : G \to G_{\mathbb{C}}$ is a **universal complexification** of a real Lie group $G$
if every real Lie group morphism $\Phi : G \to H$ into a complex Lie group $H$ extends uniquely to
a holomorphic group morphism $\Phi_{\mathbb{C}} : G_{\mathbb{C}} \to H$ satisfying
$\Phi_{\mathbb{C}} \circ \eta = \Phi$. -/
@[expose]
def IsUniversalComplexification (G : TauCeti.LieGroupCat.{u, v, v})
    (Gℂ : ComplexLieGroupCat.{u, v})
    (η : G ⟶ ComplexLieGroupCat.forgetToReal.obj Gℂ) : Prop :=
  ∀ (H : ComplexLieGroupCat.{u, v}) (Φ : G ⟶ ComplexLieGroupCat.forgetToReal.obj H),
    ∃! Φℂ : Gℂ ⟶ H, η ≫ ComplexLieGroupCat.forgetToReal.map Φℂ = Φ

/-- Definitional unfolding of `LieGroup.IsUniversalComplexification`. -/
theorem isUniversalComplexification_def (G : TauCeti.LieGroupCat.{u, v, v})
    (Gℂ : ComplexLieGroupCat.{u, v})
    (η : G ⟶ ComplexLieGroupCat.forgetToReal.obj Gℂ) :
    IsUniversalComplexification G Gℂ η =
      ∀ (H : ComplexLieGroupCat.{u, v}) (Φ : G ⟶ ComplexLieGroupCat.forgetToReal.obj H),
        ∃! Φℂ : Gℂ ⟶ H, η ≫ ComplexLieGroupCat.forgetToReal.map Φℂ = Φ :=
  rfl

namespace IsUniversalComplexification

variable {G : TauCeti.LieGroupCat.{u, v, v}} {Gℂ : ComplexLieGroupCat.{u, v}}
  {η : G ⟶ ComplexLieGroupCat.forgetToReal.obj Gℂ}

/-- The unique holomorphic extension $\Phi_{\mathbb{C}} : G_{\mathbb{C}} \to H$ of a real Lie group
morphism $\Phi : G \to H$. -/
@[expose]
def lift (hU : IsUniversalComplexification G Gℂ η) {H : ComplexLieGroupCat.{u, v}}
    (Φ : G ⟶ ComplexLieGroupCat.forgetToReal.obj H) : Gℂ ⟶ H :=
  (hU H Φ).choose

/-- Commutativity of the universal complexification lift `hU.lift Φ` with $\eta$. -/
@[simp]
theorem lift_comm (hU : IsUniversalComplexification G Gℂ η) {H : ComplexLieGroupCat.{u, v}}
    (Φ : G ⟶ ComplexLieGroupCat.forgetToReal.obj H) :
    η ≫ ComplexLieGroupCat.forgetToReal.map (hU.lift Φ) = Φ :=
  (hU H Φ).choose_spec.1

/-- Uniqueness of any holomorphic morphism factoring $\Phi$ through $\eta$. -/
theorem lift_unique (hU : IsUniversalComplexification G Gℂ η) {H : ComplexLieGroupCat.{u, v}}
    {Φ : G ⟶ ComplexLieGroupCat.forgetToReal.obj H} {Ψ : Gℂ ⟶ H}
    (hΨ : η ≫ ComplexLieGroupCat.forgetToReal.map Ψ = Φ) :
    Ψ = hU.lift Φ :=
  (hU H Φ).choose_spec.2 Ψ hΨ

/-- Epimorphic uniqueness along $\eta$: two holomorphic group morphisms $G_{\mathbb{C}} \to H$
agreeing after pre-composition with $\eta$ are equal. -/
theorem hom_ext (hU : IsUniversalComplexification G Gℂ η) {H : ComplexLieGroupCat.{u, v}}
    {f g : Gℂ ⟶ H}
    (hfg : η ≫ ComplexLieGroupCat.forgetToReal.map f =
      η ≫ ComplexLieGroupCat.forgetToReal.map g) :
    f = g :=
  (hU.lift_unique hfg).trans (hU.lift_unique rfl).symm

/-- Lifting $\eta$ itself yields the identity morphism on $G_{\mathbb{C}}$. -/
@[simp]
theorem lift_eta (hU : IsUniversalComplexification G Gℂ η) :
    hU.lift η = 𝟙 Gℂ :=
  (hU.lift_unique (by simp only [CategoryTheory.Functor.map_id, Category.comp_id])).symm

/-- **Uniqueness up to unique isomorphism**: any two universal complexifications $(G_1, \eta_1)$ and
$(G_2, \eta_2)$ of $G$ are canonically isomorphic via a unique holomorphic isomorphism commuting
with $\eta_1$ and $\eta_2$. -/
@[expose]
def canonicalIso {G₁ G₂ : ComplexLieGroupCat.{u, v}}
    {η₁ : G ⟶ ComplexLieGroupCat.forgetToReal.obj G₁}
    {η₂ : G ⟶ ComplexLieGroupCat.forgetToReal.obj G₂}
    (h₁ : IsUniversalComplexification G G₁ η₁)
    (h₂ : IsUniversalComplexification G G₂ η₂) :
    G₁ ≅ G₂ where
  hom := h₁.lift η₂
  inv := h₂.lift η₁
  hom_inv_id := by
    apply h₁.hom_ext
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, ← Category.assoc,
      h₁.lift_comm, h₂.lift_comm, Category.comp_id]
  inv_hom_id := by
    apply h₂.hom_ext
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, ← Category.assoc,
      h₂.lift_comm, h₁.lift_comm, Category.comp_id]

/-- The canonical isomorphism `(h₁.canonicalIso h₂).hom` intertwines $\eta_1$ and $\eta_2$. -/
@[simp]
theorem canonicalIso_hom_comm {G₁ G₂ : ComplexLieGroupCat.{u, v}}
    {η₁ : G ⟶ ComplexLieGroupCat.forgetToReal.obj G₁}
    {η₂ : G ⟶ ComplexLieGroupCat.forgetToReal.obj G₂}
    (h₁ : IsUniversalComplexification G G₁ η₁)
    (h₂ : IsUniversalComplexification G G₂ η₂) :
    η₁ ≫ ComplexLieGroupCat.forgetToReal.map (h₁.canonicalIso h₂).hom = η₂ :=
  h₁.lift_comm η₂

/-- Uniqueness of the holomorphic isomorphism intertwining $\eta_1$ and $\eta_2$. -/
theorem canonicalIso_hom_unique {G₁ G₂ : ComplexLieGroupCat.{u, v}}
    {η₁ : G ⟶ ComplexLieGroupCat.forgetToReal.obj G₁}
    {η₂ : G ⟶ ComplexLieGroupCat.forgetToReal.obj G₂}
    (h₁ : IsUniversalComplexification G G₁ η₁)
    (h₂ : IsUniversalComplexification G G₂ η₂)
    {f : G₁ ⟶ G₂} (hf : η₁ ≫ ComplexLieGroupCat.forgetToReal.map f = η₂) :
    f = (h₁.canonicalIso h₂).hom :=
  h₁.lift_unique hf

/-- **Functoriality of universal complexification on morphisms**: a real Lie group morphism
$\Phi : G \to H$ induces a unique holomorphic Lie group morphism
$\Phi_{\mathbb{C}} : G_{\mathbb{C}} \to H_{\mathbb{C}}$ satisfying
$\eta_G \gg \Phi_{\mathbb{C}} = \Phi \gg \eta_H$. -/
@[expose]
def mapHom {H : TauCeti.LieGroupCat.{u, v, v}} {Hℂ : ComplexLieGroupCat.{u, v}}
    {ηH : H ⟶ ComplexLieGroupCat.forgetToReal.obj Hℂ}
    (hG : IsUniversalComplexification G Gℂ η)
    (_hH : IsUniversalComplexification H Hℂ ηH)
    (Φ : G ⟶ H) : Gℂ ⟶ Hℂ :=
  hG.lift (Φ ≫ ηH)

/-- Naturality square $\eta_G \gg \Phi_{\mathbb{C}} = \Phi \gg \eta_H$ for `mapHom`. -/
@[simp]
theorem mapHom_comm {H : TauCeti.LieGroupCat.{u, v, v}} {Hℂ : ComplexLieGroupCat.{u, v}}
    {ηH : H ⟶ ComplexLieGroupCat.forgetToReal.obj Hℂ}
    (hG : IsUniversalComplexification G Gℂ η)
    (hH : IsUniversalComplexification H Hℂ ηH)
    (Φ : G ⟶ H) :
    η ≫ ComplexLieGroupCat.forgetToReal.map (hG.mapHom hH Φ) = Φ ≫ ηH :=
  hG.lift_comm (Φ ≫ ηH)

/-- `mapHom` sends the identity morphism to the identity morphism. -/
@[simp]
theorem mapHom_id (hG : IsUniversalComplexification G Gℂ η) :
    hG.mapHom hG (𝟙 G) = 𝟙 Gℂ := by
  simp only [mapHom, Category.id_comp, lift_eta]

/-- `mapHom` preserves composition of real Lie group morphisms. -/
theorem mapHom_comp {H K : TauCeti.LieGroupCat.{u, v, v}}
    {Hℂ Kℂ : ComplexLieGroupCat.{u, v}}
    {ηH : H ⟶ ComplexLieGroupCat.forgetToReal.obj Hℂ}
    {ηK : K ⟶ ComplexLieGroupCat.forgetToReal.obj Kℂ}
    (hG : IsUniversalComplexification G Gℂ η)
    (hH : IsUniversalComplexification H Hℂ ηH)
    (hK : IsUniversalComplexification K Kℂ ηK)
    (Φ : G ⟶ H) (Ψ : H ⟶ K) :
    hG.mapHom hK (Φ ≫ Ψ) = hG.mapHom hH Φ ≫ hH.mapHom hK Ψ := by
  symm
  apply hG.lift_unique
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hG.mapHom_comm, Category.assoc,
    hH.mapHom_comm, Category.assoc]

end IsUniversalComplexification

/-- The trivial 0-dimensional Lie group `PUnit` has `ComplexLieGroupCat.unitObj` as its universal
complexification. -/
theorem isUniversalComplexification_unit :
    IsUniversalComplexification (ComplexLieGroupCat.forgetToReal.obj ComplexLieGroupCat.unitObj)
      ComplexLieGroupCat.unitObj (𝟙 _) := by
  intro H Φ
  let trivHom : ComplexLieGroupCat.unitObj ⟶ H :=
    ⟨{ toMonoidHom := 1
       contMDiff_toFun := contMDiff_const }⟩
  refine ⟨trivHom, ?_, ?_⟩
  · dsimp only
    rw [Category.id_comp]
    apply TauCeti.LieGroupCat.hom_ext
    apply DFunLike.ext
    intro x
    have hx : x = 1 := PUnit.ext x 1
    subst hx
    change (ComplexLieGroupCat.toRealHom trivHom).hom 1 = Φ.hom 1
    rw [ComplexLieGroupCat.toRealHom_hom_apply]
    exact (map_one Φ.hom).symm
  · intro Ψ _
    apply ComplexLieGroupCat.Hom.ext
    apply DFunLike.ext
    intro x
    have hx : x = 1 := PUnit.ext x 1
    subst hx
    exact map_one Ψ.hom'

/-- Real-form conjugation involution $\sigma : G_{\mathbb{C}} \to G_{\mathbb{C}}$ on a complex
group equipped with a group morphism $\eta : G \to G_{\mathbb{C}}$: an involutive group
endomorphism fixing $\eta(G)$ pointwise. -/
structure ComplexConjugationInvolution (G Gℂ : Type*) [Group G] [Group Gℂ] (η : G →* Gℂ) where
  /-- Underlying involutive group endomorphism $\sigma : G_{\mathbb{C}} \to G_{\mathbb{C}}$. -/
  conj : Gℂ →* Gℂ
  conj_involutive : Function.Involutive conj
  conj_eta : ∀ g : G, conj (η g) = η g

namespace ComplexConjugationInvolution

variable {G Gℂ : Type*} [Group G] [Group Gℂ] {η : G →* Gℂ}

/-- Fixed-point subgroup $G_{\mathbb{C}}^\sigma = \{z \in G_{\mathbb{C}} \mid \sigma(z) = z\}$. -/
@[expose]
def fixedSubgroup (C : ComplexConjugationInvolution G Gℂ η) : Subgroup Gℂ :=
  MonoidHom.eqLocus C.conj (MonoidHom.id Gℂ)

/-- Membership in the fixed-point subgroup $G_{\mathbb{C}}^\sigma$. -/
@[simp]
theorem mem_fixedSubgroup_iff (C : ComplexConjugationInvolution G Gℂ η) {z : Gℂ} :
    z ∈ C.fixedSubgroup ↔ C.conj z = z :=
  Iff.rfl

/-- The image $\eta(G)$ is contained in the fixed-point subgroup $G_{\mathbb{C}}^\sigma$. -/
theorem range_eta_le_fixedSubgroup (C : ComplexConjugationInvolution G Gℂ η) :
    η.range ≤ C.fixedSubgroup := by
  rintro _ ⟨g, rfl⟩
  exact C.conj_eta g

end ComplexConjugationInvolution

end LieGroup
