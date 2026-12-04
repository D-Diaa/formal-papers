/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite

import Mathlib.RingTheory.Localization.Away.Basic

/-!
# $H$-Equivariant Small Étale Site, Equivariant Sheaves, and Exact Equivariant Kummer Sequence

Following A. Grothendieck (*Tohoku Math. J.* **9** (1957), Ch. V; SGA 4, Exposés III–IV) and
C. Soulé (*Invent. Math.* **55** (1979), 251–295, §I.3), this module constructs unconditionally
(ZERO uninstantiated hypotheses, ZERO `sorry`, ZERO `axiom`, ZERO `import all`):

1. **The $H$-Equivariant Small Étale Site (`EquivEtaleSite H X ρ`, `equivEtaleTopology H X ρ`)**:
   for any scheme `X` and discrete group action `ρ : H →* Aut X`, constructs the Grothendieck-action
   site whose objects are étale `X`-schemes `U ⟶ X` and whose morphisms `(h, φ) : U ⟶ V` satisfy
   `U.hom ≫ (ρ h).asIso.hom = φ ≫ V.hom`; equips it with the equivariant étale Grothendieck
   topology; proves the **Equivariant Sheaf Equivalence Theorem** (`isSheaf_equivEtaleTopology_iff`,
   `isSheaf_equivEtaleTopology_iff_cat`) characterizing equivariant sheaves as equivariant
   presheaves whose underlying presheaf on `X.Etale` is an étale sheaf; proves that the affine
   subsite `EquivAffineEtale H X ρ` is `u`-essentially small and `1`-hypercover dense, yielding full
   sheafification `HasSheafify (equivEtaleTopology H X ρ) A` and hence the Grothendieck abelian
   category `Sheaf (equivEtaleTopology H X ρ) AddCommGrpCat.{u}`; and shows that the
   action-forgetting functor `forgetActionFunctor H X ρ` is continuous and its sheaf restriction
   `equivSheafForget` reflects isomorphisms.
2. **Continuous Group-Restriction and Equivariant Scheme Base-Change Functors**:
   constructs explicit small-étale base change `etaleBaseChange f : Y.Etale ⥤ X.Etale` and proves
   it is continuous for every scheme morphism `f : X ⟶ Y` (`isContinuous_etaleBaseChange`); lifts
   group homomorphisms `φ : H₁ →* H₂` to continuous restriction functors `restrictActionFunctor φ`;
   lifts $H$-equivariant scheme morphisms to continuous functors `equivBaseChangeFunctor f hρ`;
   and specializes to the $\mathrm{GL}_N(R)$-equivariant projective-space projection
   `ℙ^{N-1}_R ⟶ Spec R` (`equivProjToSpecFunctor R N`).
3. **$H$-Equivariant Étale Sheaves $\mathbb{G}_{m, X}^H$, $\mu_{n, X}^H$, and Exact Kummer
   Sequence**:
   constructs `gmEquivEtaleSheaf H X ρ`, `muEquivEtaleSheaf H X ρ n`, modulus-divisibility
   transitions `equivEtaleMuReduce`, proves exactness of the $H$-equivariant Kummer short exact
   sequence `0 ⟶ μ_{n, X}^H ⟶ 𝔾_{m, X}^H ⟶ 𝔾_{m, X}^H ⟶ 0` whenever `IsUnit (n : Γ(X, ⊤))`
   (`shortExact_equivEtaleKummerSequence`), and constructs the $H$-equivariant Kummer connecting
   homomorphism `equivEtaleKummerDelta` together with its exact long exact sequence.
4. **Concrete Ground Witness (`R = ℤ[1/5]`, `N = 28`, `n = 25`)** (`ground_equivEtaleTopos`):
   certifies the continuous $\mathrm{GL}_{28}(\mathbb{Z}[1/5])$-equivariant site morphism
   `Spec ℤ[1/5] ← ℙ^{27}_{ℤ[1/5]}` and the short exact $\mathrm{GL}_{28}(\mathbb{Z}[1/5])$-
   equivariant Kummer sequence at modulus `25`.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleSite

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleTopos

universe u v w t

/-! ### 1. The $H$-Equivariant Small Étale Site and Equivariant Sheaf Equivalence -/

/-- Objects of the $H$-equivariant small étale site of `(X, ρ)` (`\label{def:sct-eet-site}`):
étale morphisms `U ⟶ X`. -/
@[ext]
structure EquivEtaleSite (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X) where
  /-- Underlying étale `X`-scheme. -/
  toEtale : X.Etale

/-- Construct a morphism in `X.Etale` from a morphism of underlying schemes over `X`
(`\label{def:sct-eet-site}`). -/
@[expose] def mkEtaleHom (X : Scheme.{u}) {U V : X.Etale} (f : U.left ⟶ V.left)
    (hw : f ≫ V.hom = U.hom) : U ⟶ V :=
  (Etale.forgetFullyFaithful X).preimage (Over.homMk f hw)

@[simp]
theorem mkEtaleHom_left (X : Scheme.{u}) {U V : X.Etale} (f : U.left ⟶ V.left)
    (hw : f ≫ V.hom = U.hom) : (mkEtaleHom X f hw).left = f := rfl

section EquivariantSite

variable (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X)

/-- Morphisms in `EquivEtaleSite H X ρ` (`\label{def:sct-eet-site}`):
pairs `(h, left)` with `h : H` and `left : U.toEtale.left ⟶ V.toEtale.left` intertwining the
structure morphisms via `U.hom ≫ (ρ h).asIso.hom = left ≫ V.hom`. -/
@[ext]
structure EquivEtaleHom (U V : EquivEtaleSite H X ρ) where
  /-- Group element twisting the base `X`. -/
  groupElem : H
  /-- Underlying morphism of schemes `U ⟶ V`. -/
  left : U.toEtale.left ⟶ V.toEtale.left
  /-- Intertwining equation `U.hom ≫ ρ(h) = left ≫ V.hom`. -/
  w : U.toEtale.hom ≫ (ρ groupElem).asIso.hom = left ≫ V.toEtale.hom := by cat_disch

instance instCategoryEquivEtaleSite : Category.{u} (EquivEtaleSite H X ρ) where
  Hom U V := EquivEtaleHom H X ρ U V
  id U :=
    { groupElem := 1
      left := 𝟙 U.toEtale.left
      w := by simp }
  comp f g :=
    { groupElem := g.groupElem * f.groupElem
      left := f.left ≫ g.left
      w := by
        rw [map_mul, Aut.mul_asIso, Iso.trans_hom, ← Category.assoc, f.w, Category.assoc, g.w,
          Category.assoc] }
  id_comp f := by
    ext
    · exact mul_one f.groupElem
    · exact Category.id_comp f.left
  comp_id f := by
    ext
    · exact one_mul f.groupElem
    · exact Category.comp_id f.left
  assoc f g k := by
    ext
    · exact (mul_assoc k.groupElem g.groupElem f.groupElem).symm
    · exact Category.assoc f.left g.left k.left

@[ext]
theorem EquivEtaleHom.hom_ext {U V : EquivEtaleSite H X ρ} {f g : U ⟶ V}
    (hg : f.groupElem = g.groupElem) (hl : f.left = g.left) : f = g :=
  EquivEtaleHom.ext hg hl

@[simp]
theorem EquivEtaleHom.id_groupElem (U : EquivEtaleSite H X ρ) :
    (𝟙 U : U ⟶ U).groupElem = 1 := rfl

@[simp]
theorem EquivEtaleHom.id_left (U : EquivEtaleSite H X ρ) :
    (𝟙 U : U ⟶ U).left = 𝟙 U.toEtale.left := rfl

@[simp]
theorem EquivEtaleHom.comp_groupElem {U V W : EquivEtaleSite H X ρ} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).groupElem = g.groupElem * f.groupElem := rfl

@[simp]
theorem EquivEtaleHom.comp_left {U V W : EquivEtaleSite H X ρ} (f : U ⟶ V) (g : V ⟶ W) :
    (f ≫ g).left = f.left ≫ g.left := rfl

/-- Every morphism in `EquivEtaleSite H X ρ` has an étale underlying scheme morphism
(`\label{lem:sct-eet-site}`). -/
instance etale_equivEtaleHom_left {U V : EquivEtaleSite H X ρ} (f : U ⟶ V) : Etale f.left := by
  have h1 : Etale U.toEtale.hom := U.toEtale.prop
  have h2 : Etale V.toEtale.hom := V.toEtale.prop
  have hcomp : Etale (f.left ≫ V.toEtale.hom) := by
    rw [← f.w]
    infer_instance
  exact Etale.of_comp f.left V.toEtale.hom

/-- Lift an étale `X`-morphism `ψ : U.toEtale ⟶ V.toEtale` to `U ⟶ V` with `groupElem = 1`
(`\label{def:sct-eet-site}`). -/
@[expose] def ofEtaleHom {U V : EquivEtaleSite H X ρ} (ψ : U.toEtale ⟶ V.toEtale) : U ⟶ V where
  groupElem := 1
  left := ψ.left
  w := by simp

@[simp]
theorem ofEtaleHom_groupElem {U V : EquivEtaleSite H X ρ} (ψ : U.toEtale ⟶ V.toEtale) :
    (ofEtaleHom H X ρ ψ).groupElem = 1 := rfl

@[simp]
theorem ofEtaleHom_left {U V : EquivEtaleSite H X ρ} (ψ : U.toEtale ⟶ V.toEtale) :
    (ofEtaleHom H X ρ ψ).left = ψ.left := rfl

/-- Canonical inclusion functor `X.Etale ⥤ EquivEtaleSite H X ρ` sending `U ↦ ⟨U⟩` and
`φ ↦ (1, φ)` (`\label{def:sct-eet-site}`). -/
@[expose] def forgetActionFunctor : X.Etale ⥤ EquivEtaleSite H X ρ where
  obj U := ⟨U⟩
  map f := ofEtaleHom H X ρ (U := ⟨_⟩) (V := ⟨_⟩) f
  map_id _ := EquivEtaleHom.hom_ext H X ρ rfl rfl
  map_comp _ _ := EquivEtaleHom.hom_ext H X ρ (mul_one 1).symm rfl

@[simp]
theorem forgetActionFunctor_obj_toEtale (U : X.Etale) :
    ((forgetActionFunctor H X ρ).obj U).toEtale = U := rfl

@[simp]
theorem forgetActionFunctor_map_groupElem {U V : X.Etale} (f : U ⟶ V) :
    ((forgetActionFunctor H X ρ).map f).groupElem = 1 := rfl

@[simp]
theorem forgetActionFunctor_map_left {U V : X.Etale} (f : U ⟶ V) :
    ((forgetActionFunctor H X ρ).map f).left = f.left := rfl

instance faithful_forgetActionFunctor : (forgetActionFunctor H X ρ).Faithful where
  map_injective {U V} f g h := by
    apply (Etale.forget X).map_injective
    apply Over.OverMorphism.ext
    exact congrArg EquivEtaleHom.left h

/-- Pullback of a sieve on `U : EquivEtaleSite H X ρ` to a sieve on `U.toEtale : X.Etale`
(`\label{def:sct-eet-topology}`). -/
@[expose]
def sieveToEtale {U : EquivEtaleSite H X ρ} (S : Sieve U) : Sieve U.toEtale where
  arrows V ψ := S (ofEtaleHom H X ρ (U := ⟨V⟩) (V := U) ψ)
  downward_closed := fun {V W} {ψ} hψ g ↦ by
    have hcomp : ofEtaleHom H X ρ (U := ⟨W⟩) (V := U) (g ≫ ψ) =
        ofEtaleHom H X ρ (U := ⟨W⟩) (V := ⟨V⟩) g ≫
          ofEtaleHom H X ρ (U := ⟨V⟩) (V := U) ψ :=
      EquivEtaleHom.hom_ext H X ρ (mul_one 1).symm rfl
    rw [hcomp]
    exact S.downward_closed hψ _

/-- **The $H$-Equivariant Small Étale Grothendieck Topology** (`\label{def:sct-eet-topology}`):
a sieve `S` on `U : EquivEtaleSite H X ρ` is covering if and only if `sieveToEtale H X ρ S` is
covering in `smallEtaleTopology X`. -/
@[expose]
def equivEtaleTopology : GrothendieckTopology (EquivEtaleSite H X ρ) where
  sieves U := {S | sieveToEtale H X ρ S ∈ smallEtaleTopology X U.toEtale}
  top_mem' U := by
    change sieveToEtale H X ρ (⊤ : Sieve U) ∈ smallEtaleTopology X U.toEtale
    have htop : sieveToEtale H X ρ (⊤ : Sieve U) = ⊤ := by
      ext V ψ
      simp [sieveToEtale]
    rw [htop]
    exact (smallEtaleTopology X).top_mem U.toEtale
  pullback_stable' U V S f hS := by
    have hS' : sieveToEtale H X ρ S ∈ smallEtaleTopology X U.toEtale := hS
    change sieveToEtale H X ρ (S.pullback f) ∈ smallEtaleTopology X V.toEtale
    rw [mem_smallEtaleTopology_iff] at hS' ⊢
    intro v
    obtain ⟨W, ψ, w, hψ, hw⟩ := hS' (f.left v)
    have : Etale ψ.left := inferInstance
    have : Etale (pullback.fst f.left ψ.left) := inferInstance
    have : Etale V.toEtale.hom := V.toEtale.prop
    let P : X.Etale := Etale.mk (pullback.fst f.left ψ.left ≫ V.toEtale.hom)
    let p₁ : P ⟶ V.toEtale := mkEtaleHom X (pullback.fst f.left ψ.left) rfl
    let p₂ : (⟨P⟩ : EquivEtaleSite H X ρ) ⟶ ⟨W⟩ :=
      { groupElem := f.groupElem
        left := pullback.snd f.left ψ.left
        w := by
          have hψw : ψ.left ≫ U.toEtale.hom = W.hom := MorphismProperty.Over.w ψ
          change (pullback.fst f.left ψ.left ≫ V.toEtale.hom) ≫ (ρ f.groupElem).asIso.hom =
            pullback.snd f.left ψ.left ≫ W.hom
          rw [Category.assoc, f.w, ← Category.assoc, pullback.condition, Category.assoc, hψw] }
    have hcomm : ofEtaleHom H X ρ (U := ⟨P⟩) (V := V) p₁ ≫ f =
        p₂ ≫ ofEtaleHom H X ρ (U := ⟨W⟩) (V := U) ψ := by
      ext
      · change f.groupElem * 1 = 1 * f.groupElem
        rw [mul_one, one_mul]
      · exact pullback.condition
    obtain ⟨p, hp₁, _⟩ := Scheme.Pullback.exists_preimage_pullback v w hw.symm
    refine ⟨P, p₁, p, ?_, hp₁⟩
    change S (ofEtaleHom H X ρ (U := ⟨P⟩) (V := V) p₁ ≫ f)
    rw [hcomm]
    exact S.downward_closed hψ p₂
  transitive' U S hS R hR := by
    have hS' : sieveToEtale H X ρ S ∈ smallEtaleTopology X U.toEtale := hS
    change sieveToEtale H X ρ R ∈ smallEtaleTopology X U.toEtale
    rw [mem_smallEtaleTopology_iff] at hS' ⊢
    intro u
    obtain ⟨V, ψ, v, hψ, hv⟩ := hS' u
    have hRV : sieveToEtale H X ρ
        (R.pullback (ofEtaleHom H X ρ (U := ⟨V⟩) (V := U) ψ)) ∈ smallEtaleTopology X V :=
      hR hψ
    rw [mem_smallEtaleTopology_iff] at hRV
    obtain ⟨W, θ, w, hθ, hw⟩ := hRV v
    refine ⟨W, θ ≫ ψ, w, ?_, ?_⟩
    · change R (ofEtaleHom H X ρ (U := ⟨W⟩) (V := U) (θ ≫ ψ))
      have hcomp : ofEtaleHom H X ρ (U := ⟨W⟩) (V := U) (θ ≫ ψ) =
          ofEtaleHom H X ρ (U := ⟨W⟩) (V := ⟨V⟩) θ ≫
            ofEtaleHom H X ρ (U := ⟨V⟩) (V := U) ψ :=
        EquivEtaleHom.hom_ext H X ρ (mul_one 1).symm rfl
      rw [hcomp]
      exact hθ
    · change (θ.left ≫ ψ.left) w = u
      rw [Scheme.Hom.comp_apply, hw, hv]

/-- Membership characterization of `equivEtaleTopology H X ρ` (`\label{lem:sct-eet-topology}`). -/
theorem mem_equivEtaleTopology_iff {U : EquivEtaleSite H X ρ} (S : Sieve U) :
    S ∈ equivEtaleTopology H X ρ U ↔
      ∀ u : U.toEtale.left,
        ∃ (V : X.Etale) (ψ : V ⟶ U.toEtale) (v : V.left),
          S (ofEtaleHom H X ρ (U := ⟨V⟩) (V := U) ψ) ∧ ψ.left v = u := by
  change sieveToEtale H X ρ S ∈ smallEtaleTopology X U.toEtale ↔ _
  rw [mem_smallEtaleTopology_iff]
  rfl

/-- **Equivariant Sheaf Equivalence Theorem (Type-Valued)** (`\label{thm:sct-eet-sheaf-iff}`):
a presheaf `P : (EquivEtaleSite H X ρ)ᵒᵖ ⥤ Type t` is a sheaf for `equivEtaleTopology H X ρ` if
and only if its restriction `(forgetActionFunctor H X ρ).op ⋙ P` is a sheaf for
`smallEtaleTopology X`. -/
theorem isSheaf_equivEtaleTopology_iff (P : (EquivEtaleSite H X ρ)ᵒᵖ ⥤ Type t) :
    Presieve.IsSheaf (equivEtaleTopology H X ρ) P ↔
      Presieve.IsSheaf (smallEtaleTopology X) ((forgetActionFunctor H X ρ).op ⋙ P) := by
  constructor
  · intro hP U S hS x hx
    let T : Sieve ((forgetActionFunctor H X ρ).obj U) :=
      Sieve.functorPushforward (forgetActionFunctor H X ρ) S
    have hT : T ∈ equivEtaleTopology H X ρ ((forgetActionFunctor H X ρ).obj U) := by
      rw [mem_equivEtaleTopology_iff]
      rw [mem_smallEtaleTopology_iff] at hS
      intro u
      obtain ⟨V, ψ, v, hψ, hv⟩ := hS u
      exact ⟨V, ψ, v, Sieve.image_mem_functorPushforward _ _ hψ, hv⟩
    have hfac : ∀ {V : EquivEtaleSite H X ρ} (f : V ⟶ (forgetActionFunctor H X ρ).obj U),
        T f → ∃ (W : X.Etale) (ψ : W ⟶ U) (_ : S ψ)
          (α : V ⟶ (forgetActionFunctor H X ρ).obj W),
          α ≫ (forgetActionFunctor H X ρ).map ψ = f := by
      rintro V f ⟨W, ψ, α, hψ, hcomp⟩
      exact ⟨W, ψ, hψ, α, hcomp.symm⟩
    have hwell : ∀ {V : EquivEtaleSite H X ρ}
        {W₁ W₂ : X.Etale} (ψ₁ : W₁ ⟶ U) (hψ₁ : S ψ₁) (ψ₂ : W₂ ⟶ U) (hψ₂ : S ψ₂)
        (α₁ : V ⟶ (forgetActionFunctor H X ρ).obj W₁)
        (α₂ : V ⟶ (forgetActionFunctor H X ρ).obj W₂),
        α₁ ≫ (forgetActionFunctor H X ρ).map ψ₁ = α₂ ≫ (forgetActionFunctor H X ρ).map ψ₂ →
        P.map α₁.op (x ψ₁ hψ₁) = P.map α₂.op (x ψ₂ hψ₂) := by
      intro V W₁ W₂ ψ₁ hψ₁ ψ₂ hψ₂ α₁ α₂ heq
      have hg : α₁.groupElem = α₂.groupElem := by
        have h := congrArg EquivEtaleHom.groupElem heq
        simpa using h
      have hleft : α₁.left ≫ ψ₁.left = α₂.left ≫ ψ₂.left := congrArg EquivEtaleHom.left heq
      have : Etale ψ₁.left := inferInstance
      have : Etale ψ₂.left := inferInstance
      have : Etale (pullback.fst ψ₁.left ψ₂.left) := inferInstance
      have : Etale W₁.hom := W₁.prop
      let Z : X.Etale := Etale.mk (pullback.fst ψ₁.left ψ₂.left ≫ W₁.hom)
      let p₁ : Z ⟶ W₁ := mkEtaleHom X (pullback.fst ψ₁.left ψ₂.left) rfl
      let p₂ : Z ⟶ W₂ := mkEtaleHom X (pullback.snd ψ₁.left ψ₂.left) (by
        change pullback.snd ψ₁.left ψ₂.left ≫ W₂.hom = pullback.fst ψ₁.left ψ₂.left ≫ W₁.hom
        rw [← MorphismProperty.Over.w ψ₁, ← MorphismProperty.Over.w ψ₂, ← Category.assoc,
          ← Category.assoc, pullback.condition])
      let u : V ⟶ (forgetActionFunctor H X ρ).obj Z :=
        { groupElem := α₁.groupElem
          left := pullback.lift α₁.left α₂.left hleft
          w := by
            change V.toEtale.hom ≫ (ρ α₁.groupElem).asIso.hom =
              pullback.lift α₁.left α₂.left hleft ≫ (pullback.fst ψ₁.left ψ₂.left ≫ W₁.hom)
            calc V.toEtale.hom ≫ (ρ α₁.groupElem).asIso.hom
                = α₁.left ≫ W₁.hom := α₁.w
              _ = (pullback.lift α₁.left α₂.left hleft ≫ pullback.fst ψ₁.left ψ₂.left) ≫
                    W₁.hom := congrArg (· ≫ W₁.hom) (pullback.lift_fst α₁.left α₂.left hleft).symm
              _ = pullback.lift α₁.left α₂.left hleft ≫
                    (pullback.fst ψ₁.left ψ₂.left ≫ W₁.hom) := Category.assoc _ _ _ }
      have hu₁ : u ≫ (forgetActionFunctor H X ρ).map p₁ = α₁ := by
        ext
        · change 1 * α₁.groupElem = α₁.groupElem
          exact one_mul _
        · exact pullback.lift_fst _ _ _
      have hu₂ : u ≫ (forgetActionFunctor H X ρ).map p₂ = α₂ := by
        ext
        · change 1 * α₁.groupElem = α₂.groupElem
          rw [one_mul, hg]
        · exact pullback.lift_snd _ _ _
      have hpcomp : p₁ ≫ ψ₁ = p₂ ≫ ψ₂ := by
        apply (Etale.forget X).map_injective
        apply Over.OverMorphism.ext
        exact pullback.condition
      have hcompat := hx p₁ p₂ hψ₁ hψ₂ hpcomp
      rw [← hu₁, ← hu₂, op_comp, op_comp, P.map_comp, P.map_comp]
      exact congrArg (P.map u.op) hcompat
    let y : Presieve.FamilyOfElements P (T : Presieve ((forgetActionFunctor H X ρ).obj U)) :=
      fun V f hf ↦
        let hW := (hfac f hf).choose_spec
        let ψ := hW.choose
        let hψ := hW.choose_spec
        let hSψ := hψ.choose
        let hα := hψ.choose_spec
        let α := hα.choose
        P.map α.op (x ψ hSψ)
    have hy_val : ∀ {V : EquivEtaleSite H X ρ} {W : X.Etale} (ψ : W ⟶ U) (hψ : S ψ)
        (α : V ⟶ (forgetActionFunctor H X ρ).obj W)
        (hf : T (α ≫ (forgetActionFunctor H X ρ).map ψ)),
        y (α ≫ (forgetActionFunctor H X ρ).map ψ) hf = P.map α.op (x ψ hψ) := by
      intro V W ψ hψ α hf
      dsimp only [y]
      exact hwell _ _ ψ hψ _ α (hfac _ hf).choose_spec.choose_spec.choose_spec.choose_spec
    have hy_comp : y.Compatible := by
      intro V₁ V₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ heq
      obtain ⟨W₁, ψ₁, hψ₁, α₁, rfl⟩ := hfac f₁ hf₁
      obtain ⟨W₂, ψ₂, hψ₂, α₂, rfl⟩ := hfac f₂ hf₂
      rw [hy_val ψ₁ hψ₁ α₁ hf₁, hy_val ψ₂ hψ₂ α₂ hf₂]
      change (P.map α₁.op ≫ P.map g₁.op) (x ψ₁ hψ₁) = (P.map α₂.op ≫ P.map g₂.op) (x ψ₂ hψ₂)
      rw [← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp]
      exact hwell ψ₁ hψ₁ ψ₂ hψ₂ (g₁ ≫ α₁) (g₂ ≫ α₂) (by
        rw [Category.assoc, Category.assoc, heq])
    obtain ⟨s, hs, huniq⟩ := hP T hT y hy_comp
    refine ⟨s, ?_, ?_⟩
    · intro V ψ hψ
      have hTψ : T ((forgetActionFunctor H X ρ).map ψ) :=
        Sieve.image_mem_functorPushforward _ _ hψ
      have h1 := hs ((forgetActionFunctor H X ρ).map ψ) hTψ
      have hTψ' : T (𝟙 ((forgetActionFunctor H X ρ).obj V) ≫ (forgetActionFunctor H X ρ).map ψ) :=
        by simpa only [Category.id_comp] using hTψ
      have h2 := hy_val ψ hψ (𝟙 ((forgetActionFunctor H X ρ).obj V)) hTψ'
      have h3 : y (𝟙 ((forgetActionFunctor H X ρ).obj V) ≫ (forgetActionFunctor H X ρ).map ψ)
          hTψ' = y ((forgetActionFunctor H X ρ).map ψ) hTψ := by
        congr 1
        exact Category.id_comp _
      rw [h3, op_id, P.map_id, types_id_apply] at h2
      exact h1.trans h2
    · intro t ht
      refine huniq t fun V f hf ↦ ?_
      obtain ⟨W, ψ, hψ, α, rfl⟩ := hfac f hf
      rw [hy_val ψ hψ α hf, op_comp, P.map_comp]
      exact congrArg (P.map α.op) (ht ψ hψ)
  · intro hP U R hR y hy
    let S : Sieve U.toEtale := sieveToEtale H X ρ R
    have hS : S ∈ smallEtaleTopology X U.toEtale := hR
    let x : Presieve.FamilyOfElements ((forgetActionFunctor H X ρ).op ⋙ P)
        (S : Presieve U.toEtale) :=
      fun V ψ hψ ↦ y (ofEtaleHom H X ρ (U := ⟨V⟩) (V := U) ψ) hψ
    have hx : x.Compatible := by
      intro V₁ V₂ Z g₁ g₂ ψ₁ ψ₂ hψ₁ hψ₂ heq
      have hcomp : ofEtaleHom H X ρ (U := ⟨Z⟩) (V := ⟨V₁⟩) g₁ ≫
            ofEtaleHom H X ρ (U := ⟨V₁⟩) (V := U) ψ₁ =
          ofEtaleHom H X ρ (U := ⟨Z⟩) (V := ⟨V₂⟩) g₂ ≫
            ofEtaleHom H X ρ (U := ⟨V₂⟩) (V := U) ψ₂ := by
        ext
        · rfl
        · exact congrArg (fun φ ↦ φ.left) heq
      exact hy (ofEtaleHom H X ρ (U := ⟨Z⟩) (V := ⟨V₁⟩) g₁)
        (ofEtaleHom H X ρ (U := ⟨Z⟩) (V := ⟨V₂⟩) g₂) hψ₁ hψ₂ hcomp
    obtain ⟨s, hs, huniq⟩ := hP S hS x hx
    refine ⟨s, ?_, ?_⟩
    · intro V f hf
      let T : Sieve V.toEtale :=
        { arrows := fun W θ ↦
            ∃ (Z : X.Etale) (ψ : Z ⟶ U.toEtale) (_ : S ψ)
              (α : (⟨W⟩ : EquivEtaleSite H X ρ) ⟶ ⟨Z⟩),
              ofEtaleHom H X ρ (U := ⟨W⟩) (V := V) θ ≫ f =
                α ≫ ofEtaleHom H X ρ (U := ⟨Z⟩) (V := U) ψ
          downward_closed := by
            rintro W₁ W₂ θ ⟨Z, ψ, hψ, α, hcomm⟩ β
            refine ⟨Z, ψ, hψ, ofEtaleHom H X ρ (U := ⟨W₂⟩) (V := ⟨W₁⟩) β ≫ α, ?_⟩
            have hβθ : ofEtaleHom H X ρ (U := ⟨W₂⟩) (V := V) (β ≫ θ) =
                ofEtaleHom H X ρ (U := ⟨W₂⟩) (V := ⟨W₁⟩) β ≫
                  ofEtaleHom H X ρ (U := ⟨W₁⟩) (V := V) θ :=
              EquivEtaleHom.hom_ext H X ρ (mul_one 1).symm rfl
            rw [hβθ, Category.assoc, hcomm, Category.assoc] }
      have hT : T ∈ smallEtaleTopology X V.toEtale := by
        rw [mem_smallEtaleTopology_iff] at hS ⊢
        intro v
        obtain ⟨Z, ψ, z, hψ, hz⟩ := hS (f.left v)
        have : Etale ψ.left := inferInstance
        have : Etale (pullback.fst f.left ψ.left) := inferInstance
        have : Etale V.toEtale.hom := V.toEtale.prop
        let W : X.Etale := Etale.mk (pullback.fst f.left ψ.left ≫ V.toEtale.hom)
        let θ : W ⟶ V.toEtale := mkEtaleHom X (pullback.fst f.left ψ.left) rfl
        let α : (⟨W⟩ : EquivEtaleSite H X ρ) ⟶ ⟨Z⟩ :=
          { groupElem := f.groupElem
            left := pullback.snd f.left ψ.left
            w := by
              have hψw : ψ.left ≫ U.toEtale.hom = Z.hom := MorphismProperty.Over.w ψ
              change (pullback.fst f.left ψ.left ≫ V.toEtale.hom) ≫ (ρ f.groupElem).asIso.hom =
                pullback.snd f.left ψ.left ≫ Z.hom
              rw [Category.assoc, f.w, ← Category.assoc, pullback.condition, Category.assoc,
                hψw] }
        obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback v z hz.symm
        refine ⟨W, θ, w, ⟨Z, ψ, hψ, α, ?_⟩, hw⟩
        ext
        · change f.groupElem * 1 = 1 * f.groupElem
          rw [mul_one, one_mul]
        · exact pullback.condition
      refine (hP T hT).isSeparatedFor.ext fun W θ hθ ↦ ?_
      obtain ⟨Z, ψ, hψ, α, hcomm⟩ := hθ
      change P.map (ofEtaleHom H X ρ (U := ⟨W⟩) (V := V) θ).op (P.map f.op s) =
        P.map (ofEtaleHom H X ρ (U := ⟨W⟩) (V := V) θ).op (y f hf)
      have hL : P.map (ofEtaleHom H X ρ (U := ⟨W⟩) (V := V) θ).op (P.map f.op s) =
          P.map α.op (y (ofEtaleHom H X ρ (U := ⟨Z⟩) (V := U) ψ) hψ) := by
        change (P.map f.op ≫ P.map (ofEtaleHom H X ρ (U := ⟨W⟩) (V := V) θ).op) s = _
        rw [← P.map_comp, ← op_comp, hcomm, op_comp, P.map_comp]
        exact congrArg (P.map α.op) (hs ψ hψ)
      have hR' : P.map (ofEtaleHom H X ρ (U := ⟨W⟩) (V := V) θ).op (y f hf) =
          P.map α.op (y (ofEtaleHom H X ρ (U := ⟨Z⟩) (V := U) ψ) hψ) :=
        hy (ofEtaleHom H X ρ (U := ⟨W⟩) (V := V) θ) α hf hψ hcomm
      exact hL.trans hR'.symm
    · intro t ht
      exact huniq t fun V ψ hψ ↦ ht (ofEtaleHom H X ρ (U := ⟨V⟩) (V := U) ψ) hψ

/-- **Equivariant Sheaf Equivalence Theorem (Category-Valued)** (`\label{thm:sct-eet-sheaf-iff}`):
holds for sheaves with values in ANY category `A`. -/
theorem isSheaf_equivEtaleTopology_iff_cat {A : Type*} [Category* A]
    (P : (EquivEtaleSite H X ρ)ᵒᵖ ⥤ A) :
    Presheaf.IsSheaf (equivEtaleTopology H X ρ) P ↔
      Presheaf.IsSheaf (smallEtaleTopology X) ((forgetActionFunctor H X ρ).op ⋙ P) := by
  constructor
  · intro hP T
    exact (isSheaf_equivEtaleTopology_iff H X ρ (P ⋙ coyoneda.obj (op T))).mp (hP T)
  · intro hP T
    exact (isSheaf_equivEtaleTopology_iff H X ρ (P ⋙ coyoneda.obj (op T))).mpr (hP T)

/-- `forgetActionFunctor H X ρ` is continuous from `smallEtaleTopology X` to
`equivEtaleTopology H X ρ` (`\label{thm:sct-eet-forget}`). -/
instance isContinuous_forgetActionFunctor :
    (forgetActionFunctor H X ρ).IsContinuous (smallEtaleTopology X)
      (equivEtaleTopology H X ρ) where
  op_comp_isSheaf_of_types G :=
    (isSheaf_equivEtaleTopology_iff H X ρ G.obj).mp
      ((isSheaf_iff_isSheaf_of_type _ _).mp G.2)

/-- Forgetting the $H$-action on equivariant étale sheaves:
`Sheaf (equivEtaleTopology H X ρ) A ⥤ Sheaf (smallEtaleTopology X) A`
(`\label{def:sct-eet-forget}`). -/
@[expose] def equivSheafForget (A : Type*) [Category* A] :
    Sheaf (equivEtaleTopology H X ρ) A ⥤ Sheaf (smallEtaleTopology X) A :=
  (forgetActionFunctor H X ρ).sheafPushforwardContinuous A (smallEtaleTopology X)
    (equivEtaleTopology H X ρ)

/-- `equivSheafForget H X ρ A` reflects isomorphisms (`\label{thm:sct-eet-forget}`):
a morphism of $H$-equivariant étale sheaves is an isomorphism if and only if its underlying
morphism of étale sheaves on `X` is an isomorphism. -/
instance reflectsIsomorphisms_equivSheafForget (A : Type*) [Category* A] :
    (equivSheafForget H X ρ A).ReflectsIsomorphisms where
  reflects {F G} α hα := by
    have : IsIso ((equivSheafForget H X ρ A).map α).hom :=
      (sheafToPresheaf (smallEtaleTopology X) A).map_isIso ((equivSheafForget H X ρ A).map α)
    have : ∀ U : (EquivEtaleSite H X ρ)ᵒᵖ, IsIso (α.hom.app U) := fun U ↦
      inferInstanceAs (IsIso (((equivSheafForget H X ρ A).map α).hom.app (op U.unop.toEtale)))
    have hαhom : IsIso α.hom := NatIso.isIso_of_isIso_app α.hom
    have : IsIso ((sheafToPresheaf (equivEtaleTopology H X ρ) A).map α) := hαhom
    exact isIso_of_reflects_iso α (sheafToPresheaf (equivEtaleTopology H X ρ) A)

/-- The small affine $H$-equivariant étale site of `(X, ρ)` (`\label{def:sct-eet-affine}`):
full subcategory of `EquivEtaleSite H X ρ` spanned by `X.AffineEtale`. -/
abbrev EquivAffineEtale : Type (u + 1) :=
  InducedCategory (EquivEtaleSite H X ρ)
    (fun U : X.AffineEtale ↦ (⟨(AffineEtale.Spec X).obj U⟩ : EquivEtaleSite H X ρ))

/-- Fully faithful embedding of the affine equivariant étale site into `EquivEtaleSite H X ρ`
(`\label{def:sct-eet-affine}`). -/
@[expose] def equivAffineToEtale : EquivAffineEtale H X ρ ⥤ EquivEtaleSite H X ρ :=
  inducedFunctor (fun U : X.AffineEtale ↦ (⟨(AffineEtale.Spec X).obj U⟩ : EquivEtaleSite H X ρ))

instance full_equivAffineToEtale : (equivAffineToEtale H X ρ).Full :=
  InducedCategory.full _

instance faithful_equivAffineToEtale : (equivAffineToEtale H X ρ).Faithful :=
  InducedCategory.faithful _

/-- Induced Grothendieck topology on `EquivAffineEtale H X ρ` (`\label{def:sct-eet-affine}`). -/
def equivAffineTopology : GrothendieckTopology (EquivAffineEtale H X ρ) :=
  (equivAffineToEtale H X ρ).inducedTopology (equivEtaleTopology H X ρ)

/-- Inclusion `X.AffineEtale ⥤ EquivAffineEtale H X ρ` (`\label{def:sct-eet-affine}`). -/
@[expose] def forgetAffineActionFunctor : X.AffineEtale ⥤ EquivAffineEtale H X ρ where
  obj U := U
  map f := InducedCategory.homMk ((forgetActionFunctor H X ρ).map ((AffineEtale.Spec X).map f))
  map_id U := by
    apply InducedCategory.hom_ext
    change (forgetActionFunctor H X ρ).map ((AffineEtale.Spec X).map (𝟙 U)) = 𝟙 _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  map_comp f g := by
    apply InducedCategory.hom_ext
    change (forgetActionFunctor H X ρ).map ((AffineEtale.Spec X).map (f ≫ g)) = _
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    rfl

/-- `EquivAffineEtale H X ρ` is `u`-essentially small (`\label{thm:sct-eet-affine}`). -/
instance essentiallySmall_equivAffineEtale : EssentiallySmall.{u} (EquivAffineEtale H X ρ) := by
  rw [essentiallySmall_iff]
  refine ⟨?_, inferInstance⟩
  have hsurj : Function.Surjective (forgetAffineActionFunctor H X ρ).mapSkeleton.obj := fun s ↦ by
    induction s using Quotient.inductionOn with
    | h U =>
      refine ⟨(skeletonEquivalence X.AffineEtale).inverse.obj U, ?_⟩
      exact Quotient.sound ⟨(forgetAffineActionFunctor H X ρ).mapIso
        ((skeletonEquivalence X.AffineEtale).counitIso.app U)⟩
  exact small_of_surjective hsurj

instance isCoverDense_equivAffineToEtale :
    (equivAffineToEtale H X ρ).IsCoverDense (equivEtaleTopology H X ρ) where
  is_cover U := by
    rw [mem_equivEtaleTopology_iff]
    have hcov := Functor.IsCoverDense.is_cover (G := AffineEtale.Spec X)
      (K := smallEtaleTopology X) U.toEtale
    rw [mem_smallEtaleTopology_iff] at hcov
    intro u
    obtain ⟨V, ψ, v, ⟨⟨W, a, b, hfac⟩⟩, hv⟩ := hcov u
    refine ⟨V, ψ, v, ?_, hv⟩
    exact ⟨⟨W, ofEtaleHom H X ρ (U := ⟨V⟩) (V := ⟨(AffineEtale.Spec X).obj W⟩) a,
      ofEtaleHom H X ρ (U := ⟨(AffineEtale.Spec X).obj W⟩) (V := U) b,
      EquivEtaleHom.hom_ext H X ρ (mul_one 1) (congrArg (fun φ ↦ φ.left) hfac)⟩⟩

instance isDenseSubsite_equivAffineToEtale :
    (equivAffineToEtale H X ρ).IsDenseSubsite
      (equivAffineTopology H X ρ) (equivEtaleTopology H X ρ) := by
  have := isCoverDense_equivAffineToEtale H X ρ
  dsimp only [equivAffineTopology]
  infer_instance

private def twistAffineEtale (W : X.AffineEtale) (h : H) : X.AffineEtale :=
  have : Etale W.hom := W.prop
  AffineEtale.mk (W.hom ≫ (ρ h).asIso.hom)

/-- `equivAffineToEtale H X ρ` is `u`-`1`-hypercover dense (`\label{thm:sct-eet-affine}`). -/
instance isOneHypercoverDense_equivAffineToEtale :
    (equivAffineToEtale H X ρ).IsOneHypercoverDense.{u}
      (equivAffineTopology H X ρ) (equivEtaleTopology H X ρ) where
  nonempty_oneHypercoverDenseData U := by
    let D := (AffineEtale.Spec X).oneHypercoverDenseData (AffineEtale.topology X)
      (smallEtaleTopology X) U.toEtale
    refine ⟨{
      I₀ := D.I₀
      X := fun i ↦ D.X i
      f := fun i ↦ ofEtaleHom H X ρ (U := ⟨(AffineEtale.Spec X).obj (D.X i)⟩) (V := U) (D.f i)
      I₁ := D.I₁
      Y := fun _ _ j ↦ D.Y j
      p₁ := fun _ _ j ↦ (forgetAffineActionFunctor H X ρ).map (D.p₁ j)
      p₂ := fun _ _ j ↦ (forgetAffineActionFunctor H X ρ).map (D.p₂ j)
      w := fun i₁ i₂ j ↦ by
        refine EquivEtaleHom.hom_ext H X ρ rfl ?_
        exact congrArg (fun φ ↦ φ.left) (D.w j)
      mem₀ := by
        have h0 := D.mem₀
        rw [mem_equivEtaleTopology_iff]
        rw [mem_smallEtaleTopology_iff] at h0
        intro u
        obtain ⟨V, ψ, v, ⟨_, a, _, ⟨i⟩, hfac⟩, hv⟩ := h0 u
        refine ⟨V, ψ, v, ?_, hv⟩
        exact ⟨_, ofEtaleHom H X ρ (U := ⟨V⟩) (V := ⟨(AffineEtale.Spec X).obj (D.X i)⟩) a, _, ⟨i⟩,
          EquivEtaleHom.hom_ext H X ρ (mul_one 1) (congrArg (fun φ ↦ φ.left) hfac)⟩
      mem₁₀ := fun i₁ i₂ W₀ p₁ p₂ hw ↦ by
        have hgp : p₁.hom.groupElem = p₂.hom.groupElem := by
          have h1 := congrArg EquivEtaleHom.groupElem hw
          change 1 * p₁.hom.groupElem = 1 * p₂.hom.groupElem at h1
          simpa only [one_mul] using h1
        let h : H := p₁.hom.groupElem
        let W₀' : X.AffineEtale := twistAffineEtale H X ρ W₀ h
        let q₁ : W₀' ⟶ D.X i₁ :=
          MorphismProperty.CostructuredArrow.homMk
            (Spec.preimage p₁.hom.left).op trivial (by
              have hw1 : W₀.hom ≫ (ρ h).asIso.hom = p₁.hom.left ≫ (D.X i₁).hom := p₁.hom.w
              change Spec.map (Spec.preimage p₁.hom.left) ≫ (D.X i₁).hom =
                W₀.hom ≫ (ρ h).asIso.hom
              exact (congrArg (· ≫ (D.X i₁).hom) (Spec.map_preimage p₁.hom.left)).trans hw1.symm)
        let q₂ : W₀' ⟶ D.X i₂ :=
          MorphismProperty.CostructuredArrow.homMk
            (Spec.preimage p₂.hom.left).op trivial (by
              have hw2 : W₀.hom ≫ (ρ h).asIso.hom = p₂.hom.left ≫ (D.X i₂).hom := by
                have hp2 : W₀.hom ≫ (ρ p₂.hom.groupElem).asIso.hom = p₂.hom.left ≫ (D.X i₂).hom :=
                  p₂.hom.w
                rwa [← hgp] at hp2
              change Spec.map (Spec.preimage p₂.hom.left) ≫ (D.X i₂).hom =
                W₀.hom ≫ (ρ h).asIso.hom
              exact (congrArg (· ≫ (D.X i₂).hom) (Spec.map_preimage p₂.hom.left)).trans hw2.symm)
        have hqw : (AffineEtale.Spec X).map q₁ ≫ D.f i₁ =
            (AffineEtale.Spec X).map q₂ ≫ D.f i₂ := by
          apply (Etale.forget X).map_injective
          apply Over.OverMorphism.ext
          have hleft : p₁.hom.left ≫ (D.f i₁).left = p₂.hom.left ≫ (D.f i₂).left :=
            congrArg EquivEtaleHom.left hw
          change Spec.map (Spec.preimage p₁.hom.left) ≫ (D.f i₁).left =
            Spec.map (Spec.preimage p₂.hom.left) ≫ (D.f i₂).left
          exact (congrArg (· ≫ (D.f i₁).left) (Spec.map_preimage p₁.hom.left)).trans
            (hleft.trans (congrArg (· ≫ (D.f i₂).left) (Spec.map_preimage p₂.hom.left)).symm)
        have h10 := D.mem₁₀ i₁ i₂ q₁ q₂ hqw
        rw [← Functor.functorPushforward_mem_iff
          (J := equivAffineTopology H X ρ) (K := equivEtaleTopology H X ρ)
          (G := equivAffineToEtale H X ρ)]
        rw [← Functor.functorPushforward_mem_iff
          (J := AffineEtale.topology X) (K := smallEtaleTopology X)
          (G := AffineEtale.Spec X)] at h10
        rw [mem_equivEtaleTopology_iff]
        rw [mem_smallEtaleTopology_iff] at h10
        intro w
        obtain ⟨V, ψ, v, ⟨Z₀, g, a, ⟨j, k, hk₁, hk₂⟩, hfac⟩, hv⟩ := h10 w
        have : Etale V.hom := V.prop
        have : Etale Z₀.hom := Z₀.prop
        let V' : X.Etale := Etale.mk (V.hom ≫ (ρ h⁻¹).asIso.hom)
        let Z₀' : EquivAffineEtale H X ρ := twistAffineEtale H X ρ Z₀ h⁻¹
        let Yj : EquivAffineEtale H X ρ := D.Y j
        have hinv₁ : (ρ h).asIso.hom ≫ (ρ h⁻¹).asIso.hom = 𝟙 X := by
          rw [← Iso.trans_hom, ← Aut.mul_asIso, ← map_mul, inv_mul_cancel, map_one,
            Aut.one_asIso, Iso.refl_hom]
        have hinv₂ : (ρ h⁻¹).asIso.hom ≫ (ρ h).asIso.hom = 𝟙 X := by
          rw [← Iso.trans_hom, ← Aut.mul_asIso, ← map_mul, mul_inv_cancel, map_one,
            Aut.one_asIso, Iso.refl_hom]
        have hone : (ρ 1).asIso.hom = 𝟙 X := by
          rw [map_one, Aut.one_asIso, Iso.refl_hom]
        let ψ' : V' ⟶ (AffineEtale.Spec X).obj W₀ :=
          mkEtaleHom X ψ.left (by
            have hψw : ψ.left ≫ (W₀.hom ≫ (ρ h).asIso.hom) = V.hom :=
              MorphismProperty.Over.w ψ
            change ψ.left ≫ W₀.hom = V.hom ≫ (ρ h⁻¹).asIso.hom
            exact (congrArg (ψ.left ≫ ·) ((Category.comp_id W₀.hom).symm.trans
              ((congrArg (W₀.hom ≫ ·) hinv₁.symm).trans (Category.assoc _ _ _).symm))).trans
              ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (ρ h⁻¹).asIso.hom) hψw)))
        let a' : (⟨V'⟩ : EquivEtaleSite H X ρ) ⟶
            (equivAffineToEtale H X ρ).obj Z₀' :=
          { groupElem := 1
            left := a.left
            w := by
              have haw : a.left ≫ Z₀.hom = V.hom := MorphismProperty.Over.w a
              change (V.hom ≫ (ρ h⁻¹).asIso.hom) ≫ (ρ 1).asIso.hom =
                a.left ≫ (Z₀.hom ≫ (ρ h⁻¹).asIso.hom)
              exact (congrArg ((V.hom ≫ (ρ h⁻¹).asIso.hom) ≫ ·) hone).trans <|
                (Category.comp_id _).trans <|
                (congrArg (· ≫ (ρ h⁻¹).asIso.hom) haw.symm).trans
                (Category.assoc _ _ _) }
        let g' : Z₀' ⟶ W₀ :=
          InducedCategory.homMk
            (EquivEtaleHom.mk (H := H) (X := X) (ρ := ρ)
              (U := (equivAffineToEtale H X ρ).obj Z₀') (V := (equivAffineToEtale H X ρ).obj W₀)
              1 ((AffineEtale.Spec X).map g).left (by
              have hgw : ((AffineEtale.Spec X).map g).left ≫ (W₀.hom ≫ (ρ h).asIso.hom) =
                  Z₀.hom := MorphismProperty.Over.w ((AffineEtale.Spec X).map g)
              change (Z₀.hom ≫ (ρ h⁻¹).asIso.hom) ≫ (ρ 1).asIso.hom =
                ((AffineEtale.Spec X).map g).left ≫ W₀.hom
              exact (congrArg ((Z₀.hom ≫ (ρ h⁻¹).asIso.hom) ≫ ·) hone).trans <|
                (Category.comp_id _).trans <|
                (congrArg (· ≫ (ρ h⁻¹).asIso.hom) hgw.symm).trans <|
                (Category.assoc _ _ _).trans <|
                (congrArg (((AffineEtale.Spec X).map g).left ≫ ·)
                  ((Category.assoc _ _ _).trans
                    ((congrArg (W₀.hom ≫ ·) hinv₁).trans (Category.comp_id _))))))
        let k' : Z₀' ⟶ Yj :=
          InducedCategory.homMk
            (EquivEtaleHom.mk (H := H) (X := X) (ρ := ρ)
              (U := (equivAffineToEtale H X ρ).obj Z₀') (V := (equivAffineToEtale H X ρ).obj Yj)
              h ((AffineEtale.Spec X).map k).left (by
              have hkw : ((AffineEtale.Spec X).map k).left ≫ (D.Y j).hom = Z₀.hom :=
                MorphismProperty.Over.w ((AffineEtale.Spec X).map k)
              change (Z₀.hom ≫ (ρ h⁻¹).asIso.hom) ≫ (ρ h).asIso.hom =
                ((AffineEtale.Spec X).map k).left ≫ (D.Y j).hom
              exact (Category.assoc _ _ _).trans <|
                (congrArg (Z₀.hom ≫ ·) hinv₂).trans <|
                (Category.comp_id _).trans hkw.symm))
        refine ⟨V', ψ', v, ⟨Z₀', g', a', ⟨j, k', ?_, ?_⟩, ?_⟩, hv⟩
        · apply InducedCategory.hom_ext
          refine EquivEtaleHom.hom_ext H X ρ ?_ ?_
          · change h * 1 = 1 * h
            rw [mul_one, one_mul]
          · have hk₁' : ((AffineEtale.Spec X).map g).left ≫
                Spec.map (Spec.preimage p₁.hom.left) =
                ((AffineEtale.Spec X).map k).left ≫ ((AffineEtale.Spec X).map (D.p₁ j)).left :=
              (congrArg (fun φ ↦ φ.left)
                (CategoryTheory.Functor.map_comp (AffineEtale.Spec X) g q₁)).symm.trans <|
              (congrArg (fun φ ↦ ((AffineEtale.Spec X).map φ).left) hk₁).trans <|
              congrArg (fun φ ↦ φ.left)
                (CategoryTheory.Functor.map_comp (AffineEtale.Spec X) k (D.p₁ j))
            exact (congrArg (((AffineEtale.Spec X).map g).left ≫ ·)
              (Spec.map_preimage p₁.hom.left)).symm.trans hk₁'
        · apply InducedCategory.hom_ext
          refine EquivEtaleHom.hom_ext H X ρ ?_ ?_
          · change p₂.hom.groupElem * 1 = 1 * h
            rw [mul_one, one_mul]
            exact hgp.symm
          · have hk₂' : ((AffineEtale.Spec X).map g).left ≫
                Spec.map (Spec.preimage p₂.hom.left) =
                ((AffineEtale.Spec X).map k).left ≫ ((AffineEtale.Spec X).map (D.p₂ j)).left :=
              (congrArg (fun φ ↦ φ.left)
                (CategoryTheory.Functor.map_comp (AffineEtale.Spec X) g q₂)).symm.trans <|
              (congrArg (fun φ ↦ ((AffineEtale.Spec X).map φ).left) hk₂).trans <|
              congrArg (fun φ ↦ φ.left)
                (CategoryTheory.Functor.map_comp (AffineEtale.Spec X) k (D.p₂ j))
            exact (congrArg (((AffineEtale.Spec X).map g).left ≫ ·)
              (Spec.map_preimage p₂.hom.left)).symm.trans hk₂'
        · refine EquivEtaleHom.hom_ext H X ρ (mul_one (1 : H)).symm ?_
          exact congrArg (fun φ ↦ φ.left) hfac }⟩

section SheafifyInstances

variable {A : Type*} [Category.{u} A]
  {FA : A → A → Type*} {CD : A → Type u}
  [∀ Y Z, FunLike (FA Y Z) (CD Y) (CD Z)] [ConcreteCategory.{u} A FA]
  [PreservesLimits (CategoryTheory.forget A)] [HasColimits A] [HasLimits A]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]

instance hasSheafify_equivAffineTopology : HasSheafify (equivAffineTopology H X ρ) A :=
  hasSheafifyEssentiallySmallSite.{u} _ _

instance isEquivalence_equivAffineToEtale_pushforward :
    ((equivAffineToEtale H X ρ).sheafPushforwardContinuous A
      (equivAffineTopology H X ρ) (equivEtaleTopology H X ρ)).IsEquivalence :=
  Functor.isEquivalence_of_isOneHypercoverDense _ _ _ _

/-- Existence of sheafification on `EquivEtaleSite H X ρ` (`\label{thm:sct-eet-affine}`),
yielding the Grothendieck abelian category `Sheaf (equivEtaleTopology H X ρ) AddCommGrpCat.{u}`. -/
instance hasSheafify_equivEtaleTopology : HasSheafify (equivEtaleTopology H X ρ) A :=
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence
    (equivAffineTopology H X ρ) (equivEtaleTopology H X ρ) (equivAffineToEtale H X ρ)

instance wEqualsLocallyBijective_equivAffineTopology :
    (equivAffineTopology H X ρ).WEqualsLocallyBijective A :=
  .ofEssentiallySmall (equivAffineTopology H X ρ)

instance wEqualsLocallyBijective_equivEtaleTopology :
    (equivEtaleTopology H X ρ).WEqualsLocallyBijective A :=
  GrothendieckTopology.WEqualsLocallyBijective.transport
    (equivEtaleTopology H X ρ) (equivAffineTopology H X ρ) (equivAffineToEtale H X ρ)
    (Functor.IsDenseSubsite.coverPreserving _ _ _)

end SheafifyInstances

end EquivariantSite

/-! ### 2. Group Restriction and Equivariant Scheme Base Change -/

section Functoriality

/-- Group-homomorphism functor `EquivEtaleSite H₁ X (ρ.comp φ) ⥤ EquivEtaleSite H₂ X ρ`
(`\label{def:sct-eet-restrict}`). -/
@[expose] def restrictActionFunctor {H₁ H₂ : Type u} [Group H₁] [Group H₂]
    {X : Scheme.{u}} (ρ : H₂ →* Aut X) (φ : H₁ →* H₂) :
    EquivEtaleSite H₁ X (ρ.comp φ) ⥤ EquivEtaleSite H₂ X ρ where
  obj U := ⟨U.toEtale⟩
  map f :=
    { groupElem := φ f.groupElem
      left := f.left
      w := f.w }
  map_id _ := EquivEtaleHom.hom_ext H₂ X ρ (map_one φ) rfl
  map_comp _ _ := EquivEtaleHom.hom_ext H₂ X ρ (map_mul φ _ _) rfl

/-- `restrictActionFunctor ρ φ` is continuous (`\label{thm:sct-eet-restrict}`). -/
instance isContinuous_restrictActionFunctor {H₁ H₂ : Type u} [Group H₁] [Group H₂]
    {X : Scheme.{u}} (ρ : H₂ →* Aut X) (φ : H₁ →* H₂) :
    (restrictActionFunctor ρ φ).IsContinuous
      (equivEtaleTopology H₁ X (ρ.comp φ)) (equivEtaleTopology H₂ X ρ) where
  op_comp_isSheaf_of_types G := by
    rw [isSheaf_equivEtaleTopology_iff]
    have hnat : forgetActionFunctor H₁ X (ρ.comp φ) ⋙ restrictActionFunctor ρ φ ≅
        forgetActionFunctor H₂ X ρ :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by
        refine EquivEtaleHom.hom_ext H₂ X ρ ?_ ?_
        · change 1 * φ 1 = 1 * 1
          rw [map_one]
        · exact (Category.comp_id _).trans (Category.id_comp _).symm)
    have hsh : Presieve.IsSheaf (smallEtaleTopology X) ((forgetActionFunctor H₂ X ρ).op ⋙ G.obj) :=
      (isSheaf_equivEtaleTopology_iff H₂ X ρ G.obj).mp
        ((isSheaf_iff_isSheaf_of_type _ _).mp G.2)
    have hcomp : Presieve.IsSheaf (smallEtaleTopology X)
        ((forgetActionFunctor H₁ X (ρ.comp φ) ⋙ restrictActionFunctor ρ φ).op ⋙ G.obj) :=
      Presieve.isSheaf_iso (smallEtaleTopology X)
        (Functor.isoWhiskerRight (NatIso.op hnat) G.obj) hsh
    exact Presieve.isSheaf_iso (smallEtaleTopology X)
      (Functor.associator (forgetActionFunctor H₁ X (ρ.comp φ)).op
        (restrictActionFunctor ρ φ).op G.obj) hcomp

/-- Restriction of equivariant étale sheaves along a group homomorphism `φ : H₁ →* H₂`
(`\label{def:sct-eet-restrict}`). -/
@[expose] def equivSheafRestrict {H₁ H₂ : Type u} [Group H₁] [Group H₂]
    {X : Scheme.{u}} (ρ : H₂ →* Aut X) (φ : H₁ →* H₂) (A : Type*) [Category* A] :
    Sheaf (equivEtaleTopology H₂ X ρ) A ⥤ Sheaf (equivEtaleTopology H₁ X (ρ.comp φ)) A :=
  (restrictActionFunctor ρ φ).sheafPushforwardContinuous A
    (equivEtaleTopology H₁ X (ρ.comp φ)) (equivEtaleTopology H₂ X ρ)

/-- Explicit small-étale base-change functor `Y.Etale ⥤ X.Etale` along any scheme morphism
`f : X ⟶ Y` (`\label{def:sct-eet-basechange}`). -/
@[expose] def etaleBaseChange {X Y : Scheme.{u}} (f : X ⟶ Y) : Y.Etale ⥤ X.Etale where
  obj U := Etale.mk (pullback.snd U.hom f)
  map {U V} ψ :=
    mkEtaleHom X
      (pullback.lift (pullback.fst U.hom f ≫ ψ.left) (pullback.snd U.hom f)
        ((Category.assoc _ _ _).trans
          ((congrArg (pullback.fst U.hom f ≫ ·) (MorphismProperty.Over.w ψ)).trans
            pullback.condition)))
      (pullback.lift_snd _ _ _)
  map_id U := by
    apply (Etale.forget X).map_injective
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
    · exact (pullback.lift_snd _ _ _).trans (Category.id_comp _).symm
  map_comp {U V W} ψ₁ ψ₂ := by
    apply (Etale.forget X).map_injective
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans <|
        (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ ψ₂.left) (pullback.lift_fst _ _ _)).symm.trans <|
        (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
        (Category.assoc _ _ _).symm
    · exact (pullback.lift_snd _ _ _).trans <|
        (pullback.lift_snd _ _ _).symm.trans <|
        (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm.trans
        (Category.assoc _ _ _).symm

/-- `etaleBaseChange f` agrees with `Over.pullback f` after forgetting `Etale`
(`\label{lem:sct-eet-basechange}`). -/
def etaleBaseChangeCompForgetIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    etaleBaseChange f ⋙ Etale.forget X ≅ Etale.forget Y ⋙ Over.pullback f :=
  NatIso.ofComponents
    (fun U ↦ Over.isoMk (Iso.refl _) (Category.id_comp (pullback.snd U.hom f)))
    (fun {U V} ψ ↦ by
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · exact (congrArg (· ≫ pullback.fst V.hom f) (Category.comp_id _)).trans <|
          (pullback.lift_fst _ _ _).trans <|
          (pullback.lift_fst _ _ _).symm.trans
          (congrArg (· ≫ pullback.fst V.hom f) (Category.id_comp _)).symm
      · exact (congrArg (· ≫ pullback.snd V.hom f) (Category.comp_id _)).trans <|
          (pullback.lift_snd _ _ _).trans <|
          (pullback.lift_snd _ _ _).symm.trans
          (congrArg (· ≫ pullback.snd V.hom f) (Category.id_comp _)).symm)

/-- Base change `etaleBaseChange f : Y.Etale ⥤ X.Etale` preserves coverings in the small
étale topology (`\label{lem:sct-eet-basechange}`). -/
theorem coverPreserving_etaleBaseChange {X Y : Scheme.{u}} (f : X ⟶ Y) :
    CoverPreserving (smallEtaleTopology Y) (smallEtaleTopology X) (etaleBaseChange f) where
  cover_preserve {U S} hS := by
    rw [mem_smallEtaleTopology_iff] at hS ⊢
    intro p
    let p' : ↥(pullback U.hom f) := p
    let u : U.left := pullback.fst U.hom f p'
    obtain ⟨V, ψ, v, hψ, hv⟩ := hS u
    obtain ⟨z, _, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := ψ.left) (g := pullback.fst U.hom f) v p' hv
    have hcond : pullback.fst ψ.left (pullback.fst U.hom f) ≫ V.hom =
        (pullback.snd ψ.left (pullback.fst U.hom f) ≫ pullback.snd U.hom f) ≫ f := by
      have hψw : ψ.left ≫ U.hom = V.hom := MorphismProperty.Over.w ψ
      rw [← hψw, ← Category.assoc, pullback.condition, Category.assoc,
        pullback.condition, Category.assoc]
    let ι : pullback ψ.left (pullback.fst U.hom f) ⟶ pullback V.hom f :=
      pullback.lift (pullback.fst ψ.left (pullback.fst U.hom f))
        (pullback.snd ψ.left (pullback.fst U.hom f) ≫ pullback.snd U.hom f) hcond
    let W : X.Etale := (etaleBaseChange f).obj V
    let g : W ⟶ (etaleBaseChange f).obj U := (etaleBaseChange f).map ψ
    have hcomp : ι ≫ g.left = pullback.snd ψ.left (pullback.fst U.hom f) := by
      apply pullback.hom_ext
      · exact (Category.assoc _ _ _).trans <|
          (congrArg (ι ≫ ·) (pullback.lift_fst _ _ _)).trans <|
          (Category.assoc _ _ _).symm.trans <|
          (congrArg (· ≫ ψ.left) (pullback.lift_fst _ _ _)).trans
          pullback.condition
      · exact (Category.assoc _ _ _).trans <|
          (congrArg (ι ≫ ·) (pullback.lift_snd _ _ _)).trans
          (pullback.lift_snd _ _ _)
    refine ⟨W, g, ι z, Sieve.image_mem_functorPushforward _ _ hψ, ?_⟩
    exact (Scheme.Hom.comp_apply ι g.left z).symm.trans ((congrArg (fun φ ↦ φ z) hcomp).trans hz₂)

/-- Base change `etaleBaseChange f : Y.Etale ⥤ X.Etale` is continuous for the small étale
topology (`\label{thm:sct-eet-basechange}`). -/
instance isContinuous_etaleBaseChange {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (etaleBaseChange f).IsContinuous (smallEtaleTopology Y) (smallEtaleTopology X) := by
  have : PreservesFiniteLimits (etaleBaseChange f) := by
    have : PreservesFiniteLimits (etaleBaseChange f ⋙ Etale.forget X) :=
      preservesFiniteLimits_of_natIso (etaleBaseChangeCompForgetIso f).symm
    exact preservesFiniteLimits_of_reflects_of_preserves (etaleBaseChange f) (Etale.forget X)
  have : (etaleBaseChange f).PreservesOneHypercovers.{u + 1}
      (smallEtaleTopology Y) (smallEtaleTopology X) :=
    Functor.PreservesOneHypercovers.of_coverPreserving (coverPreserving_etaleBaseChange f)
  exact Functor.isContinuous_of_preservesOneHypercovers.{u + 1}
    (F := etaleBaseChange f) (smallEtaleTopology Y) (smallEtaleTopology X)

/-- Equivariant base-change functor `EquivEtaleSite H Y ρY ⥤ EquivEtaleSite H X ρX` induced by an
$H$-equivariant scheme morphism `f : X ⟶ Y` (`\label{def:sct-eet-basechange}`). -/
@[expose] def equivBaseChangeFunctor {H : Type u} [Group H] {X Y : Scheme.{u}}
    {ρX : H →* Aut X} {ρY : H →* Aut Y} (f : X ⟶ Y)
    (hρ : ∀ h : H, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) :
    EquivEtaleSite H Y ρY ⥤ EquivEtaleSite H X ρX where
  obj U := ⟨(etaleBaseChange f).obj U.toEtale⟩
  map {U V} φ :=
    { groupElem := φ.groupElem
      left := pullback.lift
        (pullback.fst U.toEtale.hom f ≫ φ.left)
        (pullback.snd U.toEtale.hom f ≫ (ρX φ.groupElem).asIso.hom)
        (by
          calc (pullback.fst U.toEtale.hom f ≫ φ.left) ≫ V.toEtale.hom
              = pullback.fst U.toEtale.hom f ≫ (φ.left ≫ V.toEtale.hom) := Category.assoc _ _ _
            _ = pullback.fst U.toEtale.hom f ≫ (U.toEtale.hom ≫ (ρY φ.groupElem).asIso.hom) := by
                rw [← φ.w]
            _ = (pullback.fst U.toEtale.hom f ≫ U.toEtale.hom) ≫ (ρY φ.groupElem).asIso.hom :=
                (Category.assoc _ _ _).symm
            _ = (pullback.snd U.toEtale.hom f ≫ f) ≫ (ρY φ.groupElem).asIso.hom := by
                rw [pullback.condition]
            _ = pullback.snd U.toEtale.hom f ≫ (f ≫ (ρY φ.groupElem).asIso.hom) :=
                Category.assoc _ _ _
            _ = pullback.snd U.toEtale.hom f ≫ ((ρX φ.groupElem).asIso.hom ≫ f) := by
                rw [hρ φ.groupElem]
            _ = (pullback.snd U.toEtale.hom f ≫ (ρX φ.groupElem).asIso.hom) ≫ f :=
                (Category.assoc _ _ _).symm)
      w := by
        change pullback.snd U.toEtale.hom f ≫ (ρX φ.groupElem).asIso.hom =
          pullback.lift _ _ _ ≫ pullback.snd V.toEtale.hom f
        exact (pullback.lift_snd _ _ _).symm }
  map_id U := by
    refine EquivEtaleHom.hom_ext H X ρX rfl ?_
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
    · have h1 : (ρX (EquivEtaleHom.groupElem (𝟙 U))).asIso.hom = 𝟙 X := by
        rw [EquivEtaleHom.id_groupElem, map_one, Aut.one_asIso, Iso.refl_hom]
      exact (pullback.lift_snd _ _ _).trans <|
        (congrArg (pullback.snd U.toEtale.hom f ≫ ·) h1).trans <|
        (Category.comp_id _).trans (Category.id_comp _).symm
  map_comp {U V W} φ ψ := by
    refine EquivEtaleHom.hom_ext H X ρX rfl ?_
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans <|
        (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ ψ.left) (pullback.lift_fst _ _ _)).symm.trans <|
        (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
        (Category.assoc _ _ _).symm
    · have hmul : (ρX (φ ≫ ψ).groupElem).asIso.hom =
          (ρX φ.groupElem).asIso.hom ≫ (ρX ψ.groupElem).asIso.hom := by
        rw [EquivEtaleHom.comp_groupElem, map_mul, Aut.mul_asIso, Iso.trans_hom]
      exact (pullback.lift_snd _ _ _).trans <|
        (congrArg (pullback.snd U.toEtale.hom f ≫ ·) hmul).trans <|
        (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ (ρX ψ.groupElem).asIso.hom) (pullback.lift_snd _ _ _)).symm.trans <|
        (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm.trans
        (Category.assoc _ _ _).symm

/-- `equivBaseChangeFunctor f hρ` is continuous for the equivariant étale topologies
(`\label{thm:sct-eet-basechange}`). -/
instance isContinuous_equivBaseChangeFunctor {H : Type u} [Group H] {X Y : Scheme.{u}}
    {ρX : H →* Aut X} {ρY : H →* Aut Y} (f : X ⟶ Y)
    (hρ : ∀ h : H, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom) :
    (equivBaseChangeFunctor f hρ).IsContinuous
      (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX) where
  op_comp_isSheaf_of_types G := by
    rw [isSheaf_equivEtaleTopology_iff]
    have hnat : forgetActionFunctor H Y ρY ⋙ equivBaseChangeFunctor f hρ ≅
        etaleBaseChange f ⋙ forgetActionFunctor H X ρX :=
      NatIso.ofComponents (fun U ↦ Iso.refl (⟨(etaleBaseChange f).obj U⟩ : EquivEtaleSite H X ρX))
        (fun {U V} ψ ↦ by
        refine EquivEtaleHom.hom_ext H X ρX ?_ ?_
        · change (1 : H) * 1 = 1 * 1
          rfl
        · apply pullback.hom_ext
          · exact (congrArg (· ≫ pullback.fst V.hom f) (Category.comp_id _)).trans <|
              (pullback.lift_fst _ _ _).trans <|
              (pullback.lift_fst _ _ _).symm.trans
              (congrArg (· ≫ pullback.fst V.hom f) (Category.id_comp _)).symm
          · have h1 : (ρX ((forgetActionFunctor H Y ρY).map ψ).groupElem).asIso.hom = 𝟙 X := by
              rw [forgetActionFunctor_map_groupElem, map_one, Aut.one_asIso, Iso.refl_hom]
            exact (congrArg (· ≫ pullback.snd V.hom f) (Category.comp_id _)).trans <|
              (pullback.lift_snd _ _ _).trans <|
              (congrArg (pullback.snd U.hom f ≫ ·) h1).trans <|
              (Category.comp_id _).trans <|
              (pullback.lift_snd _ _ _).symm.trans
              (congrArg (· ≫ pullback.snd V.hom f) (Category.id_comp _)).symm)
    have hG : Presieve.IsSheaf (smallEtaleTopology X)
        ((forgetActionFunctor H X ρX).op ⋙ G.obj) :=
      (isSheaf_equivEtaleTopology_iff H X ρX G.obj).mp
        ((isSheaf_iff_isSheaf_of_type _ _).mp G.2)
    have hsh : Presieve.IsSheaf (smallEtaleTopology Y)
        ((etaleBaseChange f).op ⋙ (forgetActionFunctor H X ρX).op ⋙ G.obj) :=
      (etaleBaseChange f).op_comp_isSheaf_of_isSheaf_type (smallEtaleTopology Y) hG
    have hsh' : Presieve.IsSheaf (smallEtaleTopology Y)
        ((etaleBaseChange f ⋙ forgetActionFunctor H X ρX).op ⋙ G.obj) :=
      Presieve.isSheaf_iso (smallEtaleTopology Y)
        (Functor.associator (etaleBaseChange f).op (forgetActionFunctor H X ρX).op G.obj).symm hsh
    have hcomp : Presieve.IsSheaf (smallEtaleTopology Y)
        ((forgetActionFunctor H Y ρY ⋙ equivBaseChangeFunctor f hρ).op ⋙ G.obj) :=
      Presieve.isSheaf_iso (smallEtaleTopology Y)
        (Functor.isoWhiskerRight (NatIso.op hnat) G.obj) hsh'
    exact Presieve.isSheaf_iso (smallEtaleTopology Y)
      (Functor.associator (forgetActionFunctor H Y ρY).op
        (equivBaseChangeFunctor f hρ).op G.obj) hcomp

/-- Direct image of equivariant étale sheaves along an $H$-equivariant scheme morphism
`f : X ⟶ Y` (`\label{def:sct-eet-basechange}`). -/
@[expose] def equivSheafPushforward {H : Type u} [Group H] {X Y : Scheme.{u}}
    {ρX : H →* Aut X} {ρY : H →* Aut Y} (f : X ⟶ Y)
    (hρ : ∀ h : H, (ρX h).asIso.hom ≫ f = f ≫ (ρY h).asIso.hom)
    (A : Type*) [Category* A] :
    Sheaf (equivEtaleTopology H X ρX) A ⥤ Sheaf (equivEtaleTopology H Y ρY) A :=
  (equivBaseChangeFunctor f hρ).sheafPushforwardContinuous A
    (equivEtaleTopology H Y ρY) (equivEtaleTopology H X ρX)

/-- **$\mathrm{GL}_N(R)$-Equivariant Projective-Space Projection Site Functor**
(`\label{def:sct-eet-proj}`):
lifts `projSpaceToSpec R N : ℙ^{N-1}_R ⟶ Spec R` to a continuous functor from
`EquivEtaleSite (GL (Fin N) R) (Spec (.of R)) 1` to
`EquivEtaleSite (GL (Fin N) R) (projSpaceScheme R N) (glProjAction R N)`. -/
@[expose] def equivProjToSpecFunctor (R : Type u) [CommRing R] (N : ℕ) :
    EquivEtaleSite (GL (Fin N) R) (Spec (.of R)) 1 ⥤
      EquivEtaleSite (GL (Fin N) R) (projSpaceScheme R N) (glProjAction R N) :=
  equivBaseChangeFunctor (projSpaceToSpec R N) (fun g ↦ by
    simp [glProjAction_hom_projSpaceToSpec])

instance isContinuous_equivProjToSpecFunctor (R : Type u) [CommRing R] (N : ℕ) :
    (equivProjToSpecFunctor R N).IsContinuous
      (equivEtaleTopology (GL (Fin N) R) (Spec (.of R)) 1)
      (equivEtaleTopology (GL (Fin N) R) (projSpaceScheme R N) (glProjAction R N)) :=
  isContinuous_equivBaseChangeFunctor (projSpaceToSpec R N) _

end Functoriality

/-! ### 3. $H$-Equivariant Étale Sheaves `𝔾_m`, `μ_n`, and Exact Kummer Sequence -/

section EquivariantKummer

variable (H : Type u) [Group H] (X : Scheme.{u}) (ρ : H →* Aut X)

/-- Underlying presheaf of `gmEquivEtaleSheaf H X ρ` (`\label{def:sct-eet-kummer}`). -/
@[expose] def gmEquivEtalePresheaf : (EquivEtaleSite H X ρ)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (Additive Γ(U.unop.toEtale.left, ⊤)ˣ)
  map f := AddCommGrpCat.ofHom
    (Units.map f.unop.left.appTop.hom.toMonoidHom).toAdditive
  map_id U := by
    ext u
    let u' : Additive Γ(U.unop.toEtale.left, ⊤)ˣ := u
    apply congrArg Additive.ofMul
    apply Units.ext
    change (𝟙 U.unop.toEtale.left : U.unop.toEtale.left ⟶ _).appTop.hom
      (u'.toMul : Γ(U.unop.toEtale.left, ⊤)) = (u'.toMul : Γ(U.unop.toEtale.left, ⊤))
    rw [Scheme.Hom.id_appTop]
    rfl
  map_comp {U V W} f g := by
    ext u
    let u' : Additive Γ(U.unop.toEtale.left, ⊤)ˣ := u
    apply congrArg Additive.ofMul
    apply Units.ext
    change (g.unop.left ≫ f.unop.left).appTop.hom (u'.toMul : _) =
      g.unop.left.appTop.hom (f.unop.left.appTop.hom (u'.toMul : _))
    rw [Scheme.Hom.comp_appTop]
    rfl

/-- **The $H$-Equivariant Multiplicative Group Sheaf `𝔾_{m, X}^H`**
(`\label{def:sct-eet-kummer}`). -/
@[expose] def gmEquivEtaleSheaf : Sheaf (equivEtaleTopology H X ρ) AddCommGrpCat.{u} where
  obj := gmEquivEtalePresheaf H X ρ
  property := (isSheaf_equivEtaleTopology_iff_cat H X ρ _).mpr <|
    (Presheaf.isSheaf_of_iso_iff
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext u; rfl) :
        (gmEtaleSheaf X).obj ≅ (forgetActionFunctor H X ρ).op ⋙ gmEquivEtalePresheaf H X ρ)).mp
      (gmEtaleSheaf X).property

/-- Underlying presheaf of `muEquivEtaleSheaf H X ρ n` (`\label{def:sct-eet-kummer}`). -/
@[expose] def muEquivEtalePresheaf (n : ℕ) : (EquivEtaleSite H X ρ)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (Additive (rootsOfUnity n Γ(U.unop.toEtale.left, ⊤)))
  map f := AddCommGrpCat.ofHom
    { toFun := fun u ↦ Additive.ofMul
        ⟨Units.map f.unop.left.appTop.hom.toMonoidHom u.toMul.1, by
          rw [mem_rootsOfUnity, ← map_pow, (mem_rootsOfUnity n _).mp u.toMul.2, map_one]⟩
      map_zero' := Subtype.ext (map_one _)
      map_add' := fun a b ↦ Subtype.ext (map_mul _ _ _) }
  map_id U := by
    ext u
    let u' : Additive (rootsOfUnity n Γ(U.unop.toEtale.left, ⊤)) := u
    apply congrArg Additive.ofMul
    apply Subtype.ext
    apply Units.ext
    change (𝟙 U.unop.toEtale.left : U.unop.toEtale.left ⟶ _).appTop.hom
      (u'.toMul.1 : Γ(U.unop.toEtale.left, ⊤)) = (u'.toMul.1 : Γ(U.unop.toEtale.left, ⊤))
    rw [Scheme.Hom.id_appTop]
    rfl
  map_comp {U V W} f g := by
    ext u
    let u' : Additive (rootsOfUnity n Γ(U.unop.toEtale.left, ⊤)) := u
    apply congrArg Additive.ofMul
    apply Subtype.ext
    apply Units.ext
    change (g.unop.left ≫ f.unop.left).appTop.hom (u'.toMul.1 : _) =
      g.unop.left.appTop.hom (f.unop.left.appTop.hom (u'.toMul.1 : _))
    rw [Scheme.Hom.comp_appTop]
    rfl

/-- **The $H$-Equivariant Roots-of-Unity Sheaf `μ_{n, X}^H`**
(`\label{def:sct-eet-kummer}`). -/
@[expose] def muEquivEtaleSheaf (n : ℕ) : Sheaf (equivEtaleTopology H X ρ) AddCommGrpCat.{u} where
  obj := muEquivEtalePresheaf H X ρ n
  property := (isSheaf_equivEtaleTopology_iff_cat H X ρ _).mpr <|
    (Presheaf.isSheaf_of_iso_iff
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by ext u; rfl) :
        (muEtaleSheaf X n).obj ≅
          (forgetActionFunctor H X ρ).op ⋙ muEquivEtalePresheaf H X ρ n)).mp
      (muEtaleSheaf X n).property

/-- The $H$-equivariant `n`-th power endomorphism `𝔾_{m, X}^H ⟶ 𝔾_{m, X}^H`
(`\label{def:sct-eet-kummer}`). -/
@[expose] def equivEtalePowHom (n : ℕ) :
    gmEquivEtaleSheaf H X ρ ⟶ gmEquivEtaleSheaf H X ρ where
  hom :=
    { app := fun U ↦ AddCommGrpCat.ofHom
        { toFun := fun u ↦ Additive.ofMul (u.toMul ^ n)
          map_zero' := congrArg Additive.ofMul (one_pow n)
          map_add' := fun a b ↦ congrArg Additive.ofMul (mul_pow _ _ n) }
      naturality := fun U V f ↦ by
        ext u
        let u' : Additive Γ(U.unop.toEtale.left, ⊤)ˣ := u
        exact congrArg Additive.ofMul (Units.ext (by
          change (f.unop.left.appTop.hom (u'.toMul : Γ(U.unop.toEtale.left, ⊤))) ^ n =
            f.unop.left.appTop.hom ((u'.toMul : Γ(U.unop.toEtale.left, ⊤)) ^ n)
          exact (map_pow _ _ n).symm)) }

/-- The $H$-equivariant canonical inclusion `μ_{n, X}^H ⟶ 𝔾_{m, X}^H`
(`\label{def:sct-eet-kummer}`). -/
@[expose] def equivEtaleMuToGm (n : ℕ) :
    muEquivEtaleSheaf H X ρ n ⟶ gmEquivEtaleSheaf H X ρ where
  hom :=
    { app := fun U ↦ AddCommGrpCat.ofHom
        { toFun := fun u ↦ Additive.ofMul (u.toMul : Γ(U.unop.toEtale.left, ⊤)ˣ)
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ by
        ext u
        rfl }

/-- Modulus-divisibility transition map `μ_{m, X}^H ⟶ μ_{n, X}^H` for `n ∣ m`
(`\label{def:sct-eet-kummer}`). -/
@[expose] def equivEtaleMuReduce {n m : ℕ} (h : n ∣ m) :
    muEquivEtaleSheaf H X ρ m ⟶ muEquivEtaleSheaf H X ρ n where
  hom :=
    { app := fun U ↦ AddCommGrpCat.ofHom
        { toFun := fun u ↦ Additive.ofMul ⟨u.toMul.1 ^ (m / n), by
            rw [mem_rootsOfUnity, ← pow_mul, Nat.div_mul_cancel h]
            exact (mem_rootsOfUnity m _).mp u.toMul.2⟩
          map_zero' := Subtype.ext (one_pow _)
          map_add' := fun _ _ ↦ Subtype.ext (mul_pow _ _ _) }
      naturality := fun U V f ↦ by
        ext u
        let u' : Additive (rootsOfUnity m Γ(U.unop.toEtale.left, ⊤)) := u
        exact congrArg Additive.ofMul (Subtype.ext (Units.ext (by
          change (f.unop.left.appTop.hom (u'.toMul.1 : Γ(U.unop.toEtale.left, ⊤))) ^ (m / n) =
            f.unop.left.appTop.hom ((u'.toMul.1 : Γ(U.unop.toEtale.left, ⊤)) ^ (m / n))
          exact (map_pow _ _ _).symm))) }

@[reassoc (attr := simp)]
theorem equivEtaleMuToGm_comp_equivEtalePowHom (n : ℕ) :
    equivEtaleMuToGm H X ρ n ≫ equivEtalePowHom H X ρ n = 0 := by
  ext U u
  exact congrArg Additive.ofMul ((mem_rootsOfUnity n _).mp u.toMul.2)

/-- `μ_{n, X}^H` is the kernel of `equivEtalePowHom H X ρ n` in
`Sheaf (equivEtaleTopology H X ρ) AddCommGrpCat` (`\label{thm:sct-eet-kummer}`). -/
def isLimitEquivEtaleMuKernelFork (n : ℕ) :
    IsLimit (KernelFork.ofι (equivEtaleMuToGm H X ρ n)
      (equivEtaleMuToGm_comp_equivEtalePowHom H X ρ n)) :=
  isLimitOfReflects (sheafToPresheaf _ _) <|
    (KernelFork.isLimitMapConeEquiv _ _).symm <|
      evaluationJointlyReflectsLimits _ fun U ↦
        (KernelFork.isLimitMapConeEquiv _ _).symm <|
          KernelFork.IsLimit.ofι _ (KernelFork.map_condition _ _)
            (fun {A} g hg ↦ AddCommGrpCat.ofHom
              { toFun := fun a ↦
                  let ga : Additive Γ(U.unop.toEtale.left, ⊤)ˣ := g a
                  Additive.ofMul ⟨ga.toMul, by
                    change ga.toMul ∈ rootsOfUnity n Γ(U.unop.toEtale.left, ⊤)
                    rw [mem_rootsOfUnity]
                    have hga := ConcreteCategory.congr_hom hg a
                    exact congrArg Additive.toMul hga⟩
                map_zero' := Subtype.ext g.hom.map_zero
                map_add' := fun a b ↦ Subtype.ext (g.hom.map_add a b) })
            (fun _ _ ↦ by ext a; rfl)
            (fun _ _ _ hm ↦ by
              ext a
              have hma := ConcreteCategory.congr_hom hm a
              exact Subtype.ext (congrArg Additive.toMul hma))

instance mono_equivEtaleMuToGm (n : ℕ) : Mono (equivEtaleMuToGm H X ρ n) :=
  mono_of_isLimit_fork (isLimitEquivEtaleMuKernelFork H X ρ n)

/-- **Epimorphism of the $H$-Equivariant `n`-th Power Map** (`\label{thm:sct-eet-kummer}`):
whenever `n` is invertible in `Γ(X, ⊤)`, `equivEtalePowHom H X ρ n` is an epimorphism in
`Sheaf (equivEtaleTopology H X ρ) AddCommGrpCat`. -/
theorem epi_equivEtalePowHom (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤))) :
    Epi (equivEtalePowHom H X ρ n) := by
  have hepiX : Epi (etalePowHom X n) := epi_etalePowHom X n hn
  rw [← CategoryTheory.Sheaf.isLocallySurjective_iff_epi'] at hepiX ⊢
  change Presheaf.IsLocallySurjective (equivEtaleTopology H X ρ) (equivEtalePowHom H X ρ n).hom
  change Presheaf.IsLocallySurjective (smallEtaleTopology X) (etalePowHom X n).hom at hepiX
  rw [Presheaf.isLocallySurjective_iff_whisker_forget] at hepiX ⊢
  refine ⟨fun {U} u ↦ ?_⟩
  let u' : Additive Γ(U.toEtale.left, ⊤)ˣ := u
  have hS := hepiX.imageSieve_mem (U := U.toEtale) u'
  rw [mem_equivEtaleTopology_iff]
  rw [mem_smallEtaleTopology_iff] at hS
  intro x
  obtain ⟨V, ψ, v, ⟨w, hw⟩, hv⟩ := hS x
  let w' : Additive Γ(V.left, ⊤)ˣ := w
  refine ⟨V, ψ, v, ⟨w', ?_⟩, hv⟩
  have hw' : Additive.ofMul (w'.toMul ^ n) =
      Additive.ofMul (Units.map ψ.left.appTop.hom.toMonoidHom u'.toMul) := by
    have hL : (etalePowHom X n).hom.app (op V) w' = Additive.ofMul (w'.toMul ^ n) :=
      etalePowHom_app_apply X n V w'
    have hR : (gmEtaleSheaf X).obj.map ψ.op u' =
        Additive.ofMul (Units.map ψ.left.appTop.hom.toMonoidHom u'.toMul) :=
      gmEtaleSheaf_map_apply X ψ u'
    exact hL.symm.trans (hw.trans hR)
  exact hw'

/-- The $H$-equivariant Kummer short complex `μ_{n, X}^H ⟶ 𝔾_{m, X}^H ⟶ 𝔾_{m, X}^H`
(`\label{def:sct-eet-kummer}`). -/
@[expose] def equivEtaleKummerShortComplex (n : ℕ) :
    ShortComplex (Sheaf (equivEtaleTopology H X ρ) AddCommGrpCat.{u}) :=
  ShortComplex.mk (equivEtaleMuToGm H X ρ n) (equivEtalePowHom H X ρ n)
    (equivEtaleMuToGm_comp_equivEtalePowHom H X ρ n)

/-- **$H$-Equivariant Small Étale Kummer Short Exact Sequence** (`\label{thm:sct-eet-kummer}`):
for every scheme `X`, group action `ρ : H →* Aut X`, and `n : ℕ` invertible in `Γ(X, ⊤)`,
`0 ⟶ μ_{n, X}^H ⟶ 𝔾_{m, X}^H ⟶ 𝔾_{m, X}^H ⟶ 0` is short exact in
`Sheaf (equivEtaleTopology H X ρ) AddCommGrpCat`. -/
theorem shortExact_equivEtaleKummerSequence (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤))) :
    (equivEtaleKummerShortComplex H X ρ n).ShortExact := by
  have : Epi (equivEtalePowHom H X ρ n) := epi_equivEtalePowHom H X ρ n hn
  exact
    { exact := ShortComplex.exact_of_f_is_kernel _ (isLimitEquivEtaleMuKernelFork H X ρ n)
      mono_f := mono_equivEtaleMuToGm H X ρ n
      epi_g := this }

/-- **$H$-Equivariant Étale Kummer Connecting Homomorphism** (`\label{def:sct-eet-kummer-delta}`):
`δ_q : H^q_H(X_ét, 𝔾_m) →+ H^{q+1}_H(X_ét, μ_n)`. -/
@[expose]
def equivEtaleKummerDelta
    [HasExt.{w} (Sheaf (equivEtaleTopology H X ρ) AddCommGrpCat.{u})]
    (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤))) (q : ℕ) :
    Sheaf.H (gmEquivEtaleSheaf H X ρ) q →+ Sheaf.H (muEquivEtaleSheaf H X ρ n) (q + 1) :=
  Sheaf.H.δ (shortExact_equivEtaleKummerSequence H X ρ n hn) q (q + 1) rfl

/-- Exactness of the $H$-equivariant Kummer long exact sequence
(`\label{thm:sct-eet-kummer-delta}`). -/
theorem exact_equivEtaleKummer_longSequence
    [HasExt.{w} (Sheaf (equivEtaleTopology H X ρ) AddCommGrpCat.{u})]
    (n : ℕ) (hn : IsUnit (n : Γ(X, ⊤))) (q : ℕ) :
    Function.Exact (Sheaf.H.map (equivEtalePowHom H X ρ n) q)
        (equivEtaleKummerDelta H X ρ n hn q) ∧
      Function.Exact (equivEtaleKummerDelta H X ρ n hn q)
        (Sheaf.H.map (equivEtaleMuToGm H X ρ n) (q + 1)) :=
  ⟨Sheaf.H.exact_map_δ (shortExact_equivEtaleKummerSequence H X ρ n hn) q (q + 1) rfl,
   Sheaf.H.exact_δ_map (shortExact_equivEtaleKummerSequence H X ρ n hn) q (q + 1) rfl⟩

end EquivariantKummer

/-! ### 4. Concrete Ground Witness (`R = ℤ[1/5]`, `N = 28`, `n = 25`) -/

section GroundWitness

/-- **Concrete Ground Witness (`R = ℤ[1/5]`, `N = 28`, `n = 25`)** (`\label{prop:sct-eet-ground}`):
certifies the continuous $\mathrm{GL}_{28}(\mathbb{Z}[1/5])$-equivariant projective-space
projection site functor and the exact $\mathrm{GL}_{28}(\mathbb{Z}[1/5])$-equivariant Kummer
short exact sequence on $\mathbb{P}^{27}_{\mathbb{Z}[1/5]}$ at modulus `25`. -/
theorem ground_equivEtaleTopos :
    let R := Localization.Away (5 : ℤ)
    (equivProjToSpecFunctor R 28).IsContinuous
      (equivEtaleTopology (GL (Fin 28) R) (Spec (.of R)) 1)
      (equivEtaleTopology (GL (Fin 28) R) (projSpaceScheme R 28) (glProjAction R 28)) ∧
    (equivEtaleKummerShortComplex (GL (Fin 28) R) (projSpaceScheme R 28)
      (glProjAction R 28) 25).ShortExact := by
  let R := Localization.Away (5 : ℤ)
  have h5R : IsUnit ((5 : ℕ) : R) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := R) (5 : ℤ)
    simpa using h
  have h25R : IsUnit ((25 : ℕ) : R) := by
    have hpow : ((25 : ℕ) : R) = ((5 : ℕ) : R) ^ 2 := by norm_num
    rw [hpow]
    exact h5R.pow 2
  have h25P : IsUnit ((25 : ℕ) : Γ(projSpaceScheme R 28, ⊤)) := by
    let φ : R →+* Γ(projSpaceScheme R 28, ⊤) :=
      ((Scheme.ΓSpecIso (.of R)).inv ≫ (projSpaceToSpec R 28).appTop).hom
    simpa only [map_natCast] using h25R.map φ
  exact ⟨isContinuous_equivProjToSpecFunctor R 28,
    shortExact_equivEtaleKummerSequence (GL (Fin 28) R) (projSpaceScheme R 28)
      (glProjAction R 28) 25 h25P⟩

end GroundWitness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.EquivEtaleTopos
