module

public import PaperLib.AlgebraicGeometry.Differential.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import TauCeti.AlgebraicGeometry.Modules.Pullback.ResidueField

import TauCeti.RingTheory.Derivation.Localization

/-!
# Base Change, Scheme-Theoretic Fibers, and Fiber-Product Relative Differentials

This module constructs the functoriality, projection, and square base-change morphisms on sheaves
of relative Kähler differentials `AlgebraicGeometry.Scheme.Hom.differentials` (`Ω_{X/S}`), proves
that relative differentials commute with arbitrary Cartesian base change of schemes, deduces
identifications for scheme-theoretic and residue-field fibers of `Ω_{X/S}`, and establishes the
biproduct decomposition `p₁^* Ω_{X/S} ⊞ p₂^* Ω_{Y/S} ≅ Ω_{X ×_S Y / S}` on fiber products.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.Derivation.congr` and
  `AlgebraicGeometry.Scheme.Hom.differentialsCongr`: congruence of relative derivations and
  differentials along `f₁ = f₂`, characterized directly on differentials without `eqToHom`.
* `AlgebraicGeometry.Scheme.Hom.Derivation.ofComp`,
  `AlgebraicGeometry.Scheme.Hom.differentialsProj`,
  `AlgebraicGeometry.Scheme.Hom.differentialsPushforwardHom`,
  `AlgebraicGeometry.Scheme.Hom.differentialsBaseChange`,
  `AlgebraicGeometry.Scheme.Hom.differentialsPullback`,
  `AlgebraicGeometry.Scheme.Hom.differentialsPullback_comp_differentialsProj`,
  `AlgebraicGeometry.Scheme.Hom.differentialsBaseChange_eq_comp`,
  `AlgebraicGeometry.Scheme.Hom.differentialsBaseChange_congr_top`, and
  `AlgebraicGeometry.Scheme.Hom.differentialsBaseChange_paste_horiz`: relative projection `π_{f,g}`,
  pullback `ψ_{f,g}`, and square base-change morphism `β_{f,g,f',g'}` with vanishing composite,
  factorization, and horizontal pasting coherence.
* `AlgebraicGeometry.Scheme.Hom.isIso_differentialsBaseChange_of_isOpenImmersion`,
  `AlgebraicGeometry.Scheme.Hom.isIso_differentialsBaseChange`,
  `AlgebraicGeometry.Scheme.Hom.differentialsBaseChangeIso`,
  `AlgebraicGeometry.Scheme.Hom.differentialsPullbackSndIso`, and
  `AlgebraicGeometry.Scheme.Hom.differentialsPullbackFstIso`: Cartesian base-change isomorphism.
* `AlgebraicGeometry.Scheme.Hom.differentialsFiberIso` and
  `AlgebraicGeometry.Scheme.Hom.differentialsResidueFieldFiberEquiv`: scheme-theoretic and
  residue-field fiber identifications.
* `AlgebraicGeometry.Scheme.Hom.differentialsIsPullbackBiprodIso`,
  `AlgebraicGeometry.Scheme.Hom.differentialsPullbackBiprodIso`,
  `AlgebraicGeometry.Scheme.Hom.nontrivial_sections_pullback_of_retraction`,
  `AlgebraicGeometry.Scheme.Hom.nontrivial_sections_pullback_summands_affineLine_int`,
  `AlgebraicGeometry.Scheme.Hom.exists_independent_sections_differentials_pullback_affineLine_int`,
  `AlgebraicGeometry.Scheme.Hom.nontrivial_sections_differentials_pullback_affineLine_int`, and
  `AlgebraicGeometry.Scheme.Hom.subsingleton_sections_differentials_pullback_id_spec_int`:
  biproduct decomposition of relative differentials on fiber products and non-vacuity witnesses.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Hom

universe u

noncomputable section

/-! ### Part 1: Congruence, pullback, projection, and square base-change morphisms -/

namespace Derivation

/-- Transport a relative derivation along an equality `f₁ = f₂` of scheme morphisms without
changing its underlying additive maps on opens. -/
def congr {X S : Scheme.{u}} {f₁ f₂ : X ⟶ S} (h : f₁ = f₂) {M : X.Modules}
    (D : f₂.Derivation M) : f₁.Derivation M where
  d {U} := D.d (U := U.unop)
  d_mul a b := D.d_mul a b
  d_map i a := D.d_map i.unop a
  d_app {V} s := by
    change D.d (f₁.app V.unop s) = 0
    have he : f₁ ⁻¹ᵁ V.unop ≤ f₂ ⁻¹ᵁ V.unop := by rw [h]
    have happ : f₁.app V.unop s = f₂.appLE V.unop (f₁ ⁻¹ᵁ V.unop) he s := by
      subst h; rw [Scheme.Hom.appLE_eq_app]
    rw [happ, D.d_appLE]

/-- Transporting a relative derivation along `f₁ = f₂` preserves its action on sections. -/
@[simp, grind =]
lemma congr_d {X S : Scheme.{u}} {f₁ f₂ : X ⟶ S} (h : f₁ = f₂) {M : X.Modules}
    (D : f₂.Derivation M) {U : X.Opens} (a : Γ(X, U)) : (congr h D).d a = D.d a := by rfl

/-- View a `Y`-derivation along `f : X ⟶ Y` as an `S`-derivation along `f ≫ g : X ⟶ S`. -/
def ofComp {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) {M : X.Modules}
    (D : f.Derivation M) : (f ≫ g).Derivation M where
  d {U} := D.d (U := U.unop)
  d_mul a b := D.d_mul a b
  d_map i a := D.d_map i.unop a
  d_app {W} s := by
    change D.d ((f ≫ g).app W.unop s) = 0
    have he : (f ≫ g) ⁻¹ᵁ W.unop ≤ f ⁻¹ᵁ (g ⁻¹ᵁ W.unop) := le_rfl
    have happ : (f ≫ g).app W.unop s =
        f.appLE (g ⁻¹ᵁ W.unop) ((f ≫ g) ⁻¹ᵁ W.unop) he (g.app W.unop s) := by
      rw [← Scheme.Hom.appLE_eq_app, Scheme.Hom.comp_appLE, CommRingCat.comp_apply]
    rw [happ, D.d_appLE]

/-- Viewing a `Y`-derivation along `f` as an `S`-derivation along `f ≫ g` preserves its action on
sections. -/
@[simp, grind =]
lemma ofComp_d {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) {M : X.Modules}
    (D : f.Derivation M) {U : X.Opens} (a : Γ(X, U)) : (ofComp f g D).d a = D.d a := by rfl

end Derivation

section Congr

variable {X S : Scheme.{u}} {f₁ f₂ f₃ : X ⟶ S}

/-- Canonical congruence isomorphism `f₁.differentials ≅ f₂.differentials` associated to an
equality `h : f₁ = f₂` of scheme morphisms, constructed from universal derivations so that its
action on differentials reduces directly without `eqToHom`. -/
def differentialsCongr (h : f₁ = f₂) : f₁.differentials ≅ f₂.differentials where
  hom := (f₁.differentialsHomEquiv f₂.differentials).symm
    (Derivation.congr h f₂.universalDerivation)
  inv := (f₂.differentialsHomEquiv f₁.differentials).symm
    (Derivation.congr h.symm f₁.universalDerivation)
  hom_inv_id := by ext U a; simp
  inv_hom_id := by ext U a; simp

/-- Definitional unfolding of `(differentialsCongr h).hom`. -/
lemma differentialsCongr_hom_def (h : f₁ = f₂) :
    (differentialsCongr h).hom = (f₁.differentialsHomEquiv f₂.differentials).symm
      (Derivation.congr h f₂.universalDerivation) := by rfl

/-- Definitional unfolding of `(differentialsCongr h).inv`. -/
lemma differentialsCongr_inv_def (h : f₁ = f₂) :
    (differentialsCongr h).inv = (f₂.differentialsHomEquiv f₁.differentials).symm
      (Derivation.congr h.symm f₁.universalDerivation) := by rfl

/-- On universal differentials, `(differentialsCongr h).hom` sends `d_{f₁}(a)` to `d_{f₂}(a)`. -/
@[simp, grind =]
lemma differentialsCongr_hom_app_d (h : f₁ = f₂) {U : X.Opens} (a : Γ(X, U)) :
    (differentialsCongr h).hom.app U (f₁.universalDerivation.d a) =
      f₂.universalDerivation.d a := by
  rw [differentialsCongr_hom_def, differentialsHomEquiv_symm_app_d, Derivation.congr_d]

/-- On universal differentials, `(differentialsCongr h).inv` sends `d_{f₂}(a)` to `d_{f₁}(a)`. -/
@[simp, grind =]
lemma differentialsCongr_inv_app_d (h : f₁ = f₂) {U : X.Opens} (a : Γ(X, U)) :
    (differentialsCongr h).inv.app U (f₂.universalDerivation.d a) =
      f₁.universalDerivation.d a := by
  rw [differentialsCongr_inv_def, differentialsHomEquiv_symm_app_d, Derivation.congr_d]

/-- Congruence along `rfl : f = f` is the identity isomorphism on `f.differentials`. -/
@[simp, grind =]
lemma differentialsCongr_refl (f : X ⟶ S) :
    differentialsCongr (rfl : f = f) = Iso.refl f.differentials := by ext U a; simp

/-- The inverse of `differentialsCongr h` is `differentialsCongr h.symm`. -/
@[simp, grind =]
lemma differentialsCongr_symm (h : f₁ = f₂) :
    (differentialsCongr h).symm = differentialsCongr h.symm := by ext U a; simp

/-- Composing congruence morphisms along `f₁ = f₂` and `f₂ = f₃` agrees with congruence along
`h₁.trans h₂`. -/
@[simp, reassoc, grind =]
lemma differentialsCongr_trans (h₁ : f₁ = f₂) (h₂ : f₂ = f₃) :
    (differentialsCongr h₁).hom ≫ (differentialsCongr h₂).hom =
      (differentialsCongr (h₁.trans h₂)).hom := by ext U a; simp

end Congr

section Proj

variable {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)

/-- The canonical relative projection `π_{f,g} : Ω_{X/S} ⟶ Ω_{X/Y}` associated to composable
scheme morphisms `f : X ⟶ Y` and `g : Y ⟶ S`, characterized by sending `d_{X/S}(a)` to
`d_{X/Y}(a)`. -/
def differentialsProj : (f ≫ g).differentials ⟶ f.differentials :=
  ((f ≫ g).differentialsHomEquiv f.differentials).symm
    (Derivation.ofComp f g f.universalDerivation)

/-- Definitional unfolding of `differentialsProj f g`. -/
lemma differentialsProj_def :
    differentialsProj f g = ((f ≫ g).differentialsHomEquiv f.differentials).symm
      (Derivation.ofComp f g f.universalDerivation) := by rfl

/-- On universal differentials, `differentialsProj f g` sends `d_{f ≫ g}(a)` to `d_f(a)`. -/
@[simp, grind =]
lemma differentialsProj_app_d {U : X.Opens} (a : Γ(X, U)) :
    (differentialsProj f g).app U ((f ≫ g).universalDerivation.d a) =
      f.universalDerivation.d a := by
  rw [differentialsProj_def, differentialsHomEquiv_symm_app_d, Derivation.ofComp_d]

end Proj

section SquareBaseChange

variable {X S X' S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}

/-- Pushforward form of the canonical base-change morphism of relative differentials across a
commutative square `g' ≫ f = f' ≫ g`, sending `d_{X/S}(a)` over `U` to `d_{X'/S'}((g')^♯_U(a))`. -/
def differentialsPushforwardHom (hsq : g' ≫ f = f' ≫ g) :
    f.differentials ⟶ (Scheme.Modules.pushforward g').obj f'.differentials :=
  (f.differentialsHomEquiv _).symm (Derivation.pushforward hsq f'.universalDerivation)

/-- Definitional unfolding of `differentialsPushforwardHom hsq`. -/
lemma differentialsPushforwardHom_def (hsq : g' ≫ f = f' ≫ g) :
    differentialsPushforwardHom hsq =
      (f.differentialsHomEquiv _).symm (Derivation.pushforward hsq f'.universalDerivation) := by
  rfl

private lemma differentialsPushforwardHom_app_d_raw (hsq : g' ≫ f = f' ≫ g)
    {U : X.Opens} (a : Γ(X, U)) :
    (differentialsPushforwardHom hsq).app U (f.universalDerivation.d a) =
      f'.universalDerivation.d (g'.app U a) := by
  rw [differentialsPushforwardHom_def, differentialsHomEquiv_symm_app_d, Derivation.pushforward_d]

/-- On universal differentials, `differentialsPushforwardHom hsq` sends `d_f(a)` to
`d_{f'}((g')^♯_U(a))`. -/
@[simp, grind =]
lemma differentialsPushforwardHom_app_d (hsq : g' ≫ f = f' ≫ g) {U : X.Opens} (a : Γ(X, U)) :
    dsimp% only [Scheme.Modules.pushforward_obj_obj]
      ((differentialsPushforwardHom hsq).app U (f.universalDerivation.d a) =
        f'.universalDerivation.d (g'.app U a)) :=
  differentialsPushforwardHom_app_d_raw hsq a

/-- The canonical base-change morphism `β_{f,g,f',g'} : (g')^* Ω_{X/S} ⟶ Ω_{X'/S'}` of
`𝒪_{X'}`-modules associated to a commutative square `g' ≫ f = f' ≫ g`, obtained as the left adjunct
of `differentialsPushforwardHom hsq` under `(g')^* ⊣ g'_*`. -/
def differentialsBaseChange (hsq : g' ≫ f = f' ≫ g) :
    (Scheme.Modules.pullback g').obj f.differentials ⟶ f'.differentials :=
  ((Scheme.Modules.pullbackPushforwardAdjunction g').homEquiv
    f.differentials f'.differentials).symm (differentialsPushforwardHom hsq)

/-- Definitional unfolding of `differentialsBaseChange hsq`. -/
lemma differentialsBaseChange_def (hsq : g' ≫ f = f' ≫ g) :
    differentialsBaseChange hsq =
      ((Scheme.Modules.pullbackPushforwardAdjunction g').homEquiv
        f.differentials f'.differentials).symm (differentialsPushforwardHom hsq) := by rfl

/-- The right adjunct of `differentialsBaseChange hsq` under `(g')^* ⊣ g'_*` is
`differentialsPushforwardHom hsq`. -/
@[simp, grind =]
lemma pullbackPushforwardAdjunction_homEquiv_differentialsBaseChange (hsq : g' ≫ f = f' ≫ g) :
    (Scheme.Modules.pullbackPushforwardAdjunction g').homEquiv
      f.differentials f'.differentials (differentialsBaseChange hsq) =
      differentialsPushforwardHom hsq := by
  rw [differentialsBaseChange_def, Equiv.apply_symm_apply]

/-- Over `g' ⁻¹ᵁ U`, `differentialsBaseChange hsq` maps the pulled-back universal differential of
`a` to `d_{f'}((g')^♯_U(a))`. -/
@[simp, grind =]
lemma differentialsBaseChange_app_pullbackSections_d (hsq : g' ≫ f = f' ≫ g)
    (U : X.Opens) (a : Γ(X, U)) :
    (differentialsBaseChange hsq).app (g' ⁻¹ᵁ U)
      (g'.pullbackSections f.differentials U (f.universalDerivation.d a)) =
      f'.universalDerivation.d (g'.app U a) := by
  rw [g'.pullbackSections_apply]
  have h := congrArg (fun φ ↦ φ.app U (f.universalDerivation.d a))
    (pullbackPushforwardAdjunction_homEquiv_differentialsBaseChange hsq)
  simp only [Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforward_map_app, differentialsPushforwardHom_app_d_raw] at h
  exact (ConcreteCategory.comp_apply _ _ _).symm.trans h

/-- Over any open `W ≤ g' ⁻¹ᵁ U`, `differentialsBaseChange hsq` maps the restricted pulled-back
universal differential of `a` to `d_{f'}(g'.appLE U W hW a)`. -/
@[simp, grind =]
lemma differentialsBaseChange_app_pullbackSectionsLE_d (hsq : g' ≫ f = f' ≫ g)
    (U : X.Opens) (W : X'.Opens) (hW : W ≤ g' ⁻¹ᵁ U) (a : Γ(X, U)) :
    (differentialsBaseChange hsq).app W
      (g'.pullbackSectionsLE f.differentials U W hW (f.universalDerivation.d a)) =
      f'.universalDerivation.d (g'.appLE U W hW a) := by
  rw [Scheme.Hom.pullbackSectionsLE_apply]
  have hn := PresheafOfModules.naturality_apply (differentialsBaseChange hsq).val (homOfLE hW).op
    (g'.pullbackSections f.differentials U (f.universalDerivation.d a))
  refine hn.trans ?_
  change f'.differentials.presheaf.map (homOfLE hW).op
      ((differentialsBaseChange hsq).app (g' ⁻¹ᵁ U)
        (g'.pullbackSections f.differentials U (f.universalDerivation.d a))) = _
  rw [differentialsBaseChange_app_pullbackSections_d, ← f'.universalDerivation.d_map]
  rfl

/-- Two morphisms out of `(Scheme.Modules.pullback g').obj f.differentials` coincide as soon as
they agree on pulled-back universal differentials `g'.pullbackSections _ U (d a)`. -/
theorem pullback_differentials_hom_ext {N : X'.Modules}
    {φ₁ φ₂ : (Scheme.Modules.pullback g').obj f.differentials ⟶ N}
    (h : ∀ (U : X.Opens) (a : Γ(X, U)),
      φ₁.app (g' ⁻¹ᵁ U) (g'.pullbackSections f.differentials U (f.universalDerivation.d a)) =
        φ₂.app (g' ⁻¹ᵁ U) (g'.pullbackSections f.differentials U (f.universalDerivation.d a))) :
    φ₁ = φ₂ := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g').homEquiv _ _).injective
  apply f.differentials_hom_ext
  intro U a
  simp only [Adjunction.homEquiv_unit, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforward_map_app]
  have h' := h U a; rw [g'.pullbackSections_apply] at h'
  exact (ConcreteCategory.comp_apply _ _ _).trans
    (h'.trans (ConcreteCategory.comp_apply _ _ _).symm)

end SquareBaseChange

section Pullback

variable {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)

/-- The canonical pullback morphism `ψ_{f,g} : f^* Ω_{Y/S} ⟶ Ω_{X/S}` associated to composable
scheme morphisms `f : X ⟶ Y` and `g : Y ⟶ S`, sending `f^*(d_{Y/S}(b))` to `d_{X/S}(f^♯(b))`. -/
def differentialsPullback :
    (Scheme.Modules.pullback f).obj g.differentials ⟶ (f ≫ g).differentials :=
  differentialsBaseChange (Category.comp_id (f ≫ g)).symm

/-- Definitional unfolding of `differentialsPullback f g` as a square base-change morphism. -/
lemma differentialsPullback_def :
    differentialsPullback f g = differentialsBaseChange (Category.comp_id (f ≫ g)).symm := by rfl

/-- The right adjunct of `differentialsPullback f g` under `f^* ⊣ f_*` is the corresponding
`differentialsPushforwardHom`. -/
@[simp, grind =]
lemma pullbackPushforwardAdjunction_homEquiv_differentialsPullback :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
      g.differentials (f ≫ g).differentials (differentialsPullback f g) =
      differentialsPushforwardHom (Category.comp_id (f ≫ g)).symm := by
  rw [differentialsPullback_def, pullbackPushforwardAdjunction_homEquiv_differentialsBaseChange]

/-- Evaluating the right adjunct of `differentialsPullback f g` on `d_g(b)` yields
`d_{f ≫ g}(f^♯_V(b))`. -/
@[grind =]
lemma pullbackPushforwardAdjunction_homEquiv_differentialsPullback_app_d
    {V : Y.Opens} (b : Γ(Y, V)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
      g.differentials (f ≫ g).differentials (differentialsPullback f g)).app V
      (g.universalDerivation.d b) = (f ≫ g).universalDerivation.d (f.app V b) := by
  rw [pullbackPushforwardAdjunction_homEquiv_differentialsPullback,
    differentialsPushforwardHom_app_d_raw]

/-- Over `f ⁻¹ᵁ V`, `differentialsPullback f g` maps the pulled-back universal differential of `b`
to `d_{f ≫ g}(f^♯_V(b))`. -/
@[simp, grind =]
lemma differentialsPullback_app_pullbackSections_d (V : Y.Opens) (b : Γ(Y, V)) :
    (differentialsPullback f g).app (f ⁻¹ᵁ V)
      (f.pullbackSections g.differentials V (g.universalDerivation.d b)) =
      (f ≫ g).universalDerivation.d (f.app V b) := by
  rw [differentialsPullback_def, differentialsBaseChange_app_pullbackSections_d]

/-- Over any open `U ≤ f ⁻¹ᵁ V`, `differentialsPullback f g` maps the restricted pulled-back
universal differential of `b` to `d_{f ≫ g}(f.appLE V U hU b)`. -/
@[simp, grind =]
lemma differentialsPullback_app_pullbackSectionsLE_d
    (V : Y.Opens) (U : X.Opens) (hU : U ≤ f ⁻¹ᵁ V) (b : Γ(Y, V)) :
    (differentialsPullback f g).app U
      (f.pullbackSectionsLE g.differentials V U hU (g.universalDerivation.d b)) =
      (f ≫ g).universalDerivation.d (f.appLE V U hU b) := by
  rw [differentialsPullback_def, differentialsBaseChange_app_pullbackSectionsLE_d]

end Pullback

section Factorization

/-- Factorization of the base-change morphism `β_{f,g,f',g'} : (g')^* Ω_{X/S} ⟶ Ω_{X'/S'}` as the
canonical pullback `ψ_{g',f}` followed by congruence along `g' ≫ f = f' ≫ g` and the relative
projection `π_{f',g}`. -/
@[reassoc]
theorem differentialsBaseChange_eq_comp {X S X' S' : Scheme.{u}}
    {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X} (hsq : g' ≫ f = f' ≫ g) :
    differentialsBaseChange hsq =
      differentialsPullback g' f ≫ (differentialsCongr hsq).hom ≫ differentialsProj f' g := by
  apply pullback_differentials_hom_ext; intro U a; simp

/-- Compatibility of `differentialsBaseChange` with replacing the top morphism `g'` by an equal
morphism along `Scheme.Modules.pullbackCongr`. -/
@[reassoc]
theorem differentialsBaseChange_congr_top {X S X' S' : Scheme.{u}} {f : X ⟶ S}
    {g₁ g₂ : S' ⟶ S} {f' : X' ⟶ S'} {g'₁ g'₂ : X' ⟶ X} (hg' : g'₁ = g'₂)
    (hsq₁ : g'₁ ≫ f = f' ≫ g₁) (hsq₂ : g'₂ ≫ f = f' ≫ g₂) :
    (Scheme.Modules.pullbackCongr hg').hom.app f.differentials ≫ differentialsBaseChange hsq₂ =
      differentialsBaseChange hsq₁ := by
  subst hg'
  apply pullback_differentials_hom_ext
  intro U a
  have h1 := g'₁.pullbackSectionsLE_congr f.differentials U (g'₁ ⁻¹ᵁ U) le_rfl (rfl : g'₁ = g'₁)
    (f.universalDerivation.d a)
  rw [Scheme.Hom.pullbackSectionsLE_self] at h1
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, h1,
    differentialsBaseChange_app_pullbackSections_d, differentialsBaseChange_app_pullbackSections_d]

/-- Horizontal pasting coherence for `differentialsBaseChange`: across adjacent commutative squares
`g'₂ ≫ f = f' ≫ g₂` and `g'₁ ≫ f' = f'' ≫ g₁`, the composite base-change morphism agrees with the
pullback of the right base-change morphism followed by the left base-change morphism. -/
@[reassoc]
theorem differentialsBaseChange_paste_horiz {X S X' S' X'' S'' : Scheme.{u}}
    {f : X ⟶ S} {g₂ : S' ⟶ S} {g₁ : S'' ⟶ S'} {f' : X' ⟶ S'} {f'' : X'' ⟶ S''}
    {g'₂ : X' ⟶ X} {g'₁ : X'' ⟶ X'} (hsq₂ : g'₂ ≫ f = f' ≫ g₂) (hsq₁ : g'₁ ≫ f' = f'' ≫ g₁)
    (hsq : (g'₁ ≫ g'₂) ≫ f = f'' ≫ (g₁ ≫ g₂)) :
    (Scheme.Modules.pullbackComp g'₁ g'₂).hom.app f.differentials ≫ differentialsBaseChange hsq =
      (Scheme.Modules.pullback g'₁).map (differentialsBaseChange hsq₂) ≫
        differentialsBaseChange hsq₁ := by
  rw [← cancel_epi ((Scheme.Modules.pullbackComp g'₁ g'₂).inv.app f.differentials),
    Iso.inv_hom_id_app_assoc]
  apply pullback_differentials_hom_ext
  intro U a
  simp only [Scheme.Modules.Hom.comp_app, differentialsBaseChange_app_pullbackSections_d]
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    g'₂.pullbackSections_comp f.differentials U g'₁ (f.universalDerivation.d a)]
  symm
  have hnat := g'₁.pullbackSections_naturality ((Scheme.Modules.pullback g'₂).obj f.differentials)
    (g'₂ ⁻¹ᵁ U) (differentialsBaseChange hsq₂)
    (g'₂.pullbackSections f.differentials U (f.universalDerivation.d a))
  refine (congrArg ((differentialsBaseChange hsq₁).app ((g'₁ ≫ g'₂) ⁻¹ᵁ U)) hnat).trans ?_
  rw [differentialsBaseChange_app_pullbackSections_d]
  exact differentialsBaseChange_app_pullbackSections_d hsq₁ (g'₂ ⁻¹ᵁ U) (g'₂.app U a)

end Factorization

/-! ### Part 2: Cartesian base-change isomorphism -/

section CartesianBaseChange

/-- When `g'` and `g` are open immersions, `differentialsBaseChange hsq` is an isomorphism of
`𝒪_{X'}`-modules for any commutative square `g' ≫ f = f' ≫ g`. -/
theorem isIso_differentialsBaseChange_of_isOpenImmersion {X S X' S' : Scheme.{u}}
    {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}
    [IsOpenImmersion g'] [IsOpenImmersion g] (hsq : g' ≫ f = f' ≫ g) :
    IsIso (differentialsBaseChange hsq) := by
  let e : (Scheme.Modules.pullback g').obj f.differentials ≅ f'.differentials :=
    ((Scheme.Modules.restrictFunctorIsoPullback g').app f.differentials).symm ≪≫
      differentialsRestrictIso hsq
  suffices differentialsBaseChange hsq = e.hom by rw [this]; infer_instance
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g').homEquiv _ _).injective
  rw [pullbackPushforwardAdjunction_homEquiv_differentialsBaseChange]
  apply f.differentials_hom_ext
  intro W a
  have hunit : (Scheme.Modules.restrictAdjunction g').unit.app f.differentials ≫
      (Scheme.Modules.pushforward g').map
        ((Scheme.Modules.restrictFunctorIsoPullback g').hom.app f.differentials) =
      (Scheme.Modules.pullbackPushforwardAdjunction g').unit.app f.differentials :=
    Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction g')
      (Scheme.Modules.pullbackPushforwardAdjunction g') f.differentials
  have he : (Scheme.Modules.pullbackPushforwardAdjunction g').homEquiv _ _ e.hom =
      (Scheme.Modules.restrictAdjunction g').unit.app f.differentials ≫
        (Scheme.Modules.pushforward g').map (differentialsRestrictIso hsq).hom := by
    rw [Adjunction.homEquiv_unit]
    dsimp only [e, Iso.trans_hom, Iso.symm_hom, Iso.app_inv]
    rw [Functor.map_comp, ← hunit]
    simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp]
  rw [differentialsPushforwardHom_app_d_raw, he]
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.restrictAdjunction_unit_app_app]
  refine Eq.trans ?_ (ConcreteCategory.comp_apply _ _ _).symm
  change f'.universalDerivation.d (g'.app W a) =
    (differentialsRestrictIso hsq).hom.app (g' ⁻¹ᵁ W)
      (f.differentials.presheaf.map (homOfLE (g'.image_preimage_le W)).op
        (f.universalDerivation.d a))
  rw [← f.universalDerivation.d_map (homOfLE (g'.image_preimage_le W)) a,
    differentialsRestrictIso_hom_app_d, g'.appIso_hom', ← CommRingCat.comp_apply,
    Scheme.Hom.map_appLE, Scheme.Hom.appLE_eq_app]

private lemma isIso_differentialsBaseChange_of_isAffine {X S X' S' : Scheme.{u}}
    {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}
    [IsAffine X] [IsAffine S] [IsAffine S'] (H : IsPullback g' f' f g) :
    IsIso (differentialsBaseChange H.w) := by
  have : IsAffine X' := IsAffine.of_isPullback H
  refine Scheme.Modules.isIso_of_bijective_sectionsFunctor_map_top (differentialsBaseChange H.w) ?_
  let hS := isAffineOpen_top S
  let hS' : IsAffineOpen (g ⁻¹ᵁ (⊤ : S.Opens)) := isAffineOpen_top S'
  let hX : IsAffineOpen (f ⁻¹ᵁ (⊤ : S.Opens)) := isAffineOpen_top X
  let T : X'.Opens := g' ⁻¹ᵁ (f ⁻¹ᵁ ⊤)
  let hX' : IsAffineOpen T := isAffineOpen_top X'
  let R := Γ(S, ⊤); let R' := Γ(S', g ⁻¹ᵁ ⊤); let A := Γ(X, f ⁻¹ᵁ ⊤); let B := Γ(X', T)
  let _ : Algebra R R' := (g.appLE ⊤ (g ⁻¹ᵁ ⊤) le_rfl).hom.toAlgebra
  let _ : Algebra R A := (f.appLE ⊤ (f ⁻¹ᵁ ⊤) le_rfl).hom.toAlgebra
  let _ : Algebra A B := (g'.app (f ⁻¹ᵁ ⊤)).hom.toAlgebra
  let _ : Algebra R' B := (f'.appLE (g ⁻¹ᵁ ⊤) T le_top).hom.toAlgebra
  let _ : Algebra R B := (f.appLE ⊤ (f ⁻¹ᵁ ⊤) le_rfl ≫ g'.app (f ⁻¹ᵁ ⊤)).hom.toAlgebra
  have _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  have hf' : f'.appLE (g ⁻¹ᵁ ⊤) T le_top = f'.appTop := Scheme.Hom.appLE_eq_app f'
  have hcomm : f.appLE ⊤ (f ⁻¹ᵁ ⊤) le_rfl ≫ g'.app (f ⁻¹ᵁ ⊤) =
      g.appLE ⊤ (g ⁻¹ᵁ ⊤) le_rfl ≫ f'.appLE (g ⁻¹ᵁ ⊤) T le_top := by
    rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.appLE_eq_app, hf']
    change f.appTop ≫ g'.appTop = g.appTop ≫ f'.appTop
    rw [← Scheme.Hom.comp_appTop, H.w, Scheme.Hom.comp_appTop]
  have _ : IsScalarTower R R' B :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hcomm)
  have hpush_cat : IsPushout (g.appLE ⊤ (g ⁻¹ᵁ ⊤) le_rfl) (f.appLE ⊤ (f ⁻¹ᵁ ⊤) le_rfl)
      (f'.appLE (g ⁻¹ᵁ ⊤) T le_top) (g'.app (f ⁻¹ᵁ ⊤)) := by
    rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.appLE_eq_app, hf']
    exact (isPushout_appTop_of_isPullback H).flip
  have _ : Algebra.IsPushout R R' A B := CommRingCat.isPushout_iff_isPushout.mp hpush_cat
  let eK : B ⊗[A] Ω[A⁄R] ≃ₗ[B] Ω[B⁄R'] := KaehlerDifferential.tensorKaehlerEquiv R R' A B
  let eX : Ω[A⁄R] ≃ₗ[A] Γ(f.differentials, f ⁻¹ᵁ ⊤) :=
    differentialsAppLEEquiv f hS hX le_rfl
  let eX' : Ω[B⁄R'] ≃ₗ[B] Γ(f'.differentials, T) :=
    differentialsAppLEEquiv f' hS' hX' le_top
  let ePull : B ⊗[A] Γ(f.differentials, f ⁻¹ᵁ ⊤) ≃ₗ[B]
      Γ((Scheme.Modules.pullback g').obj f.differentials, T) :=
    g'.pullbackSectionsEquiv f.differentials hX hX'
  let eSrc := (eX.baseChange A B).trans ePull
  let eTgt := eK.trans eX'
  let βTop : Γ((Scheme.Modules.pullback g').obj f.differentials, T) →ₗ[B]
      Γ(f'.differentials, T) :=
    { toFun := (differentialsBaseChange H.w).app T
      map_add' := map_add _
      map_smul' := fun b m ↦ (differentialsBaseChange H.w).app_smul b m }
  suffices ∀ t : B ⊗[A] Ω[A⁄R], βTop (eSrc t) = eTgt t by
    have hfn : (((Scheme.Modules.sectionsFunctor ⊤).map (differentialsBaseChange H.w)).hom :
        _ → _) = βTop := rfl
    have hcomp : (βTop : _ → _) ∘ eSrc = eTgt := funext this
    rw [hfn]
    exact (Function.Bijective.of_comp_iff (βTop : _ → _) eSrc.bijective).mp
      (hcomp.symm ▸ eTgt.bijective)
  intro t
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul b ω =>
    have hω : ω ∈ (⊤ : Submodule A Ω[A⁄R]) := Submodule.mem_top
    rw [← KaehlerDifferential.span_range_derivation] at hω
    refine Submodule.span_induction (fun w hw ↦ ?_) (fun b ↦ by simp)
      (fun w₁ w₂ _ _ hw₁ hw₂ b ↦ by simp [TensorProduct.tmul_add, hw₁ b, hw₂ b])
      (fun a w _ hw b ↦ by
        have hsm : b ⊗ₜ[A] (a • w) = (algebraMap A B a * b) ⊗ₜ[A] w := by
          rw [← TensorProduct.smul_tmul]; rfl
        rw [hsm]; exact hw (algebraMap A B a * b))
      hω b
    rcases hw with ⟨a, rfl⟩
    intro b
    have hdX : eX (KaehlerDifferential.D R A a) = f.universalDerivation.d (U := f ⁻¹ᵁ ⊤) a :=
      differentialsAppLEEquiv_d f hS hX le_rfl a
    have hdX' : eX' (KaehlerDifferential.D R' B (algebraMap A B a)) =
        f'.universalDerivation.d (U := T) (g'.app (f ⁻¹ᵁ ⊤) a) :=
      differentialsAppLEEquiv_d f' hS' hX' le_top (g'.app (f ⁻¹ᵁ ⊤) a)
    have he1 : ePull ((1 : B) ⊗ₜ[A] f.universalDerivation.d (U := f ⁻¹ᵁ ⊤) a) =
        g'.pullbackSections f.differentials (f ⁻¹ᵁ ⊤) (f.universalDerivation.d a) :=
      g'.pullbackSectionsEquiv_one_tmul f.differentials hX hX' _
    change βTop (ePull ((eX.baseChange A B) (b ⊗ₜ[A] KaehlerDifferential.D R A a))) =
      eX' (eK (b ⊗ₜ[A] KaehlerDifferential.D R A a))
    rw [LinearEquiv.baseChange_tmul, hdX, TensorProduct.tmul_eq_smul_one_tmul b, ePull.map_smul,
      he1, βTop.map_smul, KaehlerDifferential.tensorKaehlerEquiv_tmul_D, eX'.map_smul, hdX']
    exact congrArg (b • ·) (differentialsBaseChange_app_pullbackSections_d H.w (f ⁻¹ᵁ ⊤) a)

section IsPullbackIso

variable {X S X' S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S} {f' : X' ⟶ S'} {g' : X' ⟶ X}

/-- Cartesian base change for sheaves of relative differentials: for any Cartesian square
`IsPullback g' f' f g` of schemes, `differentialsBaseChange H.w : (g')^* Ω_{X/S} ⟶ Ω_{X'/S'}` is
an isomorphism of `𝒪_{X'}`-modules. -/
theorem isIso_differentialsBaseChange (H : IsPullback g' f' f g) :
    IsIso (differentialsBaseChange H.w) := by
  let ι := { q : S.affineOpens × S'.affineOpens × X.affineOpens //
    (q.2.1 : S'.Opens) ≤ g ⁻¹ᵁ q.1 ∧ (q.2.2 : X.Opens) ≤ f ⁻¹ᵁ q.1 }
  let U' : ι → X'.Opens := fun q ↦ g' ⁻¹ᵁ q.1.2.2.1 ⊓ f' ⁻¹ᵁ q.1.2.1.1
  have hcov : TopologicalSpace.IsOpenCover U' := by
    rw [TopologicalSpace.IsOpenCover, eq_top_iff]
    intro x' _
    obtain ⟨V, hV, hfxV, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := f (g' x')) (U := ⊤) trivial
    have hgx'V' : f' x' ∈ g ⁻¹ᵁ V := by
      change g (f' x') ∈ V; rwa [← Scheme.Hom.comp_apply, ← H.w, Scheme.Hom.comp_apply]
    obtain ⟨V', hV', hfx'V', hV'V⟩ :=
      exists_isAffineOpen_mem_and_subset (x := f' x') (U := g ⁻¹ᵁ V) hgx'V'
    obtain ⟨U, hU, hgx'U, hUV⟩ :=
      exists_isAffineOpen_mem_and_subset (x := g' x') (U := f ⁻¹ᵁ V) hfxV
    exact Opens.mem_iSup.mpr
      ⟨⟨(⟨V, hV⟩, ⟨V', hV'⟩, ⟨U, hU⟩), ⟨hV'V, hUV⟩⟩, ⟨hgx'U, hfx'V'⟩⟩
  rw [Scheme.Modules.isIso_iff_of_isOpenCover hcov]
  intro q
  let V := q.1.1; let V' := q.1.2.1; let U := q.1.2.2
  have _ : IsAffine V.1.toScheme := V.2
  have _ : IsAffine V'.1.toScheme := V'.2
  have _ : IsAffine U.1.toScheme := U.2
  have H_res := Scheme.Hom.isPullback_resLE H q.2.1 q.2.2 (rfl : U' q = g' ⁻¹ᵁ U.1 ⊓ f' ⁻¹ᵁ V'.1)
  let f₀ := f.resLE V.1 U.1 q.2.2; let g₀ := g.resLE V.1 V'.1 q.2.1
  let f₀' := f'.resLE V'.1 (U' q) inf_le_right; let g₀' := g'.resLE U.1 (U' q) inf_le_left
  have hsq_uX' : (U' q).ι ≫ f' = f₀' ≫ V'.1.ι := (f'.resLE_comp_ι _).symm
  have hsq_uX : U.1.ι ≫ f = f₀ ≫ V.1.ι := (f.resLE_comp_ι q.2.2).symm
  have hg' : (U' q).ι ≫ g' = g₀' ≫ U.1.ι := (g'.resLE_comp_ι _).symm
  have hg : V'.1.ι ≫ g = g₀ ≫ V.1.ι := (g.resLE_comp_ι q.2.1).symm
  have hsq_comp₁ : ((U' q).ι ≫ g') ≫ f = f₀' ≫ (V'.1.ι ≫ g) := by
    rw [Category.assoc, H.w, ← Category.assoc, hsq_uX', Category.assoc]
  have hsq_comp₂ : (g₀' ≫ U.1.ι) ≫ f = f₀' ≫ (g₀ ≫ V.1.ι) := by
    rw [← hg', ← hg]; exact hsq_comp₁
  have _ : IsIso (differentialsBaseChange hsq_uX') :=
    isIso_differentialsBaseChange_of_isOpenImmersion hsq_uX'
  have _ : IsIso (differentialsBaseChange hsq_uX) :=
    isIso_differentialsBaseChange_of_isOpenImmersion hsq_uX
  have _ : IsIso (differentialsBaseChange H_res.w) :=
    isIso_differentialsBaseChange_of_isAffine H_res
  have hp₁ := differentialsBaseChange_paste_horiz H.w hsq_uX' hsq_comp₁
  have hp₂ := differentialsBaseChange_paste_horiz hsq_uX H_res.w hsq_comp₂
  have hc := differentialsBaseChange_congr_top hg' hsq_comp₁ hsq_comp₂
  have key : (Scheme.Modules.pullback (U' q).ι).map (differentialsBaseChange H.w) ≫
      differentialsBaseChange hsq_uX' =
      (Scheme.Modules.pullbackComp (U' q).ι g').hom.app f.differentials ≫
        (Scheme.Modules.pullbackCongr hg').hom.app f.differentials ≫
        (Scheme.Modules.pullbackComp g₀' U.1.ι).inv.app f.differentials ≫
        (Scheme.Modules.pullback g₀').map (differentialsBaseChange hsq_uX) ≫
        differentialsBaseChange H_res.w := by
    rw [← hp₁, ← hc]; congr 2; rw [← hp₂, Iso.inv_hom_id_app_assoc]
  have _ : IsIso ((Scheme.Modules.pullback (U' q).ι).map (differentialsBaseChange H.w) ≫
      differentialsBaseChange hsq_uX') := by rw [key]; infer_instance
  exact IsIso.of_isIso_comp_right _ (differentialsBaseChange hsq_uX')

/-- Canonical Cartesian base-change isomorphism `(g')^* Ω_{X/S} ≅ Ω_{X'/S'}` associated to a
pullback square `H : IsPullback g' f' f g` of schemes. -/
def differentialsBaseChangeIso (H : IsPullback g' f' f g) :
    (Scheme.Modules.pullback g').obj f.differentials ≅ f'.differentials :=
  let _ : IsIso (differentialsBaseChange H.w) := isIso_differentialsBaseChange H
  asIso (differentialsBaseChange H.w)

/-- Definitional unfolding of `differentialsBaseChangeIso H`. -/
lemma differentialsBaseChangeIso_def (H : IsPullback g' f' f g) :
    differentialsBaseChangeIso H =
      (let _ : IsIso (differentialsBaseChange H.w) := isIso_differentialsBaseChange H
      asIso (differentialsBaseChange H.w)) := by rfl

/-- The forward morphism of `differentialsBaseChangeIso H` is `differentialsBaseChange H.w`. -/
@[simp, grind =]
lemma differentialsBaseChangeIso_hom (H : IsPullback g' f' f g) :
    (differentialsBaseChangeIso H).hom = differentialsBaseChange H.w := by rfl

/-- Over `g' ⁻¹ᵁ U`, `(differentialsBaseChangeIso H).inv` maps `d_{f'}((g')^♯_U(a))` back to the
pulled-back universal differential of `a`. -/
@[simp, grind =]
lemma differentialsBaseChangeIso_inv_app_d (H : IsPullback g' f' f g)
    (U : X.Opens) (a : Γ(X, U)) :
    (differentialsBaseChangeIso H).inv.app (g' ⁻¹ᵁ U)
      (f'.universalDerivation.d (g'.app U a)) =
      g'.pullbackSections f.differentials U (f.universalDerivation.d a) := by
  rw [← differentialsBaseChange_app_pullbackSections_d H.w U a, ← differentialsBaseChangeIso_hom H]
  exact congrArg (fun φ : (Scheme.Modules.pullback g').obj f.differentials ⟶
      (Scheme.Modules.pullback g').obj f.differentials ↦ φ.app (g' ⁻¹ᵁ U) _)
    (differentialsBaseChangeIso H).hom_inv_id

end IsPullbackIso

section LimitsPullback

variable {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)

/-- Base-change isomorphism `(pullback.fst f g)^* Ω_{X/S} ≅ Ω_{X ×_S S' / S'}` for
`pullback f g`. -/
def differentialsPullbackSndIso :
    (Scheme.Modules.pullback (pullback.fst f g)).obj f.differentials ≅
      (pullback.snd f g).differentials :=
  differentialsBaseChangeIso (IsPullback.of_hasPullback f g)

/-- Definitional unfolding of `differentialsPullbackSndIso f g`. -/
lemma differentialsPullbackSndIso_def :
    differentialsPullbackSndIso f g =
      differentialsBaseChangeIso (IsPullback.of_hasPullback f g) := by rfl

/-- The forward morphism of `differentialsPullbackSndIso f g` is
`differentialsBaseChange pullback.condition`. -/
@[simp, grind =]
lemma differentialsPullbackSndIso_hom :
    (differentialsPullbackSndIso f g).hom = differentialsBaseChange pullback.condition := by
  rw [differentialsPullbackSndIso_def, differentialsBaseChangeIso_hom]

/-- Symmetric base-change isomorphism `(pullback.snd f g)^* Ω_{S'/S} ≅ Ω_{X ×_S S' / X}`. -/
def differentialsPullbackFstIso :
    (Scheme.Modules.pullback (pullback.snd f g)).obj g.differentials ≅
      (pullback.fst f g).differentials :=
  differentialsBaseChangeIso (IsPullback.of_hasPullback f g).flip

/-- Definitional unfolding of `differentialsPullbackFstIso f g`. -/
lemma differentialsPullbackFstIso_def :
    differentialsPullbackFstIso f g =
      differentialsBaseChangeIso (IsPullback.of_hasPullback f g).flip := by rfl

/-- The forward morphism of `differentialsPullbackFstIso f g` is
`differentialsBaseChange pullback.condition.symm`. -/
@[simp, grind =]
lemma differentialsPullbackFstIso_hom :
    (differentialsPullbackFstIso f g).hom = differentialsBaseChange pullback.condition.symm := by
  rw [differentialsPullbackFstIso_def, differentialsBaseChangeIso_hom]

end LimitsPullback

end CartesianBaseChange

/-! ### Part 3: Scheme-theoretic and residue-field fibers of relative differentials -/

section Fibers

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- On the scheme-theoretic fiber `f.fiber s = X ×_S Spec κ(s)` of `f : X ⟶ S` over `s : S`,
pulling `Ω_{X/S}` back along `f.fiberι s : f.fiber s ⟶ X` identifies canonically with the sheaf
of differentials `(f.fiberToSpecResidueField s).differentials` of the fiber over `Spec κ(s)`. -/
def differentialsFiberIso (s : S) :
    (Scheme.Modules.pullback (f.fiberι s)).obj f.differentials ≅
      (f.fiberToSpecResidueField s).differentials :=
  differentialsBaseChangeIso (IsPullback.of_hasPullback f (S.fromSpecResidueField s))

/-- Definitional unfolding of `differentialsFiberIso f s`. -/
lemma differentialsFiberIso_def (s : S) :
    differentialsFiberIso f s =
      differentialsBaseChangeIso (IsPullback.of_hasPullback f (S.fromSpecResidueField s)) := by rfl

/-- The forward morphism of `differentialsFiberIso f s` is
`differentialsBaseChange (f.fiber_fac s)`. -/
@[simp, grind =]
lemma differentialsFiberIso_hom (s : S) :
    (differentialsFiberIso f s).hom = differentialsBaseChange (f.fiber_fac s) := by
  rw [differentialsFiberIso_def, differentialsBaseChangeIso_hom]; rfl

/-- For any morphism of schemes `f : X ⟶ S` and `x : X`, the `κ(x)`-vector space of global
sections of the pullback of `Ω_{X/S}` along `X.fromSpecResidueField x : Spec κ(x) ⟶ X` is
canonically `κ(x)`-linearly isomorphic to `κ(x) ⊗_{𝒪_{X,x}} Ω_{𝒪_{X,x} / 𝒪_{S,f(x)}}`. -/
def differentialsResidueFieldFiberEquiv (x : X) :
    X.residueField x ⊗[X.presheaf.stalk x] CommRingCat.KaehlerDifferential (f.stalkMap x)
      ≃ₗ[X.residueField x]
      Γ((Scheme.Modules.pullback (X.fromSpecResidueField x)).obj f.differentials, ⊤) :=
  ((f.differentialsStalkEquiv x).symm.baseChange (X.presheaf.stalk x) (X.residueField x)).trans
    (Scheme.Modules.residueFieldPullbackSectionsEquiv x f.differentials)

/-- Definitional unfolding of `differentialsResidueFieldFiberEquiv f x`. -/
lemma differentialsResidueFieldFiberEquiv_def (x : X) :
    f.differentialsResidueFieldFiberEquiv x =
      ((f.differentialsStalkEquiv x).symm.baseChange
          (X.presheaf.stalk x) (X.residueField x)).trans
        (Scheme.Modules.residueFieldPullbackSectionsEquiv x f.differentials) := by rfl

/-- On elementary tensors `c ⊗ₜ d(germ_x a)`, `differentialsResidueFieldFiberEquiv f x` yields `c`
times the pulled-back universal differential of `a`. -/
@[simp, grind =]
lemma differentialsResidueFieldFiberEquiv_tmul_d_germ (x : X)
    {U : X.Opens} (hx : x ∈ U) (c : X.residueField x) (a : Γ(X, U)) :
    f.differentialsResidueFieldFiberEquiv x
      (c ⊗ₜ CommRingCat.KaehlerDifferential.d (X.presheaf.germ U x hx a)) =
      c • (X.fromSpecResidueField x).pullbackSectionsLE f.differentials U ⊤
        (Scheme.fromSpecResidueField_preimage_eq_top x hx).ge (f.universalDerivation.d a) := by
  rw [differentialsResidueFieldFiberEquiv_def, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, f.differentialsStalkEquiv_symm_d_germ x U hx a,
    Scheme.Modules.residueFieldPullbackSectionsEquiv_tmul_germ]

/-- The inverse `(differentialsResidueFieldFiberEquiv f x).symm` sends the pulled-back universal
differential of `a` to `1 ⊗ₜ d(germ_x a)`. -/
@[simp, grind =]
lemma differentialsResidueFieldFiberEquiv_symm_pullbackSectionsLE_d (x : X)
    {U : X.Opens} (hx : x ∈ U) (a : Γ(X, U)) :
    (f.differentialsResidueFieldFiberEquiv x).symm
      ((X.fromSpecResidueField x).pullbackSectionsLE f.differentials U ⊤
        (Scheme.fromSpecResidueField_preimage_eq_top x hx).ge (f.universalDerivation.d a)) =
      (1 : X.residueField x) ⊗ₜ[X.presheaf.stalk x]
        CommRingCat.KaehlerDifferential.d (f := f.stalkMap x) (X.presheaf.germ U x hx a) := by
  apply (f.differentialsResidueFieldFiberEquiv x).symm_apply_eq.mpr
  rw [differentialsResidueFieldFiberEquiv_tmul_d_germ, one_smul]

end Fibers

/-! ### Part 4: Direct-sum decomposition of relative differentials on fiber products -/

section FiberProductBiprod

/-- The composite `differentialsPullback f g ≫ differentialsProj f g` vanishes. -/
@[simp, reassoc, grind =]
lemma differentialsPullback_comp_differentialsProj {X Y S : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ S) : differentialsPullback f g ≫ differentialsProj f g = 0 := by
  apply pullback_differentials_hom_ext; intro V b; simp

private lemma derivation_eq_zero_of_appLE_pullback {P X Y S : Scheme.{u}}
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (H : IsPullback p₁ p₂ f g)
    {M : P.Modules} (D : (p₁ ≫ f).Derivation M)
    (hp₁ : ∀ {U : X.Opens} {W : P.Opens} (e : W ≤ p₁ ⁻¹ᵁ U) (a : Γ(X, U)),
      D.d (p₁.appLE U W e a) = 0)
    (hp₂ : ∀ {V : Y.Opens} {W : P.Opens} (e : W ≤ p₂ ⁻¹ᵁ V) (b : Γ(Y, V)),
      D.d (p₂.appLE V W e b) = 0) :
    D = 0 := by
  ext W₀ c; rw [Derivation.zero_d]
  refine TopCat.Presheaf.IsSheaf.section_ext M.isSheaf fun z hz ↦ ?_
  obtain ⟨US, hUS, hfpx, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := f (p₁ z)) (U := ⊤) trivial
  have hgpz : p₂ z ∈ g ⁻¹ᵁ US := by
    change g (p₂ z) ∈ US; rwa [← Scheme.Hom.comp_apply, ← H.w, Scheme.Hom.comp_apply]
  obtain ⟨UX, hUX, hp₁z, hUXS⟩ :=
    exists_isAffineOpen_mem_and_subset (x := p₁ z) (U := f ⁻¹ᵁ US) hfpx
  obtain ⟨UY, hUY, hp₂z, hUYS⟩ :=
    exists_isAffineOpen_mem_and_subset (x := p₂ z) (U := g ⁻¹ᵁ US) hgpz
  let UP : P.Opens := p₁ ⁻¹ᵁ UX ⊓ p₂ ⁻¹ᵁ UY
  have _ : IsAffine US.toScheme := hUS
  have _ : IsAffine UX.toScheme := hUX
  have _ : IsAffine UY.toScheme := hUY
  have H_res := Scheme.Hom.isPullback_resLE H hUYS hUXS (rfl : UP = p₁ ⁻¹ᵁ UX ⊓ p₂ ⁻¹ᵁ UY)
  have hUP : IsAffineOpen UP := IsAffine.of_isPullback H_res
  have hzUPW : z ∈ W₀ ⊓ UP := ⟨hz, hp₁z, hp₂z⟩
  obtain ⟨r, hrW, hzr⟩ := hUP.exists_basicOpen_le ⟨z, hzUPW⟩ ⟨hp₁z, hp₂z⟩
  refine ⟨P.basicOpen r, hrW.trans inf_le_left, hzr, ?_⟩
  rw [map_zero, ← D.d_map]
  have hres {Z : Scheme.{u}} (k : P ⟶ Z) (UZ : Z.Opens) (e : UP ≤ k ⁻¹ᵁ UZ)
      (s' : Γ(UZ.toScheme, ⊤)) :
      UP.topIso.hom ((k.resLE UZ UP e).appTop s') = k.appLE UZ UP e (UZ.topIso.hom s') := by
    simpa only [arrowResLEAppIso, Arrow.isoMk_hom_left, Arrow.isoMk_hom_right, Arrow.mk_hom,
      CommRingCat.comp_apply] using
      ConcreteCategory.congr_hom (arrowResLEAppIso k UZ UP e).hom.w.symm s'
  have hUP_vanish : ∀ u' : Γ(UP.toScheme, ⊤), D.d (UP.topIso.hom u') = 0 := by
    have hcl := CommRingCat.closure_range_union_range_eq_top_of_isPushout
      (isPushout_appTop_of_isPullback H_res)
    intro u'
    have hu' : u' ∈ (⊤ : Subring Γ(UP.toScheme, ⊤)) := trivial
    rw [← hcl] at hu'
    refine Subring.closure_induction (fun w hw ↦ ?_) (by simp) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add, D.d_add, hx, hy, add_zero])
      (fun x _ hx ↦ by rw [map_neg, D.d_neg, hx, neg_zero])
      (fun x y _ _ hx hy ↦ by rw [map_mul, D.d_mul, hx, hy, smul_zero, smul_zero, add_zero]) hu'
    rcases hw with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · rw [hres, hp₁]
    · rw [hres, hp₂]
  have _ : IsLocalization.Away r Γ(P, P.basicOpen r) := hUP.isLocalization_basicOpen r
  let _ : Module Γ(P, UP) Γ(M, P.basicOpen r) :=
    Module.compHom _ (algebraMap Γ(P, UP) Γ(P, P.basicOpen r))
  refine congrFun (IsLocalization.eq_of_leibniz (.powers r)
    (T := Γ(P, P.basicOpen r)) (N := Γ(M, P.basicOpen r))
    (δ₁ := fun v ↦ D.d v) (δ₂ := fun _ ↦ 0) (fun v₁ v₂ ↦ D.d_mul v₁ v₂)
    (fun v₁ v₂ ↦ by simp) (fun u ↦ ?_)) _
  have halg : algebraMap Γ(P, UP) Γ(P, P.basicOpen r) u =
      P.presheaf.map (homOfLE (P.basicOpen_le r)).op u := rfl
  have hu : u = UP.topIso.hom (UP.topIso.inv u) := (Iso.inv_hom_id_apply UP.topIso u).symm
  rw [halg, D.d_map, hu, hUP_vanish (UP.topIso.inv u), map_zero]

section IsPullbackBiprod

variable {P X Y S : Scheme.{u}} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}

private def biprodHom (H : IsPullback p₁ p₂ f g) :
    (Scheme.Modules.pullback p₁).obj f.differentials ⊞
      (Scheme.Modules.pullback p₂).obj g.differentials ⟶ (p₁ ≫ f).differentials :=
  biprod.desc (differentialsPullback p₁ f)
    (differentialsPullback p₂ g ≫ (differentialsCongr H.w.symm).hom)

private def biprodInv (H : IsPullback p₁ p₂ f g) :
    (p₁ ≫ f).differentials ⟶ (Scheme.Modules.pullback p₁).obj f.differentials ⊞
      (Scheme.Modules.pullback p₂).obj g.differentials :=
  biprod.lift
    ((differentialsCongr H.w).hom ≫ differentialsProj p₂ g ≫ (differentialsBaseChangeIso H).inv)
    (differentialsProj p₁ f ≫ (differentialsBaseChangeIso H.flip).inv)

private lemma biprodHom_inv_id (H : IsPullback p₁ p₂ f g) :
    biprodHom H ≫ biprodInv H = 𝟙 _ := by
  dsimp only [biprodHom, biprodInv]
  apply biprod.hom_ext'
  · apply biprod.hom_ext
    · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst, Category.id_comp,
        biprod.inl_fst]
      rw [← differentialsBaseChange_eq_comp_assoc H.w, ← differentialsBaseChangeIso_hom H,
        Iso.hom_inv_id]
    · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd, Category.id_comp,
        biprod.inl_snd, reassoc_of% differentialsPullback_comp_differentialsProj, zero_comp]
  · apply biprod.hom_ext
    · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst, Category.id_comp,
        biprod.inr_fst]
      rw [differentialsCongr_trans_assoc, differentialsCongr_refl, Iso.refl_hom, Category.id_comp,
        reassoc_of% differentialsPullback_comp_differentialsProj, zero_comp]
    · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd, Category.id_comp,
        biprod.inr_snd]
      have hflip : differentialsPullback p₂ g ≫ (differentialsCongr H.w.symm).hom ≫
          differentialsProj p₁ f = (differentialsBaseChangeIso H.flip).hom :=
        (differentialsBaseChange_eq_comp H.flip.w).symm
      rw [reassoc_of% hflip, Iso.hom_inv_id]

/-- Direct-sum decomposition of relative differentials on an arbitrary Cartesian square
`H : IsPullback p₁ p₂ f g` of schemes:
`p₁^* Ω_{X/S} ⊞ p₂^* Ω_{Y/S} ≅ Ω_{P/S}` (`= (p₁ ≫ f).differentials`). -/
def differentialsIsPullbackBiprodIso (H : IsPullback p₁ p₂ f g) :
    (Scheme.Modules.pullback p₁).obj f.differentials ⊞
      (Scheme.Modules.pullback p₂).obj g.differentials ≅ (p₁ ≫ f).differentials where
  hom := biprodHom H
  inv := biprodInv H
  hom_inv_id := biprodHom_inv_id H
  inv_hom_id := by
    let φ := biprodInv H ≫ biprodHom H
    change φ = 𝟙 _
    have hi₁ : differentialsPullback p₁ f ≫ φ = differentialsPullback p₁ f := by
      have h0 : biprod.inl ≫ biprodHom H = differentialsPullback p₁ f := biprod.inl_desc _ _
      rw [← h0, Category.assoc, ← Category.assoc (biprodHom H), biprodHom_inv_id H,
        Category.id_comp]
    have hi₂ : (differentialsPullback p₂ g ≫ (differentialsCongr H.w.symm).hom) ≫ φ =
        differentialsPullback p₂ g ≫ (differentialsCongr H.w.symm).hom := by
      have h0 : biprod.inr ≫ biprodHom H =
          differentialsPullback p₂ g ≫ (differentialsCongr H.w.symm).hom := biprod.inr_desc _ _
      rw [← h0, Category.assoc, ← Category.assoc (biprodHom H), biprodHom_inv_id H,
        Category.id_comp]
    apply ((p₁ ≫ f).differentialsHomEquiv _).injective
    rw [differentialsHomEquiv_apply, differentialsHomEquiv_id]
    refine sub_eq_zero.mp (derivation_eq_zero_of_appLE_pullback H _ (fun {U W} e a ↦ ?_)
      (fun {V W} e b ↦ ?_))
    · rw [Derivation.sub_d, Derivation.postcomp_d, sub_eq_zero,
        ← differentialsPullback_app_pullbackSectionsLE_d p₁ f U W e a]
      exact ConcreteCategory.congr_hom (congrArg (fun k ↦ k.app W) hi₁) _
    · rw [Derivation.sub_d, Derivation.postcomp_d, sub_eq_zero]
      have hsec : (differentialsPullback p₂ g ≫ (differentialsCongr H.w.symm).hom).app W
          (p₂.pullbackSectionsLE g.differentials V W e (g.universalDerivation.d b)) =
          (p₁ ≫ f).universalDerivation.d (p₂.appLE V W e b) := by
        simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
          differentialsPullback_app_pullbackSectionsLE_d, differentialsCongr_hom_app_d]
      rw [← hsec]
      exact ConcreteCategory.congr_hom (congrArg (fun k ↦ k.app W) hi₂) _

/-- Definitional unfolding of `(differentialsIsPullbackBiprodIso H).hom`. -/
lemma differentialsIsPullbackBiprodIso_hom_def (H : IsPullback p₁ p₂ f g) :
    (differentialsIsPullbackBiprodIso H).hom = biprod.desc (differentialsPullback p₁ f)
      (differentialsPullback p₂ g ≫ (differentialsCongr H.w.symm).hom) := by rfl

/-- Definitional unfolding of `(differentialsIsPullbackBiprodIso H).inv`. -/
lemma differentialsIsPullbackBiprodIso_inv_def (H : IsPullback p₁ p₂ f g) :
    (differentialsIsPullbackBiprodIso H).inv = biprod.lift
      ((differentialsCongr H.w).hom ≫ differentialsProj p₂ g ≫ (differentialsBaseChangeIso H).inv)
      (differentialsProj p₁ f ≫ (differentialsBaseChangeIso H.flip).inv) := by rfl

/-- Composing the first biproduct inclusion with `(differentialsIsPullbackBiprodIso H).hom`
recovers `differentialsPullback p₁ f`. -/
@[simp, reassoc, grind =]
lemma inl_comp_differentialsIsPullbackBiprodIso_hom (H : IsPullback p₁ p₂ f g) :
    biprod.inl ≫ (differentialsIsPullbackBiprodIso H).hom = differentialsPullback p₁ f := by
  rw [differentialsIsPullbackBiprodIso_hom_def, biprod.inl_desc]

/-- Composing the second biproduct inclusion with `(differentialsIsPullbackBiprodIso H).hom`
recovers `differentialsPullback p₂ g` composed with congruence along `H.w.symm`. -/
@[simp, reassoc, grind =]
lemma inr_comp_differentialsIsPullbackBiprodIso_hom (H : IsPullback p₁ p₂ f g) :
    biprod.inr ≫ (differentialsIsPullbackBiprodIso H).hom =
      differentialsPullback p₂ g ≫ (differentialsCongr H.w.symm).hom := by
  rw [differentialsIsPullbackBiprodIso_hom_def, biprod.inr_desc]

/-- Projecting `(differentialsIsPullbackBiprodIso H).inv` onto the first summand factors through
congruence, `differentialsProj p₂ g`, and `(differentialsBaseChangeIso H).inv`. -/
@[simp, reassoc, grind =]
lemma differentialsIsPullbackBiprodIso_inv_comp_fst (H : IsPullback p₁ p₂ f g) :
    (differentialsIsPullbackBiprodIso H).inv ≫ biprod.fst =
      (differentialsCongr H.w).hom ≫ differentialsProj p₂ g ≫
        (differentialsBaseChangeIso H).inv := by
  rw [differentialsIsPullbackBiprodIso_inv_def, biprod.lift_fst]

/-- Projecting `(differentialsIsPullbackBiprodIso H).inv` onto the second summand factors through
`differentialsProj p₁ f` and `(differentialsBaseChangeIso H.flip).inv`. -/
@[simp, reassoc, grind =]
lemma differentialsIsPullbackBiprodIso_inv_comp_snd (H : IsPullback p₁ p₂ f g) :
    (differentialsIsPullbackBiprodIso H).inv ≫ biprod.snd =
      differentialsProj p₁ f ≫ (differentialsBaseChangeIso H.flip).inv := by
  rw [differentialsIsPullbackBiprodIso_inv_def, biprod.lift_snd]

end IsPullbackBiprod

section LimitsPullbackBiprod

variable {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- Direct-sum decomposition of relative differentials on a fiber product `X ×_S Y`:
`(pullback.fst f g)^* Ω_{X/S} ⊞ (pullback.snd f g)^* Ω_{Y/S}` is canonically isomorphic to
`(pullback.fst f g ≫ f).differentials`. -/
def differentialsPullbackBiprodIso :
    (Scheme.Modules.pullback (pullback.fst f g)).obj f.differentials ⊞
      (Scheme.Modules.pullback (pullback.snd f g)).obj g.differentials ≅
      (pullback.fst f g ≫ f).differentials :=
  differentialsIsPullbackBiprodIso (IsPullback.of_hasPullback f g)

/-- Definitional unfolding of `differentialsPullbackBiprodIso f g`. -/
lemma differentialsPullbackBiprodIso_def :
    differentialsPullbackBiprodIso f g =
      differentialsIsPullbackBiprodIso (IsPullback.of_hasPullback f g) := by rfl

/-- Definitional unfolding of `(differentialsPullbackBiprodIso f g).hom`. -/
lemma differentialsPullbackBiprodIso_hom_def :
    (differentialsPullbackBiprodIso f g).hom =
      biprod.desc (differentialsPullback (pullback.fst f g) f)
        (differentialsPullback (pullback.snd f g) g ≫
          (differentialsCongr pullback.condition.symm).hom) := by rfl

/-- Definitional unfolding of `(differentialsPullbackBiprodIso f g).inv`. -/
lemma differentialsPullbackBiprodIso_inv_def :
    (differentialsPullbackBiprodIso f g).inv =
      biprod.lift ((differentialsCongr pullback.condition).hom ≫
          differentialsProj (pullback.snd f g) g ≫ (differentialsPullbackSndIso f g).inv)
        (differentialsProj (pullback.fst f g) f ≫ (differentialsPullbackFstIso f g).inv) := by rfl

/-- Composing the first biproduct inclusion with `(differentialsPullbackBiprodIso f g).hom`
recovers `differentialsPullback (pullback.fst f g) f`. -/
@[simp, reassoc, grind =]
lemma inl_comp_differentialsPullbackBiprodIso_hom :
    biprod.inl ≫ (differentialsPullbackBiprodIso f g).hom =
      differentialsPullback (pullback.fst f g) f := by
  rw [differentialsPullbackBiprodIso_hom_def, biprod.inl_desc]

/-- Composing the second biproduct inclusion with `(differentialsPullbackBiprodIso f g).hom`
recovers `differentialsPullback (pullback.snd f g) g` composed with congruence. -/
@[simp, reassoc, grind =]
lemma inr_comp_differentialsPullbackBiprodIso_hom :
    biprod.inr ≫ (differentialsPullbackBiprodIso f g).hom =
      differentialsPullback (pullback.snd f g) g ≫
        (differentialsCongr pullback.condition.symm).hom := by
  rw [differentialsPullbackBiprodIso_hom_def, biprod.inr_desc]

/-- Projecting `(differentialsPullbackBiprodIso f g).inv` onto the first summand factors through
congruence, `differentialsProj (pullback.snd f g) g`, and `(differentialsPullbackSndIso f g).inv`.
-/
@[simp, reassoc, grind =]
lemma differentialsPullbackBiprodIso_inv_comp_fst :
    (differentialsPullbackBiprodIso f g).inv ≫ biprod.fst =
      (differentialsCongr pullback.condition).hom ≫ differentialsProj (pullback.snd f g) g ≫
        (differentialsPullbackSndIso f g).inv := by
  rw [differentialsPullbackBiprodIso_inv_def, biprod.lift_fst]

/-- Projecting `(differentialsPullbackBiprodIso f g).inv` onto the second summand factors through
`differentialsProj (pullback.fst f g) f` and `(differentialsPullbackFstIso f g).inv`. -/
@[simp, reassoc, grind =]
lemma differentialsPullbackBiprodIso_inv_comp_snd :
    (differentialsPullbackBiprodIso f g).inv ≫ biprod.snd =
      differentialsProj (pullback.fst f g) f ≫ (differentialsPullbackFstIso f g).inv := by
  rw [differentialsPullbackBiprodIso_inv_def, biprod.lift_snd]

end LimitsPullbackBiprod

end FiberProductBiprod

/-! ### Part 5: Non-vacuity and non-tautology witnesses -/

section Witnesses

open Polynomial

/-- Pulling back a quasicoherent module with nontrivial global sections along a morphism of affine
schemes that admits a section preserves nontriviality of global sections. -/
theorem nontrivial_sections_pullback_of_retraction {P X : Scheme.{u}} [IsAffine P]
    [IsAffine X] {p : P ⟶ X} {s : X ⟶ P} (hsp : s ≫ p = 𝟙 X)
    (M : X.Modules) [M.IsQuasicoherent] [Nontrivial Γ(M, ⊤)] :
    Nontrivial Γ((Scheme.Modules.pullback p).obj M, ⊤) := by
  let N := (Scheme.Modules.pullback p).obj M
  let es : (Scheme.Modules.pullback s).obj N ≅ M :=
    (Scheme.Modules.pullbackComp s p).app M ≪≫
      (Scheme.Modules.pullbackCongr hsp).app M ≪≫ (Scheme.Modules.pullbackId X).app M
  let esTop : Γ((Scheme.Modules.pullback s).obj N, ⊤) ≃ Γ(M, ⊤) :=
    { toFun := es.hom.app ⊤
      invFun := es.inv.app ⊤
      left_inv := fun m ↦ (ConcreteCategory.comp_apply _ _ m).symm.trans
        (ConcreteCategory.congr_hom (congrArg (fun k ↦ k.app ⊤) es.hom_inv_id) m)
      right_inv := fun m ↦ (ConcreteCategory.comp_apply _ _ m).symm.trans
        (ConcreteCategory.congr_hom (congrArg (fun k ↦ k.app ⊤) es.inv_hom_id) m) }
  have _ : Nontrivial Γ((Scheme.Modules.pullback s).obj N, ⊤) := esTop.nontrivial
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
  let hP := isAffineOpen_top P
  let hX : IsAffineOpen (s ⁻¹ᵁ (⊤ : P.Opens)) := isAffineOpen_top X
  let _ : Algebra Γ(P, ⊤) Γ(X, s ⁻¹ᵁ ⊤) := (s.app ⊤).hom.toAlgebra
  let eqv := s.pullbackSectionsEquiv N hP hX
  have _ : Subsingleton ((ModuleCat.extendScalars (s.app ⊤).hom).obj (.of Γ(P, ⊤) Γ(N, ⊤))) :=
    ⟨fun x y ↦ Subsingleton.elim (α := TensorProduct Γ(P, ⊤) Γ(X, s ⁻¹ᵁ ⊤) Γ(N, ⊤)) x y⟩
  have _ : Subsingleton Γ((Scheme.Modules.pullback s).obj N, ⊤) := eqv.symm.injective.subsingleton
  exact false_of_nontrivial_of_subsingleton Γ((Scheme.Modules.pullback s).obj N, ⊤)

/-- Positive non-vacuity witness: on `𝔸¹_ℤ ×_{Spec ℤ} 𝔸¹_ℤ`, the global sections of both
pulled-back differential summands `(p₁)^* Ω_{𝔸¹_ℤ / ℤ}` and `(p₂)^* Ω_{𝔸¹_ℤ / ℤ}` are nontrivial.
-/
theorem nontrivial_sections_pullback_summands_affineLine_int :
    Nontrivial Γ((Scheme.Modules.pullback
        (pullback.fst (Spec.algebraMap ℤ (Polynomial ℤ))
          (Spec.algebraMap ℤ (Polynomial ℤ)))).obj
        (Spec.algebraMap ℤ (Polynomial ℤ)).differentials, ⊤) ∧
      Nontrivial Γ((Scheme.Modules.pullback
        (pullback.snd (Spec.algebraMap ℤ (Polynomial ℤ))
          (Spec.algebraMap ℤ (Polynomial ℤ)))).obj
        (Spec.algebraMap ℤ (Polynomial ℤ)).differentials, ⊤) := by
  have _ := nontrivial_sections_differentials_spec_polynomial_int
  exact ⟨nontrivial_sections_pullback_of_retraction
      (pullback.lift_fst (𝟙 _) (𝟙 _) rfl) (Spec.algebraMap ℤ (Polynomial ℤ)).differentials,
    nontrivial_sections_pullback_of_retraction
      (pullback.lift_snd (𝟙 _) (𝟙 _) rfl) (Spec.algebraMap ℤ (Polynomial ℤ)).differentials⟩

/-- Positive non-vacuity witness for `differentialsPullbackBiprodIso`: on
`𝔸¹_ℤ ×_{Spec ℤ} 𝔸¹_ℤ`, the two summand inclusions produce nonzero, distinct global 1-forms in
`Γ((pullback.fst f f ≫ f).differentials, ⊤)`. -/
theorem exists_independent_sections_differentials_pullback_affineLine_int :
    ∃ ω₁ ω₂ : Γ((pullback.fst (Spec.algebraMap ℤ (Polynomial ℤ))
        (Spec.algebraMap ℤ (Polynomial ℤ)) ≫
      Spec.algebraMap ℤ (Polynomial ℤ)).differentials, ⊤),
      ω₁ ≠ 0 ∧ ω₂ ≠ 0 ∧ ω₁ ≠ ω₂ := by
  let f := Spec.algebraMap ℤ (Polynomial ℤ)
  obtain ⟨h₁, h₂⟩ := nontrivial_sections_pullback_summands_affineLine_int
  obtain ⟨s₁, hs₁⟩ := exists_ne
    (0 : Γ((Scheme.Modules.pullback (pullback.fst f f)).obj f.differentials, ⊤))
  obtain ⟨s₂, hs₂⟩ := exists_ne
    (0 : Γ((Scheme.Modules.pullback (pullback.snd f f)).obj f.differentials, ⊤))
  let e := differentialsPullbackBiprodIso f f
  let ω₁ := (biprod.inl ≫ e.hom).app ⊤ s₁
  let ω₂ := (biprod.inr ≫ e.hom).app ⊤ s₂
  have hcomp {A B C : (pullback f f).Modules} (u : A ⟶ B) (v : B ⟶ C) (x : Γ(A, ⊤)) :
      v.app ⊤ (u.app ⊤ x) = (u ≫ v).app ⊤ x := (ConcreteCategory.comp_apply _ _ x).symm
  have hπ₁₁ : (e.inv ≫ biprod.fst).app ⊤ ω₁ = s₁ := by
    rw [hcomp, Category.assoc, Iso.hom_inv_id_assoc, biprod.inl_fst, Scheme.Modules.Hom.id_app]
    rfl
  have hπ₁₂ : (e.inv ≫ biprod.fst).app ⊤ ω₂ = 0 := by
    rw [hcomp, Category.assoc, Iso.hom_inv_id_assoc, biprod.inr_fst, Scheme.Modules.Hom.zero_app]
    rfl
  have hπ₂₂ : (e.inv ≫ biprod.snd).app ⊤ ω₂ = s₂ := by
    rw [hcomp, Category.assoc, Iso.hom_inv_id_assoc, biprod.inr_snd, Scheme.Modules.Hom.id_app]
    rfl
  refine ⟨ω₁, ω₂, fun h0 ↦ hs₁ ?_, fun h0 ↦ hs₂ ?_, fun heq ↦ hs₁ ?_⟩
  · rw [← hπ₁₁, h0, map_zero]
  · rw [← hπ₂₂, h0, map_zero]
  · rw [← hπ₁₁, heq, hπ₁₂]

/-- Global sections of relative differentials on `𝔸¹_ℤ ×_{Spec ℤ} 𝔸¹_ℤ` over `Spec ℤ` are
nontrivial. -/
theorem nontrivial_sections_differentials_pullback_affineLine_int :
    Nontrivial Γ((pullback.fst (Spec.algebraMap ℤ (Polynomial ℤ))
        (Spec.algebraMap ℤ (Polynomial ℤ)) ≫
      Spec.algebraMap ℤ (Polynomial ℤ)).differentials, ⊤) := by
  obtain ⟨ω₁, _, hω₁, _, _⟩ := exists_independent_sections_differentials_pullback_affineLine_int
  exact ⟨⟨ω₁, 0, hω₁⟩⟩

/-- Negative non-tautology witness: on `Spec ℤ ×_{Spec ℤ} Spec ℤ`, the global sections of the
relative differentials over `Spec ℤ` form a subsingleton. -/
theorem subsingleton_sections_differentials_pullback_id_spec_int :
    Subsingleton Γ((pullback.fst (𝟙 (Spec (.of ℤ))) (𝟙 (Spec (.of ℤ))) ≫
      𝟙 (Spec (.of ℤ))).differentials, ⊤) :=
  inferInstance

end Witnesses

end

end AlgebraicGeometry.Scheme.Hom
