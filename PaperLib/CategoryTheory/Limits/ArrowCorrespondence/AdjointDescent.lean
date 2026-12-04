module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Yoneda

import Mathlib.CategoryTheory.Limits.Types.Equalizers

/-!
# Adjoint Limit-Colimit Descent Duality via Conjugate Mates

This module develops conjugate transition isomorphisms, whiskered mate naturality, contravariant
right-adjoint transport of colimits to limits, and adjoint descent-to-codescent duality between
right-adjoint equalizer forks and left-adjoint coequalizer coforks.

## Main declarations

- `CategoryTheory.conjugateCompIso`: inverse conjugate natural isomorphism `L₁₂ ≅ L₁ ⋙ L₂`
  associated to a right-adjoint composition isomorphism `R₂ ⋙ R₁ ≅ R₁₂`.
- `CategoryTheory.conjugateSymm_whiskerLeft_naturality`: naturality of inverse conjugate mates
  with respect to left and right whiskering across composite adjunctions.
- `CategoryTheory.isLimitMapConeOpOfIsColimit`: contravariant right adjoints send opposite colimit
  cocones to limit cones.
- `CategoryTheory.conjugateCofork`, `CategoryTheory.nonempty_isColimit_conjugateCofork_iff`,
  `CategoryTheory.isColimitConjugateCoforkOfEqualizer`: conjugate codescent cofork and its
  coequalizer-equalizer duality, together with an active `[Nontrivial]` witness
  `CategoryTheory.exists_isColimit_conjugateCofork`.
-/

@[expose] public section

section ConjugateMateCoherence

namespace CategoryTheory

open Category _root_.CategoryTheory.Functor Limits Opposite

/-- Given composable adjunctions `adj₁ : L₁ ⊣ R₁` and `adj₂ : L₂ ⊣ R₂` together with an adjunction
`adj₁₂ : L₁₂ ⊣ R₁₂` and a right-adjoint composition natural isomorphism `ρ : R₂ ⋙ R₁ ≅ R₁₂`, the
inverse conjugate natural isomorphism `L₁₂ ≅ L₁ ⋙ L₂` between left adjoints. -/
noncomputable def conjugateCompIso
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : B ⥤ C} {R₂ : C ⥤ B} {L₁₂ : A ⥤ C} {R₁₂ : C ⥤ A}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₁₂ : L₁₂ ⊣ R₁₂) (ρ : R₂ ⋙ R₁ ≅ R₁₂) :
    L₁₂ ≅ L₁ ⋙ L₂ :=
  (conjugateIsoEquiv (adj₁.comp adj₂) adj₁₂).symm ρ

/-- Untagged definitional unfolding of `CategoryTheory.conjugateCompIso`. -/
lemma conjugateCompIso_def
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : B ⥤ C} {R₂ : C ⥤ B} {L₁₂ : A ⥤ C} {R₁₂ : C ⥤ A}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₁₂ : L₁₂ ⊣ R₁₂) (ρ : R₂ ⋙ R₁ ≅ R₁₂) :
    conjugateCompIso adj₁ adj₂ adj₁₂ ρ =
      (conjugateIsoEquiv (adj₁.comp adj₂) adj₁₂).symm ρ :=
  rfl

/-- The forward morphism of `CategoryTheory.conjugateCompIso` is the inverse conjugate mate of
`ρ.hom`. -/
@[simp, grind =]
lemma conjugateCompIso_hom
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : B ⥤ C} {R₂ : C ⥤ B} {L₁₂ : A ⥤ C} {R₁₂ : C ⥤ A}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₁₂ : L₁₂ ⊣ R₁₂) (ρ : R₂ ⋙ R₁ ≅ R₁₂) :
    (conjugateCompIso adj₁ adj₂ adj₁₂ ρ).hom =
      (conjugateEquiv (adj₁.comp adj₂) adj₁₂).symm ρ.hom :=
  rfl

/-- The inverse morphism of `CategoryTheory.conjugateCompIso` is the inverse conjugate mate of
`ρ.inv`. -/
@[simp, grind =]
lemma conjugateCompIso_inv
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : B ⥤ C} {R₂ : C ⥤ B} {L₁₂ : A ⥤ C} {R₁₂ : C ⥤ A}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₁₂ : L₁₂ ⊣ R₁₂) (ρ : R₂ ⋙ R₁ ≅ R₁₂) :
    (conjugateCompIso adj₁ adj₂ adj₁₂ ρ).inv =
      (conjugateEquiv adj₁₂ (adj₁.comp adj₂)).symm ρ.inv :=
  rfl

/-- Given an adjunction $L_0 \dashv R_0$ and two pairs of adjunctions $L_1 \dashv R_1$,
$L_1' \dashv R_1'$ and $L_2 \dashv R_2$, $L_2' \dashv R_2'$, naturality of right-adjoint
transformations $\rho : R_0 \ggg R_1 \to R_2$ and $\rho' : R_0 \ggg R_1' \to R_2'$ with respect to
$\tau : R_1 \to R_1'$ and $\sigma : R_2 \to R_2'$ transports under the inverse of
`CategoryTheory.conjugateEquiv` to naturality of their left-adjoint mates against the
right-whiskered mate `whiskerRight ((conjugateEquiv adj₁ adj₁').symm τ) L₀`. -/
theorem conjugateSymm_whiskerLeft_naturality
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {L₀ : B ⥤ A} {R₀ : A ⥤ B} {L₁ L₁' : C ⥤ B} {R₁ R₁' : B ⥤ C}
    {L₂ L₂' : C ⥤ A} {R₂ R₂' : A ⥤ C}
    (adj₀ : L₀ ⊣ R₀) (adj₁ : L₁ ⊣ R₁) (adj₁' : L₁' ⊣ R₁')
    (adj₂ : L₂ ⊣ R₂) (adj₂' : L₂' ⊣ R₂')
    (ρ : R₀ ⋙ R₁ ⟶ R₂) (ρ' : R₀ ⋙ R₁' ⟶ R₂')
    (τ : R₁ ⟶ R₁') (σ : R₂ ⟶ R₂')
    (h : ρ ≫ σ = whiskerLeft R₀ τ ≫ ρ') :
    (conjugateEquiv adj₂ adj₂').symm σ ≫ (conjugateEquiv (adj₁.comp adj₀) adj₂).symm ρ =
      (conjugateEquiv (adj₁'.comp adj₀) adj₂').symm ρ' ≫
        whiskerRight ((conjugateEquiv adj₁ adj₁').symm τ) L₀ := by
  have hwhisk : (conjugateEquiv (adj₁.comp adj₀) (adj₁'.comp adj₀)).symm (whiskerLeft R₀ τ) =
      whiskerRight ((conjugateEquiv adj₁ adj₁').symm τ) L₀ := by
    rw [Equiv.symm_apply_eq, conjugateEquiv_whiskerRight, Equiv.apply_symm_apply]
  rw [conjugateEquiv_symm_comp, h, ← conjugateEquiv_symm_comp, hwhisk]

/-- Any contravariant functor `F : Aᵒᵖ ⥤ B` that is right adjoint to a functor `G : B ⥤ Aᵒᵖ`
carries every colimit cocone `c : Cocone D` in `A` to a limit cone `F.mapCone c.op` in `B`. -/
noncomputable def isLimitMapConeOpOfIsColimit
    {A B J : Type*} [Category* A] [Category* B] [Category* J]
    {F : Aᵒᵖ ⥤ B} {G : B ⥤ Aᵒᵖ} (adj : G ⊣ F)
    {D : J ⥤ A} {c : Cocone D} (hc : IsColimit c) :
    IsLimit (F.mapCone c.op) :=
  have : PreservesLimitsOfShape Jᵒᵖ F := adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
  isLimitOfPreserves F hc.op

/-- Untagged definitional unfolding of `CategoryTheory.isLimitMapConeOpOfIsColimit`. -/
lemma isLimitMapConeOpOfIsColimit_def
    {A B J : Type*} [Category* A] [Category* B] [Category* J]
    {F : Aᵒᵖ ⥤ B} {G : B ⥤ Aᵒᵖ} (adj : G ⊣ F)
    {D : J ⥤ A} {c : Cocone D} (hc : IsColimit c) :
    isLimitMapConeOpOfIsColimit adj hc =
      (have : PreservesLimitsOfShape Jᵒᵖ F :=
        adj.rightAdjoint_preservesLimits.preservesLimitsOfShape
      isLimitOfPreserves F hc.op) :=
  rfl

/-- Factorization identity for lifts into `CategoryTheory.isLimitMapConeOpOfIsColimit`. -/
@[reassoc (attr := simp), grind =]
lemma isLimitMapConeOpOfIsColimit_fac
    {A B J : Type*} [Category* A] [Category* B] [Category* J]
    {F : Aᵒᵖ ⥤ B} {G : B ⥤ Aᵒᵖ} (adj : G ⊣ F)
    {D : J ⥤ A} {c : Cocone D} (hc : IsColimit c) (s : Cone (D.op ⋙ F)) (j : Jᵒᵖ) :
    (isLimitMapConeOpOfIsColimit adj hc).lift s ≫ F.map (c.ι.app j.unop).op = s.π.app j :=
  (isLimitMapConeOpOfIsColimit adj hc).fac s j

/-- Compatibility of `CategoryTheory.Adjunction.homEquiv` with precomposition by an inverse
conjugate mate. -/
theorem homEquiv_conjugateEquiv_symm_comp
    {C A : Type*} [Category* C] [Category* A]
    {L₀ L₁ : C ⥤ A} {R₀ R₁ : A ⥤ C} (adj₀ : L₀ ⊣ R₀) (adj₁ : L₁ ⊣ R₁)
    (ρ : R₀ ⟶ R₁) (X : C) {T : A} (g : L₀.obj X ⟶ T) :
    adj₁.homEquiv X T (((conjugateEquiv adj₀ adj₁).symm ρ).app X ≫ g) =
      adj₀.homEquiv X T g ≫ ρ.app T := by
  simp only [Adjunction.homEquiv_unit, _root_.CategoryTheory.Functor.map_comp, ← assoc]
  rw [← unit_conjugateEquiv_symm adj₀ adj₁ ρ X, assoc, ← ρ.naturality g, ← assoc]

end CategoryTheory

end ConjugateMateCoherence

section ConjugateCodescentCofork

namespace CategoryTheory

open Category _root_.CategoryTheory.Functor Limits Opposite

/-- A right-adjoint fork condition `ρ ≫ d₀ = ρ ≫ d₁` transports under the inverse of
`CategoryTheory.conjugateEquiv` to the dual left-adjoint cofork condition. -/
theorem conjugate_cofork_condition
    {C A : Type*} [Category* C] [Category* A]
    {L₀ L₁ L₂ : C ⥤ A} {R₀ R₁ R₂ : A ⥤ C}
    (adj₀ : L₀ ⊣ R₀) (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    {ρ : R₀ ⟶ R₁} {d₀ d₁ : R₁ ⟶ R₂} (w : ρ ≫ d₀ = ρ ≫ d₁) :
    (conjugateEquiv adj₁ adj₂).symm d₀ ≫ (conjugateEquiv adj₀ adj₁).symm ρ =
      (conjugateEquiv adj₁ adj₂).symm d₁ ≫ (conjugateEquiv adj₀ adj₁).symm ρ := by
  rw [conjugateEquiv_symm_comp, w, ← conjugateEquiv_symm_comp]

/-- The codescent cofork `L₂.obj X ⇉ L₁.obj X ⟶ L₀.obj X` in `A` conjugate to a right-adjoint fork
datum `(ρ : R₀ ⟶ R₁, d₀ d₁ : R₁ ⟶ R₂)` satisfying `ρ ≫ d₀ = ρ ≫ d₁`. -/
noncomputable def conjugateCofork
    {C A : Type*} [Category* C] [Category* A]
    {L₀ L₁ L₂ : C ⥤ A} {R₀ R₁ R₂ : A ⥤ C}
    (adj₀ : L₀ ⊣ R₀) (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ρ : R₀ ⟶ R₁) (d₀ d₁ : R₁ ⟶ R₂) (w : ρ ≫ d₀ = ρ ≫ d₁) (X : C) :
    Cofork (((conjugateEquiv adj₁ adj₂).symm d₀).app X)
      (((conjugateEquiv adj₁ adj₂).symm d₁).app X) :=
  Cofork.ofπ (((conjugateEquiv adj₀ adj₁).symm ρ).app X)
    (congr_app (conjugate_cofork_condition adj₀ adj₁ adj₂ w) X)

/-- Untagged definitional unfolding of `CategoryTheory.conjugateCofork`. -/
lemma conjugateCofork_def
    {C A : Type*} [Category* C] [Category* A]
    {L₀ L₁ L₂ : C ⥤ A} {R₀ R₁ R₂ : A ⥤ C}
    (adj₀ : L₀ ⊣ R₀) (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ρ : R₀ ⟶ R₁) (d₀ d₁ : R₁ ⟶ R₂) (w : ρ ≫ d₀ = ρ ≫ d₁) (X : C) :
    conjugateCofork adj₀ adj₁ adj₂ ρ d₀ d₁ w X =
      Cofork.ofπ (((conjugateEquiv adj₀ adj₁).symm ρ).app X)
        (congr_app (conjugate_cofork_condition adj₀ adj₁ adj₂ w) X) := rfl

/-- The apex of `CategoryTheory.conjugateCofork` at `X` is `L₀.obj X`. -/
@[simp, grind =]
lemma conjugateCofork_pt
    {C A : Type*} [Category* C] [Category* A]
    {L₀ L₁ L₂ : C ⥤ A} {R₀ R₁ R₂ : A ⥤ C}
    (adj₀ : L₀ ⊣ R₀) (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ρ : R₀ ⟶ R₁) (d₀ d₁ : R₁ ⟶ R₂) (w : ρ ≫ d₀ = ρ ≫ d₁) (X : C) :
    (conjugateCofork adj₀ adj₁ adj₂ ρ d₀ d₁ w X).pt = L₀.obj X := rfl

/-- The coequalizing morphism of `CategoryTheory.conjugateCofork` at `X` is the inverse conjugate
mate of `ρ` evaluated at `X`. -/
@[simp, grind =]
lemma conjugateCofork_π
    {C A : Type*} [Category* C] [Category* A]
    {L₀ L₁ L₂ : C ⥤ A} {R₀ R₁ R₂ : A ⥤ C}
    (adj₀ : L₀ ⊣ R₀) (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ρ : R₀ ⟶ R₁) (d₀ d₁ : R₁ ⟶ R₂) (w : ρ ≫ d₀ = ρ ≫ d₁) (X : C) :
    (conjugateCofork adj₀ adj₁ adj₂ ρ d₀ d₁ w X).π =
      ((conjugateEquiv adj₀ adj₁).symm ρ).app X := rfl

/-- Adjoint descent-codescent duality: the conjugate cofork `CategoryTheory.conjugateCofork` at
`X : C` is a coequalizer in `A` if and only if for every test object `T : A`, the induced hom-set
fork `Hom(X, R₀(T)) ⟶ Hom(X, R₁(T)) ⇉ Hom(X, R₂(T))` is an equalizer in `Type*`. -/
theorem nonempty_isColimit_conjugateCofork_iff
    {C A : Type*} [Category* C] [Category* A]
    {L₀ L₁ L₂ : C ⥤ A} {R₀ R₁ R₂ : A ⥤ C}
    (adj₀ : L₀ ⊣ R₀) (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ρ : R₀ ⟶ R₁) (d₀ d₁ : R₁ ⟶ R₂) (w : ρ ≫ d₀ = ρ ≫ d₁) (X : C) :
    Nonempty (IsColimit (conjugateCofork adj₀ adj₁ adj₂ ρ d₀ d₁ w X)) ↔
      ∀ T : A, Nonempty (IsLimit (Fork.ofι ((coyoneda.obj (op X)).map (ρ.app T))
        (by simp only [← _root_.CategoryTheory.Functor.map_comp, ← NatTrans.comp_app, w]) :
        Fork ((coyoneda.obj (op X)).map (d₀.app T)) ((coyoneda.obj (op X)).map (d₁.app T)))) := by
  rw [conjugateCofork_def]
  constructor
  · rintro ⟨hc⟩ T
    rw [Types.type_equalizer_iff_unique]
    intro y hy
    let g' : L₁.obj X ⟶ T := (adj₁.homEquiv X T).symm y
    have hg' : ((conjugateEquiv adj₁ adj₂).symm d₀).app X ≫ g' =
        ((conjugateEquiv adj₁ adj₂).symm d₁).app X ≫ g' := by
      apply (adj₂.homEquiv X T).injective
      rw [homEquiv_conjugateEquiv_symm_comp adj₁ adj₂ d₀ X g',
        homEquiv_conjugateEquiv_symm_comp adj₁ adj₂ d₁ X g', Equiv.apply_symm_apply]
      exact hy
    let s := Cofork.ofπ g' hg'
    have hfac : ((conjugateEquiv adj₀ adj₁).symm ρ).app X ≫ hc.desc s = g' :=
      hc.fac s WalkingParallelPair.one
    refine ⟨adj₀.homEquiv X T (hc.desc s), ?_, fun x hx ↦ ?_⟩
    · simp only [flip_obj_obj, yoneda_obj_obj, flip_obj_map, yoneda_map_app, TypeCat.hom_ofHom,
        TypeCat.Fun.coe_mk]
      rw [← homEquiv_conjugateEquiv_symm_comp adj₀ adj₁ ρ X, hfac, Equiv.apply_symm_apply]
    · apply (adj₀.homEquiv X T).symm.injective
      rw [Equiv.symm_apply_apply]
      refine Cofork.IsColimit.hom_ext hc ?_
      simp only [Cofork.π_ofπ, hfac]
      apply (adj₁.homEquiv X T).injective
      rw [homEquiv_conjugateEquiv_symm_comp adj₀ adj₁ ρ X, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact hx
  · intro h
    refine ⟨Cofork.IsColimit.mk' _ fun s ↦ ?_⟩
    have hs := (Types.type_equalizer_iff_unique ((coyoneda.obj (op X)).map (ρ.app s.pt))
      (by simp only [← _root_.CategoryTheory.Functor.map_comp, ← NatTrans.comp_app, w])).mp
      (h s.pt)
    have hcond : adj₁.homEquiv X s.pt s.π ≫ d₀.app s.pt =
        adj₁.homEquiv X s.pt s.π ≫ d₁.app s.pt := by
      rw [← homEquiv_conjugateEquiv_symm_comp adj₁ adj₂ d₀ X s.π,
        ← homEquiv_conjugateEquiv_symm_comp adj₁ adj₂ d₁ X s.π, s.condition]
    have hex : ∃! x, ((coyoneda.obj (op X)).map (ρ.app s.pt)) x = adj₁.homEquiv X s.pt s.π :=
      hs (adj₁.homEquiv X s.pt s.π) hcond
    refine ⟨(adj₀.homEquiv X s.pt).symm hex.choose, ?_, fun {m} hm ↦ ?_⟩
    · simp only [Cofork.π_ofπ]
      apply (adj₁.homEquiv X s.pt).injective
      rw [homEquiv_conjugateEquiv_symm_comp adj₀ adj₁ ρ X, Equiv.apply_symm_apply]
      exact hex.choose_spec.1
    · apply (adj₀.homEquiv X s.pt).injective
      rw [Equiv.apply_symm_apply]
      refine hex.choose_spec.2 (adj₀.homEquiv X s.pt m) ?_
      simp only [flip_obj_obj, yoneda_obj_obj, flip_obj_map, yoneda_map_app, TypeCat.hom_ofHom,
        TypeCat.Fun.coe_mk]
      rw [← homEquiv_conjugateEquiv_symm_comp adj₀ adj₁ ρ X m]
      exact congrArg (adj₁.homEquiv X s.pt) hm

/-- Whenever `(R₀(T) ⟶ R₁(T) ⇉ R₂(T))` is an equalizer in `C` for every `T : A`, the conjugate
codescent cofork `(L₂(X) ⇉ L₁(X) ⟶ L₀(X))` is a coequalizer in `A` for every `X : C`. -/
noncomputable def isColimitConjugateCoforkOfEqualizer
    {C A : Type*} [Category* C] [Category* A]
    {L₀ L₁ L₂ : C ⥤ A} {R₀ R₁ R₂ : A ⥤ C}
    (adj₀ : L₀ ⊣ R₀) (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ρ : R₀ ⟶ R₁) (d₀ d₁ : R₁ ⟶ R₂) (w : ρ ≫ d₀ = ρ ≫ d₁)
    (hlim : ∀ T : A, IsLimit (Fork.ofι (ρ.app T) (by simp only [← NatTrans.comp_app, w]) :
      Fork (d₀.app T) (d₁.app T)))
    (X : C) :
    IsColimit (conjugateCofork adj₀ adj₁ adj₂ ρ d₀ d₁ w X) :=
  ((nonempty_isColimit_conjugateCofork_iff adj₀ adj₁ adj₂ ρ d₀ d₁ w X).mpr fun T ↦
    ⟨isLimitForkMapOfIsLimit (coyoneda.obj (op X)) (by simp only [← NatTrans.comp_app, w])
      (hlim T)⟩).some

/-- Untagged definitional unfolding of `CategoryTheory.isColimitConjugateCoforkOfEqualizer`. -/
lemma isColimitConjugateCoforkOfEqualizer_def
    {C A : Type*} [Category* C] [Category* A]
    {L₀ L₁ L₂ : C ⥤ A} {R₀ R₁ R₂ : A ⥤ C}
    (adj₀ : L₀ ⊣ R₀) (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ρ : R₀ ⟶ R₁) (d₀ d₁ : R₁ ⟶ R₂) (w : ρ ≫ d₀ = ρ ≫ d₁)
    (hlim : ∀ T : A, IsLimit (Fork.ofι (ρ.app T) (by simp only [← NatTrans.comp_app, w]) :
      Fork (d₀.app T) (d₁.app T)))
    (X : C) :
    isColimitConjugateCoforkOfEqualizer adj₀ adj₁ adj₂ ρ d₀ d₁ w hlim X =
      ((nonempty_isColimit_conjugateCofork_iff adj₀ adj₁ adj₂ ρ d₀ d₁ w X).mpr fun T ↦
        ⟨isLimitForkMapOfIsLimit (coyoneda.obj (op X)) (by simp only [← NatTrans.comp_app, w])
          (hlim T)⟩).some :=
  rfl

/-- Factorization identity for descents out of
`CategoryTheory.isColimitConjugateCoforkOfEqualizer`. -/
@[reassoc, grind =]
lemma isColimitConjugateCoforkOfEqualizer_π_desc
    {C A : Type*} [Category* C] [Category* A]
    {L₀ L₁ L₂ : C ⥤ A} {R₀ R₁ R₂ : A ⥤ C}
    (adj₀ : L₀ ⊣ R₀) (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (ρ : R₀ ⟶ R₁) (d₀ d₁ : R₁ ⟶ R₂) (w : ρ ≫ d₀ = ρ ≫ d₁)
    (hlim : ∀ T : A, IsLimit (Fork.ofι (ρ.app T) (by simp only [← NatTrans.comp_app, w]) :
      Fork (d₀.app T) (d₁.app T)))
    (X : C)
    (s : Cofork (((conjugateEquiv adj₁ adj₂).symm d₀).app X)
      (((conjugateEquiv adj₁ adj₂).symm d₁).app X)) :
    ((conjugateEquiv adj₀ adj₁).symm ρ).app X ≫
      (isColimitConjugateCoforkOfEqualizer adj₀ adj₁ adj₂ ρ d₀ d₁ w hlim X).desc s = s.π :=
  (isColimitConjugateCoforkOfEqualizer adj₀ adj₁ adj₂ ρ d₀ d₁ w hlim X).fac s
    WalkingParallelPair.one

/-- Active `[Nontrivial]` witness for `CategoryTheory.isColimitConjugateCoforkOfEqualizer` on
`Type 0` evaluated at `Bool`. -/
theorem exists_isColimit_conjugateCofork :
    ∃ X : Type 0, Nontrivial X ∧
      Nonempty (IsColimit (conjugateCofork (Adjunction.id (C := Type 0)) Adjunction.id Adjunction.id
        (𝟙 (𝟭 (Type 0))) (𝟙 (𝟭 (Type 0))) (𝟙 (𝟭 (Type 0))) rfl X)) :=
  ⟨Bool, inferInstanceAs (Nontrivial Bool),
    ⟨isColimitConjugateCoforkOfEqualizer Adjunction.id Adjunction.id Adjunction.id
      (𝟙 (𝟭 (Type 0))) (𝟙 (𝟭 (Type 0))) (𝟙 (𝟭 (Type 0))) rfl
      (fun _ ↦ Fork.IsLimit.mk _ (fun s ↦ s.ι) (fun s ↦ Category.comp_id s.ι)
        (fun _ m hm ↦ (Category.comp_id m).symm.trans hm))
      Bool⟩⟩

end CategoryTheory

end ConjugateCodescentCofork
