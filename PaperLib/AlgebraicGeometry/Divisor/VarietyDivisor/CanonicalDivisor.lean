/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Divisor.VarietyDivisor.WeilQCartier

import PaperLib.AlgebraicGeometry.RegularLocus.Smooth

/-!
# Canonical Sheaves, Divisor-Sheaf Restriction, and Canonical Divisors $K_X$

This module develops canonical-divisor theory on smooth and normal Noetherian integral schemes,
proved unconditionally under standard Lean axioms inside
`namespace PaperLib.AlgebraicGeometry.Divisor`:

1. **Open-restriction compatibility of divisor sheaves**: canonical isomorphisms
   `(Scheme.rationalFunctions X).restrict U.ι ≅ Scheme.rationalFunctions U.toScheme` and
   `(SchemeWeilDivisor.sheaf D).restrict U.ι ≅ SchemeWeilDivisor.sheaf (D|_U)` for every nonempty
   open subscheme $U \subseteq X$ of a locally Noetherian normal integral scheme, together with
   their section-level and inclusion-commutativity characterizations and local principality of any
   Weil divisor whose divisorial sheaf is invertible.
2. **Existence, uniqueness, and open restriction of canonical divisors**: existence, local
   principality, Cartier index `1`, and linear-equivalence uniqueness of canonical divisors on
   smooth Noetherian integral schemes; reduction to the smooth locus and codimension-$\ge 2$
   existence and uniqueness on normal Noetherian integral schemes (hence over any perfect field);
   and open-subscheme permanence `isCanonicalDivisor_restrictOpen`.
3. **Affine and projective examples**: `0` is a canonical divisor on `Spec K[X]` over any field
   `K`, with concrete examples on $\mathrm{Spec}\,\mathbb{Q}[X]$ and $\mathbb{P}^1_{\mathbb{Q}}$
   distinguishing trivial from nontrivial canonical classes.

## Main definitions

* `PaperLib.AlgebraicGeometry.Divisor.restrictRationalFunctionsIso`: canonical isomorphism
  `(Scheme.rationalFunctions X).restrict U.ι ≅ Scheme.rationalFunctions U.toScheme` for a nonempty
  open subscheme $U \subseteq X$ of an integral scheme.
* `PaperLib.AlgebraicGeometry.Divisor.restrictSheafIsoSheafRestrictOpen`: canonical isomorphism
  `(SchemeWeilDivisor.sheaf D).restrict U.ι ≅ SchemeWeilDivisor.sheaf (D|_U)` for a Weil divisor
  $D$ on a locally Noetherian normal integral scheme $X$.

## Main results

* `PaperLib.AlgebraicGeometry.Divisor.rationalFunctionsEquiv_restrictRationalFunctionsIso_hom_app`
  and `PaperLib.AlgebraicGeometry.Divisor.restrictSheafIsoSheafRestrictOpen_hom_comp_sheafι`:
  compatibility of the open-restriction isomorphisms with function fields and inclusions into
  rational-function sheaves.
* `PaperLib.AlgebraicGeometry.Divisor.isLocallyPrincipal_of_nonempty_iso_invertibleSheaf`: on a
  normal Noetherian integral scheme, a Weil divisor whose divisorial sheaf is invertible is locally
  principal.
* `PaperLib.AlgebraicGeometry.Divisor.exists_isCanonicalDivisor_of_smooth`,
  `PaperLib.AlgebraicGeometry.Divisor.isLocallyPrincipal_of_isCanonicalDivisor_of_smooth`,
  `PaperLib.AlgebraicGeometry.Divisor.cartierIndex_eq_one_of_isCanonicalDivisor_of_smooth`, and
  `PaperLib.AlgebraicGeometry.Divisor.linearlyEquivalent_of_isCanonicalDivisor_of_smooth`:
  existence, local principality, Cartier index `1`, and uniqueness up to linear equivalence on
  smooth Noetherian integral schemes.
* `PaperLib.AlgebraicGeometry.Divisor.isCanonicalDivisor_iff_restrictOpen_smoothLocus`,
  `PaperLib.AlgebraicGeometry.Divisor.exists_isCanonicalDivisor_of_normal`,
  `PaperLib.AlgebraicGeometry.Divisor.linearlyEquivalent_of_isCanonicalDivisor`,
  `PaperLib.AlgebraicGeometry.Divisor.exists_isCanonicalDivisor_of_perfectField`,
  `PaperLib.AlgebraicGeometry.Divisor.linearlyEquivalent_of_isCanonicalDivisor_of_perfectField`,
  and `PaperLib.AlgebraicGeometry.Divisor.isCanonicalDivisor_restrictOpen`: smooth-locus reduction,
  existence and uniqueness on normal schemes with codimension-$\ge 2$ non-smooth locus (in
  particular over any perfect field), and open restriction of canonical divisors.
* `PaperLib.AlgebraicGeometry.Divisor.isCanonicalDivisor_zero_spec_polynomial`: `0` is a canonical
  divisor on `Spec K[X]` over any field `K`.

## References

* [R. Hartshorne, *Algebraic Geometry*][har77] (1977), Graduate Texts in Mathematics 52,
  Springer-Verlag, New York–Heidelberg, Ch. II, §§6–8, doi:10.1007/978-1-4757-3849-0,
  ISBN 0-387-90244-9.
* J. Kollár and S. Mori, *Birational Geometry of Algebraic Varieties*, Cambridge Tracts in
  Mathematics 134, Cambridge University Press, 1998, doi:10.1017/cbo9780511662560,
  ISBN 9780521632775.
* F. Sakai, *Weil divisors on normal surfaces*, Duke Math. J. **51** (1984), no. 4, 877–887,
  doi:10.1215/s0012-7094-84-05138-x.
* Y. Kawamata, *Subadjunction of log canonical divisors for a subvariety of codimension 2*,
  Contemp. Math. **207** (1997), 79–88, doi:10.1090/conm/207/02721.

## Tags

canonical divisor, canonical sheaf, divisorial sheaf, open restriction, Weil divisor, smooth locus
-/

public section

open AlgebraicGeometry CategoryTheory Opposite Order TopologicalSpace
open PaperLib.AlgebraicGeometry.WeilQCartier TauCeti.AlgebraicGeometry
open scoped TensorProduct Polynomial

universe u

namespace PaperLib.AlgebraicGeometry.Divisor

noncomputable section

/-! ### Section 1: Open Restriction of Divisor Sheaves and Invertibility -/

section OpenImmersionHelpers

variable {X : Scheme.{u}}

private lemma nonempty_image_openImmersion (U : X.Opens) (W : U.toScheme.Opens) [hW : Nonempty W] :
    Nonempty (U.ι ''ᵁ W) :=
  ⟨⟨U.ι hW.some.1, ⟨_, hW.some.2, rfl⟩⟩⟩

private lemma eq_bot_of_not_nonempty (W : X.Opens) (hW : ¬ Nonempty W) : W = ⊥ :=
  (Opens.not_nonempty_iff_eq_bot W).mp fun hne ↦ hW (Set.nonempty_coe_sort.mpr hne)

private lemma smul_restrictAppIso_hom_apply (M : X.Modules) (U : X.Opens) (W : U.toScheme.Opens)
    (r : Γ(U.toScheme, W)) (s : Γ(M.restrict U.ι, W)) :
    ((M.restrictAppIso U.ι W).hom (r • s)) =
      (U.ι.appIso W).inv r • (M.restrictAppIso U.ι W).hom s := by
  simp

private lemma map_restrictAppIso_hom_apply (M : X.Modules) (U : X.Opens)
    {W₁ W₂ : U.toScheme.Opensᵒᵖ} (g : W₁ ⟶ W₂) (s : Γ(M.restrict U.ι, W₁.unop)) :
    (M.restrictAppIso U.ι W₂.unop).hom ((M.restrict U.ι).presheaf.map g s) =
      M.presheaf.map (.op <| homOfLE <| Scheme.Hom.image_mono _ (leOfHom g.unop))
        ((M.restrictAppIso U.ι W₁.unop).hom s) :=
  congrArg (fun φ ↦ φ s) (Scheme.Modules.map_restrictAppIso_hom U.ι M g)

end OpenImmersionHelpers

section RationalFunctionsRestrict

variable {X : Scheme.{u}} [IsIntegral X]

private lemma germToFunctionField_appIso_inv (U : X.Opens) [Nonempty U] (W : U.toScheme.Opens)
    [Nonempty W] [Nonempty (U.ι ''ᵁ W)] (r : Γ(U.toScheme, W)) :
    U.ι.functionFieldMap.hom (X.germToFunctionField (U.ι ''ᵁ W) ((U.ι.appIso W).inv r)) =
      U.toScheme.germToFunctionField W r := by
  have h1 := congrArg (fun k ↦ k ((U.ι.appIso W).inv r))
    (U.ι.germToFunctionField_functionFieldMap (U.ι ''ᵁ W))
  simp only [CommRingCat.comp_apply] at h1
  refine h1.trans ?_
  have happ : U.ι.app (U.ι ''ᵁ W) ((U.ι.appIso W).inv r) =
      U.toScheme.presheaf.map (eqToHom (U.ι.preimage_image_eq W)).op r :=
    congr($(U.ι.appIso_inv_app W) r)
  change U.toScheme.germToFunctionField (U.ι ⁻¹ᵁ (U.ι ''ᵁ W))
      (U.ι.app (U.ι ''ᵁ W) ((U.ι.appIso W).inv r)) = _
  rw [happ]
  exact U.toScheme.presheaf.germ_res_apply (eqToHom (U.ι.preimage_image_eq W))
    (genericPoint U.toScheme) _ r

private lemma bijective_functionFieldMap_openImmersion (U : X.Opens) [Nonempty U] :
    Function.Bijective U.ι.functionFieldMap.hom := by
  refine ⟨U.ι.functionFieldMap.hom.injective, fun z ↦ ?_⟩
  have : IsIso (U.ι.stalkMap (genericPoint U.toScheme)) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 (genericPoint U.toScheme)
  obtain ⟨y, rfl⟩ :=
    (ConcreteCategory.bijective_of_isIso (U.ι.stalkMap (genericPoint U.toScheme))).surjective z
  refine ⟨algebraMap (X.presheaf.stalk (U.ι (genericPoint U.toScheme))) X.functionField y, ?_⟩
  rw [U.ι.functionFieldMap_algebraMap_stalk]
  change (U.toScheme.presheaf.stalkSpecializes _).hom _ = _
  simp

private def restrictRationalFunctionsComponentIsoPos (U : X.Opens) [Nonempty U]
    (W : U.toScheme.Opensᵒᵖ) [Nonempty W.unop] [Nonempty (U.ι ''ᵁ W.unop)] :
    ((Scheme.rationalFunctions X).restrict U.ι).val.obj W ≅
      (Scheme.rationalFunctions U.toScheme).val.obj W := by
  let eK : X.functionField ≃+* U.toScheme.functionField :=
    RingEquiv.ofBijective U.ι.functionFieldMap.hom (bijective_functionFieldMap_openImmersion U)
  let rIso := (Scheme.rationalFunctions X).restrictAppIso U.ι W.unop
  let fW := Scheme.rationalFunctionsEquiv W.unop
  let fImg := Scheme.rationalFunctionsEquiv (U.ι ''ᵁ W.unop)
  let eAdd : Γ((Scheme.rationalFunctions X).restrict U.ι, W.unop) ≃+
      Γ(Scheme.rationalFunctions U.toScheme, W.unop) :=
    { toFun := fun x ↦ fW.symm (eK (fImg (rIso.hom x)))
      invFun := fun y ↦ rIso.inv (fImg.symm (eK.symm (fW y)))
      left_inv := fun x ↦ by
        change rIso.inv (fImg.symm (eK.symm (fW (fW.symm (eK (fImg (rIso.hom x))))))) = x
        rw [fW.apply_symm_apply, eK.symm_apply_apply, fImg.symm_apply_apply]
        exact ConcreteCategory.congr_hom rIso.hom_inv_id x
      right_inv := fun y ↦ by
        change fW.symm (eK (fImg (rIso.hom (rIso.inv (fImg.symm (eK.symm (fW y))))))) = y
        have hr : rIso.hom (rIso.inv (fImg.symm (eK.symm (fW y)))) =
            fImg.symm (eK.symm (fW y)) := ConcreteCategory.congr_hom rIso.inv_hom_id _
        rw [hr, fImg.apply_symm_apply, eK.apply_symm_apply, fW.symm_apply_apply]
      map_add' := fun x y ↦ by simp [fW, fImg, eK] }
  refine ModuleCat.isoMk (AddEquiv.toAddCommGrpIso eAdd) fun (r : Γ(U.toScheme, W.unop)) ↦ ?_
  refine AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun
      (s : Γ((Scheme.rationalFunctions X).restrict U.ι, W.unop)) ↦ ?_
  apply fW.injective
  have heAdd (x : Γ((Scheme.rationalFunctions X).restrict U.ι, W.unop)) :
      eAdd x = fW.symm (U.ι.functionFieldMap.hom (fImg (rIso.hom x))) := rfl
  change fW (r • eAdd s) = fW (eAdd (r • s))
  rw [LinearEquiv.map_smul, heAdd s, heAdd (r • s), LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, smul_restrictAppIso_hom_apply, LinearEquiv.map_smul,
    Algebra.smul_def, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
    RingHom.algebraMap_toAlgebra, map_mul, germToFunctionField_appIso_inv U W.unop r]

private def restrictRationalFunctionsComponentIso (U : X.Opens) [Nonempty U]
    (W : U.toScheme.Opensᵒᵖ) :
    ((Scheme.rationalFunctions X).restrict U.ι).val.obj W ≅
      (Scheme.rationalFunctions U.toScheme).val.obj W := by
  classical
  by_cases hW : Nonempty W.unop
  · have _ : Nonempty W.unop := hW
    have _ : Nonempty (U.ι ''ᵁ W.unop) := nonempty_image_openImmersion U W.unop
    exact restrictRationalFunctionsComponentIsoPos U W
  · have hWbot : W.unop = ⊥ := eq_bot_of_not_nonempty W.unop hW
    have hImgbot : U.ι ''ᵁ W.unop = ⊥ := by rw [hWbot]; ext x; simp
    let rIso := (Scheme.rationalFunctions X).restrictAppIso U.ι W.unop
    have hSubImg : Subsingleton Γ(Scheme.rationalFunctions X, U.ι ''ᵁ W.unop) :=
      Scheme.subsingleton_rationalFunctions _ hImgbot
    have _ : Subsingleton Γ((Scheme.rationalFunctions X).restrict U.ι, W.unop) :=
      (ConcreteCategory.bijective_of_isIso rIso.hom).1.subsingleton
    have hSubW : Subsingleton Γ(Scheme.rationalFunctions U.toScheme, W.unop) :=
      Scheme.subsingleton_rationalFunctions _ hWbot
    let eAdd : Γ((Scheme.rationalFunctions X).restrict U.ι, W.unop) ≃+
        Γ(Scheme.rationalFunctions U.toScheme, W.unop) :=
      { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0,
        left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _,
        map_add' := fun _ _ ↦ Subsingleton.elim _ _ }
    exact ModuleCat.isoMk (AddEquiv.toAddCommGrpIso eAdd) fun _ ↦ by
      ext x; exact @Subsingleton.elim _ hSubW _ _

private lemma rationalFunctionsEquiv_componentIso_hom (U : X.Opens) [Nonempty U]
    (W : U.toScheme.Opens) [Nonempty W] [Nonempty (U.ι ''ᵁ W)]
    (s : Γ((Scheme.rationalFunctions X).restrict U.ι, W)) :
    Scheme.rationalFunctionsEquiv W
        (((restrictRationalFunctionsComponentIso U (op W)).hom.hom) s) =
      U.ι.functionFieldMap.hom (Scheme.rationalFunctionsEquiv (U.ι ''ᵁ W)
        (((Scheme.rationalFunctions X).restrictAppIso U.ι W).hom s)) := by
  dsimp only [restrictRationalFunctionsComponentIso]
  split_ifs
  dsimp only [restrictRationalFunctionsComponentIsoPos, ModuleCat.isoMk, AddEquiv.toAddCommGrpIso]
  exact (Scheme.rationalFunctionsEquiv W).apply_symm_apply _

/-- Canonical isomorphism `(Scheme.rationalFunctions X).restrict U.ι ≅ Scheme.rationalFunctions U`
for any nonempty open subscheme $U \subseteq X$. -/
def restrictRationalFunctionsIso (U : X.Opens) [Nonempty U] :
    (Scheme.rationalFunctions X).restrict U.ι ≅ Scheme.rationalFunctions U.toScheme := by
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk (restrictRationalFunctionsComponentIso U) fun {W₁ W₂} g ↦ ?_
  by_cases hW₂ : Nonempty W₂.unop
  · have _ : Nonempty W₂.unop := hW₂
    have _ : Nonempty W₁.unop := ⟨⟨hW₂.some.1, g.unop.le hW₂.some.2⟩⟩
    have _ : Nonempty (U.ι ''ᵁ W₂.unop) := nonempty_image_openImmersion U W₂.unop
    have _ : Nonempty (U.ι ''ᵁ W₁.unop) := nonempty_image_openImmersion U W₁.unop
    ext s
    let s' : Γ((Scheme.rationalFunctions X).restrict U.ι, W₁.unop) := s
    apply (Scheme.rationalFunctionsEquiv W₂.unop).injective
    have hL := rationalFunctionsEquiv_componentIso_hom U W₂.unop
      (((Scheme.rationalFunctions X).restrict U.ι).presheaf.map g s')
    have hR := rationalFunctionsEquiv_componentIso_hom U W₁.unop s'
    have hmap : Scheme.rationalFunctionsEquiv W₂.unop
        ((Scheme.rationalFunctions U.toScheme).presheaf.map g
          ((restrictRationalFunctionsComponentIso U W₁).hom.hom s')) =
        Scheme.rationalFunctionsEquiv W₁.unop
          ((restrictRationalFunctionsComponentIso U W₁).hom.hom s') :=
      Scheme.rationalFunctionsEquiv_map g.unop _
    change Scheme.rationalFunctionsEquiv W₂.unop
        ((restrictRationalFunctionsComponentIso U W₂).hom.hom
          (((Scheme.rationalFunctions X).restrict U.ι).presheaf.map g s')) =
      Scheme.rationalFunctionsEquiv W₂.unop
        ((Scheme.rationalFunctions U.toScheme).presheaf.map g
          ((restrictRationalFunctionsComponentIso U W₁).hom.hom s'))
    rw [hL, hmap, hR, map_restrictAppIso_hom_apply, Scheme.rationalFunctionsEquiv_map]
  · have hW₂bot : W₂.unop = ⊥ := eq_bot_of_not_nonempty W₂.unop hW₂
    have hSubW₂ : Subsingleton Γ(Scheme.rationalFunctions U.toScheme, W₂.unop) :=
      Scheme.subsingleton_rationalFunctions _ hW₂bot
    ext s
    exact @Subsingleton.elim _ hSubW₂ _ _

/-- On sections over any nonempty open $W \subseteq U$, `restrictRationalFunctionsIso U` acts via
the function-field isomorphism `U.ι.functionFieldMap`. -/
theorem rationalFunctionsEquiv_restrictRationalFunctionsIso_hom_app (U : X.Opens) [Nonempty U]
    (W : U.toScheme.Opens) [Nonempty W] [Nonempty (U.ι ''ᵁ W)]
    (s : Γ((Scheme.rationalFunctions X).restrict U.ι, W)) :
    Scheme.rationalFunctionsEquiv W ((restrictRationalFunctionsIso U).hom.app W s) =
      U.ι.functionFieldMap.hom (Scheme.rationalFunctionsEquiv (U.ι ''ᵁ W)
        (((Scheme.rationalFunctions X).restrictAppIso U.ι W).hom s)) :=
  rationalFunctionsEquiv_componentIso_hom U W s

end RationalFunctionsRestrict

section DivisorSheafRestrict

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]

/-- **Open-restriction compatibility of divisor sheaves:** for any nonempty open subscheme
$U \subseteq X$ of a locally Noetherian normal integral scheme and any Weil divisor $D$ on $X$,
$\mathcal{O}_X(D)|_U \cong \mathcal{O}_U(D|_U)$. -/
def restrictSheafIsoSheafRestrictOpen (U : X.Opens) [Nonempty U] (D : SchemeWeilDivisor X) :
    (SchemeWeilDivisor.sheaf D).restrict U.ι ≅
      SchemeWeilDivisor.sheaf (SchemeWeilDivisor.restrictOpen U D) := by
  -- Step 1: compose the restricted inclusion `𝒪_X(D)|_U ↪ 𝒦_X|_U` with `𝒦_X|_U ≅ 𝒦_U`.
  let φ : (SchemeWeilDivisor.sheaf D).restrict U.ι ⟶ Scheme.rationalFunctions U.toScheme :=
    (Scheme.Modules.restrictFunctor U.ι).map (SchemeWeilDivisor.sheafι D) ≫
      (restrictRationalFunctionsIso U).hom
  -- Step 2: match section membership in `𝒪_U(D|_U)` and `𝒪_X(D)` via order preservation
  -- along `U.ι`.
  have hmem_iff : ∀ (W : U.toScheme.Opens) (s : Γ((Scheme.rationalFunctions X).restrict U.ι, W)),
      ((restrictRationalFunctionsIso U).hom.app W s ∈
        SchemeWeilDivisor.sections (SchemeWeilDivisor.restrictOpen U D) W) ↔
      (((Scheme.rationalFunctions X).restrictAppIso U.ι W).hom s ∈
        SchemeWeilDivisor.sections D (U.ι ''ᵁ W)) := fun W s ↦ by
    by_cases hW : Nonempty W
    · have : Nonempty W := hW
      have : Nonempty (U.ι ''ᵁ W) := nonempty_image_openImmersion U W
      rw [SchemeWeilDivisor.mem_sections_iff, SchemeWeilDivisor.mem_sections_iff,
        rationalFunctionsEquiv_restrictRationalFunctionsIso_hom_app U W s,
        map_eq_zero_iff _ U.ι.functionFieldMap.hom.injective]
      refine or_congr_right ⟨fun h y hy ↦ ?_, fun h z hz ↦ ?_⟩
      · obtain ⟨u, huW, huy⟩ := hy
        let z : CodimensionOnePoint U.toScheme :=
          ⟨u, (coheight_eq_of_isOpenImmersion U.ι).symm.trans (huy ▸ y.2)⟩
        have hord := h z huW
        rw [SchemeWeilDivisor.coeff_restrictOpen,
          show SchemeWeilDivisor.openCodimensionOneInclusion U z = y from Subtype.ext huy,
          Scheme.ord_functionFieldMap U.ι, show U.ι (z : U.toScheme) = (y : X) from huy] at hord
        exact hord
      · have hord := h (SchemeWeilDivisor.openCodimensionOneInclusion U z) ⟨z.1, hz, rfl⟩
        rwa [SchemeWeilDivisor.coeff_restrictOpen, Scheme.ord_functionFieldMap U.ι]
    · have hWbot : W = ⊥ := eq_bot_of_not_nonempty W hW
      have hImgbot : U.ι ''ᵁ W = ⊥ := by rw [hWbot]; ext x; simp
      rw [SchemeWeilDivisor.sections_eq_top_of_eq_bot _ hWbot,
        SchemeWeilDivisor.sections_eq_top_of_eq_bot _ hImgbot]
      simp
  -- Step 3: verify sectionwise image containment, injectivity, and surjectivity of `φ`.
  have hcomp_app : ∀ (W : U.toScheme.Opens) (t : Γ((SchemeWeilDivisor.sheaf D).restrict U.ι, W)),
      ((Scheme.rationalFunctions X).restrictAppIso U.ι W).hom
          (((Scheme.Modules.restrictFunctor U.ι).map (SchemeWeilDivisor.sheafι D)).app W t) =
        Scheme.Modules.Hom.app (SchemeWeilDivisor.sheafι D) (U.ι ''ᵁ W)
          (((SchemeWeilDivisor.sheaf D).restrictAppIso U.ι W).hom t) := fun _ _ ↦ rfl
  have hφ : ∀ (W : U.toScheme.Opens) (t : Γ((SchemeWeilDivisor.sheaf D).restrict U.ι, W)),
      Scheme.Modules.Hom.app φ W t ∈
        SchemeWeilDivisor.sections (SchemeWeilDivisor.restrictOpen U D) W := fun W t ↦ by
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hmem_iff, hcomp_app]
    exact SchemeWeilDivisor.sheafι_app_mem D (U.ι ''ᵁ W) _
  have hinj : ∀ W : U.toScheme.Opens, Function.Injective (Scheme.Modules.Hom.app φ W) := fun W ↦ by
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.coe_comp]
    refine (ConcreteCategory.bijective_of_isIso
        ((restrictRationalFunctionsIso U).hom.app W)).injective.comp fun t₁ t₂ ht ↦ ?_
    have ht' := congrArg ((Scheme.rationalFunctions X).restrictAppIso U.ι W).hom ht
    rw [hcomp_app, hcomp_app] at ht'
    exact (ConcreteCategory.bijective_of_isIso
      ((SchemeWeilDivisor.sheaf D).restrictAppIso U.ι W).hom).injective
        (SchemeWeilDivisor.sheafι_app_injective D (U.ι ''ᵁ W) ht')
  have hsurj : ∀ (W : U.toScheme.Opens) (s : Γ(Scheme.rationalFunctions U.toScheme, W)),
      s ∈ SchemeWeilDivisor.sections (SchemeWeilDivisor.restrictOpen U D) W →
        ∃ t, Scheme.Modules.Hom.app φ W t = s := fun W s hs ↦ by
    let sX : Γ((Scheme.rationalFunctions X).restrict U.ι, W) :=
      (restrictRationalFunctionsIso U).inv.app W s
    have hsX_eq : (restrictRationalFunctionsIso U).hom.app W sX = s := by
      change ((restrictRationalFunctionsIso U).inv.app W ≫
        (restrictRationalFunctionsIso U).hom.app W) s = s
      rw [← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id, Scheme.Modules.Hom.id_app]
      rfl
    have hsX_mem := (hmem_iff W sX).mp (hsX_eq.symm ▸ hs)
    let t := ((SchemeWeilDivisor.sheaf D).restrictAppIso U.ι W).inv
      (SchemeWeilDivisor.sectionMk _ hsX_mem)
    refine ⟨t, ?_⟩
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    have hmap : ((Scheme.Modules.restrictFunctor U.ι).map (SchemeWeilDivisor.sheafι D)).app W t =
        sX :=
      (ConcreteCategory.bijective_of_isIso
        ((Scheme.rationalFunctions X).restrictAppIso U.ι W).hom).injective <| by
      rw [hcomp_app]
      exact SchemeWeilDivisor.sheafι_app_sectionMk _ hsX_mem
    rw [hmap, hsX_eq]
  -- Step 4: lift `φ` to an isomorphism `𝒪_X(D)|_U ≅ 𝒪_U(D|_U)`.
  have : IsIso (SchemeWeilDivisor.sheafLift (SchemeWeilDivisor.restrictOpen U D) φ hφ) :=
    SchemeWeilDivisor.isIso_sheafLift _ φ hφ hinj hsurj
  exact asIso (SchemeWeilDivisor.sheafLift (SchemeWeilDivisor.restrictOpen U D) φ hφ)

/-- The open-restriction isomorphism `𝒪_X(D)|_U ≅ 𝒪_U(D|_U)` commutes with the canonical inclusions
into the sheaves of rational functions. -/
theorem restrictSheafIsoSheafRestrictOpen_hom_comp_sheafι (U : X.Opens) [Nonempty U]
    (D : SchemeWeilDivisor X) :
    (restrictSheafIsoSheafRestrictOpen U D).hom ≫
        SchemeWeilDivisor.sheafι (SchemeWeilDivisor.restrictOpen U D) =
      (Scheme.Modules.restrictFunctor U.ι).map (SchemeWeilDivisor.sheafι D) ≫
        (restrictRationalFunctionsIso U).hom :=
  SchemeWeilDivisor.sheafLift_ι _ _ _

end DivisorSheafRestrict

section InvertibleDivisorSheaf

attribute [local instance] specializationOrder in
private lemma notMem_closure_of_ne_codimOne {X : Scheme.{u}} {y z : CodimensionOnePoint X}
    (hne : z ≠ y) : (y : X) ∉ closure ({(z : X)} : Set X) := fun hy ↦ by
  have hlt : (y : X) < (z : X) :=
    lt_of_le_of_ne (specializes_iff_mem_closure.mpr hy) (fun h ↦ hne (Subtype.ext h.symm))
  have hco := Order.coheight_strictAnti hlt (by simp [z.2])
  rw [y.2, z.2] at hco
  exact lt_irrefl 1 hco

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormalScheme X]

/-- **Local principality from invertibility of $\mathcal{O}_X(D)$:** on a normal Noetherian
integral scheme, any Weil divisor $D$ whose divisorial sheaf $\mathcal{O}_X(D)$ is isomorphic to
an invertible sheaf is locally principal. -/
theorem isLocallyPrincipal_of_nonempty_iso_invertibleSheaf {D : SchemeWeilDivisor X}
    (L : InvertibleSheaf X) (h : Nonempty (SchemeWeilDivisor.sheaf D ≅ L.obj)) :
    SchemeWeilDivisor.IsLocallyPrincipal D := by
  -- Step 1: realize `L` by a Cartier divisor `E` and represent `𝒪_X(E_Weil) ≅ 𝒪_X(D) ↪ 𝒦_X`
  -- by multiplication by a nonzero rational function `g ∈ K(X)`.
  obtain ⟨e⟩ := h
  obtain ⟨E, ⟨eE⟩⟩ := Scheme.CartierDivisor.exists_nonempty_iso_sheaf L
  let φ : SchemeWeilDivisor.sheaf E.toWeilDivisor ≅ SchemeWeilDivisor.sheaf D :=
    (Scheme.CartierDivisor.sheafIsoToWeilDivisorOfIsNormalScheme E).symm ≪≫ eE.symm ≪≫ e.symm
  have hElp := Scheme.CartierDivisor.isLocallyPrincipal_toWeilDivisor E
  obtain ⟨g, hg⟩ := hElp.exists_rationalFunctionsMul_eq (φ.hom ≫ SchemeWeilDivisor.sheafι D)
  have hg0 : g ≠ 0 := by
    intro hg0; subst hg0
    obtain ⟨U₀, s₀, hs₀⟩ := hElp.exists_sheafι_app_ne_zero
    have hU₀ : Nonempty U₀ := by
      by_contra hne
      have : Subsingleton Γ(Scheme.rationalFunctions X, U₀) :=
        Scheme.subsingleton_rationalFunctions U₀ (eq_bot_of_not_nonempty U₀ hne)
      exact hs₀ (Subsingleton.elim _ _)
    have h0 : Scheme.Modules.Hom.app (φ.hom ≫ SchemeWeilDivisor.sheafι D) U₀ s₀ = 0 := by
      apply (Scheme.rationalFunctionsEquiv U₀).injective
      rw [hg, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.rationalFunctionsEquiv_rationalFunctionsMul_app, zero_mul, map_zero]
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h0
    have hφ0 : φ.hom.app U₀ s₀ = 0 :=
      SchemeWeilDivisor.sheafι_app_injective D U₀ (h0.trans (map_zero _).symm)
    have hs0 : s₀ = 0 :=
      (ConcreteCategory.bijective_of_isIso (φ.hom.app U₀)).injective (hφ0.trans (map_zero _).symm)
    exact hs₀ (hs0 ▸ map_zero _)
  -- Step 2: define the locally principal divisor `F = E_Weil - div(g)` with the same sections
  -- as `D`.
  let γ : Additive X.functionFieldˣ := Additive.ofMul (Units.mk0 g hg0)
  let F := E.toWeilDivisor - (WeilDivisor.OrderSystem.ofScheme X).principalDivisor γ
  have hFlp : SchemeWeilDivisor.IsLocallyPrincipal F :=
    hElp.sub (SchemeWeilDivisor.isLocallyPrincipal_principalDivisor γ)
  have hγ : ((Additive.toMul γ : X.functionFieldˣ) : X.functionField) = g := by simp [γ]
  have hsec : ∀ U : X.Opens, SchemeWeilDivisor.sections D U = SchemeWeilDivisor.sections F U := by
    intro U
    have hD_r : (SchemeWeilDivisor.sections D U : Set _) =
        Set.range (Scheme.Modules.Hom.app (φ.hom ≫ SchemeWeilDivisor.sheafι D) U) := by
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.coe_comp, Set.range_comp,
        (ConcreteCategory.bijective_of_isIso (φ.hom.app U)).surjective.range_eq, Set.image_univ,
        SchemeWeilDivisor.range_sheafι_app]
    have hF_r : (SchemeWeilDivisor.sections F U : Set _) =
        Set.range (Scheme.Modules.Hom.app
          (SchemeWeilDivisor.sheafι E.toWeilDivisor ≫ Scheme.rationalFunctionsMul X g) U) := by
      rw [← hγ, ← SchemeWeilDivisor.sheafMul_ι γ E.toWeilDivisor, Scheme.Modules.Hom.comp_app,
        ConcreteCategory.coe_comp, Set.range_comp, ← SchemeWeilDivisor.sheafMulIso_hom,
        (ConcreteCategory.bijective_of_isIso
          ((SchemeWeilDivisor.sheafMulIso γ E.toWeilDivisor).hom.app U)).surjective.range_eq,
        Set.image_univ, SchemeWeilDivisor.range_sheafι_app]
    exact SetLike.coe_injective (by rw [hD_r, hg, hF_r])
  -- Step 3: deduce `D = F` coefficientwise at every codimension-one point `y ∈ X^{(1)}`.
  have hDF : D = F := WeilDivisor.ext fun y ↦ le_antisymm
    (by
      obtain ⟨u, hu⟩ := SchemeWeilDivisor.exists_orderAt_eq y (-WeilDivisor.coeff D y)
      let S : Set (CodimensionOnePoint X) :=
        {z | (SchemeWeilDivisor.orderAt z u ≠ 0 ∨ WeilDivisor.coeff D z ≠ 0) ∧ z ≠ y}
      have hSfin : S.Finite :=
        ((SchemeWeilDivisor.finite_support_orderAt u).union D.support.finite_toSet).subset
          fun z hz ↦ hz.1.imp id (Finsupp.mem_support_iff.mpr)
      let Zset : Set X := ⋃ z ∈ S, closure ({(z : X)} : Set X)
      have hyU : (y : X) ∈ Zsetᶜ := by
        simp only [Zset, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        exact fun z hz ↦ notMem_closure_of_ne_codimOne hz.2
      let U : X.Opens := ⟨Zsetᶜ, (hSfin.isClosed_biUnion fun _ _ ↦ isClosed_closure).isOpen_compl⟩
      have : Nonempty U := ⟨⟨y, hyU⟩⟩
      let c : X.functionField := (Additive.toMul u : X.functionFieldˣ)
      have hcD : (Scheme.rationalFunctionsEquiv U).symm c ∈ SchemeWeilDivisor.sections D U := by
        refine SchemeWeilDivisor.rationalFunctionsEquiv_symm_mem_sections fun z hz ↦ ?_
        by_cases hzy : z = y
        · subst hzy
          rw [← SchemeWeilDivisor.orderAt_apply, hu]
        · have hznot : z ∉ S := fun hzS ↦
            hz (Set.mem_biUnion hzS (subset_closure (Set.mem_singleton _)))
          have hord0 : SchemeWeilDivisor.orderAt z u = 0 :=
            by_contra fun hne ↦ hznot ⟨Or.inl hne, hzy⟩
          have hcoeff0 : WeilDivisor.coeff D z = 0 :=
            by_contra fun hne ↦ hznot ⟨Or.inr hne, hzy⟩
          rw [← SchemeWeilDivisor.orderAt_apply, hord0, hcoeff0, neg_zero]
      have hcF := (SchemeWeilDivisor.mem_sections.mp (hsec U ▸ hcD) y hyU).resolve_left (by
        rw [LinearEquiv.apply_symm_apply]; exact Units.ne_zero _)
      rw [LinearEquiv.apply_symm_apply, ← SchemeWeilDivisor.orderAt_apply, hu] at hcF
      omega)
    (by
      obtain ⟨U, hyU, f, hf⟩ := SchemeWeilDivisor.isLocallyPrincipal_iff.mp hFlp (y : X)
      have : Nonempty U := ⟨⟨y, hyU⟩⟩
      have hm := (hsec U).symm ▸ SchemeWeilDivisor.inv_localEquation_mem_sections hf
      have hb := (SchemeWeilDivisor.mem_sections.mp hm y hyU).resolve_left (by
        rw [LinearEquiv.apply_symm_apply, inv_eq_zero]; exact Units.ne_zero _)
      rw [LinearEquiv.apply_symm_apply, Scheme.ord_inv, ← SchemeWeilDivisor.orderAt_apply,
        ← hf y hyU] at hb
      omega)
  exact hDF ▸ hFlp

end InvertibleDivisorSheaf

/-! ### Section 2: Canonical Divisors on Smooth and Normal Varieties -/

section CanonicalDivisor

variable (k : Type u) [Field k] {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
  [IsIntegral X] [IsNoetherian X]

section SmoothCanonical

variable [Smooth (X ↘ Spec (.of k))]

/-- **Existence of a canonical divisor on a smooth Noetherian integral scheme over $k$.** -/
theorem exists_isCanonicalDivisor_of_smooth :
    have : IsNormalScheme X := (IsRegular.of_smooth (X ↘ Spec (.of k))).isNormal
    ∃ K : SchemeWeilDivisor X, K.IsCanonicalDivisor k := by
  have : IsRegular X := IsRegular.of_smooth (X ↘ Spec (.of k))
  obtain ⟨D, ⟨e⟩⟩ := Scheme.CartierDivisor.exists_nonempty_iso_sheaf
    (AlgebraicGeometry.canonicalSheaf k X)
  exact ⟨D.toWeilDivisor, (SchemeWeilDivisor.isCanonicalDivisor_iff_of_smooth k _).mpr
    ⟨(Scheme.CartierDivisor.sheafIsoToWeilDivisorOfIsNormalScheme D).symm ≪≫ e.symm⟩⟩

/-- Every canonical divisor on a smooth Noetherian integral scheme over $k$ is locally
principal. -/
theorem isLocallyPrincipal_of_isCanonicalDivisor_of_smooth {K : SchemeWeilDivisor X}
    (hK : have : IsNormalScheme X := (IsRegular.of_smooth (X ↘ Spec (.of k))).isNormal
      K.IsCanonicalDivisor k) :
    SchemeWeilDivisor.IsLocallyPrincipal K := by
  have : IsNormalScheme X := (IsRegular.of_smooth (X ↘ Spec (.of k))).isNormal
  exact isLocallyPrincipal_of_nonempty_iso_invertibleSheaf
    (AlgebraicGeometry.canonicalSheaf k X)
    ((SchemeWeilDivisor.isCanonicalDivisor_iff_of_smooth k K).mp hK)

/-- Every canonical divisor on a smooth Noetherian integral scheme over $k$ has Cartier index
`1`. -/
theorem cartierIndex_eq_one_of_isCanonicalDivisor_of_smooth {K : SchemeWeilDivisor X}
    (hK : have : IsNormalScheme X := (IsRegular.of_smooth (X ↘ Spec (.of k))).isNormal
      K.IsCanonicalDivisor k) :
    cartierIndex K = 1 :=
  (cartierIndex_eq_one_iff K).mpr (isLocallyPrincipal_of_isCanonicalDivisor_of_smooth k hK)

/-- **Uniqueness up to linear equivalence of canonical divisors on a smooth Noetherian integral
scheme over $k$.** -/
theorem linearlyEquivalent_of_isCanonicalDivisor_of_smooth {K₁ K₂ : SchemeWeilDivisor X}
    (h₁ : have : IsNormalScheme X := (IsRegular.of_smooth (X ↘ Spec (.of k))).isNormal
      K₁.IsCanonicalDivisor k)
    (h₂ : have : IsNormalScheme X := (IsRegular.of_smooth (X ↘ Spec (.of k))).isNormal
      K₂.IsCanonicalDivisor k) :
    (WeilDivisor.OrderSystem.ofScheme X).LinearlyEquivalent K₁ K₂ := by
  have : IsRegular X := IsRegular.of_smooth (X ↘ Spec (.of k))
  obtain ⟨e₁⟩ := (SchemeWeilDivisor.isCanonicalDivisor_iff_of_smooth k K₁).mp h₁
  obtain ⟨e₂⟩ := (SchemeWeilDivisor.isCanonicalDivisor_iff_of_smooth k K₂).mp h₂
  exact SchemeWeilDivisor.linearlyEquivalent_of_nonempty_iso_sheaf
    (isLocallyPrincipal_of_isCanonicalDivisor_of_smooth k h₁)
    (isLocallyPrincipal_of_isCanonicalDivisor_of_smooth k h₂) ⟨e₁ ≪≫ e₂.symm⟩

end SmoothCanonical

section NormalCanonical

private lemma nonempty_smoothLocus_of_codim_two {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of k))]
    [IsIntegral Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (hcodim : ∀ x : Y, x ∉ (Y ↘ Spec (.of k)).smoothLocus → 2 ≤ coheight x) :
    Nonempty (Y ↘ Spec (.of k)).smoothLocus :=
  ⟨⟨genericPoint Y, by
    by_contra hnot
    have h2 := hcodim (genericPoint Y) hnot
    rw [coheight_eq_zero.mpr Scheme.isMax_genericPoint] at h2
    exact absurd h2 (by decide)⟩⟩

private lemma mem_smoothLocus_of_codim_two {Y : Scheme.{u}} [Scheme.Over Y (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    (hcodim : ∀ x : Y, x ∉ (Y ↘ Spec (.of k)).smoothLocus → 2 ≤ coheight x)
    (y : CodimensionOnePoint Y) : (y : Y) ∈ (Y ↘ Spec (.of k)).smoothLocus := by
  by_contra hnot
  have h2 := hcodim (y : Y) hnot
  rw [y.2] at h2
  exact absurd h2 (by decide)

variable [IsNormalScheme X] [LocallyOfFiniteType (X ↘ Spec (.of k))]

/-- On a normal Noetherian integral $k$-scheme with nonempty smooth locus $U$, a Weil divisor $K$
is canonical iff its restriction $K|_U$ is canonical on $U$. -/
theorem isCanonicalDivisor_iff_restrictOpen_smoothLocus
    [Nonempty (X ↘ Spec (.of k)).smoothLocus] (K : SchemeWeilDivisor X) :
    K.IsCanonicalDivisor k ↔
      have : LocallyOfFiniteType ((X ↘ Spec (.of k)).smoothLocus.toScheme ↘ Spec (.of k)) :=
        have : Smooth ((X ↘ Spec (.of k)).smoothLocus.toScheme ↘ Spec (.of k)) :=
          Scheme.Hom.smooth_smoothLocus_ι_comp _
        inferInstance
      (SchemeWeilDivisor.restrictOpen (X ↘ Spec (.of k)).smoothLocus K).IsCanonicalDivisor k := by
  let U := (X ↘ Spec (.of k)).smoothLocus
  have : Smooth (U.toScheme ↘ Spec (.of k)) := Scheme.Hom.smooth_smoothLocus_ι_comp _
  have : LocallyOfFiniteType (U.toScheme ↘ Spec (.of k)) := inferInstance
  rw [SchemeWeilDivisor.isCanonicalDivisor_iff,
    SchemeWeilDivisor.isCanonicalDivisor_iff_of_smooth]
  let eRes := restrictSheafIsoSheafRestrictOpen U K
  exact ⟨fun ⟨e⟩ ↦ ⟨eRes.symm ≪≫ e⟩, fun ⟨e⟩ ↦ ⟨eRes ≪≫ e⟩⟩

/-- **Existence of a canonical divisor on a normal Noetherian integral scheme** whose non-smooth
locus has codimension at least $2$. -/
theorem exists_isCanonicalDivisor_of_normal
    (hcodim : ∀ x : X, x ∉ (X ↘ Spec (.of k)).smoothLocus → 2 ≤ coheight x) :
    ∃ K : SchemeWeilDivisor X, K.IsCanonicalDivisor k := by
  let U := (X ↘ Spec (.of k)).smoothLocus
  have : Nonempty U := nonempty_smoothLocus_of_codim_two k hcodim
  have : Smooth (U.toScheme ↘ Spec (.of k)) := Scheme.Hom.smooth_smoothLocus_ι_comp _
  have : NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι
  have : IsNoetherian U.toScheme := ⟨⟩
  obtain ⟨KU, hKU⟩ := exists_isCanonicalDivisor_of_smooth k (X := U.toScheme)
  refine ⟨SchemeWeilDivisor.extendByZeroOpen U KU, ?_⟩
  rw [isCanonicalDivisor_iff_restrictOpen_smoothLocus k,
    SchemeWeilDivisor.restrictOpen_extendByZeroOpen]
  exact hKU

/-- **Uniqueness up to linear equivalence of canonical divisors on a normal Noetherian integral
scheme** whose non-smooth locus has codimension at least $2$. -/
theorem linearlyEquivalent_of_isCanonicalDivisor
    (hcodim : ∀ x : X, x ∉ (X ↘ Spec (.of k)).smoothLocus → 2 ≤ coheight x)
    {K₁ K₂ : SchemeWeilDivisor X}
    (h₁ : K₁.IsCanonicalDivisor k) (h₂ : K₂.IsCanonicalDivisor k) :
    (WeilDivisor.OrderSystem.ofScheme X).LinearlyEquivalent K₁ K₂ := by
  let U := (X ↘ Spec (.of k)).smoothLocus
  have : Nonempty U := nonempty_smoothLocus_of_codim_two k hcodim
  have : Smooth (U.toScheme ↘ Spec (.of k)) := Scheme.Hom.smooth_smoothLocus_ι_comp _
  have : NoetherianSpace U.toScheme := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsLocallyNoetherian U.toScheme := isLocallyNoetherian_of_isOpenImmersion U.ι
  have : IsNoetherian U.toScheme := ⟨⟩
  have hlinU := linearlyEquivalent_of_isCanonicalDivisor_of_smooth k (X := U.toScheme)
    ((isCanonicalDivisor_iff_restrictOpen_smoothLocus k K₁).mp h₁)
    ((isCanonicalDivisor_iff_restrictOpen_smoothLocus k K₂).mp h₂)
  have hcl : SchemeWeilDivisor.restrictClassGroup U
      ((WeilDivisor.OrderSystem.ofScheme X).divisorClass K₁) =
      SchemeWeilDivisor.restrictClassGroup U
        ((WeilDivisor.OrderSystem.ofScheme X).divisorClass K₂) := by
    rw [SchemeWeilDivisor.restrictClassGroup_divisorClass,
      SchemeWeilDivisor.restrictClassGroup_divisorClass,
      WeilDivisor.OrderSystem.divisorClass_eq_iff]
    exact hlinU
  exact (WeilDivisor.OrderSystem.divisorClass_eq_iff _).mp
    ((SchemeWeilDivisor.restrictClassGroupEquivOfForallMem U
      (mem_smoothLocus_of_codim_two k hcodim)).injective hcl)

/-- Over a perfect field $k$, every normal Noetherian integral scheme locally of finite type over
$k$ admits a canonical divisor. -/
theorem exists_isCanonicalDivisor_of_perfectField [PerfectField k] :
    ∃ K : SchemeWeilDivisor X, K.IsCanonicalDivisor k :=
  exists_isCanonicalDivisor_of_normal k fun x hx ↦
    PaperLib.AlgebraicGeometry.Scheme.two_le_coheight_of_mem_nonRegularLocus <| by
      rw [PaperLib.AlgebraicGeometry.Scheme.Hom.nonRegularLocus_eq_nonSmoothLocus_of_perfectField
            (X ↘ Spec (.of k)),
        PaperLib.AlgebraicGeometry.Scheme.Hom.mem_nonSmoothLocus_iff]
      exact hx

/-- Over a perfect field $k$, any two canonical divisors on a normal Noetherian integral scheme
locally of finite type over $k$ are linearly equivalent. -/
theorem linearlyEquivalent_of_isCanonicalDivisor_of_perfectField [PerfectField k]
    {K₁ K₂ : SchemeWeilDivisor X}
    (h₁ : K₁.IsCanonicalDivisor k) (h₂ : K₂.IsCanonicalDivisor k) :
    (WeilDivisor.OrderSystem.ofScheme X).LinearlyEquivalent K₁ K₂ :=
  linearlyEquivalent_of_isCanonicalDivisor k (fun x hx ↦
    PaperLib.AlgebraicGeometry.Scheme.two_le_coheight_of_mem_nonRegularLocus <| by
      rw [PaperLib.AlgebraicGeometry.Scheme.Hom.nonRegularLocus_eq_nonSmoothLocus_of_perfectField
            (X ↘ Spec (.of k)),
        PaperLib.AlgebraicGeometry.Scheme.Hom.mem_nonSmoothLocus_iff]
      exact hx) h₁ h₂

/-- **Open restriction of a canonical divisor:** restricting a canonical divisor on $X / k$ to any
nonempty open subscheme $V \subseteq X$ yields a canonical divisor on $V / k$. -/
theorem isCanonicalDivisor_restrictOpen (V : X.Opens) [Nonempty V]
    {K : SchemeWeilDivisor X} (hK : K.IsCanonicalDivisor k) :
    have : LocallyOfFiniteType (V.toScheme ↘ Spec (.of k)) :=
      MorphismProperty.comp_mem @LocallyOfFiniteType V.ι (X ↘ Spec (.of k))
        inferInstance inferInstance
    (SchemeWeilDivisor.restrictOpen V K).IsCanonicalDivisor k := by
  -- Step 1: lift the open immersion `U_V ↪ V ↪ X` to a `k`-open immersion `j : U_V ↪ U_X`.
  have : LocallyOfFiniteType (V.toScheme ↘ Spec (.of k)) :=
    MorphismProperty.comp_mem @LocallyOfFiniteType V.ι (X ↘ Spec (.of k))
      inferInstance inferInstance
  have : LocallyOfFinitePresentation (V.toScheme ↘ Spec (.of k)) := inferInstance
  let UX := (X ↘ Spec (.of k)).smoothLocus
  let UV := (V.toScheme ↘ Spec (.of k)).smoothLocus
  have : Smooth (UX.toScheme ↘ Spec (.of k)) :=
    Scheme.Hom.smooth_smoothLocus_ι_comp (X ↘ Spec (.of k))
  have : Smooth (UV.toScheme ↘ Spec (.of k)) :=
    Scheme.Hom.smooth_smoothLocus_ι_comp (V.toScheme ↘ Spec (.of k))
  have hpre : UV = V.ι ⁻¹ᵁ UX :=
    (Scheme.Hom.preimage_smoothLocus_eq V.ι (X ↘ Spec (.of k))).symm
  have hsub : Set.range (UV.ι ≫ V.ι) ⊆ Set.range UX.ι := by
    rintro _ ⟨u, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hpre.le u.2
  let j : UV.toScheme ⟶ UX.toScheme := IsOpenImmersion.lift UX.ι (UV.ι ≫ V.ι) hsub
  have hj_fac : j ≫ UX.ι = UV.ι ≫ V.ι := IsOpenImmersion.lift_fac UX.ι (UV.ι ≫ V.ι) hsub
  have : IsOpenImmersion (j ≫ UX.ι) := by rw [hj_fac]; infer_instance
  have : IsOpenImmersion j := IsOpenImmersion.of_comp j UX.ι
  have : j.IsOver (Spec (.of k)) := ⟨by
    change j ≫ (UX.ι ≫ (X ↘ Spec (.of k))) = UV.ι ≫ (V.ι ≫ (X ↘ Spec (.of k)))
    rw [← Category.assoc, hj_fac, Category.assoc]⟩
  -- Step 2: transport `𝒪_X(K)|_{U_X} ≅ ω_{U_X/k}` along `j` to `𝒪_V(K|_V)|_{U_V} ≅ ω_{U_V/k}`.
  obtain ⟨eK⟩ := hK
  let ωUX := AlgebraicGeometry.canonicalSheaf k UX.toScheme
  exact ⟨(Scheme.Modules.restrictFunctor UV.ι).mapIso (restrictSheafIsoSheafRestrictOpen V K).symm
    ≪≫ ((Scheme.Modules.restrictFunctorComp UV.ι V.ι).app (SchemeWeilDivisor.sheaf K)).symm
    ≪≫ (Scheme.Modules.restrictFunctorCongr hj_fac.symm).app (SchemeWeilDivisor.sheaf K)
    ≪≫ (Scheme.Modules.restrictFunctorComp j UX.ι).app (SchemeWeilDivisor.sheaf K)
    ≪≫ (Scheme.Modules.restrictFunctor j).mapIso eK
    ≪≫ (Scheme.Modules.restrictFunctorIsoPullback j).app _
    ≪≫ eqToIso (InvertibleSheaf.pullback_obj_obj j ωUX).symm
    ≪≫ (SheafOfModules.isInvertible UV.toScheme).ι.mapIso
      (AlgebraicGeometry.pullbackCanonicalSheafIso k j)⟩

end NormalCanonical

end CanonicalDivisor

/-! ### Section 3: Affine and Projective Canonical-Divisor Examples -/

section Examples

private def polyIsoMvPolyOne (K : Type u) [Field K] :
    Spec (.of K[X]) ≅ Spec (.of (MvPolynomial (Fin 1) K)) :=
  Scheme.Spec.mapIso ((MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toCommRingCatIso.op)

private lemma polyIsoMvPolyOne_hom_over (K : Type u) [Field K] :
    (polyIsoMvPolyOne K).hom.IsOver (Spec (.of K)) := ⟨by
  dsimp [polyIsoMvPolyOne]
  rw [specOverSpec_over, specOverSpec_over, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro c
  exact (MvPolynomial.uniqueAlgEquiv K (Fin 1)).commutes c⟩

/-- On `Spec K[X]` over any field `K`, the zero Weil divisor is a canonical divisor. -/
theorem isCanonicalDivisor_zero_spec_polynomial (K : Type u) [Field K] :
    have : IsNormalScheme (Spec (.of K[X])) :=
      (inferInstance :
        PaperLib.AlgebraicGeometry.Scheme.IsNormalVarietyOver (X := Spec (.of K[X]))
          K).toIsNormalScheme
    (0 : SchemeWeilDivisor (Spec (.of K[X]))).IsCanonicalDivisor K := by
  have hSm : (Spec (.of K[X])).IsSmoothVarietyOver K := inferInstance
  have : Smooth (Spec (.of K[X]) ↘ Spec (.of K)) := hSm.toSmooth
  have : IsRegular (Spec (.of K[X])) := hSm.isRegular
  rw [SchemeWeilDivisor.isCanonicalDivisor_iff_of_smooth]
  let e := polyIsoMvPolyOne K
  have : e.hom.IsOver (Spec (.of K)) := polyIsoMvPolyOne_hom_over K
  have hκ : AlgebraicGeometry.canonicalClass K (Spec (.of K[X])) = 1 := by
    rw [← AlgebraicGeometry.pullback_canonicalClass_of_iso K e,
      AlgebraicGeometry.canonicalClass_mvPolynomial K 1, LineBundleClass.pullback_one]
  rw [AlgebraicGeometry.canonicalClass_def, LineBundleClass.mk_eq_one_iff] at hκ
  obtain ⟨eω⟩ := hκ
  exact ⟨SchemeWeilDivisor.unitIsoSheafZeroOfIsNormalScheme.symm ≪≫ eω.symm⟩

-- Non-degenerate smooth affine example (`Spec ℚ[X]`): smooth variety over `ℚ`, `ℚ`-factorial,
-- with `0` a canonical divisor of Cartier index `1`.
example :
    (Spec (.of ℚ[X])).IsSmoothVarietyOver ℚ ∧
      Scheme.IsQFactorial (Spec (.of ℚ[X])) ∧
      (0 : SchemeWeilDivisor (Spec (.of ℚ[X]))).IsCanonicalDivisor ℚ ∧
      cartierIndex (0 : SchemeWeilDivisor (Spec (.of ℚ[X]))) = 1 := by
  have hSm : (Spec (.of ℚ[X])).IsSmoothVarietyOver ℚ := inferInstance
  have : IsRegular (Spec (.of ℚ[X])) := hSm.isRegular
  exact ⟨hSm, isQFactorial_of_isRegular, isCanonicalDivisor_zero_spec_polynomial ℚ,
    cartierIndex_zero⟩

-- Non-degenerate smooth projective example (`ℙ¹_ℚ`): smooth projective variety over `ℚ`,
-- `ℚ`-factorial, admitting a canonical divisor of Cartier index `1`, while `0` is not canonical.
example :
    have : IsNormalScheme (projectiveLine ℚ) :=
      (inferInstance :
        PaperLib.AlgebraicGeometry.Scheme.IsNormalVarietyOver (X := projectiveLine ℚ)
          ℚ).toIsNormalScheme
    (projectiveLine ℚ).IsSmoothProjectiveVarietyOver ℚ ∧
      Scheme.IsQFactorial (projectiveLine ℚ) ∧
      (∃ K : SchemeWeilDivisor (projectiveLine ℚ),
        K.IsCanonicalDivisor ℚ ∧ cartierIndex K = 1) ∧
      ¬ (0 : SchemeWeilDivisor (projectiveLine ℚ)).IsCanonicalDivisor ℚ := by
  have hSP : (projectiveLine ℚ).IsSmoothProjectiveVarietyOver ℚ := inferInstance
  have hSm : (projectiveLine ℚ).IsSmoothVarietyOver ℚ := hSP.toIsSmoothVarietyOver
  have : IsRegular (projectiveLine ℚ) := hSm.isRegular
  have : IsNoetherian (projectiveLine ℚ) := hSm.toIsVarietyOver.isNoetherian
  obtain ⟨K, hK⟩ := exists_isCanonicalDivisor_of_smooth ℚ (X := projectiveLine ℚ)
  have hnot0 : ¬ (0 : SchemeWeilDivisor (projectiveLine ℚ)).IsCanonicalDivisor ℚ := by
    rw [SchemeWeilDivisor.isCanonicalDivisor_iff_of_smooth]
    rintro ⟨e⟩
    have hκ1 : AlgebraicGeometry.canonicalClass ℚ (projectiveLine ℚ) = 1 := by
      rw [AlgebraicGeometry.canonicalClass_def, LineBundleClass.mk_eq_one_iff]
      exact ⟨e.symm ≪≫ SchemeWeilDivisor.unitIsoSheafZeroOfIsNormalScheme.symm⟩
    have hdeg := congrArg (LineBundleClass.eulerDegree ℚ) hκ1
    rw [AlgebraicGeometry.canonicalClass_projectiveLine ℚ, LineBundleClass.eulerDegree_mk,
      projectiveLine.eulerDegree_twistingSheaf, LineBundleClass.eulerDegree_one] at hdeg
    norm_num at hdeg
  exact ⟨hSP, isQFactorial_of_isRegular,
    ⟨K, hK, cartierIndex_eq_one_of_isCanonicalDivisor_of_smooth ℚ hK⟩, hnot0⟩

end Examples

end

end PaperLib.AlgebraicGeometry.Divisor
