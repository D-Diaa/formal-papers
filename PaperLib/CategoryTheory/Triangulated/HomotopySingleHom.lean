module

public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# Single-Degree Internal-Hom Bifunctors on the Homotopy Category

For a commutative ring `R` and an integer degree `n : ℤ`, we construct the `R`-linear
internal-Hom bifunctor `PaperLib.CategoryTheory.homotopySingleHomBifunctor R n` on the homotopy
category `HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)` sending `(X, Y)` to the
`R`-module of homotopy classes of cochain maps `X ⟶ Y` concentrated as a single complex in
cohomological degree `n`.

We prove that this bifunctor vanishes whenever either object argument is a zero object, establish
that `HomotopyCategory.singleFunctor (ModuleCat.{u} R) n` induces an `R`-linear equivalence on
morphism modules, identify the endomorphism `R`-module of `R[n]` with `R` and the self-internal-Hom
complex of `R[0]` in degree `-a` with the shifted complex `R[0]⟦a⟧`, and classify when single
complexes `R[m]` and `R[n]` (or shifts `R[0]⟦a⟧` and `R[0]⟦b⟧`) are isomorphic over a
nontrivial commutative ring `R`. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.homotopySingleHomBifunctor`: the single-degree internal-Hom bifunctor on
  `HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)` in cohomological degree `n`, with
  definitional and evaluation API `PaperLib.CategoryTheory.homotopySingleHomBifunctor_def`,
  `PaperLib.CategoryTheory.homotopySingleHomBifunctor_obj_obj`,
  `PaperLib.CategoryTheory.homotopySingleHomBifunctor_obj_map`, and
  `PaperLib.CategoryTheory.homotopySingleHomBifunctor_map_app`.
* `PaperLib.CategoryTheory.homotopySingleFunctorHomLinearEquiv`: the `R`-linear equivalence on
  morphism modules induced by `HomotopyCategory.singleFunctor (ModuleCat.{u} R) n`, with API
  `PaperLib.CategoryTheory.homotopySingleFunctorHomLinearEquiv_def`,
  `PaperLib.CategoryTheory.homotopySingleFunctorHomLinearEquiv_apply`, and
  `PaperLib.CategoryTheory.homotopySingleFunctorHomLinearEquiv_symm_apply_map`.
* `PaperLib.CategoryTheory.homotopySingleSelfEndIso`: canonical `ModuleCat R` isomorphism between
  the endomorphism module of `R[n]` in the homotopy category and `R`, with API
  `PaperLib.CategoryTheory.homotopySingleSelfEndIso_def`,
  `PaperLib.CategoryTheory.homotopySingleSelfEndIso_hom_apply_map`, and
  `PaperLib.CategoryTheory.homotopySingleSelfEndIso_inv_apply`.
* `PaperLib.CategoryTheory.homotopySingleHomBifunctorSelfIso`: canonical isomorphism identifying the
  degree `-a` internal endomorphism complex of `R[0]` with `R[0]⟦a⟧`, with API
  `PaperLib.CategoryTheory.homotopySingleHomBifunctorSelfIso_def`,
  `PaperLib.CategoryTheory.homotopySingleHomBifunctorSelfIso_hom`, and
  `PaperLib.CategoryTheory.homotopySingleHomBifunctorSelfIso_inv`.

## Main results

* `PaperLib.CategoryTheory.isZero_homotopySingleHomBifunctor_of_isZero_left`,
  `PaperLib.CategoryTheory.isZero_homotopySingleHomBifunctor_zero_left`,
  `PaperLib.CategoryTheory.isZero_homotopySingleHomBifunctor_of_isZero_right`,
  `PaperLib.CategoryTheory.isZero_homotopySingleHomBifunctor_zero_right`: vanishing of
  `PaperLib.CategoryTheory.homotopySingleHomBifunctor R n` when either argument is zero.
* `PaperLib.CategoryTheory.bijective_homotopySingleFunctor_map`: bijectivity of
  `HomotopyCategory.singleFunctor (ModuleCat.{u} R) n` on morphism modules.
* `PaperLib.CategoryTheory.not_isZero_homotopySingleFunctor_self`,
  `PaperLib.CategoryTheory.nonempty_iso_homotopySingleFunctor_self_iff`,
  `PaperLib.CategoryTheory.nonempty_iso_shift_homotopySingleFunctor_self_iff`,
  `PaperLib.CategoryTheory.nonempty_iso_shift_self_homotopySingleFunctor_iff`: non-vanishing and
  shift orthogonality of `R[n]` over a nontrivial commutative ring `R`.

## Implementation notes

* `\label{sec:ct-tri-hsh-main}`: section overview of cohomological shifts and single complexes in
  `HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)`.
* `\label{con:ct-tri-hsh-bifunctor}`: `PaperLib.CategoryTheory.homotopySingleHomBifunctor`,
  `PaperLib.CategoryTheory.homotopySingleHomBifunctor_def`,
  `PaperLib.CategoryTheory.homotopySingleHomBifunctor_obj_obj`,
  `PaperLib.CategoryTheory.homotopySingleHomBifunctor_obj_map`,
  `PaperLib.CategoryTheory.homotopySingleHomBifunctor_map_app`.
* `\label{prop:ct-tri-hsh-properties}`:
  `PaperLib.CategoryTheory.isZero_homotopySingleHomBifunctor_of_isZero_left`,
  `PaperLib.CategoryTheory.isZero_homotopySingleHomBifunctor_zero_left`,
  `PaperLib.CategoryTheory.isZero_homotopySingleHomBifunctor_of_isZero_right`,
  `PaperLib.CategoryTheory.isZero_homotopySingleHomBifunctor_zero_right`,
  `PaperLib.CategoryTheory.bijective_homotopySingleFunctor_map`,
  `PaperLib.CategoryTheory.homotopySingleFunctorHomLinearEquiv`,
  `PaperLib.CategoryTheory.homotopySingleFunctorHomLinearEquiv_def`,
  `PaperLib.CategoryTheory.homotopySingleFunctorHomLinearEquiv_apply`,
  `PaperLib.CategoryTheory.homotopySingleFunctorHomLinearEquiv_symm_apply_map`,
  `PaperLib.CategoryTheory.homotopySingleSelfEndIso`,
  `PaperLib.CategoryTheory.homotopySingleSelfEndIso_def`,
  `PaperLib.CategoryTheory.homotopySingleSelfEndIso_hom_apply_map`,
  `PaperLib.CategoryTheory.homotopySingleSelfEndIso_inv_apply`,
  `PaperLib.CategoryTheory.not_isZero_homotopySingleFunctor_self`,
  `PaperLib.CategoryTheory.nonempty_iso_homotopySingleFunctor_self_iff`,
  `PaperLib.CategoryTheory.nonempty_iso_shift_homotopySingleFunctor_self_iff`,
  `PaperLib.CategoryTheory.nonempty_iso_shift_self_homotopySingleFunctor_iff`.
* `\label{prop:ct-tri-hsh-self-iso}`:
  `PaperLib.CategoryTheory.homotopySingleHomBifunctorSelfIso`,
  `PaperLib.CategoryTheory.homotopySingleHomBifunctorSelfIso_def`,
  `PaperLib.CategoryTheory.homotopySingleHomBifunctorSelfIso_hom`,
  `PaperLib.CategoryTheory.homotopySingleHomBifunctorSelfIso_inv`.

## References

* Masaki Kashiwara and Pierre Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften, Vol. 332, Springer, Berlin, 2006, doi:10.1007/3-540-27950-4.
* Jean-Louis Verdier, *Des catégories dérivées des catégories abéliennes*, Astérisque, Vol. 239
  (1996), xii+253 pp., MR1453167, Zbl 0882.18010.
* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics, Vol. 38, Cambridge University Press, 1994, ISBN 0-521-43500-5,
  doi:10.1017/cbo9781139644136, MR1269324.
-/

public section

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open Category Limits ZeroObject

universe u

section CommRing

variable (R : Type u) [CommRing R]

/-- Let `R` be a commutative ring and `n : ℤ`. The `R`-linear internal-Hom bifunctor on
`HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)` sending `(X, Y)` to the `R`-module of
homotopy classes of cochain maps `X ⟶ Y` as a single complex in cohomological degree `n`. -/
@[expose]
noncomputable def homotopySingleHomBifunctor (n : ℤ) :
    (HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ))ᵒᵖ ⥤
      HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ) ⥤
        HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ) :=
  (linearYoneda R (HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ))).flip ⋙
    (Functor.whiskeringRight _ _ _).obj (HomotopyCategory.singleFunctor (ModuleCat.{u} R) n)

/-- Definitional unfolding of `homotopySingleHomBifunctor R n` as `linearYoneda.flip` postcomposed
with `HomotopyCategory.singleFunctor (ModuleCat R) n`. -/
theorem homotopySingleHomBifunctor_def (n : ℤ) :
    homotopySingleHomBifunctor R n =
      (linearYoneda R (HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ))).flip ⋙
        (Functor.whiskeringRight _ _ _).obj
          (HomotopyCategory.singleFunctor (ModuleCat.{u} R) n) :=
  rfl

/-- Evaluating `homotopySingleHomBifunctor R n` on `(X, Y)` places the morphism `R`-module
`((linearYoneda R _).obj Y).obj X` in cohomological degree `n`. -/
@[simp, grind =]
theorem homotopySingleHomBifunctor_obj_obj (n : ℤ)
    (X : (HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ))ᵒᵖ)
    (Y : HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)) :
    ((homotopySingleHomBifunctor R n).obj X).obj Y =
      (HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).obj
        (((linearYoneda R _).obj Y).obj X) :=
  rfl

/-- Evaluating `(homotopySingleHomBifunctor R n).obj X` on `g : Y₁ ⟶ Y₂` applies
`HomotopyCategory.singleFunctor (ModuleCat R) n` to postcomposition with `g`. -/
@[simp, grind =]
theorem homotopySingleHomBifunctor_obj_map (n : ℤ)
    (X : (HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ))ᵒᵖ)
    {Y₁ Y₂ : HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)} (g : Y₁ ⟶ Y₂) :
    ((homotopySingleHomBifunctor R n).obj X).map g =
      (HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).map
        (((linearYoneda R _).map g).app X) :=
  rfl

/-- Evaluating `(homotopySingleHomBifunctor R n).map f` at `Y` applies
`HomotopyCategory.singleFunctor (ModuleCat R) n` to precomposition with `f.unop`. -/
@[simp, grind =]
theorem homotopySingleHomBifunctor_map_app (n : ℤ)
    {X₁ X₂ : (HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ))ᵒᵖ}
    (f : X₁ ⟶ X₂) (Y : HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)) :
    ((homotopySingleHomBifunctor R n).map f).app Y =
      (HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).map
        (((linearYoneda R _).obj Y).map f) :=
  rfl

/-- Evaluating `homotopySingleHomBifunctor R n` on a zero object `X` in the contravariant argument
yields a zero object in `HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)`. -/
theorem isZero_homotopySingleHomBifunctor_of_isZero_left (n : ℤ)
    {X : HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)} (hX : IsZero X)
    (Y : HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)) :
    IsZero (((homotopySingleHomBifunctor R n).obj (Opposite.op X)).obj Y) := by
  rw [homotopySingleHomBifunctor_obj_obj]
  apply Functor.map_isZero
  rw [IsZero.iff_id_eq_zero]
  ext f
  exact hX.eq_of_src f 0

/-- Evaluating `homotopySingleHomBifunctor R n` at `0` in the contravariant argument yields a zero
object in `HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)`. -/
theorem isZero_homotopySingleHomBifunctor_zero_left (n : ℤ)
    (Y : HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)) :
    IsZero (((homotopySingleHomBifunctor R n).obj (Opposite.op 0)).obj Y) :=
  isZero_homotopySingleHomBifunctor_of_isZero_left R n (isZero_zero _) Y

/-- Evaluating `homotopySingleHomBifunctor R n` on a zero object `Y` in the covariant argument
yields a zero object in `HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)`. -/
theorem isZero_homotopySingleHomBifunctor_of_isZero_right (n : ℤ)
    (X : HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ))
    {Y : HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)} (hY : IsZero Y) :
    IsZero (((homotopySingleHomBifunctor R n).obj (Opposite.op X)).obj Y) := by
  rw [homotopySingleHomBifunctor_obj_obj]
  apply Functor.map_isZero
  rw [IsZero.iff_id_eq_zero]
  ext f
  exact hY.eq_of_tgt f 0

/-- Evaluating `homotopySingleHomBifunctor R n` at `0` in the covariant argument yields a zero
object in `HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)`. -/
theorem isZero_homotopySingleHomBifunctor_zero_right (n : ℤ)
    (X : HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ)) :
    IsZero (((homotopySingleHomBifunctor R n).obj (Opposite.op X)).obj 0) :=
  isZero_homotopySingleHomBifunctor_of_isZero_right R n X (isZero_zero _)

/-- For a commutative ring `R` and `n : ℤ`, the single-complex functor
`HomotopyCategory.singleFunctor (ModuleCat R) n` is bijective on morphisms between any `R`-modules
`M` and `N`. -/
theorem bijective_homotopySingleFunctor_map (n : ℤ) (M N : ModuleCat.{u} R) :
    Function.Bijective
      ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).map : (M ⟶ N) → _) := by
  refine ⟨fun f g hfg ↦ ?_, fun φ ↦ ?_⟩
  · have H := HomotopyCategory.homotopyOfEq
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) n).map f)
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) n).map g) hfg
    have hn := H.comm n
    simp only [dNext, AddMonoidHom.mk'_apply, CochainComplex.singleFunctor_obj_d, zero_comp,
      prevD, comp_zero, add_zero, zero_add] at hn
    exact (CochainComplex.singleFunctor (ModuleCat.{u} R) n).map_injective
      (HomologicalComplex.hom_ext _ _ fun i ↦ by
        by_cases hi : i = n
        · subst hi
          exact hn
        · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_tgt _ _)
  · obtain ⟨ψ, rfl⟩ :=
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).map_surjective φ
    exact ⟨(CochainComplex.singleFunctor (ModuleCat.{u} R) n).preimage ψ,
      congrArg (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).map
        ((CochainComplex.singleFunctor (ModuleCat.{u} R) n).map_preimage ψ)⟩

/-- For a commutative ring `R`, `n : ℤ`, and `R`-modules `M` and `N`, the `R`-linear equivalence
between `M ⟶ N` and homotopy classes of cochain maps from `M[n]` to `N[n]` induced by
`HomotopyCategory.singleFunctor (ModuleCat R) n`. -/
@[expose]
noncomputable def homotopySingleFunctorHomLinearEquiv (n : ℤ) (M N : ModuleCat.{u} R) :
    (M ⟶ N) ≃ₗ[R]
      ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).obj M ⟶
        (HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).obj N) :=
  LinearEquiv.ofBijective
    (Functor.mapLinearMap R (HomotopyCategory.singleFunctor (ModuleCat.{u} R) n))
    (bijective_homotopySingleFunctor_map R n M N)

/-- Definitional unfolding of `homotopySingleFunctorHomLinearEquiv R n M N`. -/
theorem homotopySingleFunctorHomLinearEquiv_def (n : ℤ) (M N : ModuleCat.{u} R) :
    homotopySingleFunctorHomLinearEquiv R n M N =
      LinearEquiv.ofBijective
        (Functor.mapLinearMap R (HomotopyCategory.singleFunctor (ModuleCat.{u} R) n))
        (bijective_homotopySingleFunctor_map R n M N) :=
  rfl

/-- Applying `homotopySingleFunctorHomLinearEquiv R n M N` to `f : M ⟶ N` computes
`(HomotopyCategory.singleFunctor (ModuleCat R) n).map f`. -/
@[simp, grind =]
theorem homotopySingleFunctorHomLinearEquiv_apply (n : ℤ) {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    homotopySingleFunctorHomLinearEquiv R n M N f =
      (HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).map f :=
  rfl

/-- The inverse of `homotopySingleFunctorHomLinearEquiv R n M N` sends
`(HomotopyCategory.singleFunctor (ModuleCat R) n).map f` back to `f`. -/
@[simp, grind =]
theorem homotopySingleFunctorHomLinearEquiv_symm_apply_map (n : ℤ) {M N : ModuleCat.{u} R}
    (f : M ⟶ N) :
    (homotopySingleFunctorHomLinearEquiv R n M N).symm
      ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).map f) = f :=
  (homotopySingleFunctorHomLinearEquiv R n M N).symm_apply_apply f

/-- For a commutative ring `R` and `n : ℤ`, the `R`-module of endomorphisms of the single complex
`R[n]` in `HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)` is canonically isomorphic to `R` in
`ModuleCat R`. -/
@[expose]
noncomputable def homotopySingleSelfEndIso (n : ℤ) :
    (((linearYoneda R (HomotopyCategory (ModuleCat.{u} R) (ComplexShape.up ℤ))).obj
      ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R))).obj
      (Opposite.op
        ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)))) ≅
      ModuleCat.of R R :=
  ((homotopySingleFunctorHomLinearEquiv R n (ModuleCat.of R R) (ModuleCat.of R R)).symm.trans
    ((ModuleCat.homLinearEquiv (R := R) (S := R)).trans
      (LinearMap.ringLmapEquivSelf R R R))).toModuleIso

/-- Definitional unfolding of `homotopySingleSelfEndIso R n`. -/
theorem homotopySingleSelfEndIso_def (n : ℤ) :
    homotopySingleSelfEndIso R n =
      ((homotopySingleFunctorHomLinearEquiv R n (ModuleCat.of R R) (ModuleCat.of R R)).symm.trans
        ((ModuleCat.homLinearEquiv (R := R) (S := R)).trans
          (LinearMap.ringLmapEquivSelf R R R))).toModuleIso :=
  rfl

/-- The forward morphism of `homotopySingleSelfEndIso R n` evaluates
`(HomotopyCategory.singleFunctor (ModuleCat R) n).map f` at `1 : R`. -/
@[simp]
theorem homotopySingleSelfEndIso_hom_apply_map (n : ℤ)
    (f : ModuleCat.of R R ⟶ ModuleCat.of R R) :
    (homotopySingleSelfEndIso R n).hom.hom
      ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).map f) = f.hom (1 : R) :=
  congrArg (fun g : ModuleCat.of R R ⟶ ModuleCat.of R R ↦ g.hom (1 : R))
    (homotopySingleFunctorHomLinearEquiv_symm_apply_map R n f)

/-- The inverse morphism of `homotopySingleSelfEndIso R n` sends `r : R` to scalar multiplication
`r • 𝟙 _` on the single complex `R[n]`. -/
@[simp]
theorem homotopySingleSelfEndIso_inv_apply (n : ℤ) (r : R) :
    (homotopySingleSelfEndIso R n).inv.hom r =
      r • 𝟙 ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)) := by
  let g : ModuleCat.of R R ⟶ ModuleCat.of R R := r • 𝟙 (ModuleCat.of R R)
  have hg : (homotopySingleSelfEndIso R n).hom.hom
      ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).map g) = r :=
    (homotopySingleSelfEndIso_hom_apply_map R n g).trans (by simp [g])
  have hmap : (HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).map g =
      r • 𝟙 ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)) :=
    ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).map_smul r
      (𝟙 (ModuleCat.of R R))).trans
      (congrArg (r • ·)
        ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).map_id (ModuleCat.of R R)))
  have hinv : (homotopySingleSelfEndIso R n).inv.hom
      ((homotopySingleSelfEndIso R n).hom.hom
        ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).map g)) =
      r • 𝟙 ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)) :=
    (ConcreteCategory.congr_hom (homotopySingleSelfEndIso R n).hom_inv_id _).trans hmap
  exact (congrArg (homotopySingleSelfEndIso R n).inv.hom hg.symm).trans hinv

/-- Under `homotopySingleHomBifunctor R (-a)`, the internal endomorphism complex of the degree-`0`
rank-one free complex `R[0]` is canonically isomorphic to `R[0]⟦a⟧`. -/
@[expose]
noncomputable def homotopySingleHomBifunctorSelfIso (a : ℤ) :
    ((homotopySingleHomBifunctor R (-a)).obj
      (Opposite.op
        ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)))).obj
      ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) ≅
      (((HomotopyCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))⟦a⟧) :=
  (HomotopyCategory.singleFunctor (ModuleCat.{u} R) (-a)).mapIso
    (homotopySingleSelfEndIso R 0) ≪≫
    ((HomotopyCategory.singleFunctors (ModuleCat.{u} R)).shiftIso a (-a) 0
      (add_neg_cancel a)).symm.app (ModuleCat.of R R)

/-- Definitional unfolding of `homotopySingleHomBifunctorSelfIso R a`. -/
theorem homotopySingleHomBifunctorSelfIso_def (a : ℤ) :
    homotopySingleHomBifunctorSelfIso R a =
      (HomotopyCategory.singleFunctor (ModuleCat.{u} R) (-a)).mapIso
        (homotopySingleSelfEndIso R 0) ≪≫
        ((HomotopyCategory.singleFunctors (ModuleCat.{u} R)).shiftIso a (-a) 0
          (add_neg_cancel a)).symm.app (ModuleCat.of R R) :=
  rfl

/-- The forward morphism of `homotopySingleHomBifunctorSelfIso R a` applies
`HomotopyCategory.singleFunctor (ModuleCat R) (-a)` to `(homotopySingleSelfEndIso R 0).hom`
followed by the shift isomorphism component. -/
@[simp, grind =]
theorem homotopySingleHomBifunctorSelfIso_hom (a : ℤ) :
    (homotopySingleHomBifunctorSelfIso R a).hom =
      (HomotopyCategory.singleFunctor (ModuleCat.{u} R) (-a)).map
        (homotopySingleSelfEndIso R 0).hom ≫
        ((HomotopyCategory.singleFunctors (ModuleCat.{u} R)).shiftIso a (-a) 0
          (add_neg_cancel a)).inv.app (ModuleCat.of R R) :=
  rfl

/-- The inverse morphism of `homotopySingleHomBifunctorSelfIso R a` composes the shift isomorphism
component with `(HomotopyCategory.singleFunctor (ModuleCat R) (-a)).map` of
`(homotopySingleSelfEndIso R 0).inv`. -/
@[simp, grind =]
theorem homotopySingleHomBifunctorSelfIso_inv (a : ℤ) :
    (homotopySingleHomBifunctorSelfIso R a).inv =
      ((HomotopyCategory.singleFunctors (ModuleCat.{u} R)).shiftIso a (-a) 0
        (add_neg_cancel a)).hom.app (ModuleCat.of R R) ≫
        (HomotopyCategory.singleFunctor (ModuleCat.{u} R) (-a)).map
          (homotopySingleSelfEndIso R 0).inv := by
  simp [homotopySingleHomBifunctorSelfIso]

end CommRing

section Nontrivial

variable {R : Type u} [CommRing R] [Nontrivial R]

/-- Over a nontrivial commutative ring `R`, the single complex `R[n]` is not a zero object in
`HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)`. -/
theorem not_isZero_homotopySingleFunctor_self (n : ℤ) :
    ¬ IsZero ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)) := by
  intro hzero
  have hid : (𝟙 (ModuleCat.of R R) : ModuleCat.of R R ⟶ ModuleCat.of R R) = 0 :=
    (bijective_homotopySingleFunctor_map R n (ModuleCat.of R R) (ModuleCat.of R R)).1
      (by simp [hzero.eq_of_src (𝟙 _) 0])
  have h10 : (1 : R) = 0 := by simpa using ConcreteCategory.congr_hom hid (1 : R)
  exact one_ne_zero h10

/-- Over a nontrivial commutative ring `R`, the single complexes `R[m]` and `R[n]` are isomorphic
in `HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)` if and only if `m = n`. -/
theorem nonempty_iso_homotopySingleFunctor_self_iff (m n : ℤ) :
    Nonempty
      (((HomotopyCategory.singleFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)) ≅
        ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R))) ↔
      m = n := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ h ▸ ⟨Iso.refl _⟩⟩
  by_contra hmn
  obtain ⟨φ, hφ⟩ :=
    (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).map_surjective e.hom
  have hφ0 : φ = 0 := HomologicalComplex.hom_ext _ _ fun i ↦ by
    by_cases hi : i = m
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ (hi ▸ hmn)).eq_of_tgt _ _
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _
  have he0 : e.hom = 0 :=
    hφ.symm.trans ((congrArg _ hφ0).trans (Functor.map_zero _ _ _))
  have hid0 :
      𝟙 ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) m).obj (ModuleCat.of R R)) = 0 := by
    rw [← e.hom_inv_id, he0, zero_comp]
  exact not_isZero_homotopySingleFunctor_self m ((IsZero.iff_id_eq_zero _).mpr hid0)

/-- Over a nontrivial commutative ring `R`, the shifted complexes `R[0]⟦a⟧` and `R[0]⟦b⟧` are
isomorphic in `HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)` if and only if `a = b`. -/
theorem nonempty_iso_shift_homotopySingleFunctor_self_iff (a b : ℤ) :
    Nonempty
      ((((HomotopyCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))⟦a⟧) ≅
        (((HomotopyCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))⟦b⟧)) ↔
      a = b := by
  let ea :=
    ((HomotopyCategory.singleFunctors (ModuleCat.{u} R)).shiftIso a (-a) 0
      (add_neg_cancel a)).app (ModuleCat.of R R)
  let eb :=
    ((HomotopyCategory.singleFunctors (ModuleCat.{u} R)).shiftIso b (-b) 0
      (add_neg_cancel b)).app (ModuleCat.of R R)
  refine ⟨fun ⟨e⟩ ↦ neg_inj.mp ?_, fun h ↦ h ▸ ⟨Iso.refl _⟩⟩
  exact (nonempty_iso_homotopySingleFunctor_self_iff (-a) (-b)).mp ⟨ea.symm ≪≫ e ≪≫ eb⟩

/-- Over a nontrivial commutative ring `R`, the shifted complex `R[0]⟦d⟧` is isomorphic to
`R[0]` in `HomotopyCategory (ModuleCat R) (ComplexShape.up ℤ)` if and only if `d = 0`. -/
theorem nonempty_iso_shift_self_homotopySingleFunctor_iff (d : ℤ) :
    Nonempty
      ((((HomotopyCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))⟦d⟧) ≅
        ((HomotopyCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))) ↔
      d = 0 := by
  let ed :=
    ((HomotopyCategory.singleFunctors (ModuleCat.{u} R)).shiftIso d (-d) 0
      (add_neg_cancel d)).app (ModuleCat.of R R)
  refine ⟨fun ⟨e⟩ ↦ neg_eq_zero.mp ?_, fun h ↦ ?_⟩
  · exact (nonempty_iso_homotopySingleFunctor_self_iff (-d) 0).mp ⟨ed.symm ≪≫ e⟩
  · subst h
    exact ⟨(shiftFunctorZero _ ℤ).app _⟩

end Nontrivial

end PaperLib.CategoryTheory
