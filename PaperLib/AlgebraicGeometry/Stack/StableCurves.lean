module

public import Mathlib.Algebra.Field.ULift
public import PaperLib.AlgebraicGeometry.Stack.AlgebraicStack
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

import PaperLib.AlgebraicGeometry.Stack.KeelMori
import PaperLib.Meta.Megatheorem
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-!
# The Deligne–Mumford–Knudsen Moduli Stack `ℳ̄_{g,n}` of Stable Pointed Curves

This module constructs the moduli stack `PaperLib.AlgebraicGeometry.Stack.pointedPrestableStack`
of `n`-pointed prestable curves and its open substack
`PaperLib.AlgebraicGeometry.Stack.stableCurvesStack` (`ℳ̄_{g,n}`) of Deligne–Mumford–Knudsen stable
`n`-pointed curves of arithmetic genus `g` directly on `PointedPrestableFamily`, states the
Deligne–Mumford–Knudsen theorem as a canonical missing-pillar megatheorem
(`PaperLib.AlgebraicGeometry.Stack.deligne_mumford_knudsen_stableCurves`), derives its
Deligne–Mumford, algebraic-stack, finite-diagonal, finite-inertia, finite-automorphism, and
separated coarse moduli space corollaries (via Keel–Mori), and proves under standard Lean axioms:

1. **Base cases**: `projectiveLine k` is a geometrically connected smooth proper curve over any
   field `k`, giving an unmarked prestable curve in `pointedPrestableStack 0` and the 3-pointed
   projective line `(ℙ¹_k, 0, 1, ∞)` with trivial automorphism group (`Subsingleton (Aut _)`) and
   vanishing `H¹(ℙ¹_k, 𝒪)`, yielding a concrete witness in `stableCurvesStack 0 3` (`ℳ̄_{0,3}`).
2. **Sharpness counterexample (`2 < 2 * g + n` fails at `g = 0, n = 0`)**: the unmarked projective
   line `ℙ¹_ℚ` admits infinitely many scaling automorphisms `X ↦ c • X` (`c : ℚˣ`), so it fails
   `IsStablePointedCurve 0 0` and witnesses `¬ HasFiniteInertia (pointedPrestableStack 0)` and
   `¬ HasFiniteDiagonal (pointedPrestableStack 0)`.

## Main definitions

- `PaperLib.AlgebraicGeometry.Stack.pointedPrestablePullbackComp`: composition coherence for
  `PointedPrestableFamily.pullbackFunctor`.
- `PaperLib.AlgebraicGeometry.Stack.pointedPrestableStack`: the moduli stack of `n`-pointed
  prestable curves.
- `PaperLib.AlgebraicGeometry.Stack.IsStablePointedCurve`,
  `PaperLib.AlgebraicGeometry.Stack.isStablePointedCurveProperty`,
  `PaperLib.AlgebraicGeometry.Stack.StablePointedFamily`: Deligne–Mumford–Knudsen stability of
  `n`-pointed prestable curve families of arithmetic genus `g`.
- `PaperLib.AlgebraicGeometry.Stack.stablePointedPullback`,
  `PaperLib.AlgebraicGeometry.Stack.stablePointedPullbackId`,
  `PaperLib.AlgebraicGeometry.Stack.stablePointedPullbackComp`,
  `PaperLib.AlgebraicGeometry.Stack.stableCurvesStack`: the Deligne–Mumford–Knudsen moduli
  stack `ℳ̄_{g,n}`.
- `PaperLib.AlgebraicGeometry.Stack.projectiveLinePointedPrestable`,
  `PaperLib.AlgebraicGeometry.Stack.projectiveLineAffineSection`,
  `PaperLib.AlgebraicGeometry.Stack.projectiveLineThreePointed`,
  `PaperLib.AlgebraicGeometry.Stack.stableCurvesStack.projectiveLineThreePointedObj`: concrete
  `ℙ¹_k` witnesses.
- `PaperLib.AlgebraicGeometry.Stack.projectiveLineScaleLinearEquiv`,
  `PaperLib.AlgebraicGeometry.Stack.projectiveLineScaleAut`: scaling automorphisms of `ℙ¹_k`.

## Main results

- `PaperLib.AlgebraicGeometry.Stack.deligne_mumford_knudsen_stableCurves`: for `2 < 2 * g + n`,
  `ℳ̄_{g,n}` is a Deligne–Mumford stack with finite diagonal (megatheorem).
- `PaperLib.AlgebraicGeometry.Stack.isDeligneMumfordStack_stableCurves`,
  `PaperLib.AlgebraicGeometry.Stack.isAlgebraicStack_stableCurves`,
  `PaperLib.AlgebraicGeometry.Stack.hasFiniteDiagonal_stableCurves`,
  `PaperLib.AlgebraicGeometry.Stack.hasFiniteInertia_stableCurves`,
  `PaperLib.AlgebraicGeometry.Stack.exists_separated_coarseModuli_stableCurves`,
  `PaperLib.AlgebraicGeometry.Stack.finite_aut_stableCurves_spec_field`: corollaries combining
  Deligne–Mumford–Knudsen with Keel–Mori.
- `PaperLib.AlgebraicGeometry.Stack.projectiveLine.geometricallyConnected_field`,
  `PaperLib.AlgebraicGeometry.Stack.projectiveLinePointedPrestable_toBase`,
  `PaperLib.AlgebraicGeometry.Stack.nonempty_pointedPrestableStack_zero`,
  `PaperLib.AlgebraicGeometry.Stack.projectiveLineThreePointed_toBase`,
  `PaperLib.AlgebraicGeometry.Stack.subsingleton_aut_projectiveLineThreePointed`,
  `PaperLib.AlgebraicGeometry.Stack.isStablePointedCurve_projectiveLineThreePointed`,
  `PaperLib.AlgebraicGeometry.Stack.stableCurvesStack_projectiveLineThreePointedObj_of`,
  `PaperLib.AlgebraicGeometry.Stack.subsingleton_aut_stableCurvesStack_projectiveLineThreePointed`:
  base-case rigidity and stability of `(ℙ¹_k, 0, 1, ∞) ∈ ℳ̄_{0,3}` under standard Lean axioms.
- `PaperLib.AlgebraicGeometry.Stack.projectiveLineScaleLinearEquiv_apply`,
  `PaperLib.AlgebraicGeometry.Stack.projectiveLineScaleAut_asIso_hom_hom`,
  `PaperLib.AlgebraicGeometry.Stack.projectiveLineScaleAut_injective`,
  `PaperLib.AlgebraicGeometry.Stack.infinite_aut_projectiveLinePointedPrestable`,
  `PaperLib.AlgebraicGeometry.Stack.infinite_aut_projectiveLinePointedPrestable_rat`,
  `PaperLib.AlgebraicGeometry.Stack.not_isStablePointedCurve_projectiveLinePointedPrestable_rat`,
  `PaperLib.AlgebraicGeometry.Stack.not_hasFiniteInertia_pointedPrestableStack_zero`,
  `PaperLib.AlgebraicGeometry.Stack.not_hasFiniteDiagonal_pointedPrestableStack_zero`: sharpness
  counterexamples at `g = 0, n = 0` under standard Lean axioms.

## References

- P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*,
  Publ. Math. IHÉS 36 (1969), 75–109, Theorem 5.2 (DOI: `10.1007/BF02684599`).
- F. F. Knudsen and D. Mumford, *The projectivity of the moduli space of stable curves. I:
  Preliminaries on "det" and "Div"*, Math. Scand. 39 (1976), 19–55
  (DOI: `10.7146/math.scand.a-11642`).
- F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199, Lemma 1.2 and Theorem 2.7
  (DOI: `10.7146/math.scand.a-12001`).
- J. Harris and I. Morrison, *Moduli of Curves*, Graduate Texts in Mathematics 187, Springer, 1998
  (DOI: `10.1007/b98867`).
- M. Olsson, *Algebraic Spaces and Stacks*, AMS Colloquium Publications 62, 2016
  (ISBN: `9781470427986`, DOI: `10.1090/coll/062`).
- The Stacks Project Authors, *Stacks Project*, Tags `0E73` and `0E9C`.
-/

public section

open CategoryTheory Limits Opposite

namespace PaperLib.AlgebraicGeometry.Stack

open TauCeti.AlgebraicGeometry
open PaperLib.CategoryTheory.Pseudofunctor (IsInGroupoids isoClassPresheaf)
open _root_.AlgebraicGeometry _root_.Polynomial

universe u

/-! ### 1. Moduli Stack of `n`-Pointed Prestable Curves -/

section PointedPrestableStackDef

@[reassoc]
private theorem eqToHom_pullback_fst {C : Type*} [Category* C] [HasPullbacks C]
    {X S T : C} (p : X ⟶ S) {f₁ f₂ : T ⟶ S} (hf : f₁ = f₂) :
    eqToHom (congrArg (fun m ↦ Limits.pullback p m) hf) ≫ pullback.fst p f₂ =
      pullback.fst p f₁ := by
  subst hf; exact Category.id_comp _

@[reassoc]
private theorem eqToHom_pullback_snd {C : Type*} [Category* C] [HasPullbacks C]
    {X S T : C} (p : X ⟶ S) {f₁ f₂ : T ⟶ S} (hf : f₁ = f₂) :
    eqToHom (congrArg (fun m ↦ Limits.pullback p m) hf) ≫ pullback.snd p f₂ =
      pullback.snd p f₁ := by
  subst hf; exact Category.id_comp _

private theorem pullbackLeftPullbackSndIso_assoc_cat {C : Type*} [Category* C] [HasPullbacks C]
    {X S T U V : C} (p : X ⟶ S) (f : T ⟶ S) (g : U ⟶ T) (h : V ⟶ U) :
    (pullbackLeftPullbackSndIso p (g ≫ f) h).inv ≫
        pullback.map (pullback.snd p (g ≫ f)) h (pullback.snd (pullback.snd p f) g) h
          (pullbackLeftPullbackSndIso p f g).inv (𝟙 V) (𝟙 U) (by simp) (by simp) =
      eqToHom (congrArg (fun m ↦ Limits.pullback p m) (Category.assoc h g f).symm) ≫
        (pullbackLeftPullbackSndIso p f (h ≫ g)).inv ≫
        (pullbackLeftPullbackSndIso (pullback.snd p f) g h).inv := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp [eqToHom_pullback_fst]
      · simp [eqToHom_pullback_snd_assoc]
    · simp [eqToHom_pullback_snd_assoc]
  · simp [eqToHom_pullback_snd]

private theorem pullbackLeftPullbackSndIso_left_id_cat {C : Type*} [Category* C] [HasPullbacks C]
    {X S T : C} (p : X ⟶ S) (f : T ⟶ S) :
    eqToHom (congrArg (fun m ↦ Limits.pullback p m) (Category.comp_id f).symm) ≫
        (pullbackLeftPullbackSndIso p (𝟙 S) f).inv ≫
        pullback.map (pullback.snd p (𝟙 S)) f p f (pullback.fst p (𝟙 S)) (𝟙 T) (𝟙 S)
          (by rw [pullback.condition, Category.comp_id]) (by simp) = 𝟙 _ := by
  apply pullback.hom_ext
  · simp [eqToHom_pullback_fst]
  · simp [eqToHom_pullback_snd]

private theorem pullbackLeftPullbackSndIso_right_id_cat {C : Type*} [Category* C] [HasPullbacks C]
    {X S T : C} (p : X ⟶ S) (f : T ⟶ S) :
    eqToHom (congrArg (fun m ↦ Limits.pullback p m) (Category.id_comp f).symm) ≫
        (pullbackLeftPullbackSndIso p f (𝟙 T)).inv ≫
        pullback.fst (pullback.snd p f) (𝟙 T) = 𝟙 _ := by
  apply pullback.hom_ext
  · simp [eqToHom_pullback_fst]
  · simp [eqToHom_pullback_snd]

/-- Composition coherence natural isomorphism for `PointedPrestableFamily.pullbackFunctor`. -/
@[expose] noncomputable def pointedPrestablePullbackComp {S T U : Scheme.{u}} {n : ℕ}
    (f : op S ⟶ op T) (g : op T ⟶ op U) (fg : op S ⟶ op U) (hfg : f ≫ g = fg) :
    PointedPrestableFamily.pullbackFunctor (n := n) fg.unop ≅
      PointedPrestableFamily.pullbackFunctor f.unop ⋙
        PointedPrestableFamily.pullbackFunctor g.unop :=
  eqToIso (congrArg (PointedPrestableFamily.pullbackFunctor (n := n)) (by rw [← hfg]; rfl)) ≪≫
    PointedPrestableFamily.pullbackFunctorComp f.unop g.unop

private theorem eqToIso_pullbackFunctor_hom_app_hom {S T : Scheme.{u}} {n : ℕ}
    {f₁ f₂ : T ⟶ S} (hf : f₁ = f₂) (P : PointedPrestableFamily S n) :
    ((eqToIso (congrArg (PointedPrestableFamily.pullbackFunctor (n := n)) hf)).hom.app P).hom =
      eqToHom (congrArg (fun k : T ⟶ S ↦ Limits.pullback P.toBase k) hf) := by
  subst hf; rfl

private theorem pointedPrestablePullbackComp_hom_app_hom {S T U : Scheme.{u}} {n : ℕ}
    (f : op S ⟶ op T) (g : op T ⟶ op U) (fg : op S ⟶ op U) (hfg : f ≫ g = fg)
    (P : PointedPrestableFamily S n) :
    ((pointedPrestablePullbackComp f g fg hfg).hom.app P).hom =
      eqToHom (congrArg (fun k : U ⟶ S ↦ Limits.pullback P.toBase k) (by rw [← hfg]; rfl)) ≫
        (pullbackLeftPullbackSndIso P.toBase f.unop g.unop).inv := by
  change ((eqToIso (congrArg (PointedPrestableFamily.pullbackFunctor (n := n))
      (by rw [← hfg]; rfl))).hom.app P ≫
    ((PointedPrestableFamily.pullbackFunctorComp f.unop g.unop).app P).hom).hom = _
  rw [PointedPrestableFamily.comp_hom,
    eqToIso_pullbackFunctor_hom_app_hom (by rw [← hfg]; rfl),
    PointedPrestableFamily.pullbackFunctorComp_app, Iso.symm_hom,
    PointedPrestableFamily.pullbackCompIso_inv_hom]
  rfl

private theorem pullbackFunctorId_hom_app_hom {S : Scheme.{u}} {n : ℕ}
    (P : PointedPrestableFamily S n) :
    (PointedPrestableFamily.pullbackFunctorId.hom.app P).hom = pullback.fst P.toBase (𝟙 S) := by
  change ((PointedPrestableFamily.pullbackFunctorId.app P).hom).hom = _
  rw [PointedPrestableFamily.pullbackFunctorId_app, PointedPrestableFamily.pullbackIdIso_hom_hom]

private theorem pointedPrestablePullbackComp_assoc {S T U V : Scheme.{u}} {n : ℕ}
    (f : op S ⟶ op T) (g : op T ⟶ op U) (h : op U ⟶ op V)
    (fg : op S ⟶ op U) (gh : op T ⟶ op V) (fgh : op S ⟶ op V)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : fg ≫ h = fgh) (hfgh' : f ≫ gh = fgh)
    (P : PointedPrestableFamily S n) :
    (pointedPrestablePullbackComp fg h fgh hfgh).hom.app P ≫
        (PointedPrestableFamily.pullbackFunctor h.unop).map
          ((pointedPrestablePullbackComp f g fg hfg).hom.app P) =
      (pointedPrestablePullbackComp f gh fgh hfgh').hom.app P ≫
        (pointedPrestablePullbackComp g h gh hgh).hom.app
          ((PointedPrestableFamily.pullbackFunctor f.unop).obj P) := by
  subst hfg; subst hgh; subst hfgh
  apply PointedPrestableFamily.hom_ext
  have hL : ((pointedPrestablePullbackComp (f ≫ g) h ((f ≫ g) ≫ h) rfl).hom.app P ≫
      (PointedPrestableFamily.pullbackFunctor h.unop).map
        ((pointedPrestablePullbackComp f g (f ≫ g) rfl).hom.app P)).hom =
      (pullbackLeftPullbackSndIso P.toBase (g.unop ≫ f.unop) h.unop).inv ≫
        pullback.map (pullback.snd P.toBase (g.unop ≫ f.unop)) h.unop
          (pullback.snd (pullback.snd P.toBase f.unop) g.unop) h.unop
          (pullbackLeftPullbackSndIso P.toBase f.unop g.unop).inv (𝟙 V) (𝟙 U)
          (by simp) (by simp) := by
    rw [PointedPrestableFamily.comp_hom, pointedPrestablePullbackComp_hom_app_hom]
    simp only [eqToHom_refl, Category.id_comp, PointedPrestableFamily.pullbackFunctor_map,
      PointedPrestableFamily.pullbackMap_hom, pointedPrestablePullbackComp_hom_app_hom]
    rfl
  have hR : ((pointedPrestablePullbackComp f (g ≫ h) ((f ≫ g) ≫ h) hfgh').hom.app P ≫
      (pointedPrestablePullbackComp g h (g ≫ h) rfl).hom.app
        ((PointedPrestableFamily.pullbackFunctor f.unop).obj P)).hom =
      eqToHom (congrArg (fun m ↦ Limits.pullback P.toBase m)
          (Category.assoc h.unop g.unop f.unop).symm) ≫
        (pullbackLeftPullbackSndIso P.toBase f.unop (h.unop ≫ g.unop)).inv ≫
        (pullbackLeftPullbackSndIso (pullback.snd P.toBase f.unop) g.unop h.unop).inv := by
    rw [PointedPrestableFamily.comp_hom, pointedPrestablePullbackComp_hom_app_hom,
      pointedPrestablePullbackComp_hom_app_hom]
    simp only [eqToHom_refl, Category.id_comp]
    exact Category.assoc _ _ _
  rw [hL, hR]
  exact pullbackLeftPullbackSndIso_assoc_cat P.toBase f.unop g.unop h.unop

private theorem pointedPrestablePullbackComp_left_unitality {S T : Scheme.{u}} {n : ℕ}
    (f : op S ⟶ op T) (hf : 𝟙 (op S) ≫ f = f) (P : PointedPrestableFamily S n) :
    (pointedPrestablePullbackComp (𝟙 (op S)) f f hf).hom.app P ≫
        (PointedPrestableFamily.pullbackFunctor f.unop).map
          (PointedPrestableFamily.pullbackFunctorId.hom.app P) = 𝟙 _ := by
  apply PointedPrestableFamily.hom_ext
  have hL : ((pointedPrestablePullbackComp (𝟙 (op S)) f f hf).hom.app P ≫
      (PointedPrestableFamily.pullbackFunctor f.unop).map
        (PointedPrestableFamily.pullbackFunctorId.hom.app P)).hom =
      eqToHom (congrArg (fun m ↦ Limits.pullback P.toBase m) (Category.comp_id f.unop).symm) ≫
        (pullbackLeftPullbackSndIso P.toBase (𝟙 S) f.unop).inv ≫
        pullback.map (pullback.snd P.toBase (𝟙 S)) f.unop P.toBase f.unop
          (pullback.fst P.toBase (𝟙 S)) (𝟙 T) (𝟙 S)
          (by rw [pullback.condition, Category.comp_id]) (by simp) := by
    rw [PointedPrestableFamily.comp_hom, pointedPrestablePullbackComp_hom_app_hom]
    simp only [PointedPrestableFamily.pullbackFunctor_map, PointedPrestableFamily.pullbackMap_hom,
      pullbackFunctorId_hom_app_hom]
    exact Category.assoc _ _ _
  rw [hL, PointedPrestableFamily.id_hom]
  exact pullbackLeftPullbackSndIso_left_id_cat P.toBase f.unop

private theorem pointedPrestablePullbackComp_right_unitality {S T : Scheme.{u}} {n : ℕ}
    (f : op S ⟶ op T) (hf : f ≫ 𝟙 (op T) = f) (P : PointedPrestableFamily S n) :
    (pointedPrestablePullbackComp f (𝟙 (op T)) f hf).hom.app P ≫
        PointedPrestableFamily.pullbackFunctorId.hom.app
          ((PointedPrestableFamily.pullbackFunctor f.unop).obj P) = 𝟙 _ := by
  apply PointedPrestableFamily.hom_ext
  have hL : ((pointedPrestablePullbackComp f (𝟙 (op T)) f hf).hom.app P ≫
      PointedPrestableFamily.pullbackFunctorId.hom.app
        ((PointedPrestableFamily.pullbackFunctor f.unop).obj P)).hom =
      eqToHom (congrArg (fun m ↦ Limits.pullback P.toBase m) (Category.id_comp f.unop).symm) ≫
        (pullbackLeftPullbackSndIso P.toBase f.unop (𝟙 T)).inv ≫
        pullback.fst (pullback.snd P.toBase f.unop) (𝟙 T) := by
    rw [PointedPrestableFamily.comp_hom, pointedPrestablePullbackComp_hom_app_hom,
      pullbackFunctorId_hom_app_hom]
    exact Category.assoc _ _ _
  rw [hL, PointedPrestableFamily.id_hom]
  exact pullbackLeftPullbackSndIso_right_id_cat P.toBase f.unop

/-- The **moduli stack of `n`-pointed prestable curves** `pointedPrestableStack n`, sending a
scheme `T` to `Core (PointedPrestableFamily T n)` and pulling back along
`PointedPrestableFamily.pullbackFunctor`. -/
@[expose] noncomputable def pointedPrestableStack (n : ℕ) : SchPseudofunctor.{u} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun T ↦ Cat.of (Core (PointedPrestableFamily T.unop n)))
    (map := fun f ↦ (PointedPrestableFamily.pullbackFunctor f.unop).core)
    (mapId := fun _ ↦ PointedPrestableFamily.pullbackFunctorId.core ≪≫ Functor.coreId _)
    (mapComp := fun f g fg hfg ↦
      (pointedPrestablePullbackComp f g fg hfg).core ≪≫ Functor.coreComp _ _)
    (fun f g h fg gh fgh hfg hgh hfgh hfgh' P ↦ Core.hom_ext <| by
      change (((pointedPrestablePullbackComp fg h fgh hfgh).hom.app P.of) ≫ 𝟙 _) ≫
          (PointedPrestableFamily.pullbackFunctor h.unop).map
            (((pointedPrestablePullbackComp f g fg hfg).hom.app P.of) ≫ 𝟙 _) =
        (((pointedPrestablePullbackComp f gh fgh hfgh').hom.app P.of) ≫ 𝟙 _) ≫
          (((pointedPrestablePullbackComp g h gh hgh).hom.app _) ≫ 𝟙 _)
      simp only [Category.comp_id]
      exact pointedPrestablePullbackComp_assoc f g h fg gh fgh hfg hgh hfgh hfgh' P.of)
    (fun f hf P ↦ Core.hom_ext <| by
      change (((pointedPrestablePullbackComp (𝟙 _) f f hf).hom.app P.of) ≫ 𝟙 _) ≫
          (PointedPrestableFamily.pullbackFunctor f.unop).map
            ((PointedPrestableFamily.pullbackFunctorId.hom.app P.of) ≫ 𝟙 _) = 𝟙 _
      simp only [Category.comp_id]
      exact pointedPrestablePullbackComp_left_unitality f hf P.of)
    (fun f hf P ↦ Core.hom_ext <| by
      change (((pointedPrestablePullbackComp f (𝟙 _) f hf).hom.app P.of) ≫ 𝟙 _) ≫
          ((PointedPrestableFamily.pullbackFunctorId.hom.app _) ≫ 𝟙 _) = 𝟙 _
      simp only [Category.comp_id]
      exact pointedPrestablePullbackComp_right_unitality f hf P.of)

end PointedPrestableStackDef

/-- On objects, `pointedPrestableStack n` evaluates to
`Core (PointedPrestableFamily T.as.unop n)`. -/
@[simp, grind =]
theorem pointedPrestableStack_obj (n : ℕ) (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (pointedPrestableStack.{u} n).obj T = Cat.of (Core (PointedPrestableFamily T.as.unop n)) :=
  rfl

/-- On morphisms, `pointedPrestableStack n` acts by
`(PointedPrestableFamily.pullbackFunctor f.as.unop).core`. -/
@[simp, grind =]
theorem pointedPrestableStack_map_toFunctor (n : ℕ) {S T : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : S ⟶ T) :
    ((pointedPrestableStack.{u} n).map f).toFunctor =
      (PointedPrestableFamily.pullbackFunctor f.as.unop).core :=
  rfl

/-- The moduli stack `pointedPrestableStack n` of `n`-pointed prestable curves is valued in
groupoids. -/
instance instIsInGroupoidsPointedPrestableStack (n : ℕ) :
    IsInGroupoids (pointedPrestableStack.{u} n) where
  isGroupoid T := inferInstanceAs (IsGroupoid (Core (PointedPrestableFamily T.as.unop n)))

/-! ### 2. Canonical Arithmetic Genus, Stability Predicate, and `ℳ̄_{g,n}` -/

private theorem hasSheafify_zariski (X : Scheme.{u}) :
    HasSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  inferInstance

private theorem hasExt_sheaf_zariski (X : Scheme.{u}) :
    let := hasSheafify_zariski X
    HasExt.{u}
      (CategoryTheory.Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  inferInstance

attribute [local instance 2000] hasSheafify_zariski hasExt_sheaf_zariski

section CohomologyIso

private theorem isIso_unitToPushforwardObjUnit_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) := by
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf.{u} Y.ringCatSheaf),
    ← isIso_iff_of_reflects_iso _ (sheafToPresheaf _ _), NatTrans.isIso_iff_isIso_app]
  intro U
  change IsIso ((forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat).map (f.app U.unop))
  infer_instance

private def autEquivOfIso {C : Type*} [Category* C] {X Y : C} (e : X ≅ Y) : Aut X ≃ Aut Y where
  toFun α := Aut.of (e.symm ≪≫ α.asIso ≪≫ e)
  invFun β := Aut.of (e ≪≫ β.asIso ≪≫ e.symm)
  left_inv α := Aut.ext (Iso.ext (by simp))
  right_inv β := Aut.ext (Iso.ext (by simp))

end CohomologyIso

/-- An `n`-pointed prestable family `P` over a scheme `T` is a **stable `n`-pointed curve of
arithmetic genus `g`** (Deligne–Mumford 1969; Knudsen 1983, Lemma 1.2; Stacks Project Tag 0E73) if
every geometric fiber `P_k = P ×_T Spec k` over an algebraically closed field `k` has
finite-dimensional `H¹(P_k, 𝒪)` of dimension `g` (arithmetic genus `g`) and finite automorphism
group `Aut P_k`. -/
@[expose] def IsStablePointedCurve (g n : ℕ) {T : Scheme.{u}} (P : PointedPrestableFamily T n) :
    Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T),
    FiniteDimensional k
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (P.pullback s).total).obj 1) ∧
    Module.finrank k
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (P.pullback s).total).obj 1) = g ∧
    Finite (Aut (P.pullback s))

/-- Unfolding lemma for `IsStablePointedCurve`. -/
theorem isStablePointedCurve_def (g n : ℕ) {T : Scheme.{u}} (P : PointedPrestableFamily T n) :
    IsStablePointedCurve g n P ↔
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T),
        FiniteDimensional k
          (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (P.pullback s).total).obj 1) ∧
        Module.finrank k
          (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (P.pullback s).total).obj 1) = g ∧
        Finite (Aut (P.pullback s)) :=
  Iff.rfl

/-- Fiberwise characterization of `IsStablePointedCurve` over algebraically closed fields. -/
@[grind =]
theorem isStablePointedCurve_iff (g n : ℕ) {T : Scheme.{u}}
    (P : PointedPrestableFamily T n) :
    IsStablePointedCurve g n P ↔
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T),
        FiniteDimensional k
          (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (P.pullback s).total).obj 1) ∧
        Module.finrank k
          (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (P.pullback s).total).obj 1) = g ∧
        Finite (Aut (P.pullback s)) :=
  Iff.rfl

/-- Every geometric fiber of a stable `n`-pointed curve of genus `g` has arithmetic genus `g`. -/
theorem IsStablePointedCurve.genus_eq {g n : ℕ} {T : Scheme.{u}} {P : PointedPrestableFamily T n}
    (hP : IsStablePointedCurve g n P) (k : Type u) [Field k] [IsAlgClosed k]
    (s : Spec (CommRingCat.of k) ⟶ T) :
    let : FiniteDimensional k
        (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (P.pullback s).total).obj 1) :=
      (hP k s).1
    (P.pullback s).total.genus k = g := by
  let := (hP k s).1
  exact (Scheme.genus_def k (P.pullback s).total).trans (hP k s).2.1

/-- Every geometric fiber of a stable `n`-pointed curve has finite automorphism group. -/
theorem IsStablePointedCurve.finite_aut {g n : ℕ} {T : Scheme.{u}} {P : PointedPrestableFamily T n}
    (hP : IsStablePointedCurve g n P) (k : Type u) [Field k] [IsAlgClosed k]
    (s : Spec (CommRingCat.of k) ⟶ T) :
    Finite (Aut (P.pullback s)) :=
  (hP k s).2.2

private theorem trivialCohomology_fd_and_finrank_of_isIso (k : Type u) [Field k]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (CommRingCat.of k))]
    [Scheme.Over Y (Spec (CommRingCat.of k))]
    (g : X ⟶ Y) [IsIso g] [g.IsOver (Spec (CommRingCat.of k))] :
    (FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) →
      FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 1)) ∧
    Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Y).obj 1) =
      Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1) := by
  have : IsClosedImmersion g := inferInstance
  let eUnit : SheafOfModules.unit Y.ringCatSheaf ≅
      (Scheme.Modules.pushforward g).obj (SheafOfModules.unit X.ringCatSheaf) :=
    @asIso _ _ _ _ (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom)
      (isIso_unitToPushforwardObjUnit_of_isIso g)
  rw [InvertibleSheaf.trivial_obj X, InvertibleSheaf.trivial_obj Y]
  refine ⟨fun hX ↦ ?_, ?_⟩
  · have h1 := (Scheme.Modules.finiteDimensional_cohomology_congr (X := X) k
      (TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf) 1).mp hX
    have h2 := (g.moduleFinite_cohomology_pushforward_iff k
      (SheafOfModules.unit X.ringCatSheaf) 1).mpr h1
    have h3 := (Scheme.Modules.finiteDimensional_cohomology_congr (X := Y) k eUnit 1).mpr h2
    exact (Scheme.Modules.finiteDimensional_cohomology_congr (X := Y) k
      (TauCeti.SheafOfModules.freePUnitIsoUnit Y.ringCatSheaf) 1).mpr h3
  · exact (Scheme.Modules.finrank_cohomology_congr (X := Y) k
      (TauCeti.SheafOfModules.freePUnitIsoUnit Y.ringCatSheaf) 1).trans <|
      (Scheme.Modules.finrank_cohomology_congr (X := Y) k eUnit 1).trans <|
      (g.finrank_cohomology_pushforward k (SheafOfModules.unit X.ringCatSheaf) 1).trans
        (Scheme.Modules.finrank_cohomology_congr (X := X) k
          (TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf) 1).symm

private theorem isStablePointedCurve_fiber_of_iso {g n : ℕ} (k : Type u) [Field k]
    {P Q : PointedPrestableFamily (Spec (CommRingCat.of k)) n} (e : P ≅ Q)
    (hfd : FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial P.total).obj 1))
    (hdim : Module.finrank k
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial P.total).obj 1) = g)
    (hfin : Finite (Aut P)) :
    FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Q.total).obj 1) ∧
    Module.finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial Q.total).obj 1) = g ∧
    Finite (Aut Q) := by
  have : e.hom.hom.IsOver (Spec (CommRingCat.of k)) := ⟨e.hom.hom_comp_toBase⟩
  obtain ⟨hfdQ, hfrQ⟩ := trivialCohomology_fd_and_finrank_of_isIso k e.hom.hom
  exact ⟨hfdQ hfd, hfrQ.trans hdim, Finite.of_equiv (Aut P) (autEquivOfIso e)⟩

/-- Stability of pointed prestable curves is invariant under isomorphism of families. -/
theorem IsStablePointedCurve.of_iso {g n : ℕ} {T : Scheme.{u}}
    {P Q : PointedPrestableFamily T n} (e : P ≅ Q) (hP : IsStablePointedCurve g n P) :
    IsStablePointedCurve g n Q := fun k _ _ s ↦
  let ⟨hfd, hdim, hfin⟩ := hP k s
  isStablePointedCurve_fiber_of_iso k
    ((PointedPrestableFamily.pullbackFunctor s).mapIso e) hfd hdim hfin

/-- Stability of pointed prestable curves is stable under arbitrary base change. -/
theorem IsStablePointedCurve.pullback {g n : ℕ} {T' T : Scheme.{u}} (h : T' ⟶ T)
    {P : PointedPrestableFamily T n} (hP : IsStablePointedCurve g n P) :
    IsStablePointedCurve g n (P.pullback h) := fun k _ _ s ↦
  let ⟨hfd, hdim, hfin⟩ := hP k (s ≫ h)
  isStablePointedCurve_fiber_of_iso k
    (PointedPrestableFamily.pullbackCompIso P h s).symm hfd hdim hfin

/-- The object property of stable `n`-pointed curves of arithmetic genus `g` over `T`. -/
@[expose] def isStablePointedCurveProperty (g n : ℕ) (T : Scheme.{u}) :
    ObjectProperty (PointedPrestableFamily T n) :=
  fun P ↦ IsStablePointedCurve g n P

/-- The full subcategory of stable `n`-pointed curves of arithmetic genus `g` over `T`. -/
abbrev StablePointedFamily (g n : ℕ) (T : Scheme.{u}) : Type (u + 1) :=
  (isStablePointedCurveProperty g n T).FullSubcategory

section StableCurvesStackDef

/-- Base change functor on `StablePointedFamily g n` along `f : T' ⟶ T`. -/
@[expose] noncomputable def stablePointedPullback (g n : ℕ) {T' T : Scheme.{u}} (f : T' ⟶ T) :
    StablePointedFamily g n T ⥤ StablePointedFamily g n T' :=
  ObjectProperty.lift _
    ((isStablePointedCurveProperty g n T).ι ⋙ PointedPrestableFamily.pullbackFunctor f)
    (fun P ↦ P.property.pullback f)

/-- The underlying prestable family of `(stablePointedPullback g n f).obj P` is
`P.obj.pullback f`. -/
@[simp]
theorem stablePointedPullback_obj_obj (g n : ℕ) {T' T : Scheme.{u}} (f : T' ⟶ T)
    (P : StablePointedFamily g n T) :
    ((stablePointedPullback g n f).obj P).obj = P.obj.pullback f := rfl

/-- Unit coherence natural isomorphism for `stablePointedPullback`. -/
@[expose] noncomputable def stablePointedPullbackId (g n : ℕ) (T : Scheme.{u}) :
    stablePointedPullback g n (𝟙 T) ≅ 𝟭 (StablePointedFamily g n T) :=
  NatIso.ofComponents
    (fun P ↦ ObjectProperty.isoMk _ (PointedPrestableFamily.pullbackFunctorId.app P.obj))
    (fun {_ _} φ ↦ InducedCategory.hom_ext
      (PointedPrestableFamily.pullbackFunctorId.hom.naturality φ.hom))

/-- Composition coherence natural isomorphism for `stablePointedPullback`. -/
@[expose] noncomputable def stablePointedPullbackComp (g n : ℕ) {S T U : Scheme.{u}}
    (f : op S ⟶ op T) (h : op T ⟶ op U) (fh : op S ⟶ op U) (hfh : f ≫ h = fh) :
    stablePointedPullback g n fh.unop ≅
      stablePointedPullback g n f.unop ⋙ stablePointedPullback g n h.unop :=
  NatIso.ofComponents
    (fun P ↦ ObjectProperty.isoMk _ ((pointedPrestablePullbackComp f h fh hfh).app P.obj))
    (fun {_ _} φ ↦ InducedCategory.hom_ext
      ((pointedPrestablePullbackComp f h fh hfh).hom.naturality φ.hom))

/-- The **Deligne–Mumford–Knudsen moduli stack `ℳ̄_{g,n}`** of stable `n`-pointed curves of
arithmetic genus `g`, sending `T` to `Core (StablePointedFamily g n T)` and pulling back via
`stablePointedPullback g n`. -/
@[expose] noncomputable def stableCurvesStack (g n : ℕ) : SchPseudofunctor.{u} :=
  LocallyDiscrete.mkCatPseudofunctor
    (obj := fun T ↦ Cat.of (Core (StablePointedFamily g n T.unop)))
    (map := fun f ↦ (stablePointedPullback g n f.unop).core)
    (mapId := fun T ↦ (stablePointedPullbackId g n T.unop).core ≪≫ Functor.coreId _)
    (mapComp := fun f h fh hfh ↦
      (stablePointedPullbackComp g n f h fh hfh).core ≪≫ Functor.coreComp _ _)
    (fun f k h fk kh fkh hfk hkh hfkh hfkh' P ↦ Core.hom_ext <| InducedCategory.hom_ext <| by
      change (((pointedPrestablePullbackComp fk h fkh hfkh).hom.app P.of.obj) ≫ 𝟙 _) ≫
          (PointedPrestableFamily.pullbackFunctor h.unop).map
            (((pointedPrestablePullbackComp f k fk hfk).hom.app P.of.obj) ≫ 𝟙 _) =
        (((pointedPrestablePullbackComp f kh fkh hfkh').hom.app P.of.obj) ≫ 𝟙 _) ≫
          (((pointedPrestablePullbackComp k h kh hkh).hom.app _) ≫ 𝟙 _)
      simp only [Category.comp_id]
      exact pointedPrestablePullbackComp_assoc f k h fk kh fkh hfk hkh hfkh hfkh' P.of.obj)
    (fun f hf P ↦ Core.hom_ext <| InducedCategory.hom_ext <| by
      change (((pointedPrestablePullbackComp (𝟙 _) f f hf).hom.app P.of.obj) ≫ 𝟙 _) ≫
          (PointedPrestableFamily.pullbackFunctor f.unop).map
            ((PointedPrestableFamily.pullbackFunctorId.hom.app P.of.obj) ≫ 𝟙 _) = 𝟙 _
      simp only [Category.comp_id]
      exact pointedPrestablePullbackComp_left_unitality f hf P.of.obj)
    (fun f hf P ↦ Core.hom_ext <| InducedCategory.hom_ext <| by
      change (((pointedPrestablePullbackComp f (𝟙 _) f hf).hom.app P.of.obj) ≫ 𝟙 _) ≫
          ((PointedPrestableFamily.pullbackFunctorId.hom.app _) ≫ 𝟙 _) = 𝟙 _
      simp only [Category.comp_id]
      exact pointedPrestablePullbackComp_right_unitality f hf P.of.obj)

end StableCurvesStackDef

/-- On objects, `stableCurvesStack g n` evaluates to
`Core (StablePointedFamily g n T.as.unop)`. -/
@[simp, grind =]
theorem stableCurvesStack_obj (g n : ℕ) (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (stableCurvesStack.{u} g n).obj T = Cat.of (Core (StablePointedFamily g n T.as.unop)) :=
  rfl

/-- On morphisms, `stableCurvesStack g n` acts by `(stablePointedPullback g n f.as.unop).core`. -/
@[simp, grind =]
theorem stableCurvesStack_map_toFunctor (g n : ℕ) {S T : LocallyDiscrete Scheme.{u}ᵒᵖ}
    (f : S ⟶ T) :
    ((stableCurvesStack.{u} g n).map f).toFunctor =
      (stablePointedPullback g n f.as.unop).core :=
  rfl

/-- The moduli stack `ℳ̄_{g,n} = stableCurvesStack g n` is valued in groupoids. -/
instance instIsInGroupoidsStableCurvesStack (g n : ℕ) :
    IsInGroupoids (stableCurvesStack.{u} g n) where
  isGroupoid T := inferInstanceAs (IsGroupoid (Core (StablePointedFamily g n T.as.unop)))

/-! ### 3. Deligne–Mumford–Knudsen Megatheorem and Corollaries -/

/-- **Deligne–Mumford–Knudsen theorem**: for `2g - 2 + n > 0` (i.e. `2 < 2 * g + n`), the moduli
stack `ℳ̄_{g,n} = stableCurvesStack g n` of stable `n`-pointed curves of arithmetic genus `g` is
a Deligne–Mumford stack with finite diagonal.

References:
- P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*,
  Publ. Math. IHÉS 36 (1969), 75–109, Theorem 5.2 (DOI: `10.1007/BF02684599`).
- F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199, Lemma 1.2 and Theorem 2.7
  (DOI: `10.7146/math.scand.a-12001`).
- The Stacks Project Authors, *Stacks Project*, Tags `0E73` and `0E9C`. -/
megatheorem deligne_mumford_knudsen_stableCurves (g n : ℕ) (hstab : 2 < 2 * g + n) :
    IsDeligneMumfordStack (stableCurvesStack.{u} g n) ∧
      HasFiniteDiagonal (stableCurvesStack.{u} g n)

/-- For `2 < 2 * g + n`, `ℳ̄_{g,n}` is a Deligne–Mumford stack. -/
@[megatheorem_corollary]
theorem isDeligneMumfordStack_stableCurves (g n : ℕ) (hstab : 2 < 2 * g + n) :
    IsDeligneMumfordStack (stableCurvesStack.{u} g n) :=
  (deligne_mumford_knudsen_stableCurves g n hstab).1

/-- For `2 < 2 * g + n`, `ℳ̄_{g,n}` is an algebraic stack. -/
@[megatheorem_corollary]
theorem isAlgebraicStack_stableCurves (g n : ℕ) (hstab : 2 < 2 * g + n) :
    IsAlgebraicStack (stableCurvesStack.{u} g n) :=
  (isDeligneMumfordStack_stableCurves g n hstab).toIsAlgebraicStack

/-- For `2 < 2 * g + n`, `ℳ̄_{g,n}` has finite diagonal. -/
@[megatheorem_corollary]
theorem hasFiniteDiagonal_stableCurves (g n : ℕ) (hstab : 2 < 2 * g + n) :
    HasFiniteDiagonal (stableCurvesStack.{u} g n) :=
  (deligne_mumford_knudsen_stableCurves g n hstab).2

/-- For `2 < 2 * g + n`, `ℳ̄_{g,n}` has finite inertia. -/
@[megatheorem_corollary]
theorem hasFiniteInertia_stableCurves (g n : ℕ) (hstab : 2 < 2 * g + n) :
    HasFiniteInertia (stableCurvesStack.{u} g n) :=
  (hasFiniteDiagonal_stableCurves g n hstab).toHasFiniteInertia

/-- For `2 < 2 * g + n`, the moduli stack `ℳ̄_{g,n}` admits a separated coarse moduli algebraic
space `M̄_{g,n}` (combining Deligne–Mumford–Knudsen with Keel–Mori). -/
@[megatheorem_corollary]
theorem exists_separated_coarseModuli_stableCurves (g n : ℕ) (hstab : 2 < 2 * g + n) :
    ∃ (M : SchemePresheaf.{u})
      (φ : isoClassPresheaf (stableCurvesStack.{u} g n) ⟶
        M ⋙ uliftFunctor.{u + 1, u}),
      IsCoarseModuliAlgSpace (stableCurvesStack.{u} g n) φ ∧ IsSeparatedAlgSpace M :=
  have := hasFiniteDiagonal_stableCurves.{u} g n hstab
  PaperLib.AlgebraicGeometry.keel_mori_separated_deligneMumford (stableCurvesStack.{u} g n)
    (isDeligneMumfordStack_stableCurves g n hstab)

/-- For `2 < 2 * g + n` and any field `k`, every stable `n`-pointed curve of genus `g` over
`Spec k` has finite automorphism group in `ℳ̄_{g,n}(Spec k)`. -/
@[megatheorem_corollary]
theorem finite_aut_stableCurves_spec_field (g n : ℕ) (hstab : 2 < 2 * g + n)
    (k : Type u) [Field k]
    (C : (stableCurvesStack.{u} g n).obj (.mk (op (Spec (CommRingCat.of k))))) :
    Finite (Aut C) :=
  have := hasFiniteInertia_stableCurves.{u} g n hstab
  HasFiniteInertia.finite_aut_spec_field k C

/-! ### 4. Base Cases (under standard Lean axioms): `ℙ¹_k` and `(ℙ¹_k, 0, 1, ∞) ∈ ℳ̄_{0,3}` -/

/-- The projective line `ℙ¹_k` over a field `k` is geometrically connected over `Spec k`: its base
change to any field extension `K / k` is isomorphic to `ℙ¹_K`, which is integral and hence
connected. -/
theorem projectiveLine.geometricallyConnected_field (k : Type u) [Field k] :
    GeometricallyConnected (projectiveLine k ↘ Spec (CommRingCat.of k)) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ s ↦ ?_⟩
  let φ : k →+* K := (Spec.preimage s).hom
  let : Algebra k K := φ.toAlgebra
  have hs : Spec.map (CommRingCat.ofHom (algebraMap k K)) = s := Spec.map_preimage s
  have hpb : IsPullback (projectiveLine.baseChangeProjection k K)
      (projectiveLine K ↘ Spec (CommRingCat.of K))
      (projectiveLine k ↘ Spec (CommRingCat.of k)) s := by
    rw [← hs]; exact projectiveLine.isPullback_baseChangeProjection k K
  exact hpb.isoPullback.hom.homeomorph.connectedSpace_iff.mp inferInstance

/-- Base case 1 (under standard Lean axioms): the unmarked projective line `ℙ¹_k` as a `0`-pointed
prestable family over `Spec k`. -/
@[expose] noncomputable def projectiveLinePointedPrestable (k : Type u) [Field k] :
    PointedPrestableFamily (Spec (CommRingCat.of k)) 0 :=
  have := projectiveLine.geometricallyConnected_field k
  PointedPrestableFamily.ofSmooth (projectiveLine k ↘ Spec (CommRingCat.of k))
    (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)

/-- The structure morphism of `projectiveLinePointedPrestable k` is
`projectiveLine k ↘ Spec (CommRingCat.of k)`. -/
theorem projectiveLinePointedPrestable_toBase (k : Type u) [Field k] :
    (projectiveLinePointedPrestable k).toBase =
      (projectiveLine k ↘ Spec (CommRingCat.of k)) :=
  rfl

/-- The moduli stack `pointedPrestableStack 0` is nonempty over every field `k`, witnessed by
`ℙ¹_k`. -/
theorem nonempty_pointedPrestableStack_zero (k : Type u) [Field k] :
    Nonempty ((pointedPrestableStack.{u} 0).obj (.mk (op (Spec (CommRingCat.of k))))) :=
  ⟨Core.mk (projectiveLinePointedPrestable k)⟩

/-- The affine section `c : Spec R ⟶ ℙ¹_R` inside the chart `D₊(X₀) = Spec R[X]` corresponding to
evaluation at `c : R`. -/
noncomputable def projectiveLineAffineSection (R : Type u) [CommRing R] (c : R) :
    Spec (CommRingCat.of R) ⟶ projectiveLine R :=
  Spec.map (CommRingCat.ofHom (evalRingHom c)) ≫ projectiveLine.polynomialChartι R 0

/-- Definitional unfolding of `projectiveLineAffineSection`. -/
theorem projectiveLineAffineSection_def (R : Type u) [CommRing R] (c : R) :
    projectiveLineAffineSection R c =
      Spec.map (CommRingCat.ofHom (evalRingHom c)) ≫ projectiveLine.polynomialChartι R 0 := by
  rfl

/-- Every affine section `projectiveLineAffineSection R c` is a section of `ℙ¹_R ↘ Spec R`. -/
@[simp]
theorem projectiveLineAffineSection_over (R : Type u) [CommRing R] (c : R) :
    projectiveLineAffineSection R c ≫ (projectiveLine R ↘ Spec (CommRingCat.of R)) = 𝟙 _ := by
  rw [projectiveLineAffineSection, Category.assoc, projectiveLine.polynomialChartι_over,
    ← Spec.map_comp, ← Spec.map_id (CommRingCat.of R)]
  congr 1; ext r; simp

private theorem disjoint_range_affineSection_of_ne {k : Type u} [Field k] {a b : k} (hab : a ≠ b) :
    Disjoint (Set.range (projectiveLineAffineSection k a))
      (Set.range (projectiveLineAffineSection k b)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  obtain rfl : x = y := Subsingleton.elim x y
  have heq : Spec.map (CommRingCat.ofHom (evalRingHom a)) x =
      Spec.map (CommRingCat.ofHom (evalRingHom b)) x :=
    (projectiveLine.polynomialChartι k 0).isOpenEmbedding.injective hy.symm
  have hker : RingHom.ker (evalRingHom a) = RingHom.ker (evalRingHom b) := by
    have hx : x.asIdeal = ⊥ := (Ideal.eq_bot_or_top x.asIdeal).resolve_right x.isPrime.ne_top
    have h1 := congrArg PrimeSpectrum.asIdeal heq
    change Ideal.comap (evalRingHom a) x.asIdeal = Ideal.comap (evalRingHom b) x.asIdeal at h1
    simpa [hx, RingHom.ker_eq_comap_bot] using h1
  have hmem : X - C a ∈ RingHom.ker (evalRingHom b) := by
    rw [← hker, RingHom.mem_ker, coe_evalRingHom, eval_sub, eval_X, eval_C, sub_self]
  rw [RingHom.mem_ker, coe_evalRingHom, eval_sub, eval_X, eval_C, sub_eq_zero] at hmem
  exact hab hmem.symm

private theorem disjoint_range_affineSection_infinity (k : Type u) [Field k] (c : k) :
    Disjoint (Set.range (projectiveLineAffineSection k c))
      (Set.range (projectiveLine.infinitySection k)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact projectiveLine.infinitySection_notMem_range_polynomialChartι k y
    ⟨Spec.map (CommRingCat.ofHom (evalRingHom c)) x,
      by simpa [projectiveLineAffineSection, Scheme.Hom.comp_apply] using hy.symm⟩

/-- Base case 2 (under standard Lean axioms): the 3-pointed projective line `(ℙ¹_k, 0, 1, ∞)` as a
`3`-pointed prestable family over `Spec k`. -/
@[expose] noncomputable def projectiveLineThreePointed (k : Type u) [Field k] :
    PointedPrestableFamily (Spec (CommRingCat.of k)) 3 :=
  have := projectiveLine.geometricallyConnected_field k
  PointedPrestableFamily.ofSmooth (projectiveLine k ↘ Spec (CommRingCat.of k))
    (fun i ↦ match i with
      | ⟨0, _⟩ => projectiveLineAffineSection k 0
      | ⟨1, _⟩ => projectiveLineAffineSection k 1
      | ⟨2, _⟩ => projectiveLine.infinitySection k)
    (fun i ↦ match i with
      | ⟨0, _⟩ => projectiveLineAffineSection_over k 0
      | ⟨1, _⟩ => projectiveLineAffineSection_over k 1
      | ⟨2, _⟩ => projectiveLine.infinitySection_over k)
    (by
      intro i j hij
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => exact (hij rfl).elim
      | ⟨0, _⟩, ⟨1, _⟩ => exact disjoint_range_affineSection_of_ne zero_ne_one
      | ⟨0, _⟩, ⟨2, _⟩ => exact disjoint_range_affineSection_infinity k 0
      | ⟨1, _⟩, ⟨0, _⟩ => exact (disjoint_range_affineSection_of_ne zero_ne_one).symm
      | ⟨1, _⟩, ⟨1, _⟩ => exact (hij rfl).elim
      | ⟨1, _⟩, ⟨2, _⟩ => exact disjoint_range_affineSection_infinity k 1
      | ⟨2, _⟩, ⟨0, _⟩ => exact (disjoint_range_affineSection_infinity k 0).symm
      | ⟨2, _⟩, ⟨1, _⟩ => exact (disjoint_range_affineSection_infinity k 1).symm
      | ⟨2, _⟩, ⟨2, _⟩ => exact (hij rfl).elim)

/-- The structure morphism of `projectiveLineThreePointed k` is
`projectiveLine k ↘ Spec (CommRingCat.of k)`. -/
theorem projectiveLineThreePointed_toBase (k : Type u) [Field k] :
    (projectiveLineThreePointed k).toBase =
      (projectiveLine k ↘ Spec (CommRingCat.of k)) :=
  rfl

private theorem ringHom_eq_id_of_leftInv_eval_zero_one {k : Type u} [Field k]
    {φg φg' : k[X] →+* k[X]} (hcomp : φg'.comp φg = RingHom.id k[X])
    (hC : ∀ c : k, φg (algebraMap k k[X] c) = algebraMap k k[X] c)
    (hC' : ∀ c : k, φg' (algebraMap k k[X] c) = algebraMap k k[X] c)
    (he0 : eval 0 (φg X) = 0) (he1 : eval 1 (φg X) = 1) :
    φg = RingHom.id k[X] := by
  let ψ : k[X] →ₐ[k] k[X] := { toRingHom := φg, commutes' := hC }
  let ψ' : k[X] →ₐ[k] k[X] := { toRingHom := φg', commutes' := hC' }
  have hcomp_eq : (ψ X).comp (ψ' X) = X := by
    have h1 : ψ' = aeval (ψ' X) := Polynomial.algHom_ext (by simp)
    have h2 : ψ' (ψ X) = X := congrArg (fun m : k[X] →+* k[X] ↦ m X) hcomp
    calc (ψ X).comp (ψ' X)
        = (ψ X).eval₂ (algebraMap k k[X]) (ψ' X) := by
          rw [Polynomial.comp, Polynomial.algebraMap_eq]
      _ = ψ' (ψ X) := by rw [← Polynomial.aeval_def, ← h1]
      _ = X := h2
  have hdeg : (ψ X).natDegree = 1 :=
    Nat.eq_one_of_mul_eq_one_right (by rw [← natDegree_comp, hcomp_eq, natDegree_X])
  have hlin : ψ X = C ((ψ X).coeff 1) * X + C ((ψ X).coeff 0) :=
    Polynomial.eq_X_add_C_of_natDegree_le_one hdeg.le
  have hc0 : (ψ X).coeff 0 = 0 := by
    have h0 : eval 0 (ψ X) = 0 := he0
    rw [hlin] at h0; simpa using h0
  have hc1 : (ψ X).coeff 1 = 1 := by
    have h1 : eval 1 (ψ X) = 1 := he1
    rw [hlin, hc0] at h1; simpa using h1
  have hψX : ψ X = X := by rw [hlin, hc0, hc1]; simp
  exact congrArg AlgHom.toRingHom
    (Polynomial.algHom_ext (by simpa using hψX) : ψ = AlgHom.id k k[X])

/-- **Rigidity of `(ℙ¹_k, 0, 1, ∞)`** (under standard Lean axioms): every automorphism of `ℙ¹_k`
over `Spec k` fixing `0`, `1`, and `∞` is the identity. -/
theorem subsingleton_aut_projectiveLineThreePointed (k : Type u) [Field k] :
    Subsingleton (Aut (projectiveLineThreePointed k)) := by
  refine ⟨fun φ₁ φ₂ ↦ ?_⟩
  suffices htriv : ∀ φ : Aut (projectiveLineThreePointed k), φ = 1 by rw [htriv φ₁, htriv φ₂]
  intro φ
  apply Aut.ext; apply Iso.ext; apply PointedPrestableFamily.hom_ext
  set f : projectiveLine k ⟶ projectiveLine k := φ.asIso.hom.hom
  set f' : projectiveLine k ⟶ projectiveLine k := φ.asIso.inv.hom
  have hf_inv : f ≫ f' = 𝟙 _ := congrArg PointedPrestableFamily.Hom.hom φ.asIso.hom_inv_id
  have hinv_f : f' ≫ f = 𝟙 _ := congrArg PointedPrestableFamily.Hom.hom φ.asIso.inv_hom_id
  have hf_over : f ≫ (projectiveLine k ↘ Spec (CommRingCat.of k)) =
      (projectiveLine k ↘ Spec (CommRingCat.of k)) := φ.asIso.hom.hom_comp_toBase
  have hf'_over : f' ≫ (projectiveLine k ↘ Spec (CommRingCat.of k)) =
      (projectiveLine k ↘ Spec (CommRingCat.of k)) := φ.asIso.inv.hom_comp_toBase
  have hf0 : projectiveLineAffineSection k 0 ≫ f = projectiveLineAffineSection k 0 :=
    φ.asIso.hom.marking_comp_hom 0
  have hf1 : projectiveLineAffineSection k 1 ≫ f = projectiveLineAffineSection k 1 :=
    φ.asIso.hom.marking_comp_hom 1
  have hfinf : projectiveLine.infinitySection k ≫ f = projectiveLine.infinitySection k :=
    φ.asIso.hom.marking_comp_hom 2
  have hf'inf : projectiveLine.infinitySection k ≫ f' = projectiveLine.infinitySection k :=
    φ.asIso.inv.marking_comp_hom 2
  set ι := projectiveLine.polynomialChartι k 0
  have hinf_eq : projectiveLine.infinitySection k default = projectiveLine.infinity k := by
    have h : projectiveLine.infinitySection k default ∈ (Set.range ι)ᶜ :=
      projectiveLine.infinitySection_notMem_range_polynomialChartι k default
    rwa [projectiveLine.compl_range_polynomialChartι k, Set.mem_singleton_iff] at h
  have hrange : ∀ {h h' : projectiveLine k ⟶ projectiveLine k}, h ≫ h' = 𝟙 _ →
      projectiveLine.infinitySection k ≫ h' = projectiveLine.infinitySection k →
      Set.range (ι ≫ h) ⊆ Set.range ι := by
    intro h h' hhh' hh'inf
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Hom.comp_apply]
    by_contra hnot
    have hinf : h (ι x) = projectiveLine.infinity k := by
      have : h (ι x) ∈ (Set.range ι)ᶜ := hnot
      rwa [projectiveLine.compl_range_polynomialChartι k, Set.mem_singleton_iff] at this
    have hback : ι x = projectiveLine.infinity k := by
      calc ι x = (h ≫ h') (ι x) := by rw [hhh']; rfl
        _ = h' (h (ι x)) := Scheme.Hom.comp_apply h h' (ι x)
        _ = h' (projectiveLine.infinity k) := by rw [hinf]
        _ = h' (projectiveLine.infinitySection k default) := by rw [hinf_eq]
        _ = (projectiveLine.infinitySection k ≫ h') default :=
          (Scheme.Hom.comp_apply (projectiveLine.infinitySection k) h' default).symm
        _ = projectiveLine.infinitySection k default := by rw [hh'inf]
        _ = projectiveLine.infinity k := hinf_eq
    exact projectiveLine.infinity_notMem_range_polynomialChartι k ⟨x, hback⟩
  let g : Spec (CommRingCat.of k[X]) ⟶ Spec (CommRingCat.of k[X]) :=
    IsOpenImmersion.lift ι (ι ≫ f) (hrange hf_inv hf'inf)
  let g' : Spec (CommRingCat.of k[X]) ⟶ Spec (CommRingCat.of k[X]) :=
    IsOpenImmersion.lift ι (ι ≫ f') (hrange hinv_f hfinf)
  have hg_fac : g ≫ ι = ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hg'_fac : g' ≫ ι = ι ≫ f' := IsOpenImmersion.lift_fac _ _ _
  have hg'g : g' ≫ g = 𝟙 _ := (cancel_mono ι).mp <| by
    rw [Category.assoc, hg_fac, ← Category.assoc, hg'_fac, Category.assoc, hinv_f,
      Category.comp_id, Category.id_comp]
  let φg : k[X] →+* k[X] := (Spec.preimage g).hom
  let φg' : k[X] →+* k[X] := (Spec.preimage g').hom
  have hφg_comp : φg'.comp φg = RingHom.id _ := by
    have h := congrArg Spec.preimage hg'g
    rw [Spec.preimage_comp, Spec.preimage_id] at h
    exact congrArg CommRingCat.Hom.hom h
  have hC : ∀ {u : Spec (CommRingCat.of k[X]) ⟶ Spec (CommRingCat.of k[X])}
      {h : projectiveLine k ⟶ projectiveLine k}, u ≫ ι = ι ≫ h →
      h ≫ (projectiveLine k ↘ Spec (CommRingCat.of k)) =
        (projectiveLine k ↘ Spec (CommRingCat.of k)) →
      ∀ c : k, (Spec.preimage u).hom (algebraMap k k[X] c) = algebraMap k k[X] c := by
    intro u h hu hh c
    have hover : u ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[X])) =
        Spec.map (CommRingCat.ofHom (algebraMap k k[X])) := by
      rw [← projectiveLine.polynomialChartι_over k 0, ← Category.assoc, hu, Category.assoc, hh]
    have hpre := congrArg Spec.preimage hover
    rw [Spec.preimage_comp, Spec.preimage_map] at hpre
    exact congrArg (fun m : CommRingCat.of k ⟶ CommRingCat.of k[X] ↦ m.hom c) hpre
  have heval : ∀ c : k, projectiveLineAffineSection k c ≫ f = projectiveLineAffineSection k c →
      eval c (φg X) = c := by
    intro c hfc
    have hsg : Spec.map (CommRingCat.ofHom (evalRingHom c)) ≫ g =
        Spec.map (CommRingCat.ofHom (evalRingHom c)) := (cancel_mono ι).mp <| by
      rw [Category.assoc, hg_fac, ← Category.assoc]; exact hfc
    have h := congrArg Spec.preimage hsg
    rw [Spec.preimage_comp, Spec.preimage_map] at h
    have hcomp : (evalRingHom c).comp φg = evalRingHom c := congrArg CommRingCat.Hom.hom h
    simpa using congrArg (fun m : k[X] →+* k ↦ m X) hcomp
  have hψid : φg = RingHom.id k[X] :=
    ringHom_eq_id_of_leftInv_eval_zero_one hφg_comp (hC hg_fac hf_over) (hC hg'_fac hf'_over)
      (heval 0 hf0) (heval 1 hf1)
  have hg_id : g = 𝟙 _ := by
    rw [← Spec.map_preimage g, show Spec.preimage g = 𝟙 _ from CommRingCat.hom_ext hψid,
      Spec.map_id]
  change f = 𝟙 (projectiveLine k)
  refine TauCeti.ext_of_isSchemeTheoreticallyDominant ι
    (projectiveLine k ↘ Spec (CommRingCat.of k)) (by rw [hf_over, Category.id_comp]) ?_
  rw [Category.comp_id, ← hg_fac, hg_id, Category.id_comp]

section BaseChangeMarkings

open scoped TensorProduct

private noncomputable def awayMapOfEq {R₁ R₂ A₁ A₂ : Type u} [CommRing R₁] [CommRing R₂]
    [CommRing A₁] [CommRing A₂] [Algebra R₁ A₁] [Algebra R₂ A₂]
    {𝒜₁ : ℕ → Submodule R₁ A₁} {𝒜₂ : ℕ → Submodule R₂ A₂}
    [GradedAlgebra 𝒜₁] [GradedAlgebra 𝒜₂]
    (f : 𝒜₁ →+*ᵍ 𝒜₂) {s₁ : A₁} {s₂ : A₂} (heq : f s₁ = s₂) :
    HomogeneousLocalization.Away 𝒜₁ s₁ →+* HomogeneousLocalization.Away 𝒜₂ s₂ :=
  heq ▸ HomogeneousLocalization.Away.map f s₁

private theorem awayMapOfEq_mk {R₁ R₂ A₁ A₂ : Type u} [CommRing R₁] [CommRing R₂]
    [CommRing A₁] [CommRing A₂] [Algebra R₁ A₁] [Algebra R₂ A₂]
    {𝒜₁ : ℕ → Submodule R₁ A₁} {𝒜₂ : ℕ → Submodule R₂ A₂}
    [GradedAlgebra 𝒜₁] [GradedAlgebra 𝒜₂]
    (f : 𝒜₁ →+*ᵍ 𝒜₂) {d : ℕ} {s₁ : A₁} (hs₁ : s₁ ∈ 𝒜₁ d) {s₂ : A₂} (hs₂ : s₂ ∈ 𝒜₂ d)
    (heq : f s₁ = s₂) (n : ℕ) (a : A₁) (ha : a ∈ 𝒜₁ (n • d)) :
    awayMapOfEq f heq (HomogeneousLocalization.Away.mk 𝒜₁ hs₁ n a ha) =
      HomogeneousLocalization.Away.mk 𝒜₂ hs₂ n (f a) (f.2 ha) := by
  subst heq
  exact HomogeneousLocalization.Away.map_mk f s₁ hs₁ n a ha

private theorem awayMapOfEq_algebraMap {R A₁ A₂ : Type u} [CommRing R]
    [CommRing A₁] [CommRing A₂] [Algebra R A₁] [Algebra R A₂]
    {𝒜₁ : ℕ → Submodule R A₁} {𝒜₂ : ℕ → Submodule R A₂}
    [GradedAlgebra 𝒜₁] [GradedAlgebra 𝒜₂]
    (f : 𝒜₁ →+*ᵍ 𝒜₂) {s₁ : A₁} {s₂ : A₂} (heq : f s₁ = s₂)
    (hR : ∀ r : R, f (algebraMap R A₁ r) = algebraMap R A₂ r) (r : R) :
    awayMapOfEq f heq (algebraMap R (HomogeneousLocalization.Away 𝒜₁ s₁) r) =
      algebraMap R (HomogeneousLocalization.Away 𝒜₂ s₂) r := by
  subst heq
  apply HomogeneousLocalization.val_injective
  rw [awayMapOfEq, HomogeneousLocalization.Away.map, HomogeneousLocalization.val_map,
    HomogeneousLocalization.val_algebraMap, HomogeneousLocalization.val_algebraMap]
  change Localization.awayMap f.toRingHom s₁ (algebraMap A₁ _ (algebraMap R A₁ r)) =
    algebraMap A₂ _ (algebraMap R A₂ r)
  rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
  exact congrArg _ (hR r)

private theorem awayι_comp_map_of_eq {R₁ R₂ A₁ A₂ : Type u} [CommRing R₁] [CommRing R₂]
    [CommRing A₁] [CommRing A₂] [Algebra R₁ A₁] [Algebra R₂ A₂]
    {𝒜₁ : ℕ → Submodule R₁ A₁} {𝒜₂ : ℕ → Submodule R₂ A₂}
    [GradedAlgebra 𝒜₁] [GradedAlgebra 𝒜₂]
    (f : 𝒜₁ →+*ᵍ 𝒜₂)
    (hf : HomogeneousIdeal.irrelevant 𝒜₂ ≤ (HomogeneousIdeal.irrelevant 𝒜₁).map f)
    {i : ℕ} (hi : 0 < i) {s₁ : A₁} (hs₁ : s₁ ∈ 𝒜₁ i) {s₂ : A₂} (hs₂ : s₂ ∈ 𝒜₂ i)
    (heq : f s₁ = s₂) :
    Proj.awayι 𝒜₂ s₂ hs₂ hi ≫ Proj.map f hf =
      Spec.map (CommRingCat.ofHom (awayMapOfEq f heq)) ≫ Proj.awayι 𝒜₁ s₁ hs₁ hi := by
  subst heq
  exact Proj.awayι_comp_map f hf hi s₁ hs₁

private theorem symmetricAlgebra_ι_single_eq_coord (R : Type u) [CommRing R] (i : Fin 2) :
    _root_.SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single i 1) = projectiveLine.coord R i := by
  fin_cases i <;> simp [projectiveLine.ι_eq_smul_coord_add_smul_coord R 0]

private noncomputable def projectiveLineBaseChange (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] : projectiveLine S ⟶ projectiveLine R :=
  (Proj.symmetricAlgebraMapIso S (TensorProduct.piScalarRight R S S (Fin 2))).hom ≫
    (Proj.symmetricAlgebraScalarTensorIso R S (Fin 2 → R)).hom ≫
      Proj.baseChangeProjection
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) S

private theorem isPullback_projectiveLineBaseChange (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] :
    IsPullback (projectiveLineBaseChange R S) (projectiveLine S ↘ Spec (.of S))
      (projectiveLine R ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom (algebraMap R S))) := by
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, TauCeti.SymmetricAlgebra.over_eq_projToSpec]
  refine (Proj.isPullback_symmetricAlgebra_baseChange R S (Fin 2 → R)).of_iso
    (Proj.symmetricAlgebraMapIso S (TensorProduct.piScalarRight R S S (Fin 2))).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, projectiveLineBaseChange,
      Iso.inv_hom_id_assoc]
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.eq_inv_comp,
      Proj.symmetricAlgebraMapIso_hom_projToSpec]

private theorem polynomialChartι_comp_baseChangeProjection (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (i : Fin 2) :
    projectiveLine.polynomialChartι S i ≫ projectiveLineBaseChange R S =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap R S))) ≫
        projectiveLine.polynomialChartι R i := by
  let 𝒜R := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
  let eTensor := (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom (R := R) (S := S)
    (M := Fin 2 → R)).toGradedRingHom
  let ePi := SymmetricAlgebra.gradedMap S (TensorProduct.piScalarRight R S S (Fin 2)).toLinearMap
  have hF₂ (j : Fin 2) :
      eTensor (1 ⊗ₜ[R] projectiveLine.coord R j) =
        _root_.SymmetricAlgebra.ι S (S ⊗[R] (Fin 2 → R)) (1 ⊗ₜ[R] Pi.single j 1) := by
    rw [← symmetricAlgebra_ι_single_eq_coord R j]
    change TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom
        (1 ⊗ₜ[R] _root_.SymmetricAlgebra.ι R (Fin 2 → R) (Pi.single j 1)) = _
    rw [TensorProduct.scalarTensorGradedAlgHom_apply]
    exact _root_.SymmetricAlgebra.scalarTensorBialgEquiv_tmul_ι 1 (Pi.single j 1)
  have hF₃ (j : Fin 2) :
      ePi (_root_.SymmetricAlgebra.ι S (S ⊗[R] (Fin 2 → R)) (1 ⊗ₜ[R] Pi.single j 1)) =
        projectiveLine.coord S j := by
    rw [SymmetricAlgebra.gradedMap_apply, _root_.SymmetricAlgebra.map_apply_ι,
      ← symmetricAlgebra_ι_single_eq_coord S j]
    congr 1; funext m
    rw [LinearEquiv.coe_toLinearMap, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul]
    fin_cases j <;> fin_cases m <;> simp
  have hmem₁ : 1 ⊗ₜ[R] projectiveLine.coord R i ∈ (𝒜R 1).baseChange S :=
    Submodule.tmul_mem_baseChange_of_mem 1 (projectiveLine.coord_mem R i)
  have hmem₂ : _root_.SymmetricAlgebra.ι S (S ⊗[R] (Fin 2 → R)) (1 ⊗ₜ[R] Pi.single i 1) ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] (Fin 2 → R)) 1 :=
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule S _ _
  have hsq₁ := Proj.awayι_baseChangeProjection 𝒜R S (projectiveLine.coord_mem R i) one_pos
  have hsq₂ : Proj.awayι (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] (Fin 2 → R)))
      (_root_.SymmetricAlgebra.ι S (S ⊗[R] (Fin 2 → R)) (1 ⊗ₜ[R] Pi.single i 1)) hmem₂ one_pos ≫
      (Proj.symmetricAlgebraScalarTensorIso R S (Fin 2 → R)).hom =
      Spec.map (CommRingCat.ofHom (awayMapOfEq eTensor (hF₂ i))) ≫
        Proj.awayι (fun n ↦ (𝒜R n).baseChange S) (1 ⊗ₜ[R] projectiveLine.coord R i)
          hmem₁ one_pos := by
    rw [Proj.symmetricAlgebraScalarTensorIso_hom]
    exact awayι_comp_map_of_eq eTensor _ one_pos hmem₁ hmem₂ (hF₂ i)
  have hsq₃ : projectiveLine.awayι S i ≫
      (Proj.symmetricAlgebraMapIso S (TensorProduct.piScalarRight R S S (Fin 2))).hom =
      Spec.map (CommRingCat.ofHom (awayMapOfEq ePi (hF₃ i))) ≫
        Proj.awayι (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (S ⊗[R] (Fin 2 → R)))
          (_root_.SymmetricAlgebra.ι S (S ⊗[R] (Fin 2 → R)) (1 ⊗ₜ[R] Pi.single i 1))
          hmem₂ one_pos := by
    rw [Proj.symmetricAlgebraMapIso_hom]
    exact awayι_comp_map_of_eq ePi _ one_pos hmem₂ (projectiveLine.coord_mem S i) (hF₃ i)
  rw [projectiveLine.polynomialChartι_def, projectiveLine.polynomialChartι_def,
    projectiveLineBaseChange, Category.assoc, ← Category.assoc (projectiveLine.awayι S i),
    hsq₃, Category.assoc, ← Category.assoc (Proj.awayι _ _ hmem₂ one_pos), hsq₂,
    Category.assoc, hsq₁]
  simp only [Category.assoc, ← Spec.map_comp_assoc]
  congr 2; apply CommRingCat.hom_ext
  have hcomp_eq :
      (projectiveLine.awayEquivPolynomial S i).toRingHom.comp
        ((awayMapOfEq ePi (hF₃ i)).comp ((awayMapOfEq eTensor (hF₂ i)).comp
          (HomogeneousLocalization.Away.baseChangeMap 𝒜R S (projectiveLine.coord R i)))) =
      (Polynomial.mapRingHom (algebraMap R S)).comp
        (projectiveLine.awayEquivPolynomial R i).toRingHom := by
    apply RingHom.ext; intro z
    obtain ⟨p, rfl⟩ := (projectiveLine.awayEquivPolynomial R i).symm.surjective z
    suffices h : ∀ q : R[X],
        projectiveLine.awayEquivPolynomial S i
          (awayMapOfEq ePi (hF₃ i) (awayMapOfEq eTensor (hF₂ i)
            (HomogeneousLocalization.Away.baseChangeMap 𝒜R S (projectiveLine.coord R i)
              ((projectiveLine.awayEquivPolynomial R i).symm q)))) =
        Polynomial.map (algebraMap R S) q by
      simpa using h p
    intro q
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.map_add, hp₁, hp₂]
    | monomial n r =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        Polynomial.map_mul, Polynomial.map_pow]
      congr 1
      · have hC : (projectiveLine.awayEquivPolynomial R i).symm (C r) = algebraMap R _ r :=
          (projectiveLine.awayEquivPolynomial R i).symm.commutes r
        rw [hC, HomogeneousLocalization.Away.baseChangeMap_algebraMap,
          awayMapOfEq_algebraMap eTensor (hF₂ i) (fun s ↦
            (TauCeti.SymmetricAlgebra.scalarTensorGradedAlgHom (R := R) (S := S)
              (M := Fin 2 → R)).commutes s),
          awayMapOfEq_algebraMap ePi (hF₃ i) (fun s ↦ by
            rw [SymmetricAlgebra.gradedMap_apply]; exact AlgHom.commutes _ s),
          (projectiveLine.awayEquivPolynomial S i).commutes]
        change (algebraMap S S[X]) ((algebraMap R S) r) = map (algebraMap R S) (C r)
        rw [Polynomial.algebraMap_eq, Polynomial.map_C]
      · congr 1
        rw [projectiveLine.awayEquivPolynomial_symm_X,
          HomogeneousLocalization.Away.baseChangeMap_mk,
          awayMapOfEq_mk eTensor hmem₁ hmem₂ (hF₂ i),
          awayMapOfEq_mk ePi hmem₂ (projectiveLine.coord_mem S i) (hF₃ i)]
        have hnum : ePi (eTensor (1 ⊗ₜ[R] projectiveLine.coord R i.rev)) =
            projectiveLine.coord S i.rev := by rw [hF₂ i.rev, hF₃ i.rev]
        rw [projectiveLine.awayEquivPolynomial_mk, hnum, projectiveLine.dehomogenize_coord_rev,
          Polynomial.map_X]
  simpa [CommRingCat.hom_comp, RingEquiv.toCommRingCatIso_hom, RingHom.comp_assoc] using hcomp_eq

end BaseChangeMarkings

/-- Every geometric fiber of `(ℙ¹_k, 0, 1, ∞)` has arithmetic genus `0` and trivial (hence finite)
automorphism group, so `(ℙ¹_k, 0, 1, ∞)` is a stable `3`-pointed curve of genus `0` in Lean with
standard axioms. -/
theorem isStablePointedCurve_projectiveLineThreePointed (k : Type u) [Field k] :
    IsStablePointedCurve 0 3 (projectiveLineThreePointed k) := by
  intro K _ _ s
  let φ : k →+* K := (Spec.preimage s).hom
  let : Algebra k K := φ.toAlgebra
  have hs : Spec.map (CommRingCat.ofHom (algebraMap k K)) = s := Spec.map_preimage s
  have hpb : IsPullback (projectiveLineBaseChange k K)
      (projectiveLineThreePointed K).toBase (projectiveLineThreePointed k).toBase s := by
    rw [← hs]; exact isPullback_projectiveLineBaseChange k K
  have hmark : ∀ i : Fin 3, (projectiveLineThreePointed K).marking i ≫
      projectiveLineBaseChange k K = s ≫ (projectiveLineThreePointed k).marking i := by
    intro i
    have hchart (j : Fin 2) (c : k) :
        (Spec.map (CommRingCat.ofHom (evalRingHom (algebraMap k K c))) ≫
            projectiveLine.polynomialChartι K j) ≫ projectiveLineBaseChange k K =
          s ≫ (Spec.map (CommRingCat.ofHom (evalRingHom c)) ≫
            projectiveLine.polynomialChartι k j) := by
      rw [Category.assoc, polynomialChartι_comp_baseChangeProjection, ← Category.assoc,
        ← Spec.map_comp, ← hs, ← Category.assoc, ← Spec.map_comp]
      congr 2; apply CommRingCat.hom_ext; apply Polynomial.ringHom_ext'
      · ext r; simp
      · simp
    fin_cases i
    · have h0 := hchart 0 0
      rw [map_zero] at h0
      exact h0
    · have h1 := hchart 0 1
      rw [map_one] at h1
      exact h1
    · change projectiveLine.infinitySection K ≫ projectiveLineBaseChange k K =
        s ≫ projectiveLine.infinitySection k
      rw [projectiveLine.infinitySection_def, projectiveLine.infinitySection_def]
      have h2 := hchart 1 0
      rw [map_zero] at h2
      exact h2
  let eIso : projectiveLineThreePointed K ≅ (projectiveLineThreePointed k).pullback s :=
    PointedPrestableFamily.isoPullback (projectiveLineThreePointed k) s
      (projectiveLineThreePointed K) (projectiveLineBaseChange k K) hpb hmark
  have : Subsingleton (Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial (projectiveLineThreePointed K).total).obj 1) :=
    projectiveLine.subsingleton_cohomology_one_trivial K
  have : Subsingleton (Aut (projectiveLineThreePointed K)) :=
    subsingleton_aut_projectiveLineThreePointed K
  exact isStablePointedCurve_fiber_of_iso K eIso inferInstance Module.finrank_zero_of_subsingleton
    inferInstance

/-- Concrete witness under standard Lean axioms in `ℳ̄_{0,3}(Spec k)`: the 3-pointed projective
line `(ℙ¹_k, 0, 1, ∞)`. -/
@[expose] noncomputable def stableCurvesStack.projectiveLineThreePointedObj
    (k : Type u) [Field k] :
    (stableCurvesStack.{u} 0 3).obj (.mk (op (Spec (CommRingCat.of k)))) :=
  Core.mk ⟨projectiveLineThreePointed k, isStablePointedCurve_projectiveLineThreePointed k⟩

/-- The underlying stable `3`-pointed curve of `stableCurvesStack.projectiveLineThreePointedObj k`
is `projectiveLineThreePointed k`. -/
@[simp, grind =]
theorem stableCurvesStack_projectiveLineThreePointedObj_of (k : Type u) [Field k] :
    (stableCurvesStack.projectiveLineThreePointedObj k).of =
      ⟨projectiveLineThreePointed k, isStablePointedCurve_projectiveLineThreePointed k⟩ :=
  rfl

/-- The automorphism group of `(ℙ¹_k, 0, 1, ∞)` in `ℳ̄_{0,3}(Spec k)` is trivial under standard
Lean axioms. -/
theorem subsingleton_aut_stableCurvesStack_projectiveLineThreePointed (k : Type u) [Field k] :
    Subsingleton (Aut (stableCurvesStack.projectiveLineThreePointedObj k)) := by
  let P : StablePointedFamily 0 3 (Spec (CommRingCat.of k)) :=
    ⟨projectiveLineThreePointed k, isStablePointedCurve_projectiveLineThreePointed k⟩
  let e₁ := coreAutMulEquiv P
  let e₂ := fullyFaithfulAutMulEquiv
    (isStablePointedCurveProperty 0 3 (Spec (CommRingCat.of k))).fullyFaithfulι P
  have : Subsingleton
      (Aut ((isStablePointedCurveProperty 0 3 (Spec (CommRingCat.of k))).ι.obj P)) :=
    subsingleton_aut_projectiveLineThreePointed k
  exact (e₁.trans e₂).toEquiv.subsingleton

/-! ### 5. Sharpness Counterexample (under standard Lean axioms): Unmarked `ℙ¹_ℚ` (`g = 0, n = 0`)
-/

section ScalingAutomorphisms

/-- Linear equivalence on `k²` fixing `e₀` and scaling `e₁` by `c : kˣ`. -/
@[expose] noncomputable def projectiveLineScaleLinearEquiv (k : Type u) [Field k] (c : kˣ) :
    (Fin 2 → k) ≃ₗ[k] (Fin 2 → k) where
  toFun v := ![v 0, (c : k) * v 1]
  invFun v := ![v 0, (c⁻¹ : kˣ) * v 1]
  map_add' u v := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' r v := by ext i; fin_cases i <;> simp [mul_left_comm]
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

/-- Action of `projectiveLineScaleLinearEquiv k c` on a vector `v : Fin 2 → k`. -/
theorem projectiveLineScaleLinearEquiv_apply (k : Type u) [Field k] (c : kˣ) (v : Fin 2 → k) :
    projectiveLineScaleLinearEquiv k c v = ![v 0, (c : k) * v 1] :=
  rfl

/-- The scaling automorphism `X ↦ c • X` of the unmarked projective line `ℙ¹_k` over `Spec k`. -/
@[expose] noncomputable def projectiveLineScaleAut (k : Type u) [Field k] (c : kˣ) :
    Aut (projectiveLinePointedPrestable k) :=
  Aut.of <| PointedPrestableFamily.isoMk
    (Proj.symmetricAlgebraMapIso k (projectiveLineScaleLinearEquiv k c))
    (by
      change (Proj.symmetricAlgebraMapIso k (projectiveLineScaleLinearEquiv k c)).hom ≫
        (projectiveLine k ↘ Spec (CommRingCat.of k)) = projectiveLine k ↘ Spec (CommRingCat.of k)
      rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec, Proj.symmetricAlgebraMapIso_hom_projToSpec])
    (fun i ↦ i.elim0)

/-- The underlying scheme automorphism of `projectiveLineScaleAut k c` is the graded linear
automorphism induced by `projectiveLineScaleLinearEquiv k c`. -/
theorem projectiveLineScaleAut_asIso_hom_hom (k : Type u) [Field k] (c : kˣ) :
    (projectiveLineScaleAut k c).asIso.hom.hom =
      (Proj.symmetricAlgebraMapIso k (projectiveLineScaleLinearEquiv k c)).hom :=
  PointedPrestableFamily.isoMk_hom_hom _ _ _

/-- Distinct units `c₁ ≠ c₂ : kˣ` induce distinct scaling automorphisms of `ℙ¹_k`. -/
theorem projectiveLineScaleAut_injective (k : Type u) [Field k] :
    Function.Injective (projectiveLineScaleAut k) := by
  intro c₁ c₂ heq
  have hhom : (Proj.symmetricAlgebraMapIso k (projectiveLineScaleLinearEquiv k c₁)).hom =
      (Proj.symmetricAlgebraMapIso k (projectiveLineScaleLinearEquiv k c₂)).hom := by
    have h := congrArg (fun α : Aut (projectiveLinePointedPrestable k) ↦ α.asIso.hom.hom) heq
    exact (projectiveLineScaleAut_asIso_hom_hom k c₁).symm.trans
      (h.trans (projectiveLineScaleAut_asIso_hom_hom k c₂))
  have hchart (c : kˣ) :
      projectiveLine.polynomialChartι k 0 ≫
        (Proj.symmetricAlgebraMapIso k (projectiveLineScaleLinearEquiv k c)).hom =
      Spec.map (CommRingCat.ofHom (aeval (C (c : k) * X)).toRingHom) ≫
        projectiveLine.polynomialChartι k 0 := by
    let Fc := SymmetricAlgebra.gradedMap k (projectiveLineScaleLinearEquiv k c).toLinearMap
    have h0 : Fc (projectiveLine.coord k 0) = projectiveLine.coord k 0 := by
      rw [← symmetricAlgebra_ι_single_eq_coord k 0, SymmetricAlgebra.gradedMap_apply,
        _root_.SymmetricAlgebra.map_apply_ι]
      congr 1; ext i; fin_cases i <;> simp [projectiveLineScaleLinearEquiv]
    have h1 : Fc (projectiveLine.coord k 1) = (c : k) • projectiveLine.coord k 1 := by
      rw [← symmetricAlgebra_ι_single_eq_coord k 1, SymmetricAlgebra.gradedMap_apply,
        _root_.SymmetricAlgebra.map_apply_ι, ← map_smul]
      congr 1; ext i; fin_cases i <;> simp [projectiveLineScaleLinearEquiv]
    have hsq : projectiveLine.awayι k 0 ≫
        (Proj.symmetricAlgebraMapIso k (projectiveLineScaleLinearEquiv k c)).hom =
        Spec.map (CommRingCat.ofHom (awayMapOfEq Fc h0)) ≫ projectiveLine.awayι k 0 := by
      rw [Proj.symmetricAlgebraMapIso_hom]
      exact awayι_comp_map_of_eq Fc _ one_pos (projectiveLine.coord_mem k 0)
        (projectiveLine.coord_mem k 0) h0
    rw [projectiveLine.polynomialChartι_def, Category.assoc, hsq, ← Category.assoc,
      ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2; apply CommRingCat.hom_ext
    have hring : (projectiveLine.awayEquivPolynomial k 0).toRingHom.comp (awayMapOfEq Fc h0) =
        (aeval (C (c : k) * X)).toRingHom.comp
          (projectiveLine.awayEquivPolynomial k 0).toRingHom := by
      apply RingHom.ext; intro z
      obtain ⟨p, rfl⟩ := (projectiveLine.awayEquivPolynomial k 0).symm.surjective z
      suffices h : ∀ q : k[X], projectiveLine.awayEquivPolynomial k 0
          (awayMapOfEq Fc h0 ((projectiveLine.awayEquivPolynomial k 0).symm q)) =
          aeval (C (c : k) * X) q by
        simpa using h p
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | monomial n r =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]
        congr 1
        · have hC : (projectiveLine.awayEquivPolynomial k 0).symm (C r) = algebraMap k _ r :=
            (projectiveLine.awayEquivPolynomial k 0).symm.commutes r
          rw [hC, awayMapOfEq_algebraMap Fc h0 (fun s ↦ by
            rw [SymmetricAlgebra.gradedMap_apply]; exact AlgHom.commutes _ s),
            (projectiveLine.awayEquivPolynomial k 0).commutes]
        · congr 1
          have hdehom : projectiveLine.dehomogenize k 0 (projectiveLine.coord k 1) = X :=
            projectiveLine.dehomogenize_coord_rev k 0
          rw [projectiveLine.awayEquivPolynomial_symm_X,
            awayMapOfEq_mk Fc (projectiveLine.coord_mem k 0) (projectiveLine.coord_mem k 0) h0,
            projectiveLine.awayEquivPolynomial_mk, show (Fin.rev (0 : Fin 2)) = 1 from rfl,
            h1, map_smul, hdehom, Algebra.smul_def, Polynomial.algebraMap_eq]
    simpa [CommRingCat.hom_comp, RingEquiv.toCommRingCatIso_hom] using hring
  have hspec : Spec.map (CommRingCat.ofHom (aeval (C (c₁ : k) * X)).toRingHom) =
      Spec.map (CommRingCat.ofHom (aeval (C (c₂ : k) * X)).toRingHom) :=
    (cancel_mono (projectiveLine.polynomialChartι k 0)).mp <| by
      rw [← hchart c₁, ← hchart c₂, hhom]
  have hpre := congrArg Spec.preimage hspec
  rw [Spec.preimage_map, Spec.preimage_map] at hpre
  have hX : C (c₁ : k) * X = C (c₂ : k) * X := by
    simpa using congrArg (fun m : CommRingCat.of k[X] ⟶ CommRingCat.of k[X] ↦ m.hom X) hpre
  exact Units.ext (by simpa using congrArg (fun p : k[X] ↦ p.coeff 1) hX)

/-- Over any field `k` with infinitely many units, the unmarked projective line `ℙ¹_k` has
infinitely many automorphisms over `Spec k`. -/
theorem infinite_aut_projectiveLinePointedPrestable (k : Type u) [Field k] [Infinite kˣ] :
    Infinite (Aut (projectiveLinePointedPrestable k)) :=
  Infinite.of_injective (projectiveLineScaleAut k) (projectiveLineScaleAut_injective k)

private theorem infinite_units_of_charZero (k : Type u) [Field k] [CharZero k] :
    Infinite kˣ :=
  Infinite.of_injective
    (fun n : ℕ ↦ Units.mk0 ((n : k) + 1) (by exact_mod_cast Nat.succ_ne_zero n))
    fun m n h ↦ Nat.cast_injective (add_right_cancel
      (congrArg (fun v : kˣ ↦ (v : k)) h : (m : k) + 1 = (n : k) + 1))

private theorem infinite_units_ulift_rat : Infinite (ULift.{u} ℚ)ˣ :=
  Infinite.of_injective
    (fun n : ℕ ↦ Units.mk0 (ULift.up ((n : ℚ) + 1)) fun h ↦ by
      have : (n : ℚ) + 1 = 0 := congrArg ULift.down h
      have : (0 : ℚ) < (n : ℚ) + 1 := by positivity
      linarith)
    fun m n h ↦ Nat.cast_injective (add_right_cancel
      (congrArg (fun v : (ULift.{u} ℚ)ˣ ↦ v.val.down) h : (m : ℚ) + 1 = (n : ℚ) + 1))

/-- Over `Spec (ULift ℚ)`, the unmarked projective line `ℙ¹_ℚ` has infinitely many automorphisms. -/
theorem infinite_aut_projectiveLinePointedPrestable_rat :
    Infinite (Aut (projectiveLinePointedPrestable (ULift.{u} ℚ))) :=
  have := infinite_units_ulift_rat.{u}
  infinite_aut_projectiveLinePointedPrestable (ULift.{u} ℚ)

/-- **Sharpness counterexample (`g = 0, n = 0`)**: the unmarked projective line `ℙ¹_ℚ` is NOT a
stable `0`-pointed curve of genus `0`, because its geometric fiber over `AlgebraicClosure (ULift ℚ)`
has infinitely many automorphisms. -/
theorem not_isStablePointedCurve_projectiveLinePointedPrestable_rat :
    ¬ IsStablePointedCurve 0 0 (projectiveLinePointedPrestable (ULift.{u} ℚ)) := by
  intro hstab
  let K : Type u := AlgebraicClosure (ULift.{u} ℚ)
  let s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (ULift.{u} ℚ)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℚ) K))
  have hfin : Finite (Aut ((projectiveLinePointedPrestable (ULift.{u} ℚ)).pullback s)) :=
    hstab.finite_aut K s
  have hpb : IsPullback (projectiveLine.baseChangeProjection (ULift.{u} ℚ) K)
      (projectiveLinePointedPrestable K).toBase
      (projectiveLinePointedPrestable (ULift.{u} ℚ)).toBase s :=
    projectiveLine.isPullback_baseChangeProjection (ULift.{u} ℚ) K
  let eIso : projectiveLinePointedPrestable K ≅
      (projectiveLinePointedPrestable (ULift.{u} ℚ)).pullback s :=
    PointedPrestableFamily.isoPullback (projectiveLinePointedPrestable (ULift.{u} ℚ)) s
      (projectiveLinePointedPrestable K) (projectiveLine.baseChangeProjection (ULift.{u} ℚ) K)
      hpb (fun i ↦ i.elim0)
  have hfinK : Finite (Aut (projectiveLinePointedPrestable K)) :=
    Finite.of_equiv _ (autEquivOfIso eIso.symm)
  have : CharZero (ULift.{u} ℚ) := ⟨fun m n h ↦ Nat.cast_injective (congrArg ULift.down h)⟩
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap (ULift.{u} ℚ) K).injective
  have : Infinite Kˣ := infinite_units_of_charZero K
  exact @not_finite _ (infinite_aut_projectiveLinePointedPrestable K) hfinK

/-- **Sharpness counterexample (`2 < 2 * g + n` fails)**: the prestable curve stack
`pointedPrestableStack 0` does NOT have finite inertia, because `ℙ¹_ℚ` has infinite stabilizer. -/
theorem not_hasFiniteInertia_pointedPrestableStack_zero :
    ¬ HasFiniteInertia (pointedPrestableStack.{u} 0) := fun h ↦ by
  let x : (pointedPrestableStack.{u} 0).obj (.mk (op (Spec (CommRingCat.of (ULift.{u} ℚ))))) :=
    Core.mk (projectiveLinePointedPrestable (ULift.{u} ℚ))
  have hfin : Finite (Aut x) := h.finite_aut_spec_field (ULift.{u} ℚ) x
  have hfin' : Finite (Aut (projectiveLinePointedPrestable (ULift.{u} ℚ))) :=
    Finite.of_equiv (Aut x) (coreAutMulEquiv (projectiveLinePointedPrestable (ULift.{u} ℚ))).toEquiv
  exact @not_finite _ infinite_aut_projectiveLinePointedPrestable_rat.{u} hfin'

/-- **Sharpness counterexample (`2 < 2 * g + n` fails)**: the prestable curve stack
`pointedPrestableStack 0` does NOT have finite diagonal. -/
theorem not_hasFiniteDiagonal_pointedPrestableStack_zero :
    ¬ HasFiniteDiagonal (pointedPrestableStack.{u} 0) := fun h ↦
  not_hasFiniteInertia_pointedPrestableStack_zero h.toHasFiniteInertia

end ScalingAutomorphisms

end PaperLib.AlgebraicGeometry.Stack
