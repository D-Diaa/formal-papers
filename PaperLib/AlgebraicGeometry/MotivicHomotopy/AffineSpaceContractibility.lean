module

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LinearHypersurfaceRigidity
public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.PlaneFormExtension
public import PaperLib.AlgebraicGeometry.MotivicHomotopy.BirationalHomotopy
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Homotopy.Contractible

import PaperLib.AlgebraicGeometry.AffineSpace.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Analysis.Convex.Contractible
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.Topology.Constructible.Basic

/-!
# $\mathbb{A}^1$-Contractibility, Sheaf Obstructions, Ruledness, and Surface Descent

Unstable $\mathbb{A}^1$-contractibility in `AlgebraicGeometry.SmoothOver S`,
$\mathbb{A}^1$-invariant Nisnevich sheaf obstructions and unit rigidity, affine-line domination and
the $\mathbb{A}^1$-ruledness / $\mathbb{A}^1$-uniruledness hierarchy, surface characterization
interfaces, descent over uncountable algebraically closed extensions, and locally nilpotent
derivation slice bridges.
-/

public section
noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Simplicial TensorProduct

namespace AlgebraicGeometry.SmoothOver

/-! ### 1. $\mathbb{A}^1$-Contractibility in `SmoothOver S` -/

section Contractibility

variable {S : Scheme.{u}}

/-- The canonical morphism from any `X : SmoothOver S` to the terminal object `base S`. -/
@[expose] def toBase (X : SmoothOver S) : X ⟶ base S := (isTerminalBase S).from X

theorem toBase_def (X : SmoothOver S) : toBase X = (isTerminalBase S).from X := rfl

/-- Uniqueness of morphisms into the terminal object `base S`. -/
theorem eq_toBase {X : SmoothOver S} (f : X ⟶ base S) : f = toBase X :=
  (isTerminalBase S).hom_ext f (toBase X)

@[simp] theorem toBase_base (S : Scheme.{u}) : toBase (base S) = 𝟙 (base S) := (eq_toBase _).symm

@[simp] theorem comp_toBase {X Y : SmoothOver S} (f : X ⟶ Y) : f ≫ toBase Y = toBase X :=
  eq_toBase _

/-- `X : SmoothOver S` is $\mathbb{A}^1$-*contractible* if `toBase X` becomes an isomorphism in
`A1HomotopyCategory S`. -/
def IsA1Contractible (X : SmoothOver S) : Prop :=
  IsIso ((a1WeakEquiv S).Q.map ((yonedaSimplicial S).map (toBase X)))

@[grind =] theorem isA1Contractible_def (X : SmoothOver S) :
    IsA1Contractible X ↔ IsIso ((a1WeakEquiv S).Q.map ((yonedaSimplicial S).map (toBase X))) :=
  Iff.rfl

/-- The base scheme `base S` is $\mathbb{A}^1$-contractible. -/
theorem isA1Contractible_base (S : Scheme.{u}) : IsA1Contractible (base S) := by
  rw [isA1Contractible_def, toBase_base, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]; infer_instance

/-- $\mathbb{A}^1$-contractibility transfers across isomorphisms in `SmoothOver S`. -/
theorem IsA1Contractible.of_iso {X Y : SmoothOver S} (e : X ≅ Y) (hY : IsA1Contractible Y) :
    IsA1Contractible X := by
  rw [isA1Contractible_def, ← comp_toBase e.hom, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp]
  have : IsIso ((a1WeakEquiv S).Q.map ((yonedaSimplicial S).map (toBase Y))) := hY; infer_instance

theorem isA1Contractible_congr {X Y : SmoothOver S} (e : X ≅ Y) :
    IsA1Contractible X ↔ IsA1Contractible Y := ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- If `X` is $\mathbb{A}^1$-contractible, then so is `X ⨯ affineLine S`. -/
theorem IsA1Contractible.prod_affineLine {X : SmoothOver S} (hX : IsA1Contractible X) :
    IsA1Contractible (X ⨯ affineLine S) := by
  rw [isA1Contractible_def, ← comp_toBase (Limits.prod.fst : X ⨯ affineLine S ⟶ X),
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  have : IsIso ((a1WeakEquiv S).Q.map ((yonedaSimplicial S).map (toBase X))) := hX
  have : IsIso ((a1WeakEquiv S).Q.map
      ((yonedaSimplicial S).map (Limits.prod.fst : X ⨯ affineLine S ⟶ X))) :=
    Localization.inverts (a1WeakEquiv S).Q (a1WeakEquiv S) _ (fun _ _ _ _ hA1 ↦ hA1 X)
  infer_instance

/-- The relative affine line `affineLine S` is $\mathbb{A}^1$-contractible. -/
theorem isA1Contractible_affineLine (S : Scheme.{u}) : IsA1Contractible (affineLine S) :=
  (isA1Contractible_base S).prod_affineLine.of_iso
    { hom := Limits.prod.lift (toBase (affineLine S)) (𝟙 (affineLine S)), inv := Limits.prod.snd,
      hom_inv_id := Limits.prod.lift_snd _ _,
      inv_hom_id := Limits.prod.hom_ext (eq_toBase _ |>.trans (eq_toBase _).symm) (by simp) }

/-- Any retract of an $\mathbb{A}^1$-contractible smooth `S`-scheme is
$\mathbb{A}^1$-contractible. -/
theorem IsA1Contractible.of_retract {X Y : SmoothOver S} (i : Y ⟶ X) (r : X ⟶ Y)
    (hir : i ≫ r = 𝟙 Y) (hX : IsA1Contractible X) : IsA1Contractible Y := by
  let F := yonedaSimplicial S ⋙ (a1WeakEquiv S).Q
  change IsIso (F.map (toBase Y))
  have : IsIso (F.map (toBase X)) := hX
  refine ⟨⟨inv (F.map (toBase X)) ≫ F.map r, ?_, ?_⟩⟩
  · rw [← comp_toBase i, F.map_comp, Category.assoc, IsIso.hom_inv_id_assoc, ← F.map_comp,
      hir, F.map_id]
  · rw [Category.assoc, ← F.map_comp, comp_toBase, IsIso.inv_hom_id]

/-- If `X ⨯ Y` is $\mathbb{A}^1$-contractible and `Y` has a section, then `X` is contractible. -/
theorem IsA1Contractible.of_prod_left_of_section {X Y : SmoothOver S} (s : base S ⟶ Y)
    (hXY : IsA1Contractible (X ⨯ Y)) : IsA1Contractible X :=
  hXY.of_retract (Limits.prod.lift (𝟙 X) (toBase X ≫ s)) Limits.prod.fst (Limits.prod.lift_fst _ _)

/-- If `X ⨯ Y` is $\mathbb{A}^1$-contractible and `X` has a section, then `Y` is contractible. -/
theorem IsA1Contractible.of_prod_right_of_section {X Y : SmoothOver S} (s : base S ⟶ X)
    (hXY : IsA1Contractible (X ⨯ Y)) : IsA1Contractible Y :=
  hXY.of_retract (Limits.prod.lift (toBase Y ≫ s) (𝟙 Y)) Limits.prod.snd (Limits.prod.lift_snd _ _)

private def coordTop {n : Type u} [Finite n] (S : Scheme.{u}) (i : n) :
    Γ(((forget S).obj (affineSpace n S)).left, ⊤) := AffineSpace.coord S i

private def affineSpaceHom {n : Type u} [Finite n] {Y : SmoothOver S}
    (v : n → Γ(((forget S).obj Y).left, ⊤)) : Y ⟶ affineSpace n S :=
  homMk (AffineSpace.homOfVector ((forget S).obj Y).hom v) (AffineSpace.homOfVector_over _ _)

private lemma affineSpaceHom_appTop_coord {n : Type u} [Finite n] {Y : SmoothOver S}
    (v : n → Γ(((forget S).obj Y).left, ⊤)) (i : n) :
    (((forget S).map (affineSpaceHom v)).left).appTop (coordTop S i) = v i :=
  AffineSpace.homOfVector_appTop_coord _ _ i

private lemma affineSpace_hom_ext {n : Type u} [Finite n] {Y : SmoothOver S}
    {f g : Y ⟶ affineSpace n S}
    (h : ∀ i : n, (((forget S).map f).left).appTop (coordTop S i) =
      (((forget S).map g).left).appTop (coordTop S i)) : f = g :=
  (forget S).map_injective (Over.OverMorphism.ext
    (AffineSpace.hom_ext ((Over.w ((forget S).map f)).trans (Over.w ((forget S).map g)).symm) h))

private def affineLineCoord (S : Scheme.{u}) : Γ(((forget S).obj (affineLine S)).left, ⊤) :=
  coordTop S PUnit.unit

private def affineLineHom {Y : SmoothOver S} (x : Γ(((forget S).obj Y).left, ⊤)) :
    Y ⟶ affineLine S := affineSpaceHom fun _ : PUnit.{u + 1} ↦ x

private lemma affineLineHom_appTop {Y : SmoothOver S} (x : Γ(((forget S).obj Y).left, ⊤)) :
    (((forget S).map (affineLineHom x)).left).appTop (affineLineCoord S) = x :=
  affineSpaceHom_appTop_coord _ PUnit.unit

private lemma affineLine_hom_ext {Y : SmoothOver S} {f g : Y ⟶ affineLine S}
    (h : (((forget S).map f).left).appTop (affineLineCoord S) =
      (((forget S).map g).left).appTop (affineLineCoord S)) : f = g :=
  affineSpace_hom_ext fun ⟨⟩ ↦ h

private lemma map_appTop_comp {X Y Z : SmoothOver S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : Γ(((forget S).obj Z).left, ⊤)) :
    (((forget S).map (f ≫ g)).left).appTop x =
      (((forget S).map f).left).appTop ((((forget S).map g).left).appTop x) := by
  rw [(forget S).map_comp, Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

private lemma map_appTop_id {X : SmoothOver S} (x : Γ(((forget S).obj X).left, ⊤)) :
    (((forget S).map (𝟙 X)).left).appTop x = x := by
  rw [(forget S).map_id, Over.id_left, Scheme.Hom.id_appTop, CommRingCat.id_apply]

private def affineSpaceEquivIso {m n : Type u} [Finite m] [Finite n] (e : m ≃ n) (S : Scheme.{u}) :
    affineSpace m S ≅ affineSpace n S where
  hom := affineSpaceHom fun j ↦ coordTop S (e.symm j)
  inv := affineSpaceHom fun i ↦ coordTop S (e i)
  hom_inv_id := affineSpace_hom_ext fun i ↦ by
    rw [map_appTop_comp, affineSpaceHom_appTop_coord, affineSpaceHom_appTop_coord,
      e.symm_apply_apply, map_appTop_id]
  inv_hom_id := affineSpace_hom_ext fun j ↦ by
    rw [map_appTop_comp, affineSpaceHom_appTop_coord, affineSpaceHom_appTop_coord,
      e.apply_symm_apply, map_appTop_id]

private def affineSpaceSuccIsoProd (S : Scheme.{u}) (n : ℕ) :
    affineSpace (ULift.{u} (Fin (n + 1))) S ≅ affineSpace (ULift.{u} (Fin n)) S ⨯ affineLine S where
  hom := Limits.prod.lift (affineSpaceHom fun i ↦ coordTop S ⟨i.down.castSucc⟩)
    (affineLineHom (coordTop S ⟨Fin.last n⟩))
  inv := affineSpaceHom fun i ↦ Fin.lastCases
    ((((forget S).map (Limits.prod.snd :
      affineSpace (ULift.{u} (Fin n)) S ⨯ affineLine S ⟶ affineLine S)).left).appTop
      (affineLineCoord S))
    (fun j ↦ (((forget S).map (Limits.prod.fst :
      affineSpace (ULift.{u} (Fin n)) S ⨯ affineLine S ⟶
        affineSpace (ULift.{u} (Fin n)) S)).left).appTop (coordTop S ⟨j⟩))
    i.down
  hom_inv_id := affineSpace_hom_ext fun ⟨i⟩ ↦ by
    rw [map_appTop_comp, affineSpaceHom_appTop_coord, map_appTop_id]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.lastCases_last, ← map_appTop_comp, Limits.prod.lift_snd, affineLineHom_appTop]
    · rw [Fin.lastCases_castSucc, ← map_appTop_comp, Limits.prod.lift_fst,
        affineSpaceHom_appTop_coord]
  inv_hom_id := Limits.prod.hom_ext
    (affineSpace_hom_ext fun ⟨j⟩ ↦ by
      rw [Category.assoc, Limits.prod.lift_fst, Category.id_comp, map_appTop_comp,
        affineSpaceHom_appTop_coord, affineSpaceHom_appTop_coord, Fin.lastCases_castSucc])
    (affineLine_hom_ext (by
      rw [Category.assoc, Limits.prod.lift_snd, Category.id_comp, map_appTop_comp,
        affineLineHom_appTop, affineSpaceHom_appTop_coord, Fin.lastCases_last]))

/-- For every `n : ℕ`, `affineSpace (ULift.{u} (Fin n)) S` is $\mathbb{A}^1$-contractible. -/
theorem isA1Contractible_affineSpace_uliftFin (S : Scheme.{u}) :
    ∀ n : ℕ, IsA1Contractible (affineSpace (ULift.{u} (Fin n)) S)
  | 0 => (isA1Contractible_base S).of_iso
      { hom := toBase _, inv := affineSpaceHom fun i ↦ Fin.elim0 i.down,
        hom_inv_id := affineSpace_hom_ext fun i ↦ Fin.elim0 i.down,
        inv_hom_id := eq_toBase _ |>.trans (toBase_base S) }
  | n + 1 => ((isA1Contractible_affineSpace_uliftFin S n).prod_affineLine).of_iso
      (affineSpaceSuccIsoProd S n)

/-- Every finite-dimensional relative affine space `affineSpace n S` is contractible. -/
theorem isA1Contractible_affineSpace (S : Scheme.{u}) (n : Type u) [Finite n] :
    IsA1Contractible (affineSpace n S) := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin n
  exact (isA1Contractible_affineSpace_uliftFin S k).of_iso
    (affineSpaceEquivIso (e.trans Equiv.ulift.symm) S)

end Contractibility

/-! ### 2. $\mathbb{A}^1$-Invariant Nisnevich Sheaf Obstructions and Unit Rigidity -/

section SheafObstructions

variable {S : Scheme.{u}}

private lemma homotopy_comp_const_eq {X Y : SimplicialObject ((SmoothOver S)ᵒᵖ ⥤ Type u)}
    {f g : X ⟶ Y} (H : SimplicialObject.Homotopy f g) (F : (SmoothOver S)ᵒᵖ ⥤ Type u)
    (β : Y ⟶ (SimplicialObject.const _).obj F) : f ≫ β = g ≫ β := by
  ext ⟨⟨m⟩⟩ U x
  have hc : ∀ k : Fin (m + 2), Y.δ k ≫ β.app (op ⦋m⦌) = β.app (op ⦋m + 1⦌) :=
    fun k ↦ (β.naturality (SimplexCategory.δ k).op).trans (Category.comp_id _)
  have hs : ∀ j : Fin (m + 1), H.h j ≫ β.app (op ⦋m + 1⦌) = H.h 0 ≫ β.app (op ⦋m + 1⦌) := by
    cases m with
    | zero => intro j; fin_cases j; rfl
    | succ k =>
      refine Fin.induction rfl fun i ih ↦ ?_
      rw [← hc i.castSucc.succ, ← Category.assoc, H.h_succ_comp_δ_castSucc_succ i,
        Category.assoc, hc, ih]
  have heq : f.app (op ⦋m⦌) ≫ β.app (op ⦋m⦌) = g.app (op ⦋m⦌) ≫ β.app (op ⦋m⦌) := by
    rw [← H.h_last_comp_δ_last, Category.assoc, hc, hs (Fin.last m),
      ← hc 0, ← Category.assoc, H.h_zero_comp_δ_zero]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app heq U) x

private lemma simHomotopy_id_comp_constSimplicial_eq {A : SimplicialPresheaf S} {f : A ⟶ A}
    (H : SimplicialObject.Homotopy ((simplicialPresheafFlip S).map f) (𝟙 _))
    (F : (SmoothOver S)ᵒᵖ ⥤ Type u) (α : A ⟶ (constSimplicial S).obj F) : f ≫ α = α := by
  let β : (simplicialPresheafFlip S).obj A ⟶ (SimplicialObject.const _).obj F :=
    { app := fun n ↦
        { app := fun U ↦ (α.app U).app n
          naturality := fun _ _ h ↦ ConcreteCategory.hom_ext _ _ fun x ↦
            ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality h) n) x }
      naturality := fun _ _ δ ↦ by
        ext U x; exact ConcreteCategory.congr_hom ((α.app U).naturality δ) x }
  have heq := homotopy_comp_const_eq H F β
  ext U n x; exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app heq n) U) x

private def yonedaSimplicialHomEquiv (F : (SmoothOver S)ᵒᵖ ⥤ Type u) (X : SmoothOver S) :
    ((yonedaSimplicial S).obj X ⟶ (constSimplicial S).obj F) ≃ F.obj (op X) where
  toFun α := ((α.app (op X)).app (op ⦋0⦌)) (𝟙 X)
  invFun s := (constSimplicial S).map (yonedaEquiv.symm s)
  left_inv α := by
    ext ⟨U⟩ n (g : U ⟶ X)
    have hconst : (α.app (op U)).app n = (α.app (op U)).app (op ⦋0⦌) :=
      (Category.id_comp _).symm.trans (((α.app (op U)).naturality
        (SimplexCategory.const n.unop ⦋0⦌ 0).op).trans (Category.comp_id _))
    have hval := ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality g.op) (op ⦋0⦌)) (𝟙 X)
    change ((α.app (op U)).app (op ⦋0⦌)) (g ≫ 𝟙 X) =
      F.map g.op (((α.app (op X)).app (op ⦋0⦌)) (𝟙 X)) at hval
    change F.map g.op (((α.app (op X)).app (op ⦋0⦌)) (𝟙 X)) = ((α.app (op U)).app n) g
    rw [hconst, ← hval, Category.comp_id]; rfl
  right_inv s := by change F.map (𝟙 (op X)) s = s; rw [F.map_id]; rfl

private lemma yonedaSimplicialHomEquiv_precomp (F : (SmoothOver S)ᵒᵖ ⥤ Type u)
    {X Y : SmoothOver S} (f : X ⟶ Y)
    (α : (yonedaSimplicial S).obj Y ⟶ (constSimplicial S).obj F) :
    yonedaSimplicialHomEquiv F X ((yonedaSimplicial S).map f ≫ α) =
      F.map f.op (yonedaSimplicialHomEquiv F Y α) := by
  have hval := ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality f.op) (op ⦋0⦌)) (𝟙 Y)
  change ((α.app (op X)).app (op ⦋0⦌)) (f ≫ 𝟙 Y) =
    F.map f.op (((α.app (op Y)).app (op ⦋0⦌)) (𝟙 Y)) at hval
  change ((α.app (op X)).app (op ⦋0⦌)) (𝟙 X ≫ f) = _
  rw [Category.id_comp, ← Category.comp_id f]; exact hval

private lemma bijective_precomp_cechAugmentationPresheaf_of_isSheaf
    (F : (SmoothOver S)ᵒᵖ ⥤ Type u) (hSheaf : Presieve.IsSheaf (smoothNisnevichTopology S) F)
    {U X : SmoothOver S} (p : U ⟶ X) (hp : IsNisnevichCovering (fun _ : PUnit.{1} ↦ p)) :
    have : Smooth ((forget S).map p).left :=
      smooth_of_etale_forgetToScheme p ((isNisnevichCovering_iff.mp hp).etale PUnit.unit)
    Function.Bijective
      (fun (α : (yonedaSimplicial S).obj X ⟶ (constSimplicial S).obj F) ↦
        cechAugmentationPresheaf p ≫ α) := by
  have hp_sm : Smooth ((forget S).map p).left :=
    smooth_of_etale_forgetToScheme p ((isNisnevichCovering_iff.mp hp).etale PUnit.unit)
  have hwp : ∀ m, HasWidePullback.{0} (Arrow.mk p).right
      (fun _ : Fin (m + 1) ↦ (Arrow.mk p).left) (fun _ ↦ (Arrow.mk p).hom) :=
    hasWidePullback_of_smooth p
  rw [smoothNisnevichTopology_def,
    Precoverage.isSheaf_toGrothendieck_iff_of_isStableUnderBaseChange] at hSheaf
  have hsh := hSheaf (Presieve.ofArrows (fun _ : PUnit.{1} ↦ U) (fun _ ↦ p))
    (ofArrows_mem_smoothNisnevichPrecoverage_iff.mpr hp)
  rw [Presieve.isSheafFor_arrows_iff] at hsh
  let π {m : ℕ} (i : Fin (m + 1)) : (cechNerve p).obj (op ⦋m⦌) ⟶ (Arrow.mk p).left :=
    WidePullback.π (fun _ : Fin (m + 1) ↦ (Arrow.mk p).hom) i
  let baseM (m : ℕ) : (cechNerve p).obj (op ⦋m⦌) ⟶ (Arrow.mk p).right :=
    WidePullback.base (fun _ : Fin (m + 1) ↦ (Arrow.mk p).hom)
  let lift0 : (Arrow.mk p).left ⟶ (cechNerve p).obj (op ⦋0⦌) :=
    WidePullback.lift (Arrow.mk p).hom (fun _ ↦ 𝟙 _) (fun _ ↦ Category.id_comp _)
  have hlift0_base : lift0 ≫ baseM 0 = p := WidePullback.lift_base _ _ _ _
  have hlift0_pi : ∀ i : Fin 1, lift0 ≫ π i = 𝟙 _ := fun i ↦ WidePullback.lift_π _ _ _ _ i
  have hmap_const : ∀ (m : ℕ) (δ : ⦋0⦌ ⟶ ⦋m⦌),
      (cechNerve p).map δ.op = π (δ.toOrderHom 0) ≫ lift0 := fun m δ ↦ by
    apply WidePullback.hom_ext
    · intro i; obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      change ((cechNerve p).map δ.op) ≫ π 0 = (π (δ.toOrderHom 0) ≫ lift0) ≫ π 0
      rw [Category.assoc, hlift0_pi 0, Category.comp_id]; exact WidePullback.lift_π _ _ _ _ 0
    · change ((cechNerve p).map δ.op) ≫ baseM 0 = (π (δ.toOrderHom 0) ≫ lift0) ≫ baseM 0
      rw [Category.assoc, hlift0_base]
      exact (WidePullback.lift_base _ _ _ _).trans
        (WidePullback.π_arrow (fun _ : Fin (m + 1) ↦ (Arrow.mk p).hom) (δ.toOrderHom 0)).symm
  have hβs : ∀ (β : cechNervePresheaf p ⟶ (constSimplicial S).obj F) (V : SmoothOver S)
      {m n : ℕ} (δ : ⦋n⦌ ⟶ ⦋m⦌) (f : V ⟶ (cechNerve p).obj (op ⦋m⦌)),
      ((β.app (op V)).app (op ⦋n⦌)) (f ≫ (cechNerve p).map δ.op) =
        ((β.app (op V)).app (op ⦋m⦌)) f :=
    fun β V _ _ δ f ↦ ConcreteCategory.congr_hom ((β.app (op V)).naturality δ.op) f
  have hβn : ∀ (β : cechNervePresheaf p ⟶ (constSimplicial S).obj F) {V W : SmoothOver S}
      (g : V ⟶ W) (n : SimplexCategoryᵒᵖ) (f : W ⟶ (cechNerve p).obj n),
      ((β.app (op V)).app n) (g ≫ f) = F.map g.op (((β.app (op W)).app n) f) :=
    fun β _ _ g n f ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (β.naturality g.op) n) f
  refine ⟨fun α₁ α₂ hα ↦ ?_, fun β ↦ ?_⟩
  · apply (yonedaSimplicialHomEquiv F X).injective
    have heval : ∀ α : (yonedaSimplicial S).obj X ⟶ (constSimplicial S).obj F,
        (((cechAugmentationPresheaf p ≫ α).app (op U)).app (op ⦋0⦌)) lift0 =
          F.map p.op (yonedaSimplicialHomEquiv F X α) := fun α ↦ by
      conv_lhs => rw [← (yonedaSimplicialHomEquiv F X).left_inv α]
      change F.map (lift0 ≫ baseM 0).op (yonedaSimplicialHomEquiv F X α) = _
      rw [hlift0_base]
    have hp_eq : F.map p.op (yonedaSimplicialHomEquiv F X α₁) =
        F.map p.op (yonedaSimplicialHomEquiv F X α₂) := by
      rw [← heval α₁, ← heval α₂]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (NatTrans.congr_app hα (op U)) (op ⦋0⦌)) lift0
    obtain ⟨_, _, huniq⟩ := hsh (fun _ ↦ F.map p.op (yonedaSimplicialHomEquiv F X α₁))
      (fun _ _ _ g₁ g₂ hg ↦ by
        rw [← types_comp_apply (F.map p.op) (F.map g₁.op), ← F.map_comp, ← op_comp, hg,
          op_comp, F.map_comp, types_comp_apply])
    exact (huniq _ (fun _ ↦ rfl)).trans (huniq _ (fun _ ↦ hp_eq.symm)).symm
  · let b0 : F.obj (op U) := ((β.app (op U)).app (op ⦋0⦌)) lift0
    have hcompat : ∀ (_ _ : PUnit.{1}) (V : SmoothOver S) (g₁ g₂ : V ⟶ U),
        g₁ ≫ p = g₂ ≫ p → F.map g₁.op b0 = F.map g₂.op b0 := fun _ _ V g₁ g₂ hg ↦ by
      let g12 : V ⟶ (cechNerve p).obj (op ⦋1⦌) :=
        WidePullback.lift (g₁ ≫ p) ![g₁, g₂] (fun i ↦ by fin_cases i <;> [rfl; exact hg.symm])
      have hc1 : g12 ≫ (cechNerve p).map (SimplexCategory.δ (1 : Fin 2)).op = g₁ ≫ lift0 := by
        rw [hmap_const 1 (SimplexCategory.δ (1 : Fin 2)), ← Category.assoc]
        exact congrArg (· ≫ lift0) (WidePullback.lift_π _ _ _ _ 0)
      have hc0 : g12 ≫ (cechNerve p).map (SimplexCategory.δ (0 : Fin 2)).op = g₂ ≫ lift0 := by
        rw [hmap_const 1 (SimplexCategory.δ (0 : Fin 2)), ← Category.assoc]
        exact congrArg (· ≫ lift0) (WidePullback.lift_π _ _ _ _ 1)
      rw [← hβn β g₁ (op ⦋0⦌) lift0, ← hβn β g₂ (op ⦋0⦌) lift0, ← hc1, ← hc0,
        hβs β V (SimplexCategory.δ (1 : Fin 2)) g12, hβs β V (SimplexCategory.δ (0 : Fin 2)) g12]
    obtain ⟨s, hs, _⟩ := hsh (fun _ ↦ b0) hcompat
    refine ⟨(yonedaSimplicialHomEquiv F X).symm s, ?_⟩
    ext ⟨V⟩ ⟨⟨m⟩⟩ (f : V ⟶ (cechNerve p).obj (op ⦋m⦌))
    have hβf : ((β.app (op V)).app (op ⦋m⦌)) f = F.map (f ≫ π 0).op b0 := by
      rw [← hβs β V (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0) f,
        hmap_const m (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0), ← Category.assoc]
      exact hβn β (f ≫ π 0) (op ⦋0⦌) lift0
    have hbase : baseM m = π 0 ≫ p :=
      (WidePullback.π_arrow (fun _ : Fin (m + 1) ↦ (Arrow.mk p).hom) 0).symm
    change F.map (f ≫ baseM m).op s = ((β.app (op V)).app (op ⦋m⦌)) f
    rw [hβf, hbase, ← Category.assoc, op_comp, F.map_comp, types_comp_apply, hs PUnit.unit]

private def constSimplicialTestFunctor (F : (SmoothOver S)ᵒᵖ ⥤ Type u) :
    SimplicialPresheaf S ⥤ (Type (u + 1))ᵒᵖ where
  obj 𝒢 := op (𝒢 ⟶ (constSimplicial S).obj F)
  map f := (TypeCat.ofHom (fun α ↦ f ≫ α)).op
  map_id _ := by ext α; simp
  map_comp _ _ := by ext α; simp

private lemma isIso_constSimplicialTestFunctor_map_iff (F : (SmoothOver S)ᵒᵖ ⥤ Type u)
    {𝒢 ℋ : SimplicialPresheaf S} (f : 𝒢 ⟶ ℋ) :
    IsIso ((constSimplicialTestFunctor F).map f) ↔
      Function.Bijective (fun (α : ℋ ⟶ (constSimplicial S).obj F) ↦ f ≫ α) := by
  dsimp only [constSimplicialTestFunctor]
  rw [isIso_op_iff, ConcreteCategory.isIso_iff_bijective]; rfl

private lemma a1WeakEquiv_isInvertedBy_constSimplicialTestFunctor
    (F : (SmoothOver S)ᵒᵖ ⥤ Type u) (hSheaf : Presieve.IsSheaf (smoothNisnevichTopology S) F)
    (hA1 : ∀ X : SmoothOver S,
      Function.Bijective (F.map (Limits.prod.fst : X ⨯ affineLine S ⟶ X).op)) :
    (a1WeakEquiv S).IsInvertedBy (constSimplicialTestFunctor F) := by
  let L := constSimplicialTestFunctor F
  let W : MorphismProperty (SimplicialPresheaf S) := fun _ _ f ↦ IsIso (L.map f)
  have h23 : W.HasTwoOutOfThreeProperty :=
    have : W.IsStableUnderComposition :=
      ⟨fun _ _ hf hg ↦ by dsimp [W] at *; rw [L.map_comp]; infer_instance⟩
    have : W.HasOfPostcompProperty W := ⟨fun f g hf hfg ↦ by
      dsimp [W] at *; rw [L.map_comp] at hfg
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ (L.map f) (L.map g) hf hfg⟩
    have : W.HasOfPrecompProperty W := ⟨fun f g hg hfg ↦ by
      dsimp [W] at *; rw [L.map_comp] at hfg
      exact @IsIso.of_isIso_comp_left _ _ _ _ _ (L.map f) (L.map g) hg hfg⟩
    ⟨⟩
  intro _ _ _ hf
  refine hf W (fun _ _ _ ⟨g', ⟨h1⟩, ⟨h2⟩⟩ ↦ ?_) h23
    (fun _ _ _ ⟨_, _, p, hp, eA, eB, hg⟩ ↦ ?_) (fun X ↦ ?_)
  · rw [show W _ ↔ IsIso (L.map _) from Iff.rfl, isIso_constSimplicialTestFunctor_map_iff]
    refine ⟨fun α₁ α₂ h ↦ ?_, fun β ↦ ⟨g' ≫ β, ?_⟩⟩
    · dsimp only at h
      rw [← simHomotopy_id_comp_constSimplicial_eq h2 F α₁,
        ← simHomotopy_id_comp_constSimplicial_eq h2 F α₂, Category.assoc, Category.assoc, h]
    · dsimp only; rw [← Category.assoc, simHomotopy_id_comp_constSimplicial_eq h1 F β]
  · have : Smooth ((forget S).map p).left :=
      smooth_of_etale_forgetToScheme p ((isNisnevichCovering_iff.mp hp).etale PUnit.unit)
    have : IsIso (L.map (cechAugmentationPresheaf p)) :=
      (isIso_constSimplicialTestFunctor_map_iff F _).mpr
        (bijective_precomp_cechAugmentationPresheaf_of_isSheaf F hSheaf p hp)
    change IsIso (L.map _)
    rw [hg, L.map_comp, L.map_comp]; infer_instance
  · rw [show W _ ↔ IsIso (L.map _) from Iff.rfl, isIso_constSimplicialTestFunctor_map_iff]
    have hcomm : (fun α ↦ (yonedaSimplicial S).map (Limits.prod.fst : X ⨯ affineLine S ⟶ X) ≫ α) =
        (yonedaSimplicialHomEquiv F (X ⨯ affineLine S)).symm ∘
          (F.map (Limits.prod.fst : X ⨯ affineLine S ⟶ X).op) ∘ yonedaSimplicialHomEquiv F X := by
      funext α; apply (yonedaSimplicialHomEquiv F (X ⨯ affineLine S)).injective
      simp [yonedaSimplicialHomEquiv_precomp]
    rw [hcomm]; exact (yonedaSimplicialHomEquiv F (X ⨯ affineLine S)).symm.bijective.comp
      ((hA1 X).comp (yonedaSimplicialHomEquiv F X).bijective)

/-- **$\mathbb{A}^1$-Invariant Nisnevich Sheaf Test Theorem.** For any $\mathbb{A}^1$-invariant
Nisnevich sheaf `F` and any $\mathbb{A}^1$-contractible `X : SmoothOver S`, restriction along
`toBase X` is a bijection `F(base S) ≃ F(X)`. -/
theorem IsA1Contractible.bijective_of_isSheaf_of_isA1Invariant
    {X : SmoothOver S} (hX : IsA1Contractible X) (F : (SmoothOver S)ᵒᵖ ⥤ Type u)
    (hSheaf : Presieve.IsSheaf (smoothNisnevichTopology S) F)
    (hA1 : ∀ Y : SmoothOver S,
      Function.Bijective (F.map (Limits.prod.fst : Y ⨯ affineLine S ⟶ Y).op)) :
    Function.Bijective (F.map (toBase X).op) := by
  have hinv := a1WeakEquiv_isInvertedBy_constSimplicialTestFunctor F hSheaf hA1
  let L := constSimplicialTestFunctor F
  let Φ := Localization.lift L hinv (a1WeakEquiv S).Q
  let e : (a1WeakEquiv S).Q ⋙ Φ ≅ L := Localization.fac L hinv (a1WeakEquiv S).Q
  have : IsIso ((a1WeakEquiv S).Q.map ((yonedaSimplicial S).map (toBase X))) := hX
  have hL : IsIso (L.map ((yonedaSimplicial S).map (toBase X))) := by
    have hfac : L.map ((yonedaSimplicial S).map (toBase X)) =
        e.inv.app _ ≫ Φ.map ((a1WeakEquiv S).Q.map ((yonedaSimplicial S).map (toBase X))) ≫
          e.hom.app _ := by
      change _ = e.inv.app _ ≫ ((a1WeakEquiv S).Q ⋙ Φ).map _ ≫ e.hom.app _
      rw [e.hom.naturality, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    rw [hfac]; infer_instance
  have hbij := (isIso_constSimplicialTestFunctor_map_iff F _).mp hL
  have hcomm : (F.map (toBase X).op : F.obj (op (base S)) → F.obj (op X)) =
      yonedaSimplicialHomEquiv F X ∘ (fun α ↦ (yonedaSimplicial S).map (toBase X) ≫ α) ∘
        (yonedaSimplicialHomEquiv F (base S)).symm := by
    funext s; simp [yonedaSimplicialHomEquiv_precomp]
  rw [hcomm]; exact (yonedaSimplicialHomEquiv F X).bijective.comp
    (hbij.comp (yonedaSimplicialHomEquiv F (base S)).symm.bijective)

/-- For any birational presheaf `F` on `SmoothOver (Spec (.of k))` and any
$\mathbb{A}^1$-contractible `X`, restriction along `toBase X` is bijective. -/
theorem IsA1Contractible.bijective_of_isBirationalPresheaf {k : Type u} [Field k]
    {X : SmoothOver (Spec (.of k))} (hX : IsA1Contractible X)
    (F : (SmoothOver (Spec (.of k)))ᵒᵖ ⥤ Type u) (hF : IsBirationalPresheaf F) :
    Function.Bijective (F.map (toBase X).op) :=
  hX.bijective_of_isSheaf_of_isA1Invariant F (isSheaf_of_isBirationalPresheaf F hF)
    (fun Y ↦ hF.isA1Invariant Y)

private lemma isNoetherian_forgetToScheme {k : Type u} [Field k]
    (X : SmoothOver (Spec (.of k))) : IsNoetherian (((forget (Spec (.of k))).obj X).left) :=
  have := instLocallyOfFiniteTypeHom (Spec (.of k)) X; have := instQuasiCompactHom (Spec (.of k)) X
  isNoetherian_of_finiteType ((forget (Spec (.of k))).obj X).hom

private lemma isReduced_forgetToScheme {k : Type u} [Field k]
    (X : SmoothOver (Spec (.of k))) : IsReduced (((forget (Spec (.of k))).obj X).left) :=
  have := instSmoothHom (Spec (.of k)) X
  have : IsNormalScheme (((forget (Spec (.of k))).obj X).left) :=
    (IsRegular.of_smooth ((forget (Spec (.of k))).obj X).hom).isNormal
  IsNormalScheme.isReduced _

private def prodAffineLineIsoAffineSpace (S : Scheme.{u}) (X : SmoothOver S) :
    ((forget S).obj (X ⨯ affineLine S)).left ≅ 𝔸(PUnit.{u + 1}; ((forget S).obj X).left) :=
  let _ := createsBinaryProduct X (affineLine S)
  let c : BinaryFan ((forget S).obj X) ((forget S).obj (affineLine S)) :=
    BinaryFan.mk ((forget S).map (Limits.prod.fst : X ⨯ affineLine S ⟶ X))
      ((forget S).map (Limits.prod.snd : X ⨯ affineLine S ⟶ affineLine S))
  have hlim' : IsLimit ((Cone.postcompose
      (diagramIsoPair (pair X (affineLine S) ⋙ forget S)).hom).obj
      ((forget S).mapCone (BinaryFan.mk (Limits.prod.fst : X ⨯ affineLine S ⟶ X)
        Limits.prod.snd))) :=
    (IsLimit.postcomposeHomEquiv (diagramIsoPair (pair X (affineLine S) ⋙ forget S)) _).symm
      (isLimitOfPreserves (forget S) (prodIsProd X (affineLine S)))
  (Over.isPullback_of_binaryFan_isLimit c (IsLimit.ofIsoLimit hlim'
    (Cone.ext (Iso.refl _) (by rintro ⟨_ | _⟩ <;> simp [c])))).isoIsPullback _ _
    (AffineSpace.isPullback_map (n := PUnit.{u + 1}) ((forget S).obj X).hom).flip

private lemma prodAffineLineIsoAffineSpace_hom_over (S : Scheme.{u}) (X : SmoothOver S) :
    (prodAffineLineIsoAffineSpace S X).hom ≫
        (𝔸(PUnit.{u + 1}; ((forget S).obj X).left) ↘ ((forget S).obj X).left) =
      ((forget S).map (Limits.prod.fst : X ⨯ affineLine S ⟶ X)).left :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

private lemma isUnit_gmCoord (S : Scheme.{u}) :
    IsUnit ((((forget S).map (multiplicativeGroupι S)).left).appTop (affineLineCoord S)) := by
  let A := 𝔸(PUnit.{u + 1}; S); let t : Γ(A, ⊤) := AffineSpace.coord S PUnit.unit
  let U : A.Opens := A.basicOpen t; have hle : U.ι ''ᵁ ⊤ ≤ U := U.ι_image_top.le
  change IsUnit (A.presheaf.map (homOfLE (x := U.ι ''ᵁ ⊤) (y := ⊤) le_top).op t)
  rw [show (homOfLE (x := U.ι ''ᵁ ⊤) (y := ⊤) le_top).op =
      (homOfLE (x := U) (y := ⊤) le_top).op ≫ (homOfLE hle).op from rfl,
    A.presheaf.map_comp, CommRingCat.comp_apply]
  exact (RingedSpace.isUnit_res_basicOpen A.toRingedSpace t).map
    (A.presheaf.map (homOfLE hle).op).hom

private def homGmOfUnit (S : Scheme.{u}) (X : SmoothOver S)
    (u : Γ(((forget S).obj X).left, ⊤)ˣ) : X ⟶ multiplicativeGroup S := by
  let A := 𝔸(PUnit.{u + 1}; S); let U : A.Opens := A.basicOpen (AffineSpace.coord S PUnit.unit)
  let g : ((forget S).obj X).left ⟶ A :=
    AffineSpace.homOfVector ((forget S).obj X).hom (fun _ ↦ (u : Γ(((forget S).obj X).left, ⊤)))
  have hg_range : Set.range g ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩
    change x ∈ g ⁻¹ᵁ U; rw [Scheme.preimage_basicOpen_top]
    rw [AffineSpace.homOfVector_appTop_coord, Scheme.basicOpen_of_isUnit _ u.isUnit]; trivial
  let g' : ((forget S).obj X).left ⟶ U.toScheme := IsOpenImmersion.lift U.ι g hg_range
  exact homMk g' (by
    change g' ≫ (U.ι ≫ (A ↘ S)) = ((forget S).obj X).hom
    rw [← Category.assoc, IsOpenImmersion.lift_fac]; exact AffineSpace.homOfVector_over _ _)

private lemma homGmOfUnit_comp_ι (S : Scheme.{u}) (X : SmoothOver S)
    (u : Γ(((forget S).obj X).left, ⊤)ˣ) :
    ((forget S).map (homGmOfUnit S X u)).left ≫ ((forget S).map (multiplicativeGroupι S)).left =
      AffineSpace.homOfVector ((forget S).obj X).hom
        (fun _ ↦ (u : Γ(((forget S).obj X).left, ⊤))) :=
  IsOpenImmersion.lift_fac
    ((𝔸(PUnit.{u + 1}; S)).basicOpen (AffineSpace.coord S PUnit.unit)).ι _ _

private def homMultiplicativeGroupEquivUnits (S : Scheme.{u}) (X : SmoothOver S) :
    (X ⟶ multiplicativeGroup S) ≃ Γ(((forget S).obj X).left, ⊤)ˣ where
  toFun f := ((isUnit_gmCoord S).map (((forget S).map f).left).appTop.hom).unit
  invFun u := homGmOfUnit S X u
  left_inv f := by
    let ι₀ := ((forget S).map (multiplicativeGroupι S)).left
    have : IsOpenImmersion ι₀ :=
      (inferInstance : IsOpenImmersion
        ((𝔸(PUnit.{u + 1}; S)).basicOpen (AffineSpace.coord S PUnit.unit)).ι)
    apply (forget S).map_injective; apply Over.OverMorphism.ext; apply (cancel_mono ι₀).mp
    change ((forget S).map (homGmOfUnit S X _)).left ≫ ι₀ = (((forget S).map f).left) ≫ ι₀
    rw [homGmOfUnit_comp_ι]
    refine AffineSpace.hom_ext ((AffineSpace.homOfVector_over _ _).trans
      (Over.w ((forget S).map (f ≫ multiplicativeGroupι S))).symm) fun ⟨⟩ ↦ ?_
    rw [AffineSpace.homOfVector_appTop_coord]
    change (((forget S).map f).left).appTop (ι₀.appTop (affineLineCoord S)) = _
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]; rfl
  right_inv u := Units.ext (by
    change (((forget S).map (homGmOfUnit S X u)).left).appTop
      ((((forget S).map (multiplicativeGroupι S)).left).appTop (affineLineCoord S)) = u.1
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, homGmOfUnit_comp_ι]
    exact AffineSpace.homOfVector_appTop_coord _ _ PUnit.unit)

private lemma homMultiplicativeGroupEquivUnits_naturality {S : Scheme.{u}}
    {X Y : SmoothOver S} (f : X ⟶ Y) (g : Y ⟶ multiplicativeGroup S) :
    homMultiplicativeGroupEquivUnits S X (f ≫ g) =
      Units.map (((forget S).map f).left).appTop.hom.toMonoidHom
        (homMultiplicativeGroupEquivUnits S Y g) :=
  Units.ext (map_appTop_comp f g _)

/-- **standard Lean axioms Unit Rigidity for $\mathbb{A}^1$-Contractible Smooth Varieties.** -/
theorem IsA1Contractible.bijective_units_toBase {k : Type u} [Field k]
    {X : SmoothOver (Spec (.of k))} (hX : IsA1Contractible X) :
    Function.Bijective
      (Units.map (((forget (Spec (.of k))).map (toBase X)).left).appTop.hom.toMonoidHom) := by
  let S := Spec (.of k); let F := yoneda.obj (multiplicativeGroup S)
  have hSheaf : Presieve.IsSheaf (smoothNisnevichTopology S) F :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable F
  have hA1 : ∀ Y : SmoothOver S,
      Function.Bijective (F.map (Limits.prod.fst : Y ⨯ affineLine S ⟶ Y).op) := fun Y ↦ by
    have : IsReduced (((forget S).obj Y).left) := isReduced_forgetToScheme Y
    let eY := prodAffineLineIsoAffineSpace S Y
    have hbij_e : Function.Bijective (Units.map eY.hom.appTop.hom.toMonoidHom) := by
      refine ⟨fun u₁ u₂ h ↦ Units.ext ?_, fun v ↦ ⟨Units.map eY.inv.appTop.hom.toMonoidHom v,
        Units.ext ?_⟩⟩
      · have h1 := congrArg (fun u ↦ eY.inv.appTop u.1) h
        change eY.inv.appTop (eY.hom.appTop u₁.1) = eY.inv.appTop (eY.hom.appTop u₂.1) at h1
        rwa [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← CommRingCat.comp_apply,
          ← Scheme.Hom.comp_appTop, eY.inv_hom_id, Scheme.Hom.id_appTop,
          CommRingCat.id_apply, CommRingCat.id_apply] at h1
      · change eY.hom.appTop (eY.inv.appTop v.1) = v.1
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, eY.hom_inv_id,
          Scheme.Hom.id_appTop, CommRingCat.id_apply]
    let fstMap := Units.map
      (((forget S).map (Limits.prod.fst : Y ⨯ affineLine S ⟶ Y)).left).appTop.hom.toMonoidHom
    have hcomp_units : (fstMap : Γ(((forget S).obj Y).left, ⊤)ˣ →
          Γ(((forget S).obj (Y ⨯ affineLine S)).left, ⊤)ˣ) =
        Units.map eY.hom.appTop.hom.toMonoidHom ∘
          Units.map (𝔸(PUnit.{u + 1}; ((forget S).obj Y).left) ↘ _).appTop.hom.toMonoidHom := by
      funext u; apply Units.ext
      change (((forget S).map (Limits.prod.fst : Y ⨯ affineLine S ⟶ Y)).left).appTop u.1 =
        eY.hom.appTop ((𝔸(PUnit.{u + 1}; ((forget S).obj Y).left) ↘ _).appTop u.1)
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        prodAffineLineIsoAffineSpace_hom_over]
    have hbij_fst : Function.Bijective fstMap :=
      hcomp_units ▸ hbij_e.comp (AffineSpace.bijective_unitsMap_over_appTop PUnit.{u + 1} _)
    have hcomm : (F.map (Limits.prod.fst : Y ⨯ affineLine S ⟶ Y).op :
        (Y ⟶ multiplicativeGroup S) → (Y ⨯ affineLine S ⟶ multiplicativeGroup S)) =
        (homMultiplicativeGroupEquivUnits S (Y ⨯ affineLine S)).symm ∘ fstMap ∘
          homMultiplicativeGroupEquivUnits S Y := by
      funext g; apply (homMultiplicativeGroupEquivUnits S (Y ⨯ affineLine S)).injective
      change homMultiplicativeGroupEquivUnits S (Y ⨯ affineLine S) (Limits.prod.fst ≫ g) = _
      rw [homMultiplicativeGroupEquivUnits_naturality]; exact (Equiv.apply_symm_apply _ _).symm
    rw [hcomm]; exact (homMultiplicativeGroupEquivUnits S (Y ⨯ affineLine S)).symm.bijective.comp
      (hbij_fst.comp (homMultiplicativeGroupEquivUnits S Y).bijective)
  have hbij := hX.bijective_of_isSheaf_of_isA1Invariant F hSheaf hA1
  have hcomm : (Units.map (((forget S).map (toBase X)).left).appTop.hom.toMonoidHom :
      Γ(((forget S).obj (base S)).left, ⊤)ˣ → Γ(((forget S).obj X).left, ⊤)ˣ) =
      homMultiplicativeGroupEquivUnits S X ∘ F.map (toBase X).op ∘
        (homMultiplicativeGroupEquivUnits S (base S)).symm := by
    funext u
    change Units.map (((forget S).map (toBase X)).left).appTop.hom.toMonoidHom u =
      homMultiplicativeGroupEquivUnits S X
        (toBase X ≫ (homMultiplicativeGroupEquivUnits S (base S)).symm u)
    rw [homMultiplicativeGroupEquivUnits_naturality, Equiv.apply_symm_apply]
  rw [hcomm]; exact (homMultiplicativeGroupEquivUnits S X).bijective.comp
    (hbij.comp (homMultiplicativeGroupEquivUnits S (base S)).symm.bijective)

/-- **Separating Negative Witness over $\mathbb{Q}$.** $\mathbb{G}_{m,\mathbb{Q}}$ is NOT
$\mathbb{A}^1$-contractible. -/
theorem not_isA1Contractible_multiplicativeGroup_rat :
    ¬ IsA1Contractible (multiplicativeGroup (Spec (.of ℚ))) := by
  intro hGm
  let S := Spec (.of ℚ); let Gm := multiplicativeGroup S
  let tGm : Γ(((forget S).obj Gm).left, ⊤) :=
    (((forget S).map (multiplicativeGroupι S)).left).appTop (affineLineCoord S)
  obtain ⟨c, hc⟩ := hGm.bijective_units_toBase.2 (homMultiplicativeGroupEquivUnits S Gm (𝟙 Gm))
  have hval : (((forget S).map (toBase Gm)).left).appTop c.1 = tGm := by
    have h1 := congrArg Units.val hc
    change (((forget S).map (toBase Gm)).left).appTop c.1 =
      (((forget S).map (𝟙 Gm)).left).appTop tGm at h1
    rwa [map_appTop_id] at h1
  let u2 : Γ(((forget S).obj (base S)).left, ⊤)ˣ :=
    Units.map (Scheme.ΓSpecIso (.of ℚ)).inv.hom.toMonoidHom (Units.mk0 (2 : ℚ) (by norm_num))
  let pt1 : base S ⟶ Gm := (homMultiplicativeGroupEquivUnits S (base S)).symm 1
  let pt2 : base S ⟶ Gm := (homMultiplicativeGroupEquivUnits S (base S)).symm u2
  have hpt1_t : (((forget S).map pt1).left).appTop tGm = 1 :=
    congrArg Units.val ((homMultiplicativeGroupEquivUnits S (base S)).apply_symm_apply 1)
  have hpt2_t : (((forget S).map pt2).left).appTop tGm = (Scheme.ΓSpecIso (.of ℚ)).inv 2 :=
    congrArg Units.val ((homMultiplicativeGroupEquivUnits S (base S)).apply_symm_apply u2)
  have hpt_c : ∀ pt : base S ⟶ Gm,
      (((forget S).map pt).left).appTop ((((forget S).map (toBase Gm)).left).appTop c.1) = c.1 :=
    fun pt ↦ by rw [← map_appTop_comp, comp_toBase, toBase_base, map_appTop_id]
  have h12 : (1 : Γ(S, ⊤)) = (Scheme.ΓSpecIso (.of ℚ)).inv 2 := by
    change (1 : Γ(((forget S).obj (base S)).left, ⊤)) = (Scheme.ΓSpecIso (.of ℚ)).inv 2
    rw [← hpt1_t, ← hval, hpt_c pt1, ← hpt_c pt2, hval, hpt2_t]
  have hQ : (1 : ℚ) = 2 := by
    have h := congrArg (Scheme.ΓSpecIso (.of ℚ)).hom.hom h12
    rw [map_one] at h; exact h.trans (by simp)
  norm_num at hQ

end SheafObstructions

/-! ### 3. Affine-Line Domination, $\mathbb{A}^1$-Uniruledness, and $\mathbb{A}^1$-Ruledness -/

section Ruledness

private def affineLinePoint (k : Type u) [Field k] (c : k) :
    base (Spec (.of k)) ⟶ affineLine (Spec (.of k)) :=
  affineLineHom ((Scheme.ΓSpecIso (.of k)).inv c)

private lemma affineLinePoint_injective (k : Type u) [Field k] :
    Function.Injective (affineLinePoint k) := fun c₁ c₂ h ↦ by
  have h1 : (Scheme.ΓSpecIso (.of k)).inv c₁ = (Scheme.ΓSpecIso (.of k)).inv c₂ := by
    have h0 := congrArg (fun f : base (Spec (.of k)) ⟶ affineLine (Spec (.of k)) ↦
      (((forget (Spec (.of k))).map f).left).appTop (affineLineCoord (Spec (.of k)))) h
    exact (affineLineHom_appTop _).symm.trans (h0.trans (affineLineHom_appTop _))
  have h2 := congrArg (Scheme.ΓSpecIso (.of k)).hom h1
  rwa [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, (Scheme.ΓSpecIso (.of k)).inv_hom_id,
    CommRingCat.id_apply, CommRingCat.id_apply] at h2

/-- A morphism `f : affineLine (Spec (.of k)) ⟶ X` is *non-constant* if it does not factor
through `toBase`. -/
def IsNonConstantAffineLine {k : Type u} [Field k] {X : SmoothOver (Spec (.of k))}
    (f : affineLine (Spec (.of k)) ⟶ X) : Prop :=
  ¬ ∃ x : base (Spec (.of k)) ⟶ X, toBase (affineLine (Spec (.of k))) ≫ x = f

@[grind =] theorem isNonConstantAffineLine_iff {k : Type u} [Field k]
    {X : SmoothOver (Spec (.of k))} (f : affineLine (Spec (.of k)) ⟶ X) :
    IsNonConstantAffineLine f ↔
      ¬ ∃ x : base (Spec (.of k)) ⟶ X, toBase (affineLine (Spec (.of k))) ≫ x = f := Iff.rfl

/-- `X` is *dominated by affine lines* if every `k`-point of some dense open `U ⟶ X` lies on a
non-constant morphism `affineLine (Spec (.of k)) ⟶ X`. -/
def IsDominatedByAffineLine {k : Type u} [Field k] (X : SmoothOver (Spec (.of k))) : Prop :=
  ∃ (U : SmoothOver (Spec (.of k))) (j : U ⟶ X), IsDenseOpenImmersion j ∧
    ∀ p : base (Spec (.of k)) ⟶ U,
      ∃ (f : affineLine (Spec (.of k)) ⟶ X) (t : base (Spec (.of k)) ⟶ affineLine (Spec (.of k))),
        IsNonConstantAffineLine f ∧ t ≫ f = p ≫ j

@[grind =] theorem isDominatedByAffineLine_iff {k : Type u} [Field k]
    (X : SmoothOver (Spec (.of k))) :
    IsDominatedByAffineLine X ↔
      ∃ (U : SmoothOver (Spec (.of k))) (j : U ⟶ X), IsDenseOpenImmersion j ∧
        ∀ p : base (Spec (.of k)) ⟶ U,
          ∃ (f : affineLine (Spec (.of k)) ⟶ X)
            (t : base (Spec (.of k)) ⟶ affineLine (Spec (.of k))),
            IsNonConstantAffineLine f ∧ t ≫ f = p ≫ j := Iff.rfl

theorem IsDominatedByAffineLine.of_iso {k : Type u} [Field k] {X Y : SmoothOver (Spec (.of k))}
    (e : X ≅ Y) (hX : IsDominatedByAffineLine X) : IsDominatedByAffineLine Y := by
  obtain ⟨U, j, hj, hdom⟩ := hX
  refine ⟨U, j ≫ e.hom, isDenseOpenImmersion_comp hj (isDenseOpenImmersion_of_isIso e.hom),
    fun p ↦ ?_⟩
  obtain ⟨f, t, hf, htf⟩ := hdom p
  exact ⟨f ≫ e.hom, t, fun ⟨y, hy⟩ ↦ hf ⟨y ≫ e.inv, by
      rw [← Category.assoc, hy, Category.assoc, e.hom_inv_id, Category.comp_id]⟩,
    by rw [← Category.assoc, htf, Category.assoc]⟩

/-- A morphism `H : W ⟶ X` in `SmoothOver S` is *dominant* if its scheme map has dense range. -/
def IsDominant {S : Scheme.{u}} {W X : SmoothOver S} (H : W ⟶ X) : Prop :=
  Dense (Set.range ((forgetToScheme S).map H))

@[grind =] theorem isDominant_iff {S : Scheme.{u}} {W X : SmoothOver S} (H : W ⟶ X) :
    IsDominant H ↔ Dense (Set.range ((forgetToScheme S).map H)) := Iff.rfl

/-- A morphism `H : W ⟶ X` in `SmoothOver S` is *generically finite* if all scheme-theoretic
fibers of `H` over some dense open subscheme `j : U ⟶ X` are finite. -/
def IsGenericallyFinite {S : Scheme.{u}} {W X : SmoothOver S} (H : W ⟶ X) : Prop :=
  ∃ (U : SmoothOver S) (j : U ⟶ X), IsDenseOpenImmersion j ∧
    ∀ u : (forgetToScheme S).obj U,
      (((forgetToScheme S).map H) ⁻¹' {((forgetToScheme S).map j) u}).Finite

@[grind =] theorem isGenericallyFinite_iff {S : Scheme.{u}} {W X : SmoothOver S} (H : W ⟶ X) :
    IsGenericallyFinite H ↔
      ∃ (U : SmoothOver S) (j : U ⟶ X), IsDenseOpenImmersion j ∧
        ∀ u : (forgetToScheme S).obj U,
          (((forgetToScheme S).map H) ⁻¹' {((forgetToScheme S).map j) u}).Finite := Iff.rfl

/-- `X` is $\mathbb{A}^1$-*uniruled* if there exist a smooth `k`-scheme `Y` and a dominant,
generically finite morphism `H : affineLine (Spec (.of k)) ⨯ Y ⟶ X`. -/
def IsA1Uniruled {k : Type u} [Field k] (X : SmoothOver (Spec (.of k))) : Prop :=
  ∃ (Y : SmoothOver (Spec (.of k))) (H : affineLine (Spec (.of k)) ⨯ Y ⟶ X),
    IsDominant H ∧ IsGenericallyFinite H

@[grind =] theorem isA1Uniruled_iff {k : Type u} [Field k] (X : SmoothOver (Spec (.of k))) :
    IsA1Uniruled X ↔
      ∃ (Y : SmoothOver (Spec (.of k))) (H : affineLine (Spec (.of k)) ⨯ Y ⟶ X),
        IsDominant H ∧ IsGenericallyFinite H := Iff.rfl

theorem IsA1Uniruled.of_iso {k : Type u} [Field k] {X Y : SmoothOver (Spec (.of k))} (e : X ≅ Y)
    (hX : IsA1Uniruled X) : IsA1Uniruled Y := by
  let S := Spec (.of k); obtain ⟨Z, H, hdom, U, j, hj, hfin⟩ := hX
  let h := TopCat.homeoOfIso (Scheme.forgetToTop.mapIso ((forgetToScheme S).mapIso e))
  refine ⟨Z, H ≫ e.hom, ?_, U, j ≫ e.hom,
    isDenseOpenImmersion_comp hj (isDenseOpenImmersion_of_isIso e.hom), fun u ↦ ?_⟩
  · change Dense (Set.range ((forgetToScheme S).map (H ≫ e.hom)))
    have hrange : Set.range ((forgetToScheme S).map (H ≫ e.hom)) =
        h '' Set.range ((forgetToScheme S).map H) := by
      ext y; simp only [Set.mem_range, Set.mem_image, (forgetToScheme S).map_comp,
        Scheme.Hom.comp_apply]
      exact ⟨fun ⟨w, hw⟩ ↦ ⟨_, ⟨w, rfl⟩, hw⟩, fun ⟨_, ⟨w, rfl⟩, hw⟩ ↦ ⟨w, hw⟩⟩
    rw [hrange]
    exact dense_iff_inter_open.mpr fun W hW ⟨y, hy⟩ ↦
      let ⟨x, hxW, hxR⟩ := dense_iff_inter_open.mp hdom (h ⁻¹' W) (hW.preimage h.continuous)
        ⟨h.symm y, by rw [Set.mem_preimage, h.apply_symm_apply]; exact hy⟩
      ⟨h x, hxW, ⟨x, hxR, rfl⟩⟩
  · have hpre : ((forgetToScheme S).map (H ≫ e.hom)) ⁻¹' {((forgetToScheme S).map (j ≫ e.hom)) u} =
        ((forgetToScheme S).map H) ⁻¹' {((forgetToScheme S).map j) u} := by
      ext w; simp only [Set.mem_preimage, Set.mem_singleton_iff, (forgetToScheme S).map_comp,
        Scheme.Hom.comp_apply]; exact h.injective.eq_iff
    rw [hpre]; exact hfin u

/-- `X` is $\mathbb{A}^1$-*ruled* if it contains a dense open isomorphic to `affineLine _ ⨯ Z`. -/
def IsA1Ruled {k : Type u} [Field k] (X : SmoothOver (Spec (.of k))) : Prop :=
  ∃ (Z U : SmoothOver (Spec (.of k))) (j : U ⟶ X),
    IsDenseOpenImmersion j ∧ Nonempty (U ≅ affineLine (Spec (.of k)) ⨯ Z)

@[grind =] theorem isA1Ruled_iff {k : Type u} [Field k] (X : SmoothOver (Spec (.of k))) :
    IsA1Ruled X ↔
      ∃ (Z U : SmoothOver (Spec (.of k))) (j : U ⟶ X),
        IsDenseOpenImmersion j ∧ Nonempty (U ≅ affineLine (Spec (.of k)) ⨯ Z) := Iff.rfl

theorem IsA1Ruled.of_iso {k : Type u} [Field k] {X Y : SmoothOver (Spec (.of k))} (e : X ≅ Y)
    (hX : IsA1Ruled X) : IsA1Ruled Y := by
  obtain ⟨Z, U, j, hj, he⟩ := hX
  exact ⟨Z, U, j ≫ e.hom, isDenseOpenImmersion_comp hj (isDenseOpenImmersion_of_isIso e.hom), he⟩

/-- Every $\mathbb{A}^1$-ruled smooth `k`-scheme is $\mathbb{A}^1$-uniruled. -/
theorem IsA1Ruled.isA1Uniruled {k : Type u} [Field k] {X : SmoothOver (Spec (.of k))}
    (hX : IsA1Ruled X) : IsA1Uniruled X := by
  obtain ⟨Z, U, j, hj, ⟨e⟩⟩ := hX
  have hej := isDenseOpenImmersion_comp (isDenseOpenImmersion_of_isIso e.inv) hj
  refine ⟨Z, e.inv ≫ j, hej.2, U, j, hj, fun u ↦ ?_⟩
  have : IsOpenImmersion ((forgetToScheme (Spec (.of k))).map (e.inv ≫ j)) := hej.1
  exact Set.Finite.preimage this.base_open.injective.injOn (Set.finite_singleton _)

/-- Every $\mathbb{A}^1$-ruled smooth `k`-scheme is dominated by affine lines. -/
theorem IsA1Ruled.isDominatedByAffineLine {k : Type u} [Field k] {X : SmoothOver (Spec (.of k))}
    (hX : IsA1Ruled X) : IsDominatedByAffineLine X := by
  let S := Spec (.of k); obtain ⟨Z, U, j, hj, ⟨e⟩⟩ := hX
  refine ⟨U, j, hj, fun p ↦ ?_⟩
  let q := p ≫ e.hom; let t := q ≫ Limits.prod.fst
  let lift : affineLine S ⟶ affineLine S ⨯ Z :=
    Limits.prod.lift (𝟙 (affineLine S)) (toBase _ ≫ q ≫ Limits.prod.snd)
  refine ⟨lift ≫ e.inv ≫ j, t, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    have hj_mono : Mono j := by
      have : IsOpenImmersion ((forgetToScheme S).map j) := hj.1
      exact ⟨fun g₁ g₂ hg ↦ (forget S).map_injective (Over.OverMorphism.ext
        ((cancel_mono ((forgetToScheme S).map j)).mp (by
          change (forgetToScheme S).map g₁ ≫ _ = (forgetToScheme S).map g₂ ≫ _
          rw [← (forgetToScheme S).map_comp, ← (forgetToScheme S).map_comp, hg])))⟩
    have : Mono (e.inv ≫ j) := mono_comp e.inv j
    have h01 : affineLinePoint k 0 ≫ lift ≫ e.inv ≫ j = affineLinePoint k 1 ≫ lift ≫ e.inv ≫ j := by
      rw [← hx, ← Category.assoc, ← Category.assoc, comp_toBase, comp_toBase]
    have hlift : affineLinePoint k 0 ≫ lift = affineLinePoint k 1 ≫ lift :=
      (cancel_mono (e.inv ≫ j)).mp (by rwa [Category.assoc, Category.assoc])
    exact zero_ne_one (affineLinePoint_injective k (by
      simpa only [S, lift, Category.assoc, Limits.prod.lift_fst, Category.comp_id] using
        congrArg (· ≫ Limits.prod.fst) hlift))
  · have hq : t ≫ lift = q := Limits.prod.hom_ext
      (by rw [Category.assoc, Limits.prod.lift_fst, Category.comp_id])
      (by rw [Category.assoc, Limits.prod.lift_snd, ← Category.assoc, comp_toBase, toBase_base,
        Category.id_comp])
    change t ≫ (lift ≫ e.inv ≫ j) = p ≫ j
    rw [← Category.assoc, hq]; change (p ≫ e.hom) ≫ e.inv ≫ j = p ≫ j
    rw [Category.assoc, e.hom_inv_id_assoc]

/-- Over an algebraically closed field `k`, every $\mathbb{A}^1$-uniruled smooth `k`-scheme is
dominated by affine lines (via Chevalley's constructibility theorem and Nullstellensatz lifting). -/
theorem IsA1Uniruled.isDominatedByAffineLine {k : Type u} [Field k] [IsAlgClosed k]
    {X : SmoothOver (Spec (.of k))} (hX : IsA1Uniruled X) : IsDominatedByAffineLine X := by
  let S := Spec (.of k); let A1 := affineLine S
  obtain ⟨Y, H, hdom, U₂, j₂, hj₂, hfin⟩ := hX
  let X₀ := ((forget S).obj X).left; let H₀ := ((forget S).map H).left
  let j₂₀ := ((forget S).map j₂).left
  have : IsNoetherian X₀ := isNoetherian_forgetToScheme X
  have : IsNoetherian (((forget S).obj (A1 ⨯ Y)).left) := isNoetherian_forgetToScheme (A1 ⨯ Y)
  have : LocallyOfFiniteType ((forget S).obj X).hom := instLocallyOfFiniteTypeHom S X
  have hH₀_comp : LocallyOfFiniteType (H₀ ≫ ((forget S).obj X).hom) := by
    rw [Over.w ((forget S).map H)]; exact instLocallyOfFiniteTypeHom S (A1 ⨯ Y)
  have hloc : LocallyOfFiniteType H₀ := locallyOfFiniteType_of_comp H₀ ((forget S).obj X).hom
  have : LocallyOfFinitePresentation H₀ :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr hloc
  have hconstr : Topology.IsConstructible (Set.range H₀) := by
    simpa using H₀.isConstructible_image Topology.IsConstructible.univ
  let W : X₀.Opens :=
    ⟨interior (Set.range H₀) ∩ Set.range j₂₀, isOpen_interior.inter hj₂.1.isOpen_range⟩
  have hW_dense : Dense (W : Set X₀) :=
    (hconstr.dense_interior hdom).inter_of_isOpen_right hj₂.2 hj₂.1.isOpen_range
  let U : SmoothOver S := openSubscheme X W.ι; let j : U ⟶ X := openSubschemeι X W.ι
  have hj_dense : IsDenseOpenImmersion j :=
    ⟨by change IsOpenImmersion W.ι; infer_instance,
     by change Dense (Set.range W.ι); rw [Scheme.Opens.range_ι]; exact hW_dense⟩
  refine ⟨U, j, hj_dense, fun p ↦ ?_⟩
  let ptB : ((forget S).obj (base S)).left := IsLocalRing.closedPoint k
  let p₀ : ((forget S).obj (base S)).left ⟶ W.toScheme := ((forget S).map p).left
  let pj₀ : S ⟶ X₀ := ((forget S).map (p ≫ j)).left; let x₀ : X₀ := pj₀ ptB
  have hx₀_W : x₀ ∈ W := by
    change (p₀ ≫ W.ι) ptB ∈ W; rw [Scheme.Hom.comp_apply]; exact (p₀ ptB).2
  obtain ⟨q₀, hq₀⟩ := (H₀.exists_comp_eq_iff_mem_range pj₀).mpr (interior_subset hx₀_W.1)
  let q : base S ⟶ A1 ⨯ Y := homMk q₀ (by
    change q₀ ≫ ((forget S).obj (A1 ⨯ Y)).hom = 𝟙 S
    rw [← Over.w ((forget S).map H), ← Category.assoc, hq₀]
    exact Over.w ((forget S).map (p ≫ j)))
  have hqH : q ≫ H = p ≫ j := (forget S).map_injective (Over.OverMorphism.ext hq₀)
  let t := q ≫ Limits.prod.fst; let y := q ≫ Limits.prod.snd
  let lift : A1 ⟶ A1 ⨯ Y := Limits.prod.lift (𝟙 A1) (toBase _ ≫ y)
  have htf : t ≫ lift ≫ H = p ≫ j := by
    have ht : t ≫ lift = q := Limits.prod.hom_ext
      (by rw [Category.assoc, Limits.prod.lift_fst, Category.comp_id])
      (by rw [Category.assoc, Limits.prod.lift_snd, ← Category.assoc, comp_toBase, toBase_base,
        Category.id_comp])
    rw [← Category.assoc, ht, hqH]
  refine ⟨lift ≫ H, t, ?_, htf⟩
  rintro ⟨x, hx⟩; obtain ⟨u₂, hu₂⟩ := hx₀_W.2
  have hfin_x₀ : (H₀ ⁻¹' {x₀}).Finite := hu₂ ▸ hfin u₂
  let z₀ : k → (((forget S).obj (base S)).left ⟶ ((forget S).obj (A1 ⨯ Y)).left) :=
    fun c ↦ ((forget S).map (Limits.prod.lift (affineLinePoint k c) y)).left
  have hz_mem : ∀ c : k, z₀ c ptB ∈ H₀ ⁻¹' {x₀} := fun c ↦ by
    have hcomp : Limits.prod.lift (affineLinePoint k c) y ≫ H = p ≫ j := by
      have h1 : Limits.prod.lift (affineLinePoint k c) y = affineLinePoint k c ≫ lift :=
        Limits.prod.hom_ext
          (by rw [Limits.prod.lift_fst, Category.assoc, Limits.prod.lift_fst, Category.comp_id])
          (by rw [Limits.prod.lift_snd, Category.assoc, Limits.prod.lift_snd, ← Category.assoc,
            comp_toBase, toBase_base, Category.id_comp])
      rw [h1, Category.assoc, ← hx, ← Category.assoc, comp_toBase, ← htf, ← hx, ← Category.assoc,
        comp_toBase]
    have hcomp₀ : z₀ c ≫ H₀ = ((forget S).map (p ≫ j)).left := by
      change ((forget S).map (Limits.prod.lift (affineLinePoint k c) y ≫ H)).left = _; rw [hcomp]
    change H₀ (z₀ c ptB) = ((forget S).map (p ≫ j)).left ptB
    rw [← Scheme.Hom.comp_apply, hcomp₀]
  have hz_inj : Function.Injective (fun c : k ↦ z₀ c ptB) := fun c₁ c₂ hc ↦ by
    let fst₀ := ((forget S).map (Limits.prod.fst : A1 ⨯ Y ⟶ A1)).left
    have hfst_eq : ∀ c : k, z₀ c ≫ fst₀ = ((forget S).map (affineLinePoint k c)).left := fun c ↦ by
      change ((forget S).map (Limits.prod.lift (affineLinePoint k c) y ≫ Limits.prod.fst)).left = _
      rw [Limits.prod.lift_fst]
    have hfst : (((forget S).map (affineLinePoint k c₁)).left) ptB =
        (((forget S).map (affineLinePoint k c₂)).left) ptB := by
      rw [← hfst_eq c₁, ← hfst_eq c₂, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact congrArg fst₀ hc
    have : LocallyOfFiniteType ((forget S).obj A1).hom := instLocallyOfFiniteTypeHom S A1
    exact affineLinePoint_injective k ((forget S).map_injective (Over.OverMorphism.ext
      (AlgebraicGeometry.ext_of_apply_closedPoint_eq ((forget S).obj A1).hom
        (Over.w ((forget S).map (affineLinePoint k c₁)))
        (Over.w ((forget S).map (affineLinePoint k c₂))) hfst)))
  exact (Set.infinite_range_of_injective hz_inj) (hfin_x₀.subset (Set.range_subset_iff.mpr hz_mem))

/-- Every positive-dimensional affine space $\mathbb{A}^{n+1}_k$ is $\mathbb{A}^1$-ruled. -/
theorem isA1Ruled_affineSpace_succ (k : Type u) [Field k] (n : ℕ) :
    IsA1Ruled (affineSpace (ULift.{u} (Fin (n + 1))) (Spec (.of k))) :=
  ⟨affineSpace (ULift.{u} (Fin n)) (Spec (.of k)),
    affineSpace (ULift.{u} (Fin (n + 1))) (Spec (.of k)), 𝟙 _, isDenseOpenImmersion_id _,
    ⟨(affineSpaceSuccIsoProd (Spec (.of k)) n).trans (Limits.prod.braiding _ _)⟩⟩

theorem isDominatedByAffineLine_affineSpace_succ (k : Type u) [Field k] (n : ℕ) :
    IsDominatedByAffineLine (affineSpace (ULift.{u} (Fin (n + 1))) (Spec (.of k))) :=
  (isA1Ruled_affineSpace_succ k n).isDominatedByAffineLine

/-- **Separating Negative Witness.** `base (Spec (.of k))` is NOT dominated by affine lines. -/
theorem not_isDominatedByAffineLine_base (k : Type u) [Field k] :
    ¬ IsDominatedByAffineLine (base (Spec (.of k))) := by
  let S := Spec (.of k); rintro ⟨U, j, hj, hdom⟩
  obtain ⟨_, _, ⟨u, _⟩⟩ :=
    dense_iff_inter_open.mp hj.2 Set.univ isOpen_univ ⟨IsLocalRing.closedPoint k, trivial⟩
  have hj_iso : IsIso ((forget S).map j).left :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr
      ⟨hj.1, ⟨fun x ↦ ⟨u, @Subsingleton.elim _
        (inferInstanceAs (Subsingleton (PrimeSpectrum k))) _ x⟩⟩⟩
  let invj : ((forget S).obj (base S)).left ⟶ ((forget S).obj U).left :=
    @inv _ _ _ _ ((forget S).map j).left hj_iso
  let p : base S ⟶ U := homMk invj (by
    rw [← Over.w ((forget S).map j), ← Category.assoc,
      @IsIso.inv_hom_id _ _ _ _ ((forget S).map j).left hj_iso, Category.id_comp])
  obtain ⟨f, _, hf, _⟩ := hdom p
  exact hf ⟨𝟙 (base S), by rw [Category.comp_id]; exact (eq_toBase f).symm⟩

theorem not_isA1Ruled_base (k : Type u) [Field k] : ¬ IsA1Ruled (base (Spec (.of k))) :=
  fun h ↦ not_isDominatedByAffineLine_base k h.isDominatedByAffineLine

theorem not_isA1Uniruled_base (k : Type u) [Field k] [IsAlgClosed k] :
    ¬ IsA1Uniruled (base (Spec (.of k))) :=
  fun h ↦ not_isDominatedByAffineLine_base k h.isDominatedByAffineLine

end Ruledness

end AlgebraicGeometry.SmoothOver

/-! ### 4. Smooth Affine Varieties, Characterization Interfaces, Descent, and LND Bridges -/

namespace Algebra

section SmoothAffineVarieties

/-- A `k`-algebra `A` is a *smooth affine variety of dimension `d`* if it is an integral domain,
finitely generated and smooth over `k`, with transcendence degree `d`. -/
def IsSmoothAffineVariety (k A : Type u) [Field k] [CommRing A] [Algebra k A] (d : ℕ) : Prop :=
  IsDomain A ∧ Algebra.FiniteType k A ∧ Algebra.Smooth k A ∧ Algebra.trdeg k A = d

@[grind =] theorem isSmoothAffineVariety_iff (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    (d : ℕ) : IsSmoothAffineVariety k A d ↔
      IsDomain A ∧ Algebra.FiniteType k A ∧ Algebra.Smooth k A ∧ Algebra.trdeg k A = d := Iff.rfl

/-- A *smooth affine curve* over a field `k` is a smooth affine variety of dimension `1`. -/
def IsSmoothAffineCurve (k A : Type u) [Field k] [CommRing A] [Algebra k A] : Prop :=
  IsSmoothAffineVariety k A 1

@[grind =] theorem isSmoothAffineCurve_iff (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    IsSmoothAffineCurve k A ↔ IsSmoothAffineVariety k A 1 := Iff.rfl

/-- A *smooth affine surface* over a field `k` is a smooth affine variety of dimension `2`. -/
def IsSmoothAffineSurface (k A : Type u) [Field k] [CommRing A] [Algebra k A] : Prop :=
  IsSmoothAffineVariety k A 2

@[grind =] theorem isSmoothAffineSurface_iff (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    IsSmoothAffineSurface k A ↔ IsSmoothAffineVariety k A 2 := Iff.rfl

/-- A `k`-algebra `A` has *trivial units* if every unit of `A` lies in the image of `k`. -/
def HasTrivialUnits (k A : Type u) [Field k] [CommRing A] [Algebra k A] : Prop :=
  ∀ u : Aˣ, ∃ c : k, algebraMap k A c = u

@[grind =] theorem hasTrivialUnits_iff (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    HasTrivialUnits k A ↔ ∀ u : Aˣ, ∃ c : k, algebraMap k A c = u := Iff.rfl

/-- A commutative ring `A` has *trivial Picard group* if `CommRing.Pic A` is a subsingleton. -/
def HasTrivialPicardGroup (A : Type u) [CommRing A] : Prop := Subsingleton (CommRing.Pic A)

@[grind =] theorem hasTrivialPicardGroup_iff (A : Type u) [CommRing A] :
    HasTrivialPicardGroup A ↔ Subsingleton (CommRing.Pic A) := Iff.rfl

/-- Transcendence degree is invariant under field-extension base change whenever `L ⊗[k] A` is an
integral domain. -/
theorem trdeg_baseChange_field {k L A : Type u} [Field k] [Field L] [Algebra k L]
    [CommRing A] [IsDomain A] [Algebra k A] [IsDomain (L ⊗[k] A)] :
    Algebra.trdeg L (L ⊗[k] A) = Algebra.trdeg k A := by
  classical
  have : FaithfulSMul k A := ⟨fun h ↦ by simpa [Algebra.smul_def] using h 1⟩
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k A
  let inc : A →ₐ[k] L ⊗[k] A := Algebra.TensorProduct.includeRight
  let f : s → L ⊗[k] A := fun x ↦ inc x.1
  let bL := Module.Basis.ofVectorSpace k L
  have hinc_inj : Function.Injective inc := by
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective
      (Algebra.linearMap k L) (LinearMap.ker_eq_bot.mpr (algebraMap k L).injective)
    have hπ1 : π 1 = 1 := by simpa [Algebra.linearMap_apply] using LinearMap.congr_fun hπ 1
    exact fun _ _ h ↦ by
      simpa [inc, LinearMap.rTensor_tmul, hπ1] using
        congrArg (fun w ↦ TensorProduct.lid k A (π.rTensor A w)) h
  have hrepr : ∀ x : L, ∑ i ∈ (bL.repr x).support, bL.repr x i • bL i = x := fun x ↦ by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using bL.linearCombination_repr x
  have hind : AlgebraicIndependent L f := by
    rw [algebraicIndependent_iff]; intro P hP
    let coord (i : Module.Basis.ofVectorSpaceIndex k L) : MvPolynomial s k :=
      ∑ d ∈ P.support, MvPolynomial.monomial d (bL.repr (P.coeff d) i)
    let I : Finset (Module.Basis.ofVectorSpaceIndex k L) :=
      P.support.biUnion fun d ↦ (bL.repr (P.coeff d)).support
    have hP_decomp : MvPolynomial.aeval f P =
        ∑ i ∈ I, bL i ⊗ₜ[k] (MvPolynomial.aeval ((↑) : s → A) (coord i)) := by
      have h1 : P = ∑ d ∈ P.support, ∑ i ∈ I,
          MvPolynomial.monomial d ((bL.repr (P.coeff d) i) • bL i) := by
        conv_lhs => rw [P.as_sum]
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [← map_sum (MvPolynomial.monomial d)]; congr 1
        conv_lhs => rw [← hrepr (P.coeff d)]
        exact Finset.sum_subset
          (Finset.subset_biUnion_of_mem (fun d ↦ (bL.repr (P.coeff d)).support) hd) fun i _ hi ↦ by
          rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
      rw [h1, map_sum]; simp_rw [map_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, TensorProduct.tmul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
        Algebra.TensorProduct.algebraMap_apply]
      have hprod : (d.prod fun x e ↦ f x ^ e) = (1 : L) ⊗ₜ[k] (d.prod fun x e ↦ x.1 ^ e) := by
        simp only [f, ← map_pow, ← map_finsuppProd]; rfl
      rw [hprod, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        show algebraMap L L ((bL.repr (P.coeff d) i) • bL i) = (bL.repr (P.coeff d) i) • bL i
          from rfl, TensorProduct.smul_tmul, Algebra.smul_def]
    rw [hP_decomp] at hP
    have hzero : ∀ i ∈ I, MvPolynomial.aeval ((↑) : s → A) (coord i) = 0 := fun i hi ↦ by
      have hev := congrArg (fun w : L ⊗[k] A ↦ TensorProduct.lid k A ((bL.coord i).rTensor A w)) hP
      simp only [map_zero, map_sum, LinearMap.rTensor_tmul, Module.Basis.coord_apply] at hev
      rw [Finset.sum_eq_single i] at hev
      · simpa [bL.repr_self] using hev
      · intro j _ hji; simp [bL.repr_self, Finsupp.single_eq_of_ne (Ne.symm hji)]
      · exact fun hni ↦ False.elim (hni hi)
    ext d; change P.coeff d = 0
    by_cases hd : d ∈ P.support
    · rw [← hrepr (P.coeff d)]; refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hc0 : coord i = 0 :=
        (algebraicIndependent_iff.mp hs.1) (coord i) (hzero i (Finset.mem_biUnion.mpr ⟨d, hd, hi⟩))
      have hcd : bL.repr (P.coeff d) i = 0 := by
        have h0 : (coord i).coeff d = 0 := by rw [hc0]; rfl
        simpa only [coord, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
          Finset.sum_ite_eq', hd, ↓reduceIte] using h0
      rw [hcd, zero_smul]
    · exact MvPolynomial.notMem_support_iff.mp hd
  have halg : Algebra.IsAlgebraic (Algebra.adjoin L (Set.range f)) (L ⊗[k] A) := by
    let S_alg := Algebra.adjoin L (Set.range f)
    let φ : Algebra.adjoin k (Set.range ((↑) : s → A)) →+* S_alg :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨inc x, by
          induction hx using Algebra.adjoin_induction with
          | mem _ hy => rcases hy with ⟨z, rfl⟩; exact Algebra.subset_adjoin ⟨z, rfl⟩
          | algebraMap r =>
            rw [show inc (algebraMap k A r) = algebraMap L (L ⊗[k] A) (algebraMap k L r) by
              simp [inc]]; exact S_alg.algebraMap_mem _
          | add _ _ _ _ h₁ h₂ => rw [map_add]; exact S_alg.add_mem h₁ h₂
          | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact S_alg.mul_mem h₁ h₂⟩
        map_one' := Subtype.ext (map_one inc)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul inc _ _)
        map_zero' := Subtype.ext (map_zero inc)
        map_add' := fun _ _ ↦ Subtype.ext (map_add inc _ _) }
    have hφ_inj : Function.Injective φ :=
      fun _ _ h ↦ Subtype.ext (hinc_inj (congrArg Subtype.val h))
    have htmul_alg : ∀ a : A, IsAlgebraic S_alg (inc a) := fun a ↦ by
      obtain ⟨p, hp0, hpa⟩ := hs.isAlgebraic.isAlgebraic a
      refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ_inj).mpr hp0, ?_⟩
      have hring : (algebraMap S_alg (L ⊗[k] A)).comp φ =
          inc.toRingHom.comp (algebraMap (Algebra.adjoin k (Set.range ((↑) : s → A))) A) :=
        RingHom.ext fun _ ↦ rfl
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hring, show inc a = inc.toRingHom a from rfl,
        ← Polynomial.hom_eval₂ p _ inc.toRingHom a, ← Polynomial.aeval_def, hpa, map_zero]
    refine ⟨fun w ↦ ?_⟩; induction w using TensorProduct.inductionOn with
    | tmul l a =>
      have hl : IsAlgebraic S_alg (algebraMap L (L ⊗[k] A) l) :=
        isAlgebraic_algebraMap (⟨algebraMap L (L ⊗[k] A) l, S_alg.algebraMap_mem l⟩ : S_alg)
      rw [show l ⊗ₜ[k] a = algebraMap L (L ⊗[k] A) l * inc a by
        simp [inc, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul]]
      exact hl.mul (htmul_alg a)
    | add _ _ h₁ h₂ => exact h₁.add h₂
  exact ((hind.isTranscendenceBasis_iff_isAlgebraic).mpr halg).cardinalMk_eq_trdeg.symm.trans
    hs.cardinalMk_eq_trdeg

/-- **standard Lean axioms Uncountable Algebraically Closed Descent for $\mathbb{A}^2$-Forms.** -/
theorem nonempty_algEquiv_mvPolynomial_fin_two_of_uncountable_algClosed_isAffinePlane
    {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    (h : Nonempty (UncountableAlgClosedExt k ⊗[k] A ≃ₐ[UncountableAlgClosedExt k]
      MvPolynomial (Fin 2) (UncountableAlgClosedExt k))) :
    Nonempty (A ≃ₐ[k] MvPolynomial (Fin 2) k) :=
  let ⟨e⟩ := h
  MvPolynomial.PlaneFormDescent.nonempty_algEquiv_mvPolynomial_fin_two_of_baseChange_field e

end SmoothAffineVarieties

end Algebra

namespace AlgebraicGeometry.SmoothOver

section AffineAndInterfaces

/-- The canonical smooth affine `k`-scheme `Spec (.of A)` in `SmoothOver (Spec (.of k))`. -/
@[expose] def ofAffine {k A : Type u} [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A] :
    SmoothOver (Spec (.of k)) :=
  have : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr ‹Algebra.Smooth k A›)
  mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))

@[simp, grind =] theorem forget_obj_left_ofAffine {k A : Type u} [Field k] [CommRing A]
    [Algebra k A] [Algebra.Smooth k A] :
    ((forget (Spec (.of k))).obj (ofAffine (k := k) (A := A))).left = Spec (.of A) := rfl

@[grind =] theorem forgetToScheme_ofAffine {k A : Type u} [Field k] [CommRing A]
    [Algebra k A] [Algebra.Smooth k A] :
    (forgetToScheme (Spec (.of k))).obj (ofAffine (k := k) (A := A)) = Spec (.of A) := rfl

/-- Contravariant functoriality of `SmoothOver.ofAffine` on `k`-algebra homomorphisms. -/
def ofAffineMap {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.Smooth k A] [Algebra.Smooth k B] (φ : A →ₐ[k] B) :
    ofAffine (k := k) (A := B) ⟶ ofAffine (k := k) (A := A) :=
  homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k A)) =
      Spec.map (CommRingCat.ofHom (algebraMap k B))
    rw [← Spec.map_comp]; congr 1; ext x; exact φ.commutes x)

@[simp] theorem ofAffineMap_id {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] : ofAffineMap (AlgHom.id k A) = 𝟙 (ofAffine (k := k) (A := A)) :=
  (forget (Spec (.of k))).map_injective (Over.OverMorphism.ext (Spec.map_id _))

@[simp] theorem ofAffineMap_comp {k A B C : Type u} [Field k] [CommRing A] [CommRing B]
    [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C]
    [Algebra.Smooth k A] [Algebra.Smooth k B] [Algebra.Smooth k C]
    (ψ : B →ₐ[k] C) (φ : A →ₐ[k] B) :
    ofAffineMap (ψ.comp φ) = ofAffineMap ψ ≫ ofAffineMap φ :=
  (forget (Spec (.of k))).map_injective (Over.OverMorphism.ext (by
    change Spec.map (CommRingCat.ofHom (ψ.comp φ).toRingHom) =
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)
    rw [← Spec.map_comp]; rfl))

/-- An isomorphism of smooth `k`-algebras induces an isomorphism in `SmoothOver (Spec (.of k))`. -/
def ofAffineIso {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.Smooth k A] [Algebra.Smooth k B] (e : A ≃ₐ[k] B) :
    ofAffine (k := k) (A := B) ≅ ofAffine (k := k) (A := A) where
  hom := ofAffineMap e.toAlgHom
  inv := ofAffineMap e.symm.toAlgHom
  hom_inv_id := by rw [← ofAffineMap_comp, AlgEquiv.comp_symm, ofAffineMap_id]
  inv_hom_id := by rw [← ofAffineMap_comp, AlgEquiv.symm_comp, ofAffineMap_id]

/-- Canonical isomorphism `ofAffine (MvPolynomial (ULift (Fin n)) k) ≅ affineSpace _ _`. -/
def ofAffineMvPolynomialIso (k : Type u) [Field k] (n : ℕ) :
    ofAffine (k := k) (A := MvPolynomial (ULift.{u} (Fin n)) k) ≅
      affineSpace (ULift.{u} (Fin n)) (Spec (.of k)) :=
  let eSpec := (AffineSpace.SpecIso (ULift.{u} (Fin n)) (.of k)).symm
  have hover : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (.of k)).inv ≫
      (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) =
      Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (ULift.{u} (Fin n)) k))) :=
    AffineSpace.SpecIso_inv_over (n := ULift.{u} (Fin n)) (.of k)
  { hom := homMk eSpec.hom hover
    inv := homMk eSpec.inv (by
      change (AffineSpace.SpecIso (ULift.{u} (Fin n)) (.of k)).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (ULift.{u} (Fin n)) k))) =
        𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)
      rw [← hover, Iso.hom_inv_id_assoc])
    hom_inv_id := (forget _).map_injective (Over.OverMorphism.ext eSpec.hom_inv_id)
    inv_hom_id := (forget _).map_injective (Over.OverMorphism.ext eSpec.inv_hom_id) }

theorem isA1Contractible_ofAffine_mvPolynomial (k : Type u) [Field k] (n : ℕ) :
    IsA1Contractible (ofAffine (k := k) (A := MvPolynomial (Fin n) k)) :=
  (isA1Contractible_affineSpace_uliftFin (Spec (.of k)) n).of_iso
    ((ofAffineIso (MvPolynomial.renameEquiv k Equiv.ulift)).trans (ofAffineMvPolynomialIso k n))

/-- **standard Lean axioms Unit Rigidity on Smooth Affine Schemes.** If `ofAffine A` is
$\mathbb{A}^1$-contractible, then `Algebra.HasTrivialUnits k A`. -/
theorem IsA1Contractible.hasTrivialUnits_ofAffine {k A : Type u} [Field k] [CommRing A]
    [Algebra k A] [Algebra.Smooth k A]
    (hA : IsA1Contractible (ofAffine (k := k) (A := A))) : Algebra.HasTrivialUnits k A := by
  intro u
  obtain ⟨cΓ, hcΓ⟩ := hA.bijective_units_toBase.2
    (Units.map (Scheme.ΓSpecIso (.of A)).inv.hom.toMonoidHom u)
  refine ⟨(Scheme.ΓSpecIso (.of k)).hom cΓ.1, ?_⟩
  have h1 : (((forget (Spec (.of k))).map (toBase (ofAffine (k := k) (A := A)))).left).appTop
      cΓ.1 = (Scheme.ΓSpecIso (.of A)).inv u.1 := congrArg Units.val hcΓ
  have hto : ((forget (Spec (.of k))).map (toBase (ofAffine (k := k) (A := A)))).left =
      Spec.map (CommRingCat.ofHom (algebraMap k A)) :=
    (Category.comp_id _).symm.trans
      (Over.w ((forget (Spec (.of k))).map (toBase (ofAffine (k := k) (A := A)))))
  rw [hto] at h1
  have hcomm : (Scheme.ΓSpecIso (.of A)).hom
      ((Spec.map (CommRingCat.ofHom (algebraMap k A))).appTop cΓ.1) =
      algebraMap k A ((Scheme.ΓSpecIso (.of k)).hom cΓ.1) :=
    ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k A))) cΓ.1
  have heA : (Scheme.ΓSpecIso (.of A)).hom ((Scheme.ΓSpecIso (.of A)).inv u.1) = u.1 := by
    rw [← CommRingCat.comp_apply, (Scheme.ΓSpecIso (.of A)).inv_hom_id, CommRingCat.id_apply]
  exact hcomm.symm.trans ((congrArg (Scheme.ΓSpecIso (.of A)).hom h1).trans heA)

/-- The Koras–Russell threefold polynomial `X^d Y + Z_0^{a₂} - Z_1^{a₃} + X`. -/
@[expose] def korasRussellFirstKindPoly (R : Type*) [CommRing R] (d a₂ a₃ : ℕ) :
    MvPolynomial (Fin 1 ⊕ Unit ⊕ Fin 2) R :=
  PaperLib.MvPolynomial.monomialLinearHypersurface (fun _ : Fin 1 ↦ d) (fun _ ↦ 1)
    (MvPolynomial.X 0 ^ a₂ - MvPolynomial.X 1 ^ a₃) 0

theorem korasRussellFirstKindPoly_def (R : Type*) [CommRing R] (d a₂ a₃ : ℕ) :
    korasRussellFirstKindPoly R d a₂ a₃ =
      PaperLib.MvPolynomial.monomialLinearHypersurface (fun _ : Fin 1 ↦ d) (fun _ ↦ 1)
        (MvPolynomial.X 0 ^ a₂ - MvPolynomial.X 1 ^ a₃) 0 := rfl

/-- The coordinate ring of the Koras–Russell threefold of the first kind. -/
abbrev korasRussellFirstKindRing (R : Type*) [CommRing R] (d a₂ a₃ : ℕ) :=
  MvPolynomial (Fin 1 ⊕ Unit ⊕ Fin 2) R ⧸ Ideal.span {korasRussellFirstKindPoly R d a₂ a₃}

/-- Over any infinite field `k` and `d ≥ 2`, the Koras–Russell cubic threefold is NOT isomorphic
to `MvPolynomial (Fin 3) k`. -/
theorem not_nonempty_algEquiv_mvPolynomial_fin_three_korasRussellCubic
    (k : Type u) [Field k] [Infinite k] (d : ℕ) (hd : 2 ≤ d) :
    ¬ Nonempty (korasRussellFirstKindRing k d 2 3 ≃ₐ[k] MvPolynomial (Fin 3) k) := by
  rintro ⟨e⟩
  have hpoly : Ideal.span {korasRussellFirstKindPoly k d 2 3} =
      Ideal.span {(PaperLib.MvPolynomial.monomialLinearHypersurface (fun _ : Fin 1 ↦ d)
        (fun _ ↦ 1) (MvPolynomial.cuspidalCubic k) 0)} := by
    rw [korasRussellFirstKindPoly_def, MvPolynomial.cuspidalCubic_def]
  exact MvPolynomial.not_isPolynomialAlgebra_quotient_monomialLinearHypersurface_cuspidalCubic
    (d := 3) (0 : Fin 1) (fun _ ↦ d) (fun _ ↦ 1) (fun _ ↦ hd) (fun _ ↦ one_ne_zero)
    ⟨(Ideal.quotientEquivAlgOfEq k hpoly).symm.trans e⟩

/-- **Miyanishi–Sugie–Fujita Affine Plane Characterization Property**. -/
def MiyanishiSugieAffinePlaneProperty : Prop :=
  ∀ (L : Type u) [Field L] [CharZero L] [IsAlgClosed L], ¬ Countable L →
    ∀ (A : Type u) [CommRing A] [Algebra L A] [Algebra.Smooth L A],
      Algebra.IsSmoothAffineSurface L A → Algebra.HasTrivialPicardGroup A →
      Algebra.HasTrivialUnits L A → IsDominatedByAffineLine (ofAffine (k := L) (A := A)) →
        Nonempty (A ≃ₐ[L] MvPolynomial (Fin 2) L)

/-- **$\mathbb{A}^1$-Contractible Affine Invariants Property**. -/
def A1ContractibleAffineInvariantsProperty : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A : Type u) [CommRing A] [Algebra k A]
    [Algebra.Smooth k A], IsA1Contractible (ofAffine (k := k) (A := A)) →
      (∀ (L : Type u) [Field L] [Algebra k L],
        have := Algebra.Smooth.baseChange k A L
        IsDomain (L ⊗[k] A) ∧ IsA1Contractible (ofAffine (k := L) (A := L ⊗[k] A))) ∧
      Algebra.HasTrivialPicardGroup A ∧ Algebra.HasTrivialUnits k A

/-- **Asok–Doran Affine Line Characterization Property**. -/
def AsokDoranAffineLineProperty : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (A : Type u) [CommRing A] [Algebra k A]
    [Algebra.Smooth k A], Algebra.IsSmoothAffineCurve k A →
    IsA1Contractible (ofAffine (k := k) (A := A)) → Nonempty (A ≃ₐ[k] Polynomial k)

/-- **Dubouloz–Fasel Koras–Russell $\mathbb{A}^1$-Contractibility Property**. -/
def DuboulozFaselKorasRussellProperty : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (d a₂ a₃ : ℕ),
    2 ≤ d → 2 ≤ a₂ → a₂ < a₃ → Nat.Coprime a₂ a₃ →
      ∃ (hsm : Algebra.Smooth k (korasRussellFirstKindRing k d a₂ a₃)),
        Algebra.IsSmoothAffineVariety k (korasRussellFirstKindRing k d a₂ a₃) 3 ∧
          @IsA1Contractible (Spec (.of k))
            (@ofAffine k (korasRussellFirstKindRing k d a₂ a₃) _ _ _ hsm)

/-- **Keel–McKernan Negative Log-Kodaira Ruledness Property**. -/
def KeelMcKernanLogKodairaProperty : Prop :=
  ∀ (L : Type u) [Field L] [CharZero L] [IsAlgClosed L], ¬ Countable L →
    ∀ (A : Type u) [CommRing A] [Algebra L A] [Algebra.Smooth L A],
      Algebra.IsSmoothAffineSurface L A →
      IsDominatedByAffineLine (ofAffine (k := L) (A := A)) →
        IsA1Ruled (ofAffine (k := L) (A := A))

/-- The canonical Euclidean/analytic topology on the complex points
$(\mathrm{Spec}\,B)(\mathbb{C}) = \mathrm{Hom}_{\mathbb{C}\text{-}\mathrm{Alg}}(B, \mathbb{C})$,
induced by the evaluation map into $\mathbb{C}^B$. -/
@[expose, instance_reducible]
def complexPointsTopSpace (B : Type) [CommRing B] [Algebra ℂ B] :
    TopologicalSpace (B →ₐ[ℂ] ℂ) :=
  TopologicalSpace.induced (fun (φ : B →ₐ[ℂ] ℂ) (b : B) ↦ φ b) Pi.topologicalSpace

theorem complexPointsTopSpace_def (B : Type) [CommRing B] [Algebra ℂ B] :
    complexPointsTopSpace B =
      TopologicalSpace.induced (fun (φ : B →ₐ[ℂ] ℂ) (b : B) ↦ φ b) Pi.topologicalSpace := rfl

@[simp] theorem continuous_eval_complexPointsTopSpace {B : Type} [CommRing B] [Algebra ℂ B]
    (b : B) :
    @Continuous (B →ₐ[ℂ] ℂ) ℂ (complexPointsTopSpace B) _ (fun φ ↦ φ b) := by
  let _ : TopologicalSpace (B →ₐ[ℂ] ℂ) := complexPointsTopSpace B
  exact (continuous_apply b).comp continuous_induced_dom

/-- Under `complexPointsTopSpace`, the complex points of $\mathbb{A}^n_{\mathbb{C}}$
(`MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ`) are canonically homeomorphic to `Fin n → ℂ`. -/
def complexPointsMvPolynomialHomeomorph (n : ℕ) :
    @Homeomorph (MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) (Fin n → ℂ)
      (complexPointsTopSpace (MvPolynomial (Fin n) ℂ)) _ := by
  let _ : TopologicalSpace (MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) :=
    complexPointsTopSpace (MvPolynomial (Fin n) ℂ)
  refine
    { toFun := fun φ i ↦ φ (MvPolynomial.X i)
      invFun := fun v ↦ MvPolynomial.aeval v
      left_inv := fun φ ↦ by ext i; simp
      right_inv := fun v ↦ by funext i; simp
      continuous_toFun := continuous_pi fun i ↦
        continuous_eval_complexPointsTopSpace (MvPolynomial.X i)
      continuous_invFun := continuous_induced_rng.mpr (continuous_pi fun p ↦ ?_) }
  induction p using MvPolynomial.induction_on with
  | C c => simpa using continuous_const
  | add p q hp hq =>
    change Continuous fun v : Fin n → ℂ ↦ MvPolynomial.aeval v (p + q)
    simp only [map_add]; exact continuous_add.comp (hp.prodMk hq)
  | mul_X p i hp =>
    change Continuous fun v : Fin n → ℂ ↦ MvPolynomial.aeval v (p * MvPolynomial.X i)
    simp only [map_mul, MvPolynomial.aeval_X]
    exact continuous_mul.comp (hp.prodMk (continuous_apply i))

/-- The complex points of $\mathbb{A}^n_{\mathbb{C}}$ with their canonical Euclidean topology
form a `ContractibleSpace`. -/
theorem contractibleSpace_mvPolynomial_complexPoints (n : ℕ) :
    @ContractibleSpace (MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ)
      (complexPointsTopSpace (MvPolynomial (Fin n) ℂ)) :=
  @Homeomorph.contractibleSpace _ _ (complexPointsTopSpace (MvPolynomial (Fin n) ℂ)) _ _
    (complexPointsMvPolynomialHomeomorph n)

/-- Any $\mathbb{C}$-algebra isomorphism $B \simeq_{\mathbb{C}} \mathbb{C}[X_1, \dots, X_n]$
induces a `ContractibleSpace` structure on $(\mathrm{Spec}\,B)(\mathbb{C})$ under
`complexPointsTopSpace`. -/
theorem contractibleSpace_complexPoints_of_algEquiv {B : Type} [CommRing B] [Algebra ℂ B]
    {n : ℕ} (e : B ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) :
    @ContractibleSpace (B →ₐ[ℂ] ℂ) (complexPointsTopSpace B) := by
  let _ : TopologicalSpace (B →ₐ[ℂ] ℂ) := complexPointsTopSpace B
  let _ : TopologicalSpace (MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) :=
    complexPointsTopSpace (MvPolynomial (Fin n) ℂ)
  exact @Homeomorph.contractibleSpace _ _ (complexPointsTopSpace B)
    (complexPointsTopSpace (MvPolynomial (Fin n) ℂ))
    (contractibleSpace_mvPolynomial_complexPoints n)
    { toFun := fun φ ↦ φ.comp e.symm.toAlgHom
      invFun := fun ψ ↦ ψ.comp e.toAlgHom
      left_inv := fun φ ↦ by ext b; simp
      right_inv := fun ψ ↦ by ext p; simp
      continuous_toFun := continuous_induced_rng.mpr
        (continuous_pi fun p ↦ continuous_eval_complexPointsTopSpace (e.symm p))
      continuous_invFun := continuous_induced_rng.mpr
        (continuous_pi fun b ↦ continuous_eval_complexPointsTopSpace (e b)) }

/-- **Ramanujam / tom Dieck–Petrie Complex Contractible Surface Property**. -/
def ComplexTopologicalContractibilityProperty : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (hsm : Algebra.Smooth ℂ A),
    Algebra.IsSmoothAffineSurface ℂ A ∧
    @ContractibleSpace (A →ₐ[ℂ] ℂ) (complexPointsTopSpace A) ∧
    Algebra.HasTrivialPicardGroup A ∧ Algebra.HasTrivialUnits ℂ A ∧
    ¬ IsDominatedByAffineLine (@ofAffine ℂ A _ _ _ hsm) ∧
    ¬ Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ)

/-- Under `KeelMcKernanLogKodairaProperty`, $\mathbb{A}^1$-ruledness, $\mathbb{A}^1$-uniruledness,
and affine-line domination are equivalent for smooth affine surfaces over uncountable `L`. -/
theorem a1Ruled_tfae_of_keelMcKernan (hKM : KeelMcKernanLogKodairaProperty.{u})
    {L A : Type u} [Field L] [CharZero L] [IsAlgClosed L] (hunc : ¬ Countable L)
    [CommRing A] [Algebra L A] [Algebra.Smooth L A] (hA : Algebra.IsSmoothAffineSurface L A) :
    List.TFAE
      [IsA1Ruled (ofAffine (k := L) (A := A)),
       IsA1Uniruled (ofAffine (k := L) (A := A)),
       IsDominatedByAffineLine (ofAffine (k := L) (A := A))] := by
  tfae_have 1 → 2 := IsA1Ruled.isA1Uniruled
  tfae_have 2 → 3 := IsA1Uniruled.isDominatedByAffineLine
  tfae_have 3 → 1 := hKM L hunc A hA
  tfae_finish

/-- **standard Lean axioms Surface Characterization Descent Bridge**. -/
theorem nonempty_algEquiv_mvPolynomial_fin_two_of_isA1Contractible_of_dominated
    (hMS : MiyanishiSugieAffinePlaneProperty.{u})
    (hInv : A1ContractibleAffineInvariantsProperty.{u})
    {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    (hsurf : Algebra.IsSmoothAffineSurface k A)
    (hA1 : IsA1Contractible (ofAffine (k := k) (A := A)))
    (hdom : have := Algebra.Smooth.baseChange k A (Algebra.UncountableAlgClosedExt k)
      IsDominatedByAffineLine
        (ofAffine (k := Algebra.UncountableAlgClosedExt k)
          (A := Algebra.UncountableAlgClosedExt k ⊗[k] A))) :
    Nonempty (A ≃ₐ[k] MvPolynomial (Fin 2) k) := by
  let L := Algebra.UncountableAlgClosedExt k
  have : IsDomain A := hsurf.1; have : Algebra.FiniteType k A := hsurf.2.1
  have hsmL : Algebra.Smooth L (L ⊗[k] A) := Algebra.Smooth.baseChange k A L
  obtain ⟨hdomL, hA1L⟩ := (hInv k A hA1).1 L
  have hsurfL : Algebra.IsSmoothAffineSurface L (L ⊗[k] A) :=
    ⟨hdomL, inferInstance, hsmL, (Algebra.trdeg_baseChange_field).trans hsurf.2.2.2⟩
  exact Algebra.nonempty_algEquiv_mvPolynomial_fin_two_of_uncountable_algClosed_isAffinePlane
    (hMS L (Algebra.not_countable_uncountableAlgClosedExt k) (L ⊗[k] A) hsurfL
      (hInv L (L ⊗[k] A) hA1L).2.1 hA1L.hasTrivialUnits_ofAffine hdom)

/-- **standard Lean axioms LND-Slice Threefold Surface Reduction**. -/
theorem isSmoothAffineSurface_kerSubalgebra_of_threefold_slice
    {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    (h3 : Algebra.IsSmoothAffineVariety k A 3)
    {D : Derivation k A A} (hD : D.IsLocallyNilpotent) (hs : ∃ s : A, D s = 1) :
    Algebra.IsSmoothAffineSurface k D.kerSubalgebra := by
  have : IsDomain A := h3.1; have : Algebra.FiniteType k A := h3.2.1
  have : Algebra.Smooth k A := h3.2.2.1
  refine ⟨inferInstance, D.finiteType_kerSubalgebra_of_exists_apply_eq_one hD hs,
    D.smooth_kerSubalgebra_of_exists_apply_eq_one hD hs, ?_⟩
  have hadd := D.trdeg_kerSubalgebra_add_one_eq hD hs; rw [h3.2.2.2] at hadd
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp
    (lt_of_le_of_lt (le_self_add.trans_eq hadd) (Cardinal.natCast_lt_aleph0 (n := 3)))
  rw [hm] at hadd ⊢
  have hm2 : m + 1 = 3 := Nat.cast_injective (by simpa using hadd : ((m + 1 : ℕ) : Cardinal) = 3)
  rw [show m = 2 by omega]

/-- **standard Lean axioms LND-Slice Retraction Contractibility**. -/
theorem isA1Contractible_ofAffine_kerSubalgebra_of_slice
    {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    (hA : IsA1Contractible (ofAffine (k := k) (A := A)))
    {D : Derivation k A A} (hD : D.IsLocallyNilpotent) (hs : ∃ s : A, D s = 1) :
    have := D.smooth_kerSubalgebra_of_exists_apply_eq_one hD hs
    IsA1Contractible (ofAffine (k := k) (A := D.kerSubalgebra)) := by
  have : Algebra.Smooth k D.kerSubalgebra := D.smooth_kerSubalgebra_of_exists_apply_eq_one hD hs
  obtain ⟨s, hs⟩ := hs
  refine hA.of_retract (ofAffineMap (D.kerRetraction hD hs)) (ofAffineMap D.kerSubalgebra.val) ?_
  rw [← ofAffineMap_comp, D.kerRetraction_comp_val hD hs, ofAffineMap_id]

/-- **standard Lean axioms LND-Slice Threefold Polynomiality Bridge**. -/
theorem nonempty_algEquiv_mvPolynomial_fin_three_of_slice_of_kerSubalgebra_plane
    {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    {D : Derivation k A A} (hD : D.IsLocallyNilpotent) (hs : ∃ s : A, D s = 1)
    (hker : Nonempty (D.kerSubalgebra ≃ₐ[k] MvPolynomial (Fin 2) k)) :
    Nonempty (A ≃ₐ[k] MvPolynomial (Fin 3) k) :=
  let ⟨_, hs⟩ := hs; let ⟨eKer⟩ := hker
  ⟨((D.slicePolyAlgEquiv hD hs).restrictScalars k).symm.trans
    ((Polynomial.mapAlgEquiv eKer).trans (MvPolynomial.finSuccEquiv k 2).symm)⟩

/-- Under `DuboulozFaselKorasRussellProperty`, over any char-0 field `k`, there exists an
$\mathbb{A}^1$-contractible smooth affine threefold NOT isomorphic to `MvPolynomial (Fin 3) k`. -/
theorem exists_a1Contractible_non_affineSpace_threefold_of_duboulozFasel
    (hDF : DuboulozFaselKorasRussellProperty.{u}) (k : Type u) [Field k] [CharZero k] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra k A) (hsm : Algebra.Smooth k A),
      Algebra.IsSmoothAffineVariety k A 3 ∧ IsA1Contractible (@ofAffine k A _ _ _ hsm) ∧
      ¬ Nonempty (A ≃ₐ[k] MvPolynomial (Fin 3) k) := by
  obtain ⟨hsm, hvar, hA1⟩ := hDF k 2 2 3 le_rfl le_rfl (by decide) (by decide)
  exact ⟨korasRussellFirstKindRing k 2 2 3, inferInstance, inferInstance, hsm, hvar, hA1,
    not_nonempty_algEquiv_mvPolynomial_fin_three_korasRussellCubic k 2 le_rfl⟩

/-- Separating `[Nontrivial]` positive witness over `ℚ`. -/
theorem isSmoothAffineSurface_and_a1Contractible_mvPolynomial_fin_two_rat :
    Nontrivial (MvPolynomial (Fin 2) ℚ) ∧
      Algebra.IsSmoothAffineSurface ℚ (MvPolynomial (Fin 2) ℚ) ∧
      Algebra.HasTrivialUnits ℚ (MvPolynomial (Fin 2) ℚ) ∧
      IsA1Contractible (ofAffine (k := ℚ) (A := MvPolynomial (Fin 2) ℚ)) := by
  have hA1 := isA1Contractible_ofAffine_mvPolynomial ℚ 2
  refine ⟨inferInstance, ⟨inferInstance, inferInstance, inferInstance, ?_⟩,
    hA1.hasTrivialUnits_ofAffine, hA1⟩
  rw [MvPolynomial.trdeg_of_isDomain]; simp

end AffineAndInterfaces

end AlgebraicGeometry.SmoothOver
