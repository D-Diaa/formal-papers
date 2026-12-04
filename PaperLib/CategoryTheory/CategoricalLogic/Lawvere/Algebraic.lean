module

public import PaperLib.CategoryTheory.CategoricalLogic.Lawvere.Basic
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.FreeAlgebra

import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Ring.FilteredColimits

/-!
# Algebraic Lawvere Theories for Groups and Rings

Formalization of the free-forgetful adjunction for `RingCat`, the finitary Kleisli Lawvere
theories `grpLawvereTheory` and `ringLawvereTheory`, terminal and binary power product cones in a
Lawvere theory, and the canonical group and ring operations and equational diagrams inside
`grpLawvereTheory.L` and `ringLawvereTheory.L`.

## Main declarations

- `PaperLib.CategoryTheory.freeRingFunctor`, `PaperLib.CategoryTheory.freeRingAdj`,
  `PaperLib.CategoryTheory.grpMonad`, `PaperLib.CategoryTheory.ringMonad`,
  `PaperLib.CategoryTheory.grpLawvereTheory`, `PaperLib.CategoryTheory.ringLawvereTheory`,
  `PaperLib.CategoryTheory.isFinitary_grpLawvereTheory`,
  `PaperLib.CategoryTheory.isFinitary_ringLawvereTheory`.
- `PaperLib.CategoryTheory.LawvereTheory.isTerminalPowerPEmpty`,
  `PaperLib.CategoryTheory.LawvereTheory.powerBoolFan`,
  `PaperLib.CategoryTheory.LawvereTheory.isLimitPowerBoolFan`,
  `PaperLib.CategoryTheory.LawvereTheory.kleisliTheoryOp`,
  `PaperLib.CategoryTheory.LawvereTheory.kleisliDistOp`.
- `PaperLib.CategoryTheory.grpLawvereTheory.op`, `PaperLib.CategoryTheory.grpLawvereTheory.distOp`,
  `PaperLib.CategoryTheory.grpTheoryOne`, `PaperLib.CategoryTheory.grpTheoryInv`,
  `PaperLib.CategoryTheory.grpTheoryMul`, and the five group diagram theorems
  `grpTheoryOne_mul`, `grpTheoryMul_one`, `grpTheoryInv_mul_cancel`, `grpTheoryMul_inv_cancel`,
  `grpTheoryMul_assoc`.
- `PaperLib.CategoryTheory.ringLawvereTheory.op`,
  `PaperLib.CategoryTheory.ringLawvereTheory.distOp`, `PaperLib.CategoryTheory.ringTheoryZero`,
  `PaperLib.CategoryTheory.ringTheoryOne`, `PaperLib.CategoryTheory.ringTheoryNeg`,
  `PaperLib.CategoryTheory.ringTheoryAdd`, `PaperLib.CategoryTheory.ringTheoryMul`, and the twelve
  ring diagram theorems `ringTheoryZero_add` through `ringTheoryAdd_mul`.

## References

- F. W. Lawvere, *Functorial Semantics of Algebraic Theories*, PNAS 50 (1963), 869–872.
- J. Adámek, J. Rosický, and E. M. Vitale, *Algebraic Theories*, Cambridge Univ. Press, 2010.
- F. Borceux, *Handbook of Categorical Algebra*, Vol. 2, Cambridge Univ. Press, 1994.
-/

public section

open CategoryTheory Limits Opposite

namespace PaperLib.CategoryTheory

universe w v u

section FreeRingAndKleisliTheories

private lemma freeAlgebra_ringCat_hom_ext {X : Type u} {R : RingCat.{u}}
    {f g : RingCat.of (FreeAlgebra ℤ X) ⟶ R}
    (h : ∀ x : X, f (FreeAlgebra.ι ℤ x) = g (FreeAlgebra.ι ℤ x)) : f = g := by
  apply RingCat.hom_ext; apply RingHom.toIntAlgHom_injective; apply FreeAlgebra.hom_ext
  exact funext h

/-- The free ring functor `Type u ⥤ RingCat.{u}` sending `X` to `FreeAlgebra ℤ X`. -/
@[expose] noncomputable def freeRingFunctor : Type u ⥤ RingCat.{u} where
  obj X := RingCat.of (FreeAlgebra ℤ X)
  map f := RingCat.ofHom (FreeAlgebra.lift ℤ (FreeAlgebra.ι ℤ ∘ f)).toRingHom
  map_id X := by
    exact freeAlgebra_ringCat_hom_ext fun x ↦ by
      change (FreeAlgebra.lift ℤ (FreeAlgebra.ι ℤ ∘ 𝟙 X)) (FreeAlgebra.ι ℤ x) =
        RingHom.id (FreeAlgebra ℤ X) (FreeAlgebra.ι ℤ x)
      simp
  map_comp f g := by
    exact freeAlgebra_ringCat_hom_ext fun x ↦ by
      change (FreeAlgebra.lift ℤ (FreeAlgebra.ι ℤ ∘ (f ≫ g))) (FreeAlgebra.ι ℤ x) =
        (FreeAlgebra.lift ℤ (FreeAlgebra.ι ℤ ∘ g))
          ((FreeAlgebra.lift ℤ (FreeAlgebra.ι ℤ ∘ f)) (FreeAlgebra.ι ℤ x))
      simp

/-- Object action of `freeRingFunctor`. -/
@[simp, grind =] lemma freeRingFunctor_obj (X : Type u) :
    freeRingFunctor.obj X = RingCat.of (FreeAlgebra ℤ X) := rfl

/-- Action of `freeRingFunctor.map f` on generators `FreeAlgebra.ι ℤ x`. -/
lemma freeRingFunctor_map_ι {X Y : Type u} (f : X ⟶ Y) (x : X) :
    freeRingFunctor.map f (FreeAlgebra.ι ℤ x) = FreeAlgebra.ι ℤ (f x) := by
  change (FreeAlgebra.lift ℤ (FreeAlgebra.ι ℤ ∘ f)) (FreeAlgebra.ι ℤ x) = _; simp

/-- The free-forgetful adjunction `freeRingFunctor ⊣ forget RingCat.{u}`. -/
@[expose] noncomputable def freeRingAdj : freeRingFunctor.{u} ⊣ forget RingCat.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv X R :=
        let _ : Algebra ℤ R := Ring.toIntAlgebra R
        { toFun := fun φ ↦ ↾fun x ↦ φ (FreeAlgebra.ι ℤ x)
          invFun := fun f ↦ RingCat.ofHom (FreeAlgebra.lift ℤ f).toRingHom
          left_inv := fun φ ↦ by
            exact freeAlgebra_ringCat_hom_ext fun x ↦ by
              change (FreeAlgebra.lift ℤ fun x ↦ φ (FreeAlgebra.ι ℤ x)) (FreeAlgebra.ι ℤ x) = _
              simp; rfl
          right_inv := fun f ↦ by ext x; exact FreeAlgebra.lift_ι_apply _ x }
      homEquiv_naturality_left_symm := fun {X X' R} f g ↦ by
        let _ : Algebra ℤ R := Ring.toIntAlgebra R
        exact freeAlgebra_ringCat_hom_ext fun x ↦ by
          change (FreeAlgebra.lift ℤ (f ≫ g)) (FreeAlgebra.ι ℤ x) =
            (FreeAlgebra.lift ℤ g)
              ((FreeAlgebra.lift ℤ (FreeAlgebra.ι ℤ ∘ f)) (FreeAlgebra.ι ℤ x)); simp
      homEquiv_naturality_right := fun {X R S} f g ↦ by ext x; rfl }

/-- Unit of `freeRingAdj` evaluates to `FreeAlgebra.ι ℤ`. -/
lemma freeRingAdj_unit_app_apply (X : Type u) (x : X) :
    freeRingAdj.unit.app X x = FreeAlgebra.ι ℤ x := rfl

/-- Counit of `freeRingAdj` evaluates `FreeAlgebra.ι ℤ r` to `r`. -/
lemma freeRingAdj_counit_app_ι (R : RingCat.{u}) (r : R) :
    freeRingAdj.counit.app R (FreeAlgebra.ι ℤ r) = r := by
  let _ : Algebra ℤ R := Ring.toIntAlgebra R; exact FreeAlgebra.lift_ι_apply _ r

/-- The free-group monad on `Type u` induced by `GrpCat.adj.{u}`. -/
noncomputable abbrev grpMonad : Monad (Type u) := GrpCat.adj.{u}.toMonad

/-- Definitional unfolding of `grpMonad`. -/
lemma grpMonad_def : grpMonad.{u} = GrpCat.adj.{u}.toMonad := rfl

/-- The free-ring monad on `Type u` induced by `freeRingAdj.{u}`. -/
noncomputable abbrev ringMonad : Monad (Type u) := freeRingAdj.{u}.toMonad

/-- Definitional unfolding of `ringMonad`. -/
lemma ringMonad_def : ringMonad.{u} = freeRingAdj.{u}.toMonad := rfl

/-- Unit evaluation of `grpMonad`. -/
lemma grpMonad_η_app_apply (X : Type u) (x : X) :
    grpMonad.η.app X x = FreeGroup.of x := rfl

/-- Multiplication evaluation of `grpMonad`. -/
lemma grpMonad_μ_app_apply (X : Type u) (t : FreeGroup (FreeGroup X)) :
    grpMonad.μ.app X t = FreeGroup.lift id t := rfl

/-- Functorial action of `grpMonad`. -/
@[grind =] lemma grpMonad_map_apply {X Y : Type u} (f : X ⟶ Y) (t : FreeGroup X) :
    grpMonad.map f t = FreeGroup.map f t := rfl

/-- Unit evaluation of `ringMonad`. -/
lemma ringMonad_η_app_apply (X : Type u) (x : X) :
    ringMonad.η.app X x = FreeAlgebra.ι ℤ x := rfl

/-- Multiplication evaluation of `ringMonad`. -/
lemma ringMonad_μ_app_apply (X : Type u) (t : FreeAlgebra ℤ (FreeAlgebra ℤ X)) :
    ringMonad.μ.app X t = FreeAlgebra.lift ℤ id t := rfl

/-- Functorial action of `ringMonad`. -/
@[grind =] lemma ringMonad_map_apply {X Y : Type u} (f : X ⟶ Y) (t : FreeAlgebra ℤ X) :
    ringMonad.map f t = FreeAlgebra.lift ℤ (FreeAlgebra.ι ℤ ∘ f) t := rfl

/-- The Kleisli Lawvere theory of groups `Monad.toLawvereTheory grpMonad.{u}`. -/
noncomputable abbrev grpLawvereTheory : LawvereTheory.{u, u, u + 1} :=
  Monad.toLawvereTheory grpMonad.{u}

/-- Definitional unfolding of `grpLawvereTheory`. -/
lemma grpLawvereTheory_def : grpLawvereTheory.{u} = Monad.toLawvereTheory grpMonad.{u} := rfl

/-- The Kleisli Lawvere theory of rings `Monad.toLawvereTheory ringMonad.{u}`. -/
noncomputable abbrev ringLawvereTheory : LawvereTheory.{u, u, u + 1} :=
  Monad.toLawvereTheory ringMonad.{u}

/-- Definitional unfolding of `ringLawvereTheory`. -/
lemma ringLawvereTheory_def : ringLawvereTheory.{u} = Monad.toLawvereTheory ringMonad.{u} := rfl

private lemma isFinitary_adj_toLawvereTheory {D : Type*} [Category.{u} D] {F : Type u ⥤ D}
    {U : D ⥤ Type u} (adj : F ⊣ U) [Limits.PreservesFilteredColimits U] :
    (Monad.toLawvereTheory adj.toMonad).IsFinitary := by
  rw [Monad.isFinitary_toLawvereTheory_iff_preservesFilteredColimits]
  have : Limits.PreservesColimitsOfSize.{u, u} F := adj.leftAdjoint_preservesColimits
  have : Limits.PreservesFilteredColimits F := inferInstance
  exact Limits.comp_preservesFilteredColimits F U

/-- The Lawvere theory of groups `grpLawvereTheory` is finitary. -/
theorem isFinitary_grpLawvereTheory : grpLawvereTheory.{u}.IsFinitary :=
  isFinitary_adj_toLawvereTheory GrpCat.adj.{u}

/-- The Lawvere theory of rings `ringLawvereTheory` is finitary. -/
theorem isFinitary_ringLawvereTheory : ringLawvereTheory.{u}.IsFinitary :=
  isFinitary_adj_toLawvereTheory freeRingAdj.{u}

end FreeRingAndKleisliTheories

section StructuralDiagrams

namespace LawvereTheory

/-- The empty power `T.power PEmpty.{w + 1}` is a terminal object in `T.L`. -/
@[expose] noncomputable def isTerminalPowerPEmpty (T : LawvereTheory.{w, v, u}) :
    Limits.IsTerminal (T.power PEmpty.{w + 1}) :=
  Limits.IsTerminal.ofUniqueHom
    (fun _ ↦ Limits.Pi.lift fun e ↦ e.elim) (fun _ _ ↦ Limits.Pi.hom_ext _ _ fun e ↦ e.elim)

/-- Binary product fan with apex `T.power (ULift.{w} Bool)` and projections at `false`, `true`. -/
noncomputable abbrev powerBoolFan (T : LawvereTheory.{w, v, u}) :
    Limits.BinaryFan T.distinguished T.distinguished :=
  Limits.BinaryFan.mk
    (Limits.Pi.π (fun _ : ULift.{w} Bool ↦ T.distinguished) (ULift.up false))
    (Limits.Pi.π (fun _ : ULift.{w} Bool ↦ T.distinguished) (ULift.up true))

/-- Apex of `T.powerBoolFan` is `T.power (ULift.{w} Bool)`. -/
lemma powerBoolFan_pt (T : LawvereTheory.{w, v, u}) :
    T.powerBoolFan.pt = T.power (ULift.{w} Bool) := rfl

/-- First projection of `T.powerBoolFan`. -/
@[grind =] lemma powerBoolFan_fst (T : LawvereTheory.{w, v, u}) :
    T.powerBoolFan.fst =
      Limits.Pi.π (fun _ : ULift.{w} Bool ↦ T.distinguished) (ULift.up false) := rfl

/-- Second projection of `T.powerBoolFan`. -/
@[grind =] lemma powerBoolFan_snd (T : LawvereTheory.{w, v, u}) :
    T.powerBoolFan.snd =
      Limits.Pi.π (fun _ : ULift.{w} Bool ↦ T.distinguished) (ULift.up true) := rfl

/-- `T.powerBoolFan` is a limit binary fan in `T.L`. -/
@[expose] noncomputable def isLimitPowerBoolFan (T : LawvereTheory.{w, v, u}) :
    Limits.IsLimit T.powerBoolFan :=
  Limits.BinaryFan.IsLimit.mk T.powerBoolFan
    (fun f g ↦ Limits.Pi.lift fun b ↦ Bool.casesOn b.down f g)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun _ _ m _ _ ↦ @Limits.Pi.hom_ext _ _ _ (fun _ : ULift.{w} Bool ↦ T.distinguished) _ _ m _
      fun ⟨b⟩ ↦ by cases b <;> simpa using ‹_›)

/-- Lift evaluation of `T.isLimitPowerBoolFan` on a binary fan. -/
@[simp, grind =] lemma isLimitPowerBoolFan_lift (T : LawvereTheory.{w, v, u}) {X : T.L}
    (f g : X ⟶ T.distinguished) :
    T.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk f g) =
      Limits.Pi.lift fun b ↦ Bool.casesOn b.down f g := rfl

/-- The `I`-ary operation
`(Monad.toLawvereTheory M).power I ⟶ (Monad.toLawvereTheory M).distinguished`
represented by `w : M.obj I`. -/
@[expose] protected noncomputable def kleisliTheoryOp (M : Monad (Type u)) {I : Type u}
    (w : M.obj I) :
    (Monad.toLawvereTheory M).power I ⟶ (Monad.toLawvereTheory M).distinguished :=
  (Monad.kleisliPowerIso M I).inv ≫
    Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ w⟩ : Kleisli.mk M PUnit ⟶ Kleisli.mk M I)

/-- Definitional unfolding of `LawvereTheory.kleisliTheoryOp`. -/
lemma kleisliTheoryOp_def (M : Monad (Type u)) {I : Type u} (w : M.obj I) :
    LawvereTheory.kleisliTheoryOp M w = (Monad.kleisliPowerIso M I).inv ≫
      Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ w⟩ : Kleisli.mk M PUnit ⟶ Kleisli.mk M I) := rfl

/-- Composing `(Monad.kleisliPowerIso M I).hom` with `kleisliTheoryOp M w` yields
`op ⟨↾fun _ ↦ w⟩`. -/
protected lemma kleisliPowerIso_hom_comp_kleisliTheoryOp (M : Monad (Type u)) {I : Type u}
    (w : M.obj I) :
    (Monad.kleisliPowerIso M I).hom ≫ LawvereTheory.kleisliTheoryOp M w =
      Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ w⟩ : Kleisli.mk M PUnit ⟶ Kleisli.mk M I) := by
  rw [LawvereTheory.kleisliTheoryOp, Iso.hom_inv_id_assoc]

/-- The unary operation
`(Monad.toLawvereTheory M).distinguished ⟶ (Monad.toLawvereTheory M).distinguished`
represented by `w : M.obj PUnit.{u + 1}`. -/
@[expose] protected noncomputable def kleisliDistOp (M : Monad (Type u))
    (w : M.obj PUnit.{u + 1}) :
    (Monad.toLawvereTheory M).distinguished ⟶ (Monad.toLawvereTheory M).distinguished :=
  Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ w⟩ : Kleisli.mk M PUnit ⟶ Kleisli.mk M PUnit)

/-- Definitional unfolding of `LawvereTheory.kleisliDistOp`. -/
lemma kleisliDistOp_def (M : Monad (Type u)) (w : M.obj PUnit.{u + 1}) :
    LawvereTheory.kleisliDistOp M w =
      Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ w⟩ : Kleisli.mk M PUnit ⟶ Kleisli.mk M PUnit) :=
  rfl

end LawvereTheory

open LawvereTheory (kleisliTheoryOp kleisliDistOp)

private lemma kleisliTheoryOp_pi (M : Monad (Type u)) {I : Type u} (i : I) :
    Limits.Pi.π (fun _ : I ↦ (Monad.toLawvereTheory M).distinguished) i =
      kleisliTheoryOp M (M.η.app I i) := by
  rw [LawvereTheory.kleisliTheoryOp, ← Monad.kleisliPowerIso_inv_comp_proj M I i]; congr 1

private lemma kleisliDistOp_id (M : Monad (Type u)) :
    𝟙 (Monad.toLawvereTheory M).distinguished =
      kleisliDistOp M (M.η.app PUnit.{u + 1} PUnit.unit) := by
  apply Quiver.Hom.unop_inj; apply Kleisli.hom_ext; ext ⟨⟩; rfl

private lemma kleisliPowerIso_hom_comp_kleisliDistOp (M : Monad (Type u))
    (w : M.obj PUnit.{u + 1}) :
    (Monad.kleisliPowerIso M PUnit.{u + 1}).hom ≫ kleisliTheoryOp M w = kleisliDistOp M w :=
  LawvereTheory.kleisliPowerIso_hom_comp_kleisliTheoryOp M w

private lemma kleisliPowerLift_comp_kleisliTheoryOp (M : Monad (Type u)) {I J : Type u}
    (φ : J → M.obj I) (ψ : M.obj J) :
    Limits.Pi.lift (fun j ↦ kleisliTheoryOp M (φ j)) ≫ kleisliTheoryOp M ψ =
      kleisliTheoryOp M (M.μ.app I (M.map (↾φ) ψ)) := by
  have hmid : (Monad.kleisliPowerIso M I).hom ≫
        Limits.Pi.lift (fun j ↦ kleisliTheoryOp M (φ j)) ≫
        (Monad.kleisliPowerIso M J).inv =
      Quiver.Hom.op (⟨↾φ⟩ : Kleisli.mk M J ⟶ Kleisli.mk M I) := by
    refine (Monad.kleisliPowerIsLimit M J).hom_ext fun ⟨j⟩ ↦ ?_
    simp only [Monad.kleisliPowerFan_pt, Monad.kleisliPowerFan_π_app]
    rw [Category.assoc, Category.assoc, Monad.kleisliPowerIso_inv_comp_proj,
      Limits.Pi.lift_comp_π, LawvereTheory.kleisliTheoryOp, Iso.hom_inv_id_assoc]
    apply Quiver.Hom.unop_inj; apply Kleisli.hom_ext; ext ⟨⟩
    change φ j = M.μ.app I (M.map (↾φ) (M.η.app J j))
    have hn := ConcreteCategory.congr_hom (M.η.naturality (↾φ)) j
    have hlu := ConcreteCategory.congr_hom (M.left_unit I) (φ j)
    dsimp at hn hlu; rw [← hn, hlu]
  calc Limits.Pi.lift (fun j ↦ kleisliTheoryOp M (φ j)) ≫ kleisliTheoryOp M ψ
      = (Monad.kleisliPowerIso M I).inv ≫ ((Monad.kleisliPowerIso M I).hom ≫
          Limits.Pi.lift (fun j ↦ kleisliTheoryOp M (φ j)) ≫
          (Monad.kleisliPowerIso M J).inv) ≫
          Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ ψ⟩ : Kleisli.mk M PUnit ⟶ Kleisli.mk M J) := by
        simp [kleisliTheoryOp, Category.assoc]
    _ = (Monad.kleisliPowerIso M I).inv ≫
          Quiver.Hom.op (⟨↾φ⟩ : Kleisli.mk M J ⟶ Kleisli.mk M I) ≫
          Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ ψ⟩ :
            Kleisli.mk M PUnit ⟶ Kleisli.mk M J) := by rw [hmid]
    _ = kleisliTheoryOp M (M.μ.app I (M.map (↾φ) ψ)) := by congr 1

private lemma kleisliDistLift_comp_kleisliTheoryOp (M : Monad (Type u)) {J : Type u}
    (φ : J → M.obj PUnit.{u + 1}) (ψ : M.obj J) :
    Limits.Pi.lift (fun j ↦ kleisliDistOp M (φ j)) ≫ kleisliTheoryOp M ψ =
      kleisliDistOp M (M.μ.app PUnit.{u + 1} (M.map (↾φ) ψ)) := by
  have hlift : Limits.Pi.lift (fun j ↦ kleisliDistOp M (φ j)) =
      (Monad.kleisliPowerIso M PUnit.{u + 1}).hom ≫
        Limits.Pi.lift (fun j ↦ kleisliTheoryOp M (φ j)) := by
    refine Limits.Pi.hom_ext _ _ fun j ↦ ?_
    rw [Limits.Pi.lift_comp_π, Category.assoc, Limits.Pi.lift_comp_π,
      kleisliPowerIso_hom_comp_kleisliDistOp]
  rw [hlift, Category.assoc, kleisliPowerLift_comp_kleisliTheoryOp,
    kleisliPowerIso_hom_comp_kleisliDistOp]

private lemma kleisliFromPEmpty_dist_comp_op (M : Monad (Type u)) (w₀ : M.obj PEmpty.{u + 1}) :
    (Monad.toLawvereTheory M).isTerminalPowerPEmpty.from
          (Monad.toLawvereTheory M).distinguished ≫
        kleisliTheoryOp M w₀ =
      kleisliDistOp M (M.μ.app PUnit.{u + 1} (M.map (↾PEmpty.elim) w₀)) := by
  have hfrom : (Monad.toLawvereTheory M).isTerminalPowerPEmpty.from
        (Monad.toLawvereTheory M).distinguished =
      Quiver.Hom.op (⟨↾PEmpty.elim⟩ : Kleisli.mk M PEmpty.{u + 1} ⟶ Kleisli.mk M PUnit) ≫
        (Monad.kleisliPowerIso M PEmpty.{u + 1}).hom :=
    (Monad.toLawvereTheory M).isTerminalPowerPEmpty.hom_ext _ _
  rw [hfrom, kleisliTheoryOp]; simp only [Category.assoc, Iso.hom_inv_id_assoc]
  apply Quiver.Hom.unop_inj; apply Kleisli.hom_ext; ext ⟨⟩; rfl

/-- Canonical `I`-ary operation `grpLawvereTheory.power I ⟶ grpLawvereTheory.distinguished`
represented by a word `w : FreeGroup I`. -/
@[expose] protected noncomputable def grpLawvereTheory.op (I : Type u) (w : FreeGroup I) :
    grpLawvereTheory.{u}.power I ⟶ grpLawvereTheory.{u}.distinguished :=
  kleisliTheoryOp grpMonad w

/-- Definitional unfolding of `grpLawvereTheory.op`. -/
lemma grpLawvereTheory.op_def (I : Type u) (w : FreeGroup I) :
    grpLawvereTheory.op I w = kleisliTheoryOp grpMonad w := rfl

/-- Canonical unary operation `grpLawvereTheory.distinguished ⟶ grpLawvereTheory.distinguished`
represented by `w : FreeGroup PUnit.{u + 1}`. -/
@[expose] protected noncomputable def grpLawvereTheory.distOp (w : FreeGroup PUnit.{u + 1}) :
    grpLawvereTheory.{u}.distinguished ⟶ grpLawvereTheory.{u}.distinguished :=
  kleisliDistOp grpMonad w

/-- Definitional unfolding of `grpLawvereTheory.distOp`. -/
lemma grpLawvereTheory.distOp_def (w : FreeGroup PUnit.{u + 1}) :
    grpLawvereTheory.distOp w = kleisliDistOp grpMonad w := rfl

/-- The group identity operation `1 : D^0 ⟶ D` in `grpLawvereTheory.L`. -/
@[expose] noncomputable def grpTheoryOne :
    grpLawvereTheory.{u}.power PEmpty.{u + 1} ⟶ grpLawvereTheory.{u}.distinguished :=
  grpLawvereTheory.op PEmpty.{u + 1} 1

/-- Definitional unfolding of `grpTheoryOne`. -/
lemma grpTheoryOne_def :
    grpTheoryOne.{u} = grpLawvereTheory.op PEmpty.{u + 1} 1 := rfl

/-- The group inversion operation `⁻¹ : D ⟶ D` in `grpLawvereTheory.L`. -/
@[expose] noncomputable def grpTheoryInv :
    grpLawvereTheory.{u}.distinguished ⟶ grpLawvereTheory.{u}.distinguished :=
  grpLawvereTheory.distOp (FreeGroup.of PUnit.unit)⁻¹

/-- Definitional unfolding of `grpTheoryInv`. -/
lemma grpTheoryInv_def :
    grpTheoryInv.{u} = grpLawvereTheory.distOp (FreeGroup.of PUnit.unit)⁻¹ := rfl

/-- The group multiplication operation `* : D^2 ⟶ D` in `grpLawvereTheory.L`. -/
@[expose] noncomputable def grpTheoryMul :
    grpLawvereTheory.{u}.power (ULift.{u} Bool) ⟶ grpLawvereTheory.{u}.distinguished :=
  grpLawvereTheory.op (ULift.{u} Bool)
    (FreeGroup.of (ULift.up false) * FreeGroup.of (ULift.up true))

/-- Definitional unfolding of `grpTheoryMul`. -/
lemma grpTheoryMul_def :
    grpTheoryMul.{u} = grpLawvereTheory.op (ULift.{u} Bool)
      (FreeGroup.of (ULift.up false) * FreeGroup.of (ULift.up true)) := rfl

private lemma kleisli_dist_bin (M : Monad (Type u)) (u v : M.obj PUnit.{u + 1})
    (wop : M.obj (ULift.{u} Bool)) :
    (Monad.toLawvereTheory M).isLimitPowerBoolFan.lift
        (Limits.BinaryFan.mk (kleisliDistOp M u) (kleisliDistOp M v)) ≫ kleisliTheoryOp M wop =
      kleisliDistOp M (M.μ.app PUnit.{u + 1}
        (M.map (↾fun b : ULift.{u} Bool ↦ Bool.casesOn b.down u v) wop)) := by
  rw [LawvereTheory.isLimitPowerBoolFan_lift]
  have heq : (fun b : ULift.{u} Bool ↦ Bool.casesOn b.down (kleisliDistOp M u)
      (kleisliDistOp M v)) = fun b ↦ kleisliDistOp M (Bool.casesOn b.down u v) := by
    funext ⟨b⟩; cases b <;> rfl
  rw [heq]; exact kleisliDistLift_comp_kleisliTheoryOp M _ wop

private lemma kleisli_power_bin (M : Monad (Type u)) {I : Type u} (u v : M.obj I)
    (wop : M.obj (ULift.{u} Bool)) :
    (Monad.toLawvereTheory M).isLimitPowerBoolFan.lift
        (Limits.BinaryFan.mk (kleisliTheoryOp M u) (kleisliTheoryOp M v)) ≫
        kleisliTheoryOp M wop =
      kleisliTheoryOp M (M.μ.app I
        (M.map (↾fun b : ULift.{u} Bool ↦ Bool.casesOn b.down u v) wop)) := by
  rw [LawvereTheory.isLimitPowerBoolFan_lift]
  have heq : (fun b : ULift.{u} Bool ↦ Bool.casesOn b.down (kleisliTheoryOp M u)
      (kleisliTheoryOp M v)) = fun b ↦ kleisliTheoryOp M (Bool.casesOn b.down u v) := by
    funext ⟨b⟩; cases b <;> rfl
  rw [heq]; exact kleisliPowerLift_comp_kleisliTheoryOp M _ wop

private lemma grp_μ_map_eq {I J : Type u} (φ : J → FreeGroup I) (ψ : FreeGroup J) :
    grpMonad.μ.app I (grpMonad.map (↾φ) ψ) = FreeGroup.lift φ ψ := by
  simp only [grpMonad_μ_app_apply, grpMonad_map_apply]
  have hcomp : (FreeGroup.lift id).comp (FreeGroup.map φ) = FreeGroup.lift φ :=
    FreeGroup.ext_hom _ _ fun j ↦ by simp
  exact congrArg (fun f : FreeGroup J →* FreeGroup I ↦ f ψ) hcomp

private lemma grpDistOp_id :
    𝟙 grpLawvereTheory.{u}.distinguished = grpLawvereTheory.distOp (FreeGroup.of PUnit.unit) :=
  kleisliDistOp_id grpMonad

private lemma grp_dist_bin (u v : FreeGroup PUnit.{u + 1}) :
    grpLawvereTheory.{u}.isLimitPowerBoolFan.lift
        (Limits.BinaryFan.mk (grpLawvereTheory.distOp u) (grpLawvereTheory.distOp v)) ≫
        grpTheoryMul = grpLawvereTheory.distOp (u * v) := by
  have h1 := kleisli_dist_bin grpMonad (u : grpMonad.obj PUnit.{u + 1}) v
    (FreeGroup.of (ULift.up false) * FreeGroup.of (ULift.up true))
  have h2 := grp_μ_map_eq (fun b : ULift.{u} Bool ↦ Bool.casesOn b.down u v)
    (FreeGroup.of (ULift.up false) * FreeGroup.of (ULift.up true))
  simp only [map_mul, FreeGroup.lift_apply_of] at h2
  exact h1.trans (congrArg grpLawvereTheory.distOp h2)

/-- Lifting two `grpLawvereTheory.op I` operations along `grpTheoryMul` multiplies the words. -/
protected lemma grpLawvereTheory.lift_op_mul {I : Type u} (u v : FreeGroup I) :
    grpLawvereTheory.{u}.isLimitPowerBoolFan.lift
        (Limits.BinaryFan.mk (grpLawvereTheory.op I u) (grpLawvereTheory.op I v)) ≫
        grpTheoryMul = grpLawvereTheory.op I (u * v) := by
  have h1 := kleisli_power_bin grpMonad (u : grpMonad.obj I) v
    (FreeGroup.of (ULift.up false) * FreeGroup.of (ULift.up true))
  have h2 := grp_μ_map_eq (fun b : ULift.{u} Bool ↦ Bool.casesOn b.down u v)
    (FreeGroup.of (ULift.up false) * FreeGroup.of (ULift.up true))
  simp only [map_mul, FreeGroup.lift_apply_of] at h2
  exact h1.trans (congrArg (grpLawvereTheory.op I) h2)

/-- Precomposing `grpTheoryOne` with the unique map from `op (Kleisli.mk grpMonad I)` to `⊤`
yields the Kleisli constant `1 : FreeGroup I`. -/
protected lemma grpLawvereTheory.fromPEmpty_op_one (I : Type u) :
    grpLawvereTheory.{u}.isTerminalPowerPEmpty.from (op (Kleisli.mk grpMonad I)) ≫
        grpTheoryOne.{u} =
      Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ (1 : FreeGroup I)⟩ :
        Kleisli.mk grpMonad PUnit ⟶ Kleisli.mk grpMonad I) := by
  have hfrom : grpLawvereTheory.isTerminalPowerPEmpty.from (op (Kleisli.mk grpMonad I)) =
      Quiver.Hom.op (⟨↾PEmpty.elim⟩ :
        Kleisli.mk grpMonad PEmpty.{u + 1} ⟶ Kleisli.mk grpMonad I) ≫
        (Monad.kleisliPowerIso grpMonad PEmpty.{u + 1}).hom :=
    grpLawvereTheory.isTerminalPowerPEmpty.hom_ext _ _
  have hop : grpTheoryOne.{u} = (Monad.kleisliPowerIso grpMonad PEmpty.{u + 1}).inv ≫
      Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ (1 : FreeGroup PEmpty.{u + 1})⟩ :
        Kleisli.mk grpMonad PUnit ⟶ Kleisli.mk grpMonad PEmpty.{u + 1}) := rfl
  rw [hop, hfrom, Category.assoc, Iso.hom_inv_id_assoc]
  apply Quiver.Hom.unop_inj; apply Kleisli.hom_ext; ext ⟨⟩
  change FreeGroup.lift id (FreeGroup.map PEmpty.elim (1 : FreeGroup PEmpty.{u + 1})) =
    (1 : FreeGroup I)
  simp

private lemma kleisliFromPEmpty_grp :
    grpLawvereTheory.{u}.isTerminalPowerPEmpty.from grpLawvereTheory.{u}.distinguished ≫
        grpTheoryOne.{u} = grpLawvereTheory.distOp (1 : FreeGroup PUnit.{u + 1}) :=
  (kleisliFromPEmpty_dist_comp_op grpMonad (1 : FreeGroup PEmpty.{u + 1})).trans
    (congrArg grpLawvereTheory.distOp ((grp_μ_map_eq (↾PEmpty.elim) 1).trans
      (map_one (FreeGroup.lift (PEmpty.elim : PEmpty.{u + 1} → FreeGroup PUnit.{u + 1})))))

/-- Left-unit diagram identity `1 * x = x` in `grpLawvereTheory.L`. -/
theorem grpTheoryOne_mul :
    grpLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
      (grpLawvereTheory.{u}.isTerminalPowerPEmpty.from grpLawvereTheory.{u}.distinguished ≫
        grpTheoryOne) (𝟙 grpLawvereTheory.{u}.distinguished)) ≫ grpTheoryMul =
      𝟙 grpLawvereTheory.{u}.distinguished := by
  rw [kleisliFromPEmpty_grp, grpDistOp_id, grp_dist_bin, _root_.one_mul]

/-- Right-unit diagram identity `x * 1 = x` in `grpLawvereTheory.L`. -/
theorem grpTheoryMul_one :
    grpLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
      (𝟙 grpLawvereTheory.{u}.distinguished)
      (grpLawvereTheory.{u}.isTerminalPowerPEmpty.from grpLawvereTheory.{u}.distinguished ≫
        grpTheoryOne)) ≫ grpTheoryMul = 𝟙 grpLawvereTheory.{u}.distinguished := by
  rw [kleisliFromPEmpty_grp, grpDistOp_id, grp_dist_bin, _root_.mul_one]

/-- Left-inverse diagram identity `x⁻¹ * x = 1` in `grpLawvereTheory.L`. -/
theorem grpTheoryInv_mul_cancel :
    grpLawvereTheory.{u}.isLimitPowerBoolFan.lift
        (Limits.BinaryFan.mk grpTheoryInv (𝟙 grpLawvereTheory.{u}.distinguished)) ≫ grpTheoryMul =
      grpLawvereTheory.{u}.isTerminalPowerPEmpty.from grpLawvereTheory.{u}.distinguished ≫
        grpTheoryOne := by
  rw [kleisliFromPEmpty_grp, grpDistOp_id, grpTheoryInv, grp_dist_bin, _root_.inv_mul_cancel]

/-- Right-inverse diagram identity `x * x⁻¹ = 1` in `grpLawvereTheory.L`. -/
theorem grpTheoryMul_inv_cancel :
    grpLawvereTheory.{u}.isLimitPowerBoolFan.lift
        (Limits.BinaryFan.mk (𝟙 grpLawvereTheory.{u}.distinguished) grpTheoryInv) ≫ grpTheoryMul =
      grpLawvereTheory.{u}.isTerminalPowerPEmpty.from grpLawvereTheory.{u}.distinguished ≫
        grpTheoryOne := by
  rw [kleisliFromPEmpty_grp, grpDistOp_id, grpTheoryInv, grp_dist_bin, _root_.mul_inv_cancel]

/-- Associativity diagram identity `(x * y) * z = x * (y * z)` on the 3-power in
`grpLawvereTheory.L`. -/
theorem grpTheoryMul_assoc :
    let p : Fin 3 →
        (grpLawvereTheory.{u}.power (ULift.{u} (Fin 3)) ⟶ grpLawvereTheory.{u}.distinguished) :=
      fun i ↦ Limits.Pi.π _ (ULift.up i)
    grpLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
      (grpLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p 0) (p 1)) ≫
        grpTheoryMul) (p 2)) ≫ grpTheoryMul =
      grpLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p 0)
        (grpLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p 1) (p 2)) ≫
          grpTheoryMul)) ≫ grpTheoryMul := by
  intro p; have hp (i : Fin 3) : p i = grpLawvereTheory.op _ (FreeGroup.of (ULift.up i)) :=
    kleisliTheoryOp_pi grpMonad (ULift.up i)
  rw [hp 0, hp 1, hp 2, grpLawvereTheory.lift_op_mul, grpLawvereTheory.lift_op_mul,
    grpLawvereTheory.lift_op_mul, grpLawvereTheory.lift_op_mul, _root_.mul_assoc]

/-- Canonical `I`-ary operation `ringLawvereTheory.power I ⟶ ringLawvereTheory.distinguished`
represented by a noncommutative polynomial `w : FreeAlgebra ℤ I`. -/
@[expose] protected noncomputable def ringLawvereTheory.op (I : Type u) (w : FreeAlgebra ℤ I) :
    ringLawvereTheory.{u}.power I ⟶ ringLawvereTheory.{u}.distinguished :=
  kleisliTheoryOp ringMonad w

/-- Definitional unfolding of `ringLawvereTheory.op`. -/
lemma ringLawvereTheory.op_def (I : Type u) (w : FreeAlgebra ℤ I) :
    ringLawvereTheory.op I w = kleisliTheoryOp ringMonad w := rfl

/-- Canonical unary operation `ringLawvereTheory.distinguished ⟶ ringLawvereTheory.distinguished`
represented by `w : FreeAlgebra ℤ PUnit.{u + 1}`. -/
@[expose] protected noncomputable def ringLawvereTheory.distOp (w : FreeAlgebra ℤ PUnit.{u + 1}) :
    ringLawvereTheory.{u}.distinguished ⟶ ringLawvereTheory.{u}.distinguished :=
  kleisliDistOp ringMonad w

/-- Definitional unfolding of `ringLawvereTheory.distOp`. -/
lemma ringLawvereTheory.distOp_def (w : FreeAlgebra ℤ PUnit.{u + 1}) :
    ringLawvereTheory.distOp w = kleisliDistOp ringMonad w := rfl

/-- The additive identity operation `0 : D^0 ⟶ D` in `ringLawvereTheory.L`. -/
@[expose] noncomputable def ringTheoryZero :
    ringLawvereTheory.{u}.power PEmpty.{u + 1} ⟶ ringLawvereTheory.{u}.distinguished :=
  ringLawvereTheory.op PEmpty.{u + 1} 0

/-- Definitional unfolding of `ringTheoryZero`. -/
lemma ringTheoryZero_def :
    ringTheoryZero.{u} = ringLawvereTheory.op PEmpty.{u + 1} 0 := rfl

/-- The multiplicative identity operation `1 : D^0 ⟶ D` in `ringLawvereTheory.L`. -/
@[expose] noncomputable def ringTheoryOne :
    ringLawvereTheory.{u}.power PEmpty.{u + 1} ⟶ ringLawvereTheory.{u}.distinguished :=
  ringLawvereTheory.op PEmpty.{u + 1} 1

/-- Definitional unfolding of `ringTheoryOne`. -/
lemma ringTheoryOne_def :
    ringTheoryOne.{u} = ringLawvereTheory.op PEmpty.{u + 1} 1 := rfl

/-- The negation operation `- : D ⟶ D` in `ringLawvereTheory.L`. -/
@[expose] noncomputable def ringTheoryNeg :
    ringLawvereTheory.{u}.distinguished ⟶ ringLawvereTheory.{u}.distinguished :=
  ringLawvereTheory.distOp (-FreeAlgebra.ι ℤ PUnit.unit)

/-- Definitional unfolding of `ringTheoryNeg`. -/
lemma ringTheoryNeg_def :
    ringTheoryNeg.{u} = ringLawvereTheory.distOp (-FreeAlgebra.ι ℤ PUnit.unit) := rfl

/-- The addition operation `+ : D^2 ⟶ D` in `ringLawvereTheory.L`. -/
@[expose] noncomputable def ringTheoryAdd :
    ringLawvereTheory.{u}.power (ULift.{u} Bool) ⟶ ringLawvereTheory.{u}.distinguished :=
  ringLawvereTheory.op (ULift.{u} Bool)
    (FreeAlgebra.ι ℤ (ULift.up false) + FreeAlgebra.ι ℤ (ULift.up true))

/-- Definitional unfolding of `ringTheoryAdd`. -/
lemma ringTheoryAdd_def :
    ringTheoryAdd.{u} = ringLawvereTheory.op (ULift.{u} Bool)
      (FreeAlgebra.ι ℤ (ULift.up false) + FreeAlgebra.ι ℤ (ULift.up true)) := rfl

/-- The multiplication operation `* : D^2 ⟶ D` in `ringLawvereTheory.L`. -/
@[expose] noncomputable def ringTheoryMul :
    ringLawvereTheory.{u}.power (ULift.{u} Bool) ⟶ ringLawvereTheory.{u}.distinguished :=
  ringLawvereTheory.op (ULift.{u} Bool)
    (FreeAlgebra.ι ℤ (ULift.up false) * FreeAlgebra.ι ℤ (ULift.up true))

/-- Definitional unfolding of `ringTheoryMul`. -/
lemma ringTheoryMul_def :
    ringTheoryMul.{u} = ringLawvereTheory.op (ULift.{u} Bool)
      (FreeAlgebra.ι ℤ (ULift.up false) * FreeAlgebra.ι ℤ (ULift.up true)) := rfl

private lemma ring_μ_map_eq {I J : Type u} (φ : J → FreeAlgebra ℤ I) (ψ : FreeAlgebra ℤ J) :
    ringMonad.μ.app I (ringMonad.map (↾φ) ψ) = FreeAlgebra.lift ℤ φ ψ := by
  simp only [ringMonad_μ_app_apply, ringMonad_map_apply]
  have hcomp : (FreeAlgebra.lift ℤ (id : FreeAlgebra ℤ I → FreeAlgebra ℤ I)).comp
      (FreeAlgebra.lift ℤ (FreeAlgebra.ι ℤ ∘ φ)) = FreeAlgebra.lift ℤ φ := by
    apply FreeAlgebra.hom_ext; funext j; simp
  exact congrArg (fun f : FreeAlgebra ℤ J →ₐ[ℤ] FreeAlgebra ℤ I ↦ f ψ) hcomp

private lemma ringDistOp_id :
    𝟙 ringLawvereTheory.{u}.distinguished =
      ringLawvereTheory.distOp (FreeAlgebra.ι ℤ PUnit.unit) := kleisliDistOp_id ringMonad

private lemma kleisliFromPEmpty_ring (w₀ : FreeAlgebra ℤ PEmpty.{u + 1})
    (w₁ : FreeAlgebra ℤ PUnit.{u + 1}) (hw : FreeAlgebra.lift ℤ PEmpty.elim w₀ = w₁) :
    ringLawvereTheory.{u}.isTerminalPowerPEmpty.from ringLawvereTheory.{u}.distinguished ≫
        ringLawvereTheory.op PEmpty.{u + 1} w₀ = ringLawvereTheory.distOp w₁ :=
  (kleisliFromPEmpty_dist_comp_op ringMonad w₀).trans
    (congrArg ringLawvereTheory.distOp ((ring_μ_map_eq (↾PEmpty.elim) w₀).trans hw))

/-- Precomposing a nullary `ringLawvereTheory.op PEmpty w₀` with the terminal map from
`op (Kleisli.mk ringMonad I)` evaluates `w₀` in `FreeAlgebra ℤ I`. -/
protected lemma ringLawvereTheory.fromPEmpty_op (I : Type u)
    (w₀ : FreeAlgebra ℤ PEmpty.{u + 1}) (w : FreeAlgebra ℤ I)
    (hw : FreeAlgebra.lift ℤ PEmpty.elim w₀ = w) :
    ringLawvereTheory.{u}.isTerminalPowerPEmpty.from (op (Kleisli.mk ringMonad I)) ≫
        ringLawvereTheory.op PEmpty.{u + 1} w₀ =
      Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ w⟩ :
        Kleisli.mk ringMonad PUnit ⟶ Kleisli.mk ringMonad I) := by
  have hfrom : ringLawvereTheory.isTerminalPowerPEmpty.from (op (Kleisli.mk ringMonad I)) =
      Quiver.Hom.op (⟨↾PEmpty.elim⟩ :
        Kleisli.mk ringMonad PEmpty.{u + 1} ⟶ Kleisli.mk ringMonad I) ≫
        (Monad.kleisliPowerIso ringMonad PEmpty.{u + 1}).hom :=
    ringLawvereTheory.isTerminalPowerPEmpty.hom_ext _ _
  have hop : ringLawvereTheory.op PEmpty.{u + 1} w₀ =
      (Monad.kleisliPowerIso ringMonad PEmpty.{u + 1}).inv ≫
        Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ w₀⟩ :
          Kleisli.mk ringMonad PUnit ⟶ Kleisli.mk ringMonad PEmpty.{u + 1}) := rfl
  rw [hop, hfrom, Category.assoc, Iso.hom_inv_id_assoc]
  apply Quiver.Hom.unop_inj; apply Kleisli.hom_ext; ext ⟨⟩
  change FreeAlgebra.lift ℤ id (FreeAlgebra.lift ℤ (FreeAlgebra.ι ℤ ∘ PEmpty.elim) w₀) = w
  rw [← hw]
  change ((FreeAlgebra.lift ℤ id).comp (FreeAlgebra.lift ℤ (FreeAlgebra.ι ℤ ∘ PEmpty.elim))) w₀ =
    (FreeAlgebra.lift ℤ PEmpty.elim) w₀
  apply congrArg (fun φ : FreeAlgebra ℤ PEmpty.{u + 1} →ₐ[ℤ] FreeAlgebra ℤ I ↦ φ w₀)
  apply FreeAlgebra.hom_ext; funext e; exact e.elim

private lemma ring_dist_bin (u v : FreeAlgebra ℤ PUnit.{u + 1})
    (wop : FreeAlgebra ℤ (ULift.{u} Bool)) :
    ringLawvereTheory.{u}.isLimitPowerBoolFan.lift
        (Limits.BinaryFan.mk (ringLawvereTheory.distOp u) (ringLawvereTheory.distOp v)) ≫
        ringLawvereTheory.op (ULift.{u} Bool) wop =
      ringLawvereTheory.distOp
        (FreeAlgebra.lift ℤ (fun b : ULift.{u} Bool ↦ Bool.casesOn b.down u v) wop) :=
  (kleisli_dist_bin ringMonad u v wop).trans
    (congrArg ringLawvereTheory.distOp (ring_μ_map_eq _ wop))

private lemma ring_bin_comp_op {I : Type u} (u v : FreeAlgebra ℤ I)
    (wop : FreeAlgebra ℤ (ULift.{u} Bool)) :
    ringLawvereTheory.{u}.isLimitPowerBoolFan.lift
        (Limits.BinaryFan.mk (ringLawvereTheory.op I u) (ringLawvereTheory.op I v)) ≫
        ringLawvereTheory.op (ULift.{u} Bool) wop =
      ringLawvereTheory.op I
        (FreeAlgebra.lift ℤ (fun b : ULift.{u} Bool ↦ Bool.casesOn b.down u v) wop) :=
  (kleisli_power_bin ringMonad u v wop).trans
    (congrArg (ringLawvereTheory.op I) (ring_μ_map_eq _ wop))

/-- Lifting two `ringLawvereTheory.op I` operations along `ringTheoryAdd` adds the terms. -/
protected lemma ringLawvereTheory.lift_op_add {I : Type u} (u v : FreeAlgebra ℤ I) :
    ringLawvereTheory.{u}.isLimitPowerBoolFan.lift
        (Limits.BinaryFan.mk (ringLawvereTheory.op I u) (ringLawvereTheory.op I v)) ≫
        ringTheoryAdd = ringLawvereTheory.op I (u + v) := by
  rw [ringTheoryAdd, ring_bin_comp_op, map_add, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]

/-- Lifting two `ringLawvereTheory.op I` operations along `ringTheoryMul` multiplies the terms. -/
protected lemma ringLawvereTheory.lift_op_mul {I : Type u} (u v : FreeAlgebra ℤ I) :
    ringLawvereTheory.{u}.isLimitPowerBoolFan.lift
        (Limits.BinaryFan.mk (ringLawvereTheory.op I u) (ringLawvereTheory.op I v)) ≫
        ringTheoryMul = ringLawvereTheory.op I (u * v) := by
  rw [ringTheoryMul, ring_bin_comp_op, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]

/-- Left additive unit `0 + x = x` in `ringLawvereTheory.L`. -/
theorem ringTheoryZero_add :
    ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
      (ringLawvereTheory.{u}.isTerminalPowerPEmpty.from ringLawvereTheory.{u}.distinguished ≫
        ringTheoryZero) (𝟙 ringLawvereTheory.{u}.distinguished)) ≫ ringTheoryAdd =
      𝟙 ringLawvereTheory.{u}.distinguished := by
  rw [ringTheoryZero, kleisliFromPEmpty_ring 0 0 (map_zero _), ringDistOp_id, ringTheoryAdd,
    ring_dist_bin, map_add, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, _root_.zero_add]

/-- Right additive unit `x + 0 = x` in `ringLawvereTheory.L`. -/
theorem ringTheoryAdd_zero :
    ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
      (𝟙 ringLawvereTheory.{u}.distinguished)
      (ringLawvereTheory.{u}.isTerminalPowerPEmpty.from ringLawvereTheory.{u}.distinguished ≫
        ringTheoryZero)) ≫ ringTheoryAdd = 𝟙 ringLawvereTheory.{u}.distinguished := by
  rw [ringTheoryZero, kleisliFromPEmpty_ring 0 0 (map_zero _), ringDistOp_id, ringTheoryAdd,
    ring_dist_bin, map_add, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, _root_.add_zero]

/-- Left additive inverse `-x + x = 0` in `ringLawvereTheory.L`. -/
theorem ringTheoryNeg_add_cancel :
    ringLawvereTheory.{u}.isLimitPowerBoolFan.lift
        (Limits.BinaryFan.mk ringTheoryNeg (𝟙 ringLawvereTheory.{u}.distinguished)) ≫
        ringTheoryAdd =
      ringLawvereTheory.{u}.isTerminalPowerPEmpty.from ringLawvereTheory.{u}.distinguished ≫
        ringTheoryZero := by
  rw [ringTheoryZero, kleisliFromPEmpty_ring 0 0 (map_zero _), ringDistOp_id, ringTheoryNeg,
    ringTheoryAdd, ring_dist_bin, map_add, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]; simp

/-- Right additive inverse `x + (-x) = 0` in `ringLawvereTheory.L`. -/
theorem ringTheoryAdd_neg_cancel :
    ringLawvereTheory.{u}.isLimitPowerBoolFan.lift
        (Limits.BinaryFan.mk (𝟙 ringLawvereTheory.{u}.distinguished) ringTheoryNeg) ≫
        ringTheoryAdd =
      ringLawvereTheory.{u}.isTerminalPowerPEmpty.from ringLawvereTheory.{u}.distinguished ≫
        ringTheoryZero := by
  rw [ringTheoryZero, kleisliFromPEmpty_ring 0 0 (map_zero _), ringDistOp_id, ringTheoryNeg,
    ringTheoryAdd, ring_dist_bin, map_add, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]; simp

/-- Additive commutativity `x + y = y + x` on the 2-power in `ringLawvereTheory.L`. -/
theorem ringTheoryAdd_comm :
    let p : Bool →
        (ringLawvereTheory.{u}.power (ULift.{u} Bool) ⟶ ringLawvereTheory.{u}.distinguished) :=
      fun b ↦ Limits.Pi.π _ (ULift.up b)
    ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p false) (p true)) ≫
        ringTheoryAdd =
      ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p true) (p false)) ≫
        ringTheoryAdd := by
  intro p; have hp (b : Bool) : p b = ringLawvereTheory.op _ (FreeAlgebra.ι ℤ (ULift.up b)) :=
    kleisliTheoryOp_pi ringMonad (ULift.up b)
  rw [hp false, hp true, ringLawvereTheory.lift_op_add, ringLawvereTheory.lift_op_add,
    _root_.add_comm]

/-- Left multiplicative unit `1 * x = x` in `ringLawvereTheory.L`. -/
theorem ringTheoryOne_mul :
    ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
      (ringLawvereTheory.{u}.isTerminalPowerPEmpty.from ringLawvereTheory.{u}.distinguished ≫
        ringTheoryOne) (𝟙 ringLawvereTheory.{u}.distinguished)) ≫ ringTheoryMul =
      𝟙 ringLawvereTheory.{u}.distinguished := by
  rw [ringTheoryOne, kleisliFromPEmpty_ring 1 1 (map_one _), ringDistOp_id, ringTheoryMul,
    ring_dist_bin, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, _root_.one_mul]

/-- Right multiplicative unit `x * 1 = x` in `ringLawvereTheory.L`. -/
theorem ringTheoryMul_one :
    ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
      (𝟙 ringLawvereTheory.{u}.distinguished)
      (ringLawvereTheory.{u}.isTerminalPowerPEmpty.from ringLawvereTheory.{u}.distinguished ≫
        ringTheoryOne)) ≫ ringTheoryMul = 𝟙 ringLawvereTheory.{u}.distinguished := by
  rw [ringTheoryOne, kleisliFromPEmpty_ring 1 1 (map_one _), ringDistOp_id, ringTheoryMul,
    ring_dist_bin, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, _root_.mul_one]

/-- Left zero absorption `0 * x = 0` in `ringLawvereTheory.L`. -/
theorem ringTheoryZero_mul :
    ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
      (ringLawvereTheory.{u}.isTerminalPowerPEmpty.from ringLawvereTheory.{u}.distinguished ≫
        ringTheoryZero) (𝟙 ringLawvereTheory.{u}.distinguished)) ≫ ringTheoryMul =
      ringLawvereTheory.{u}.isTerminalPowerPEmpty.from ringLawvereTheory.{u}.distinguished ≫
        ringTheoryZero := by
  rw [ringTheoryZero, kleisliFromPEmpty_ring 0 0 (map_zero _), ringDistOp_id, ringTheoryMul,
    ring_dist_bin, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]; simp

/-- Right zero absorption `x * 0 = 0` in `ringLawvereTheory.L`. -/
theorem ringTheoryMul_zero :
    ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
      (𝟙 ringLawvereTheory.{u}.distinguished)
      (ringLawvereTheory.{u}.isTerminalPowerPEmpty.from ringLawvereTheory.{u}.distinguished ≫
        ringTheoryZero)) ≫ ringTheoryMul =
      ringLawvereTheory.{u}.isTerminalPowerPEmpty.from ringLawvereTheory.{u}.distinguished ≫
        ringTheoryZero := by
  rw [ringTheoryZero, kleisliFromPEmpty_ring 0 0 (map_zero _), ringDistOp_id, ringTheoryMul,
    ring_dist_bin, map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]; simp

/-- Additive associativity `(x + y) + z = x + (y + z)` on the 3-power in `ringLawvereTheory.L`. -/
theorem ringTheoryAdd_assoc :
    let p : Fin 3 →
        (ringLawvereTheory.{u}.power (ULift.{u} (Fin 3)) ⟶ ringLawvereTheory.{u}.distinguished) :=
      fun i ↦ Limits.Pi.π _ (ULift.up i)
    ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
      (ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p 0) (p 1)) ≫
        ringTheoryAdd) (p 2)) ≫ ringTheoryAdd =
      ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p 0)
        (ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p 1) (p 2)) ≫
          ringTheoryAdd)) ≫ ringTheoryAdd := by
  intro p; have hp (i : Fin 3) : p i = ringLawvereTheory.op _ (FreeAlgebra.ι ℤ (ULift.up i)) :=
    kleisliTheoryOp_pi ringMonad (ULift.up i)
  rw [hp 0, hp 1, hp 2, ringLawvereTheory.lift_op_add, ringLawvereTheory.lift_op_add,
    ringLawvereTheory.lift_op_add, ringLawvereTheory.lift_op_add, _root_.add_assoc]

/-- Multiplicative associativity `(x * y) * z = x * (y * z)` on the 3-power in
`ringLawvereTheory.L`. -/
theorem ringTheoryMul_assoc :
    let p : Fin 3 →
        (ringLawvereTheory.{u}.power (ULift.{u} (Fin 3)) ⟶ ringLawvereTheory.{u}.distinguished) :=
      fun i ↦ Limits.Pi.π _ (ULift.up i)
    ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
      (ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p 0) (p 1)) ≫
        ringTheoryMul) (p 2)) ≫ ringTheoryMul =
      ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p 0)
        (ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p 1) (p 2)) ≫
          ringTheoryMul)) ≫ ringTheoryMul := by
  intro p; have hp (i : Fin 3) : p i = ringLawvereTheory.op _ (FreeAlgebra.ι ℤ (ULift.up i)) :=
    kleisliTheoryOp_pi ringMonad (ULift.up i)
  rw [hp 0, hp 1, hp 2, ringLawvereTheory.lift_op_mul, ringLawvereTheory.lift_op_mul,
    ringLawvereTheory.lift_op_mul, ringLawvereTheory.lift_op_mul, _root_.mul_assoc]

/-- Left distributivity `x * (y + z) = x * y + x * z` on the 3-power in `ringLawvereTheory.L`. -/
theorem ringTheoryMul_add :
    let p : Fin 3 →
        (ringLawvereTheory.{u}.power (ULift.{u} (Fin 3)) ⟶ ringLawvereTheory.{u}.distinguished) :=
      fun i ↦ Limits.Pi.π _ (ULift.up i)
    ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p 0)
      (ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p 1) (p 2)) ≫
        ringTheoryAdd)) ≫ ringTheoryMul =
      ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
        (ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p 0) (p 1)) ≫
          ringTheoryMul)
        (ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p 0) (p 2)) ≫
          ringTheoryMul)) ≫ ringTheoryAdd := by
  intro p; have hp (i : Fin 3) : p i = ringLawvereTheory.op _ (FreeAlgebra.ι ℤ (ULift.up i)) :=
    kleisliTheoryOp_pi ringMonad (ULift.up i)
  conv_lhs =>
    rw [hp 0, hp 1, hp 2, ringLawvereTheory.lift_op_add, ringLawvereTheory.lift_op_mul]
  conv_rhs =>
    rw [hp 0, hp 1, hp 2, ringLawvereTheory.lift_op_mul, ringLawvereTheory.lift_op_mul,
      ringLawvereTheory.lift_op_add]
  exact congrArg (ringLawvereTheory.op (ULift.{u} (Fin 3)))
    (_root_.mul_add (FreeAlgebra.ι ℤ (ULift.up 0)) _ _)

/-- Right distributivity `(x + y) * z = x * z + y * z` on the 3-power in `ringLawvereTheory.L`. -/
theorem ringTheoryAdd_mul :
    let p : Fin 3 →
        (ringLawvereTheory.{u}.power (ULift.{u} (Fin 3)) ⟶ ringLawvereTheory.{u}.distinguished) :=
      fun i ↦ Limits.Pi.π _ (ULift.up i)
    ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
      (ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p 0) (p 1)) ≫
        ringTheoryAdd) (p 2)) ≫ ringTheoryMul =
      ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
        (ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p 0) (p 2)) ≫
          ringTheoryMul)
        (ringLawvereTheory.{u}.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p 1) (p 2)) ≫
          ringTheoryMul)) ≫ ringTheoryAdd := by
  intro p; have hp (i : Fin 3) : p i = ringLawvereTheory.op _ (FreeAlgebra.ι ℤ (ULift.up i)) :=
    kleisliTheoryOp_pi ringMonad (ULift.up i)
  conv_lhs =>
    rw [hp 0, hp 1, hp 2, ringLawvereTheory.lift_op_add, ringLawvereTheory.lift_op_mul]
  conv_rhs =>
    rw [hp 0, hp 1, hp 2, ringLawvereTheory.lift_op_mul, ringLawvereTheory.lift_op_mul,
      ringLawvereTheory.lift_op_add]
  exact congrArg (ringLawvereTheory.op (ULift.{u} (Fin 3)))
    (_root_.add_mul (FreeAlgebra.ι ℤ (ULift.up 0)) _ _)

end StructuralDiagrams

end PaperLib.CategoryTheory

end
