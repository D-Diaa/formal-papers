module

public import PaperLib.CategoryTheory.CategoricalLogic.Lawvere.GroupModels
public import Mathlib.Topology.Algebra.Ring.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Ring

/-!
# Ring Lawvere Models in Cartesian Monoidal and Topological Categories

Equivalence `ringLawvereTheory.{u}.Model C ≌ RingObjCat C` for any braided cartesian monoidal
category `C` with `u`-small products, topological ring bridges in `TopCat`, and the concrete
noncommutative topological model `Matrix (Fin 2) (Fin 2) ℝ`.

## Main declarations

- `PaperLib.CategoryTheory.ringLawvereModelEquivRingObj`,
  `PaperLib.CategoryTheory.ringLawvereModelEquivRingObjFunctorCompForget`,
  `PaperLib.CategoryTheory.ringLawvereModelEquivRingObjInverseCompEvalObj`: equivalence
  `ringLawvereTheory.{u}.Model C ≌ RingObjCat C` compatible with forgetful functors.
- `PaperLib.TopCat.instRingObjOf`, `PaperLib.TopCat.isRingHom_ofHom_of_continuous`,
  `PaperLib.TopCat.ringOfRingObjCat`, `PaperLib.TopCat.isTopologicalRingOfRingObjCat`,
  `PaperLib.CategoryTheory.ringLawvereTheory.topModelOfRing`,
  `PaperLib.CategoryTheory.ringLawvereTheory.exists_noncommutative_matrixTwo_topModel`: `TopCat`
  ring-object bridges and `Matrix (Fin 2) (Fin 2) ℝ` model.

## References

- F. W. Lawvere, *Functorial Semantics of Algebraic Theories*, PNAS 50 (1963), 869–872.
- J. Adámek, J. Rosický, and E. M. Vitale, *Algebraic Theories*, Cambridge Univ. Press, 2010.
- F. Borceux, *Handbook of Categorical Algebra: Volume 2, Categories and Structures*, Cambridge
  Univ. Press, 1994.
-/

public section

universe u v₁ u₁

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

namespace PaperLib.CategoryTheory

section RingCartesianEquivalence

open LawvereTheory

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- Internal ring-object structure induced on `M.obj.obj ringLawvereTheory.distinguished` by a
model `M`. -/
@[expose, instance_reducible]
protected noncomputable def ringLawvereTheory.modelToRingObj
    (M : ringLawvereTheory.{u}.Model C) :
    RingObj (M.obj.obj ringLawvereTheory.distinguished) :=
  let _ : AddGrpObj (M.obj.obj ringLawvereTheory.distinguished) :=
    { zero := (LawvereTheory.modelIsTerminalPEmpty M).from (𝟙_ C) ≫ M.obj.map ringTheoryZero
      add := LawvereTheory.modelBoolLift M (fst _ _) (snd _ _) ≫ M.obj.map ringTheoryAdd
      neg := M.obj.map ringTheoryNeg
      zero_add := LawvereTheory.model_bin_one_mul M ringTheoryZero ringTheoryAdd ringTheoryZero_add
      add_zero := LawvereTheory.model_bin_mul_one M ringTheoryZero ringTheoryAdd ringTheoryAdd_zero
      add_assoc := LawvereTheory.model_bin_assoc M ringTheoryAdd ringTheoryAdd_assoc
      left_neg := by
        have h := LawvereTheory.model_bin_inv M ringTheoryZero ringTheoryAdd ringTheoryNeg (𝟙 _)
          ringTheoryNeg_add_cancel
        rwa [M.obj.map_id] at h
      right_neg := by
        have h := LawvereTheory.model_bin_inv M ringTheoryZero ringTheoryAdd (𝟙 _) ringTheoryNeg
          ringTheoryAdd_neg_cancel
        rwa [M.obj.map_id] at h }
  let _ : MonObj (M.obj.obj ringLawvereTheory.distinguished) :=
    { one := (LawvereTheory.modelIsTerminalPEmpty M).from (𝟙_ C) ≫ M.obj.map ringTheoryOne
      mul := LawvereTheory.modelBoolLift M (fst _ _) (snd _ _) ≫ M.obj.map ringTheoryMul
      one_mul := LawvereTheory.model_bin_one_mul M ringTheoryOne ringTheoryMul ringTheoryOne_mul
      mul_one := LawvereTheory.model_bin_mul_one M ringTheoryOne ringTheoryMul ringTheoryMul_one
      mul_assoc := LawvereTheory.model_bin_assoc M ringTheoryMul ringTheoryMul_assoc }
  let X := M.obj.obj ringLawvereTheory.distinguished
  let hbin (Y : C) (op : ringLawvereTheory.{u}.power (ULift.{u} Bool) ⟶
      ringLawvereTheory.{u}.distinguished) (u v : Y ⟶ X) :
      lift u v ≫ LawvereTheory.modelBoolLift M (fst X X) (snd X X) ≫ M.obj.map op =
        LawvereTheory.modelBoolLift M u v ≫ M.obj.map op := by
    rw [← Category.assoc, LawvereTheory.comp_modelBoolLift, lift_fst, lift_snd]
  { add_comm := by
      let k := LawvereTheory.modelBoolLift M (fst X X) (snd X X)
      have hk0 : k ≫ M.obj.map (Limits.Pi.π _ (ULift.up false)) = fst X X :=
        LawvereTheory.modelBoolLift_fst M _ _
      have hk1 : k ≫ M.obj.map (Limits.Pi.π _ (ULift.up true)) = snd X X :=
        LawvereTheory.modelBoolLift_snd M _ _
      change (β_ X X).hom ≫ LawvereTheory.modelBoolLift M (fst X X) (snd X X) ≫
          M.obj.map ringTheoryAdd =
        LawvereTheory.modelBoolLift M (fst X X) (snd X X) ≫ M.obj.map ringTheoryAdd
      rw [← Category.assoc, LawvereTheory.comp_modelBoolLift, braiding_hom_fst,
        braiding_hom_snd, ← hk0, ← hk1]
      simp only [← LawvereTheory.comp_map_powerBoolLift M k, Category.assoc k, ← M.obj.map_comp]
      exact congrArg (k ≫ M.obj.map ·) ringTheoryAdd_comm.symm
    mul_add := (mul_add_iff X).2 fun Y a b c ↦ by
      let k := LawvereTheory.modelFin3Lift M a b c
      have hk0 : k ≫ M.obj.map (Limits.Pi.π _ (ULift.up 0)) = a :=
        LawvereTheory.modelFin3Lift_π M a b c 0
      have hk1 : k ≫ M.obj.map (Limits.Pi.π _ (ULift.up 1)) = b :=
        LawvereTheory.modelFin3Lift_π M a b c 1
      have hk2 : k ≫ M.obj.map (Limits.Pi.π _ (ULift.up 2)) = c :=
        LawvereTheory.modelFin3Lift_π M a b c 2
      change lift a (lift b c ≫ LawvereTheory.modelBoolLift M (fst X X) (snd X X) ≫
            M.obj.map ringTheoryAdd) ≫
          LawvereTheory.modelBoolLift M (fst X X) (snd X X) ≫ M.obj.map ringTheoryMul =
        lift (lift a b ≫ LawvereTheory.modelBoolLift M (fst X X) (snd X X) ≫
              M.obj.map ringTheoryMul)
            (lift a c ≫ LawvereTheory.modelBoolLift M (fst X X) (snd X X) ≫
              M.obj.map ringTheoryMul) ≫
          LawvereTheory.modelBoolLift M (fst X X) (snd X X) ≫ M.obj.map ringTheoryAdd
      simp only [hbin]; rw [← hk0, ← hk1, ← hk2]
      simp only [← LawvereTheory.comp_map_powerBoolLift M k, Category.assoc k, ← M.obj.map_comp]
      exact congrArg (k ≫ M.obj.map ·) ringTheoryMul_add
    add_mul := (add_mul_iff X).2 fun Y a b c ↦ by
      let k := LawvereTheory.modelFin3Lift M a b c
      have hk0 : k ≫ M.obj.map (Limits.Pi.π _ (ULift.up 0)) = a :=
        LawvereTheory.modelFin3Lift_π M a b c 0
      have hk1 : k ≫ M.obj.map (Limits.Pi.π _ (ULift.up 1)) = b :=
        LawvereTheory.modelFin3Lift_π M a b c 1
      have hk2 : k ≫ M.obj.map (Limits.Pi.π _ (ULift.up 2)) = c :=
        LawvereTheory.modelFin3Lift_π M a b c 2
      change lift (lift a b ≫ LawvereTheory.modelBoolLift M (fst X X) (snd X X) ≫
            M.obj.map ringTheoryAdd) c ≫
          LawvereTheory.modelBoolLift M (fst X X) (snd X X) ≫ M.obj.map ringTheoryMul =
        lift (lift a c ≫ LawvereTheory.modelBoolLift M (fst X X) (snd X X) ≫
              M.obj.map ringTheoryMul)
            (lift b c ≫ LawvereTheory.modelBoolLift M (fst X X) (snd X X) ≫
              M.obj.map ringTheoryMul) ≫
          LawvereTheory.modelBoolLift M (fst X X) (snd X X) ≫ M.obj.map ringTheoryAdd
      simp only [hbin]; rw [← hk0, ← hk1, ← hk2]
      simp only [← LawvereTheory.comp_map_powerBoolLift M k, Category.assoc k, ← M.obj.map_comp]
      exact congrArg (k ≫ M.obj.map ·) ringTheoryAdd_mul }

private lemma modelToRingHom {M₁ M₂ : ringLawvereTheory.{u}.Model C} (α : M₁ ⟶ M₂) :
    let _ := ringLawvereTheory.modelToRingObj M₁; let _ := ringLawvereTheory.modelToRingObj M₂
    IsRingHom (α.hom.app ringLawvereTheory.distinguished) :=
  let _ := ringLawvereTheory.modelToRingObj M₁; let _ := ringLawvereTheory.modelToRingObj M₂
  { zero_hom := LawvereTheory.model_hom_const α ringTheoryZero
    add_hom := LawvereTheory.model_hom_bin α ringTheoryAdd
    one_hom := LawvereTheory.model_hom_const α ringTheoryOne
    mul_hom := LawvereTheory.model_hom_bin α ringTheoryMul }

section
open scoped MonObj AddMonObj RingObj

private lemma freeAlgebra_lift_comp {Y' Y R : C} [RingObj R] (f : Y' ⟶ Y) {I : Type u}
    (g : I → (Y ⟶ R)) (t : FreeAlgebra ℤ I) :
    let _ := Ring.toIntAlgebra (Y ⟶ R); let _ := Ring.toIntAlgebra (Y' ⟶ R)
    f ≫ FreeAlgebra.lift ℤ g t = FreeAlgebra.lift ℤ (fun i ↦ f ≫ g i) t := by
  let _ := Ring.toIntAlgebra (Y ⟶ R); let _ := Ring.toIntAlgebra (Y' ⟶ R)
  let pre : (Y ⟶ R) →+* (Y' ⟶ R) :=
    { toFun := fun h ↦ f ≫ h, map_zero' := by simp [Hom.zero_def]
      map_one' := by simp [Hom.one_def]
      map_add' := fun a b ↦ AddMonObj.comp_add f a b
      map_mul' := fun a b ↦ MonObj.comp_mul f a b }
  have heq : pre.toIntAlgHom.comp (FreeAlgebra.lift ℤ g) = FreeAlgebra.lift ℤ (fun i ↦ f ≫ g i) :=
    FreeAlgebra.hom_ext (funext fun i ↦ by simp [pre])
  exact congrArg (fun φ : FreeAlgebra ℤ I →ₐ[ℤ] (Y' ⟶ R) ↦ φ t) heq

/-- Kleisli algebraic evaluation datum associated to an internal ring object `R : C`. -/
@[expose] protected noncomputable def ringLawvereTheory.ringObjToKleisliClone
    [Limits.HasProducts.{u} C] (R : C) [RingObj R] :
    LawvereTheory.KleisliClone ringMonad.{u} R where
  eval I t := let _ := Ring.toIntAlgebra ((∏ᶜ fun _ : I ↦ R) ⟶ R)
    FreeAlgebra.lift ℤ (fun i ↦ Limits.Pi.π (fun _ : I ↦ R) i) t
  eval_η I i := let _ := Ring.toIntAlgebra ((∏ᶜ fun _ : I ↦ R) ⟶ R)
    FreeAlgebra.lift_ι_apply _ i
  eval_bind I J φ ψ := by
    let _ := Ring.toIntAlgebra ((∏ᶜ fun _ : I ↦ R) ⟶ R)
    let _ := Ring.toIntAlgebra ((∏ᶜ fun _ : J ↦ R) ⟶ R)
    let φ' : J → FreeAlgebra ℤ I := φ
    let ψ' : FreeAlgebra ℤ J := ψ
    change Limits.Pi.lift (fun j ↦ FreeAlgebra.lift ℤ (fun i ↦ Limits.Pi.π (fun _ : I ↦ R) i)
        (φ' j)) ≫ FreeAlgebra.lift ℤ (fun j ↦ Limits.Pi.π (fun _ : J ↦ R) j) ψ' =
      FreeAlgebra.lift ℤ (fun i ↦ Limits.Pi.π (fun _ : I ↦ R) i)
        (FreeAlgebra.lift ℤ id (FreeAlgebra.lift ℤ (FreeAlgebra.ι ℤ ∘ (↾φ')) ψ'))
    rw [freeAlgebra_lift_comp]
    have hcomp : FreeAlgebra.lift ℤ (fun j ↦ Limits.Pi.lift (fun j' ↦ FreeAlgebra.lift ℤ
          (fun i ↦ Limits.Pi.π (fun _ : I ↦ R) i) (φ' j')) ≫ Limits.Pi.π (fun _ : J ↦ R) j) =
        (FreeAlgebra.lift ℤ (fun i ↦ Limits.Pi.π (fun _ : I ↦ R) i)).comp
          ((FreeAlgebra.lift ℤ id).comp (FreeAlgebra.lift ℤ (FreeAlgebra.ι ℤ ∘ (↾φ')))) := by
      apply FreeAlgebra.hom_ext; funext j; simp
    exact congrArg (fun f : FreeAlgebra ℤ J →ₐ[ℤ] ((∏ᶜ fun _ : I ↦ R) ⟶ R) ↦ f ψ') hcomp

private lemma ring_op_eq_hom [Limits.HasProducts.{u} C] (Mod : ringLawvereTheory.{u}.Model C)
    (I : Type u) (t : FreeAlgebra ℤ I) :
    let _ := ringLawvereTheory.modelToRingObj Mod
    let _ := Ring.toIntAlgebra ((∏ᶜ fun _ : I ↦ Mod.obj.obj ringLawvereTheory.distinguished) ⟶
      Mod.obj.obj ringLawvereTheory.distinguished)
    ((LawvereTheory.modelKleisliPowerLimit Mod I).conePointUniqueUpToIso
        (Limits.productIsProduct _)).hom ≫ FreeAlgebra.lift ℤ (fun i ↦ Limits.Pi.π _ i) t =
      Mod.obj.map (Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ t⟩ :
        Kleisli.mk ringMonad PUnit ⟶ Kleisli.mk ringMonad I)) := by
  let _ := ringLawvereTheory.modelToRingObj Mod
  let X := Mod.obj.obj ringLawvereTheory.distinguished
  let P := ∏ᶜ fun _ : I ↦ X
  let _ := Ring.toIntAlgebra (P ⟶ X)
  let isoI := (LawvereTheory.modelKleisliPowerLimit Mod I).conePointUniqueUpToIso
    (Limits.productIsProduct (fun _ : I ↦ X))
  let f (w : FreeAlgebra ℤ I) : op (Kleisli.mk ringMonad I) ⟶ ringLawvereTheory.distinguished :=
    Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ w⟩ :
      Kleisli.mk ringMonad PUnit ⟶ Kleisli.mk ringMonad I)
  have hfw (w : FreeAlgebra ℤ I) :
      f w = (Monad.kleisliPowerIso ringMonad I).hom ≫ ringLawvereTheory.op I w := by
    let w' : ringMonad.obj I := w
    exact (LawvereTheory.kleisliPowerIso_hom_comp_kleisliTheoryOp ringMonad w').symm
  let ψ : FreeAlgebra ℤ I →+* (P ⟶ X) :=
    { toFun := fun w ↦ isoI.inv ≫ Mod.obj.map (f w)
      map_zero' := by
        change isoI.inv ≫ Mod.obj.map (Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦
            (0 : FreeAlgebra ℤ I)⟩ : Kleisli.mk ringMonad PUnit ⟶ Kleisli.mk ringMonad I)) = 0
        rw [← ringLawvereTheory.fromPEmpty_op I 0 0 (map_zero _), ← ringTheoryZero_def,
          Mod.obj.map_comp, ← Category.assoc, LawvereTheory.comp_map_fromPEmpty Mod isoI.inv,
          Hom.zero_def]
        change (LawvereTheory.modelIsTerminalPEmpty Mod).from P ≫ Mod.obj.map ringTheoryZero =
          toUnit P ≫ (LawvereTheory.modelIsTerminalPEmpty Mod).from (𝟙_ C) ≫
            Mod.obj.map ringTheoryZero
        rw [← Category.assoc]; congr 1
        exact (LawvereTheory.modelIsTerminalPEmpty Mod).hom_ext _ _
      map_one' := by
        change isoI.inv ≫ Mod.obj.map (Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦
            (1 : FreeAlgebra ℤ I)⟩ : Kleisli.mk ringMonad PUnit ⟶ Kleisli.mk ringMonad I)) = 1
        rw [← ringLawvereTheory.fromPEmpty_op I 1 1 (map_one _), ← ringTheoryOne_def,
          Mod.obj.map_comp, ← Category.assoc, LawvereTheory.comp_map_fromPEmpty Mod isoI.inv,
          Hom.one_def]
        change (LawvereTheory.modelIsTerminalPEmpty Mod).from P ≫ Mod.obj.map ringTheoryOne =
          toUnit P ≫ (LawvereTheory.modelIsTerminalPEmpty Mod).from (𝟙_ C) ≫
            Mod.obj.map ringTheoryOne
        rw [← Category.assoc]; congr 1
        exact (LawvereTheory.modelIsTerminalPEmpty Mod).hom_ext _ _
      map_add' := fun u v ↦ by
        have hlift : ringLawvereTheory.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (f u) (f v)) =
            (Monad.kleisliPowerIso ringMonad I).hom ≫ ringLawvereTheory.isLimitPowerBoolFan.lift
              (Limits.BinaryFan.mk (ringLawvereTheory.op I u) (ringLawvereTheory.op I v)) := by
          refine ringLawvereTheory.isLimitPowerBoolFan.hom_ext fun ⟨b⟩ ↦ ?_
          cases b
          · simp only [ringLawvereTheory.powerBoolFan_pt, ringLawvereTheory.powerBoolFan_fst,
              Category.assoc]
            rw [← ringLawvereTheory.powerBoolFan_fst,
              ringLawvereTheory.isLimitPowerBoolFan.fac (Limits.BinaryFan.mk (f u) (f v))
                ⟨WalkingPair.left⟩,
              ringLawvereTheory.isLimitPowerBoolFan.fac
                (Limits.BinaryFan.mk (ringLawvereTheory.op I u) (ringLawvereTheory.op I v))
                ⟨WalkingPair.left⟩]
            exact hfw u
          · simp only [ringLawvereTheory.powerBoolFan_pt, ringLawvereTheory.powerBoolFan_snd,
              Category.assoc]
            rw [← ringLawvereTheory.powerBoolFan_snd,
              ringLawvereTheory.isLimitPowerBoolFan.fac (Limits.BinaryFan.mk (f u) (f v))
                ⟨WalkingPair.right⟩,
              ringLawvereTheory.isLimitPowerBoolFan.fac
                (Limits.BinaryFan.mk (ringLawvereTheory.op I u) (ringLawvereTheory.op I v))
                ⟨WalkingPair.right⟩]
            exact hfw v
        have hadd : ringLawvereTheory.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (f u) (f v)) ≫
            ringTheoryAdd = f (u + v) := by
          rw [hlift, Category.assoc, ringLawvereTheory.lift_op_add, ← hfw]
        rw [← hadd, Mod.obj.map_comp, ← Category.assoc,
          LawvereTheory.comp_map_powerBoolLift Mod isoI.inv, Hom.add_def]
        change LawvereTheory.modelBoolLift Mod (isoI.inv ≫ Mod.obj.map (f u))
            (isoI.inv ≫ Mod.obj.map (f v)) ≫ Mod.obj.map ringTheoryAdd =
          lift (isoI.inv ≫ Mod.obj.map (f u)) (isoI.inv ≫ Mod.obj.map (f v)) ≫
            LawvereTheory.modelBoolLift Mod (fst _ _) (snd _ _) ≫ Mod.obj.map ringTheoryAdd
        rw [← Category.assoc, LawvereTheory.comp_modelBoolLift, lift_fst, lift_snd]
      map_mul' := fun u v ↦ by
        have hlift : ringLawvereTheory.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (f u) (f v)) =
            (Monad.kleisliPowerIso ringMonad I).hom ≫ ringLawvereTheory.isLimitPowerBoolFan.lift
              (Limits.BinaryFan.mk (ringLawvereTheory.op I u) (ringLawvereTheory.op I v)) := by
          refine ringLawvereTheory.isLimitPowerBoolFan.hom_ext fun ⟨b⟩ ↦ ?_
          cases b
          · simp only [ringLawvereTheory.powerBoolFan_pt, ringLawvereTheory.powerBoolFan_fst,
              Category.assoc]
            rw [← ringLawvereTheory.powerBoolFan_fst,
              ringLawvereTheory.isLimitPowerBoolFan.fac (Limits.BinaryFan.mk (f u) (f v))
                ⟨WalkingPair.left⟩,
              ringLawvereTheory.isLimitPowerBoolFan.fac
                (Limits.BinaryFan.mk (ringLawvereTheory.op I u) (ringLawvereTheory.op I v))
                ⟨WalkingPair.left⟩]
            exact hfw u
          · simp only [ringLawvereTheory.powerBoolFan_pt, ringLawvereTheory.powerBoolFan_snd,
              Category.assoc]
            rw [← ringLawvereTheory.powerBoolFan_snd,
              ringLawvereTheory.isLimitPowerBoolFan.fac (Limits.BinaryFan.mk (f u) (f v))
                ⟨WalkingPair.right⟩,
              ringLawvereTheory.isLimitPowerBoolFan.fac
                (Limits.BinaryFan.mk (ringLawvereTheory.op I u) (ringLawvereTheory.op I v))
                ⟨WalkingPair.right⟩]
            exact hfw v
        have hmul : ringLawvereTheory.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (f u) (f v)) ≫
            ringTheoryMul = f (u * v) := by
          rw [hlift, Category.assoc, ringLawvereTheory.lift_op_mul, ← hfw]
        rw [← hmul, Mod.obj.map_comp, ← Category.assoc,
          LawvereTheory.comp_map_powerBoolLift Mod isoI.inv, Hom.mul_def]
        change LawvereTheory.modelBoolLift Mod (isoI.inv ≫ Mod.obj.map (f u))
            (isoI.inv ≫ Mod.obj.map (f v)) ≫ Mod.obj.map ringTheoryMul =
          lift (isoI.inv ≫ Mod.obj.map (f u)) (isoI.inv ≫ Mod.obj.map (f v)) ≫
            LawvereTheory.modelBoolLift Mod (fst _ _) (snd _ _) ≫ Mod.obj.map ringTheoryMul
        rw [← Category.assoc, LawvereTheory.comp_modelBoolLift, lift_fst, lift_snd] }
  have hψ : ψ.toIntAlgHom = FreeAlgebra.lift ℤ (fun i ↦ Limits.Pi.π (fun _ : I ↦ X) i) := by
    apply FreeAlgebra.hom_ext; funext i
    have hproj : f (FreeAlgebra.ι ℤ i) = Monad.kleisliPowerProj ringMonad I i := rfl
    have hrhs : FreeAlgebra.lift ℤ (fun i ↦ Limits.Pi.π (fun _ : I ↦ X) i) (FreeAlgebra.ι ℤ i) =
        Limits.Pi.π (fun _ : I ↦ X) i := FreeAlgebra.lift_ι_apply _ i
    change isoI.inv ≫ Mod.obj.map (f (FreeAlgebra.ι ℤ i)) =
      FreeAlgebra.lift ℤ (fun i ↦ Limits.Pi.π (fun _ : I ↦ X) i) (FreeAlgebra.ι ℤ i)
    rw [hrhs, hproj]
    exact Limits.IsLimit.conePointUniqueUpToIso_inv_comp
      (LawvereTheory.modelKleisliPowerLimit Mod I) (Limits.productIsProduct _) ⟨i⟩
  have ht := congrArg (fun φ : FreeAlgebra ℤ I →ₐ[ℤ] (P ⟶ X) ↦ φ t) hψ
  have ht' : isoI.inv ≫ Mod.obj.map (f t) =
      FreeAlgebra.lift ℤ (fun i ↦ Limits.Pi.π (fun _ : I ↦ X) i) t := ht
  change ((LawvereTheory.modelKleisliPowerLimit Mod I).conePointUniqueUpToIso
      (Limits.productIsProduct (fun _ : I ↦ X))).hom ≫
      FreeAlgebra.lift ℤ (fun i ↦ Limits.Pi.π (fun _ : I ↦ X) i) t =
    Mod.obj.map (f t)
  rw [← ht', isoI.hom_inv_id_assoc]

private lemma ringObjToKleisliClone_nat [Limits.HasProducts.{u} C] {X Y : C} [RingObj X] [RingObj Y]
    (f : X ⟶ Y) [IsRingHom f] (I : Type u) (t : ringMonad.obj I) :
    (ringLawvereTheory.ringObjToKleisliClone X).eval I t ≫ f =
      Limits.Pi.map (fun _ : I ↦ f) ≫ (ringLawvereTheory.ringObjToKleisliClone Y).eval I t := by
  dsimp [ringLawvereTheory.ringObjToKleisliClone]
  let t' : FreeAlgebra ℤ I := t
  let _ := Ring.toIntAlgebra ((∏ᶜ fun _ : I ↦ X) ⟶ X)
  let _ := Ring.toIntAlgebra ((∏ᶜ fun _ : I ↦ Y) ⟶ Y)
  let _ := Ring.toIntAlgebra ((∏ᶜ fun _ : I ↦ X) ⟶ Y)
  let post : ((∏ᶜ fun _ : I ↦ X) ⟶ X) →+* ((∏ᶜ fun _ : I ↦ X) ⟶ Y) :=
    { toFun := fun h ↦ h ≫ f, map_zero' := by simp [Hom.zero_def]
      map_one' := by simp [Hom.one_def]
      map_add' := fun a b ↦ AddMonObj.add_comp a b f
      map_mul' := fun a b ↦ MonObj.mul_comp a b f }
  let pre : ((∏ᶜ fun _ : I ↦ Y) ⟶ Y) →+* ((∏ᶜ fun _ : I ↦ X) ⟶ Y) :=
    { toFun := fun h ↦ Limits.Pi.map (fun _ ↦ f) ≫ h
      map_zero' := by simp [Hom.zero_def]
      map_one' := by simp [Hom.one_def]
      map_add' := fun a b ↦ AddMonObj.comp_add _ a b
      map_mul' := fun a b ↦ MonObj.comp_mul _ a b }
  have heq : post.toIntAlgHom.comp (FreeAlgebra.lift ℤ (fun i ↦ Limits.Pi.π _ i)) =
      pre.toIntAlgHom.comp (FreeAlgebra.lift ℤ (fun i ↦ Limits.Pi.π _ i)) :=
    FreeAlgebra.hom_ext (funext fun i ↦ by simp [post, pre, Limits.Pi.map_π])
  exact congrArg (fun φ : FreeAlgebra ℤ I →ₐ[ℤ] ((∏ᶜ fun _ : I ↦ X) ⟶ Y) ↦ φ t') heq

private lemma ringCounitIsoObj_isRingHom [Limits.HasProducts.{u} C] (R : RingObjCat C) :
    let d := ringLawvereTheory.ringObjToKleisliClone R.X
    let Mod := @LawvereTheory.kleisliToModel ringMonad.{u} C _ _ R.X d
    let _ := ringLawvereTheory.modelToRingObj Mod
    let e : Mod.obj.obj ringLawvereTheory.distinguished ≅ R.X :=
      LawvereTheory.kleisliToModelObjIso d ringLawvereTheory.distinguished ≪≫
        { hom := Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ R.X) PUnit.unit
          inv := Limits.Pi.lift fun _ ↦ 𝟙 R.X
          hom_inv_id := Limits.Pi.hom_ext _ _ fun ⟨⟩ ↦ by simp
          inv_hom_id := by simp }
    IsRingHom e.hom ∧ IsRingHom e.inv := by
  let d := ringLawvereTheory.ringObjToKleisliClone R.X
  let Mod := @LawvereTheory.kleisliToModel ringMonad.{u} C _ _ R.X d
  let _ := ringLawvereTheory.modelToRingObj Mod
  let _ := Ring.toIntAlgebra ((∏ᶜ fun _ : PEmpty.{u + 1} ↦ R.X) ⟶ R.X)
  let _ := Ring.toIntAlgebra ((∏ᶜ fun _ : ULift.{u} Bool ↦ R.X) ⟶ R.X)
  let e : Mod.obj.obj ringLawvereTheory.distinguished ≅ R.X :=
    LawvereTheory.kleisliToModelObjIso d ringLawvereTheory.distinguished ≪≫
      { hom := Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ R.X) PUnit.unit
        inv := Limits.Pi.lift fun _ ↦ 𝟙 R.X
        hom_inv_id := Limits.Pi.hom_ext _ _ fun ⟨⟩ ↦ by simp
        inv_hom_id := by simp }
  have h0 : @AddMonObj.zero _ _ _ (Mod.obj.obj ringLawvereTheory.distinguished) _ ≫ e.hom =
      AddMonObj.zero := by
    let zeroW : ringMonad.obj PEmpty.{u + 1} := (0 : FreeAlgebra ℤ PEmpty.{u + 1})
    let opZero : op (Kleisli.mk ringMonad PEmpty.{u + 1}) ⟶
        ringLawvereTheory.{u}.distinguished :=
      Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ zeroW⟩ :
        Kleisli.mk ringMonad PUnit ⟶ Kleisli.mk ringMonad PEmpty.{u + 1})
    have h : Mod.obj.map ringTheoryZero ≫ e.hom =
        Mod.obj.map (Monad.kleisliPowerIso ringMonad PEmpty.{u + 1}).inv ≫
          (LawvereTheory.kleisliToModelObjIso d
            (op (Kleisli.mk ringMonad PEmpty.{u + 1}))).hom ≫
          d.eval PEmpty.{u + 1} zeroW := by
      have hop : ringTheoryZero.{u} =
          (Monad.kleisliPowerIso ringMonad PEmpty.{u + 1}).inv ≫ opZero :=
        rfl
      rw [hop, Mod.obj.map_comp, Category.assoc]
      exact congrArg (Mod.obj.map (Monad.kleisliPowerIso ringMonad PEmpty.{u + 1}).inv ≫ ·)
        (LawvereTheory.kleisliToModel_map_π d opZero PUnit.unit)
    have hdZero : d.eval PEmpty.{u + 1} zeroW = 0 :=
      map_zero (FreeAlgebra.lift ℤ (fun i ↦ Limits.Pi.π (fun _ : PEmpty.{u + 1} ↦ R.X) i))
    change ((LawvereTheory.modelIsTerminalPEmpty Mod).from (𝟙_ C) ≫
        Mod.obj.map ringTheoryZero) ≫ e.hom = AddMonObj.zero
    rw [Category.assoc, h, ← Category.assoc, ← Category.assoc, hdZero, Hom.zero_def,
      ← Category.assoc, Subsingleton.elim (_ ≫ toUnit _) (𝟙 (𝟙_ C)), Category.id_comp]
  have h1 : @MonObj.one _ _ _ (Mod.obj.obj ringLawvereTheory.distinguished) _ ≫ e.hom =
      MonObj.one := by
    let oneW : ringMonad.obj PEmpty.{u + 1} := (1 : FreeAlgebra ℤ PEmpty.{u + 1})
    let opOne : op (Kleisli.mk ringMonad PEmpty.{u + 1}) ⟶
        ringLawvereTheory.{u}.distinguished :=
      Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ oneW⟩ :
        Kleisli.mk ringMonad PUnit ⟶ Kleisli.mk ringMonad PEmpty.{u + 1})
    have h : Mod.obj.map ringTheoryOne ≫ e.hom =
        Mod.obj.map (Monad.kleisliPowerIso ringMonad PEmpty.{u + 1}).inv ≫
          (LawvereTheory.kleisliToModelObjIso d
            (op (Kleisli.mk ringMonad PEmpty.{u + 1}))).hom ≫
          d.eval PEmpty.{u + 1} oneW := by
      have hop : ringTheoryOne.{u} =
          (Monad.kleisliPowerIso ringMonad PEmpty.{u + 1}).inv ≫ opOne :=
        rfl
      rw [hop, Mod.obj.map_comp, Category.assoc]
      exact congrArg (Mod.obj.map (Monad.kleisliPowerIso ringMonad PEmpty.{u + 1}).inv ≫ ·)
        (LawvereTheory.kleisliToModel_map_π d opOne PUnit.unit)
    have hdOne : d.eval PEmpty.{u + 1} oneW = 1 :=
      map_one (FreeAlgebra.lift ℤ (fun i ↦ Limits.Pi.π (fun _ : PEmpty.{u + 1} ↦ R.X) i))
    change ((LawvereTheory.modelIsTerminalPEmpty Mod).from (𝟙_ C) ≫
        Mod.obj.map ringTheoryOne) ≫ e.hom = MonObj.one
    rw [Category.assoc, h, ← Category.assoc, ← Category.assoc, hdOne, Hom.one_def,
      ← Category.assoc, Subsingleton.elim (_ ≫ toUnit _) (𝟙 (𝟙_ C)), Category.id_comp]
  have hb (i : Bool) : ((LawvereTheory.modelBoolLift Mod (fst _ _) (snd _ _) ≫
        Mod.obj.map (Monad.kleisliPowerIso ringMonad (ULift.{u} Bool)).inv) ≫
        (LawvereTheory.kleisliToModelObjIso d
          (op (Kleisli.mk ringMonad (ULift.{u} Bool)))).hom) ≫
        Limits.Pi.π (fun _ : ULift.{u} Bool ↦ R.X) (ULift.up i) =
      (Bool.casesOn i (fst _ _) (snd _ _)) ≫ e.hom := by
    have hp' :
        Mod.obj.map (Monad.kleisliPowerProj ringMonad (ULift.{u} Bool) (ULift.up i)) ≫ e.hom =
        (LawvereTheory.kleisliToModelObjIso d
          (op (Kleisli.mk ringMonad (ULift.{u} Bool)))).hom ≫
          d.eval (ULift.{u} Bool) (ringMonad.η.app (ULift.{u} Bool) (ULift.up i)) :=
      LawvereTheory.kleisliToModel_map_π d
        (Monad.kleisliPowerProj ringMonad (ULift.{u} Bool) (ULift.up i)) PUnit.unit
    have hp :
        Mod.obj.map (Monad.kleisliPowerProj ringMonad (ULift.{u} Bool) (ULift.up i)) ≫ e.hom =
        (LawvereTheory.kleisliToModelObjIso d
          (op (Kleisli.mk ringMonad (ULift.{u} Bool)))).hom ≫
          Limits.Pi.π (fun _ : ULift.{u} Bool ↦ R.X) (ULift.up i) :=
      hp'.trans (congrArg ((LawvereTheory.kleisliToModelObjIso d
        (op (Kleisli.mk ringMonad (ULift.{u} Bool)))).hom ≫ ·)
        (d.eval_η (ULift.{u} Bool) (ULift.up i)))
    rw [Category.assoc, Category.assoc, ← hp, ← Category.assoc (Mod.obj.map _),
      ← Mod.obj.map_comp, Monad.kleisliPowerIso_inv_comp_proj]
    cases i
    · rw [← Category.assoc, ← ringLawvereTheory.powerBoolFan_fst,
        LawvereTheory.modelBoolLift_fst]
    · rw [← Category.assoc, ← ringLawvereTheory.powerBoolFan_snd,
        LawvereTheory.modelBoolLift_snd]
  have hadd : @AddMonObj.add _ _ _ (Mod.obj.obj ringLawvereTheory.distinguished) _ ≫ e.hom =
      (e.hom ⊗ₘ e.hom) ≫ AddMonObj.add := by
    let addW : ringMonad.obj (ULift.{u} Bool) :=
      FreeAlgebra.ι ℤ (ULift.up false) + FreeAlgebra.ι ℤ (ULift.up true)
    let opAdd : op (Kleisli.mk ringMonad (ULift.{u} Bool)) ⟶
        ringLawvereTheory.{u}.distinguished :=
      Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ addW⟩ :
        Kleisli.mk ringMonad PUnit ⟶ Kleisli.mk ringMonad (ULift.{u} Bool))
    have h : Mod.obj.map ringTheoryAdd ≫ e.hom =
        Mod.obj.map (Monad.kleisliPowerIso ringMonad (ULift.{u} Bool)).inv ≫
          (LawvereTheory.kleisliToModelObjIso d
            (op (Kleisli.mk ringMonad (ULift.{u} Bool)))).hom ≫
          d.eval (ULift.{u} Bool) addW := by
      have hop : ringTheoryAdd.{u} =
          (Monad.kleisliPowerIso ringMonad (ULift.{u} Bool)).inv ≫ opAdd :=
        rfl
      rw [hop, Mod.obj.map_comp, Category.assoc]
      exact congrArg (Mod.obj.map (Monad.kleisliPowerIso ringMonad (ULift.{u} Bool)).inv ≫ ·)
        (LawvereTheory.kleisliToModel_map_π d opAdd PUnit.unit)
    have hdAdd : d.eval (ULift.{u} Bool) addW =
        Limits.Pi.π (fun _ : ULift.{u} Bool ↦ R.X) (ULift.up false) +
          Limits.Pi.π (fun _ : ULift.{u} Bool ↦ R.X) (ULift.up true) := by
      have h1 : d.eval (ULift.{u} Bool) addW =
          d.eval (ULift.{u} Bool) (FreeAlgebra.ι ℤ (ULift.up false)) +
            d.eval (ULift.{u} Bool) (FreeAlgebra.ι ℤ (ULift.up true)) :=
        map_add (FreeAlgebra.lift ℤ (fun i ↦ Limits.Pi.π (fun _ : ULift.{u} Bool ↦ R.X) i)) _ _
      rw [h1]
      congr 1 <;> exact d.eval_η _ _
    change (LawvereTheory.modelBoolLift Mod (fst _ _) (snd _ _) ≫
        Mod.obj.map ringTheoryAdd) ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ AddMonObj.add
    rw [Category.assoc, h, ← Category.assoc, ← Category.assoc, hdAdd, AddMonObj.comp_add,
      hb false, hb true, ← tensorHom_fst e.hom e.hom, ← tensorHom_snd e.hom e.hom,
      ← AddMonObj.comp_add, Hom.add_def, lift_fst_snd, Category.id_comp]
  have hmul : @MonObj.mul _ _ _ (Mod.obj.obj ringLawvereTheory.distinguished) _ ≫ e.hom =
      (e.hom ⊗ₘ e.hom) ≫ MonObj.mul := by
    let mulW : ringMonad.obj (ULift.{u} Bool) :=
      FreeAlgebra.ι ℤ (ULift.up false) * FreeAlgebra.ι ℤ (ULift.up true)
    let opMul : op (Kleisli.mk ringMonad (ULift.{u} Bool)) ⟶
        ringLawvereTheory.{u}.distinguished :=
      Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ mulW⟩ :
        Kleisli.mk ringMonad PUnit ⟶ Kleisli.mk ringMonad (ULift.{u} Bool))
    have h : Mod.obj.map ringTheoryMul ≫ e.hom =
        Mod.obj.map (Monad.kleisliPowerIso ringMonad (ULift.{u} Bool)).inv ≫
          (LawvereTheory.kleisliToModelObjIso d
            (op (Kleisli.mk ringMonad (ULift.{u} Bool)))).hom ≫
          d.eval (ULift.{u} Bool) mulW := by
      have hop : ringTheoryMul.{u} =
          (Monad.kleisliPowerIso ringMonad (ULift.{u} Bool)).inv ≫ opMul :=
        rfl
      rw [hop, Mod.obj.map_comp, Category.assoc]
      exact congrArg (Mod.obj.map (Monad.kleisliPowerIso ringMonad (ULift.{u} Bool)).inv ≫ ·)
        (LawvereTheory.kleisliToModel_map_π d opMul PUnit.unit)
    have hdMul : d.eval (ULift.{u} Bool) mulW =
        Limits.Pi.π (fun _ : ULift.{u} Bool ↦ R.X) (ULift.up false) *
          Limits.Pi.π (fun _ : ULift.{u} Bool ↦ R.X) (ULift.up true) := by
      have h1 : d.eval (ULift.{u} Bool) mulW =
          d.eval (ULift.{u} Bool) (FreeAlgebra.ι ℤ (ULift.up false)) *
            d.eval (ULift.{u} Bool) (FreeAlgebra.ι ℤ (ULift.up true)) :=
        map_mul (FreeAlgebra.lift ℤ (fun i ↦ Limits.Pi.π (fun _ : ULift.{u} Bool ↦ R.X) i)) _ _
      rw [h1]
      congr 1 <;> exact d.eval_η _ _
    change (LawvereTheory.modelBoolLift Mod (fst _ _) (snd _ _) ≫
        Mod.obj.map ringTheoryMul) ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ MonObj.mul
    rw [Category.assoc, h, ← Category.assoc, ← Category.assoc, hdMul, MonObj.comp_mul,
      hb false, hb true, ← tensorHom_fst e.hom e.hom, ← tensorHom_snd e.hom e.hom,
      ← MonObj.comp_mul, Hom.mul_def, lift_fst_snd, Category.id_comp]
  have heinv {X Y : C} [AddMonObj X] [AddMonObj Y] [MonObj X] [MonObj Y] (φ : X ≅ Y)
      (hz : AddMonObj.zero ≫ φ.hom = AddMonObj.zero)
      (ho : MonObj.one ≫ φ.hom = MonObj.one)
      (ha : AddMonObj.add ≫ φ.hom = (φ.hom ⊗ₘ φ.hom) ≫ AddMonObj.add)
      (hm : MonObj.mul ≫ φ.hom = (φ.hom ⊗ₘ φ.hom) ≫ MonObj.mul) :
      IsRingHom φ.inv :=
    { zero_hom := by rw [← cancel_mono φ.hom, Category.assoc, φ.inv_hom_id, Category.comp_id,
        ← hz]
      one_hom := by rw [← cancel_mono φ.hom, Category.assoc, φ.inv_hom_id, Category.comp_id,
        ← ho]
      add_hom := by rw [← cancel_mono φ.hom, Category.assoc, φ.inv_hom_id, Category.comp_id,
        Category.assoc, ha, ← Category.assoc, tensorHom_comp_tensorHom, φ.inv_hom_id,
        id_tensorHom_id, Category.id_comp]
      mul_hom := by rw [← cancel_mono φ.hom, Category.assoc, φ.inv_hom_id, Category.comp_id,
        Category.assoc, hm, ← Category.assoc, tensorHom_comp_tensorHom, φ.inv_hom_id,
        id_tensorHom_id, Category.id_comp] }
  exact ⟨{ zero_hom := h0, one_hom := h1, add_hom := hadd, mul_hom := hmul },
    heinv e h0 h1 hadd hmul⟩

/-- Equivalence `ringLawvereTheory.{u}.Model C ≌ RingObjCat C` for any braided cartesian
monoidal category `C` with `u`-small products. -/
@[expose] noncomputable def ringLawvereModelEquivRingObj [Limits.HasProducts.{u} C] :
    ringLawvereTheory.{u}.Model C ≌ RingObjCat C where
  functor :=
    { obj := fun M ↦ @RingObjCat.mk C _ _ _ (M.obj.obj ringLawvereTheory.distinguished)
        (ringLawvereTheory.modelToRingObj M)
      map := fun {M₁ M₂} α ↦
        let _ := ringLawvereTheory.modelToRingObj M₁
        let _ := ringLawvereTheory.modelToRingObj M₂
        { hom := α.hom.app ringLawvereTheory.distinguished
          isRingHom := by exact modelToRingHom α }
      map_id := fun _ ↦ by ext; rfl
      map_comp := fun _ _ ↦ by ext; rfl }
  inverse :=
    { obj := fun R ↦
        @LawvereTheory.kleisliToModel ringMonad.{u} C _ _ R.X
          (ringLawvereTheory.ringObjToKleisliClone R.X)
      map := fun {R₁ R₂} f ↦
        LawvereTheory.kleisliToModelMap (ringLawvereTheory.ringObjToKleisliClone R₁.X)
          (ringLawvereTheory.ringObjToKleisliClone R₂.X) f.hom
          (by exact ringObjToKleisliClone_nat f.hom)
      map_id := fun _ ↦ by
        ext Z
        rw [← cancel_mono (LawvereTheory.kleisliToModelObjIso _ Z).hom]
        apply Limits.Pi.hom_ext; intro z
        rw [LawvereTheory.kleisliToModelMap_hom_app]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Limits.Pi.map_π]; dsimp; simp
      map_comp := fun _ _ ↦ by
        ext Z
        rw [← cancel_mono (LawvereTheory.kleisliToModelObjIso _ Z).hom]
        apply Limits.Pi.hom_ext; intro z
        rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
          LawvereTheory.kleisliToModelMap_hom_app, LawvereTheory.kleisliToModelMap_hom_app,
          LawvereTheory.kleisliToModelMap_hom_app]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Limits.Pi.map_π]; dsimp; simp }
  unitIso := NatIso.ofComponents
    (fun Mod ↦ LawvereTheory.kleisliToModelIso Mod
      (@ringLawvereTheory.ringObjToKleisliClone C _ _ _ _
        (Mod.obj.obj ringLawvereTheory.distinguished) (ringLawvereTheory.modelToRingObj Mod))
      (fun I t ↦ by exact ring_op_eq_hom Mod I t))
    (fun {M₁ M₂} α ↦ by
      let _ := ringLawvereTheory.modelToRingObj M₁
      let _ := ringLawvereTheory.modelToRingObj M₂
      have _ : IsRingHom (α.hom.app ringLawvereTheory.distinguished) := modelToRingHom α
      exact LawvereTheory.kleisliUnitNat α
        (@ringLawvereTheory.ringObjToKleisliClone C _ _ _ _
          (M₁.obj.obj ringLawvereTheory.distinguished) (ringLawvereTheory.modelToRingObj M₁))
        (@ringLawvereTheory.ringObjToKleisliClone C _ _ _ _
          (M₂.obj.obj ringLawvereTheory.distinguished) (ringLawvereTheory.modelToRingObj M₂))
        (fun I t ↦ ring_op_eq_hom M₁ I t) (fun I t ↦ ring_op_eq_hom M₂ I t)
        (ringObjToKleisliClone_nat (α.hom.app ringLawvereTheory.distinguished)))
  counitIso := NatIso.ofComponents
    (fun R ↦
      let d := ringLawvereTheory.ringObjToKleisliClone R.X
      let Mod := @LawvereTheory.kleisliToModel ringMonad.{u} C _ _ R.X d
      let _ := ringLawvereTheory.modelToRingObj Mod
      let e : Mod.obj.obj ringLawvereTheory.distinguished ≅ R.X :=
        LawvereTheory.kleisliToModelObjIso d ringLawvereTheory.distinguished ≪≫
          { hom := Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ R.X) PUnit.unit
            inv := Limits.Pi.lift fun _ ↦ 𝟙 R.X
            hom_inv_id := Limits.Pi.hom_ext _ _ fun ⟨⟩ ↦ by simp
            inv_hom_id := by simp }
      { hom := { hom := e.hom, isRingHom := by exact (ringCounitIsoObj_isRingHom R).1 }
        inv := { hom := e.inv, isRingHom := by exact (ringCounitIsoObj_isRingHom R).2 }
        hom_inv_id := by ext; exact e.hom_inv_id
        inv_hom_id := by ext; exact e.inv_hom_id })
    (fun {R₁ R₂} f ↦ by
      ext
      change (LawvereTheory.kleisliToModelMap (ringLawvereTheory.ringObjToKleisliClone R₁.X)
          (ringLawvereTheory.ringObjToKleisliClone R₂.X) f.hom
          (ringObjToKleisliClone_nat f.hom)).hom.app ringLawvereTheory.distinguished ≫
          ((LawvereTheory.kleisliToModelObjIso (ringLawvereTheory.ringObjToKleisliClone R₂.X)
            ringLawvereTheory.distinguished).hom ≫
            Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ R₂.X) PUnit.unit) =
        ((LawvereTheory.kleisliToModelObjIso (ringLawvereTheory.ringObjToKleisliClone R₁.X)
          ringLawvereTheory.distinguished).hom ≫
          Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ R₁.X) PUnit.unit) ≫ f.hom
      rw [LawvereTheory.kleisliToModelMap_hom_app]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Limits.Pi.map_π])
  functor_unitIso_comp := fun Mod ↦ by
    ext
    change (LawvereTheory.kleisliToModelIso Mod
        (@ringLawvereTheory.ringObjToKleisliClone C _ _ _ _
          (Mod.obj.obj ringLawvereTheory.distinguished) (ringLawvereTheory.modelToRingObj Mod))
        (fun I t ↦ ring_op_eq_hom Mod I t)).hom.hom.app ringLawvereTheory.distinguished ≫
      ((LawvereTheory.kleisliToModelObjIso
        (@ringLawvereTheory.ringObjToKleisliClone C _ _ _ _
          (Mod.obj.obj ringLawvereTheory.distinguished) (ringLawvereTheory.modelToRingObj Mod))
        ringLawvereTheory.distinguished).hom ≫
        Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ Mod.obj.obj ringLawvereTheory.distinguished)
          PUnit.unit) =
      𝟙 (Mod.obj.obj ringLawvereTheory.distinguished)
    exact LawvereTheory.kleisliFunctorUnitIsoComp Mod
      (@ringLawvereTheory.ringObjToKleisliClone C _ _ _ _
        (Mod.obj.obj ringLawvereTheory.distinguished) (ringLawvereTheory.modelToRingObj Mod))
      (fun I t ↦ ring_op_eq_hom Mod I t)

/-- Forgetful compatibility for `ringLawvereModelEquivRingObj.functor`. -/
@[expose] noncomputable def ringLawvereModelEquivRingObjFunctorCompForget
    [Limits.HasProducts.{u} C] :
    ringLawvereModelEquivRingObj.{u}.functor ⋙ RingObjCat.forget C ≅
      ringLawvereTheory.{u}.evalObj C :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {M₁ M₂} α ↦ by
    change α.hom.app ringLawvereTheory.distinguished ≫ 𝟙 _ =
      𝟙 _ ≫ α.hom.app ringLawvereTheory.distinguished
    rw [Category.comp_id, Category.id_comp]

/-- Forgetful compatibility for `ringLawvereModelEquivRingObj.inverse`. -/
@[expose] noncomputable def ringLawvereModelEquivRingObjInverseCompEvalObj
    [Limits.HasProducts.{u} C] :
    ringLawvereModelEquivRingObj.{u}.inverse ⋙ ringLawvereTheory.{u}.evalObj C ≅
      RingObjCat.forget C :=
  NatIso.ofComponents
    (fun R ↦ (Iso.refl ((LawvereTheory.kleisliToModel
        (ringLawvereTheory.ringObjToKleisliClone R.X)).obj.obj
          ringLawvereTheory.distinguished)) ≪≫
      LawvereTheory.kleisliToModelObjIso (ringLawvereTheory.ringObjToKleisliClone R.X)
        ringLawvereTheory.distinguished ≪≫
      ({ hom := Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ R.X) PUnit.unit
         inv := Limits.Pi.lift fun _ ↦ 𝟙 R.X
         hom_inv_id := Limits.Pi.hom_ext _ _ fun ⟨⟩ ↦ by
           simp only [Category.assoc, Limits.Pi.lift_comp_π, Category.comp_id, Category.id_comp]
         inv_hom_id := Limits.Pi.lift_comp_π _ PUnit.unit } :
        (∏ᶜ fun _ : PUnit.{u + 1} ↦ R.X) ≅ R.X) ≪≫
      Iso.refl ((RingObjCat.forget C).obj R))
    (fun {R₁ R₂} f ↦ by
      change (LawvereTheory.kleisliToModelMap (ringLawvereTheory.ringObjToKleisliClone R₁.X)
          (ringLawvereTheory.ringObjToKleisliClone R₂.X) f.hom
          (ringObjToKleisliClone_nat f.hom)).hom.app ringLawvereTheory.distinguished ≫
          (𝟙 _ ≫ (LawvereTheory.kleisliToModelObjIso
            (ringLawvereTheory.ringObjToKleisliClone R₂.X)
            ringLawvereTheory.distinguished).hom ≫
            Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ R₂.X) PUnit.unit ≫ 𝟙 R₂.X) =
        (𝟙 _ ≫ (LawvereTheory.kleisliToModelObjIso
          (ringLawvereTheory.ringObjToKleisliClone R₁.X)
          ringLawvereTheory.distinguished).hom ≫
          Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ R₁.X) PUnit.unit ≫ 𝟙 R₁.X) ≫ f.hom
      rw [Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id, ← Category.assoc,
        LawvereTheory.kleisliToModelMap_hom_app]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Limits.Pi.map_π])

/-- Underlying object of `ringLawvereModelEquivRingObj.functor.obj M`. -/
@[simp] lemma ringLawvereModelEquivRingObj_functor_obj_X [Limits.HasProducts.{u} C]
    (M : ringLawvereTheory.{u}.Model C) :
    (ringLawvereModelEquivRingObj.{u}.functor.obj M).X =
      M.obj.obj ringLawvereTheory.distinguished := by rfl

/-- Underlying morphism of `ringLawvereModelEquivRingObj.functor.map α`. -/
lemma ringLawvereModelEquivRingObj_functor_map_hom [Limits.HasProducts.{u} C]
    {M₁ M₂ : ringLawvereTheory.{u}.Model C} (α : M₁ ⟶ M₂) :
    (ringLawvereModelEquivRingObj.{u}.functor.map α).hom =
      eqToHom (ringLawvereModelEquivRingObj_functor_obj_X M₁) ≫
        α.hom.app ringLawvereTheory.distinguished ≫
        eqToHom (ringLawvereModelEquivRingObj_functor_obj_X M₂).symm := by
  change α.hom.app ringLawvereTheory.distinguished =
    @eqToHom C _ (M₁.obj.obj ringLawvereTheory.distinguished) _ rfl ≫
      α.hom.app ringLawvereTheory.distinguished ≫
      @eqToHom C _ (M₂.obj.obj ringLawvereTheory.distinguished) _ rfl
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

end

end RingCartesianEquivalence

end PaperLib.CategoryTheory

section TopCatRingBridges

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace PaperLib.TopCat

open scoped MonObj AddMonObj RingObj

/-- A topological ring is a ring object in `TopCat`. -/
@[expose, instance_reducible]
def instRingObjOf (R : Type u) [Ring R] [TopologicalSpace R] [IsTopologicalRing R] :
    RingObj (_root_.TopCat.of R) :=
  let _ : AddGrpObj (_root_.TopCat.of R) :=
    { zero := _root_.TopCat.ofHom ⟨fun _ ↦ (0 : R), continuous_const⟩
      add := _root_.TopCat.ofHom ⟨fun x ↦ x.1 + x.2, continuous_add⟩
      neg := _root_.TopCat.ofHom ⟨Neg.neg, continuous_neg⟩
      zero_add := by ext x; exact zero_add x.2
      add_zero := by ext x; exact add_zero x.1
      add_assoc := by ext x; exact add_assoc x.1.1 x.1.2 x.2
      left_neg := by ext x; exact neg_add_cancel x
      right_neg := by ext x; exact add_neg_cancel x }
  let _ := _root_.TopCat.instMonObjOf R
  { add_comm := by ext x; exact add_comm x.2 x.1
    mul_add := by ext x; exact mul_add x.1 x.2.1 x.2.2
    add_mul := by ext x; exact add_mul x.1.1 x.1.2 x.2 }

/-- A continuous ring homomorphism induces `IsRingHom` in `TopCat`. -/
lemma isRingHom_ofHom_of_continuous {R S : Type u} [Ring R] [Ring S] [TopologicalSpace R]
    [TopologicalSpace S] [IsTopologicalRing R] [IsTopologicalRing S] (φ : R →+* S)
    (hφ : Continuous φ) :
    let _ := PaperLib.TopCat.instRingObjOf R; let _ := PaperLib.TopCat.instRingObjOf S
    IsRingHom (_root_.TopCat.ofHom ⟨φ, hφ⟩ : _root_.TopCat.of R ⟶ _root_.TopCat.of S) :=
  let _ := PaperLib.TopCat.instRingObjOf R; let _ := PaperLib.TopCat.instRingObjOf S
  { zero_hom := by ext; exact map_zero φ
    add_hom := by ext x; exact map_add φ x.1 x.2
    one_hom := by ext; exact map_one φ
    mul_hom := by ext x; exact map_mul φ x.1 x.2 }

/-- Underlying `Ring` on a ring object `R : RingObjCat TopCat`. -/
@[expose, instance_reducible]
noncomputable def ringOfRingObjCat (R : RingObjCat _root_.TopCat.{u}) : Ring R.X :=
  let _ := R.ringObj
  let _ : Zero R.X := ⟨AddMonObj.zero (X := R.X) PUnit.unit⟩
  let _ : Add R.X := ⟨fun x y ↦ AddMonObj.add (X := R.X) (x, y)⟩
  let _ : Neg R.X := ⟨fun x ↦ AddGrpObj.neg (X := R.X) x⟩
  let _ : One R.X := ⟨η[R.X] PUnit.unit⟩
  let _ : Mul R.X := ⟨fun x y ↦ μ[R.X] (x, y)⟩
  { zero := AddMonObj.zero (X := R.X) PUnit.unit
    add := fun x y ↦ AddMonObj.add (X := R.X) (x, y)
    neg := fun x ↦ AddGrpObj.neg (X := R.X) x
    one := η[R.X] PUnit.unit
    mul := fun x y ↦ μ[R.X] (x, y)
    nsmul := nsmulRec, zsmul := zsmulRec, npow := npowRec
    zero_add := fun x ↦ congr($(AddMonObj.zero_add R.X) (PUnit.unit, x))
    add_zero := fun x ↦ congr($(AddMonObj.add_zero R.X) (x, PUnit.unit))
    add_assoc := fun x y z ↦ congr($(AddMonObj.add_assoc R.X) ((x, y), z))
    add_comm := fun x y ↦ congr($(IsCommAddMonObj.add_comm R.X) (y, x))
    neg_add_cancel := fun x ↦ congr($(AddGrpObj.left_neg R.X) x)
    one_mul := fun x ↦ congr($(MonObj.one_mul R.X) (PUnit.unit, x))
    mul_one := fun x ↦ congr($(MonObj.mul_one R.X) (x, PUnit.unit))
    mul_assoc := fun x y z ↦ congr($(MonObj.mul_assoc R.X) ((x, y), z))
    left_distrib := fun x y z ↦ congr($(RingObj.mul_add R.X) (x, (y, z)))
    right_distrib := fun x y z ↦ congr($(RingObj.add_mul R.X) ((x, y), z))
    zero_mul := fun x ↦
      congr($(@MulZeroClass.zero_mul (𝟙_ _root_.TopCat.{u} ⟶ R.X) _
        (_root_.TopCat.ofHom ⟨fun _ ↦ x, continuous_const⟩)) PUnit.unit)
    mul_zero := fun x ↦
      congr($(@MulZeroClass.mul_zero (𝟙_ _root_.TopCat.{u} ⟶ R.X) _
        (_root_.TopCat.ofHom ⟨fun _ ↦ x, continuous_const⟩)) PUnit.unit) }

/-- A ring object `R : RingObjCat TopCat` is a topological ring. -/
lemma isTopologicalRingOfRingObjCat (R : RingObjCat _root_.TopCat.{u}) :
    @IsTopologicalRing R.X R.X.str
      (PaperLib.TopCat.ringOfRingObjCat R).toNonUnitalRing.toNonUnitalNonAssocRing := by
  let _ := PaperLib.TopCat.ringOfRingObjCat R
  exact
    { continuous_add := (AddMonObj.add (X := R.X)).hom.continuous_toFun
      continuous_neg := (AddGrpObj.neg (X := R.X)).hom.continuous_toFun
      continuous_mul := (μ[R.X]).hom.continuous_toFun }

end PaperLib.TopCat

namespace PaperLib.CategoryTheory

/-- Topological ring model of `ringLawvereTheory` in `TopCat`. -/
@[expose] noncomputable def ringLawvereTheory.topModelOfRing (R : Type u) [Ring R]
    [TopologicalSpace R] [IsTopologicalRing R] :
    ringLawvereTheory.{u}.Model _root_.TopCat.{u} :=
  let _ := PaperLib.TopCat.instRingObjOf R
  ringLawvereModelEquivRingObj.inverse.obj
    (RingObjCat.mk (C := _root_.TopCat.{u}) (_root_.TopCat.of R))

/-- Object action of `ringLawvereTheory.topModelOfRing R` on powers. -/
@[simp] lemma ringLawvereTheory.topModelOfRing_obj_obj (R : Type u) [Ring R] [TopologicalSpace R]
    [IsTopologicalRing R] (Z : ringLawvereTheory.{u}.L) :
    (ringLawvereTheory.topModelOfRing R).obj.obj Z =
      ∏ᶜ fun _ : Z.unop.of ↦ _root_.TopCat.of R :=
  LawvereTheory.kleisliToModel_obj_obj _ Z

/-- Noncommutative topological ring model `Matrix (Fin 2) (Fin 2) ℝ` for `ringLawvereTheory`,
witnessing non-commutativity of the model's own induced ring multiplication and an internal
ring-object isomorphism with `Matrix (Fin 2) (Fin 2) ℝ` in `RingObjCat TopCat`. -/
theorem ringLawvereTheory.exists_noncommutative_matrixTwo_topModel :
    ∃ M : ringLawvereTheory.{0}.Model _root_.TopCat.{0},
      (let _ := PaperLib.TopCat.ringOfRingObjCat (ringLawvereModelEquivRingObj.functor.obj M)
       ∃ x y : (ringLawvereModelEquivRingObj.functor.obj M).X, x * y ≠ y * x) ∧
      (let _ := PaperLib.TopCat.instRingObjOf (Matrix (Fin 2) (Fin 2) ℝ)
       Nonempty (ringLawvereModelEquivRingObj.functor.obj M ≅
         RingObjCat.mk (C := _root_.TopCat.{0})
           (_root_.TopCat.of (Matrix (Fin 2) (Fin 2) ℝ)))) := by
  let _ := PaperLib.TopCat.instRingObjOf (Matrix (Fin 2) (Fin 2) ℝ)
  let R : RingObjCat _root_.TopCat.{0} :=
    RingObjCat.mk (C := _root_.TopCat.{0}) (_root_.TopCat.of (Matrix (Fin 2) (Fin 2) ℝ))
  let M : ringLawvereTheory.{0}.Model _root_.TopCat.{0} :=
    ringLawvereTheory.topModelOfRing (Matrix (Fin 2) (Fin 2) ℝ)
  let e : ringLawvereModelEquivRingObj.functor.obj M ≅ R :=
    ringLawvereModelEquivRingObj.counitIso.app R
  let a : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let b : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  have hne : a * b ≠ b * a := by
    intro h
    have h1 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ ↦ m 0 1) h
    simp only [Matrix.mul_apply, Fin.sum_univ_two, a, b] at h1
    norm_num at h1
  refine ⟨M, ?_, ⟨e⟩⟩
  let _ := PaperLib.TopCat.ringOfRingObjCat (ringLawvereModelEquivRingObj.functor.obj M)
  refine ⟨e.inv.hom a, e.inv.hom b, fun hxy ↦ hne ?_⟩
  have hmul : ∀ x y : (ringLawvereModelEquivRingObj.functor.obj M).X,
      e.hom.hom (x * y) = e.hom.hom x * e.hom.hom y :=
    fun x y ↦ congr($(IsMonHom.mul_hom e.hom.hom) (x, y))
  have hinv : ∀ m : Matrix (Fin 2) (Fin 2) ℝ, e.hom.hom (e.inv.hom m) = m :=
    fun m ↦ congr($(congrArg (fun φ : R ⟶ R ↦ φ.hom) e.inv_hom_id) m)
  have h := congrArg e.hom.hom hxy
  rwa [hmul, hmul, hinv, hinv] at h

end PaperLib.CategoryTheory

end TopCatRingBridges
