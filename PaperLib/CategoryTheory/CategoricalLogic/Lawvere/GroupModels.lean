module

public import PaperLib.CategoryTheory.CategoricalLogic.Lawvere.Algebraic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Topology.Category.TopCat.MonObj

/-!
# Group Lawvere Models in Cartesian Monoidal and Topological Categories

Shared cartesian-monoidal model limit/reconstruction infrastructure (`KleisliClone` and
`kleisliToModel`), the equivalence `grpLawvereTheory.{u}.Model C ≌ Grp C` for any cartesian
monoidal category `C` with `u`-small products, topological group bridges in `TopCat`, and the
concrete non-abelian topological model `GL (Fin 2) ℝ`.

## Main declarations

- `PaperLib.CategoryTheory.LawvereTheory.modelIsTerminalPEmpty`,
  `PaperLib.CategoryTheory.LawvereTheory.modelBoolFanLimit`,
  `PaperLib.CategoryTheory.LawvereTheory.modelBoolLift`,
  `PaperLib.CategoryTheory.LawvereTheory.modelKleisliPowerLimit`,
  `PaperLib.CategoryTheory.LawvereTheory.modelKleisliPowerIso`,
  `PaperLib.CategoryTheory.LawvereTheory.KleisliClone`,
  `PaperLib.CategoryTheory.LawvereTheory.kleisliToModel`,
  `PaperLib.CategoryTheory.LawvereTheory.kleisliToModelMap`,
  `PaperLib.CategoryTheory.LawvereTheory.kleisliToModelIso`: shared cartesian-monoidal and Kleisli
  model reconstruction tools.
- `PaperLib.CategoryTheory.grpLawvereModelEquivGrp`,
  `PaperLib.CategoryTheory.grpLawvereModelEquivGrpFunctorCompForget`,
  `PaperLib.CategoryTheory.grpLawvereModelEquivGrpInverseCompEvalObj`: equivalence
  `grpLawvereTheory.{u}.Model C ≌ Grp C` compatible with forgetful functors.
- `PaperLib.TopCat.instGrpObjOf`, `PaperLib.TopCat.groupOfGrp`,
  `PaperLib.TopCat.isTopologicalGroupOfGrp`,
  `PaperLib.CategoryTheory.grpLawvereTheory.topModelOfGroup`,
  `PaperLib.CategoryTheory.grpLawvereTheory.exists_nonabelian_glTwo_topModel`: `TopCat`
  group-object bridges and non-abelian `GL (Fin 2) ℝ` model.

## References

- F. W. Lawvere, *Functorial Semantics of Algebraic Theories*, PNAS 50 (1963), 869–872.
- J. Adámek, J. Rosický, and E. M. Vitale, *Algebraic Theories*, Cambridge Univ. Press, 2010.
- S. Mac Lane, *Categories for the Working Mathematician*, Graduate Texts in Mathematics, Vol. 5,
  Springer-Verlag, New York, 1971.
-/

public section

universe u v₁ u₁

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

namespace PaperLib.CategoryTheory

namespace LawvereTheory

section ModelLimitHelpers

variable {C : Type u₁} [Category.{v₁} C]

/-- Terminal cone witness for `M.obj.obj (T.power PEmpty.{u + 1})`. -/
@[expose] protected noncomputable def modelIsTerminalPEmpty {T : LawvereTheory.{u, u, u + 1}}
    (M : T.Model C) : Limits.IsTerminal (M.obj.obj (T.power PEmpty.{u + 1})) :=
  let h := Limits.isLimitOfPreserves M.obj T.isTerminalPowerPEmpty
  Limits.IsTerminal.ofUniqueHom (fun Y ↦ h.lift { pt := Y, π := { app := fun j ↦ j.as.elim } })
    (fun Y m ↦ h.uniq { pt := Y, π := { app := fun j ↦ j.as.elim } } m fun ⟨j⟩ ↦ j.elim)

/-- Limit binary product fan `M.obj.mapCone T.powerBoolFan` for a model `M`. -/
@[expose] protected noncomputable def modelBoolFanLimit {T : LawvereTheory.{u, u, u + 1}}
    (M : T.Model C) : Limits.IsLimit (M.obj.mapCone T.powerBoolFan) :=
  Limits.isLimitOfPreserves M.obj T.isLimitPowerBoolFan

/-- Pairing morphism `Y ⟶ M.obj.obj (T.power (ULift.{u} Bool))` from a pair `a, b`. -/
@[expose] protected noncomputable def modelBoolLift {T : LawvereTheory.{u, u, u +
  1}} (M : T.Model C)
    {Y : C} (a b : Y ⟶ M.obj.obj T.distinguished) : Y ⟶ M.obj.obj (T.power (ULift.{u} Bool)) :=
  (LawvereTheory.modelBoolFanLimit M).lift
    { pt := Y
      π := { app := fun | ⟨WalkingPair.left⟩ => a | ⟨WalkingPair.right⟩ => b
             naturality := fun ⟨X⟩ ⟨Y'⟩ f ↦ by
               obtain rfl : X = Y' := Discrete.eq_of_hom f
               rw [Subsingleton.elim f (𝟙 _)]; cases X <;> simp } }

/-- First projection of `LawvereTheory.modelBoolLift`. -/
@[reassoc] protected lemma modelBoolLift_fst {T : LawvereTheory.{u, u, u + 1}} (M : T.Model C)
    {Y : C} (a b : Y ⟶ M.obj.obj T.distinguished) :
    LawvereTheory.modelBoolLift M a b ≫ M.obj.map T.powerBoolFan.fst = a :=
  (LawvereTheory.modelBoolFanLimit M).fac _ ⟨WalkingPair.left⟩

/-- Second projection of `LawvereTheory.modelBoolLift`. -/
@[reassoc] protected lemma modelBoolLift_snd {T : LawvereTheory.{u, u, u + 1}} (M : T.Model C)
    {Y : C} (a b : Y ⟶ M.obj.obj T.distinguished) :
    LawvereTheory.modelBoolLift M a b ≫ M.obj.map T.powerBoolFan.snd = b :=
  (LawvereTheory.modelBoolFanLimit M).fac _ ⟨WalkingPair.right⟩

private lemma modelBoolLift_ext {T : LawvereTheory.{u, u, u + 1}} (M : T.Model C) {Y : C}
    {m₁ m₂ : Y ⟶ M.obj.obj (T.power (ULift.{u} Bool))}
    (hf : m₁ ≫ M.obj.map T.powerBoolFan.fst = m₂ ≫ M.obj.map T.powerBoolFan.fst)
    (hs : m₁ ≫ M.obj.map T.powerBoolFan.snd = m₂ ≫ M.obj.map T.powerBoolFan.snd) : m₁ = m₂ :=
  (LawvereTheory.modelBoolFanLimit M).hom_ext fun ⟨j⟩ ↦ by cases j <;> simpa using ‹_›

/-- Precomposition compatibility for `LawvereTheory.modelBoolLift`. -/
protected lemma comp_modelBoolLift {T : LawvereTheory.{u, u, u + 1}} (M : T.Model C)
    {Y' Y : C} (f : Y' ⟶ Y) (a b : Y ⟶ M.obj.obj T.distinguished) :
    f ≫ LawvereTheory.modelBoolLift M a b = LawvereTheory.modelBoolLift M (f ≫ a) (f ≫ b) :=
  modelBoolLift_ext M
    (by rw [Category.assoc, LawvereTheory.modelBoolLift_fst, LawvereTheory.modelBoolLift_fst])
    (by rw [Category.assoc, LawvereTheory.modelBoolLift_snd, LawvereTheory.modelBoolLift_snd])

private lemma modelBoolLift_comp_hom {T : LawvereTheory.{u, u, u + 1}} {M₁ M₂ : T.Model C}
    (η : M₁ ⟶ M₂) {Y : C} (a b : Y ⟶ M₁.obj.obj T.distinguished) :
    LawvereTheory.modelBoolLift M₁ a b ≫ η.hom.app (T.power (ULift.{u} Bool)) =
      LawvereTheory.modelBoolLift M₂ (a ≫ η.hom.app T.distinguished)
        (b ≫ η.hom.app T.distinguished) := by
  have h1 : M₁.obj.map T.powerBoolFan.fst ≫ η.hom.app T.distinguished =
      η.hom.app (T.power (ULift.{u} Bool)) ≫ M₂.obj.map T.powerBoolFan.fst := η.hom.naturality _
  have h2 : M₁.obj.map T.powerBoolFan.snd ≫ η.hom.app T.distinguished =
      η.hom.app (T.power (ULift.{u} Bool)) ≫ M₂.obj.map T.powerBoolFan.snd := η.hom.naturality _
  exact modelBoolLift_ext M₂
    (by rw [Category.assoc, ← h1, ← Category.assoc, LawvereTheory.modelBoolLift_fst,
      LawvereTheory.modelBoolLift_fst])
    (by rw [Category.assoc, ← h2, ← Category.assoc, LawvereTheory.modelBoolLift_snd,
      LawvereTheory.modelBoolLift_snd])

/-- Compatibility of `M.obj.map (T.isLimitPowerBoolFan.lift ...)` with `modelBoolLift`. -/
protected lemma comp_map_powerBoolLift {T : LawvereTheory.{u, u, u + 1}} (M : T.Model C)
    {Z : T.L} {Y : C} (k : Y ⟶ M.obj.obj Z) (u v : Z ⟶ T.distinguished) :
    k ≫ M.obj.map (T.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk u v)) =
      LawvereTheory.modelBoolLift M (k ≫ M.obj.map u) (k ≫ M.obj.map v) := by
  have hL : T.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk u v) ≫ T.powerBoolFan.fst = u :=
    T.isLimitPowerBoolFan.fac (Limits.BinaryFan.mk u v) ⟨WalkingPair.left⟩
  have hR : T.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk u v) ≫ T.powerBoolFan.snd = v :=
    T.isLimitPowerBoolFan.fac (Limits.BinaryFan.mk u v) ⟨WalkingPair.right⟩
  exact modelBoolLift_ext M
    (by rw [Category.assoc, ← M.obj.map_comp, hL, LawvereTheory.modelBoolLift_fst])
    (by rw [Category.assoc, ← M.obj.map_comp, hR, LawvereTheory.modelBoolLift_snd])

/-- Compatibility of `M.obj.map (T.isTerminalPowerPEmpty.from Z)` with `modelIsTerminalPEmpty`. -/
protected lemma comp_map_fromPEmpty {T : LawvereTheory.{u, u, u + 1}} (M : T.Model C)
    {Z : T.L} {Y : C} (k : Y ⟶ M.obj.obj Z) :
    k ≫ M.obj.map (T.isTerminalPowerPEmpty.from Z) =
      (LawvereTheory.modelIsTerminalPEmpty M).from Y :=
  (LawvereTheory.modelIsTerminalPEmpty M).hom_ext _ _

/-- Left-unit law for an internal binary operation induced by a Lawvere theory diagram. -/
protected lemma model_bin_const_left {T : LawvereTheory.{u, u, u + 1}} (M : T.Model C) {Y : C}
    (a : Y ⟶ M.obj.obj T.distinguished) (op₀ : T.power PEmpty.{u + 1} ⟶ T.distinguished)
    (op₂ : T.power (ULift.{u} Bool) ⟶ T.distinguished)
    (hdiag : T.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
      (T.isTerminalPowerPEmpty.from T.distinguished ≫ op₀) (𝟙 T.distinguished)) ≫ op₂ =
      𝟙 T.distinguished) :
    LawvereTheory.modelBoolLift M ((LawvereTheory.modelIsTerminalPEmpty M).from Y ≫
        M.obj.map op₀) a ≫ M.obj.map op₂ = a := by
  rw [← LawvereTheory.comp_map_fromPEmpty M a, Category.assoc, ← M.obj.map_comp]
  conv_lhs => arg 1; arg 3; rw [← Category.comp_id a, ← M.obj.map_id T.distinguished]
  rw [← LawvereTheory.comp_map_powerBoolLift M a, Category.assoc, ← M.obj.map_comp, hdiag,
    M.obj.map_id, Category.comp_id]

/-- Right-unit law for an internal binary operation induced by a Lawvere theory diagram. -/
protected lemma model_bin_const_right {T : LawvereTheory.{u, u, u + 1}} (M : T.Model C) {Y : C}
    (a : Y ⟶ M.obj.obj T.distinguished) (op₀ : T.power PEmpty.{u + 1} ⟶ T.distinguished)
    (op₂ : T.power (ULift.{u} Bool) ⟶ T.distinguished)
    (hdiag : T.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
      (𝟙 T.distinguished) (T.isTerminalPowerPEmpty.from T.distinguished ≫ op₀)) ≫ op₂ =
      𝟙 T.distinguished) :
    LawvereTheory.modelBoolLift M a ((LawvereTheory.modelIsTerminalPEmpty M).from Y ≫
        M.obj.map op₀) ≫ M.obj.map op₂ = a := by
  rw [← LawvereTheory.comp_map_fromPEmpty M a, Category.assoc, ← M.obj.map_comp]
  conv_lhs => arg 1; arg 2; rw [← Category.comp_id a, ← M.obj.map_id T.distinguished]
  rw [← LawvereTheory.comp_map_powerBoolLift M a, Category.assoc, ← M.obj.map_comp, hdiag,
    M.obj.map_id, Category.comp_id]

/-- Triple pairing morphism `Y ⟶ M.obj.obj (T.power (ULift.{u} (Fin 3)))`. -/
@[expose] protected noncomputable def modelFin3Lift {T : LawvereTheory.{u, u, u +
  1}} (M : T.Model C)
    {Y : C} (a b c : Y ⟶ M.obj.obj T.distinguished) :
    Y ⟶ M.obj.obj (T.power (ULift.{u} (Fin 3))) :=
  have := M.property (ULift.{u} (Fin 3))
  (Limits.isLimitOfPreserves M.obj (Limits.productIsProduct
    (fun _ : ULift.{u} (Fin 3) ↦ T.distinguished))).lift
      { pt := Y, π := Discrete.natTrans fun i ↦ ![a, b, c] i.as.down }

/-- Coordinate projection of `LawvereTheory.modelFin3Lift`. -/
protected lemma modelFin3Lift_π {T : LawvereTheory.{u, u, u + 1}} (M : T.Model C) {Y : C}
    (a b c : Y ⟶ M.obj.obj T.distinguished) (i : Fin 3) :
    LawvereTheory.modelFin3Lift M a b c ≫ M.obj.map (Limits.Pi.π _ (ULift.up i)) = ![a, b, c] i :=
  have := M.property (ULift.{u} (Fin 3))
  (Limits.isLimitOfPreserves M.obj (Limits.productIsProduct
    (fun _ : ULift.{u} (Fin 3) ↦ T.distinguished))).fac
      { pt := Y, π := Discrete.natTrans fun j ↦ ![a, b, c] j.as.down } ⟨ULift.up i⟩

private lemma model_bin_assoc_eval {T : LawvereTheory.{u, u, u + 1}} (M : T.Model C) {Y : C}
    (a b c : Y ⟶ M.obj.obj T.distinguished) (opA : T.power (ULift.{u} Bool) ⟶ T.distinguished)
    (hdiag :
      let p : Fin 3 → (T.power (ULift.{u} (Fin 3)) ⟶ T.distinguished) :=
        fun i ↦ Limits.Pi.π _ (ULift.up i)
      T.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
        (T.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p 0) (p 1)) ≫ opA) (p 2)) ≫ opA =
      T.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
        (p 0) (T.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p 1) (p 2)) ≫ opA)) ≫ opA) :
    LawvereTheory.modelBoolLift M (LawvereTheory.modelBoolLift M a b ≫ M.obj.map opA) c ≫
        M.obj.map opA =
      LawvereTheory.modelBoolLift M a (LawvereTheory.modelBoolLift M b c ≫ M.obj.map opA) ≫
        M.obj.map opA := by
  let k := LawvereTheory.modelFin3Lift M a b c
  have hk0 : k ≫ M.obj.map (Limits.Pi.π _ (ULift.up 0)) = a :=
    LawvereTheory.modelFin3Lift_π M a b c 0
  have hk1 : k ≫ M.obj.map (Limits.Pi.π _ (ULift.up 1)) = b :=
    LawvereTheory.modelFin3Lift_π M a b c 1
  have hk2 : k ≫ M.obj.map (Limits.Pi.π _ (ULift.up 2)) = c :=
    LawvereTheory.modelFin3Lift_π M a b c 2
  rw [← hk0, ← hk1, ← hk2]
  simp only [← LawvereTheory.comp_map_powerBoolLift M k, ← M.obj.map_comp, Category.assoc k, hdiag]

/-- Limit cone witness on `Limits.Fan.mk` for `Mod` over `Monad.kleisliPowerProj M I`. -/
@[expose] protected noncomputable def modelKleisliPowerLimit {M : Monad (Type u)}
    (Mod : (Monad.toLawvereTheory M).Model C) (I : Type u) :
    Limits.IsLimit (Limits.Fan.mk (Mod.obj.obj (op (Kleisli.mk M I)))
      (fun i ↦ Mod.obj.map (Monad.kleisliPowerProj M I i))) :=
  let _ : Limits.PreservesLimitsOfShape (Discrete I) Mod.obj := Mod.property I
  Limits.isLimitFanMkObjOfIsLimit Mod.obj (fun _ : I ↦ Monad.kleisliLawvereObj M)
    (Monad.kleisliPowerProj M I) (Monad.kleisliPowerIsLimit M I)

/-- Canonical isomorphism `Mod.obj.obj (op (Kleisli.mk M I)) ≅ ∏ᶜ fun _ : I ↦ Mod.obj.obj D`.
-/
@[expose] protected noncomputable def modelKleisliPowerIso [Limits.HasProducts.{u} C]
    {M : Monad (Type u)} (Mod : (Monad.toLawvereTheory M).Model C) (I : Type u) :
    Mod.obj.obj (op (Kleisli.mk M I)) ≅
      ∏ᶜ fun _ : I ↦ Mod.obj.obj (Monad.toLawvereTheory M).distinguished where
  hom := Limits.Pi.lift fun i ↦ Mod.obj.map (Monad.kleisliPowerProj M I i)
  inv := ((LawvereTheory.modelKleisliPowerLimit Mod I).lift
    { pt := ∏ᶜ fun _ : I ↦ Mod.obj.obj (Monad.toLawvereTheory M).distinguished
      π := Discrete.natTrans fun i ↦
        Limits.Pi.π (fun _ : I ↦ Mod.obj.obj (Monad.toLawvereTheory M).distinguished) i.as } :
    (∏ᶜ fun _ : I ↦ Mod.obj.obj (Monad.toLawvereTheory M).distinguished) ⟶
      Mod.obj.obj (op (Kleisli.mk M I)))
  hom_inv_id := (LawvereTheory.modelKleisliPowerLimit Mod I).hom_ext fun ⟨i⟩ ↦ by
    have hfac := (LawvereTheory.modelKleisliPowerLimit Mod I).fac
      { pt := ∏ᶜ fun _ : I ↦ Mod.obj.obj (Monad.toLawvereTheory M).distinguished
        π := Discrete.natTrans fun j ↦
          Limits.Pi.π (fun _ : I ↦ Mod.obj.obj (Monad.toLawvereTheory M).distinguished) j.as } ⟨i⟩
    dsimp at hfac ⊢
    rw [Category.assoc, hfac, Category.id_comp]
    exact Limits.Pi.lift_comp_π _ i
  inv_hom_id := Limits.Pi.hom_ext _ _ fun i ↦ by
    have hfac := (LawvereTheory.modelKleisliPowerLimit Mod I).fac
      { pt := ∏ᶜ fun _ : I ↦ Mod.obj.obj (Monad.toLawvereTheory M).distinguished
        π := Discrete.natTrans fun j ↦
          Limits.Pi.π (fun _ : I ↦ Mod.obj.obj (Monad.toLawvereTheory M).distinguished) j.as } ⟨i⟩
    dsimp at hfac ⊢
    rw [Category.assoc, Limits.Pi.lift_comp_π, Category.id_comp]
    exact hfac

private lemma toModelObj_isModel_of_proj [Limits.HasProducts.{u} C] {M : Monad (Type u)}
    (F : (Monad.toLawvereTheory M).L ⥤ C) (X : C)
    (hobj : ∀ Z : (Monad.toLawvereTheory M).L, F.obj Z = ∏ᶜ fun _ : Z.unop.of ↦ X)
    (hproj : ∀ (I : Type u) (i : I),
      F.map (Monad.kleisliPowerProj M I i) ≫ eqToHom (hobj (Monad.kleisliLawvereObj M)) ≫
        Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ X) PUnit.unit =
      eqToHom (hobj (op (Kleisli.mk M I))) ≫ Limits.Pi.π (fun _ : I ↦ X) i) :
    (Monad.toLawvereTheory M).IsModel C F := by
  rw [Monad.isModel_toLawvereTheory_iff_isLimit_kleisliPowerFan]
  intro I
  let isoDist : F.obj (Monad.kleisliLawvereObj M) ≅ X :=
    eqToIso (hobj (Monad.kleisliLawvereObj M)) ≪≫
    { hom := Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ X) PUnit.unit, inv := Limits.Pi.lift fun _ ↦ 𝟙 X
      hom_inv_id := Limits.Pi.hom_ext _ _ fun ⟨⟩ ↦ by simp, inv_hom_id := by simp }
  let isoI : F.obj (op (Kleisli.mk M I)) ≅ ∏ᶜ fun _ : I ↦ X := eqToIso (hobj (op (Kleisli.mk M I)))
  have hp (i : I) : F.map (Monad.kleisliPowerProj M I i) ≫ isoDist.hom =
      isoI.hom ≫ Limits.Pi.π (fun _ : I ↦ X) i := by
    simpa [isoDist, isoI] using hproj I i
  refine ⟨{ lift := fun s ↦ Limits.Pi.lift (fun i ↦ s.π.app ⟨i⟩ ≫ isoDist.hom) ≫ isoI.inv
            fac := fun s ⟨i⟩ ↦ by
              dsimp [Functor.mapCone]
              have hinv : isoI.inv ≫ F.map (Monad.kleisliPowerProj M I i) ≫ isoDist.hom =
                  Limits.Pi.π (fun _ : I ↦ X) i := by
                rw [hp i, ← Category.assoc, isoI.inv_hom_id, Category.id_comp]
              rw [← cancel_mono isoDist.hom, Category.assoc, Category.assoc _ isoI.inv, hinv,
                Limits.Pi.lift_comp_π]
            uniq := fun s m hm ↦ by
              let m' : s.pt ⟶ F.obj (op (Kleisli.mk M I)) := m
              have hhom : m' ≫ isoI.hom = Limits.Pi.lift (fun i ↦ s.π.app ⟨i⟩ ≫ isoDist.hom) :=
                Limits.Pi.hom_ext _ _ fun i ↦ by
                  have hi : isoI.hom ≫ Limits.Pi.π (fun _ : I ↦ X) i =
                      F.map (Monad.kleisliPowerProj M I i) ≫ isoDist.hom := (hp i).symm
                  rw [Limits.Pi.lift_comp_π, Category.assoc, hi, ← Category.assoc]
                  exact congrArg (· ≫ isoDist.hom) (hm ⟨i⟩)
              change m' = _; rw [← Category.comp_id m', ← isoI.hom_inv_id, ← Category.assoc, hhom]
              rfl }⟩

end ModelLimitHelpers

section KleisliReconstruction

/-- Evaluation datum on cartesian powers `∏ᶜ (_ : I) ↦ X` for building a `Monad.toLawvereTheory M`
model on `X : C`. -/
protected structure KleisliClone (M : Monad (Type u)) {C : Type u₁} [Category.{v₁} C]
    [Limits.HasProducts.{u} C] (X : C) where
  /-- Operation evaluation `M.obj I → ((∏ᶜ fun _ : I ↦ X) ⟶ X)`. -/
  eval : ∀ I : Type u, M.obj I → ((∏ᶜ fun _ : I ↦ X) ⟶ X)
  /-- Compatibility with the monad unit `M.η`. -/
  eval_η : ∀ (I : Type u) (i : I), eval I (M.η.app I i) = Limits.Pi.π (fun _ : I ↦ X) i
  /-- Compatibility with monad composition `M.μ` and `M.map`. -/
  eval_bind : ∀ (I J : Type u) (φ : J → M.obj I) (ψ : M.obj J),
    Limits.Pi.lift (fun j ↦ eval I (φ j)) ≫ eval J ψ = eval I (M.μ.app I (M.map (↾φ) ψ))

/-- Construct a `C`-model of `Monad.toLawvereTheory M` from a `KleisliClone M X` action. -/
@[expose] protected noncomputable def kleisliToModel {M : Monad (Type u)} {C : Type u₁}
    [Category.{v₁} C] [Limits.HasProducts.{u} C] {X : C} (d : LawvereTheory.KleisliClone M X) :
    (Monad.toLawvereTheory M).Model C :=
  let F : (Monad.toLawvereTheory M).L ⥤ C :=
    { obj := fun Z ↦ ∏ᶜ fun _ : Z.unop.of ↦ X
      map := fun {Z _} f ↦ Limits.Pi.lift fun w ↦ d.eval Z.unop.of (f.unop.of w)
      map_id := fun Z ↦ Limits.Pi.hom_ext _ _ fun z ↦ by
        simp only [Limits.Pi.lift_comp_π, Category.id_comp]; exact d.eval_η Z.unop.of z
      map_comp := fun {Z W _} f g ↦ Limits.Pi.hom_ext _ _ fun v ↦ by
        simp only [Limits.Pi.lift_comp_π, Category.assoc]
        exact (d.eval_bind Z.unop.of W.unop.of f.unop.of (g.unop.of v)).symm }
  ⟨F, by
    exact toModelObj_isModel_of_proj F X (fun _ ↦ rfl) (fun I i ↦ by
      change Limits.Pi.lift (fun _ ↦ d.eval I (M.η.app I i)) ≫ 𝟙 _ ≫
          Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ X) PUnit.unit =
        𝟙 _ ≫ Limits.Pi.π (fun _ : I ↦ X) i
      simp [d.eval_η I i])⟩

/-- Object action of `(kleisliToModel d).obj`. -/
@[simp] protected lemma kleisliToModel_obj_obj {M : Monad (Type u)} {C : Type u₁} [Category.{v₁} C]
    [Limits.HasProducts.{u} C] {X : C} (d : LawvereTheory.KleisliClone M X)
    (Z : (Monad.toLawvereTheory M).L) :
    (LawvereTheory.kleisliToModel d).obj.obj Z = ∏ᶜ fun _ : Z.unop.of ↦ X := by rfl

/-- Object isomorphism `(kleisliToModel d).obj.obj Z ≅ ∏ᶜ fun _ : Z.unop.of ↦ X`. -/
@[expose] protected noncomputable def kleisliToModelObjIso {M : Monad (Type u)} {C : Type u₁}
    [Category.{v₁} C] [Limits.HasProducts.{u} C] {X : C} (d : LawvereTheory.KleisliClone M X)
    (Z : (Monad.toLawvereTheory M).L) :
    (LawvereTheory.kleisliToModel d).obj.obj Z ≅ ∏ᶜ fun _ : Z.unop.of ↦ X :=
  Iso.refl _

/-- Morphism action of `(kleisliToModel d).obj`. -/
@[simp] protected lemma kleisliToModel_obj_map {M : Monad (Type u)} {C : Type u₁} [Category.{v₁} C]
    [Limits.HasProducts.{u} C] {X : C} (d : LawvereTheory.KleisliClone M X)
    {Z W : (Monad.toLawvereTheory M).L} (f : Z ⟶ W) :
    (LawvereTheory.kleisliToModelObjIso d Z).inv ≫
        (LawvereTheory.kleisliToModel d).obj.map f ≫
        (LawvereTheory.kleisliToModelObjIso d W).hom =
      Limits.Pi.lift fun w ↦ d.eval Z.unop.of (f.unop.of w) := by
  dsimp [LawvereTheory.kleisliToModel, LawvereTheory.kleisliToModelObjIso]
  rw [Category.id_comp, Category.comp_id]

/-- Projection evaluation of `(kleisliToModel d).obj.map f`. -/
protected lemma kleisliToModel_map_π {M : Monad (Type u)} {C : Type u₁} [Category.{v₁} C]
    [Limits.HasProducts.{u} C] {X : C} (d : LawvereTheory.KleisliClone M X)
    {Z W : (Monad.toLawvereTheory M).L} (f : Z ⟶ W) (w : W.unop.of) :
    (LawvereTheory.kleisliToModel d).obj.map f ≫ (LawvereTheory.kleisliToModelObjIso d W).hom ≫
        Limits.Pi.π (fun _ : W.unop.of ↦ X) w =
      (LawvereTheory.kleisliToModelObjIso d Z).hom ≫ d.eval Z.unop.of (f.unop.of w) :=
  calc (LawvereTheory.kleisliToModel d).obj.map f ≫
        (LawvereTheory.kleisliToModelObjIso d W).hom ≫ Limits.Pi.π (fun _ : W.unop.of ↦ X) w
      = ((LawvereTheory.kleisliToModelObjIso d Z).hom ≫
          (LawvereTheory.kleisliToModelObjIso d Z).inv) ≫
          (LawvereTheory.kleisliToModel d).obj.map f ≫
          (LawvereTheory.kleisliToModelObjIso d W).hom ≫
          Limits.Pi.π (fun _ : W.unop.of ↦ X) w := by rw [Iso.hom_inv_id, Category.id_comp]
    _ = (LawvereTheory.kleisliToModelObjIso d Z).hom ≫
          ((LawvereTheory.kleisliToModelObjIso d Z).inv ≫
          (LawvereTheory.kleisliToModel d).obj.map f ≫
          (LawvereTheory.kleisliToModelObjIso d W).hom) ≫
          Limits.Pi.π (fun _ : W.unop.of ↦ X) w := by simp only [Category.assoc]
    _ = (LawvereTheory.kleisliToModelObjIso d Z).hom ≫ d.eval Z.unop.of (f.unop.of w) := by
          rw [LawvereTheory.kleisliToModel_obj_map, Limits.Pi.lift_comp_π]

/-- Morphism between reconstructed Kleisli models induced by a compatible `f : X ⟶ Y`. -/
@[expose] protected noncomputable def kleisliToModelMap {M : Monad (Type u)} {C : Type u₁}
    [Category.{v₁} C] [Limits.HasProducts.{u} C] {X Y : C} (d₁ : LawvereTheory.KleisliClone M X)
    (d₂ : LawvereTheory.KleisliClone M Y) (f : X ⟶ Y) (hf : ∀ (I : Type u) (t : M.obj I),
      d₁.eval I t ≫ f = Limits.Pi.map (fun _ : I ↦ f) ≫ d₂.eval I t) :
    LawvereTheory.kleisliToModel d₁ ⟶ LawvereTheory.kleisliToModel d₂ :=
  ⟨{ app := fun Z ↦ (LawvereTheory.kleisliToModelObjIso d₁ Z).hom ≫
        Limits.Pi.map (fun _ : Z.unop.of ↦ f) ≫
        (LawvereTheory.kleisliToModelObjIso d₂ Z).inv
     naturality := fun {Z W} g ↦ by
       dsimp [LawvereTheory.kleisliToModel, LawvereTheory.kleisliToModelObjIso]
       apply Limits.Pi.hom_ext; intro w
       simp only [Category.id_comp, Category.comp_id, Category.assoc, Limits.Pi.map_π,
         Limits.Pi.lift_comp_π, Limits.Pi.lift_comp_π_assoc]
       exact hf Z.unop.of (g.unop.of w) }⟩

/-- Component action of `LawvereTheory.kleisliToModelMap`. -/
@[simp] protected lemma kleisliToModelMap_hom_app {M : Monad (Type u)} {C : Type u₁}
    [Category.{v₁} C] [Limits.HasProducts.{u} C] {X Y : C}
    (d₁ : LawvereTheory.KleisliClone M X) (d₂ : LawvereTheory.KleisliClone M Y)
    (f : X ⟶ Y) (hf : ∀ (I : Type u) (t : M.obj I),
      d₁.eval I t ≫ f = Limits.Pi.map (fun _ : I ↦ f) ≫ d₂.eval I t)
    (Z : (Monad.toLawvereTheory M).L) :
    (LawvereTheory.kleisliToModelMap d₁ d₂ f hf).hom.app Z =
      (LawvereTheory.kleisliToModelObjIso d₁ Z).hom ≫
        Limits.Pi.map (fun _ : Z.unop.of ↦ f) ≫
        (LawvereTheory.kleisliToModelObjIso d₂ Z).inv := by rfl

/-- Natural isomorphism `Mod ≅ kleisliToModel d` when `d.eval` matches `Mod.obj.map`. -/
@[expose] protected noncomputable def kleisliToModelIso {M : Monad (Type u)} {C : Type u₁}
    [Category.{v₁} C] [Limits.HasProducts.{u} C] (Mod : (Monad.toLawvereTheory M).Model C)
    (d : LawvereTheory.KleisliClone M (Mod.obj.obj (Monad.toLawvereTheory M).distinguished))
    (heval : ∀ (I : Type u) (t : M.obj I),
      ((LawvereTheory.modelKleisliPowerLimit Mod I).conePointUniqueUpToIso
          (Limits.productIsProduct
            (fun _ : I ↦ Mod.obj.obj (Monad.toLawvereTheory M).distinguished))).hom ≫
          d.eval I t =
        Mod.obj.map (Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ t⟩ :
          Kleisli.mk M PUnit ⟶ Kleisli.mk M I))) :
    Mod ≅ LawvereTheory.kleisliToModel d :=
  let isoZ (Z : (Monad.toLawvereTheory M).L) :
      Mod.obj.obj Z ≅ (LawvereTheory.kleisliToModel d).obj.obj Z :=
    (LawvereTheory.modelKleisliPowerLimit Mod Z.unop.of).conePointUniqueUpToIso
      (Limits.productIsProduct
        (fun _ : Z.unop.of ↦ Mod.obj.obj (Monad.toLawvereTheory M).distinguished)) ≪≫
      (LawvereTheory.kleisliToModelObjIso d Z).symm
  let α : Mod.obj ≅ (LawvereTheory.kleisliToModel d).obj :=
    NatIso.ofComponents (fun Z ↦ isoZ Z) fun {Z W} f ↦ by
      rw [← cancel_mono (LawvereTheory.kleisliToModelObjIso d W).hom]
      apply Limits.Pi.hom_ext; intro w
      have hπ : ((LawvereTheory.modelKleisliPowerLimit Mod W.unop.of).conePointUniqueUpToIso
            (Limits.productIsProduct _)).hom ≫ Limits.Pi.π _ w =
          Mod.obj.map (Monad.kleisliPowerProj M W.unop.of w) :=
        Limits.IsLimit.conePointUniqueUpToIso_hom_comp
          (LawvereTheory.modelKleisliPowerLimit Mod W.unop.of) (Limits.productIsProduct _) ⟨w⟩
      have hisoW : (isoZ W).hom ≫ (LawvereTheory.kleisliToModelObjIso d W).hom =
          ((LawvereTheory.modelKleisliPowerLimit Mod W.unop.of).conePointUniqueUpToIso
            (Limits.productIsProduct _)).hom := by
        dsimp [isoZ]; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have hisoZ : (isoZ Z).hom ≫ (LawvereTheory.kleisliToModel d).obj.map f ≫
            (LawvereTheory.kleisliToModelObjIso d W).hom =
          ((LawvereTheory.modelKleisliPowerLimit Mod Z.unop.of).conePointUniqueUpToIso
            (Limits.productIsProduct _)).hom ≫
            Limits.Pi.lift fun v ↦ d.eval Z.unop.of (f.unop.of v) := by
        dsimp [isoZ]
        rw [Category.assoc, LawvereTheory.kleisliToModel_obj_map]
      calc ((Mod.obj.map f ≫ (isoZ W).hom) ≫
            (LawvereTheory.kleisliToModelObjIso d W).hom) ≫ Limits.Pi.π _ w
          = Mod.obj.map f ≫ (((isoZ W).hom ≫
              (LawvereTheory.kleisliToModelObjIso d W).hom) ≫ Limits.Pi.π _ w) := by
            simp only [Category.assoc]
        _ = Mod.obj.map f ≫ Mod.obj.map (Monad.kleisliPowerProj M W.unop.of w) := by
            rw [hisoW, hπ]
        _ = Mod.obj.map (f ≫ Monad.kleisliPowerProj M W.unop.of w) := (Mod.obj.map_comp _ _).symm
        _ = Mod.obj.map (Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ f.unop.of w⟩ :
              Kleisli.mk M PUnit ⟶ Kleisli.mk M Z.unop.of)) := by
            congr 1; apply Quiver.Hom.unop_inj; apply Kleisli.hom_ext; ext ⟨⟩
            change M.μ.app Z.unop.of (M.map f.unop.of (M.η.app W.unop.of w)) = f.unop.of w
            have hn := ConcreteCategory.congr_hom (M.η.naturality f.unop.of) w
            have hlu := ConcreteCategory.congr_hom (M.left_unit Z.unop.of) (f.unop.of w)
            dsimp at hn hlu; rw [← hn, hlu]
        _ = ((LawvereTheory.modelKleisliPowerLimit Mod Z.unop.of).conePointUniqueUpToIso
              (Limits.productIsProduct _)).hom ≫ d.eval Z.unop.of (f.unop.of w) :=
            (heval Z.unop.of (f.unop.of w)).symm
        _ = (((isoZ Z).hom ≫ (LawvereTheory.kleisliToModel d).obj.map f) ≫
              (LawvereTheory.kleisliToModelObjIso d W).hom) ≫ Limits.Pi.π _ w := by
            rw [Category.assoc (isoZ Z).hom, hisoZ, Category.assoc, Limits.Pi.lift_comp_π]
  { hom := ⟨α.hom⟩, inv := ⟨α.inv⟩
    hom_inv_id := by ext Z; exact α.hom_inv_id_app Z
    inv_hom_id := by ext Z; exact α.inv_hom_id_app Z }

/-- Forward component of `LawvereTheory.kleisliToModelIso` at `Z`. -/
protected lemma kleisliToModelIso_hom_hom_app {M : Monad (Type u)} {C : Type u₁} [Category.{v₁} C]
    [Limits.HasProducts.{u} C] (Mod : (Monad.toLawvereTheory M).Model C)
    (d : LawvereTheory.KleisliClone M (Mod.obj.obj (Monad.toLawvereTheory M).distinguished))
    (heval : ∀ (I : Type u) (t : M.obj I),
      ((LawvereTheory.modelKleisliPowerLimit Mod I).conePointUniqueUpToIso
          (Limits.productIsProduct
            (fun _ : I ↦ Mod.obj.obj (Monad.toLawvereTheory M).distinguished))).hom ≫
          d.eval I t =
        Mod.obj.map (Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ t⟩ :
          Kleisli.mk M PUnit ⟶ Kleisli.mk M I))) (Z : (Monad.toLawvereTheory M).L) :
    (LawvereTheory.kleisliToModelIso Mod d heval).hom.hom.app Z ≫
        (LawvereTheory.kleisliToModelObjIso d Z).hom =
      ((LawvereTheory.modelKleisliPowerLimit Mod Z.unop.of).conePointUniqueUpToIso
        (Limits.productIsProduct
          (fun _ : Z.unop.of ↦ Mod.obj.obj (Monad.toLawvereTheory M).distinguished))).hom := by
  dsimp [LawvereTheory.kleisliToModelIso]
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Naturality of `LawvereTheory.kleisliToModelIso` across a model morphism `η`. -/
protected lemma kleisliUnitNat {M : Monad (Type u)} {C : Type u₁} [Category.{v₁} C]
    [Limits.HasProducts.{u} C] {M₁ M₂ : (Monad.toLawvereTheory M).Model C} (η : M₁ ⟶ M₂)
    (d₁ : LawvereTheory.KleisliClone M (M₁.obj.obj (Monad.toLawvereTheory M).distinguished))
    (d₂ : LawvereTheory.KleisliClone M (M₂.obj.obj (Monad.toLawvereTheory M).distinguished))
    (h₁ : ∀ (I : Type u) (t : M.obj I),
      ((LawvereTheory.modelKleisliPowerLimit M₁ I).conePointUniqueUpToIso
          (Limits.productIsProduct
            (fun _ : I ↦ M₁.obj.obj (Monad.toLawvereTheory M).distinguished))).hom ≫
          d₁.eval I t =
        M₁.obj.map (Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ t⟩ :
          Kleisli.mk M PUnit ⟶ Kleisli.mk M I)))
    (h₂ : ∀ (I : Type u) (t : M.obj I),
      ((LawvereTheory.modelKleisliPowerLimit M₂ I).conePointUniqueUpToIso
          (Limits.productIsProduct
            (fun _ : I ↦ M₂.obj.obj (Monad.toLawvereTheory M).distinguished))).hom ≫
          d₂.eval I t =
        M₂.obj.map (Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ t⟩ :
          Kleisli.mk M PUnit ⟶ Kleisli.mk M I)))
    (hf : ∀ I t,
      d₁.eval I t ≫ η.hom.app (Monad.toLawvereTheory M).distinguished =
        Limits.Pi.map (fun _ : I ↦ η.hom.app (Monad.toLawvereTheory M).distinguished) ≫
          d₂.eval I t) :
    η ≫ (LawvereTheory.kleisliToModelIso M₂ d₂ h₂).hom =
      (LawvereTheory.kleisliToModelIso M₁ d₁ h₁).hom ≫
        LawvereTheory.kleisliToModelMap d₁ d₂ _ hf := by
  ext Z
  rw [← cancel_mono (LawvereTheory.kleisliToModelObjIso d₂ Z).hom]
  apply Limits.Pi.hom_ext; intro z
  have hπ1 : ((LawvereTheory.modelKleisliPowerLimit M₁ Z.unop.of).conePointUniqueUpToIso
        (Limits.productIsProduct _)).hom ≫ Limits.Pi.π _ z =
      M₁.obj.map (Monad.kleisliPowerProj M Z.unop.of z) :=
    Limits.IsLimit.conePointUniqueUpToIso_hom_comp
      (LawvereTheory.modelKleisliPowerLimit M₁ Z.unop.of) (Limits.productIsProduct _) ⟨z⟩
  have hπ2 : ((LawvereTheory.modelKleisliPowerLimit M₂ Z.unop.of).conePointUniqueUpToIso
        (Limits.productIsProduct _)).hom ≫ Limits.Pi.π _ z =
      M₂.obj.map (Monad.kleisliPowerProj M Z.unop.of z) :=
    Limits.IsLimit.conePointUniqueUpToIso_hom_comp
      (LawvereTheory.modelKleisliPowerLimit M₂ Z.unop.of) (Limits.productIsProduct _) ⟨z⟩
  have hnat : η.hom.app Z ≫ M₂.obj.map (Monad.kleisliPowerProj M Z.unop.of z) =
      M₁.obj.map (Monad.kleisliPowerProj M Z.unop.of z) ≫
        η.hom.app (Monad.toLawvereTheory M).distinguished :=
    (η.hom.naturality (Monad.kleisliPowerProj M Z.unop.of z)).symm
  calc ((η ≫ (LawvereTheory.kleisliToModelIso M₂ d₂ h₂).hom).hom.app Z ≫
        (LawvereTheory.kleisliToModelObjIso d₂ Z).hom) ≫ Limits.Pi.π _ z
      = η.hom.app Z ≫ (((LawvereTheory.kleisliToModelIso M₂ d₂ h₂).hom.hom.app Z ≫
          (LawvereTheory.kleisliToModelObjIso d₂ Z).hom) ≫ Limits.Pi.π _ z) := by
        rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]; simp only [Category.assoc]
    _ = η.hom.app Z ≫ M₂.obj.map (Monad.kleisliPowerProj M Z.unop.of z) := by
        rw [LawvereTheory.kleisliToModelIso_hom_hom_app, hπ2]
    _ = M₁.obj.map (Monad.kleisliPowerProj M Z.unop.of z) ≫
          η.hom.app (Monad.toLawvereTheory M).distinguished :=
        hnat
    _ = (((LawvereTheory.modelKleisliPowerLimit M₁ Z.unop.of).conePointUniqueUpToIso
          (Limits.productIsProduct _)).hom ≫ Limits.Pi.π _ z) ≫
        η.hom.app (Monad.toLawvereTheory M).distinguished := by rw [hπ1]
    _ = (((LawvereTheory.kleisliToModelIso M₁ d₁ h₁).hom ≫
          LawvereTheory.kleisliToModelMap d₁ d₂ _ hf).hom.app Z ≫
          (LawvereTheory.kleisliToModelObjIso d₂ Z).hom) ≫ Limits.Pi.π _ z := by
        rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
          LawvereTheory.kleisliToModelMap_hom_app]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Limits.Pi.map_π]
        rw [← Category.assoc ((LawvereTheory.kleisliToModelIso M₁ d₁ h₁).hom.hom.app Z),
          LawvereTheory.kleisliToModelIso_hom_hom_app, ← Category.assoc]

/-- Triangle identity helper for `LawvereTheory.kleisliToModelIso` at
`(Monad.toLawvereTheory M).distinguished`. -/
protected lemma kleisliFunctorUnitIsoComp {M : Monad (Type u)} {C : Type u₁} [Category.{v₁} C]
    [Limits.HasProducts.{u} C] (Mod : (Monad.toLawvereTheory M).Model C)
    (d : LawvereTheory.KleisliClone M (Mod.obj.obj (Monad.toLawvereTheory M).distinguished))
    (h : ∀ (I : Type u) (t : M.obj I),
      ((LawvereTheory.modelKleisliPowerLimit Mod I).conePointUniqueUpToIso
          (Limits.productIsProduct
            (fun _ : I ↦ Mod.obj.obj (Monad.toLawvereTheory M).distinguished))).hom ≫
          d.eval I t =
        Mod.obj.map (Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ t⟩ :
          Kleisli.mk M PUnit ⟶ Kleisli.mk M I))) :
    (LawvereTheory.kleisliToModelIso Mod d h).hom.hom.app (Monad.toLawvereTheory M).distinguished ≫
        (LawvereTheory.kleisliToModelObjIso d (Monad.toLawvereTheory M).distinguished).hom ≫
        Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ Mod.obj.obj (Monad.toLawvereTheory M).distinguished)
          PUnit.unit =
      𝟙 (Mod.obj.obj (Monad.toLawvereTheory M).distinguished) := by
  have hπ : ((LawvereTheory.modelKleisliPowerLimit Mod PUnit.{u + 1}).conePointUniqueUpToIso
        (Limits.productIsProduct _)).hom ≫
      Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ Mod.obj.obj (Monad.toLawvereTheory M).distinguished)
        PUnit.unit =
      Mod.obj.map (Monad.kleisliPowerProj M PUnit.{u + 1} PUnit.unit) :=
    Limits.IsLimit.conePointUniqueUpToIso_hom_comp
      (LawvereTheory.modelKleisliPowerLimit Mod PUnit.{u + 1}) (Limits.productIsProduct _)
      ⟨PUnit.unit⟩
  have hid : Monad.kleisliPowerProj M PUnit.{u + 1} PUnit.unit =
      𝟙 (Monad.toLawvereTheory M).distinguished := by
    apply Quiver.Hom.unop_inj; apply Kleisli.hom_ext; ext ⟨⟩; rfl
  rw [← Category.assoc, LawvereTheory.kleisliToModelIso_hom_hom_app, hπ, hid, Mod.obj.map_id]

end KleisliReconstruction

section ModelCartesianHelpers

/-- Left-unit law for an internal operation on a model in a cartesian monoidal category. -/
protected lemma model_bin_one_mul {T : LawvereTheory.{u, u, u + 1}} {C : Type u₁} [Category.{v₁} C]
    [CartesianMonoidalCategory C] (M : T.Model C) (op₀ : T.power PEmpty.{u + 1} ⟶ T.distinguished)
    (op₂ : T.power (ULift.{u} Bool) ⟶ T.distinguished)
    (hdiag : T.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
      (T.isTerminalPowerPEmpty.from T.distinguished ≫ op₀) (𝟙 T.distinguished)) ≫ op₂ =
      𝟙 T.distinguished) :
    let X := M.obj.obj T.distinguished
    ((LawvereTheory.modelIsTerminalPEmpty M).from (𝟙_ C) ≫ M.obj.map op₀) ▷ X ≫
        LawvereTheory.modelBoolLift M (fst X X) (snd X X) ≫ M.obj.map op₂ = (λ_ X).hom := by
  intro X
  have hfst : ((LawvereTheory.modelIsTerminalPEmpty M).from (𝟙_ C) ≫ M.obj.map op₀) ▷ X ≫
      fst X X = (LawvereTheory.modelIsTerminalPEmpty M).from (𝟙_ C ⊗ X) ≫ M.obj.map op₀ := by
    rw [whiskerRight_fst, ← Category.assoc]
    congr 1; exact (LawvereTheory.modelIsTerminalPEmpty M).hom_ext _ _
  rw [← Category.assoc, LawvereTheory.comp_modelBoolLift, hfst, whiskerRight_snd,
    ← CartesianMonoidalCategory.leftUnitor_hom]
  exact LawvereTheory.model_bin_const_left M (λ_ X).hom op₀ op₂ hdiag

/-- Right-unit law for an internal operation on a model in a cartesian monoidal category. -/
protected lemma model_bin_mul_one {T : LawvereTheory.{u, u, u + 1}} {C : Type u₁} [Category.{v₁} C]
    [CartesianMonoidalCategory C] (M : T.Model C) (op₀ : T.power PEmpty.{u + 1} ⟶ T.distinguished)
    (op₂ : T.power (ULift.{u} Bool) ⟶ T.distinguished)
    (hdiag : T.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
      (𝟙 T.distinguished) (T.isTerminalPowerPEmpty.from T.distinguished ≫ op₀)) ≫ op₂ =
      𝟙 T.distinguished) :
    let X := M.obj.obj T.distinguished
    X ◁ ((LawvereTheory.modelIsTerminalPEmpty M).from (𝟙_ C) ≫ M.obj.map op₀) ≫
        LawvereTheory.modelBoolLift M (fst X X) (snd X X) ≫ M.obj.map op₂ = (ρ_ X).hom := by
  intro X
  have hsnd : X ◁ ((LawvereTheory.modelIsTerminalPEmpty M).from (𝟙_ C) ≫ M.obj.map op₀) ≫
      snd X X = (LawvereTheory.modelIsTerminalPEmpty M).from (X ⊗ 𝟙_ C) ≫ M.obj.map op₀ := by
    rw [whiskerLeft_snd, ← Category.assoc]
    congr 1; exact (LawvereTheory.modelIsTerminalPEmpty M).hom_ext _ _
  rw [← Category.assoc, LawvereTheory.comp_modelBoolLift, whiskerLeft_fst, hsnd,
    ← CartesianMonoidalCategory.rightUnitor_hom]
  exact LawvereTheory.model_bin_const_right M (ρ_ X).hom op₀ op₂ hdiag

/-- Associativity law for an internal operation on a model in a cartesian monoidal category. -/
protected lemma model_bin_assoc {T : LawvereTheory.{u, u, u + 1}} {C : Type u₁} [Category.{v₁} C]
    [CartesianMonoidalCategory C] (M : T.Model C) (opA : T.power (ULift.{u} Bool) ⟶ T.distinguished)
    (hdiag :
      let p : Fin 3 → (T.power (ULift.{u} (Fin 3)) ⟶ T.distinguished) :=
        fun i ↦ Limits.Pi.π _ (ULift.up i)
      T.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
        (T.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p 0) (p 1)) ≫ opA) (p 2)) ≫ opA =
      T.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk
        (p 0) (T.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (p 1) (p 2)) ≫ opA)) ≫ opA) :
    let X := M.obj.obj T.distinguished
    let μ := LawvereTheory.modelBoolLift M (fst X X) (snd X X) ≫ M.obj.map opA
    μ ▷ X ≫ μ = (α_ X X X).hom ≫ X ◁ μ ≫ μ := by
  intro X μ
  have hL : μ ▷ X ≫ μ = LawvereTheory.modelBoolLift M
      (LawvereTheory.modelBoolLift M (fst (X ⊗ X) X ≫ fst X X) (fst (X ⊗ X) X ≫ snd X X) ≫
        M.obj.map opA)
      (snd (X ⊗ X) X) ≫ M.obj.map opA := by
    dsimp only [μ]
    rw [← Category.assoc, LawvereTheory.comp_modelBoolLift, whiskerRight_fst, whiskerRight_snd,
      ← Category.assoc (fst (X ⊗ X) X), LawvereTheory.comp_modelBoolLift]
  have hR : (α_ X X X).hom ≫ X ◁ μ ≫ μ = LawvereTheory.modelBoolLift M
      (fst (X ⊗ X) X ≫ fst X X)
      (LawvereTheory.modelBoolLift M (fst (X ⊗ X) X ≫ snd X X) (snd (X ⊗ X) X) ≫
        M.obj.map opA) ≫ M.obj.map opA := by
    have hstep : X ◁ μ ≫ μ = LawvereTheory.modelBoolLift M (fst X (X ⊗ X))
        (LawvereTheory.modelBoolLift M (snd X (X ⊗ X) ≫ fst X X)
          (snd X (X ⊗ X) ≫ snd X X) ≫ M.obj.map opA) ≫ M.obj.map opA := by
      dsimp only [μ]
      rw [← Category.assoc, LawvereTheory.comp_modelBoolLift, whiskerLeft_fst, whiskerLeft_snd,
        ← Category.assoc (snd X (X ⊗ X)), LawvereTheory.comp_modelBoolLift]
    rw [hstep, ← Category.assoc, LawvereTheory.comp_modelBoolLift, associator_hom_fst,
      ← Category.assoc (α_ X X X).hom, LawvereTheory.comp_modelBoolLift,
      associator_hom_snd_fst, associator_hom_snd_snd]
  rw [hL, hR]
  exact LawvereTheory.model_bin_assoc_eval M _ _ _ opA hdiag

/-- Inverse cancellation law for an internal operation on a model in a cartesian monoidal
category. -/
protected lemma model_bin_inv {T : LawvereTheory.{u, u, u + 1}} {C : Type u₁} [Category.{v₁} C]
    [CartesianMonoidalCategory C] (M : T.Model C) (op₀ : T.power PEmpty.{u + 1} ⟶ T.distinguished)
    (op₂ : T.power (ULift.{u} Bool) ⟶ T.distinguished) (u v : T.distinguished ⟶ T.distinguished)
    (hdiag : T.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk u v) ≫ op₂ =
      T.isTerminalPowerPEmpty.from T.distinguished ≫ op₀) :
    let X := M.obj.obj T.distinguished
    lift (M.obj.map u) (M.obj.map v) ≫ LawvereTheory.modelBoolLift M (fst X X) (snd X X) ≫
        M.obj.map op₂ =
      toUnit X ≫ (LawvereTheory.modelIsTerminalPEmpty M).from (𝟙_ C) ≫ M.obj.map op₀ := by
  intro X
  rw [← Category.assoc, LawvereTheory.comp_modelBoolLift, lift_fst, lift_snd]
  conv_lhs => arg 1; arg 2; rw [← Category.id_comp (M.obj.map u)]
  conv_lhs => arg 1; arg 3; rw [← Category.id_comp (M.obj.map v)]
  rw [← LawvereTheory.comp_map_powerBoolLift M (𝟙 X), Category.assoc, ← M.obj.map_comp, hdiag,
    M.obj.map_comp, ← Category.assoc, LawvereTheory.comp_map_fromPEmpty M (𝟙 X),
    ← Category.assoc]
  congr 1; exact (LawvereTheory.modelIsTerminalPEmpty M).hom_ext _ _

/-- Naturality preservation of a nullary constant under a model morphism `η`. -/
protected lemma model_hom_const {T : LawvereTheory.{u, u, u + 1}} {C : Type u₁} [Category.{v₁} C]
    [CartesianMonoidalCategory C] {M₁ M₂ : T.Model C} (η : M₁ ⟶ M₂)
    (op₀ : T.power PEmpty.{u + 1} ⟶ T.distinguished) :
    ((LawvereTheory.modelIsTerminalPEmpty M₁).from (𝟙_ C) ≫ M₁.obj.map op₀) ≫
        η.hom.app T.distinguished =
      (LawvereTheory.modelIsTerminalPEmpty M₂).from (𝟙_ C) ≫ M₂.obj.map op₀ := by
  rw [Category.assoc, η.hom.naturality, ← Category.assoc]
  congr 1; exact (LawvereTheory.modelIsTerminalPEmpty M₂).hom_ext _ _

/-- Naturality preservation of a binary operation under a model morphism `η`. -/
protected lemma model_hom_bin {T : LawvereTheory.{u, u, u + 1}} {C : Type u₁} [Category.{v₁} C]
    [CartesianMonoidalCategory C] {M₁ M₂ : T.Model C} (η : M₁ ⟶ M₂)
    (op₂ : T.power (ULift.{u} Bool) ⟶ T.distinguished) :
    (LawvereTheory.modelBoolLift M₁ (fst _ _) (snd _ _) ≫ M₁.obj.map op₂) ≫
        η.hom.app T.distinguished =
      (η.hom.app T.distinguished ⊗ₘ η.hom.app T.distinguished) ≫
        LawvereTheory.modelBoolLift M₂ (fst _ _) (snd _ _) ≫ M₂.obj.map op₂ := by
  rw [Category.assoc, η.hom.naturality, ← Category.assoc, LawvereTheory.modelBoolLift_comp_hom,
    ← Category.assoc (η.hom.app _ ⊗ₘ η.hom.app _), LawvereTheory.comp_modelBoolLift,
    tensorHom_fst, tensorHom_snd]

end ModelCartesianHelpers

end LawvereTheory

section GroupCartesianEquivalence

open LawvereTheory
open scoped MonObj

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]

namespace grpLawvereTheory

/-- Internal group-object structure induced on `M.obj.obj grpLawvereTheory.distinguished` by a
model `M`. -/
@[expose, instance_reducible]
protected noncomputable def modelToGrpObj (M : grpLawvereTheory.{u}.Model C) :
    GrpObj (M.obj.obj grpLawvereTheory.distinguished) where
  one := (LawvereTheory.modelIsTerminalPEmpty M).from (𝟙_ C) ≫ M.obj.map grpTheoryOne
  mul := LawvereTheory.modelBoolLift M (fst _ _) (snd _ _) ≫ M.obj.map grpTheoryMul
  inv := M.obj.map grpTheoryInv
  one_mul := LawvereTheory.model_bin_one_mul M grpTheoryOne grpTheoryMul grpTheoryOne_mul
  mul_one := LawvereTheory.model_bin_mul_one M grpTheoryOne grpTheoryMul grpTheoryMul_one
  mul_assoc := LawvereTheory.model_bin_assoc M grpTheoryMul grpTheoryMul_assoc
  left_inv := by
    have h := LawvereTheory.model_bin_inv M grpTheoryOne grpTheoryMul grpTheoryInv (𝟙 _)
      grpTheoryInv_mul_cancel
    rwa [M.obj.map_id] at h
  right_inv := by
    have h := LawvereTheory.model_bin_inv M grpTheoryOne grpTheoryMul (𝟙 _) grpTheoryInv
      grpTheoryMul_inv_cancel
    rwa [M.obj.map_id] at h

/-- Internal monoid-homomorphism proof for the component of a model morphism `α` at
`grpLawvereTheory.distinguished`. -/
protected lemma modelToGrpHom {M₁ M₂ : grpLawvereTheory.{u}.Model C} (α : M₁ ⟶ M₂) :
    let _ := grpLawvereTheory.modelToGrpObj M₁; let _ := grpLawvereTheory.modelToGrpObj M₂
    IsMonHom (α.hom.app grpLawvereTheory.distinguished) :=
  let _ := grpLawvereTheory.modelToGrpObj M₁; let _ := grpLawvereTheory.modelToGrpObj M₂
  { one_hom := LawvereTheory.model_hom_const α grpTheoryOne
    mul_hom := LawvereTheory.model_hom_bin α grpTheoryMul }

private lemma freeGroup_lift_comp {Y' Y G : C} [GrpObj G] (f : Y' ⟶ Y) {I : Type u}
    (g : I → (Y ⟶ G)) (t : FreeGroup I) :
    f ≫ FreeGroup.lift g t = FreeGroup.lift (fun i ↦ f ≫ g i) t := by
  let pre : (Y ⟶ G) →* (Y' ⟶ G) :=
    { toFun := fun h ↦ f ≫ h, map_one' := by simp [Hom.one_def]
      map_mul' := fun a b ↦ MonObj.comp_mul f a b }
  have heq : pre.comp (FreeGroup.lift g) = FreeGroup.lift (fun i ↦ f ≫ g i) :=
    FreeGroup.ext_hom _ _ fun i ↦ by simp [pre]
  exact congrArg (fun φ : FreeGroup I →* (Y' ⟶ G) ↦ φ t) heq

/-- Kleisli algebraic evaluation datum associated to an internal group object `G : C`. -/
@[expose] protected noncomputable def grpObjToKleisliClone [Limits.HasProducts.{u} C] (G : C)
    [GrpObj G] : LawvereTheory.KleisliClone grpMonad.{u} G where
  eval I t := FreeGroup.lift (fun i ↦ Limits.Pi.π (fun _ : I ↦ G) i) t
  eval_η I i := FreeGroup.lift_apply_of
  eval_bind I J φ ψ := by
    let φ' : J → FreeGroup I := φ
    let ψ' : FreeGroup J := ψ
    change Limits.Pi.lift (fun j ↦ FreeGroup.lift (fun i ↦ Limits.Pi.π (fun _ : I ↦ G) i) (φ' j)) ≫
        FreeGroup.lift (fun j ↦ Limits.Pi.π (fun _ : J ↦ G) j) ψ' =
      FreeGroup.lift (fun i ↦ Limits.Pi.π (fun _ : I ↦ G) i)
        (FreeGroup.lift id (FreeGroup.map (↾φ') ψ'))
    rw [freeGroup_lift_comp]
    have hcomp : FreeGroup.lift (fun j ↦ Limits.Pi.lift
          (fun j' ↦ FreeGroup.lift (fun i ↦ Limits.Pi.π (fun _ : I ↦ G) i) (φ' j')) ≫
          Limits.Pi.π (fun _ : J ↦ G) j) =
        (FreeGroup.lift (fun i ↦ Limits.Pi.π (fun _ : I ↦ G) i)).comp
          ((FreeGroup.lift id).comp (FreeGroup.map (↾φ'))) := by
      apply FreeGroup.ext_hom; intro j; simp
    exact congrArg (fun f : FreeGroup J →* ((∏ᶜ fun _ : I ↦ G) ⟶ G) ↦ f ψ') hcomp

/-- Compatibility of `FreeGroup.lift` of product projections with `Mod.obj.map`. -/
protected lemma grp_op_eq_hom [Limits.HasProducts.{u} C] (Mod : grpLawvereTheory.{u}.Model C)
    (I : Type u) (t : FreeGroup I) :
    let _ := grpLawvereTheory.modelToGrpObj Mod
    ((LawvereTheory.modelKleisliPowerLimit Mod I).conePointUniqueUpToIso
        (Limits.productIsProduct _)).hom ≫
        FreeGroup.lift (fun i ↦ Limits.Pi.π _ i) t =
      Mod.obj.map (Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ t⟩ :
        Kleisli.mk grpMonad PUnit ⟶ Kleisli.mk grpMonad I)) := by
  let _ := grpLawvereTheory.modelToGrpObj Mod
  let X := Mod.obj.obj grpLawvereTheory.distinguished
  let P := ∏ᶜ fun _ : I ↦ X
  let isoI := (LawvereTheory.modelKleisliPowerLimit Mod I).conePointUniqueUpToIso
    (Limits.productIsProduct (fun _ : I ↦ X))
  let f (w : FreeGroup I) : op (Kleisli.mk grpMonad I) ⟶ grpLawvereTheory.distinguished :=
    Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ w⟩ :
      Kleisli.mk grpMonad PUnit ⟶ Kleisli.mk grpMonad I)
  let ψ : FreeGroup I →* (P ⟶ X) :=
    { toFun := fun w ↦ isoI.inv ≫ Mod.obj.map (f w)
      map_one' := by
        change isoI.inv ≫ Mod.obj.map (Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦
            (1 : FreeGroup I)⟩ : Kleisli.mk grpMonad PUnit ⟶ Kleisli.mk grpMonad I)) = 1
        rw [← grpLawvereTheory.fromPEmpty_op_one I, Mod.obj.map_comp, ← Category.assoc,
          LawvereTheory.comp_map_fromPEmpty Mod isoI.inv]
        change (LawvereTheory.modelIsTerminalPEmpty Mod).from P ≫ Mod.obj.map grpTheoryOne =
          toUnit P ≫ (LawvereTheory.modelIsTerminalPEmpty Mod).from (𝟙_ C) ≫
            Mod.obj.map grpTheoryOne
        rw [← Category.assoc]; congr 1
        exact (LawvereTheory.modelIsTerminalPEmpty Mod).hom_ext _ _
      map_mul' := fun u v ↦ by
        have hfw (w : FreeGroup I) :
            f w = (Monad.kleisliPowerIso grpMonad I).hom ≫ grpLawvereTheory.op I w := by
          let w' : grpMonad.obj I := w
          exact (LawvereTheory.kleisliPowerIso_hom_comp_kleisliTheoryOp grpMonad w').symm
        have hlift : grpLawvereTheory.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (f u) (f v)) =
            (Monad.kleisliPowerIso grpMonad I).hom ≫ grpLawvereTheory.isLimitPowerBoolFan.lift
              (Limits.BinaryFan.mk (grpLawvereTheory.op I u) (grpLawvereTheory.op I v)) := by
          refine grpLawvereTheory.isLimitPowerBoolFan.hom_ext fun ⟨b⟩ ↦ ?_
          cases b
          · simp only [grpLawvereTheory.powerBoolFan_pt, grpLawvereTheory.powerBoolFan_fst,
              Category.assoc]
            rw [← grpLawvereTheory.powerBoolFan_fst,
              grpLawvereTheory.isLimitPowerBoolFan.fac (Limits.BinaryFan.mk (f u) (f v))
                ⟨WalkingPair.left⟩,
              grpLawvereTheory.isLimitPowerBoolFan.fac
                (Limits.BinaryFan.mk (grpLawvereTheory.op I u) (grpLawvereTheory.op I v))
                ⟨WalkingPair.left⟩]
            exact hfw u
          · simp only [grpLawvereTheory.powerBoolFan_pt, grpLawvereTheory.powerBoolFan_snd,
              Category.assoc]
            rw [← grpLawvereTheory.powerBoolFan_snd,
              grpLawvereTheory.isLimitPowerBoolFan.fac (Limits.BinaryFan.mk (f u) (f v))
                ⟨WalkingPair.right⟩,
              grpLawvereTheory.isLimitPowerBoolFan.fac
                (Limits.BinaryFan.mk (grpLawvereTheory.op I u) (grpLawvereTheory.op I v))
                ⟨WalkingPair.right⟩]
            exact hfw v
        have hmul : grpLawvereTheory.isLimitPowerBoolFan.lift (Limits.BinaryFan.mk (f u) (f v)) ≫
            grpTheoryMul = f (u * v) := by
          rw [hlift, Category.assoc, grpLawvereTheory.lift_op_mul, ← hfw]
        rw [← hmul, Mod.obj.map_comp, ← Category.assoc,
          LawvereTheory.comp_map_powerBoolLift Mod isoI.inv]
        change LawvereTheory.modelBoolLift Mod (isoI.inv ≫ Mod.obj.map (f u))
            (isoI.inv ≫ Mod.obj.map (f v)) ≫ Mod.obj.map grpTheoryMul =
          lift (isoI.inv ≫ Mod.obj.map (f u)) (isoI.inv ≫ Mod.obj.map (f v)) ≫
            LawvereTheory.modelBoolLift Mod (fst _ _) (snd _ _) ≫ Mod.obj.map grpTheoryMul
        rw [← Category.assoc, LawvereTheory.comp_modelBoolLift, lift_fst, lift_snd] }
  have hψ : ψ = FreeGroup.lift (fun i ↦ Limits.Pi.π (fun _ : I ↦ X) i) := by
    apply FreeGroup.ext_hom; intro i
    have hproj : f (FreeGroup.of i) = Monad.kleisliPowerProj grpMonad I i := rfl
    have hlhs : ψ (FreeGroup.of i) = isoI.inv ≫ Mod.obj.map (f (FreeGroup.of i)) := rfl
    have hrhs : FreeGroup.lift (fun i ↦ Limits.Pi.π (fun _ : I ↦ X) i) (FreeGroup.of i) =
        Limits.Pi.π (fun _ : I ↦ X) i := FreeGroup.lift_apply_of
    rw [hlhs, hrhs, hproj]
    exact Limits.IsLimit.conePointUniqueUpToIso_inv_comp
      (LawvereTheory.modelKleisliPowerLimit Mod I) (Limits.productIsProduct _) ⟨i⟩
  have ht := congrArg (fun φ : FreeGroup I →* (P ⟶ X) ↦ φ t) hψ
  have hlhs : ψ t = isoI.inv ≫ Mod.obj.map (f t) := rfl
  rw [hlhs] at ht
  change ((LawvereTheory.modelKleisliPowerLimit Mod I).conePointUniqueUpToIso
      (Limits.productIsProduct (fun _ : I ↦ X))).hom ≫
      FreeGroup.lift (fun i ↦ Limits.Pi.π (fun _ : I ↦ X) i) t =
    Mod.obj.map (f t)
  rw [← ht, isoI.hom_inv_id_assoc]

end grpLawvereTheory

private lemma grpObjToKleisliClone_nat [Limits.HasProducts.{u} C] {X Y : C} [GrpObj X] [GrpObj Y]
    (f : X ⟶ Y) [IsMonHom f] (I : Type u) (t : grpMonad.obj I) :
    (grpLawvereTheory.grpObjToKleisliClone X).eval I t ≫ f =
      Limits.Pi.map (fun _ : I ↦ f) ≫ (grpLawvereTheory.grpObjToKleisliClone Y).eval I t := by
  dsimp [grpLawvereTheory.grpObjToKleisliClone]
  let t' : FreeGroup I := t
  let post : ((∏ᶜ fun _ : I ↦ X) ⟶ X) →* ((∏ᶜ fun _ : I ↦ X) ⟶ Y) :=
    { toFun := fun h ↦ h ≫ f, map_one' := by simp [Hom.one_def]
      map_mul' := fun a b ↦ MonObj.mul_comp a b f }
  let pre : ((∏ᶜ fun _ : I ↦ Y) ⟶ Y) →* ((∏ᶜ fun _ : I ↦ X) ⟶ Y) :=
    { toFun := fun h ↦ Limits.Pi.map (fun _ : I ↦ f) ≫ h
      map_one' := by simp [Hom.one_def]
      map_mul' := fun a b ↦ MonObj.comp_mul _ a b }
  have heq : post.comp (FreeGroup.lift (fun i ↦ Limits.Pi.π (fun _ : I ↦ X) i)) =
      pre.comp (FreeGroup.lift (fun i ↦ Limits.Pi.π (fun _ : I ↦ Y) i)) :=
    FreeGroup.ext_hom _ _ fun i ↦ by
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact (Limits.Pi.map_π (fun _ : I ↦ f) i).symm
  exact congrArg (fun φ : FreeGroup I →* ((∏ᶜ fun _ : I ↦ X) ⟶ Y) ↦ φ t') heq

private lemma grpCounitIsoObj_one [Limits.HasProducts.{u} C] (G : Grp C) :
    let d := grpLawvereTheory.grpObjToKleisliClone G.X
    let Mod := @LawvereTheory.kleisliToModel grpMonad.{u} C _ _ G.X d
    let _ := grpLawvereTheory.modelToGrpObj Mod
    let e : Mod.obj.obj grpLawvereTheory.distinguished ≅ G.X :=
      LawvereTheory.kleisliToModelObjIso d grpLawvereTheory.distinguished ≪≫
        { hom := Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ G.X) PUnit.unit
          inv := Limits.Pi.lift fun _ ↦ 𝟙 G.X
          hom_inv_id := Limits.Pi.hom_ext _ _ fun ⟨⟩ ↦ by simp
          inv_hom_id := by simp }
    MonObj.one ≫ e.hom = MonObj.one := by
  intro d Mod _ e
  let oneW : grpMonad.obj PEmpty.{u + 1} := (1 : FreeGroup PEmpty.{u + 1})
  let opOne : op (Kleisli.mk grpMonad PEmpty.{u + 1}) ⟶
      grpLawvereTheory.{u}.distinguished :=
    Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ oneW⟩ :
      Kleisli.mk grpMonad PUnit ⟶ Kleisli.mk grpMonad PEmpty.{u + 1})
  have h1 : Mod.obj.map grpTheoryOne ≫ e.hom =
      Mod.obj.map (Monad.kleisliPowerIso grpMonad PEmpty.{u + 1}).inv ≫
        (LawvereTheory.kleisliToModelObjIso d
          (op (Kleisli.mk grpMonad PEmpty.{u + 1}))).hom ≫
        d.eval PEmpty.{u + 1} oneW := by
    have hop : grpTheoryOne.{u} = (Monad.kleisliPowerIso grpMonad PEmpty.{u + 1}).inv ≫ opOne :=
      rfl
    rw [hop, Mod.obj.map_comp, Category.assoc]
    exact congrArg (Mod.obj.map (Monad.kleisliPowerIso grpMonad PEmpty.{u + 1}).inv ≫ ·)
      (LawvereTheory.kleisliToModel_map_π d opOne PUnit.unit)
  have hdOne : d.eval PEmpty.{u + 1} oneW = 1 :=
    map_one (FreeGroup.lift (fun i ↦ Limits.Pi.π (fun _ : PEmpty.{u + 1} ↦ G.X) i))
  change ((LawvereTheory.modelIsTerminalPEmpty Mod).from (𝟙_ C) ≫
      Mod.obj.map grpTheoryOne) ≫ e.hom = MonObj.one
  rw [Category.assoc, h1, ← Category.assoc, ← Category.assoc, hdOne, Hom.one_def,
    ← Category.assoc, Subsingleton.elim (_ ≫ toUnit _) (𝟙 (𝟙_ C)), Category.id_comp]

private lemma grpCounitIsoObj_mul [Limits.HasProducts.{u} C] (G : Grp C) :
    let d := grpLawvereTheory.grpObjToKleisliClone G.X
    let Mod := @LawvereTheory.kleisliToModel grpMonad.{u} C _ _ G.X d
    let _ := grpLawvereTheory.modelToGrpObj Mod
    let e : Mod.obj.obj grpLawvereTheory.distinguished ≅ G.X :=
      LawvereTheory.kleisliToModelObjIso d grpLawvereTheory.distinguished ≪≫
        { hom := Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ G.X) PUnit.unit
          inv := Limits.Pi.lift fun _ ↦ 𝟙 G.X
          hom_inv_id := Limits.Pi.hom_ext _ _ fun ⟨⟩ ↦ by simp
          inv_hom_id := by simp }
    MonObj.mul ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ MonObj.mul := by
  intro d Mod _ e
  have hb (i : Bool) : ((LawvereTheory.modelBoolLift Mod (fst _ _) (snd _ _) ≫
        Mod.obj.map (Monad.kleisliPowerIso grpMonad (ULift.{u} Bool)).inv) ≫
        (LawvereTheory.kleisliToModelObjIso d
          (op (Kleisli.mk grpMonad (ULift.{u} Bool)))).hom) ≫
        Limits.Pi.π (fun _ : ULift.{u} Bool ↦ G.X) (ULift.up i) =
      (Bool.casesOn i (fst _ _) (snd _ _)) ≫ e.hom := by
    have hp' : Mod.obj.map (Monad.kleisliPowerProj grpMonad (ULift.{u} Bool) (ULift.up i)) ≫
          e.hom =
        (LawvereTheory.kleisliToModelObjIso d
          (op (Kleisli.mk grpMonad (ULift.{u} Bool)))).hom ≫
          d.eval (ULift.{u} Bool) (grpMonad.η.app (ULift.{u} Bool) (ULift.up i)) :=
      LawvereTheory.kleisliToModel_map_π d
        (Monad.kleisliPowerProj grpMonad (ULift.{u} Bool) (ULift.up i)) PUnit.unit
    have hp : Mod.obj.map (Monad.kleisliPowerProj grpMonad (ULift.{u} Bool) (ULift.up i)) ≫
          e.hom =
        (LawvereTheory.kleisliToModelObjIso d
          (op (Kleisli.mk grpMonad (ULift.{u} Bool)))).hom ≫
          Limits.Pi.π (fun _ : ULift.{u} Bool ↦ G.X) (ULift.up i) :=
      hp'.trans (congrArg ((LawvereTheory.kleisliToModelObjIso d
        (op (Kleisli.mk grpMonad (ULift.{u} Bool)))).hom ≫ ·)
        (d.eval_η (ULift.{u} Bool) (ULift.up i)))
    rw [Category.assoc, Category.assoc, ← hp, ← Category.assoc (Mod.obj.map _),
      ← Mod.obj.map_comp, Monad.kleisliPowerIso_inv_comp_proj]
    cases i
    · rw [← Category.assoc, ← grpLawvereTheory.powerBoolFan_fst,
        LawvereTheory.modelBoolLift_fst]
    · rw [← Category.assoc, ← grpLawvereTheory.powerBoolFan_snd,
        LawvereTheory.modelBoolLift_snd]
  let mulW : grpMonad.obj (ULift.{u} Bool) :=
    FreeGroup.of (ULift.up false) * FreeGroup.of (ULift.up true)
  let opMul : op (Kleisli.mk grpMonad (ULift.{u} Bool)) ⟶
      grpLawvereTheory.{u}.distinguished :=
    Quiver.Hom.op (⟨↾fun _ : PUnit.{u + 1} ↦ mulW⟩ :
      Kleisli.mk grpMonad PUnit ⟶ Kleisli.mk grpMonad (ULift.{u} Bool))
  have hmul : Mod.obj.map grpTheoryMul ≫ e.hom =
      Mod.obj.map (Monad.kleisliPowerIso grpMonad (ULift.{u} Bool)).inv ≫
        (LawvereTheory.kleisliToModelObjIso d
          (op (Kleisli.mk grpMonad (ULift.{u} Bool)))).hom ≫
        d.eval (ULift.{u} Bool) mulW := by
    have hop : grpTheoryMul.{u} =
        (Monad.kleisliPowerIso grpMonad (ULift.{u} Bool)).inv ≫ opMul := rfl
    rw [hop, Mod.obj.map_comp, Category.assoc]
    exact congrArg (Mod.obj.map (Monad.kleisliPowerIso grpMonad (ULift.{u} Bool)).inv ≫ ·)
      (LawvereTheory.kleisliToModel_map_π d opMul PUnit.unit)
  have hdMul : d.eval (ULift.{u} Bool) mulW =
      Limits.Pi.π (fun _ : ULift.{u} Bool ↦ G.X) (ULift.up false) *
        Limits.Pi.π (fun _ : ULift.{u} Bool ↦ G.X) (ULift.up true) := by
    have h1 : d.eval (ULift.{u} Bool) mulW =
        d.eval (ULift.{u} Bool) (FreeGroup.of (ULift.up false)) *
          d.eval (ULift.{u} Bool) (FreeGroup.of (ULift.up true)) :=
      map_mul (FreeGroup.lift (fun i ↦ Limits.Pi.π (fun _ : ULift.{u} Bool ↦ G.X) i)) _ _
    rw [h1]
    congr 1 <;> exact d.eval_η _ _
  change (LawvereTheory.modelBoolLift Mod (fst _ _) (snd _ _) ≫
      Mod.obj.map grpTheoryMul) ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ MonObj.mul
  rw [Category.assoc, hmul, ← Category.assoc, ← Category.assoc, hdMul, MonObj.comp_mul,
    hb false, hb true, ← tensorHom_fst e.hom e.hom, ← tensorHom_snd e.hom e.hom,
    ← MonObj.comp_mul, Hom.mul_def, lift_fst_snd, Category.id_comp]

/-- Equivalence `grpLawvereTheory.{u}.Model C ≌ Grp C` for any cartesian monoidal category `C`
with `u`-small products. -/
@[expose] noncomputable def grpLawvereModelEquivGrp [Limits.HasProducts.{u} C] :
    grpLawvereTheory.{u}.Model C ≌ Grp C where
  functor :=
    { obj := fun M ↦ @Grp.mk C _ _ (M.obj.obj grpLawvereTheory.distinguished)
        (grpLawvereTheory.modelToGrpObj M)
      map := fun {M₁ M₂} α ↦
        let _ := grpLawvereTheory.modelToGrpObj M₁
        let _ := grpLawvereTheory.modelToGrpObj M₂
        @Grp.homMk C _ _ (Grp.mk (M₁.obj.obj grpLawvereTheory.distinguished))
          (Grp.mk (M₂.obj.obj grpLawvereTheory.distinguished))
          (α.hom.app grpLawvereTheory.distinguished) (grpLawvereTheory.modelToGrpHom α)
      map_id := fun _ ↦ by ext; rfl
      map_comp := fun _ _ ↦ by ext; rfl }
  inverse :=
    { obj := fun G ↦ @LawvereTheory.kleisliToModel grpMonad.{u} C _ _ G.X
        (grpLawvereTheory.grpObjToKleisliClone G.X)
      map := fun {G₁ G₂} f ↦
        LawvereTheory.kleisliToModelMap (grpLawvereTheory.grpObjToKleisliClone G₁.X)
          (grpLawvereTheory.grpObjToKleisliClone G₂.X) f.hom.hom
          (by exact grpObjToKleisliClone_nat f.hom.hom)
      map_id := fun _ ↦ by
        ext Z
        rw [← cancel_mono (LawvereTheory.kleisliToModelObjIso _ Z).hom]
        apply Limits.Pi.hom_ext; intro z
        rw [LawvereTheory.kleisliToModelMap_hom_app]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Limits.Pi.map_π]
        dsimp; simp
      map_comp := fun _ _ ↦ by
        ext Z
        rw [← cancel_mono (LawvereTheory.kleisliToModelObjIso _ Z).hom]
        apply Limits.Pi.hom_ext; intro z
        rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
          LawvereTheory.kleisliToModelMap_hom_app, LawvereTheory.kleisliToModelMap_hom_app,
          LawvereTheory.kleisliToModelMap_hom_app]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, Limits.Pi.map_π]
        dsimp; simp }
  unitIso := NatIso.ofComponents
    (fun Mod ↦ LawvereTheory.kleisliToModelIso Mod
      (@grpLawvereTheory.grpObjToKleisliClone C _ _ _ (Mod.obj.obj grpLawvereTheory.distinguished)
        (grpLawvereTheory.modelToGrpObj Mod))
      (fun I t ↦ grpLawvereTheory.grp_op_eq_hom Mod I t))
    (fun {M₁ M₂} α ↦ by
      let _ := grpLawvereTheory.modelToGrpObj M₁
      let _ := grpLawvereTheory.modelToGrpObj M₂
      have _ : IsMonHom (α.hom.app grpLawvereTheory.distinguished) :=
        grpLawvereTheory.modelToGrpHom α
      exact LawvereTheory.kleisliUnitNat α
        (@grpLawvereTheory.grpObjToKleisliClone C _ _ _
          (M₁.obj.obj grpLawvereTheory.distinguished) (grpLawvereTheory.modelToGrpObj M₁))
        (@grpLawvereTheory.grpObjToKleisliClone C _ _ _
          (M₂.obj.obj grpLawvereTheory.distinguished) (grpLawvereTheory.modelToGrpObj M₂))
        (fun I t ↦ grpLawvereTheory.grp_op_eq_hom M₁ I t)
        (fun I t ↦ grpLawvereTheory.grp_op_eq_hom M₂ I t)
        (grpObjToKleisliClone_nat (α.hom.app grpLawvereTheory.distinguished)))
  counitIso := NatIso.ofComponents
    (fun G ↦
      let d := grpLawvereTheory.grpObjToKleisliClone G.X
      let Mod := @LawvereTheory.kleisliToModel grpMonad.{u} C _ _ G.X d
      let _ := grpLawvereTheory.modelToGrpObj Mod
      let e : Mod.obj.obj grpLawvereTheory.distinguished ≅ G.X :=
        LawvereTheory.kleisliToModelObjIso d grpLawvereTheory.distinguished ≪≫
          { hom := Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ G.X) PUnit.unit
            inv := Limits.Pi.lift fun _ ↦ 𝟙 G.X
            hom_inv_id := Limits.Pi.hom_ext _ _ fun ⟨⟩ ↦ by simp
            inv_hom_id := by simp }
      @Grp.mkIso C _ _ (@Grp.mk C _ _ (Mod.obj.obj grpLawvereTheory.distinguished)
        (grpLawvereTheory.modelToGrpObj Mod)) G e
        (by exact grpCounitIsoObj_one G) (by exact grpCounitIsoObj_mul G))
    (fun {G₁ G₂} f ↦ by
      ext
      change (LawvereTheory.kleisliToModelMap (grpLawvereTheory.grpObjToKleisliClone G₁.X)
          (grpLawvereTheory.grpObjToKleisliClone G₂.X) f.hom.hom
          (grpObjToKleisliClone_nat f.hom.hom)).hom.app grpLawvereTheory.distinguished ≫
          ((LawvereTheory.kleisliToModelObjIso (grpLawvereTheory.grpObjToKleisliClone G₂.X)
            grpLawvereTheory.distinguished).hom ≫
            Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ G₂.X) PUnit.unit) =
        ((LawvereTheory.kleisliToModelObjIso (grpLawvereTheory.grpObjToKleisliClone G₁.X)
          grpLawvereTheory.distinguished).hom ≫
          Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ G₁.X) PUnit.unit) ≫ f.hom.hom
      rw [LawvereTheory.kleisliToModelMap_hom_app]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Limits.Pi.map_π])
  functor_unitIso_comp := fun Mod ↦ by
    ext
    change (LawvereTheory.kleisliToModelIso Mod
        (@grpLawvereTheory.grpObjToKleisliClone C _ _ _ (Mod.obj.obj grpLawvereTheory.distinguished)
          (grpLawvereTheory.modelToGrpObj Mod))
        (fun I t ↦ grpLawvereTheory.grp_op_eq_hom Mod I t)).hom.hom.app
          grpLawvereTheory.distinguished ≫
      ((LawvereTheory.kleisliToModelObjIso
        (@grpLawvereTheory.grpObjToKleisliClone C _ _ _ (Mod.obj.obj grpLawvereTheory.distinguished)
          (grpLawvereTheory.modelToGrpObj Mod))
        grpLawvereTheory.distinguished).hom ≫
        Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ Mod.obj.obj grpLawvereTheory.distinguished)
          PUnit.unit) =
      𝟙 (Mod.obj.obj grpLawvereTheory.distinguished)
    exact LawvereTheory.kleisliFunctorUnitIsoComp Mod
      (@grpLawvereTheory.grpObjToKleisliClone C _ _ _ (Mod.obj.obj grpLawvereTheory.distinguished)
        (grpLawvereTheory.modelToGrpObj Mod))
      (fun I t ↦ grpLawvereTheory.grp_op_eq_hom Mod I t)

/-- Forgetful compatibility for `grpLawvereModelEquivGrp.functor`. -/
@[expose] noncomputable def grpLawvereModelEquivGrpFunctorCompForget [Limits.HasProducts.{u} C] :
    grpLawvereModelEquivGrp.{u}.functor ⋙ Grp.forget C ≅ grpLawvereTheory.{u}.evalObj C :=
  NatIso.ofComponents
    (fun M ↦ Iso.refl (M.obj.obj grpLawvereTheory.distinguished))
    (fun {M₁ M₂} α ↦ by
      change α.hom.app grpLawvereTheory.distinguished ≫ 𝟙 _ =
        𝟙 _ ≫ α.hom.app grpLawvereTheory.distinguished
      rw [Category.comp_id, Category.id_comp])

/-- Forgetful compatibility for `grpLawvereModelEquivGrp.inverse`. -/
@[expose] noncomputable def grpLawvereModelEquivGrpInverseCompEvalObj [Limits.HasProducts.{u} C] :
    grpLawvereModelEquivGrp.{u}.inverse ⋙ grpLawvereTheory.{u}.evalObj C ≅ Grp.forget C :=
  NatIso.ofComponents
    (fun G ↦ (Iso.refl ((LawvereTheory.kleisliToModel
        (grpLawvereTheory.grpObjToKleisliClone G.X)).obj.obj grpLawvereTheory.distinguished)) ≪≫
      LawvereTheory.kleisliToModelObjIso (grpLawvereTheory.grpObjToKleisliClone G.X)
        grpLawvereTheory.distinguished ≪≫
      { hom := Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ G.X) PUnit.unit
        inv := Limits.Pi.lift fun _ : PUnit.{u + 1} ↦ 𝟙 G.X
        hom_inv_id := Limits.Pi.hom_ext _ _ fun ⟨⟩ ↦ by
          simp only [Category.assoc, Limits.Pi.lift_comp_π, Category.comp_id, Category.id_comp]
        inv_hom_id := Limits.Pi.lift_comp_π _ PUnit.unit } ≪≫
      Iso.refl G.X)
    (fun {G₁ G₂} f ↦ by
      change (LawvereTheory.kleisliToModelMap (grpLawvereTheory.grpObjToKleisliClone G₁.X)
          (grpLawvereTheory.grpObjToKleisliClone G₂.X) f.hom.hom
          (grpObjToKleisliClone_nat f.hom.hom)).hom.app grpLawvereTheory.distinguished ≫
          (𝟙 _ ≫ (LawvereTheory.kleisliToModelObjIso (grpLawvereTheory.grpObjToKleisliClone G₂.X)
            grpLawvereTheory.distinguished).hom ≫
            Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ G₂.X) PUnit.unit ≫ 𝟙 G₂.X) =
        (𝟙 _ ≫ (LawvereTheory.kleisliToModelObjIso (grpLawvereTheory.grpObjToKleisliClone G₁.X)
          grpLawvereTheory.distinguished).hom ≫
          Limits.Pi.π (fun _ : PUnit.{u + 1} ↦ G₁.X) PUnit.unit ≫ 𝟙 G₁.X) ≫ f.hom.hom
      rw [Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id, ← Category.assoc,
        LawvereTheory.kleisliToModelMap_hom_app]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Limits.Pi.map_π])

/-- Underlying object of `grpLawvereModelEquivGrp.functor.obj M`. -/
@[simp] lemma grpLawvereModelEquivGrp_functor_obj_X [Limits.HasProducts.{u} C]
    (M : grpLawvereTheory.{u}.Model C) :
    (grpLawvereModelEquivGrp.{u}.functor.obj M).X =
      M.obj.obj grpLawvereTheory.distinguished := by rfl

/-- Underlying morphism of `grpLawvereModelEquivGrp.functor.map α`. -/
lemma grpLawvereModelEquivGrp_functor_map_hom [Limits.HasProducts.{u} C]
    {M₁ M₂ : grpLawvereTheory.{u}.Model C} (α : M₁ ⟶ M₂) :
    (grpLawvereModelEquivGrp.{u}.functor.map α).hom.hom =
      eqToHom (grpLawvereModelEquivGrp_functor_obj_X M₁) ≫
        α.hom.app grpLawvereTheory.distinguished ≫
        eqToHom (grpLawvereModelEquivGrp_functor_obj_X M₂).symm := by
  change α.hom.app grpLawvereTheory.distinguished =
    @eqToHom C _ (M₁.obj.obj grpLawvereTheory.distinguished) _ rfl ≫
      α.hom.app grpLawvereTheory.distinguished ≫
      @eqToHom C _ (M₂.obj.obj grpLawvereTheory.distinguished) _ rfl
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

end GroupCartesianEquivalence

end PaperLib.CategoryTheory

section TopCatGroupBridges

namespace PaperLib.TopCat

open scoped MonObj

/-- A topological group is a group object in `TopCat`. -/
@[expose, instance_reducible]
def instGrpObjOf (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    GrpObj (_root_.TopCat.of G) where
  __ := _root_.TopCat.instMonObjOf G
  inv := _root_.TopCat.ofHom ⟨Inv.inv, continuous_inv⟩
  left_inv := by ext x; exact inv_mul_cancel x
  right_inv := by ext x; exact mul_inv_cancel x

/-- Underlying `Group` on a group object `G : Grp TopCat`. -/
@[expose, instance_reducible]
noncomputable def groupOfGrp (G : Grp _root_.TopCat.{u}) : Group G.X :=
  let _ := G.grp
  { one := η[G.X] PUnit.unit
    mul := fun x y ↦ μ[G.X] (x, y)
    inv := fun x ↦ GrpObj.inv (X := G.X) x
    mul_assoc := fun x y z ↦ congr($(MonObj.mul_assoc G.X) ((x, y), z))
    one_mul := fun x ↦ congr($(MonObj.one_mul G.X) (PUnit.unit, x))
    mul_one := fun x ↦ congr($(MonObj.mul_one G.X) (x, PUnit.unit))
    inv_mul_cancel := fun x ↦ congr($(GrpObj.left_inv G.X) x) }

/-- A group object `G : Grp TopCat` is a topological group. -/
lemma isTopologicalGroupOfGrp (G : Grp _root_.TopCat.{u}) :
    @IsTopologicalGroup G.X G.X.str (PaperLib.TopCat.groupOfGrp G) := by
  let _ := PaperLib.TopCat.groupOfGrp G
  exact
    { continuous_mul := (μ[G.X]).hom.continuous_toFun
      continuous_inv := (GrpObj.inv (X := G.X)).hom.continuous_toFun }

end PaperLib.TopCat

namespace PaperLib.CategoryTheory

/-- Topological group model of `grpLawvereTheory` in `TopCat`. -/
@[expose] noncomputable def grpLawvereTheory.topModelOfGroup (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    grpLawvereTheory.{u}.Model _root_.TopCat.{u} :=
  let _ := PaperLib.TopCat.instGrpObjOf G
  grpLawvereModelEquivGrp.inverse.obj (Grp.mk (_root_.TopCat.of G))

/-- Object action of `grpLawvereTheory.topModelOfGroup G` on powers. -/
@[simp] lemma grpLawvereTheory.topModelOfGroup_obj_obj (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Z : grpLawvereTheory.{u}.L) :
    (grpLawvereTheory.topModelOfGroup G).obj.obj Z =
      ∏ᶜ fun _ : Z.unop.of ↦ _root_.TopCat.of G := by rfl

/-- Non-abelian topological group model `GL (Fin 2) ℝ` for `grpLawvereTheory`, witnessing
non-commutativity of the model's own induced group multiplication and an internal group-object
isomorphism with `GL (Fin 2) ℝ` in `Grp TopCat`. -/
theorem grpLawvereTheory.exists_nonabelian_glTwo_topModel :
    ∃ M : grpLawvereTheory.{0}.Model _root_.TopCat.{0},
      (let _ := PaperLib.TopCat.groupOfGrp (grpLawvereModelEquivGrp.functor.obj M)
       ∃ x y : (grpLawvereModelEquivGrp.functor.obj M).X, x * y ≠ y * x) ∧
      (let _ := PaperLib.TopCat.instGrpObjOf (GL (Fin 2) ℝ)
       Nonempty (grpLawvereModelEquivGrp.functor.obj M ≅
         Grp.mk (_root_.TopCat.of (GL (Fin 2) ℝ)))) := by
  let _ := PaperLib.TopCat.instGrpObjOf (GL (Fin 2) ℝ)
  let G : Grp _root_.TopCat.{0} := Grp.mk (_root_.TopCat.of (GL (Fin 2) ℝ))
  let M : grpLawvereTheory.{0}.Model _root_.TopCat.{0} :=
    grpLawvereTheory.topModelOfGroup (GL (Fin 2) ℝ)
  let e : grpLawvereModelEquivGrp.functor.obj M ≅ G := grpLawvereModelEquivGrp.counitIso.app G
  let u₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∨ i = j then 1 else 0
  let u₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∨ i = j then 1 else 0
  let g₁ : GL (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero u₁ (by rw [Matrix.det_fin_two]; simp [u₁])
  let g₂ : GL (Fin 2) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero u₂ (by rw [Matrix.det_fin_two]; simp [u₂])
  have hne : g₁ * g₂ ≠ g₂ * g₁ := by
    intro h
    have h1 := congrArg (fun x : GL (Fin 2) ℝ ↦ (x : Matrix (Fin 2) (Fin 2) ℝ) 0 0) h
    simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, u₁, u₂,
      g₁, g₂] at h1
    norm_num at h1
  refine ⟨M, ?_, ⟨e⟩⟩
  let _ := PaperLib.TopCat.groupOfGrp (grpLawvereModelEquivGrp.functor.obj M)
  refine ⟨e.inv.hom.hom g₁, e.inv.hom.hom g₂, fun hxy ↦ hne ?_⟩
  have hmul : ∀ a b : (grpLawvereModelEquivGrp.functor.obj M).X,
      e.hom.hom.hom (a * b) = e.hom.hom.hom a * e.hom.hom.hom b :=
    fun a b ↦ congr($(IsMonHom.mul_hom e.hom.hom.hom) (a, b))
  have hinv : ∀ g : GL (Fin 2) ℝ, e.hom.hom.hom (e.inv.hom.hom g) = g :=
    fun g ↦ congr($(congrArg (fun φ : G ⟶ G ↦ φ.hom.hom) e.inv_hom_id) g)
  have h := congrArg e.hom.hom.hom hxy
  rwa [hmul, hmul, hinv, hinv] at h

end PaperLib.CategoryTheory

end TopCatGroupBridges
