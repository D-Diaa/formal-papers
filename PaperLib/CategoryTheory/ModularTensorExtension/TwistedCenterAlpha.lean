module

public import PaperLib.CategoryTheory.ModularTensorExtension.TwistedCenter
import TauCeti.CategoryTheory.Monoidal.Pivotal.Trace
import TauCeti.CategoryTheory.Simple.Classes

/-!
# Semisimplicity and Alpha-Induction on the Twisted Drinfeld Center

We establish the finite semisimplicity, finiteness of simple classes, non-triviality, and braided
autoequivalence representation property of `TwistedCenter B σ` for a complex balanced pivotal fusion
category `B` and a `ℂ`-linear braided strong monoidal autoequivalence `σ`:

- `leftPivMateEquiv` / `leftPivMate` and the twisted dual-basis completeness identity;
- the Maschke unit `twistedIndUnit` and retraction `twistedIndRetract` splitting the forgetful
  functor into `twistedInduction`, yielding `IsFiniteSemisimpleCategory (TwistedCenter B σ)`,
  `Finite (SimpleClasses (TwistedCenter B σ))`, and a simple object `exists_simple`;
- the monoidal natural isomorphism
  `twistedAlphaIso : alphaPlus B (TwistedCenter B σ) ≅ σ.functor ⋙ alphaMinus B (TwistedCenter B σ)`
  showing `RepresentsBraidedAutoequiv B (TwistedCenter B σ) σ`.
-/

public section

noncomputable section

namespace CategoryTheory

open PaperLib.CategoryTheory
open Category Limits MonoidalCategory BraidedCategory MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Module TauCeti HasRightDual

universe v₁ u₁

/-! ### Left Pivotal Mate and Twisted Completeness -/

section LeftPivMate

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B]
  [RigidCategory B] [PivotalCategory B]

/-- The left pivotal mate equivalence
`(A ⟶ W ⊗ C) ≃ₗ[ℂ] (rightDual C ⟶ rightDual A ⊗ W)`. -/
def leftPivMateEquiv (W : B) {A C : B} :
    (A ⟶ W ⊗ C) ≃ₗ[ℂ] (rightDual C ⟶ rightDual A ⊗ W) where
  toFun f := 𝟙 _ ⊗≫ pivCoev A ▷ rightDual C ⊗≫ rightDual A ◁ f ▷ rightDual C ⊗≫
    rightDual A ◁ W ◁ pivEval C ⊗≫ 𝟙 _
  invFun h := 𝟙 _ ⊗≫ A ◁ pivCoev C ⊗≫ A ◁ h ▷ C ⊗≫ pivEval A ▷ W ▷ C ⊗≫ 𝟙 _
  map_add' f₁ f₂ := by simp [monoidalComp]
  map_smul' c f := by simp [monoidalComp]
  left_inv f := by
    calc
      _ = 𝟙 _ ⊗≫ A ◁ pivCoev C ⊗≫ A ◁ pivCoev A ▷ rightDual C ▷ C ⊗≫
            (A ⊗ rightDual A) ◁ ((f ▷ rightDual C) ▷ C) ⊗≫
            ((A ⊗ rightDual A) ◁ (W ◁ (pivEval C ▷ C)) ≫ pivEval A ▷ (W ⊗ 𝟙_ B ⊗ C)) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ A ◁ pivCoev C ⊗≫ A ◁ pivCoev A ▷ rightDual C ▷ C ⊗≫
            ((A ⊗ rightDual A) ◁ ((f ▷ rightDual C) ▷ C) ≫
              pivEval A ▷ (((W ⊗ C) ⊗ rightDual C) ⊗ C)) ⊗≫
            W ◁ (pivEval C ▷ C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ A ◁ pivCoev C ⊗≫ (A ◁ pivCoev A ⊗≫ pivEval A ▷ A) ▷ rightDual C ▷ C ⊗≫
            f ▷ rightDual C ▷ C ⊗≫ W ◁ pivEval C ▷ C ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ pivCoev C ≫ f ▷ (rightDual C ⊗ C)) ⊗≫ W ◁ pivEval C ▷ C ⊗≫ 𝟙 _ := by
        rw [pivCoev_pivEval'']; monoidal
      _ = 𝟙 _ ⊗≫ f ⊗≫ W ◁ (C ◁ pivCoev C ⊗≫ pivEval C ▷ C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = f := by rw [pivCoev_pivEval'']; monoidal
  right_inv h := by
    calc
      _ = 𝟙 _ ⊗≫ pivCoev A ▷ rightDual C ⊗≫ rightDual A ◁ A ◁ pivCoev C ▷ rightDual C ⊗≫
            rightDual A ◁ A ◁ h ▷ C ▷ rightDual C ⊗≫
            rightDual A ◁ (pivEval A ▷ (W ⊗ C ⊗ rightDual C) ≫
              𝟙_ B ◁ (W ◁ pivEval C)) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ pivCoev A ▷ rightDual C ⊗≫ rightDual A ◁ A ◁ pivCoev C ▷ rightDual C ⊗≫
            rightDual A ◁ A ◁ (h ▷ (C ⊗ rightDual C) ≫ (rightDual A ⊗ W) ◁ pivEval C) ⊗≫
            rightDual A ◁ pivEval A ▷ W ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ pivCoev A ▷ rightDual C ⊗≫
            rightDual A ◁ A ◁ ((pivCoev C ▷ rightDual C ⊗≫ rightDual C ◁ pivEval C) ≫
              (⊗𝟙).inv ≫ h) ⊗≫ rightDual A ◁ pivEval A ▷ W ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (pivCoev A ▷ rightDual C ≫ (rightDual A ⊗ A) ◁ h) ⊗≫
            rightDual A ◁ pivEval A ▷ W ⊗≫ 𝟙 _ := by
        rw [pivEval_pivCoev'']; monoidal
      _ = 𝟙 _ ⊗≫ h ⊗≫ (pivCoev A ▷ rightDual A ⊗≫ rightDual A ◁ pivEval A) ▷ W ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = h := by rw [pivEval_pivCoev'']; monoidal

/-- The left pivotal mate `(A ⟶ W ⊗ C) → (rightDual C ⟶ rightDual A ⊗ W)`. -/
abbrev leftPivMate (W : B) {A C : B} (f : A ⟶ W ⊗ C) : rightDual C ⟶ rightDual A ⊗ W :=
  leftPivMateEquiv W f

theorem leftPivMate_apply (W : B) {A C : B} (f : A ⟶ W ⊗ C) :
    leftPivMate W f = 𝟙 _ ⊗≫ pivCoev A ▷ rightDual C ⊗≫ rightDual A ◁ f ▷ rightDual C ⊗≫
      rightDual A ◁ W ◁ pivEval C ⊗≫ 𝟙 _ := by rfl

theorem whiskerLeft_inductionMate_comp_leftPivMate_pivEval (W : B) {A C : B}
    (g : W ⊗ C ⟶ A) (f : A ⟶ W ⊗ C) :
    A ◁ (Center.inductionMate ℂ W g ≫ leftPivMate W f) ≫
        (α_ A (rightDual A) W).inv ≫ pivEval A ▷ W ≫ (λ_ W).hom =
      𝟙 _ ⊗≫ f ▷ rightDual A ▷ W ⊗≫ W ◁ C ◁ Center.inductionMate ℂ W g ⊗≫
        W ◁ pivEval C ⊗≫ 𝟙 _ := by
  rw [whiskerLeft_comp, leftPivMate_apply]
  calc
    _ = 𝟙 _ ⊗≫ A ◁ Center.inductionMate ℂ W g ⊗≫ A ◁ pivCoev A ▷ rightDual C ⊗≫
          (A ⊗ rightDual A) ◁ (f ▷ rightDual C) ⊗≫
          ((A ⊗ rightDual A) ◁ (W ◁ pivEval C) ≫ pivEval A ▷ (W ⊗ 𝟙_ B)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ A ◁ Center.inductionMate ℂ W g ⊗≫ A ◁ pivCoev A ▷ rightDual C ⊗≫
          ((A ⊗ rightDual A) ◁ (f ▷ rightDual C) ≫ pivEval A ▷ ((W ⊗ C) ⊗ rightDual C)) ⊗≫
          W ◁ pivEval C ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ Center.inductionMate ℂ W g ⊗≫
          (A ◁ pivCoev A ⊗≫ pivEval A ▷ A) ▷ rightDual C ⊗≫ f ▷ rightDual C ⊗≫
          W ◁ pivEval C ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ Center.inductionMate ℂ W g ≫ f ▷ rightDual C) ⊗≫ W ◁ pivEval C ⊗≫ 𝟙 _ := by
      rw [pivCoev_pivEval'']; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

theorem leftPivMate_comp_inductionMate_trace (W : B) {A C : B}
    (f : A ⟶ W ⊗ C) (g : W ⊗ C ⟶ A) :
    pivCoev C ≫ (leftPivMate W f ≫ Center.inductionMate ℂ W g) ▷ C ≫ ε_ C (rightDual C) =
      leftTrace (f ≫ g) := by
  rw [comp_whiskerRight, assoc, Center.inductionMate_whiskerRight_evaluation, leftPivMate_apply,
    leftTrace_def]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ B ◁ pivCoev C ≫ pivCoev A ▷ (rightDual C ⊗ C)) ⊗≫
          (rightDual A ◁ f) ▷ (rightDual C ⊗ C) ⊗≫ rightDual A ◁ W ◁ pivEval C ▷ C ⊗≫
          rightDual A ◁ g ⊗≫ ε_ A (rightDual A) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ pivCoev A ⊗≫
          ((rightDual A ⊗ A) ◁ pivCoev C ≫ (rightDual A ◁ f) ▷ (rightDual C ⊗ C)) ⊗≫
          rightDual A ◁ W ◁ pivEval C ▷ C ⊗≫ rightDual A ◁ g ⊗≫ ε_ A (rightDual A) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ pivCoev A ⊗≫ rightDual A ◁ f ⊗≫
          rightDual A ◁ W ◁ (C ◁ pivCoev C ⊗≫ pivEval C ▷ C) ⊗≫
          rightDual A ◁ g ⊗≫ ε_ A (rightDual A) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [pivCoev_pivEval'']; monoidal

omit [PivotalCategory B] in
theorem coevaluation_comp_inductionMate (W : B) {A C : B} (g : W ⊗ C ⟶ A) :
    η_ A (rightDual A) ▷ W ≫ (α_ A (rightDual A) W).hom ≫ A ◁ Center.inductionMate ℂ W g =
      (λ_ W).hom ≫ (ρ_ W).inv ≫ W ◁ η_ C (rightDual C) ≫ (α_ W C (rightDual C)).inv ≫
        g ▷ rightDual C := by
  rw [Center.inductionMate_apply]
  calc
    _ = 𝟙 _ ⊗≫ (η_ A (rightDual A) ▷ (W ⊗ 𝟙_ B) ≫ (A ⊗ rightDual A) ◁ (W ◁ η_ C (rightDual C))) ⊗≫
          (A ⊗ rightDual A) ◁ (g ▷ rightDual C) ⊗≫ A ◁ ε_ A (rightDual A) ▷ rightDual C ⊗≫
          𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ W ◁ η_ C (rightDual C) ⊗≫
          (η_ A (rightDual A) ▷ ((W ⊗ C) ⊗ rightDual C) ≫
            (A ⊗ rightDual A) ◁ (g ▷ rightDual C)) ⊗≫
          A ◁ ε_ A (rightDual A) ▷ rightDual C ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ W ◁ η_ C (rightDual C) ⊗≫ g ▷ rightDual C ⊗≫
          (η_ A (rightDual A) ▷ A ⊗≫ A ◁ ε_ A (rightDual A)) ▷ rightDual C ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

end LeftPivMate

section LeftPivCompleteness

variable {B : Type u₁} [Category.{v₁} B] [Abelian B] [Linear ℂ B]
  [IsFiniteSemisimpleCategory B] [MonoidalCategory B] [MonoidalPreadditive B]
  [MonoidalLinear ℂ B] [RigidCategory B] [PivotalCategory B]
  [Simple (𝟙_ B)] [∀ X Y : B, FiniteDimensional ℂ (X ⟶ Y)]

omit [IsFiniteSemisimpleCategory B] [MonoidalCategory B] [MonoidalPreadditive B]
  [MonoidalLinear ℂ B] [RigidCategory B] [PivotalCategory B] [Simple (𝟙_ B)]
  [∀ X Y : B, FiniteDimensional ℂ (X ⟶ Y)] in
private lemma eq_of_smul_id_eq {X : B} [Simple X] {a b : ℂ} (h : a • 𝟙 X = b • 𝟙 X) : a = b :=
  sub_eq_zero.mp <| (smul_eq_zero.mp (by rw [sub_smul, h, sub_self])).resolve_right
    (CategoryTheory.id_ne_zero X)

theorem scalarLeftDim_ne_zero (X : B) [Simple X] : scalarLeftDim X ≠ 0 := by
  intro h
  have h0 : leftDim X = 0 := by rw [← scalarLeftDim_smul_id, h, zero_smul]
  exact leftDim_ne_zero_of_simple ℂ X h0

omit [IsFiniteSemisimpleCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] in
theorem scalarLeftDim_congr {X Y : B} (e : X ≅ Y) : scalarLeftDim X = scalarLeftDim Y :=
  eq_of_smul_id_eq (by rw [scalarLeftDim_smul_id, scalarLeftDim_smul_id, leftDim_congr e])

omit [IsFiniteSemisimpleCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] in
theorem scalarRightDim_congr {X Y : B} (e : X ≅ Y) : scalarRightDim X = scalarRightDim Y :=
  eq_of_smul_id_eq (by rw [scalarRightDim_smul_id, scalarRightDim_smul_id, rightDim_congr e])

theorem leftPivMate_comp_inductionMate_of_simple (W : B) {A C : B} [Simple A] [Simple C]
    (f : A ⟶ W ⊗ C) (g : W ⊗ C ⟶ A) :
    leftPivMate W f ≫ Center.inductionMate ℂ W g =
      ((scalarLeftDim A / scalarLeftDim C) * homPairing ℂ A (W ⊗ C) f g) • 𝟙 (rightDual C) := by
  have : Simple (rightDual C) := simple_rightDual C
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ
    (leftPivMate W f ≫ Center.inductionMate ℂ W g)
  have htr := leftPivMate_comp_inductionMate_trace W f g
  rw [← hc, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    id_whiskerRight, id_comp, pivCoev_comp_eval,
    ← homPairing_smul_id (k := ℂ) f g, leftTrace_smul, leftTrace_id,
    ← scalarLeftDim_smul_id C, ← scalarLeftDim_smul_id A, smul_smul, smul_smul] at htr
  have hsc : c * scalarLeftDim C = homPairing ℂ A (W ⊗ C) f g * scalarLeftDim A :=
    eq_of_smul_id_eq htr
  have hc_eq : c = (scalarLeftDim A / scalarLeftDim C) * homPairing ℂ A (W ⊗ C) f g := by
    have hC := scalarLeftDim_ne_zero C
    rw [div_mul_eq_mul_div, mul_comm (scalarLeftDim A), eq_div_iff hC]
    exact hsc
  rw [← hc, hc_eq]

theorem sum_scalarLeftDim_twisted_inductionMate_comp_leftPivMate [BraidedCategory B]
    [Finite (SimpleClasses B)] (σ : BraidedAutoequiv B) [σ.functor.Additive]
    [Functor.Linear ℂ σ.functor] (U : B) (S : SimpleClasses B) :
    let _ := Fintype.ofFinite (SimpleClasses B)
    ∑ T : SimpleClasses B, scalarLeftDim (σ.functor.obj T.repr) •
      ∑ i, Center.inductionMate ℂ (σ.functor.obj U)
          (μ σ.functor U T.repr ≫ σ.functor.map ((finBasis ℂ (S.repr ⟶ U ⊗ T.repr)).homDual i)) ≫
        leftPivMate (σ.functor.obj U)
          (σ.functor.map (finBasis ℂ (S.repr ⟶ U ⊗ T.repr) i) ≫ δ σ.functor U T.repr) =
    scalarLeftDim (σ.functor.obj S.repr) •
      𝟙 (rightDual (σ.functor.obj S.repr) ⊗ σ.functor.obj U) := by
  let _ := Fintype.ofFinite (SimpleClasses B)
  let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
  let A : B := σ.functor.obj S.repr
  let W : B := σ.functor.obj U
  let _ : Simple A := simple_obj σ.functor S.repr
  let eqv := σ.functor.asEquivalence
  let eSC : SimpleClasses B ≃ SimpleClasses B := SimpleClasses.equiv eqv
  let ψ : SimpleClasses B ≃ SimpleClasses B :=
    eSC.trans (Equiv.ofBijective SimpleClasses.dual SimpleClasses.dual_involutive.bijective)
  let iso (T : SimpleClasses B) : (ψ T).repr ≅ rightDual (σ.functor.obj T.repr) :=
    SimpleClasses.dualReprIso (eSC T) ≪≫
      (SimpleClasses.equivApplyReprIso eqv T).rightAdjointMate.symm
  let mapEquiv (T : SimpleClasses B) :
      (S.repr ⟶ U ⊗ T.repr) ≃ₗ[ℂ] (A ⟶ W ⊗ σ.functor.obj T.repr) :=
    LinearEquiv.ofLinearMap
      { toFun := fun f ↦ σ.functor.map f ≫ δ σ.functor U T.repr
        map_add' := fun f₁ f₂ ↦ by simp [σ.functor.map_add]
        map_smul' := fun c f ↦ by simp [σ.functor.map_smul] }
      { toFun := fun f' ↦ σ.functor.preimage (f' ≫ μ σ.functor U T.repr)
        map_add' := fun f₁ f₂ ↦ by
          apply σ.functor.map_injective
          simp [σ.functor.map_add]
        map_smul' := fun c f' ↦ by
          apply σ.functor.map_injective
          simp [σ.functor.map_smul] }
      (by
        ext f'; dsimp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk,
          AddHom.coe_mk]
        rw [σ.functor.map_preimage, assoc, Functor.Monoidal.μ_δ, comp_id])
      (by
        ext f; dsimp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk,
          AddHom.coe_mk]
        apply σ.functor.map_injective
        rw [σ.functor.map_preimage, assoc, Functor.Monoidal.δ_μ, comp_id])
  let leftCompIso (T : SimpleClasses B) :
      (rightDual (σ.functor.obj T.repr) ⟶ rightDual A ⊗ W) ≃ₗ[ℂ]
        ((ψ T).repr ⟶ rightDual A ⊗ W) :=
    LinearEquiv.ofLinearMap
      (Linear.leftComp ℂ (rightDual A ⊗ W) (iso T).hom)
      (Linear.leftComp ℂ (rightDual A ⊗ W) (iso T).inv)
      (by ext u; simp) (by ext u; simp)
  let b' (T : SimpleClasses B) :
      Basis (Fin (finrank ℂ (S.repr ⟶ U ⊗ T.repr))) ℂ ((ψ T).repr ⟶ rightDual A ⊗ W) :=
    (finBasis ℂ (S.repr ⟶ U ⊗ T.repr)).map
      (((mapEquiv T).trans (leftPivMateEquiv W)).trans (leftCompIso T))
  let cBas (R : SimpleClasses B) :
      Basis (Fin (finrank ℂ (S.repr ⟶ U ⊗ (ψ.symm R).repr))) ℂ (R.repr ⟶ rightDual A ⊗ W) :=
    (b' (ψ.symm R)).map
      (LinearEquiv.ofLinearMap
        (Linear.leftComp ℂ (rightDual A ⊗ W)
          (eqToHom (congrArg SimpleClasses.repr (ψ.apply_symm_apply R).symm)))
        (Linear.leftComp ℂ (rightDual A ⊗ W)
          (eqToHom (congrArg SimpleClasses.repr (ψ.apply_symm_apply R))))
        (by ext u; simp) (by ext u; simp))
  have hcomp : ∑ R : SimpleClasses B, ∑ i, (cBas R).homDual i ≫ cBas R i =
      𝟙 (rightDual A ⊗ W) :=
    sum_sum_homDual_comp_eq_id (k := ℂ) (rightDual A ⊗ W) cBas
  have hterm (T : SimpleClasses B) :
      ∑ i, (cBas (ψ T)).homDual i ≫ cBas (ψ T) i =
      (scalarLeftDim (σ.functor.obj T.repr) / scalarLeftDim A) •
        ∑ i, Center.inductionMate ℂ W
            (μ σ.functor U T.repr ≫
              σ.functor.map ((finBasis ℂ (S.repr ⟶ U ⊗ T.repr)).homDual i)) ≫
          leftPivMate W
            (σ.functor.map (finBasis ℂ (S.repr ⟶ U ⊗ T.repr) i) ≫ δ σ.functor U T.repr) := by
    let _ : Simple (σ.functor.obj T.repr) := simple_obj σ.functor T.repr
    let b := finBasis ℂ (S.repr ⟶ U ⊗ T.repr)
    have hdual (j : Fin (finrank ℂ (S.repr ⟶ U ⊗ T.repr))) :
        (b' T).homDual j =
          (scalarLeftDim (σ.functor.obj T.repr) / scalarLeftDim A) •
            (Center.inductionMate ℂ W (μ σ.functor U T.repr ≫ σ.functor.map (b.homDual j)) ≫
              (iso T).inv) := by
      symm
      rw [(b' T).eq_homDual_iff]
      intro i
      dsimp [b', leftCompIso, mapEquiv]
      rw [Linear.leftComp_apply, Linear.comp_smul, assoc,
        ← assoc (leftPivMate W (σ.functor.map (b i) ≫ δ σ.functor U T.repr)),
        leftPivMate_comp_inductionMate_of_simple W
          (σ.functor.map (b i) ≫ δ σ.functor U T.repr)
          (μ σ.functor U T.repr ≫ σ.functor.map (b.homDual j))]
      have hpair : homPairing ℂ A (W ⊗ σ.functor.obj T.repr)
            (σ.functor.map (b i) ≫ δ σ.functor U T.repr)
            (μ σ.functor U T.repr ≫ σ.functor.map (b.homDual j)) =
          if i = j then 1 else 0 := by
        have hp := homPairing_smul_id (k := ℂ) (b i) (b.homDual j)
        rw [Basis.homPairing_homDual, Basis.repr_self, Finsupp.single_apply] at hp
        have hcomp_eq : (σ.functor.map (b i) ≫ δ σ.functor U T.repr) ≫
            (μ σ.functor U T.repr ≫ σ.functor.map (b.homDual j)) =
            (if i = j then (1 : ℂ) else 0) • 𝟙 A := by
          rw [assoc, Functor.Monoidal.δ_μ_assoc, ← σ.functor.map_comp, ← hp,
            σ.functor.map_smul, σ.functor.map_id]
        have hp' := homPairing_smul_id (k := ℂ)
          (σ.functor.map (b i) ≫ δ σ.functor U T.repr)
          (μ σ.functor U T.repr ≫ σ.functor.map (b.homDual j))
        rw [hcomp_eq] at hp'
        exact eq_of_smul_id_eq hp'
      rw [hpair]
      by_cases h : i = j
      · subst h
        have hA := scalarLeftDim_ne_zero A
        have hT := scalarLeftDim_ne_zero (σ.functor.obj T.repr)
        simp only [↓reduceIte, mul_one, Linear.smul_comp, Linear.comp_smul, id_comp, smul_smul]
        rw [show scalarLeftDim (σ.functor.obj T.repr) / scalarLeftDim A *
            (scalarLeftDim A / scalarLeftDim (σ.functor.obj T.repr)) = 1 by field_simp [hA, hT],
          one_smul, (iso T).hom_inv_id]
      · simp [h]
    have hb'_eq :
        ∑ i, (b' T).homDual i ≫ b' T i =
        (scalarLeftDim (σ.functor.obj T.repr) / scalarLeftDim A) •
          ∑ i, Center.inductionMate ℂ W (μ σ.functor U T.repr ≫ σ.functor.map (b.homDual i)) ≫
            leftPivMate W (σ.functor.map (b i) ≫ δ σ.functor U T.repr) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdual i]
      dsimp [b', leftCompIso, mapEquiv]
      rw [Linear.leftComp_apply, Linear.smul_comp, assoc, (iso T).inv_hom_id_assoc]
    let compBilin : (rightDual A ⊗ W ⟶ (ψ T).repr) →ₗ[ℂ]
        ((ψ T).repr ⟶ rightDual A ⊗ W) →ₗ[ℂ]
        (rightDual A ⊗ W ⟶ rightDual A ⊗ W) :=
      LinearMap.mk₂ ℂ (fun g f ↦ g ≫ f)
        (fun _ _ _ ↦ Preadditive.add_comp _ _ _ _ _ _)
        (fun _ _ _ ↦ Linear.smul_comp _ _ _ _ _ _)
        (fun _ _ _ ↦ Preadditive.comp_add _ _ _ _ _ _)
        (fun _ _ _ ↦ Linear.comp_smul _ _ _ _ _ _)
    simpa [compBilin, hb'_eq] using Basis.sum_homDual_eq (cBas (ψ T)) (b' T) compBilin
  have hsum :
      ∑ T : SimpleClasses B, (scalarLeftDim (σ.functor.obj T.repr) / scalarLeftDim A) •
        ∑ i, Center.inductionMate ℂ W
            (μ σ.functor U T.repr ≫
              σ.functor.map ((finBasis ℂ (S.repr ⟶ U ⊗ T.repr)).homDual i)) ≫
          leftPivMate W
            (σ.functor.map (finBasis ℂ (S.repr ⟶ U ⊗ T.repr) i) ≫ δ σ.functor U T.repr) =
      𝟙 (rightDual A ⊗ W) := by
    rw [← hcomp]
    exact Fintype.sum_equiv ψ _ _ fun T ↦ (hterm T).symm
  have hmul := congrArg (scalarLeftDim A • ·) hsum
  rw [Finset.smul_sum] at hmul
  rw [← hmul]
  exact Finset.sum_congr rfl fun T _ ↦ by
    rw [smul_smul, mul_div_cancel₀ _ (scalarLeftDim_ne_zero A)]

end LeftPivCompleteness

/-! ### Maschke Splitting and Semisimplicity of `TwistedCenter B σ` -/

namespace TwistedCenter

section MaschkeSplitting

variable {B : Type u₁} [Category.{v₁} B] [Abelian B] [Linear ℂ B]
  [IsFiniteSemisimpleCategory B] [MonoidalCategory B] [MonoidalPreadditive B]
  [MonoidalLinear ℂ B] [BraidedCategory B] [RigidCategory B] [PivotalCategory B]
  [Simple (𝟙_ B)] [Finite (SimpleClasses B)] [∀ X Y : B, FiniteDimensional ℂ (X ⟶ Y)]
variable {σ : BraidedAutoequiv B} [σ.functor.Additive] [Functor.Linear ℂ σ.functor]

omit [PivotalCategory B] [Simple (𝟙_ B)] in
private theorem twistedInduction_additive : (twistedInduction (σ := σ)).Additive where
  map_add {X Y} f g := hom_ext (by
    let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
    change biproduct.map (fun S : SimpleClasses B ↦
        S.repr ◁ (f + g) ▷ rightDual (σ.functor.obj S.repr)) =
      biproduct.map (fun S : SimpleClasses B ↦ S.repr ◁ f ▷ rightDual (σ.functor.obj S.repr)) +
      biproduct.map (fun S : SimpleClasses B ↦ S.repr ◁ g ▷ rightDual (σ.functor.obj S.repr))
    refine biproduct.hom_ext' _ _ fun S ↦ ?_
    simp only [biproduct.ι_map, Preadditive.comp_add, MonoidalPreadditive.whiskerLeft_add,
      MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp])

omit [Linear ℂ B] [IsFiniteSemisimpleCategory B] [MonoidalLinear ℂ B] [PivotalCategory B]
  [Simple (𝟙_ B)] [∀ X Y : B, FiniteDimensional ℂ (X ⟶ Y)] [σ.functor.Additive]
  [Functor.Linear ℂ σ.functor] in
private theorem twistedIndObj_hom_ext_right {W U X : B}
    {f g : W ⟶ U ⊗ twistedIndObj σ X}
    (h : let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
      ∀ T : SimpleClasses B,
        f ≫ U ◁ biproduct.π (twistedSummand σ X) T = g ≫ U ◁ biproduct.π (twistedSummand σ X) T) :
    f = g := by
  let _ := Fintype.ofFinite (SimpleClasses B)
  let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
  have key (φ : W ⟶ U ⊗ twistedIndObj σ X) :
      φ = ∑ T : SimpleClasses B,
        (φ ≫ U ◁ biproduct.π (twistedSummand σ X) T) ≫ U ◁ biproduct.ι (twistedSummand σ X) T := by
    calc
      φ = φ ≫ U ◁ (∑ T : SimpleClasses B,
            biproduct.π (twistedSummand σ X) T ≫ biproduct.ι (twistedSummand σ X) T) := by
        rw [biproduct.total, whiskerLeft_id, comp_id]
      _ = _ := by simp only [whiskerLeft_sum, Preadditive.comp_sum, whiskerLeft_comp, assoc]
  rw [key f, key g]
  exact Finset.sum_congr rfl fun T _ ↦ by rw [h T]

omit [Linear ℂ B] [IsFiniteSemisimpleCategory B] [MonoidalLinear ℂ B] [PivotalCategory B]
  [Simple (𝟙_ B)] [∀ X Y : B, FiniteDimensional ℂ (X ⟶ Y)] [σ.functor.Additive]
  [Functor.Linear ℂ σ.functor] in
private theorem twistedIndObj_hom_ext_left {X W Z : B}
    {f g : twistedIndObj σ X ⊗ W ⟶ Z}
    (h : let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
      ∀ S : SimpleClasses B,
        biproduct.ι (twistedSummand σ X) S ▷ W ≫ f = biproduct.ι (twistedSummand σ X) S ▷ W ≫ g) :
    f = g := by
  let _ := Fintype.ofFinite (SimpleClasses B)
  let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
  have key (φ : twistedIndObj σ X ⊗ W ⟶ Z) :
      φ = ∑ S : SimpleClasses B,
        biproduct.π (twistedSummand σ X) S ▷ W ≫ (biproduct.ι (twistedSummand σ X) S ▷ W ≫ φ) := by
    calc
      φ = (∑ S : SimpleClasses B,
            biproduct.π (twistedSummand σ X) S ≫ biproduct.ι (twistedSummand σ X) S) ▷ W ≫ φ := by
        rw [biproduct.total, id_whiskerRight, id_comp]
      _ = _ := by simp only [sum_whiskerRight, Preadditive.sum_comp, comp_whiskerRight, assoc]
  rw [key f, key g]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [h S]

/-- Maschke unit morphism `X ⟶ twistedInduction.obj X.obj` in `TwistedCenter B σ`. -/
def twistedIndUnit (X : TwistedCenter B σ) : X ⟶ (twistedInduction (σ := σ)).obj X.obj :=
  let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
  let uS (S : SimpleClasses B) : X.obj ⟶ twistedSummand σ X.obj S :=
    𝟙 _ ⊗≫ X.obj ◁ η_ (σ.functor.obj S.repr) (rightDual (σ.functor.obj S.repr)) ⊗≫
      (X.halfBraiding.β S.repr).hom ▷ rightDual (σ.functor.obj S.repr) ⊗≫ 𝟙 _
  { f := biproduct.lift uS
    comm := fun U ↦ by
      let _ := Fintype.ofFinite (SimpleClasses B)
      refine twistedIndObj_hom_ext_right (σ := σ) fun T ↦ ?_
      rw [twistedInduction_obj_β_hom]
      change (biproduct.lift uS ▷ σ.functor.obj U ≫ twistedIndβHom (σ := σ) X.obj U) ≫
          U ◁ biproduct.π (twistedSummand σ X.obj) T =
        ((X.halfBraiding.β U).hom ≫ U ◁ biproduct.lift uS) ≫
          U ◁ biproduct.π (twistedSummand σ X.obj) T
      rw [assoc, assoc, ← whiskerLeft_comp, biproduct.lift_π]
      have hL : (biproduct.lift uS) ▷ σ.functor.obj U ≫ twistedIndβHom (σ := σ) X.obj U ≫
            U ◁ biproduct.π (twistedSummand σ X.obj) T =
          ∑ S : SimpleClasses B, uS S ▷ σ.functor.obj U ≫
            twistedInductionβComponent (σ := σ) X.obj U S T := by
        have hlift : biproduct.lift uS =
            ∑ S : SimpleClasses B, uS S ≫ biproduct.ι (twistedSummand σ X.obj) S := by
          calc
            biproduct.lift uS = biproduct.lift uS ≫ ∑ S : SimpleClasses B,
                biproduct.π (twistedSummand σ X.obj) S ≫
                  biproduct.ι (twistedSummand σ X.obj) S := by
              rw [biproduct.total, comp_id]
            _ = _ := by simp only [Preadditive.comp_sum, biproduct.lift_π_assoc]
        rw [hlift]
        simp only [sum_whiskerRight, Preadditive.sum_comp, comp_whiskerRight_assoc,
          ι_twistedIndβHom_π]
      rw [hL]
      have hterm (S : SimpleClasses B) (i : Fin (finrank ℂ (S.repr ⟶ U ⊗ T.repr))) :
          uS S ▷ σ.functor.obj U ≫
            twistedInductionTerm (σ := σ) X.obj
              ((finBasis ℂ (S.repr ⟶ U ⊗ T.repr)).homDual i)
              (finBasis ℂ (S.repr ⟶ U ⊗ T.repr) i) =
          𝟙 _ ⊗≫ X.obj ◁ σ.functor.obj U ◁
              η_ (σ.functor.obj T.repr) (rightDual (σ.functor.obj T.repr)) ⊗≫
            X.obj ◁ (μ σ.functor U T.repr ≫
              σ.functor.map ((finBasis ℂ (S.repr ⟶ U ⊗ T.repr)).homDual i ≫
                finBasis ℂ (S.repr ⟶ U ⊗ T.repr) i) ≫ δ σ.functor U T.repr) ▷
              rightDual (σ.functor.obj T.repr) ⊗≫
            (X.halfBraiding.β U).hom ▷ σ.functor.obj T.repr ▷
              rightDual (σ.functor.obj T.repr) ⊗≫
            U ◁ (X.halfBraiding.β T.repr).hom ▷ rightDual (σ.functor.obj T.repr) ⊗≫ 𝟙 _ := by
        let b := finBasis ℂ (S.repr ⟶ U ⊗ T.repr)
        dsimp only [uS]
        rw [twistedInductionTerm_apply]
        have hnat : (X.halfBraiding.β S.repr).hom ≫ b i ▷ X.obj =
            X.obj ◁ σ.functor.map (b i) ≫ (X.halfBraiding.β (U ⊗ T.repr)).hom :=
          (X.halfBraiding.naturality (b i)).symm
        calc
          _ = 𝟙 _ ⊗≫ X.obj ◁ η_ (σ.functor.obj S.repr) (rightDual (σ.functor.obj S.repr)) ▷
                σ.functor.obj U ⊗≫
                ((X.halfBraiding.β S.repr).hom ≫ b i ▷ X.obj) ▷
                  rightDual (σ.functor.obj S.repr) ▷ σ.functor.obj U ⊗≫
                U ◁ T.repr ◁ X.obj ◁ Center.inductionMate ℂ (σ.functor.obj U)
                  (μ σ.functor U T.repr ≫ σ.functor.map (b.homDual i)) ⊗≫ 𝟙 _ := by
            monoidal
          _ = 𝟙 _ ⊗≫ X.obj ◁ η_ (σ.functor.obj S.repr) (rightDual (σ.functor.obj S.repr)) ▷
                σ.functor.obj U ⊗≫
                ((X.obj ◁ σ.functor.map (b i) ≫ (X.halfBraiding.β (U ⊗ T.repr)).hom) ▷
                  (rightDual (σ.functor.obj S.repr) ⊗ σ.functor.obj U) ≫
                  ((U ⊗ T.repr) ⊗ X.obj) ◁ Center.inductionMate ℂ (σ.functor.obj U)
                    (μ σ.functor U T.repr ≫ σ.functor.map (b.homDual i))) ⊗≫ 𝟙 _ := by
            rw [hnat]; monoidal
          _ = 𝟙 _ ⊗≫ X.obj ◁ (η_ (σ.functor.obj S.repr) (rightDual (σ.functor.obj S.repr)) ▷
                σ.functor.obj U ≫ (α_ _ _ _).hom ≫ σ.functor.obj S.repr ◁
                  Center.inductionMate ℂ (σ.functor.obj U)
                    (μ σ.functor U T.repr ≫ σ.functor.map (b.homDual i))) ⊗≫
                X.obj ◁ σ.functor.map (b i) ▷ rightDual (σ.functor.obj T.repr) ⊗≫
                (X.halfBraiding.β (U ⊗ T.repr)).hom ▷ rightDual (σ.functor.obj T.repr) ⊗≫ 𝟙 _ := by
            rw [← whisker_exchange]; monoidal
          _ = 𝟙 _ ⊗≫ X.obj ◁ σ.functor.obj U ◁
                η_ (σ.functor.obj T.repr) (rightDual (σ.functor.obj T.repr)) ⊗≫
                X.obj ◁ (μ σ.functor U T.repr ≫
                  σ.functor.map (b.homDual i ≫ b i)) ▷ rightDual (σ.functor.obj T.repr) ⊗≫
                (X.halfBraiding.β (U ⊗ T.repr)).hom ▷ rightDual (σ.functor.obj T.repr) ⊗≫ 𝟙 _ := by
            rw [coevaluation_comp_inductionMate, σ.functor.map_comp]; monoidal
          _ = _ := by rw [X.halfBraiding.monoidal U T.repr]; monoidal
      have hL2 : ∑ S : SimpleClasses B, uS S ▷ σ.functor.obj U ≫
            twistedInductionβComponent (σ := σ) X.obj U S T =
          ∑ S : SimpleClasses B, ∑ i, uS S ▷ σ.functor.obj U ≫
            twistedInductionTerm (σ := σ) X.obj
              ((finBasis ℂ (S.repr ⟶ U ⊗ T.repr)).homDual i)
              (finBasis ℂ (S.repr ⟶ U ⊗ T.repr) i) := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [twistedInductionβComponent_eq (σ := σ) X.obj U S T
          (finBasis ℂ (S.repr ⟶ U ⊗ T.repr)), Preadditive.comp_sum]
      rw [hL2]
      simp only [hterm]
      have hsum :
          ∑ S : SimpleClasses B, ∑ i,
            (𝟙 (X.obj ⊗ σ.functor.obj U) ⊗≫ X.obj ◁ σ.functor.obj U ◁
                η_ (σ.functor.obj T.repr) (rightDual (σ.functor.obj T.repr)) ⊗≫
              X.obj ◁ (μ σ.functor U T.repr ≫
                σ.functor.map ((finBasis ℂ (S.repr ⟶ U ⊗ T.repr)).homDual i ≫
                  finBasis ℂ (S.repr ⟶ U ⊗ T.repr) i) ≫ δ σ.functor U T.repr) ▷
                rightDual (σ.functor.obj T.repr) ⊗≫
              (X.halfBraiding.β U).hom ▷ σ.functor.obj T.repr ▷
                rightDual (σ.functor.obj T.repr) ⊗≫
              U ◁ (X.halfBraiding.β T.repr).hom ▷ rightDual (σ.functor.obj T.repr) ⊗≫
              𝟙 (U ⊗ twistedSummand σ X.obj T)) =
          𝟙 (X.obj ⊗ σ.functor.obj U) ⊗≫ X.obj ◁ σ.functor.obj U ◁
              η_ (σ.functor.obj T.repr) (rightDual (σ.functor.obj T.repr)) ⊗≫
            X.obj ◁ (μ σ.functor U T.repr ≫
              σ.functor.map (∑ S : SimpleClasses B, ∑ i,
                (finBasis ℂ (S.repr ⟶ U ⊗ T.repr)).homDual i ≫
                  finBasis ℂ (S.repr ⟶ U ⊗ T.repr) i) ≫ δ σ.functor U T.repr) ▷
              rightDual (σ.functor.obj T.repr) ⊗≫
            (X.halfBraiding.β U).hom ▷ σ.functor.obj T.repr ▷
              rightDual (σ.functor.obj T.repr) ⊗≫
            U ◁ (X.halfBraiding.β T.repr).hom ▷ rightDual (σ.functor.obj T.repr) ⊗≫
            𝟙 (U ⊗ twistedSummand σ X.obj T) := by
        simp only [σ.functor.map_sum, Preadditive.comp_sum, Preadditive.sum_comp,
          sum_whiskerRight, whiskerLeft_sum, monoidalComp]
      rw [hsum, sum_sum_homDual_comp_eq_id (k := ℂ) (U ⊗ T.repr)
        (fun S ↦ finBasis ℂ (S.repr ⟶ U ⊗ T.repr)), σ.functor.map_id, id_comp,
        Functor.Monoidal.μ_δ]
      dsimp only [uS]
      calc
        _ = 𝟙 _ ⊗≫ ((X.obj ⊗ σ.functor.obj U) ◁
              η_ (σ.functor.obj T.repr) (rightDual (σ.functor.obj T.repr)) ≫
              (X.halfBraiding.β U).hom ▷
                (σ.functor.obj T.repr ⊗ rightDual (σ.functor.obj T.repr))) ⊗≫
              U ◁ (X.halfBraiding.β T.repr).hom ▷ rightDual (σ.functor.obj T.repr) ⊗≫ 𝟙 _ := by
          monoidal
        _ = _ := by rw [whisker_exchange]; monoidal }

omit [PivotalCategory B] [Simple (𝟙_ B)] in
theorem twistedIndUnit_naturality {X Y : TwistedCenter B σ} (g : X ⟶ Y) :
    g ≫ twistedIndUnit Y = twistedIndUnit X ≫ (twistedInduction (σ := σ)).map g.f := by
  let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
  refine hom_ext (biproduct.hom_ext _ _ fun S ↦ ?_)
  change (g.f ≫ biproduct.lift fun S ↦
      𝟙 Y.obj ⊗≫ Y.obj ◁ η_ (σ.functor.obj S.repr) (rightDual (σ.functor.obj S.repr)) ⊗≫
        (Y.halfBraiding.β S.repr).hom ▷ rightDual (σ.functor.obj S.repr) ⊗≫
        𝟙 (twistedSummand σ Y.obj S)) ≫ biproduct.π (twistedSummand σ Y.obj) S =
    ((biproduct.lift fun S ↦
      𝟙 X.obj ⊗≫ X.obj ◁ η_ (σ.functor.obj S.repr) (rightDual (σ.functor.obj S.repr)) ⊗≫
        (X.halfBraiding.β S.repr).hom ▷ rightDual (σ.functor.obj S.repr) ⊗≫
        𝟙 (twistedSummand σ X.obj S)) ≫
      biproduct.map fun S ↦ S.repr ◁ g.f ▷ rightDual (σ.functor.obj S.repr)) ≫
      biproduct.π (twistedSummand σ Y.obj) S
  rw [assoc, biproduct.lift_π, assoc, biproduct.map_π, biproduct.lift_π_assoc]
  calc
    _ = 𝟙 _ ⊗≫ (g.f ▷ 𝟙_ B ≫
          Y.obj ◁ η_ (σ.functor.obj S.repr) (rightDual (σ.functor.obj S.repr))) ⊗≫
          (Y.halfBraiding.β S.repr).hom ▷ rightDual (σ.functor.obj S.repr) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X.obj ◁ η_ (σ.functor.obj S.repr) (rightDual (σ.functor.obj S.repr)) ⊗≫
          (g.f ▷ σ.functor.obj S.repr ≫ (Y.halfBraiding.β S.repr).hom) ▷
            rightDual (σ.functor.obj S.repr) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [g.comm]; monoidal

/-- Maschke retraction morphism `twistedInduction.obj X.obj ⟶ X` in `TwistedCenter B σ`. -/
def twistedIndRetract (X : TwistedCenter B σ) : (twistedInduction (σ := σ)).obj X.obj ⟶ X :=
  let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
  let rRaw (S : SimpleClasses B) : twistedSummand σ X.obj S ⟶ X.obj :=
    𝟙 _ ⊗≫ (X.halfBraiding.β S.repr).inv ▷ rightDual (σ.functor.obj S.repr) ⊗≫
      X.obj ◁ pivEval (σ.functor.obj S.repr) ⊗≫ 𝟙 _
  let rS (S : SimpleClasses B) : twistedSummand σ X.obj S ⟶ X.obj :=
    ((scalarGlobalDim (B := B))⁻¹ * scalarLeftDim (σ.functor.obj S.repr)) • rRaw S
  { f := biproduct.desc rS
    comm := fun U ↦ by
      let _ := Fintype.ofFinite (SimpleClasses B)
      refine twistedIndObj_hom_ext_left (σ := σ) fun S ↦ ?_
      rw [twistedInduction_obj_β_hom]
      change biproduct.ι (twistedSummand σ X.obj) S ▷ σ.functor.obj U ≫
          biproduct.desc rS ▷ σ.functor.obj U ≫ (X.halfBraiding.β U).hom =
        biproduct.ι (twistedSummand σ X.obj) S ▷ σ.functor.obj U ≫
          twistedIndβHom (σ := σ) X.obj U ≫ U ◁ biproduct.desc rS
      rw [← comp_whiskerRight_assoc, biproduct.ι_desc]
      have hR : biproduct.ι (twistedSummand σ X.obj) S ▷ σ.functor.obj U ≫
            twistedIndβHom (σ := σ) X.obj U ≫ U ◁ biproduct.desc rS =
          ∑ T : SimpleClasses B, twistedInductionβComponent (σ := σ) X.obj U S T ≫
            U ◁ rS T := by
        have hdesc : biproduct.desc rS =
            ∑ T : SimpleClasses B, biproduct.π (twistedSummand σ X.obj) T ≫ rS T := by
          calc
            biproduct.desc rS = (∑ T : SimpleClasses B,
                biproduct.π (twistedSummand σ X.obj) T ≫ biproduct.ι (twistedSummand σ X.obj) T) ≫
                biproduct.desc rS := by rw [biproduct.total, id_comp]
            _ = _ := by simp only [Preadditive.sum_comp, assoc, biproduct.ι_desc]
        rw [hdesc]
        simp only [whiskerLeft_sum, Preadditive.comp_sum, whiskerLeft_comp,
          ι_twistedIndβHom_π_assoc]
      rw [hR]
      have hterm (T : SimpleClasses B) (i : Fin (finrank ℂ (S.repr ⟶ U ⊗ T.repr))) :
          twistedInductionTerm (σ := σ) X.obj
              ((finBasis ℂ (S.repr ⟶ U ⊗ T.repr)).homDual i)
              (finBasis ℂ (S.repr ⟶ U ⊗ T.repr) i) ≫ U ◁ rRaw T =
          𝟙 _ ⊗≫ (X.halfBraiding.β S.repr).inv ▷ rightDual (σ.functor.obj S.repr) ▷
              σ.functor.obj U ⊗≫
            X.obj ◁ (σ.functor.obj S.repr ◁
                (Center.inductionMate ℂ (σ.functor.obj U)
                  (μ σ.functor U T.repr ≫
                    σ.functor.map ((finBasis ℂ (S.repr ⟶ U ⊗ T.repr)).homDual i)) ≫
                leftPivMate (σ.functor.obj U)
                  (σ.functor.map (finBasis ℂ (S.repr ⟶ U ⊗ T.repr) i) ≫
                    δ σ.functor U T.repr)) ≫
              (α_ _ _ _).inv ≫ pivEval (σ.functor.obj S.repr) ▷ σ.functor.obj U ≫
              (λ_ (σ.functor.obj U)).hom) ⊗≫
            (X.halfBraiding.β U).hom ⊗≫ 𝟙 _ := by
        let b := finBasis ℂ (S.repr ⟶ U ⊗ T.repr)
        dsimp only [rRaw]
        rw [twistedInductionTerm_apply, whiskerLeft_inductionMate_comp_leftPivMate_pivEval]
        have hstep : b i ▷ X.obj ≫ (α_ U T.repr X.obj).hom ≫ U ◁ (X.halfBraiding.β T.repr).inv =
            (X.halfBraiding.β S.repr).inv ≫
              X.obj ◁ (σ.functor.map (b i) ≫ δ σ.functor U T.repr) ≫
              (α_ X.obj (σ.functor.obj U) (σ.functor.obj T.repr)).inv ≫
              (X.halfBraiding.β U).hom ▷ σ.functor.obj T.repr ≫
              (α_ U X.obj (σ.functor.obj T.repr)).hom := by
          have hm := congrArg (fun u ↦ b i ▷ X.obj ≫ u ≫ X.obj ◁ δ σ.functor U T.repr ≫
            (α_ X.obj (σ.functor.obj U) (σ.functor.obj T.repr)).inv ≫
            (X.halfBraiding.β U).hom ▷ σ.functor.obj T.repr ≫
            (α_ U X.obj (σ.functor.obj T.repr)).hom) (X.halfBraiding.monoidal_inv U T.repr)
          rw [X.halfBraiding.naturality_inv_assoc (b i)] at hm
          simp only [assoc, ← whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ, whiskerLeft_id,
            id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
            id_whiskerRight, comp_id] at hm
          simpa only [whiskerLeft_comp, assoc] using hm.symm
        calc
          _ = 𝟙 _ ⊗≫ b i ▷ X.obj ▷ (rightDual (σ.functor.obj S.repr) ⊗ σ.functor.obj U) ⊗≫
                ((U ⊗ T.repr ⊗ X.obj) ◁ Center.inductionMate ℂ (σ.functor.obj U)
                  (μ σ.functor U T.repr ≫ σ.functor.map (b.homDual i)) ≫
                (U ◁ (X.halfBraiding.β T.repr).inv) ▷ rightDual (σ.functor.obj T.repr)) ⊗≫
                U ◁ X.obj ◁ pivEval (σ.functor.obj T.repr) ⊗≫ 𝟙 _ := by
            monoidal
          _ = 𝟙 _ ⊗≫
                (b i ▷ X.obj ≫ (α_ U T.repr X.obj).hom ≫ U ◁ (X.halfBraiding.β T.repr).inv) ▷
                  (rightDual (σ.functor.obj S.repr) ⊗ σ.functor.obj U) ⊗≫
                (U ⊗ X.obj ⊗ σ.functor.obj T.repr) ◁
                  Center.inductionMate ℂ (σ.functor.obj U)
                    (μ σ.functor U T.repr ≫ σ.functor.map (b.homDual i)) ⊗≫
                U ◁ X.obj ◁ pivEval (σ.functor.obj T.repr) ⊗≫ 𝟙 _ := by
            rw [whisker_exchange]; monoidal
          _ = 𝟙 _ ⊗≫ (X.halfBraiding.β S.repr).inv ▷ rightDual (σ.functor.obj S.repr) ▷
                σ.functor.obj U ⊗≫
                X.obj ◁ (σ.functor.map (b i) ≫ δ σ.functor U T.repr) ▷
                  rightDual (σ.functor.obj S.repr) ▷ σ.functor.obj U ⊗≫
                ((X.halfBraiding.β U).hom ▷ (σ.functor.obj T.repr ⊗
                  rightDual (σ.functor.obj S.repr) ⊗ σ.functor.obj U) ≫
                  (U ⊗ X.obj) ◁ (σ.functor.obj T.repr ◁
                    Center.inductionMate ℂ (σ.functor.obj U)
                      (μ σ.functor U T.repr ≫ σ.functor.map (b.homDual i)) ≫
                    pivEval (σ.functor.obj T.repr))) ⊗≫ 𝟙 _ := by
            rw [hstep]; monoidal
          _ = _ := by rw [← whisker_exchange]; monoidal
      have hR_eval :
          ∑ T : SimpleClasses B, twistedInductionβComponent (σ := σ) X.obj U S T ≫ U ◁ rS T =
          (scalarGlobalDim (B := B))⁻¹ •
            (𝟙 _ ⊗≫ (X.halfBraiding.β S.repr).inv ▷ rightDual (σ.functor.obj S.repr) ▷
                σ.functor.obj U ⊗≫
              X.obj ◁ (σ.functor.obj S.repr ◁
                  (∑ T : SimpleClasses B, scalarLeftDim (σ.functor.obj T.repr) •
                    ∑ i, Center.inductionMate ℂ (σ.functor.obj U)
                        (μ σ.functor U T.repr ≫
                          σ.functor.map ((finBasis ℂ (S.repr ⟶ U ⊗ T.repr)).homDual i)) ≫
                      leftPivMate (σ.functor.obj U)
                        (σ.functor.map (finBasis ℂ (S.repr ⟶ U ⊗ T.repr) i) ≫
                          δ σ.functor U T.repr)) ≫
                (α_ _ _ _).inv ≫ pivEval (σ.functor.obj S.repr) ▷ σ.functor.obj U ≫
                (λ_ (σ.functor.obj U)).hom) ⊗≫
              (X.halfBraiding.β U).hom ⊗≫ 𝟙 _) := by
        have hstep1 :
            ∑ T : SimpleClasses B, twistedInductionβComponent (σ := σ) X.obj U S T ≫ U ◁ rS T =
            ∑ T : SimpleClasses B,
              ((scalarGlobalDim (B := B))⁻¹ * scalarLeftDim (σ.functor.obj T.repr)) •
                ∑ i, twistedInductionTerm (σ := σ) X.obj
                    ((finBasis ℂ (S.repr ⟶ U ⊗ T.repr)).homDual i)
                    (finBasis ℂ (S.repr ⟶ U ⊗ T.repr) i) ≫ U ◁ rRaw T := by
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [twistedInductionβComponent_eq (σ := σ) X.obj U S T
            (finBasis ℂ (S.repr ⟶ U ⊗ T.repr))]
          simp only [rS, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Preadditive.sum_comp]
        rw [hstep1]
        simp only [hterm, mul_smul, ← Finset.smul_sum]
        congr 1
        simp only [whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum,
          MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, monoidalComp]
      rw [hR_eval, sum_scalarLeftDim_twisted_inductionMate_comp_leftPivMate σ U S]
      dsimp only [rS, rRaw]
      simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
        Linear.smul_comp, Linear.comp_smul, whiskerLeft_id, id_comp, smul_smul, monoidalComp]
      congr 1
      calc
        _ = 𝟙 _ ⊗≫ (X.halfBraiding.β S.repr).inv ▷ rightDual (σ.functor.obj S.repr) ▷
              σ.functor.obj U ⊗≫ X.obj ◁ pivEval (σ.functor.obj S.repr) ▷ σ.functor.obj U ⊗≫
              (X.halfBraiding.β U).hom ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by monoidal }

theorem twistedIndUnit_comp_twistedIndRetract (X : TwistedCenter B σ) :
    twistedIndUnit X ≫ twistedIndRetract X = 𝟙 X := by
  let _ := Fintype.ofFinite (SimpleClasses B)
  let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
  refine hom_ext ?_
  change biproduct.lift (fun S ↦
      𝟙 X.obj ⊗≫ X.obj ◁ η_ (σ.functor.obj S.repr) (rightDual (σ.functor.obj S.repr)) ⊗≫
        (X.halfBraiding.β S.repr).hom ▷ rightDual (σ.functor.obj S.repr) ⊗≫
        𝟙 (twistedSummand σ X.obj S)) ≫
    biproduct.desc (fun S ↦
      ((scalarGlobalDim (B := B))⁻¹ * scalarLeftDim (σ.functor.obj S.repr)) •
        (𝟙 (twistedSummand σ X.obj S) ⊗≫
          (X.halfBraiding.β S.repr).inv ▷ rightDual (σ.functor.obj S.repr) ⊗≫
          X.obj ◁ pivEval (σ.functor.obj S.repr) ⊗≫ 𝟙 X.obj)) = 𝟙 X.obj
  rw [biproduct.lift_desc]
  have hterm (S : SimpleClasses B) :
      (𝟙 X.obj ⊗≫ X.obj ◁ η_ (σ.functor.obj S.repr) (rightDual (σ.functor.obj S.repr)) ⊗≫
          (X.halfBraiding.β S.repr).hom ▷ rightDual (σ.functor.obj S.repr) ⊗≫
          𝟙 (twistedSummand σ X.obj S)) ≫
        (((scalarGlobalDim (B := B))⁻¹ * scalarLeftDim (σ.functor.obj S.repr)) •
          (𝟙 (twistedSummand σ X.obj S) ⊗≫
            (X.halfBraiding.β S.repr).inv ▷ rightDual (σ.functor.obj S.repr) ⊗≫
            X.obj ◁ pivEval (σ.functor.obj S.repr) ⊗≫ 𝟙 X.obj)) =
      ((scalarGlobalDim (B := B))⁻¹ *
        (scalarRightDim (σ.functor.obj S.repr) * scalarLeftDim (σ.functor.obj S.repr))) •
        𝟙 X.obj := by
    rw [Linear.comp_smul]
    have hwire :
        (𝟙 X.obj ⊗≫ X.obj ◁ η_ (σ.functor.obj S.repr) (rightDual (σ.functor.obj S.repr)) ⊗≫
            (X.halfBraiding.β S.repr).hom ▷ rightDual (σ.functor.obj S.repr) ⊗≫
            𝟙 (twistedSummand σ X.obj S)) ≫
          (𝟙 (twistedSummand σ X.obj S) ⊗≫
            (X.halfBraiding.β S.repr).inv ▷ rightDual (σ.functor.obj S.repr) ⊗≫
            X.obj ◁ pivEval (σ.functor.obj S.repr) ⊗≫ 𝟙 X.obj) =
        scalarRightDim (σ.functor.obj S.repr) • 𝟙 X.obj := by
      calc
        _ = (ρ_ X.obj).inv ≫
              X.obj ◁ η_ (σ.functor.obj S.repr) (rightDual (σ.functor.obj S.repr)) ≫
              (α_ X.obj (σ.functor.obj S.repr) (rightDual (σ.functor.obj S.repr))).inv ≫
              ((X.halfBraiding.β S.repr).hom ≫ (X.halfBraiding.β S.repr).inv) ▷
                rightDual (σ.functor.obj S.repr) ≫
              (α_ X.obj (σ.functor.obj S.repr) (rightDual (σ.functor.obj S.repr))).hom ≫
              X.obj ◁ pivEval (σ.functor.obj S.repr) ≫ (ρ_ X.obj).hom := by
          rw [comp_whiskerRight]; monoidal
        _ = (ρ_ X.obj).inv ≫
              X.obj ◁ (η_ (σ.functor.obj S.repr) (rightDual (σ.functor.obj S.repr)) ≫
                pivEval (σ.functor.obj S.repr)) ≫ (ρ_ X.obj).hom := by
          rw [Iso.hom_inv_id, id_whiskerRight, id_comp, Iso.inv_hom_id_assoc,
            whiskerLeft_comp, assoc]
        _ = (ρ_ X.obj).inv ≫ X.obj ◁ (scalarRightDim (σ.functor.obj S.repr) • 𝟙 (𝟙_ B)) ≫
              (ρ_ X.obj).hom := by rw [coev_comp_pivEval, scalarRightDim_smul_id]
        _ = scalarRightDim (σ.functor.obj S.repr) • 𝟙 X.obj := by
          rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
            id_comp, Iso.inv_hom_id]
    rw [hwire, smul_smul]
    congr 1; ring
  simp_rw [hterm]
  rw [← Finset.sum_smul, ← Finset.mul_sum]
  have hsum :
      ∑ S : SimpleClasses B,
        scalarRightDim (σ.functor.obj S.repr) * scalarLeftDim (σ.functor.obj S.repr) =
      scalarGlobalDim (B := B) := by
    rw [scalarGlobalDim_eq_sum]
    let eqv := σ.functor.asEquivalence
    refine Fintype.sum_equiv (SimpleClasses.equiv eqv) _ _ fun S ↦ ?_
    have e := SimpleClasses.equivApplyReprIso eqv S
    change scalarRightDim (eqv.functor.obj S.repr) * scalarLeftDim (eqv.functor.obj S.repr) = _
    rw [scalarRightDim_congr e.symm, scalarLeftDim_congr e.symm]
  rw [hsum, inv_mul_cancel₀ (scalarGlobalDim_ne_zero (B := B)), one_smul]

/-- `TwistedCenter B σ` is finite semisimple. -/
instance instIsFiniteSemisimpleCategory : IsFiniteSemisimpleCategory (TwistedCenter B σ) := by
  let i : 𝟭 (TwistedCenter B σ) ⟶ forget B σ ⋙ twistedInduction (σ := σ) :=
    { app := twistedIndUnit
      naturality := fun {_ _} g ↦ twistedIndUnit_naturality g }
  let _ (X : TwistedCenter B σ) : IsSplitMono (i.app X) :=
    IsSplitMono.mk' ⟨twistedIndRetract X, twistedIndUnit_comp_twistedIndRetract X⟩
  exact IsFiniteSemisimpleCategory.of_natTrans (forget B σ) (twistedInduction (σ := σ)) i

/-- `TwistedCenter B σ` has finitely many simple isomorphism classes. -/
instance instFiniteSimpleClasses : Finite (SimpleClasses (TwistedCenter B σ)) := by
  let _ := Fintype.ofFinite (SimpleClasses B)
  let _ : (twistedInduction (σ := σ)).Additive := twistedInduction_additive
  refine finite_simpleClasses_of_forall_simple_exists_hom_ne_zero
    (fun S : SimpleClasses B ↦ (twistedInduction (σ := σ)).obj S.repr) fun X _ ↦ ?_
  have hu_ne : twistedIndUnit X ≠ 0 := by
    intro h0
    have h1 := twistedIndUnit_comp_twistedIndRetract X
    rw [h0, zero_comp] at h1
    exact CategoryTheory.id_ne_zero X h1.symm
  let b (S : SimpleClasses B) := finBasis ℂ (S.repr ⟶ X.obj)
  have hdecomp : twistedIndUnit X = ∑ S : SimpleClasses B, ∑ j,
      twistedIndUnit X ≫ (twistedInduction (σ := σ)).map ((b S).homDual j) ≫
        (twistedInduction (σ := σ)).map (b S j) := by
    conv_lhs => rw [← comp_id (twistedIndUnit X), ← (twistedInduction (σ := σ)).map_id,
      ← sum_sum_homDual_comp_eq_id (k := ℂ) X.obj b]
    simp only [(twistedInduction (σ := σ)).map_sum, Preadditive.comp_sum,
      (twistedInduction (σ := σ)).map_comp]
  by_contra! hall
  apply hu_ne
  rw [hdecomp]
  refine Finset.sum_eq_zero fun S _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← assoc, hall S (twistedIndUnit X ≫ (twistedInduction (σ := σ)).map ((b S).homDual j)),
    zero_comp]

omit [PivotalCategory B] in
/-- `TwistedCenter B σ` contains a nonzero object. -/
theorem exists_nonzero : ∃ X : TwistedCenter B σ, ¬IsZero X := by
  let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
  refine ⟨(twistedInduction (σ := σ)).obj (𝟙_ B), fun hZ ↦ ?_⟩
  have hid : 𝟙 (twistedIndObj σ (𝟙_ B)) = 0 := congrArg Hom.f (hZ.eq_of_src (𝟙 _) 0)
  let S₀ : SimpleClasses B := SimpleClasses.classOf (𝟙_ B)
  let e₀ : S₀.repr ≅ 𝟙_ B := SimpleClasses.classOfReprIso (𝟙_ B)
  let e₁ : σ.functor.obj S₀.repr ≅ 𝟙_ B :=
    σ.functor.mapIso e₀ ≪≫ (Functor.Monoidal.εIso σ.functor).symm
  let e₁d : rightDual (σ.functor.obj S₀.repr) ≅ 𝟙_ B :=
    e₁.rightAdjointMate.symm ≪≫ rightDualIso HasRightDual.exact exactPairingUnit
  let isoSum : twistedSummand σ (𝟙_ B) S₀ ≅ 𝟙_ B :=
    (e₀ ⊗ᵢ (Iso.refl (𝟙_ B) ⊗ᵢ e₁d)) ≪≫ λ_ (𝟙_ B ⊗ 𝟙_ B) ≪≫ λ_ (𝟙_ B)
  have hS₀ : 𝟙 (twistedSummand σ (𝟙_ B) S₀) = 0 := by
    have h := congrArg (fun f ↦ biproduct.ι (twistedSummand σ (𝟙_ B)) S₀ ≫ f ≫
      biproduct.π (twistedSummand σ (𝟙_ B)) S₀) hid
    simpa using h
  have h1 : 𝟙 (𝟙_ B) = 0 := by
    have h := congrArg (fun f ↦ isoSum.inv ≫ f ≫ isoSum.hom) hS₀
    simpa using h
  exact CategoryTheory.id_ne_zero (𝟙_ B) h1

/-- `TwistedCenter B σ` contains a simple object. -/
theorem exists_simple : ∃ X : TwistedCenter B σ, Simple X := by
  obtain ⟨X, hX⟩ := exists_nonzero (B := B) (σ := σ)
  obtain ⟨S, hS, _, _⟩ := exists_simple_hom_ne_zero hX
  exact ⟨S, hS⟩

end MaschkeSplitting

/-! ### Alpha-Induction Monoidal Isomorphism on `TwistedCenter B σ` -/

section AlphaRepresentation

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [BraidedCategory B]
  [BalancedCategory B] (σ : BraidedAutoequiv B)

private def twistedAlphaCompHom (Z : B) (X : TwistedCenter B σ) :
    Z ⊗ X.obj ⟶ σ.functor.obj Z ⊗ X.obj :=
  (X.halfBraiding.β Z).inv ≫ (β_ (σ.functor.obj Z) X.obj).inv ≫
    BalancedCategory.twist.inv.app (σ.functor.obj Z) ▷ X.obj

private def twistedAlphaCompInv (Z : B) (X : TwistedCenter B σ) :
    σ.functor.obj Z ⊗ X.obj ⟶ Z ⊗ X.obj :=
  BalancedCategory.twist.hom.app (σ.functor.obj Z) ▷ X.obj ≫
    (β_ (σ.functor.obj Z) X.obj).hom ≫ (X.halfBraiding.β Z).hom

private lemma twistedAlphaComp_comm (Z : B) (X : TwistedCenter B σ) (U : B) :
    twistedAlphaCompHom σ Z X ▷ σ.functor.obj U ≫
        ((actionHalfBraiding (σ.functor.obj Z) X).β U).hom =
      ((actionHalfBraiding Z X).β U).hom ≫ U ◁ twistedAlphaCompHom σ Z X := by
  dsimp only [twistedAlphaCompHom]
  simp only [actionHalfBraiding_β_hom, comp_whiskerRight, whiskerLeft_comp, assoc]
  let A := σ.functor.obj Z
  let V := σ.functor.obj U
  let c := X.halfBraiding
  let t : A ⟶ A := BalancedCategory.twist.inv.app A
  have hθ : (t ▷ X.obj) ▷ V ≫ (α_ A X.obj V).hom ≫
        A ◁ (c.β U).hom ≫ (α_ A U X.obj).inv ≫ (β_ A U).hom ▷ X.obj ≫ (α_ U A X.obj).hom =
      (α_ A X.obj V).hom ≫ A ◁ (c.β U).hom ≫ (α_ A U X.obj).inv ≫ (β_ A U).hom ▷ X.obj ≫
        (α_ U A X.obj).hom ≫ U ◁ (t ▷ X.obj) := by
    calc
      _ = 𝟙 _ ⊗≫ (t ▷ (X.obj ⊗ V) ≫ A ◁ (c.β U).hom) ⊗≫
            (β_ A U).hom ▷ X.obj ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ A ◁ (c.β U).hom ⊗≫ (t ▷ U ≫ (β_ A U).hom) ▷
            X.obj ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
      _ = _ := by rw [braiding_naturality_left]; monoidal
  change (c.β Z).inv ▷ V ≫ (β_ A X.obj).inv ▷ V ≫ (t ▷ X.obj) ▷ V ≫ (α_ A X.obj V).hom ≫
      A ◁ (c.β U).hom ≫ (α_ A U X.obj).inv ≫ (β_ A U).hom ▷ X.obj ≫ (α_ U A X.obj).hom =
    (α_ Z X.obj V).hom ≫ Z ◁ (c.β U).hom ≫ (α_ Z U X.obj).inv ≫ (β_ Z U).hom ▷ X.obj ≫
      (α_ U Z X.obj).hom ≫ U ◁ (c.β Z).inv ≫ U ◁ (β_ A X.obj).inv ≫ U ◁ (t ▷ X.obj)
  rw [hθ]
  have hmid :
      (β_ A X.obj).inv ▷ V ≫ (α_ A X.obj V).hom ≫ A ◁ (c.β U).hom ≫ (α_ A U X.obj).inv ≫
        (β_ A U).hom ▷ X.obj ≫ (α_ U A X.obj).hom =
      (α_ X.obj A V).hom ≫ X.obj ◁ (β_ A V).hom ≫ (α_ X.obj V A).inv ≫
        (c.β U).hom ▷ A ≫ (α_ U X.obj A).hom ≫ U ◁ (β_ A X.obj).inv := by
    have h1 : (β_ A X.obj).inv ▷ V =
        (α_ X.obj A V).hom ≫ X.obj ◁ (β_ A V).hom ≫ (α_ X.obj V A).inv ≫
          (β_ A (X.obj ⊗ V)).inv ≫ (α_ A X.obj V).inv := by
      rw [braiding_tensor_right_inv A X.obj V]
      simp only [assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id,
        whiskerLeft_id, id_comp, Iso.hom_inv_id_assoc, comp_id]
    rw [h1]
    simp only [assoc, Iso.inv_hom_id_assoc, ← braiding_inv_naturality_left_assoc,
      braiding_tensor_right_inv A U X.obj]
    simp only [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
      id_whiskerRight, id_comp, comp_id]
  have hcore :
      (c.β Z).inv ▷ V ≫ (α_ X.obj A V).hom ≫ X.obj ◁ (β_ A V).hom ≫ (α_ X.obj V A).inv ≫
        (c.β U).hom ▷ A ≫ (α_ U X.obj A).hom =
      (α_ Z X.obj V).hom ≫ Z ◁ (c.β U).hom ≫ (α_ Z U X.obj).inv ≫ (β_ Z U).hom ▷ X.obj ≫
        (α_ U Z X.obj).hom ≫ U ◁ (c.β Z).inv := by
    rw [← cancel_epi ((c.β Z).hom ▷ V), ← comp_whiskerRight_assoc, Iso.hom_inv_id,
      id_whiskerRight, id_comp, ← cancel_mono (U ◁ (c.β Z).hom)]
    simp only [assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, comp_id]
    have hbr : (β_ A V).hom ≫ μ σ.functor U Z = μ σ.functor Z U ≫ σ.functor.map (β_ Z U).hom :=
      (Functor.Braided.braided (F := σ.functor) Z U).symm
    calc
      _ = (α_ X.obj A V).hom ≫ X.obj ◁ ((β_ A V).hom ≫ μ σ.functor U Z ≫ δ σ.functor U Z) ≫
            (α_ X.obj V A).inv ≫ (c.β U).hom ▷ A ≫ (α_ U X.obj A).hom ≫
            U ◁ (c.β Z).hom := by
        dsimp only [A, V]
        simp only [Functor.Monoidal.μ_δ, comp_id]
      _ = (α_ X.obj A V).hom ≫ X.obj ◁ ((β_ A V).hom ≫ μ σ.functor U Z) ≫
            (X.obj ◁ δ σ.functor U Z ≫ (α_ X.obj V A).inv ≫ (c.β U).hom ▷ A ≫
              (α_ U X.obj A).hom ≫ U ◁ (c.β Z).hom ≫ (α_ U Z X.obj).inv) ≫
            (α_ U Z X.obj).hom := by
        simp only [whiskerLeft_comp, assoc, Iso.inv_hom_id, comp_id]
      _ = (α_ X.obj A V).hom ≫ X.obj ◁ μ σ.functor Z U ≫ X.obj ◁ σ.functor.map (β_ Z U).hom ≫
            (c.β (U ⊗ Z)).hom ≫ (α_ U Z X.obj).hom := by
        rw [hbr, ← c.monoidal U Z]; simp only [whiskerLeft_comp, assoc]
      _ = (α_ X.obj A V).hom ≫ X.obj ◁ μ σ.functor Z U ≫ (c.β (Z ⊗ U)).hom ≫
            (β_ Z U).hom ▷ X.obj ≫ (α_ U Z X.obj).hom := by
        rw [c.naturality_assoc]
      _ = _ := by
        rw [c.monoidal Z U]
        dsimp only [A, V]
        simp only [assoc, ← whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ, whiskerLeft_id,
          id_comp, Iso.hom_inv_id_assoc]
  rw [reassoc_of% hmid, reassoc_of% hcore]

private def twistedAlphaCompIso (Z : B) (X : TwistedCenter B σ) :
    Z ⊙ₗ X ≅ σ.functor.obj Z ⊙ₗ X :=
  isoMk
    { hom := twistedAlphaCompHom σ Z X
      inv := twistedAlphaCompInv σ Z X
      hom_inv_id := by
        dsimp only [twistedAlphaCompHom, twistedAlphaCompInv]
        simp only [assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id_app, id_whiskerRight,
          id_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
      inv_hom_id := by
        dsimp only [twistedAlphaCompHom, twistedAlphaCompInv]
        simp only [assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight, Iso.hom_inv_id_app,
          id_whiskerRight]
        rfl }
    (twistedAlphaComp_comm σ Z X)

private def twistedAlphaObjIso (Z : B) :
    (alphaPlus B (TwistedCenter B σ)).obj Z ≅
      (σ.functor ⋙ alphaMinus B (TwistedCenter B σ)).obj Z :=
  let e : ((alphaPlus B (TwistedCenter B σ)).obj Z).toFunctor ≅
      ((σ.functor ⋙ alphaMinus B (TwistedCenter B σ)).obj Z).toFunctor :=
    { hom :=
        { app := fun X ↦ (twistedAlphaCompIso σ Z X).hom
          naturality := fun {X X'} g ↦ hom_ext (by
            let t : σ.functor.obj Z ⟶ σ.functor.obj Z :=
              BalancedCategory.twist.inv.app (σ.functor.obj Z)
            change (Z ◁ g.f) ≫ (X'.halfBraiding.β Z).inv ≫ (β_ (σ.functor.obj Z) X'.obj).inv ≫
                t ▷ X'.obj =
              ((X.halfBraiding.β Z).inv ≫ (β_ (σ.functor.obj Z) X.obj).inv ≫ t ▷ X.obj) ≫
                (σ.functor.obj Z ◁ g.f)
            rw [g.comm_inv_assoc, braiding_inv_naturality_left_assoc, whisker_exchange, assoc,
              assoc]) }
      inv :=
        { app := fun X ↦ (twistedAlphaCompIso σ Z X).inv
          naturality := fun {X X'} g ↦ hom_ext (by
            let t : σ.functor.obj Z ⟶ σ.functor.obj Z :=
              BalancedCategory.twist.hom.app (σ.functor.obj Z)
            change (σ.functor.obj Z ◁ g.f) ≫ t ▷ X'.obj ≫ (β_ (σ.functor.obj Z) X'.obj).hom ≫
                (X'.halfBraiding.β Z).hom =
              (t ▷ X.obj ≫ (β_ (σ.functor.obj Z) X.obj).hom ≫ (X.halfBraiding.β Z).hom) ≫
                (Z ◁ g.f)
            rw [whisker_exchange_assoc, braiding_naturality_right_assoc, g.comm, assoc, assoc]) }
      hom_inv_id := by
        ext X
        exact congrArg Hom.f (twistedAlphaCompIso σ Z X).hom_inv_id
      inv_hom_id := by
        ext X
        exact congrArg Hom.f (twistedAlphaCompIso σ Z X).inv_hom_id }
  let _ : NatTrans.IsLeftLinear e.hom B := ⟨fun Y X ↦ hom_ext (by
    let A := σ.functor.obj Z
    let t : A ⟶ A := BalancedCategory.twist.inv.app A
    change ((α_ Y Z X.obj).inv ≫ (β_ Y Z).hom ▷ X.obj ≫ (α_ Z Y X.obj).hom) ≫
        ((actionHalfBraiding Y X).β Z).inv ≫ (β_ A (Y ⊗ X.obj)).inv ≫ t ▷ (Y ⊗ X.obj) =
      Y ◁ ((X.halfBraiding.β Z).inv ≫ (β_ A X.obj).inv ≫ t ▷ X.obj) ≫
        ((α_ Y A X.obj).inv ≫ (β_ A Y).inv ▷ X.obj ≫ (α_ A Y X.obj).hom)
    simp only [actionHalfBraiding_β_inv, braiding_tensor_right_inv, whiskerLeft_comp, assoc,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, id_comp,
      Iso.inv_hom_id_assoc]
    symm
    calc
      _ = 𝟙 _ ⊗≫ Y ◁ (X.halfBraiding.β Z).inv ⊗≫ Y ◁ (β_ A X.obj).inv ⊗≫
            (Y ◁ t ≫ (β_ A Y).inv) ▷ X.obj ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [braiding_inv_naturality_right]; monoidal)⟩
  LeftLinearFunctor.isoMk e

/-- Natural isomorphism `alphaPlus B (TwistedCenter B σ) ≅
σ.functor ⋙ alphaMinus B (TwistedCenter B σ)`. -/
def twistedAlphaIso :
    alphaPlus B (TwistedCenter B σ) ≅ σ.functor ⋙ alphaMinus B (TwistedCenter B σ) :=
  NatIso.ofComponents (twistedAlphaObjIso σ) fun {Z Z'} f ↦ by
    ext X
    change f ▷ X.obj ≫ twistedAlphaCompHom σ Z' X =
      twistedAlphaCompHom σ Z X ≫ σ.functor.map f ▷ X.obj
    dsimp only [twistedAlphaCompHom]
    have htn := BalancedCategory.twist.inv.naturality (σ.functor.map f)
    dsimp only [Functor.id_map] at htn
    rw [X.halfBraiding.naturality_inv_assoc f, braiding_inv_naturality_right_assoc,
      ← comp_whiskerRight, htn, comp_whiskerRight, assoc, assoc]

@[simp]
theorem twistedAlphaIso_hom_app_app_f (Z : B) (X : TwistedCenter B σ) :
    (((twistedAlphaIso σ).hom.app Z).hom.app X).f =
      (X.halfBraiding.β Z).inv ≫ (β_ (σ.functor.obj Z) X.obj).inv ≫
        BalancedCategory.twist.inv.app (σ.functor.obj Z) ▷ X.obj := by rfl

/-- The natural isomorphism `twistedAlphaIso σ` is monoidal. -/
instance isMonoidal_twistedAlphaIso : NatTrans.IsMonoidal (twistedAlphaIso σ).hom where
  unit := by
    ext X
    change (λ_ X.obj).inv ≫ ((X.halfBraiding.β (𝟙_ B)).inv ≫
        (β_ (σ.functor.obj (𝟙_ B)) X.obj).inv ≫
        BalancedCategory.twist.inv.app (σ.functor.obj (𝟙_ B)) ▷ X.obj) =
      (λ_ X.obj).inv ≫ ε σ.functor ▷ X.obj
    have hβu : (λ_ X.obj).inv ≫ (X.halfBraiding.β (𝟙_ B)).inv =
        (ρ_ X.obj).inv ≫ X.obj ◁ ε σ.functor := by
      rw [Iso.comp_inv_eq, assoc, X.halfBraiding.β_tensorUnit_hom, ← whiskerLeft_comp_assoc,
        Functor.Monoidal.ε_η, whiskerLeft_id, id_comp, Iso.inv_hom_id_assoc]
    have hθu : ε σ.functor ≫ BalancedCategory.twist.inv.app (σ.functor.obj (𝟙_ B)) =
        ε σ.functor := by
      have htn := BalancedCategory.twist.inv.naturality (ε σ.functor)
      dsimp only [Functor.id_map] at htn
      rw [htn, BalancedCategory.twist_inv_app_unit]
      exact id_comp (ε σ.functor)
    rw [reassoc_of% hβu, braiding_inv_naturality_right_assoc, ← comp_whiskerRight, hθu]
    have hbu : (ρ_ X.obj).inv ≫ (β_ (𝟙_ B) X.obj).inv = (λ_ X.obj).inv := by
      rw [Iso.comp_inv_eq, braiding_tensorUnit_left, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hbu]
  tensor Z₁ Z₂ := by
    ext X
    let A₁ := σ.functor.obj Z₁
    let A₂ := σ.functor.obj Z₂
    let c := X.halfBraiding
    let t₁ : A₁ ⟶ A₁ := BalancedCategory.twist.inv.app A₁
    let t₂ : A₂ ⟶ A₂ := BalancedCategory.twist.inv.app A₂
    change (α_ Z₁ Z₂ X.obj).inv ≫
        ((c.β (Z₁ ⊗ Z₂)).inv ≫ (β_ (σ.functor.obj (Z₁ ⊗ Z₂)) X.obj).inv ≫
          BalancedCategory.twist.inv.app (σ.functor.obj (Z₁ ⊗ Z₂)) ▷ X.obj) =
      ((((actionHalfBraiding Z₂ X).β Z₁).inv ≫ (β_ A₁ (Z₂ ⊗ X.obj)).inv ≫ t₁ ▷ (Z₂ ⊗ X.obj)) ≫
        A₁ ◁ ((c.β Z₂).inv ≫ (β_ A₂ X.obj).inv ≫ t₂ ▷ X.obj)) ≫
        ((α_ A₁ A₂ X.obj).inv ≫ μ σ.functor Z₁ Z₂ ▷ X.obj)
    simp only [assoc]
    have hLHS :
        (α_ Z₁ Z₂ X.obj).inv ≫ (c.β (Z₁ ⊗ Z₂)).inv ≫
          (β_ (σ.functor.obj (Z₁ ⊗ Z₂)) X.obj).inv ≫
          BalancedCategory.twist.inv.app (σ.functor.obj (Z₁ ⊗ Z₂)) ▷ X.obj =
        (Z₁ ◁ (c.β Z₂).inv ≫ (α_ Z₁ X.obj A₂).inv ≫ (c.β Z₁).inv ▷ A₂ ≫
          (α_ X.obj A₁ A₂).hom) ≫
          (β_ (A₁ ⊗ A₂) X.obj).inv ≫
          ((β_ A₂ A₁).inv ≫ (β_ A₁ A₂).inv) ▷ X.obj ≫
          (t₁ ⊗ₘ t₂) ▷ X.obj ≫ μ σ.functor Z₁ Z₂ ▷ X.obj := by
      rw [c.monoidal_inv Z₁ Z₂]
      simp only [assoc, Iso.inv_hom_id_assoc, braiding_inv_naturality_right_assoc]
      have htn := BalancedCategory.twist.inv.naturality (μ σ.functor Z₁ Z₂)
      dsimp only [Functor.id_map] at htn
      rw [← comp_whiskerRight, htn, BalancedCategory.twist_inv_tensor A₁ A₂]
      simp only [comp_whiskerRight, assoc]
      rfl
    have hbr_inv : σ.functor.map (β_ Z₂ Z₁).inv ≫ δ σ.functor Z₂ Z₁ =
        δ σ.functor Z₁ Z₂ ≫ (β_ A₂ A₁).inv := by
      rw [← cancel_epi (μ σ.functor Z₁ Z₂), ← cancel_mono (μ σ.functor Z₂ Z₁)]
      simp only [assoc, Functor.Monoidal.δ_μ, comp_id, Functor.Monoidal.μ_δ_assoc]
      rw [← cancel_mono (σ.functor.map (β_ Z₂ Z₁).hom)]
      simp only [assoc, ← σ.functor.map_comp, Iso.inv_hom_id, σ.functor.map_id, comp_id,
        Functor.Braided.braided]
      dsimp only [A₁, A₂]
      rw [Iso.inv_hom_id_assoc]
    have htwist_pull :
        t₁ ▷ (Z₂ ⊗ X.obj) ≫ A₁ ◁ ((c.β Z₂).inv ≫ (β_ A₂ X.obj).inv ≫ t₂ ▷ X.obj) ≫
          (α_ A₁ A₂ X.obj).inv =
        A₁ ◁ ((c.β Z₂).inv ≫ (β_ A₂ X.obj).inv) ≫ (α_ A₁ A₂ X.obj).inv ≫
          (t₁ ⊗ₘ t₂) ▷ X.obj := by
      calc
        _ = 𝟙 _ ⊗≫ (t₁ ▷ (Z₂ ⊗ X.obj) ≫ A₁ ◁ ((c.β Z₂).inv ≫ (β_ A₂ X.obj).inv)) ⊗≫
              A₁ ◁ t₂ ▷ X.obj ⊗≫ 𝟙 _ := by monoidal
        _ = 𝟙 _ ⊗≫ A₁ ◁ ((c.β Z₂).inv ≫ (β_ A₂ X.obj).inv) ⊗≫
              (t₁ ▷ A₂ ≫ A₁ ◁ t₂) ▷ X.obj ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
        _ = _ := by rw [← tensorHom_def]; monoidal
    have hcore :
        ((actionHalfBraiding Z₂ X).β Z₁).inv ≫ (β_ A₁ (Z₂ ⊗ X.obj)).inv ≫
          A₁ ◁ ((c.β Z₂).inv ≫ (β_ A₂ X.obj).inv) ≫ (α_ A₁ A₂ X.obj).inv =
        (Z₁ ◁ (c.β Z₂).inv ≫ (α_ Z₁ X.obj A₂).inv ≫ (c.β Z₁).inv ▷ A₂ ≫
          (α_ X.obj A₁ A₂).hom) ≫
          (β_ (A₁ ⊗ A₂) X.obj).inv ≫ ((β_ A₂ A₁).inv ≫ (β_ A₁ A₂).inv) ▷ X.obj := by
      have h1 : ((actionHalfBraiding Z₂ X).β Z₁).inv ≫ (c.β Z₂).inv ▷ A₁ =
          (α_ Z₁ Z₂ X.obj).inv ≫ (β_ Z₂ Z₁).inv ▷ X.obj ≫ (c.β (Z₂ ⊗ Z₁)).inv ≫
            X.obj ◁ δ σ.functor Z₂ Z₁ ≫ (α_ X.obj A₂ A₁).inv := by
        simp only [actionHalfBraiding_β_inv, c.monoidal_inv Z₂ Z₁, assoc,
          ← whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ, whiskerLeft_id, id_comp]
        dsimp only [A₁, A₂, c]
        rw [Iso.hom_inv_id, comp_id]
      have h2 : (α_ Z₁ Z₂ X.obj).inv ≫ (β_ Z₂ Z₁).inv ▷ X.obj ≫ (c.β (Z₂ ⊗ Z₁)).inv ≫
            X.obj ◁ δ σ.functor Z₂ Z₁ =
          Z₁ ◁ (c.β Z₂).inv ≫ (α_ Z₁ X.obj A₂).inv ≫ (c.β Z₁).inv ▷ A₂ ≫
            (α_ X.obj A₁ A₂).hom ≫ X.obj ◁ (β_ A₂ A₁).inv := by
        rw [c.naturality_inv_assoc, ← whiskerLeft_comp, hbr_inv, whiskerLeft_comp,
          c.monoidal_inv Z₁ Z₂]
        simp only [assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ,
          whiskerLeft_id, id_comp]
        rfl
      have h3 : (α_ X.obj A₂ A₁).inv ≫ (β_ A₁ (X.obj ⊗ A₂)).inv ≫ A₁ ◁ (β_ A₂ X.obj).inv ≫
            (α_ A₁ A₂ X.obj).inv =
          X.obj ◁ (β_ A₁ A₂).inv ≫ (β_ (A₁ ⊗ A₂) X.obj).inv := by
        rw [braiding_tensor_right_inv A₁ X.obj A₂, braiding_tensor_left_inv A₁ A₂ X.obj]
        simp only [assoc, Iso.inv_hom_id_assoc]
      calc
        _ = ((actionHalfBraiding Z₂ X).β Z₁).inv ≫
              ((β_ A₁ (Z₂ ⊗ X.obj)).inv ≫ A₁ ◁ (c.β Z₂).inv) ≫
              A₁ ◁ (β_ A₂ X.obj).inv ≫ (α_ A₁ A₂ X.obj).inv := by
          simp only [whiskerLeft_comp, assoc]
        _ = (((actionHalfBraiding Z₂ X).β Z₁).inv ≫ (c.β Z₂).inv ▷ A₁) ≫
              (β_ A₁ (X.obj ⊗ A₂)).inv ≫ A₁ ◁ (β_ A₂ X.obj).inv ≫ (α_ A₁ A₂ X.obj).inv := by
          rw [← braiding_inv_naturality_left]; simp only [assoc]; rfl
        _ = (Z₁ ◁ (c.β Z₂).inv ≫ (α_ Z₁ X.obj A₂).inv ≫ (c.β Z₁).inv ▷ A₂ ≫
              (α_ X.obj A₁ A₂).hom) ≫
              X.obj ◁ ((β_ A₂ A₁).inv ≫ (β_ A₁ A₂).inv) ≫ (β_ (A₁ ⊗ A₂) X.obj).inv := by
          rw [h1, reassoc_of% h2]
          simp only [assoc, h3, whiskerLeft_comp]
        _ = _ := by rw [braiding_inv_naturality_right]
    rw [hLHS, reassoc_of% htwist_pull, reassoc_of% hcore]
    simp only [assoc]

/-- The twisted Drinfeld center `TwistedCenter B σ` represents `σ` via α-induction. -/
theorem representsBraidedAutoequiv_twistedCenter :
    RepresentsBraidedAutoequiv B (TwistedCenter B σ) σ :=
  ⟨twistedAlphaIso σ, isMonoidal_twistedAlphaIso σ⟩

end AlphaRepresentation

end TwistedCenter

end CategoryTheory
