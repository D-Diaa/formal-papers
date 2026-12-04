module

public import PaperLib.CategoryTheory.ModularTensorExtension.ModuleFunctorAbelian
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Character
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Nondegenerate
public import TauCeti.CategoryTheory.Semisimple.DualBasis
public import TauCeti.CategoryTheory.Semisimple.Finite
public import TauCeti.CategoryTheory.Semisimple.Rigid
import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive

/-!
# Pivotal Mates and Dimension Completeness

Provides pivotal evaluation/coevaluation helpers, scalar left/right/global dimensions, bilinear
module-action linearity lemmas, and the pivotal averaging mates `pivAvgMate` and `rigidAvgMate`
together with their dual-basis completeness identity and action-module transport lemmas.
-/

public section

noncomputable section

namespace CategoryTheory

open PaperLib.CategoryTheory
open Category Limits MonoidalCategory MonoidalLeftAction Module TauCeti HasRightDual

universe v₁ v₂ u₁ u₂

section PivotalMatesBasic

variable {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [RigidCategory B]
  [PivotalCategory B]

/-- Pivotal coevaluation `𝟙_ B ⟶ rightDual X ⊗ X` from `pivotalExactPairing X`. -/
abbrev pivCoev (X : B) : 𝟙_ B ⟶ rightDual X ⊗ X :=
  @ExactPairing.coevaluation B _ _ (rightDual X) X (pivotalExactPairing X)

/-- Pivotal evaluation `X ⊗ rightDual X ⟶ 𝟙_ B` from `pivotalExactPairing X`. -/
abbrev pivEval (X : B) : X ⊗ rightDual X ⟶ 𝟙_ B :=
  @ExactPairing.evaluation B _ _ (rightDual X) X (pivotalExactPairing X)

theorem pivCoev_pivEval'' (X : B) : X ◁ pivCoev X ⊗≫ pivEval X ▷ X = ⊗𝟙.hom :=
  @ExactPairing.coevaluation_evaluation'' B _ _ (rightDual X) X (pivotalExactPairing X)

theorem pivEval_pivCoev'' (X : B) :
    pivCoev X ▷ rightDual X ⊗≫ rightDual X ◁ pivEval X = ⊗𝟙.hom :=
  @ExactPairing.evaluation_coevaluation'' B _ _ (rightDual X) X (pivotalExactPairing X)

@[simp]
theorem pivCoev_comp_eval (X : B) : pivCoev X ≫ ε_ X (rightDual X) = leftDim X := by
  rw [← leftTrace_id, leftTrace_def, whiskerLeft_id, id_comp]

@[simp]
theorem coev_comp_pivEval (X : B) : η_ X (rightDual X) ≫ pivEval X = rightDim X := by
  rw [← rightTrace_id, rightTrace_def, id_whiskerRight, id_comp]

end PivotalMatesBasic

section PivotalMates

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] [RigidCategory B]

/-- The rigid mate equivalence `(S ⟶ T ⊗ W) ≃ₗ[ℂ] (rightDual T ⟶ W ⊗ rightDual S)`. -/
def rigidAvgMateEquiv (W : B) {S T : B} :
    (S ⟶ T ⊗ W) ≃ₗ[ℂ] (rightDual T ⟶ W ⊗ rightDual S) :=
  ((tensorLeftHomLinearEquiv ℂ S T (rightDual T) W).symm).trans
    (tensorRightHomLinearEquiv ℂ (rightDual T) S (rightDual S) W)

/-- The rigid mate map `(S ⟶ T ⊗ W) → (rightDual T ⟶ W ⊗ rightDual S)`. -/
abbrev rigidAvgMate (W : B) {S T : B} (f : S ⟶ T ⊗ W) : rightDual T ⟶ W ⊗ rightDual S :=
  rigidAvgMateEquiv W f

theorem rigidAvgMate_apply (W : B) {S T : B} (f : S ⟶ T ⊗ W) :
    rigidAvgMate W f = 𝟙 _ ⊗≫ rightDual T ◁ η_ S (rightDual S) ⊗≫
      rightDual T ◁ f ▷ rightDual S ⊗≫ ε_ T (rightDual T) ▷ W ▷ rightDual S ⊗≫ 𝟙 _ := by
  simp only [rigidAvgMate, rigidAvgMateEquiv, LinearEquiv.trans_apply,
    tensorLeftHomLinearEquiv_symm_apply, tensorRightHomLinearEquiv_apply,
    tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  monoidal

theorem rigidAvgMate_snake (W : B) {S T : B} (f : S ⟶ T ⊗ W) :
    rigidAvgMate W f ▷ S ≫ (α_ W (rightDual S) S).hom ≫ W ◁ ε_ S (rightDual S) ≫ (ρ_ W).hom =
      rightDual T ◁ f ≫ (α_ (rightDual T) T W).inv ≫ ε_ T (rightDual T) ▷ W ≫ (λ_ W).hom := by
  have h := (tensorRightHomEquiv (rightDual T) S (rightDual S) W).symm_apply_apply
    ((tensorLeftHomEquiv S T (rightDual T) W).symm f)
  simpa only [rigidAvgMate, rigidAvgMateEquiv, LinearEquiv.trans_apply,
    tensorLeftHomLinearEquiv_symm_apply, tensorRightHomLinearEquiv_apply,
    tensorRightHomEquiv, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk, assoc] using h

variable [PivotalCategory B]

/-- The pivotal mate `(T ⊗ W ⟶ S) →ₗ[ℂ] (W ⊗ rightDual S ⟶ rightDual T)`. -/
def pivAvgMate (W : B) {S T : B} : (T ⊗ W ⟶ S) →ₗ[ℂ] (W ⊗ rightDual S ⟶ rightDual T) where
  toFun g := 𝟙 _ ⊗≫ pivCoev T ▷ W ▷ rightDual S ⊗≫ rightDual T ◁ g ▷ rightDual S ⊗≫
    rightDual T ◁ pivEval S ⊗≫ 𝟙 _
  map_add' g₁ g₂ := by simp [monoidalComp]
  map_smul' c g := by simp [monoidalComp]

theorem pivAvgMate_apply (W : B) {S T : B} (g : T ⊗ W ⟶ S) :
    pivAvgMate W g = 𝟙 _ ⊗≫ pivCoev T ▷ W ▷ rightDual S ⊗≫ rightDual T ◁ g ▷ rightDual S ⊗≫
      rightDual T ◁ pivEval S ⊗≫ 𝟙 _ := by rfl

theorem whiskerRight_comp_pivAvgMate {W W' S T : B} (h : W ⟶ W') (g : T ⊗ W' ⟶ S) :
    h ▷ rightDual S ≫ pivAvgMate W' g = pivAvgMate W (T ◁ h ≫ g) := by
  rw [pivAvgMate_apply, pivAvgMate_apply]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ B ◁ h ≫ pivCoev T ▷ W') ▷ rightDual S ⊗≫ rightDual T ◁ g ▷ rightDual S ⊗≫
          rightDual T ◁ pivEval S ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

theorem whiskerLeft_pivAvgMate_comp_pivEval (W : B) {S T : B} (g : T ⊗ W ⟶ S) :
    T ◁ pivAvgMate W g ≫ pivEval T =
      (α_ T W (rightDual S)).inv ≫ g ▷ rightDual S ≫ pivEval S := by
  rw [pivAvgMate_apply]
  calc
    _ = 𝟙 _ ⊗≫ T ◁ pivCoev T ▷ W ▷ rightDual S ⊗≫ (T ⊗ rightDual T) ◁ (g ▷ rightDual S) ⊗≫
          ((T ⊗ rightDual T) ◁ pivEval S ≫ pivEval T ▷ 𝟙_ B) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ T ◁ pivCoev T ▷ W ▷ rightDual S ⊗≫
          ((T ⊗ rightDual T) ◁ (g ▷ rightDual S) ≫ pivEval T ▷ (S ⊗ rightDual S)) ⊗≫
          pivEval S ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (T ◁ pivCoev T ⊗≫ pivEval T ▷ T) ▷ W ▷ rightDual S ⊗≫ g ▷ rightDual S ⊗≫
          pivEval S ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [pivCoev_pivEval'']; monoidal

theorem pivAvgMate_tensor {W₁ W₂ S T R : B} (g : R ⊗ W₁ ⟶ T) (g' : T ⊗ W₂ ⟶ S) :
    pivAvgMate (W₁ ⊗ W₂) ((α_ R W₁ W₂).inv ≫ g ▷ W₂ ≫ g') =
      (α_ W₁ W₂ (rightDual S)).hom ≫ W₁ ◁ pivAvgMate W₂ g' ≫ pivAvgMate W₁ g := by
  symm
  rw [pivAvgMate_apply W₁ g]
  have h1 : (R ⊗ W₁) ◁ pivAvgMate W₂ g' ≫ g ▷ rightDual T =
      g ▷ (W₂ ⊗ rightDual S) ≫ T ◁ pivAvgMate W₂ g' := by rw [whisker_exchange]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ B ◁ (W₁ ◁ pivAvgMate W₂ g') ≫ pivCoev R ▷ (W₁ ⊗ rightDual T)) ⊗≫
          rightDual R ◁ g ▷ rightDual T ⊗≫ rightDual R ◁ pivEval T ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ pivCoev R ▷ W₁ ▷ W₂ ▷ rightDual S ⊗≫
          rightDual R ◁ ((R ⊗ W₁) ◁ pivAvgMate W₂ g' ≫ g ▷ rightDual T) ⊗≫
          rightDual R ◁ pivEval T ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ pivCoev R ▷ W₁ ▷ W₂ ▷ rightDual S ⊗≫ rightDual R ◁ g ▷ W₂ ▷ rightDual S ⊗≫
          rightDual R ◁ (T ◁ pivAvgMate W₂ g' ≫ pivEval T) ⊗≫ 𝟙 _ := by rw [h1]; monoidal
    _ = _ := by rw [whiskerLeft_pivAvgMate_comp_pivEval, pivAvgMate_apply]; monoidal

@[simp]
theorem pivAvgMate_tensorUnit (S : B) :
    pivAvgMate (𝟙_ B) (ρ_ S).hom = (λ_ (rightDual S)).hom := by
  rw [pivAvgMate_apply]
  calc
    _ = 𝟙 _ ⊗≫ (pivCoev S ▷ rightDual S ⊗≫ rightDual S ◁ pivEval S) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [pivEval_pivCoev'']; monoidal

theorem whiskerLeft_pivCoev_comp_pivAvgMate (W : B) {S T : B} (g : T ⊗ W ⟶ S) :
    (ρ_ W).inv ≫ W ◁ pivCoev S ≫ (α_ W (rightDual S) S).inv ≫ pivAvgMate W g ▷ S =
      (λ_ W).inv ≫ pivCoev T ▷ W ≫ (α_ (rightDual T) T W).hom ≫ rightDual T ◁ g := by
  rw [pivAvgMate_apply]
  have h1 : (T ⊗ W) ◁ pivCoev S ≫ g ▷ (rightDual S ⊗ S) = g ▷ 𝟙_ B ≫ S ◁ pivCoev S := by
    rw [whisker_exchange]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ B ◁ (W ◁ pivCoev S) ≫ pivCoev T ▷ (W ⊗ rightDual S ⊗ S)) ⊗≫
          rightDual T ◁ g ▷ rightDual S ▷ S ⊗≫ rightDual T ◁ pivEval S ▷ S ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ pivCoev T ▷ W ▷ 𝟙_ B ⊗≫
          rightDual T ◁ ((T ⊗ W) ◁ pivCoev S ≫ g ▷ (rightDual S ⊗ S)) ⊗≫
          rightDual T ◁ pivEval S ▷ S ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ pivCoev T ▷ W ⊗≫ rightDual T ◁ g ⊗≫
          rightDual T ◁ (S ◁ pivCoev S ⊗≫ pivEval S ▷ S) ⊗≫ 𝟙 _ := by rw [h1]; monoidal
    _ = _ := by rw [pivCoev_pivEval'']; monoidal

theorem rigidAvgMate_comp_pivAvgMate_trace (W : B) {S T : B} (f : S ⟶ T ⊗ W) (g : T ⊗ W ⟶ S) :
    η_ T (rightDual T) ≫ T ◁ rigidAvgMate W f ≫ T ◁ pivAvgMate W g ≫ pivEval T =
      rightTrace (f ≫ g) := by
  rw [whiskerLeft_pivAvgMate_comp_pivEval, rigidAvgMate_apply, rightTrace_def]
  calc
    _ = 𝟙 _ ⊗≫ (η_ T (rightDual T) ▷ 𝟙_ B ≫ (T ⊗ rightDual T) ◁ η_ S (rightDual S)) ⊗≫
          (T ⊗ rightDual T) ◁ f ▷ rightDual S ⊗≫ T ◁ ε_ T (rightDual T) ▷ W ▷ rightDual S ⊗≫
          g ▷ rightDual S ⊗≫ pivEval S ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ S (rightDual S) ⊗≫
          (η_ T (rightDual T) ▷ (S ⊗ rightDual S) ≫ (T ⊗ rightDual T) ◁ (f ▷ rightDual S)) ⊗≫
          T ◁ ε_ T (rightDual T) ▷ W ▷ rightDual S ⊗≫ g ▷ rightDual S ⊗≫ pivEval S ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ S (rightDual S) ⊗≫ f ▷ rightDual S ⊗≫
          (η_ T (rightDual T) ▷ T ⊗≫ T ◁ ε_ T (rightDual T)) ▷ W ▷ rightDual S ⊗≫
          g ▷ rightDual S ⊗≫ pivEval S ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

end PivotalMates

section PivotalDims

variable {B : Type u₁} [Category.{v₁} B] [Abelian B] [Linear ℂ B]
  [MonoidalCategory B] [RigidCategory B] [PivotalCategory B]
  [Simple (𝟙_ B)] [∀ X Y : B, FiniteDimensional ℂ (X ⟶ Y)]

/-- Scalar right dimension of an object in `B`. -/
def scalarRightDim (X : B) : ℂ := endAlgEquivOfSimple ℂ (𝟙_ B) (End.of (rightDim X))

/-- Scalar left dimension of an object in `B`. -/
def scalarLeftDim (X : B) : ℂ := endAlgEquivOfSimple ℂ (𝟙_ B) (End.of (leftDim X))

@[simp]
theorem scalarRightDim_smul_id (X : B) : scalarRightDim X • 𝟙 (𝟙_ B) = rightDim X := by
  simp [scalarRightDim]

@[simp]
theorem scalarLeftDim_smul_id (X : B) : scalarLeftDim X • 𝟙 (𝟙_ B) = leftDim X := by
  simp [scalarLeftDim]

end PivotalDims

section PivotalCompleteness

variable {B : Type u₁} [Category.{v₁} B] [Abelian B] [Linear ℂ B]
  [IsFiniteSemisimpleCategory B] [MonoidalCategory B] [MonoidalPreadditive B]
  [MonoidalLinear ℂ B] [RigidCategory B] [PivotalCategory B]
  [Simple (𝟙_ B)] [∀ X Y : B, FiniteDimensional ℂ (X ⟶ Y)]

theorem scalarRightDim_ne_zero (X : B) [Simple X] : scalarRightDim X ≠ 0 := by
  intro h
  have h0 : rightDim X = 0 := by rw [← scalarRightDim_smul_id, h, zero_smul]
  exact rightDim_ne_zero_of_simple ℂ X h0

/-- Scalar global dimension of `B`. -/
def scalarGlobalDim [Finite (SimpleClasses B)] : ℂ :=
  let _ := Fintype.ofFinite (SimpleClasses B)
  endAlgEquivOfSimple ℂ (𝟙_ B) (End.of (globalDim B))

theorem scalarGlobalDim_ne_zero [Finite (SimpleClasses B)] : scalarGlobalDim (B := B) ≠ 0 := by
  let _ := Fintype.ofFinite (SimpleClasses B)
  intro h
  have h0 : globalDim B = 0 := by
    have hs := endAlgEquivOfSimple_smul_id (k := ℂ) (End.of (globalDim B))
    rw [show endAlgEquivOfSimple ℂ (𝟙_ B) (End.of (globalDim B)) = 0 from h, zero_smul] at hs
    exact hs.symm
  exact globalDim_ne_zero ℂ B h0

omit [IsFiniteSemisimpleCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] in
theorem scalarGlobalDim_eq_sum [Finite (SimpleClasses B)] :
    let _ := Fintype.ofFinite (SimpleClasses B)
    scalarGlobalDim (B := B) =
      ∑ S : SimpleClasses B, scalarRightDim S.repr * scalarLeftDim S.repr := by
  let _ := Fintype.ofFinite (SimpleClasses B)
  rw [scalarGlobalDim, globalDim_eq_sum_leftDim_comp_rightDim]
  have hsum : End.of (∑ S : SimpleClasses B, leftDim S.repr ≫ rightDim S.repr) =
      ∑ S : SimpleClasses B, End.of (leftDim S.repr ≫ rightDim S.repr) := by
    classical
    refine Finset.induction_on Finset.univ rfl fun a s ha ih ↦ ?_
    simp only [Finset.sum_insert ha, ← ih]
    rfl
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [End.of_comp, map_mul]
  rfl

theorem rigidAvgMate_comp_pivAvgMate_of_simple (W : B) {S T : B} [Simple S] [Simple T]
    (f : S ⟶ T ⊗ W) (g : T ⊗ W ⟶ S) :
    rigidAvgMate W f ≫ pivAvgMate W g =
      ((scalarRightDim S / scalarRightDim T) * homPairing ℂ S (T ⊗ W) f g) • 𝟙 (rightDual T) := by
  have : Simple (rightDual T) := simple_rightDual T
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ (rigidAvgMate W f ≫ pivAvgMate W g)
  have htr := rigidAvgMate_comp_pivAvgMate_trace W f g
  rw [← whiskerLeft_comp_assoc, ← hc, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, whiskerLeft_id, id_comp, coev_comp_pivEval,
    ← homPairing_smul_id (k := ℂ) f g, rightTrace_smul, rightTrace_id] at htr
  have hsc : c * scalarRightDim T = homPairing ℂ S (T ⊗ W) f g * scalarRightDim S := by
    have h1 := congrArg (fun x : 𝟙_ B ⟶ 𝟙_ B ↦ endAlgEquivOfSimple ℂ (𝟙_ B) (End.of x)) htr
    simpa [scalarRightDim, End.of_smul, map_smul, smul_eq_mul] using h1
  have hc_eq : c = (scalarRightDim S / scalarRightDim T) * homPairing ℂ S (T ⊗ W) f g := by
    have hT := scalarRightDim_ne_zero T
    rw [div_mul_eq_mul_div, mul_comm (scalarRightDim S), eq_div_iff hT]
    exact hsc
  rw [← hc, hc_eq]

theorem sum_scalarRightDim_pivAvgMate_comp_rigidAvgMate [Finite (SimpleClasses B)]
    (W : B) (S : SimpleClasses B) :
    let _ := Fintype.ofFinite (SimpleClasses B)
    ∑ T : SimpleClasses B, scalarRightDim T.repr •
      ∑ i, pivAvgMate W ((finBasis ℂ (S.repr ⟶ T.repr ⊗ W)).homDual i) ≫
        rigidAvgMate W (finBasis ℂ (S.repr ⟶ T.repr ⊗ W) i) =
    scalarRightDim S.repr • 𝟙 (W ⊗ rightDual S.repr) := by
  let _ := Fintype.ofFinite (SimpleClasses B)
  let _ : HasFiniteBiproducts B := Abelian.hasFiniteBiproducts
  let eIso (T : SimpleClasses B) : T.dual.repr ≅ rightDual T.repr := SimpleClasses.dualReprIso T
  let leftCompIso (T : SimpleClasses B) :
      (rightDual T.repr ⟶ W ⊗ rightDual S.repr) ≃ₗ[ℂ] (T.dual.repr ⟶ W ⊗ rightDual S.repr) :=
    LinearEquiv.ofLinearMap
      (Linear.leftComp ℂ (W ⊗ rightDual S.repr) (eIso T).hom)
      (Linear.leftComp ℂ (W ⊗ rightDual S.repr) (eIso T).inv)
      (by ext u; simp) (by ext u; simp)
  let cBas (U : SimpleClasses B) :
      Basis (Fin (finrank ℂ (S.repr ⟶ U.dual.repr ⊗ W))) ℂ (U.repr ⟶ W ⊗ rightDual S.repr) :=
    ((finBasis ℂ (S.repr ⟶ U.dual.repr ⊗ W)).map
      ((rigidAvgMateEquiv W).trans (leftCompIso U.dual))).map
      (LinearEquiv.ofLinearMap
        (Linear.leftComp ℂ (W ⊗ rightDual S.repr)
          (eqToHom (congrArg SimpleClasses.repr (SimpleClasses.dual_dual U).symm)))
        (Linear.leftComp ℂ (W ⊗ rightDual S.repr)
          (eqToHom (congrArg SimpleClasses.repr (SimpleClasses.dual_dual U))))
        (by ext u; simp) (by ext u; simp))
  have hcomp :
      ∑ U : SimpleClasses B, ∑ i, (cBas U).homDual i ≫ cBas U i = 𝟙 (W ⊗ rightDual S.repr) :=
    sum_sum_homDual_comp_eq_id (k := ℂ) (W ⊗ rightDual S.repr) cBas
  have hterm (T : SimpleClasses B) :
      ∑ i, (cBas T.dual).homDual i ≫ cBas T.dual i =
      (scalarRightDim T.repr / scalarRightDim S.repr) •
        ∑ i, pivAvgMate W ((finBasis ℂ (S.repr ⟶ T.repr ⊗ W)).homDual i) ≫
          rigidAvgMate W (finBasis ℂ (S.repr ⟶ T.repr ⊗ W) i) := by
    let b := finBasis ℂ (S.repr ⟶ T.repr ⊗ W)
    let iso : T.dual.repr ≅ rightDual T.repr := eIso T
    let b' : Basis (Fin (finrank ℂ (S.repr ⟶ T.repr ⊗ W))) ℂ
        (T.dual.repr ⟶ W ⊗ rightDual S.repr) :=
      b.map ((rigidAvgMateEquiv W).trans (leftCompIso T))
    have hdual (j : Fin (finrank ℂ (S.repr ⟶ T.repr ⊗ W))) :
        b'.homDual j =
          (scalarRightDim T.repr / scalarRightDim S.repr) •
            (pivAvgMate W (b.homDual j) ≫ iso.inv) := by
      symm
      rw [b'.eq_homDual_iff]
      intro i
      dsimp [b', leftCompIso, iso]
      rw [Linear.leftComp_apply, Linear.comp_smul, assoc, ← assoc (rigidAvgMate W (b i)),
        rigidAvgMate_comp_pivAvgMate_of_simple W (b i) (b.homDual j),
        Basis.homPairing_homDual, Basis.repr_self, Finsupp.single_apply]
      by_cases h : i = j
      · subst h
        have hS := scalarRightDim_ne_zero S.repr
        have hT := scalarRightDim_ne_zero T.repr
        simp only [↓reduceIte, mul_one, Linear.smul_comp, Linear.comp_smul, id_comp, smul_smul]
        rw [show scalarRightDim T.repr / scalarRightDim S.repr *
            (scalarRightDim S.repr / scalarRightDim T.repr) = 1 by field_simp [hS, hT],
          one_smul, (eIso T).hom_inv_id]
      · simp [h]
    have hb'_eq :
        ∑ i, b'.homDual i ≫ b' i =
        (scalarRightDim T.repr / scalarRightDim S.repr) •
          ∑ i, pivAvgMate W (b.homDual i) ≫ rigidAvgMate W (b i) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hdual i]
      dsimp [b', leftCompIso, iso]
      rw [Linear.leftComp_apply, Linear.smul_comp, assoc, (eIso T).inv_hom_id_assoc]
    let compBilin : (W ⊗ rightDual S.repr ⟶ T.dual.repr) →ₗ[ℂ]
        (T.dual.repr ⟶ W ⊗ rightDual S.repr) →ₗ[ℂ]
        (W ⊗ rightDual S.repr ⟶ W ⊗ rightDual S.repr) :=
      LinearMap.mk₂ ℂ (fun g f ↦ g ≫ f)
        (fun _ _ _ ↦ Preadditive.add_comp _ _ _ _ _ _)
        (fun _ _ _ ↦ Linear.smul_comp _ _ _ _ _ _)
        (fun _ _ _ ↦ Preadditive.comp_add _ _ _ _ _ _)
        (fun _ _ _ ↦ Linear.comp_smul _ _ _ _ _ _)
    simpa [compBilin, hb'_eq] using Basis.sum_homDual_eq (cBas T.dual) b' compBilin
  have hsum :
      ∑ T : SimpleClasses B, (scalarRightDim T.repr / scalarRightDim S.repr) •
        ∑ i, pivAvgMate W ((finBasis ℂ (S.repr ⟶ T.repr ⊗ W)).homDual i) ≫
          rigidAvgMate W (finBasis ℂ (S.repr ⟶ T.repr ⊗ W) i) = 𝟙 (W ⊗ rightDual S.repr) := by
    rw [← hcomp]
    exact Fintype.sum_equiv (Equiv.ofBijective SimpleClasses.dual
      SimpleClasses.dual_involutive.bijective) _ _ fun T ↦ (hterm T).symm
  have hmul := congrArg (scalarRightDim S.repr • ·) hsum
  rw [Finset.smul_sum] at hmul
  rw [← hmul]
  exact Finset.sum_congr rfl fun T _ ↦ by
    rw [smul_smul, mul_div_cancel₀ _ (scalarRightDim_ne_zero S.repr)]

end PivotalCompleteness

section UnitDualCounit

variable {B : Type u₁} [Category.{v₁} B] [HasZeroMorphisms B] [MonoidalCategory B]
  [RigidCategory B] [PivotalCategory B] [Simple (𝟙_ B)]

/-- Canonical counit morphism `(rightDual (classOf (𝟙_ B)).repr) ⟶ 𝟙_ B`. -/
def unitDualCounit : rightDual (SimpleClasses.classOf (𝟙_ B)).repr ⟶ 𝟙_ B :=
  let S₀ : SimpleClasses B := SimpleClasses.classOf (𝟙_ B)
  let e₀ : S₀.repr ≅ 𝟙_ B := SimpleClasses.classOfReprIso (𝟙_ B)
  (λ_ (rightDual S₀.repr)).inv ≫ e₀.inv ▷ rightDual S₀.repr ≫ pivEval S₀.repr

theorem pivCoev_unitDualCounit :
    let S₀ : SimpleClasses B := SimpleClasses.classOf (𝟙_ B)
    let e₀ : S₀.repr ≅ 𝟙_ B := SimpleClasses.classOfReprIso (𝟙_ B)
    pivCoev S₀.repr ≫ unitDualCounit (B := B) ▷ S₀.repr ≫ (λ_ S₀.repr).hom ≫ e₀.hom = 𝟙 (𝟙_ B) := by
  dsimp only [unitDualCounit]
  let S₀ : SimpleClasses B := SimpleClasses.classOf (𝟙_ B)
  let e₀ : S₀.repr ≅ 𝟙_ B := SimpleClasses.classOfReprIso (𝟙_ B)
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ B ◁ pivCoev S₀.repr ≫ e₀.inv ▷ (rightDual S₀.repr ⊗ S₀.repr)) ⊗≫
          pivEval S₀.repr ▷ S₀.repr ⊗≫ e₀.hom ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ e₀.inv ⊗≫ (S₀.repr ◁ pivCoev S₀.repr ⊗≫ pivEval S₀.repr ▷ S₀.repr) ⊗≫
          e₀.hom ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = e₀.inv ≫ e₀.hom := by rw [pivCoev_pivEval'']; monoidal
    _ = 𝟙 (𝟙_ B) := e₀.inv_hom_id

theorem pivAvgMate_unitDualCounit [Preadditive B] [Linear ℂ B] [MonoidalPreadditive B]
    [MonoidalLinear ℂ B] (S : B) :
    let S₀ : SimpleClasses B := SimpleClasses.classOf (𝟙_ B)
    let e₀ : S₀.repr ≅ 𝟙_ B := SimpleClasses.classOfReprIso (𝟙_ B)
    pivAvgMate S (e₀.hom ▷ S ≫ (λ_ S).hom) ≫ unitDualCounit (B := B) = pivEval S := by
  dsimp only
  let S₀ : SimpleClasses B := SimpleClasses.classOf (𝟙_ B)
  let e₀ : S₀.repr ≅ 𝟙_ B := SimpleClasses.classOfReprIso (𝟙_ B)
  rw [pivAvgMate_apply]
  let φ : S₀.repr ⊗ (S ⊗ rightDual S) ⟶ 𝟙_ B :=
    e₀.hom ▷ (S ⊗ rightDual S) ≫ (λ_ (S ⊗ rightDual S)).hom ≫ pivEval S
  have h1 : rightDual S₀.repr ◁ φ ≫ unitDualCounit (B := B) ▷ 𝟙_ B =
      unitDualCounit (B := B) ▷ (S₀.repr ⊗ (S ⊗ rightDual S)) ≫ 𝟙_ B ◁ φ := by
    rw [whisker_exchange]
  calc
    _ = 𝟙 _ ⊗≫ pivCoev S₀.repr ▷ (S ⊗ rightDual S) ⊗≫
          (rightDual S₀.repr ◁ φ ≫ unitDualCounit (B := B) ▷ 𝟙_ B) ⊗≫ 𝟙 _ := by
      dsimp only [φ]; monoidal
    _ = 𝟙 _ ⊗≫ (pivCoev S₀.repr ≫ unitDualCounit (B := B) ▷ S₀.repr ≫ (λ_ S₀.repr).hom ≫
          e₀.hom) ▷ (S ⊗ rightDual S) ⊗≫ pivEval S ⊗≫ 𝟙 _ := by
      rw [h1]; dsimp only [φ]; monoidal
    _ = pivEval S := by rw [pivCoev_unitDualCounit]; monoidal

end UnitDualCounit

section BilinearActionLemmas

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]

theorem actionHomLeft_add {M : Type*} [Category* M] [Preadditive M] [Linear ℂ M]
    [MonoidalLeftAction B M] (hb : IsBilinearLeftAction ℂ B M)
    {X Y : B} (f g : X ⟶ Y) (m : M) : (f + g) ⊵ₗ m = f ⊵ₗ m + g ⊵ₗ m :=
  let _ := (hb.2 m).1; (actionRight B m).map_add

theorem actionHomLeft_smul {M : Type*} [Category* M] [Preadditive M] [Linear ℂ M]
    [MonoidalLeftAction B M] (hb : IsBilinearLeftAction ℂ B M)
    {X Y : B} (c : ℂ) (f : X ⟶ Y) (m : M) : (c • f) ⊵ₗ m = c • (f ⊵ₗ m) :=
  let _ := (hb.2 m).2; (actionRight B m).map_smul c f

theorem actionHomLeft_sum {M : Type*} [Category* M] [Preadditive M] [Linear ℂ M]
    [MonoidalLeftAction B M] (hb : IsBilinearLeftAction ℂ B M)
    {ι : Type*} (s : Finset ι) {X Y : B} (f : ι → (X ⟶ Y)) (m : M) :
    (∑ i ∈ s, f i) ⊵ₗ m = ∑ i ∈ s, f i ⊵ₗ m :=
  let _ := (hb.2 m).1; (actionRight B m).map_sum f s

theorem actionHomRight_add {M : Type*} [Category* M] [Preadditive M] [Linear ℂ M]
    [MonoidalLeftAction B M] (hb : IsBilinearLeftAction ℂ B M)
    (X : B) {m₁ m₂ : M} (f g : m₁ ⟶ m₂) : X ⊴ₗ (f + g) = X ⊴ₗ f + X ⊴ₗ g :=
  let _ := (hb.1 X).1; (actionLeft M X).map_add

theorem actionHomRight_smul {M : Type*} [Category* M] [Preadditive M] [Linear ℂ M]
    [MonoidalLeftAction B M] (hb : IsBilinearLeftAction ℂ B M)
    (X : B) {m₁ m₂ : M} (c : ℂ) (f : m₁ ⟶ m₂) : X ⊴ₗ (c • f) = c • (X ⊴ₗ f) :=
  let _ := (hb.1 X).2; (actionLeft M X).map_smul c f

theorem actionHomRight_sum {M : Type*} [Category* M] [Preadditive M] [Linear ℂ M]
    [MonoidalLeftAction B M] (hb : IsBilinearLeftAction ℂ B M)
    {ι : Type*} (s : Finset ι) (X : B) {m₁ m₂ : M} (f : ι → (m₁ ⟶ m₂)) :
    X ⊴ₗ (∑ i ∈ s, f i) = ∑ i ∈ s, X ⊴ₗ f i :=
  let _ := (hb.1 X).1; (actionLeft M X).map_sum f s

theorem actionHomRight_zero {M : Type*} [Category* M] [Preadditive M] [Linear ℂ M]
    [MonoidalLeftAction B M] (hb : IsBilinearLeftAction ℂ B M)
    (X : B) {m₁ m₂ : M} : X ⊴ₗ (0 : m₁ ⟶ m₂) = 0 :=
  let _ := (hb.1 X).1; (actionLeft M X).map_zero m₁ m₂

end BilinearActionLemmas

section ActionMateTransport

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B]
  [RigidCategory B] [PivotalCategory B]
variable {M₂ : Type u₂} [Category.{v₂} M₂] [MonoidalLeftAction B M₂]

/-- Action-module transport of `whiskerLeft_pivCoev_comp_pivAvgMate`. -/
theorem action_pivCoev_pivAvgMate (W : B) {S T : B} (g : T ⊗ W ⟶ S) (x : M₂) :
    (W ⊴ₗ ((λₗ x).inv ≫ (pivCoev S ⊵ₗ x) ≫ (αₗ (rightDual S) S x).hom)) ≫
      (αₗ W (rightDual S) (S ⊙ₗ x)).inv ≫ (pivAvgMate W g ⊵ₗ (S ⊙ₗ x)) =
    (λₗ (W ⊙ₗ x)).inv ≫ (pivCoev T ⊵ₗ (W ⊙ₗ x)) ≫ (αₗ (rightDual T) T (W ⊙ₗ x)).hom ≫
      (rightDual T ⊴ₗ (αₗ T W x).inv) ≫ (rightDual T ⊴ₗ (g ⊵ₗ x)) := by
  have hL : ((λ_ W).inv ⊵ₗ x) = (λₗ[B] (W ⊙ₗ x)).inv ≫ (αₗ (𝟙_ B) W x).inv := by
    rw [← cancel_mono (αₗ (𝟙_ B) W x).hom, assoc, Iso.inv_hom_id, comp_id,
      ← cancel_epi ((λ_ W).hom ⊵ₗ x), ← comp_actionHomLeft_assoc, Iso.hom_inv_id,
      id_actionHomLeft, id_comp, leftUnitor_actionHom, assoc, Iso.hom_inv_id, comp_id]
  have hR : ((ρ_ W).inv ⊵ₗ x) = (W ⊴ₗ (λₗ[B] x).inv) ≫ (αₗ W (𝟙_ B) x).inv := by
    rw [← cancel_mono (αₗ W (𝟙_ B) x).hom, assoc, Iso.inv_hom_id, comp_id,
      ← cancel_mono (W ⊴ₗ (λₗ[B] x).hom), assoc, ← actionHomRight_comp, Iso.inv_hom_id,
      actionHomRight_id, ← rightUnitor_actionHom, ← comp_actionHomLeft,
      Iso.inv_hom_id, id_actionHomLeft]
  have hP1 : ∀ {Z : M₂} (h : (W ⊗ rightDual S) ⊙ₗ (S ⊙ₗ x) ⟶ Z),
      (αₗ W (rightDual S ⊗ S) x).inv ≫ ((α_ W (rightDual S) S).inv ⊵ₗ x) ≫
      (αₗ (W ⊗ rightDual S) S x).hom ≫ h =
      (W ⊴ₗ (αₗ (rightDual S) S x).hom) ≫ (αₗ W (rightDual S) (S ⊙ₗ x)).inv ≫ h := by
    intro Z h
    have hp : (αₗ W (rightDual S ⊗ S) x).inv ≫ ((α_ W (rightDual S) S).inv ⊵ₗ x) ≫
        (αₗ (W ⊗ rightDual S) S x).hom =
        (W ⊴ₗ (αₗ (rightDual S) S x).hom) ≫ (αₗ W (rightDual S) (S ⊙ₗ x)).inv := by
      rw [← cancel_epi (αₗ W (rightDual S ⊗ S) x).hom, Iso.hom_inv_id_assoc,
        ← cancel_epi ((α_ W (rightDual S) S).hom ⊵ₗ x), ← comp_actionHomLeft_assoc, Iso.hom_inv_id,
        id_actionHomLeft, id_comp, associator_actionHom_assoc, Iso.hom_inv_id, comp_id]
    simpa only [assoc] using congrArg (· ≫ h) hp
  have hP2 : ∀ {Z : M₂} (h : rightDual T ⊙ₗ ((T ⊗ W) ⊙ₗ x) ⟶ Z),
      (αₗ (rightDual T ⊗ T) W x).inv ≫ ((α_ (rightDual T) T W).hom ⊵ₗ x) ≫
      (αₗ (rightDual T) (T ⊗ W) x).hom ≫ h =
      (αₗ (rightDual T) T (W ⊙ₗ x)).hom ≫ (rightDual T ⊴ₗ (αₗ T W x).inv) ≫ h := by
    intro Z h
    have hp : (αₗ (rightDual T ⊗ T) W x).inv ≫ ((α_ (rightDual T) T W).hom ⊵ₗ x) ≫
        (αₗ (rightDual T) (T ⊗ W) x).hom =
        (αₗ (rightDual T) T (W ⊙ₗ x)).hom ≫ (rightDual T ⊴ₗ (αₗ T W x).inv) := by
      rw [← cancel_epi (αₗ (rightDual T ⊗ T) W x).hom, Iso.hom_inv_id_assoc,
        ← cancel_mono (rightDual T ⊴ₗ (αₗ T W x).hom), assoc, assoc, assoc, ← actionHomRight_comp,
        Iso.inv_hom_id, actionHomRight_id, comp_id, associator_actionHom]
    simpa only [assoc] using congrArg (· ≫ h) hp
  have hkey := congrArg (fun u ↦ (u ⊵ₗ x) ≫ (αₗ (rightDual T) S x).hom)
    (whiskerLeft_pivCoev_comp_pivAvgMate W g)
  simp only [comp_actionHomLeft, assoc] at hkey
  rw [hR, hL, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft,
    whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft] at hkey
  simp only [assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, comp_id, hP1, hP2] at hkey
  simpa only [actionHomRight_comp, assoc] using hkey

/-- Action-module transport of `rigidAvgMate_snake`. -/
theorem action_rigidAvgMate_snake (W : B) {S T : B} (g : T ⊗ W ⟶ S) (f : S ⟶ T ⊗ W) (x : M₂) :
    (αₗ W (rightDual S) (S ⊙ₗ x)).inv ≫ (pivAvgMate W g ⊵ₗ (S ⊙ₗ x)) ≫
      (rightDual T ⊴ₗ (f ⊵ₗ x)) ≫ (rightDual T ⊴ₗ (αₗ T W x).hom) ≫
      (αₗ (rightDual T) T (W ⊙ₗ x)).inv ≫ (ε_ T (rightDual T) ⊵ₗ (W ⊙ₗ x)) ≫
      (λₗ (W ⊙ₗ x)).hom =
    (αₗ W (rightDual S) (S ⊙ₗ x)).inv ≫ ((pivAvgMate W g ≫ rigidAvgMate W f) ⊵ₗ (S ⊙ₗ x)) ≫
      (αₗ W (rightDual S) (S ⊙ₗ x)).hom ≫
      (W ⊴ₗ ((αₗ (rightDual S) S x).inv ≫ (ε_ S (rightDual S) ⊵ₗ x) ≫ (λₗ x).hom)) := by
  have hP1 : ∀ {Z : M₂} (h : (rightDual T ⊗ T) ⊙ₗ (W ⊙ₗ x) ⟶ Z),
      (αₗ (rightDual T) (T ⊗ W) x).inv ≫ ((α_ (rightDual T) T W).inv ⊵ₗ x) ≫
      (αₗ (rightDual T ⊗ T) W x).hom ≫ h =
      (rightDual T ⊴ₗ (αₗ T W x).hom) ≫ (αₗ (rightDual T) T (W ⊙ₗ x)).inv ≫ h := by
    intro Z h
    have hp : (αₗ (rightDual T) (T ⊗ W) x).inv ≫ ((α_ (rightDual T) T W).inv ⊵ₗ x) ≫
        (αₗ (rightDual T ⊗ T) W x).hom =
        (rightDual T ⊴ₗ (αₗ T W x).hom) ≫ (αₗ (rightDual T) T (W ⊙ₗ x)).inv := by
      rw [← cancel_epi (αₗ (rightDual T) (T ⊗ W) x).hom, Iso.hom_inv_id_assoc,
        ← cancel_epi ((α_ (rightDual T) T W).hom ⊵ₗ x), ← comp_actionHomLeft_assoc, Iso.hom_inv_id,
        id_actionHomLeft, id_comp, associator_actionHom_assoc, Iso.hom_inv_id, comp_id]
    simpa only [assoc] using congrArg (· ≫ h) hp
  have hP2 : ∀ {Z : M₂} (h : W ⊙ₗ ((rightDual S ⊗ S) ⊙ₗ x) ⟶ Z),
      (αₗ (W ⊗ rightDual S) S x).inv ≫ ((α_ W (rightDual S) S).hom ⊵ₗ x) ≫
      (αₗ W (rightDual S ⊗ S) x).hom ≫ h =
      (αₗ W (rightDual S) (S ⊙ₗ x)).hom ≫ (W ⊴ₗ (αₗ (rightDual S) S x).inv) ≫ h := by
    intro Z h
    have hp : (αₗ (W ⊗ rightDual S) S x).inv ≫ ((α_ W (rightDual S) S).hom ⊵ₗ x) ≫
        (αₗ W (rightDual S ⊗ S) x).hom =
        (αₗ W (rightDual S) (S ⊙ₗ x)).hom ≫ (W ⊴ₗ (αₗ (rightDual S) S x).inv) := by
      rw [← cancel_epi (αₗ (W ⊗ rightDual S) S x).hom, Iso.hom_inv_id_assoc,
        ← cancel_mono (W ⊴ₗ (αₗ (rightDual S) S x).hom), assoc, assoc, assoc, ← actionHomRight_comp,
        Iso.inv_hom_id, actionHomRight_id, comp_id, associator_actionHom]
    simpa only [assoc] using congrArg (· ≫ h) hp
  have hkey := congrArg
    (fun u ↦ (αₗ W (rightDual S) (S ⊙ₗ x)).inv ≫ (pivAvgMate W g ⊵ₗ (S ⊙ₗ x)) ≫
      (αₗ (rightDual T) S x).inv ≫ (u ⊵ₗ x))
    (rigidAvgMate_snake W f).symm
  simp only [comp_actionHomLeft, assoc, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft,
    leftUnitor_actionHom, rightUnitor_actionHom, Iso.inv_hom_id_assoc, hP1, hP2] at hkey
  have hL : ∀ {Z : M₂} (h : (W ⊗ rightDual S) ⊙ₗ (S ⊙ₗ x) ⟶ Z),
      (pivAvgMate W g ⊵ₗ (S ⊙ₗ x)) ≫ (rigidAvgMate W f ⊵ₗ (S ⊙ₗ x)) ≫ h =
      ((pivAvgMate W g ≫ rigidAvgMate W f) ⊵ₗ (S ⊙ₗ x)) ≫ h := by
    intro Z h; rw [comp_actionHomLeft, assoc]
  rw [hL] at hkey
  simpa only [actionHomRight_comp, assoc] using hkey

omit [Preadditive B] [Linear ℂ B] [MonoidalPreadditive B] [MonoidalLinear ℂ B] in
/-- Action-module transport of `pivEval_pivCoev''`. -/
theorem action_pivEval_pivCoev (S : B) (y : M₂) :
    (λₗ (rightDual S ⊙ₗ y)).inv ≫ (pivCoev S ⊵ₗ (rightDual S ⊙ₗ y)) ≫
      (αₗ (rightDual S) S (rightDual S ⊙ₗ y)).hom ≫
      (rightDual S ⊴ₗ ((αₗ S (rightDual S) y).inv ≫ (pivEval S ⊵ₗ y) ≫ (λₗ y).hom)) =
    𝟙 (rightDual S ⊙ₗ y) := by
  have hP1 : ∀ {Z : M₂} (h : rightDual S ⊙ₗ ((S ⊗ rightDual S) ⊙ₗ y) ⟶ Z),
      (αₗ (rightDual S ⊗ S) (rightDual S) y).inv ≫
      ((α_ (rightDual S) S (rightDual S)).hom ⊵ₗ y) ≫
      (αₗ (rightDual S) (S ⊗ rightDual S) y).hom ≫ h =
      (αₗ (rightDual S) S (rightDual S ⊙ₗ y)).hom ≫ (rightDual S ⊴ₗ (αₗ S (rightDual S) y).inv) ≫
        h := by
    intro Z h
    have hp : (αₗ (rightDual S ⊗ S) (rightDual S) y).inv ≫
        ((α_ (rightDual S) S (rightDual S)).hom ⊵ₗ y) ≫
        (αₗ (rightDual S) (S ⊗ rightDual S) y).hom =
        (αₗ (rightDual S) S (rightDual S ⊙ₗ y)).hom ≫
          (rightDual S ⊴ₗ (αₗ S (rightDual S) y).inv) := by
      rw [← cancel_epi (αₗ (rightDual S ⊗ S) (rightDual S) y).hom, Iso.hom_inv_id_assoc,
        ← cancel_mono (rightDual S ⊴ₗ (αₗ S (rightDual S) y).hom), assoc, assoc, assoc,
        ← actionHomRight_comp, Iso.inv_hom_id, actionHomRight_id, comp_id, associator_actionHom]
    simpa only [assoc] using congrArg (· ≫ h) hp
  have hL : ((λ_ (rightDual S)).inv ⊵ₗ y) =
      (λₗ[B] (rightDual S ⊙ₗ y)).inv ≫ (αₗ (𝟙_ B) (rightDual S) y).inv := by
    rw [← cancel_mono (αₗ (𝟙_ B) (rightDual S) y).hom, assoc, Iso.inv_hom_id, comp_id,
      ← cancel_epi ((λ_ (rightDual S)).hom ⊵ₗ y), ← comp_actionHomLeft_assoc, Iso.hom_inv_id,
      id_actionHomLeft, id_comp, leftUnitor_actionHom, assoc, Iso.hom_inv_id, comp_id]
  have hR : ((ρ_ (rightDual S)).hom ⊵ₗ y) =
      (αₗ (rightDual S) (𝟙_ B) y).hom ≫ (rightDual S ⊴ₗ (λₗ[B] y).hom) :=
    rightUnitor_actionHom (rightDual S) y
  have hkey := congrArg
    (fun u ↦ ((λ_ (rightDual S)).inv ≫ u ≫ (ρ_ (rightDual S)).hom) ⊵ₗ y)
    (pivEval_pivCoev'' S)
  have hcomp : (λ_ (rightDual S)).inv ≫ (pivCoev S ▷ rightDual S ⊗≫ rightDual S ◁ pivEval S) ≫
      (ρ_ (rightDual S)).hom =
      (λ_ (rightDual S)).inv ≫ pivCoev S ▷ rightDual S ≫
        (α_ (rightDual S) S (rightDual S)).hom ≫ rightDual S ◁ pivEval S ≫
        (ρ_ (rightDual S)).hom := by monoidal
  have hid : (λ_ (rightDual S)).inv ≫ (⊗𝟙).hom ≫ (ρ_ (rightDual S)).hom = 𝟙 (rightDual S) := by
    monoidal
  rw [hcomp, hid, id_actionHomLeft] at hkey
  simp only [comp_actionHomLeft, assoc, whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft,
    hL, hR, Iso.inv_hom_id_assoc, hP1] at hkey
  simpa only [actionHomRight_comp, assoc] using hkey

end ActionMateTransport

end CategoryTheory
