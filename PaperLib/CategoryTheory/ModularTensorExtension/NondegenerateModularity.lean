module

public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.RCLike.Sum
import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor
import TauCeti.CategoryTheory.Semisimple.Biproduct
import TauCeti.CategoryTheory.Semisimple.Character
import TauCeti.CategoryTheory.Semisimple.Rigid

/-!
# Modularity of Nondegenerate Positive-Dimensional Ribbon Fusion Categories

Shows that any `ℂ`-linear finite semisimple braided spherical ribbon category `C` with simple
tensor unit, finitely many simple isomorphism classes, finite-dimensional Hom spaces, positive
Frobenius--Perron left dimensions (`leftDim X = FPdim(X) • 𝟙`), and trivial Müger center
realizes a canonical modular Verlinde fusion ring `M : ModularFusionRing (Fin (n + 1))` of global
dimension `TauCeti.frobeniusPerronGlobalDim ℂ C`.

## Main declarations

* `CategoryTheory.ModularFusionRing.pullIdx`: reindexes a modular fusion ring along an equivalence
  of label types, with `@[simp]` evaluation lemmas.
* `CategoryTheory.exists_modularFusionRing_of_trivialMugerCenter`: constructs `n : ℕ` and
  `M : ModularFusionRing (Fin (n + 1))` realizing `C` with
  `M.globalDim = TauCeti.frobeniusPerronGlobalDim ℂ C`.
-/

public section

noncomputable section

namespace CategoryTheory

open Category Limits MonoidalCategory BraidedCategory ExactPairing
open scoped Matrix

universe w v u

/-! ### 1. Reindexing Modular Fusion Rings -/

namespace ModularFusionRing

/-- Reindexes a modular fusion ring `M` along an equivalence `e : J ≃ I`. -/
def pullIdx {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : ModularFusionRing I) (e : J ≃ I) : ModularFusionRing J where
  unit := e.symm M.unit
  dual j := e.symm (M.dual (e j))
  fusion a b c := M.fusion (e a) (e b) (e c)
  qdim j := M.qdim (e j)
  twist j := M.twist (e j)
  sMatrix := Matrix.of fun a b ↦ M.sMatrix (e a) (e b)
  dual_unit := by simp [M.dual_unit]
  dual_dual j := by simp [M.dual_dual]
  fusion_comm a b c := M.fusion_comm (e a) (e b) (e c)
  fusion_unit_left a b := by
    simp only [Equiv.apply_symm_apply, M.fusion_unit_left, e.injective.eq_iff]
  fusion_dual a b := by
    simp only [Equiv.apply_symm_apply, M.fusion_dual, Equiv.eq_symm_apply]
  qdim_pos j := M.qdim_pos (e j)
  qdim_unit := by simp [M.qdim_unit]
  qdim_dual j := by simp [M.qdim_dual]
  twist_unit := by simp [M.twist_unit]
  twist_dual j := by simp [M.twist_dual]
  norm_twist j := M.norm_twist (e j)
  sMatrix_symm a b := by simp [M.sMatrix_symm]
  sMatrix_unit_left j := by simp [M.sMatrix_unit_left]
  sMatrix_orthog a b := by
    simp only [Matrix.of_apply]
    rw [Fintype.sum_equiv e _
        (fun k ↦ M.sMatrix (e a) k * star (M.sMatrix (e b) k)) (fun _ ↦ rfl),
      M.sMatrix_orthog, Fintype.sum_equiv e _ (fun m ↦ M.qdim m ^ 2) (fun _ ↦ rfl)]
    simp only [e.injective.eq_iff]
  balancing a b := by
    simp only [Matrix.of_apply]
    rw [M.balancing (e a) (e b)]
    congr 1
    exact (Fintype.sum_equiv e _
      (fun k ↦ (M.fusion (e a) (e b) k : ℂ) * M.twist k * (M.qdim k : ℂ))
      (fun _ ↦ rfl)).symm
  verlinde a b c := by
    simp only [Matrix.of_apply]
    rw [M.verlinde (e a) (e b) (e c),
      Fintype.sum_equiv e _ (fun m ↦ M.qdim m ^ 2) (fun _ ↦ rfl)]
    congr 1
    exact (Fintype.sum_equiv e _
      (fun x ↦
        M.sMatrix (e a) x * M.sMatrix (e b) x * star (M.sMatrix (e c) x) / (M.qdim x : ℂ))
      (fun _ ↦ rfl)).symm

/-- Reindexing along `e` preserves the global dimension. -/
@[simp]
theorem pullIdx_globalDim {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : ModularFusionRing I) (e : J ≃ I) : (M.pullIdx e).globalDim = M.globalDim :=
  Fintype.sum_equiv e _ (fun i ↦ M.qdim i ^ 2) (fun _ ↦ rfl)

/-- The canonical equivalence between `M.pullIdx e` and `M`. -/
def pullIdxIsoEq {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : ModularFusionRing I) (e : J ≃ I) : ModularFusionRing.Equiv (M.pullIdx e) M where
  toEquiv := e
  map_unit := Equiv.apply_symm_apply e M.unit
  map_fusion _ _ _ := rfl
  map_qdim _ := rfl
  map_twist _ := rfl
  map_sMatrix _ _ := rfl

end ModularFusionRing

/-! ### 2. Partial Trace, Hopf-Link Characters, and Conjugate-Dual Law -/

section PartialTrace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  [TauCeti.PivotalCategory C]

/-- The left partial trace of an endomorphism `h : X ⊗ Y ⟶ X ⊗ Y` over `X`. -/
private def leftPartialTrace (X Y : C) (h : X ⊗ Y ⟶ X ⊗ Y) : Y ⟶ Y :=
  (λ_ Y).inv ≫ (@coevaluation C _ _ Xᘁ X (TauCeti.pivotalExactPairing X) ▷ Y) ≫
    (α_ Xᘁ X Y).hom ≫ (Xᘁ ◁ h) ≫ (α_ Xᘁ X Y).inv ≫
    (ε_ X Xᘁ ▷ Y) ≫ (λ_ Y).hom

private lemma leftTrace_eq_leftTrace_leftPartialTrace {X Y : C} (h : X ⊗ Y ⟶ X ⊗ Y) :
    TauCeti.leftTrace h = TauCeti.leftTrace (leftPartialTrace X Y h) :=
  TauCeti.leftTrace_tensorObj h

private lemma leftPartialTrace_conj_whiskerLeft {X Y Z : C} (f : Y ⟶ Z) (g : X ⊗ Z ⟶ X ⊗ Z)
    (k : Z ⟶ Y) :
    leftPartialTrace X Y ((X ◁ f) ≫ g ≫ (X ◁ k)) = f ≫ leftPartialTrace X Z g ≫ k := by
  unfold leftPartialTrace
  simp only [MonoidalCategory.whiskerLeft_comp, assoc]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]
  congr 1; congr 1; congr 1; congr 1; congr 1
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

private lemma leftPartialTrace_whiskerRight_conj {X Y Z : C} (h : X ⊗ Y ⟶ X ⊗ Y) :
    leftPartialTrace X (Y ⊗ Z) ((α_ X Y Z).inv ≫ (h ▷ Z) ≫ (α_ X Y Z).hom) =
      leftPartialTrace X Y h ▷ Z := by
  simp only [leftPartialTrace, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, assoc]
  monoidal

end PartialTrace

private lemma doubleBraiding_tensor_left {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (A B Y : C) :
    (α_ A B Y).inv ≫ (β_ (A ⊗ B) Y).hom ≫ (β_ Y (A ⊗ B)).hom ≫ (α_ A B Y).hom =
      (A ◁ (β_ B Y).hom) ≫ (α_ A Y B).inv ≫ (((β_ A Y).hom ≫ (β_ Y A).hom) ▷ B) ≫
        (α_ A Y B).hom ≫ (A ◁ (β_ Y B).hom) := by
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, comp_id,
    comp_whiskerRight_assoc]

private lemma end_of_sum {C : Type u} [Category.{v} C] [Preadditive C] {α : Type*} {X : C}
    (s : Finset α) (g : α → (X ⟶ X)) :
    End.of (∑ a ∈ s, g a) = ∑ a ∈ s, End.of (g a) := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

private lemma hopfLink_biprod_left {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
    [RigidCategory C] [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C] (A₁ A₂ Y : C) :
    hopfLink (A₁ ⊞ A₂) Y = hopfLink A₁ Y + hopfLink A₂ Y := by
  let e : (A₁ ⊞ A₂) ⊗ Y ≅ (A₁ ⊗ Y) ⊞ (A₂ ⊗ Y) :=
    { hom := biprod.lift (biprod.fst ▷ Y) (biprod.snd ▷ Y)
      inv := biprod.desc (biprod.inl ▷ Y) (biprod.inr ▷ Y)
      hom_inv_id := by
        simp only [biprod.lift_desc, ← comp_whiskerRight,
          ← MonoidalPreadditive.add_whiskerRight, biprod.total, id_whiskerRight]
      inv_hom_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
          simp [← comp_whiskerRight, MonoidalPreadditive.zero_whiskerRight] }
  have hconj :
      e.inv ≫ ((β_ (A₁ ⊞ A₂) Y).hom ≫ (β_ Y (A₁ ⊞ A₂)).hom) ≫ e.hom =
        biprod.map ((β_ A₁ Y).hom ≫ (β_ Y A₁).hom)
          ((β_ A₂ Y).hom ≫ (β_ Y A₂).hom) := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp only [e, assoc, biprod.inl_desc_assoc, biprod.inr_desc_assoc,
        biprod.lift_fst, biprod.lift_snd,
        braiding_naturality_left_assoc, braiding_naturality_right_assoc,
        ← comp_whiskerRight, biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd,
        id_whiskerRight, MonoidalPreadditive.zero_whiskerRight, comp_id, comp_zero,
        biprod.inl_map_assoc, biprod.inr_map_assoc]
  rw [hopfLink_def, hopfLink_def, hopfLink_def, ← TauCeti.trace_conj e, hconj,
    TauCeti.trace_biprod_map]

private lemma hopfLink_tensor_left_simple {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
    [RigidCategory C] [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C]
    [Simple (𝟙_ C)] [FiniteDimensional ℂ (𝟙_ C ⟶ 𝟙_ C)]
    (A B Y : C) [Simple Y] [FiniteDimensional ℂ (Y ⟶ Y)] :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink (A ⊗ B) Y)) *
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (TauCeti.quantumDim Y)) =
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink A Y)) *
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink B Y)) := by
  let c : ℂ := TauCeti.endAlgEquivOfSimple ℂ Y
    (End.of (leftPartialTrace A Y ((β_ A Y).hom ≫ (β_ Y A).hom)))
  have hc : leftPartialTrace A Y ((β_ A Y).hom ≫ (β_ Y A).hom) = c • 𝟙 Y :=
    (TauCeti.endAlgEquivOfSimple_smul_id (k := ℂ)
      (End.of (leftPartialTrace A Y ((β_ A Y).hom ≫ (β_ Y A).hom)))).symm
  have hAY : hopfLink A Y = c • TauCeti.quantumDim Y := by
    rw [hopfLink_def, TauCeti.trace_eq_leftTrace, leftTrace_eq_leftTrace_leftPartialTrace, hc,
      ← TauCeti.trace_eq_leftTrace, TauCeti.trace_smul, TauCeti.trace_id]
  have hreassoc :
      (A ◁ (β_ B Y).hom) ≫ (α_ A Y B).inv ≫ (((β_ A Y).hom ≫ (β_ Y A).hom) ▷ B) ≫
          (α_ A Y B).hom ≫ (A ◁ (β_ Y B).hom) =
        (A ◁ (β_ B Y).hom) ≫
          ((α_ A Y B).inv ≫ (((β_ A Y).hom ≫ (β_ Y A).hom) ▷ B) ≫ (α_ A Y B).hom) ≫
          (A ◁ (β_ Y B).hom) := by
    simp only [assoc]
  have hABY : hopfLink (A ⊗ B) Y = c • hopfLink B Y := by
    rw [hopfLink_def, ← TauCeti.trace_conj (α_ A B Y), assoc, doubleBraiding_tensor_left,
      hreassoc, TauCeti.trace_eq_leftTrace, leftTrace_eq_leftTrace_leftPartialTrace,
      leftPartialTrace_conj_whiskerLeft, leftPartialTrace_whiskerRight_conj, hc,
      MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, id_whiskerRight,
      id_comp, ← TauCeti.trace_eq_leftTrace, TauCeti.trace_smul, hopfLink_def]
  have hAY_sc : TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink A Y)) =
      c * TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (TauCeti.quantumDim Y)) := by
    rw [hAY, End.of_smul, map_smul, smul_eq_mul]
  have hABY_sc : TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink (A ⊗ B) Y)) =
      c * TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink B Y)) := by
    rw [hABY, End.of_smul, map_smul, smul_eq_mul]
  rw [hAY_sc, hABY_sc]
  ring

/-! ### 3. Determinant on Finite Products and Vafa's Identity -/

section LinearDet

private theorem det_pi_smul {ι : Type*} [Fintype ι] (V : ι → Type*)
    [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)] [∀ a, FiniteDimensional ℂ (V a)]
    (c : ι → ℂ) :
    LinearMap.det
        (LinearMap.pi fun a : ι ↦ (c a • LinearMap.id).comp (LinearMap.proj a) :
          (∀ a, V a) →ₗ[ℂ] (∀ a, V a)) =
      ∏ a : ι, c a ^ Module.finrank ℂ (V a) := by
  classical
  let κ := Σ a : ι, Fin (Module.finrank ℂ (V a))
  let b (a : ι) := Module.finBasis ℂ (V a)
  let e : (∀ a, V a) ≃ₗ[ℂ] (κ → ℂ) :=
    { toFun := fun v p ↦ (b p.1).repr (v p.1) p.2
      map_add' := fun v w ↦ by ext ⟨a, k⟩; simp
      map_smul' := fun r v ↦ by ext ⟨a, k⟩; simp
      invFun := fun w a ↦ (b a).repr.symm (Finsupp.equivFunOnFinite.symm fun k ↦ w ⟨a, k⟩)
      left_inv := fun v ↦ by
        ext a
        apply (b a).repr.injective
        ext k
        simp
      right_inv := fun w ↦ by
        ext ⟨a, k⟩
        simp }
  let L : (∀ a, V a) →ₗ[ℂ] (∀ a, V a) :=
    LinearMap.pi fun a : ι ↦ (c a • LinearMap.id).comp (LinearMap.proj a)
  have hconj :
      (e : (∀ a, V a) →ₗ[ℂ] (κ → ℂ)) ∘ₗ L ∘ₗ
          (e.symm : (κ → ℂ) →ₗ[ℂ] (∀ a, V a)) =
      Matrix.toLin' (Matrix.diagonal fun p : κ ↦ c p.1) := by
    ext w ⟨a, k⟩
    simp [L, e, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  rw [← LinearMap.det_conj L e, hconj, LinearMap.det_toLin', Matrix.det_diagonal,
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  dsimp only
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end LinearDet

section PostCompDet

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]

private def postCompLM (D : C) {X Y : C} (f : X ⟶ Y) : (D ⟶ X) →ₗ[ℂ] (D ⟶ Y) where
  toFun g := g ≫ f
  map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _
  map_smul' _ _ := Linear.smul_comp _ _ _ _ _ _

private def postCompLE (D : C) {X Y : C} (e : X ≅ Y) : (D ⟶ X) ≃ₗ[ℂ] (D ⟶ Y) :=
  LinearEquiv.ofLinearMap (postCompLM D e.hom) (postCompLM D e.inv)
    (by ext g; simp [postCompLM])
    (by ext g; simp [postCompLM])

private lemma postCompLM_comp (D : C) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    postCompLM D (f ≫ g) = (postCompLM D g).comp (postCompLM D f) := by
  ext h; simp [postCompLM]

private lemma postCompLM_smul (D : C) {X Y : C} (r : ℂ) (f : X ⟶ Y) :
    postCompLM D (r • f) = r • postCompLM D f := by
  ext h; simp [postCompLM]

private lemma det_postComp_comp (D : C) {X : C} (f g : X ⟶ X) :
    LinearMap.det (postCompLM D (f ≫ g)) =
      LinearMap.det (postCompLM D f) * LinearMap.det (postCompLM D g) := by
  rw [postCompLM_comp, LinearMap.det_comp, mul_comm]

private lemma det_postComp_conj (D : C) {X Y : C} (e : X ≅ Y) (f : Y ⟶ Y) :
    LinearMap.det (postCompLM D (e.hom ≫ f ≫ e.inv)) = LinearMap.det (postCompLM D f) := by
  let e' : (D ⟶ Y) ≃ₗ[ℂ] (D ⟶ X) := postCompLE D e.symm
  have h : postCompLM D (e.hom ≫ f ≫ e.inv) =
      (e' : (D ⟶ Y) →ₗ[ℂ] (D ⟶ X)) ∘ₗ postCompLM D f ∘ₗ
        (e'.symm : (D ⟶ X) →ₗ[ℂ] (D ⟶ Y)) := by
    ext g; simp [e', postCompLM, postCompLE]
  rw [h, LinearMap.det_conj (postCompLM D f) e']

end PostCompDet

/-! ### 4. Constructing the Modular Fusion Ring on `TauCeti.SimpleClasses C` -/

section FusionHelpers

private lemma dual_classOf_unit {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear ℂ C] [RigidCategory C] [Simple (𝟙_ C)] :
    (TauCeti.SimpleClasses.classOf (𝟙_ C)).dual = TauCeti.SimpleClasses.classOf (𝟙_ C) := by
  classical
  have h1 := TauCeti.fusionCoeff_classOf_unit ℂ (TauCeti.SimpleClasses.classOf (𝟙_ C))
    (TauCeti.SimpleClasses.classOf (𝟙_ C))
  have h2 : TauCeti.fusionCoeff ℂ (TauCeti.SimpleClasses.classOf (𝟙_ C))
      (TauCeti.SimpleClasses.classOf (𝟙_ C)) (TauCeti.SimpleClasses.classOf (𝟙_ C)) = 1 := by
    have hm := congrFun (congrFun (TauCeti.fusionMatrix_classOf_unit ℂ (C := C))
      (TauCeti.SimpleClasses.classOf (𝟙_ C))) (TauCeti.SimpleClasses.classOf (𝟙_ C))
    simpa only [TauCeti.fusionMatrix_apply, Matrix.one_apply_eq] using hm
  rw [h2] at h1
  split_ifs at h1 with h
  exact h.symm

private lemma fusionCoeff_comm {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [TauCeti.IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [MonoidalCategory C] [BraidedCategory C] (S T U : TauCeti.SimpleClasses C) :
    TauCeti.fusionCoeff ℂ S T U = TauCeti.fusionCoeff ℂ T S U := by
  rw [TauCeti.fusionCoeff_eq_simpleMultiplicities, TauCeti.fusionCoeff_eq_simpleMultiplicities]
  exact congrFun
    (congrArg DFunLike.coe (TauCeti.simpleMultiplicities_eq_of_iso (β_ S.repr T.repr))) U

private lemma fusionCoeff_unit_left {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [MonoidalCategory C] [Simple (𝟙_ C)]
    [DecidableEq (TauCeti.SimpleClasses C)] (S T : TauCeti.SimpleClasses C) :
    TauCeti.fusionCoeff ℂ (TauCeti.SimpleClasses.classOf (𝟙_ C)) S T =
      if S = T then 1 else 0 := by
  have hm := congrFun (congrFun (TauCeti.fusionMatrix_classOf_unit ℂ (C := C)) S) T
  simpa only [TauCeti.fusionMatrix_apply, Matrix.one_apply] using hm

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [TauCeti.IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [EssentiallySmall.{w} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [Simple (𝟙_ C)]

omit [MonoidalLinear ℂ C] in
private lemma fpDim_repr_pos [Finite (TauCeti.SimpleClasses C)] (S : TauCeti.SimpleClasses C) :
    0 < TauCeti.frobeniusPerronDim.{w} ℂ S.repr :=
  TauCeti.frobeniusPerronDim_pos_of_simple ℂ S.repr

private lemma fpDim_dual [Finite (TauCeti.SimpleClasses C)] (S : TauCeti.SimpleClasses C) :
    TauCeti.frobeniusPerronDim.{w} ℂ S.dual.repr = TauCeti.frobeniusPerronDim.{w} ℂ S.repr := by
  rw [TauCeti.frobeniusPerronDim_eq_of_iso ℂ (TauCeti.SimpleClasses.dualReprIso S),
    TauCeti.frobeniusPerronDim_rightDual]

omit [MonoidalLinear ℂ C] in
private lemma fpDim_unit [Finite (TauCeti.SimpleClasses C)] :
    TauCeti.frobeniusPerronDim.{w} ℂ (TauCeti.SimpleClasses.classOf (𝟙_ C)).repr = 1 := by
  rw [TauCeti.frobeniusPerronDim_eq_of_iso ℂ (TauCeti.SimpleClasses.classOfReprIso (𝟙_ C)),
    TauCeti.frobeniusPerronDim_tensorUnit]

omit [MonoidalLinear ℂ C] in
private lemma sum_fusionCoeff_mul_fpDim [Fintype (TauCeti.SimpleClasses C)]
    (A B : TauCeti.SimpleClasses C) :
    ∑ E : TauCeti.SimpleClasses C,
        (TauCeti.fusionCoeff ℂ A B E : ℝ) * TauCeti.frobeniusPerronDim.{w} ℂ E.repr =
      TauCeti.frobeniusPerronDim.{w} ℂ A.repr * TauCeti.frobeniusPerronDim.{w} ℂ B.repr := by
  rw [← TauCeti.frobeniusPerronDim_tensorObj, TauCeti.frobeniusPerronDim_eq_sum]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  rw [TauCeti.fusionCoeff_eq_simpleMultiplicities]

private lemma sum_fusionCoeff_left_mul_fpDim [Fintype (TauCeti.SimpleClasses C)]
    (A E : TauCeti.SimpleClasses C) :
    ∑ B : TauCeti.SimpleClasses C,
        (TauCeti.fusionCoeff ℂ A B E : ℝ) * TauCeti.frobeniusPerronDim.{w} ℂ B.repr =
      TauCeti.frobeniusPerronDim.{w} ℂ A.repr * TauCeti.frobeniusPerronDim.{w} ℂ E.repr := by
  calc ∑ B : TauCeti.SimpleClasses C,
          (TauCeti.fusionCoeff ℂ A B E : ℝ) * TauCeti.frobeniusPerronDim.{w} ℂ B.repr
      = ∑ B : TauCeti.SimpleClasses C,
          (TauCeti.fusionCoeff ℂ A.dual E B : ℝ) *
            TauCeti.frobeniusPerronDim.{w} ℂ B.repr := by
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        rw [TauCeti.fusionCoeff_dual_left]
    _ = TauCeti.frobeniusPerronDim.{w} ℂ A.dual.repr *
          TauCeti.frobeniusPerronDim.{w} ℂ E.repr :=
        sum_fusionCoeff_mul_fpDim A.dual E
    _ = TauCeti.frobeniusPerronDim.{w} ℂ A.repr * TauCeti.frobeniusPerronDim.{w} ℂ E.repr := by
        rw [fpDim_dual]

private lemma sum_fusionCoeff_right_mul_fpDim [BraidedCategory C]
    [Fintype (TauCeti.SimpleClasses C)] (B E : TauCeti.SimpleClasses C) :
    ∑ A : TauCeti.SimpleClasses C,
        (TauCeti.fusionCoeff ℂ A B E : ℝ) * TauCeti.frobeniusPerronDim.{w} ℂ A.repr =
      TauCeti.frobeniusPerronDim.{w} ℂ B.repr * TauCeti.frobeniusPerronDim.{w} ℂ E.repr := by
  calc ∑ A : TauCeti.SimpleClasses C,
          (TauCeti.fusionCoeff ℂ A B E : ℝ) * TauCeti.frobeniusPerronDim.{w} ℂ A.repr
      = ∑ A : TauCeti.SimpleClasses C,
          (TauCeti.fusionCoeff ℂ B A E : ℝ) * TauCeti.frobeniusPerronDim.{w} ℂ A.repr := by
        refine Finset.sum_congr rfl fun A _ ↦ by rw [fusionCoeff_comm]
    _ = TauCeti.frobeniusPerronDim.{w} ℂ B.repr * TauCeti.frobeniusPerronDim.{w} ℂ E.repr :=
        sum_fusionCoeff_left_mul_fpDim B E

end FusionHelpers

section TwistHomHelpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [TauCeti.BalancedCategory C]

/-- Ribbon twist morphism typed as `X ⟶ X` (avoiding `(𝟭 C).obj X` wrappers). -/
private def twistHom (X : C) : X ⟶ X :=
  TauCeti.BalancedCategory.twist.hom.app X

private lemma twistHom_naturality {X Y : C} (f : X ⟶ Y) : f ≫ twistHom Y = twistHom X ≫ f :=
  TauCeti.BalancedCategory.twist.hom.naturality f

private lemma twistHom_tensor (X Y : C) :
    twistHom (X ⊗ Y) = (twistHom X ⊗ₘ twistHom Y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom :=
  TauCeti.BalancedCategory.twist_tensor X Y

private lemma twistHom_unit : twistHom (𝟙_ C) = 𝟙 (𝟙_ C) :=
  TauCeti.BalancedCategory.twist_hom_app_unit

private lemma twistHom_rightDual [RigidCategory C] [TauCeti.RibbonCategory C] (X : C) :
    twistHom Xᘁ = (twistHom X)ᘁ :=
  TauCeti.RibbonCategory.twist_rightDual X

end TwistHomHelpers

private lemma rightAdjointMate_smul {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    {X Y : C} (r : ℂ) (f : X ⟶ Y) : (r • f)ᘁ = r • fᘁ := by
  simp only [rightAdjointMate, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul, Linear.smul_comp]

private lemma finrank_triple_hom {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
    [TauCeti.IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)]
    [MonoidalCategory C] [MonoidalPreadditive C]
    [Fintype (TauCeti.SimpleClasses C)] (D A B E₀ : TauCeti.SimpleClasses C) :
    Module.finrank ℂ (D.repr ⟶ (A.repr ⊗ B.repr) ⊗ E₀.repr) =
      ∑ E : TauCeti.SimpleClasses C,
        TauCeti.fusionCoeff ℂ A B E * TauCeti.fusionCoeff ℂ E E₀ D := by
  classical
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨ι, hι, f, hf, hbf, ⟨eAB⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples (A.repr ⊗ B.repr)
  let _ := hι; let _ := hf; let _ := hbf
  let g : ι → C := fun a ↦ f a ⊗ E₀.repr
  let e1 : (A.repr ⊗ B.repr) ⊗ E₀.repr ≅ ⨁ g :=
    whiskerRightIso eAB E₀.repr ≪≫ (tensorRight E₀.repr).mapBiproduct f
  let ePi : (D.repr ⟶ ⨁ g) ≃ₗ[ℂ] (∀ a : ι, D.repr ⟶ g a) :=
    { toFun := fun h a ↦ h ≫ biproduct.π g a
      map_add' := fun _ _ ↦ by ext a; simp
      map_smul' := fun _ _ ↦ by ext a; simp
      invFun := fun v ↦ biproduct.lift v
      left_inv := fun _ ↦ by apply biproduct.hom_ext; intro a; simp
      right_inv := fun _ ↦ by ext a; simp }
  rw [((postCompLE D.repr e1).trans ePi).finrank_eq, Module.finrank_pi_fintype]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
    (t := (Finset.univ : Finset (TauCeti.SimpleClasses C)))
    (g := fun a ↦ TauCeti.SimpleClasses.classOf (f a)) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  have hfiber : ∀ a ∈ Finset.univ.filter (fun a ↦ TauCeti.SimpleClasses.classOf (f a) = E),
      Module.finrank ℂ (D.repr ⟶ g a) = TauCeti.fusionCoeff ℂ E E₀ D := by
    intro a ha
    have hcl : TauCeti.SimpleClasses.classOf (f a) = E := (Finset.mem_filter.mp ha).2
    have hfa : E.repr ≅ f a := by
      simpa only [hcl] using TauCeti.SimpleClasses.classOfReprIso (f a)
    rw [TauCeti.fusionCoeff_eq_finrank_hom]
    exact (Linear.homCongr ℂ (Iso.refl D.repr) (whiskerRightIso hfa E₀.repr)).finrank_eq.symm
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hcard : (Finset.univ.filter (fun a ↦ TauCeti.SimpleClasses.classOf (f a) = E)).card =
      TauCeti.fusionCoeff ℂ A B E := by
    rw [TauCeti.fusionCoeff_eq_simpleMultiplicities,
      TauCeti.simpleMultiplicities_apply_eq_card f eAB E, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [hcard]

section TwistScalars

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [MonoidalCategory C] [BraidedCategory C]
  [TauCeti.BalancedCategory C]

/-- Scalar value of the ribbon twist on a simple class representative. -/
private def twistScalar (S : TauCeti.SimpleClasses C) : ℂ :=
  TauCeti.endAlgEquivOfSimple ℂ S.repr (End.of (twistHom S.repr))

private lemma twistHom_repr (S : TauCeti.SimpleClasses C) :
    twistHom S.repr = twistScalar S • 𝟙 S.repr :=
  (TauCeti.endAlgEquivOfSimple_smul_id (k := ℂ) (End.of (twistHom S.repr))).symm

private lemma twistHom_of_simple (X : C) [Simple X] :
    twistHom X = twistScalar (TauCeti.SimpleClasses.classOf X) • 𝟙 X := by
  let e : (TauCeti.SimpleClasses.classOf X).repr ≅ X := TauCeti.SimpleClasses.classOfReprIso X
  have hnat := twistHom_naturality e.hom
  rw [twistHom_repr, Linear.smul_comp, id_comp] at hnat
  have h2 := congrArg (e.inv ≫ ·) hnat
  simpa only [Linear.comp_smul, Iso.inv_hom_id_assoc, Iso.inv_hom_id] using h2

private lemma twistScalar_ne_zero (S : TauCeti.SimpleClasses C) : twistScalar S ≠ 0 := by
  intro h0
  have h1 : twistHom S.repr ≫ TauCeti.BalancedCategory.twist.inv.app S.repr = 𝟙 S.repr :=
    TauCeti.BalancedCategory.twist.hom_inv_id_app S.repr
  rw [twistHom_repr, h0, zero_smul, zero_comp] at h1
  exact Simple.not_isZero S.repr ((IsZero.iff_id_eq_zero _).mpr h1.symm)

private lemma twistScalar_unit [Simple (𝟙_ C)] :
    twistScalar (TauCeti.SimpleClasses.classOf (𝟙_ C)) = 1 := by
  have h := twistHom_of_simple (𝟙_ C)
  rw [twistHom_unit] at h
  have h2 : TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (𝟙 (𝟙_ C))) =
      twistScalar (TauCeti.SimpleClasses.classOf (𝟙_ C)) :=
    (TauCeti.endAlgEquivOfSimple_apply_eq_iff (k := ℂ) (End.of (𝟙 (𝟙_ C))) _).mpr h
  rw [show End.of (𝟙 (𝟙_ C)) = 1 from rfl, map_one] at h2
  exact h2.symm

private lemma twistScalar_dual [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [RigidCategory C] [TauCeti.RibbonCategory C] (S : TauCeti.SimpleClasses C) :
    twistScalar S.dual = twistScalar S := by
  have hd : twistHom S.reprᘁ = twistScalar S • 𝟙 S.reprᘁ := by
    rw [twistHom_rightDual, twistHom_repr, rightAdjointMate_smul, rightAdjointMate_id]
  have hs := twistHom_of_simple S.reprᘁ
  rw [hd] at hs
  have hcl : TauCeti.SimpleClasses.classOf S.reprᘁ = S.dual := by
    rw [← TauCeti.SimpleClasses.dual_classOf, TauCeti.SimpleClasses.classOf_repr]
  rw [hcl] at hs
  have h2 : TauCeti.endAlgEquivOfSimple ℂ S.reprᘁ
      (End.of (twistScalar S • 𝟙 S.reprᘁ)) = twistScalar S.dual :=
    (TauCeti.endAlgEquivOfSimple_apply_eq_iff (k := ℂ) _ _).mpr hs
  rw [End.of_smul, map_smul, show End.of (𝟙 S.reprᘁ) = 1 from rfl, map_one, smul_eq_mul,
    mul_one] at h2
  exact h2.symm

/-! #### 4a. Vafa's Theorem: `‖twistScalar S‖ = 1` -/

private lemma det_postComp_twist_whiskerRight [TauCeti.IsFiniteSemisimpleCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Fintype (TauCeti.SimpleClasses C)]
    (D A B E₀ : TauCeti.SimpleClasses C) :
    LinearMap.det (postCompLM D.repr (twistHom (A.repr ⊗ B.repr) ▷ E₀.repr)) =
      ∏ E : TauCeti.SimpleClasses C,
        twistScalar E ^ (TauCeti.fusionCoeff ℂ A B E * TauCeti.fusionCoeff ℂ E E₀ D) := by
  classical
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨ι, hι, f, hf, hbf, ⟨eAB⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples (A.repr ⊗ B.repr)
  let _ := hι; let _ := hf; let _ := hbf
  let g : ι → C := fun a ↦ f a ⊗ E₀.repr
  let e1 : (A.repr ⊗ B.repr) ⊗ E₀.repr ≅ ⨁ g :=
    whiskerRightIso eAB E₀.repr ≪≫ (tensorRight E₀.repr).mapBiproduct f
  let ePi : (D.repr ⟶ ⨁ g) ≃ₗ[ℂ] (∀ a : ι, D.repr ⟶ g a) :=
    { toFun := fun h a ↦ h ≫ biproduct.π g a
      map_add' := fun h₁ h₂ ↦ by ext a; simp
      map_smul' := fun r h ↦ by ext a; simp
      invFun := fun v ↦ biproduct.lift v
      left_inv := fun h ↦ by apply biproduct.hom_ext; intro a; simp
      right_inv := fun v ↦ by ext a; simp }
  let eTot : (D.repr ⟶ (A.repr ⊗ B.repr) ⊗ E₀.repr) ≃ₗ[ℂ]
      (∀ a : ι, D.repr ⟶ g a) :=
    (postCompLE D.repr e1).trans ePi
  let c : ι → ℂ := fun a ↦ twistScalar (TauCeti.SimpleClasses.classOf (f a))
  have hconj :
      (eTot : _ →ₗ[ℂ] _) ∘ₗ
          postCompLM D.repr (twistHom (A.repr ⊗ B.repr) ▷ E₀.repr) ∘ₗ
          (eTot.symm : (∀ a : ι, D.repr ⟶ g a) →ₗ[ℂ] _) =
        LinearMap.pi fun a : ι ↦ (c a • LinearMap.id).comp (LinearMap.proj a) := by
    apply LinearMap.ext
    intro v
    funext a
    change (((biproduct.lift v ≫ e1.inv) ≫
        (twistHom (A.repr ⊗ B.repr) ▷ E₀.repr)) ≫ e1.hom) ≫
        biproduct.π g a = c a • v a
    have hπ : e1.hom ≫ biproduct.π g a = (eAB.hom ≫ biproduct.π f a) ▷ E₀.repr := by
      simp only [e1, Iso.trans_hom, whiskerRightIso_hom, Functor.mapBiproduct_hom, assoc,
        comp_whiskerRight]
      congr 1
      exact biproduct.lift_π (fun j ↦ biproduct.π f j ▷ E₀.repr) a
    have hnat := twistHom_naturality (eAB.hom ≫ biproduct.π f a)
    have htw : (twistHom (A.repr ⊗ B.repr) ▷ E₀.repr) ≫
        e1.hom ≫ biproduct.π g a = c a • (e1.hom ≫ biproduct.π g a) := by
      rw [hπ, ← comp_whiskerRight, ← hnat, twistHom_of_simple (f a), Linear.comp_smul,
        comp_id, MonoidalLinear.smul_whiskerRight]
    simp only [assoc]
    rw [htw, Linear.comp_smul, Linear.comp_smul, Iso.inv_hom_id_assoc, biproduct.lift_π]
  rw [← LinearMap.det_conj _ eTot, hconj, det_pi_smul]
  rw [← Finset.prod_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
    (t := (Finset.univ : Finset (TauCeti.SimpleClasses C)))
    (g := fun a ↦ TauCeti.SimpleClasses.classOf (f a)) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun E _ ↦ ?_
  have hfiber : ∀ a ∈ Finset.univ.filter (fun a ↦ TauCeti.SimpleClasses.classOf (f a) = E),
      c a ^ Module.finrank ℂ (D.repr ⟶ g a) =
        twistScalar E ^ TauCeti.fusionCoeff ℂ E E₀ D := by
    intro a ha
    have hcl : TauCeti.SimpleClasses.classOf (f a) = E := (Finset.mem_filter.mp ha).2
    have hfa : E.repr ≅ f a := by
      simpa only [hcl] using TauCeti.SimpleClasses.classOfReprIso (f a)
    have hdim : Module.finrank ℂ (D.repr ⟶ g a) = TauCeti.fusionCoeff ℂ E E₀ D := by
      rw [TauCeti.fusionCoeff_eq_finrank_hom]
      exact (Linear.homCongr ℂ (Iso.refl D.repr) (whiskerRightIso hfa E₀.repr)).finrank_eq.symm
    simp only [c, hcl, hdim]
  rw [Finset.prod_congr rfl hfiber, Finset.prod_const, ← pow_mul, mul_comm]
  have hcard : (Finset.univ.filter (fun a ↦ TauCeti.SimpleClasses.classOf (f a) = E)).card =
      TauCeti.fusionCoeff ℂ A B E := by
    rw [TauCeti.fusionCoeff_eq_simpleMultiplicities,
      TauCeti.simpleMultiplicities_apply_eq_card f eAB E, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [hcard]

private lemma doubleBraiding_eq_smul_twist [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (X Y : TauCeti.SimpleClasses C) :
    (β_ X.repr Y.repr).hom ≫ (β_ Y.repr X.repr).hom =
      ((twistScalar X)⁻¹ * (twistScalar Y)⁻¹) • twistHom (X.repr ⊗ Y.repr) := by
  have ht := twistHom_tensor X.repr Y.repr
  simp only [twistHom_repr, tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.smul_comp, smul_smul,
    id_whiskerRight, whiskerLeft_id, id_comp] at ht
  have h2 := congrArg (((twistScalar X)⁻¹ * (twistScalar Y)⁻¹) • ·) ht
  rw [smul_smul] at h2
  have hmul :
      (twistScalar X)⁻¹ * (twistScalar Y)⁻¹ * (twistScalar Y * twistScalar X) = 1 := by
    field_simp [twistScalar_ne_zero X, twistScalar_ne_zero Y]
  rw [hmul, one_smul] at h2
  exact h2.symm

private lemma vafa_det_identity [TauCeti.IsFiniteSemisimpleCategory C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Fintype (TauCeti.SimpleClasses C)]
    (A B E₀ D : TauCeti.SimpleClasses C) :
    let N := Module.finrank ℂ (D.repr ⟶ (A.repr ⊗ B.repr) ⊗ E₀.repr)
    (twistScalar A * twistScalar B * twistScalar E₀ * twistScalar D) ^ N =
      (∏ E : TauCeti.SimpleClasses C,
          twistScalar E ^ (TauCeti.fusionCoeff ℂ A B E * TauCeti.fusionCoeff ℂ E E₀ D)) *
      (∏ F : TauCeti.SimpleClasses C,
          twistScalar F ^ (TauCeti.fusionCoeff ℂ A E₀ F * TauCeti.fusionCoeff ℂ F B D)) *
      (∏ K : TauCeti.SimpleClasses C,
          twistScalar K ^ (TauCeti.fusionCoeff ℂ B E₀ K * TauCeti.fusionCoeff ℂ K A D)) := by
  intro N
  let e1 : (A.repr ⊗ B.repr) ⊗ E₀.repr ≅ (A.repr ⊗ E₀.repr) ⊗ B.repr :=
    (α_ A.repr B.repr E₀.repr) ≪≫ whiskerLeftIso A.repr (β_ B.repr E₀.repr) ≪≫
      (α_ A.repr E₀.repr B.repr).symm
  let e2 : (A.repr ⊗ B.repr) ⊗ E₀.repr ≅ (B.repr ⊗ E₀.repr) ⊗ A.repr :=
    (α_ A.repr B.repr E₀.repr) ≪≫ (β_ A.repr (B.repr ⊗ E₀.repr))
  have hbr :
      (β_ (A.repr ⊗ B.repr) E₀.repr).hom ≫ (β_ E₀.repr (A.repr ⊗ B.repr)).hom =
        (e1.hom ≫ (((β_ A.repr E₀.repr).hom ≫
            (β_ E₀.repr A.repr).hom) ▷ B.repr) ≫ e1.inv) ≫
        (e2.hom ≫ (((β_ B.repr E₀.repr).hom ≫
            (β_ E₀.repr B.repr).hom) ▷ A.repr) ≫ e2.inv) := by
    have h1 := doubleBraiding_tensor_left A.repr B.repr E₀.repr
    have h2 := congrArg
      (fun f ↦ (α_ A.repr B.repr E₀.repr).hom ≫ f ≫ (α_ A.repr B.repr E₀.repr).inv) h1
    simp only [assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, comp_id] at h2
    rw [h2]
    simp only [e1, e2, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      whiskerLeftIso_hom, whiskerLeftIso_inv, assoc, Iso.inv_hom_id_assoc]
    rw [braiding_naturality_right_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id_assoc,
      ← braiding_naturality_right_assoc, Iso.hom_inv_id_assoc]
  have htw :
      twistHom ((A.repr ⊗ B.repr) ⊗ E₀.repr) =
        twistScalar E₀ •
          ((twistHom (A.repr ⊗ B.repr) ▷ E₀.repr) ≫
          (e1.hom ≫ (((twistScalar A)⁻¹ * (twistScalar E₀)⁻¹) •
            (twistHom (A.repr ⊗ E₀.repr) ▷ B.repr)) ≫ e1.inv) ≫
          (e2.hom ≫ (((twistScalar B)⁻¹ * (twistScalar E₀)⁻¹) •
            (twistHom (B.repr ⊗ E₀.repr) ▷ A.repr)) ≫ e2.inv)) := by
    rw [twistHom_tensor (A.repr ⊗ B.repr) E₀.repr, hbr,
      twistHom_repr E₀, tensorHom_def, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
      Linear.comp_smul, comp_id, Linear.smul_comp, doubleBraiding_eq_smul_twist A E₀,
      doubleBraiding_eq_smul_twist B E₀, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.smul_whiskerRight]
  have hLHS :
      LinearMap.det (postCompLM D.repr (twistHom ((A.repr ⊗ B.repr) ⊗ E₀.repr))) =
        twistScalar D ^ N := by
    have hmap :
        postCompLM D.repr (twistHom ((A.repr ⊗ B.repr) ⊗ E₀.repr)) =
          twistScalar D • LinearMap.id := by
      ext g
      have hnat := twistHom_naturality g
      change g ≫ twistHom ((A.repr ⊗ B.repr) ⊗ E₀.repr) = twistScalar D • g
      rw [hnat, twistHom_repr D, Linear.smul_comp, id_comp]
    rw [hmap, LinearMap.det_smul, LinearMap.det_id, mul_one]
  have hN1 : Module.finrank ℂ (D.repr ⟶ (A.repr ⊗ E₀.repr) ⊗ B.repr) = N :=
    (postCompLE D.repr e1).finrank_eq.symm
  have hN2 : Module.finrank ℂ (D.repr ⟶ (B.repr ⊗ E₀.repr) ⊗ A.repr) = N :=
    (postCompLE D.repr e2).finrank_eq.symm
  have hdet := congrArg (fun f ↦ LinearMap.det (postCompLM D.repr f)) htw
  rw [hLHS, postCompLM_smul, LinearMap.det_smul, det_postComp_comp, det_postComp_comp,
    det_postComp_conj D.repr e1, det_postComp_conj D.repr e2, postCompLM_smul, postCompLM_smul,
    LinearMap.det_smul, LinearMap.det_smul, hN1, hN2,
    det_postComp_twist_whiskerRight D A B E₀,
    det_postComp_twist_whiskerRight D A E₀ B,
    det_postComp_twist_whiskerRight D B E₀ A] at hdet
  have hneA := twistScalar_ne_zero A
  have hneB := twistScalar_ne_zero B
  have hneE := twistScalar_ne_zero E₀
  have hmul :
      (twistScalar A * twistScalar B * twistScalar E₀) ^ N *
        (twistScalar E₀ ^ N * (((twistScalar A)⁻¹ * (twistScalar E₀)⁻¹) ^ N *
          ((twistScalar B)⁻¹ * (twistScalar E₀)⁻¹) ^ N)) = 1 := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]
    have h1 : twistScalar A * twistScalar B * twistScalar E₀ *
        (twistScalar E₀ * ((twistScalar A)⁻¹ * (twistScalar E₀)⁻¹ *
          ((twistScalar B)⁻¹ * (twistScalar E₀)⁻¹))) = 1 := by
      field_simp [hneA, hneB, hneE]
    rw [h1, one_pow]
  calc (twistScalar A * twistScalar B * twistScalar E₀ * twistScalar D) ^ N
      = (twistScalar A * twistScalar B * twistScalar E₀) ^ N * twistScalar D ^ N := by
        rw [mul_pow]
    _ = (twistScalar A * twistScalar B * twistScalar E₀) ^ N *
          (twistScalar E₀ ^ N * (((twistScalar A)⁻¹ * (twistScalar E₀)⁻¹) ^ N *
            ((twistScalar B)⁻¹ * (twistScalar E₀)⁻¹) ^ N)) *
          ((∏ E, twistScalar E ^
              (TauCeti.fusionCoeff ℂ A B E * TauCeti.fusionCoeff ℂ E E₀ D)) *
           (∏ F, twistScalar F ^
              (TauCeti.fusionCoeff ℂ A E₀ F * TauCeti.fusionCoeff ℂ F B D)) *
           (∏ K, twistScalar K ^
              (TauCeti.fusionCoeff ℂ B E₀ K * TauCeti.fusionCoeff ℂ K A D))) := by
        rw [hdet]; ring
    _ = _ := by rw [hmul, one_mul]

end TwistScalars

section ModularConstruction

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C]
  [TauCeti.IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] [EssentiallySmall.{w} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [BraidedCategory C] [RigidCategory C] [Simple (𝟙_ C)]

private lemma norm_twistScalar_eq_one [Finite (TauCeti.SimpleClasses C)]
    [TauCeti.BalancedCategory C] (A : TauCeti.SimpleClasses C) : ‖twistScalar A‖ = 1 := by
  let _ : Fintype (TauCeti.SimpleClasses C) := Fintype.ofFinite (TauCeti.SimpleClasses C)
  let d : TauCeti.SimpleClasses C → ℝ := fun S ↦ TauCeti.frobeniusPerronDim.{w} ℂ S.repr
  let x : TauCeti.SimpleClasses C → ℝ := fun S ↦ Real.log ‖twistScalar S‖
  let K : ℝ := ∑ S : TauCeti.SimpleClasses C, d S ^ 2
  let M : ℝ := ∑ S : TauCeti.SimpleClasses C, d S ^ 2 * x S
  have hnorm_pos (S : TauCeti.SimpleClasses C) : 0 < ‖twistScalar S‖ :=
    norm_pos_iff.mpr (twistScalar_ne_zero S)
  have hprod_pos (f : TauCeti.SimpleClasses C → ℕ) :
      0 < ∏ S : TauCeti.SimpleClasses C, ‖twistScalar S‖ ^ f S :=
    Finset.prod_pos fun S _ ↦ pow_pos (hnorm_pos S) _
  have hlog (B E₀ D : TauCeti.SimpleClasses C) :
      (∑ E, (TauCeti.fusionCoeff ℂ A B E : ℝ) * (TauCeti.fusionCoeff ℂ E E₀ D : ℝ)) *
          (x A + x B + x E₀ + x D) =
        (∑ E, (TauCeti.fusionCoeff ℂ A B E : ℝ) *
          (TauCeti.fusionCoeff ℂ E E₀ D : ℝ) * x E) +
        (∑ F, (TauCeti.fusionCoeff ℂ A E₀ F : ℝ) *
          (TauCeti.fusionCoeff ℂ F B D : ℝ) * x F) +
        (∑ K₀, (TauCeti.fusionCoeff ℂ B E₀ K₀ : ℝ) *
          (TauCeti.fusionCoeff ℂ K₀ A D : ℝ) * x K₀) := by
    have hv := congrArg (fun z : ℂ ↦ Real.log ‖z‖) (vafa_det_identity A B E₀ D)
    simp only [norm_mul, norm_pow, norm_prod] at hv
    have hAB := mul_pos (hnorm_pos A) (hnorm_pos B)
    have hABE := mul_pos hAB (hnorm_pos E₀)
    have hP1 := hprod_pos fun E ↦ TauCeti.fusionCoeff ℂ A B E * TauCeti.fusionCoeff ℂ E E₀ D
    have hP2 := hprod_pos fun F ↦ TauCeti.fusionCoeff ℂ A E₀ F * TauCeti.fusionCoeff ℂ F B D
    have hP3 :=
      hprod_pos fun K₀ ↦ TauCeti.fusionCoeff ℂ B E₀ K₀ * TauCeti.fusionCoeff ℂ K₀ A D
    rw [Real.log_pow, Real.log_mul hABE.ne' (hnorm_pos D).ne',
      Real.log_mul hAB.ne' (hnorm_pos E₀).ne',
      Real.log_mul (hnorm_pos A).ne' (hnorm_pos B).ne',
      Real.log_mul (mul_pos hP1 hP2).ne' hP3.ne',
      Real.log_mul hP1.ne' hP2.ne',
      Real.log_prod (fun E _ ↦ (pow_pos (hnorm_pos E) _).ne'),
      Real.log_prod (fun F _ ↦ (pow_pos (hnorm_pos F) _).ne'),
      Real.log_prod (fun K₀ _ ↦ (pow_pos (hnorm_pos K₀) _).ne')] at hv
    simp only [Real.log_pow, Nat.cast_mul, finrank_triple_hom D A B E₀, Nat.cast_sum] at hv
    exact hv
  have hsum_d (X Y : TauCeti.SimpleClasses C) :
      ∑ Z, (TauCeti.fusionCoeff ℂ X Y Z : ℝ) * d Z = d X * d Y :=
    sum_fusionCoeff_mul_fpDim X Y
  have hsum_l (X Z : TauCeti.SimpleClasses C) :
      ∑ Y, (TauCeti.fusionCoeff ℂ X Y Z : ℝ) * d Y = d X * d Z :=
    sum_fusionCoeff_left_mul_fpDim X Z
  have hsum_r (Y Z : TauCeti.SimpleClasses C) :
      ∑ X, (TauCeti.fusionCoeff ℂ X Y Z : ℝ) * d X = d Y * d Z :=
    sum_fusionCoeff_right_mul_fpDim Y Z
  have hsum_w :
      ∑ B, ∑ E₀, ∑ D, d B * d E₀ * d D *
          ((∑ E, (TauCeti.fusionCoeff ℂ A B E : ℝ) *
              (TauCeti.fusionCoeff ℂ E E₀ D : ℝ)) *
            (x A + x B + x E₀ + x D)) =
        ∑ B, ∑ E₀, ∑ D, d B * d E₀ * d D *
          ((∑ E, (TauCeti.fusionCoeff ℂ A B E : ℝ) *
              (TauCeti.fusionCoeff ℂ E E₀ D : ℝ) * x E) +
           (∑ F, (TauCeti.fusionCoeff ℂ A E₀ F : ℝ) *
              (TauCeti.fusionCoeff ℂ F B D : ℝ) * x F) +
           (∑ K₀, (TauCeti.fusionCoeff ℂ B E₀ K₀ : ℝ) *
              (TauCeti.fusionCoeff ℂ K₀ A D : ℝ) * x K₀)) :=
    Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun E₀ _ ↦
      Finset.sum_congr rfl fun D _ ↦ congrArg (d B * d E₀ * d D * ·) (hlog B E₀ D)
  -- Helper identity: weighted sum of `N_{X, Y}^Z * N_{Z, W}^U * f(Z)` over `Y, W, U`.
  have hT_mid (X : TauCeti.SimpleClasses C) (f : TauCeti.SimpleClasses C → ℝ) :
      ∑ Y, ∑ W, ∑ U, d Y * d W * d U *
          (∑ Z, (TauCeti.fusionCoeff ℂ X Y Z : ℝ) *
            (TauCeti.fusionCoeff ℂ Z W U : ℝ) * f Z) =
        K * d X * ∑ Z, d Z ^ 2 * f Z := by
    calc ∑ Y, ∑ W, ∑ U, d Y * d W * d U *
            (∑ Z, (TauCeti.fusionCoeff ℂ X Y Z : ℝ) *
              (TauCeti.fusionCoeff ℂ Z W U : ℝ) * f Z)
        = ∑ Y, ∑ W, ∑ Z, d Y * d W * (TauCeti.fusionCoeff ℂ X Y Z : ℝ) * f Z *
            (∑ U, (TauCeti.fusionCoeff ℂ Z W U : ℝ) * d U) := by
          refine Finset.sum_congr rfl fun Y _ ↦ Finset.sum_congr rfl fun W _ ↦ ?_
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun Z _ ↦ Finset.sum_congr rfl fun U _ ↦ by ring
      _ = ∑ Y, ∑ Z, d Y * (TauCeti.fusionCoeff ℂ X Y Z : ℝ) * f Z * d Z *
            (∑ W, d W ^ 2) := by
          refine Finset.sum_congr rfl fun Y _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Z _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun W _ ↦ by rw [hsum_d Z W]; ring
      _ = K * ∑ Z, f Z * d Z * (∑ Y, (TauCeti.fusionCoeff ℂ X Y Z : ℝ) * d Y) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun Z _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun Y _ ↦ by ring
      _ = K * d X * ∑ Z, d Z ^ 2 * f Z := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun Z _ ↦ by rw [hsum_l X Z]; ring
  have hT_left (X : TauCeti.SimpleClasses C) (f : TauCeti.SimpleClasses C → ℝ) :
      ∑ Y, ∑ W, ∑ U, d Y * d W * d U * f Y *
          (∑ Z, (TauCeti.fusionCoeff ℂ X Y Z : ℝ) * (TauCeti.fusionCoeff ℂ Z W U : ℝ)) =
        K * d X * ∑ Y, d Y ^ 2 * f Y := by
    calc ∑ Y, ∑ W, ∑ U, d Y * d W * d U * f Y *
            (∑ Z, (TauCeti.fusionCoeff ℂ X Y Z : ℝ) * (TauCeti.fusionCoeff ℂ Z W U : ℝ))
        = ∑ Y, ∑ W, ∑ Z, d Y * d W * f Y * (TauCeti.fusionCoeff ℂ X Y Z : ℝ) *
            (∑ U, (TauCeti.fusionCoeff ℂ Z W U : ℝ) * d U) := by
          refine Finset.sum_congr rfl fun Y _ ↦ Finset.sum_congr rfl fun W _ ↦ ?_
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun Z _ ↦ Finset.sum_congr rfl fun U _ ↦ by ring
      _ = ∑ Y, d Y * f Y * (∑ Z, (TauCeti.fusionCoeff ℂ X Y Z : ℝ) * d Z) * K := by
          refine Finset.sum_congr rfl fun Y _ ↦ ?_
          rw [Finset.sum_comm]
          have h1 : ∀ Z, ∑ W, d Y * d W * f Y * (TauCeti.fusionCoeff ℂ X Y Z : ℝ) *
              (∑ U, (TauCeti.fusionCoeff ℂ Z W U : ℝ) * d U) =
              d Y * f Y * ((TauCeti.fusionCoeff ℂ X Y Z : ℝ) * d Z) * K := fun Z ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W _ ↦ by rw [hsum_d Z W]; ring
          simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
      _ = K * d X * ∑ Y, d Y ^ 2 * f Y := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Y _ ↦ by rw [hsum_d X Y]; ring
  have hT_right (X : TauCeti.SimpleClasses C) (f : TauCeti.SimpleClasses C → ℝ) :
      ∑ Y, ∑ W, ∑ U, d Y * d W * d U * f W *
          (∑ Z, (TauCeti.fusionCoeff ℂ X Y Z : ℝ) * (TauCeti.fusionCoeff ℂ Z W U : ℝ)) =
        K * d X * ∑ W, d W ^ 2 * f W := by
    calc ∑ Y, ∑ W, ∑ U, d Y * d W * d U * f W *
            (∑ Z, (TauCeti.fusionCoeff ℂ X Y Z : ℝ) * (TauCeti.fusionCoeff ℂ Z W U : ℝ))
        = ∑ W, ∑ Z, d W * f W * (∑ Y, (TauCeti.fusionCoeff ℂ X Y Z : ℝ) * d Y) *
            (∑ U, (TauCeti.fusionCoeff ℂ Z W U : ℝ) * d U) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ ↦ ?_
          have h1 : ∀ Y, ∑ U, d Y * d W * d U * f W *
              (∑ Z, (TauCeti.fusionCoeff ℂ X Y Z : ℝ) *
                (TauCeti.fusionCoeff ℂ Z W U : ℝ)) =
              ∑ Z, d W * f W * ((TauCeti.fusionCoeff ℂ X Y Z : ℝ) * d Y) *
                (∑ U, (TauCeti.fusionCoeff ℂ Z W U : ℝ) * d U) := fun Y ↦ by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun Z _ ↦ Finset.sum_congr rfl fun U _ ↦ by ring
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Z _ ↦ ?_
          rw [Finset.mul_sum (a := d W * f W), Finset.sum_mul]
      _ = K * d X * ∑ W, d W ^ 2 * f W := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun W _ ↦ ?_
          simp_rw [hsum_l X, hsum_d _ W]
          rw [show K = ∑ S, d S ^ 2 from rfl, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun Z _ ↦ by ring
  have hT_out (X : TauCeti.SimpleClasses C) (f : TauCeti.SimpleClasses C → ℝ) :
      ∑ Y, ∑ W, ∑ U, d Y * d W * d U * f U *
          (∑ Z, (TauCeti.fusionCoeff ℂ X Y Z : ℝ) * (TauCeti.fusionCoeff ℂ Z W U : ℝ)) =
        K * d X * ∑ U, d U ^ 2 * f U := by
    calc ∑ Y, ∑ W, ∑ U, d Y * d W * d U * f U *
            (∑ Z, (TauCeti.fusionCoeff ℂ X Y Z : ℝ) * (TauCeti.fusionCoeff ℂ Z W U : ℝ))
        = ∑ W, ∑ U, d W * d U * f U *
            (∑ Z, (TauCeti.fusionCoeff ℂ Z W U : ℝ) *
              (∑ Y, (TauCeti.fusionCoeff ℂ X Y Z : ℝ) * d Y)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun W _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun U _ ↦ ?_
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun Z _ ↦ Finset.sum_congr rfl fun Y _ ↦ by ring
      _ = ∑ U, d X * d U * f U *
            (∑ W, d W * (∑ Z, (TauCeti.fusionCoeff ℂ Z W U : ℝ) * d Z)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun U _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun W _ ↦ ?_
          simp_rw [hsum_l X, Finset.mul_sum]
          refine Finset.sum_congr rfl fun Z _ ↦ by ring
      _ = K * d X * ∑ U, d U ^ 2 * f U := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun U _ ↦ ?_
          simp_rw [hsum_r _ U]
          rw [show K = ∑ S, d S ^ 2 from rfl, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun W _ ↦ by ring
  have hT_third :
      ∑ B, ∑ E₀, ∑ D, d B * d E₀ * d D *
          (∑ K₀, (TauCeti.fusionCoeff ℂ B E₀ K₀ : ℝ) *
            (TauCeti.fusionCoeff ℂ K₀ A D : ℝ) * x K₀) =
        K * d A * M := by
    calc ∑ B, ∑ E₀, ∑ D, d B * d E₀ * d D *
            (∑ K₀, (TauCeti.fusionCoeff ℂ B E₀ K₀ : ℝ) *
              (TauCeti.fusionCoeff ℂ K₀ A D : ℝ) * x K₀)
        = ∑ B, ∑ E₀, ∑ K₀,
            d B * d E₀ * (TauCeti.fusionCoeff ℂ B E₀ K₀ : ℝ) * x K₀ *
            (∑ D, (TauCeti.fusionCoeff ℂ K₀ A D : ℝ) * d D) := by
          refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun E₀ _ ↦ ?_
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun K₀ _ ↦ Finset.sum_congr rfl fun D _ ↦ by ring
      _ = ∑ K₀, x K₀ * (d K₀ * d A) *
            (∑ B, d B * (∑ E₀, (TauCeti.fusionCoeff ℂ B E₀ K₀ : ℝ) * d E₀)) := by
          have h1 : ∀ B,
              ∑ E₀, ∑ K₀,
                d B * d E₀ * (TauCeti.fusionCoeff ℂ B E₀ K₀ : ℝ) * x K₀ *
                  (∑ D, (TauCeti.fusionCoeff ℂ K₀ A D : ℝ) * d D) =
              ∑ K₀, x K₀ * (d K₀ * d A) *
                (d B * ∑ E₀,
                  (TauCeti.fusionCoeff ℂ B E₀ K₀ : ℝ) * d E₀) := fun B ↦ by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun K₀ _ ↦ ?_
            rw [hsum_d K₀ A, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun E₀ _ ↦ by ring
          simp_rw [h1]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun K₀ _ ↦ (Finset.mul_sum ..).symm
      _ = K * d A * M := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun K₀ _ ↦ ?_
          simp_rw [hsum_l _ K₀]
          rw [show K = ∑ S, d S ^ 2 from rfl, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun B _ ↦ by ring
  have hLHS_eval :
      ∑ B, ∑ E₀, ∑ D, d B * d E₀ * d D *
          ((∑ E, (TauCeti.fusionCoeff ℂ A B E : ℝ) *
              (TauCeti.fusionCoeff ℂ E E₀ D : ℝ)) *
            (x A + x B + x E₀ + x D)) =
        K ^ 2 * d A * x A + 3 * K * d A * M := by
    have hsplit :
        ∀ B E₀ D, d B * d E₀ * d D *
            ((∑ E, (TauCeti.fusionCoeff ℂ A B E : ℝ) *
                (TauCeti.fusionCoeff ℂ E E₀ D : ℝ)) *
              (x A + x B + x E₀ + x D)) =
          d B * d E₀ * d D * x A *
            (∑ E, (TauCeti.fusionCoeff ℂ A B E : ℝ) *
              (TauCeti.fusionCoeff ℂ E E₀ D : ℝ)) +
          d B * d E₀ * d D * x B *
            (∑ E, (TauCeti.fusionCoeff ℂ A B E : ℝ) *
              (TauCeti.fusionCoeff ℂ E E₀ D : ℝ)) +
          d B * d E₀ * d D * x E₀ *
            (∑ E, (TauCeti.fusionCoeff ℂ A B E : ℝ) *
              (TauCeti.fusionCoeff ℂ E E₀ D : ℝ)) +
          d B * d E₀ * d D * x D *
            (∑ E, (TauCeti.fusionCoeff ℂ A B E : ℝ) *
              (TauCeti.fusionCoeff ℂ E E₀ D : ℝ)) :=
      fun _ _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 := hT_left A (fun _ ↦ x A)
    have h2 := hT_left A x
    have h3 := hT_right A x
    have h4 := hT_out A x
    have h1' : K * d A * ∑ Y, d Y ^ 2 * x A = K ^ 2 * d A * x A := by
      rw [← Finset.sum_mul]; ring
    rw [h1, h1', h2, h3, h4]
    ring
  have hRHS_eval :
      ∑ B, ∑ E₀, ∑ D, d B * d E₀ * d D *
          ((∑ E, (TauCeti.fusionCoeff ℂ A B E : ℝ) *
              (TauCeti.fusionCoeff ℂ E E₀ D : ℝ) * x E) +
           (∑ F, (TauCeti.fusionCoeff ℂ A E₀ F : ℝ) *
              (TauCeti.fusionCoeff ℂ F B D : ℝ) * x F) +
           (∑ K₀, (TauCeti.fusionCoeff ℂ B E₀ K₀ : ℝ) *
              (TauCeti.fusionCoeff ℂ K₀ A D : ℝ) * x K₀)) =
        3 * K * d A * M := by
    have hsplit :
        ∀ B E₀ D, d B * d E₀ * d D *
            ((∑ E, (TauCeti.fusionCoeff ℂ A B E : ℝ) *
                (TauCeti.fusionCoeff ℂ E E₀ D : ℝ) * x E) +
             (∑ F, (TauCeti.fusionCoeff ℂ A E₀ F : ℝ) *
                (TauCeti.fusionCoeff ℂ F B D : ℝ) * x F) +
             (∑ K₀, (TauCeti.fusionCoeff ℂ B E₀ K₀ : ℝ) *
                (TauCeti.fusionCoeff ℂ K₀ A D : ℝ) * x K₀)) =
          d B * d E₀ * d D *
            (∑ E, (TauCeti.fusionCoeff ℂ A B E : ℝ) *
              (TauCeti.fusionCoeff ℂ E E₀ D : ℝ) * x E) +
          d B * d E₀ * d D *
            (∑ F, (TauCeti.fusionCoeff ℂ A E₀ F : ℝ) *
              (TauCeti.fusionCoeff ℂ F B D : ℝ) * x F) +
          d B * d E₀ * d D *
            (∑ K₀, (TauCeti.fusionCoeff ℂ B E₀ K₀ : ℝ) *
              (TauCeti.fusionCoeff ℂ K₀ A D : ℝ) * x K₀) :=
      fun _ _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h2 :
        ∑ B, ∑ E₀, ∑ D, d B * d E₀ * d D *
            (∑ F, (TauCeti.fusionCoeff ℂ A E₀ F : ℝ) *
              (TauCeti.fusionCoeff ℂ F B D : ℝ) * x F) =
          K * d A * M := by
      rw [Finset.sum_comm]
      have hswap : ∀ E₀ B D, d B * d E₀ * d D = d E₀ * d B * d D := fun _ _ _ ↦ by ring
      simp_rw [hswap]
      exact hT_mid A x
    rw [hT_mid A x, h2, hT_third]
    ring
  rw [hLHS_eval, hRHS_eval] at hsum_w
  have hzero : K ^ 2 * d A * x A = 0 := by linarith
  have hKpos : 0 < K :=
    Finset.sum_pos (fun S _ ↦ sq_pos_of_pos (fpDim_repr_pos S))
      ⟨TauCeti.SimpleClasses.classOf (𝟙_ C), Finset.mem_univ _⟩
  have hx0 : x A = 0 := by
    have hKd : K ^ 2 * d A ≠ 0 := (mul_pos (sq_pos_of_pos hKpos) (fpDim_repr_pos A)).ne'
    exact (mul_eq_zero.mp hzero).resolve_left hKd
  have hexp := congrArg Real.exp hx0
  rw [Real.exp_log (hnorm_pos A), Real.exp_zero] at hexp
  exact hexp

/-! #### 4b. Balancing, Character Law, Transparency, Orthogonality, and Verlinde Formula -/

private lemma balancing_of_posDim [Fintype (TauCeti.SimpleClasses C)]
    [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C] [TauCeti.BalancedCategory C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (A B : TauCeti.SimpleClasses C) :
    TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink A.repr B.repr)) =
      (twistScalar A)⁻¹ * (twistScalar B)⁻¹ *
        ∑ K : TauCeti.SimpleClasses C,
          (TauCeti.fusionCoeff ℂ A B K : ℂ) * twistScalar K *
            (TauCeti.frobeniusPerronDim.{w} ℂ K.repr : ℂ) := by
  classical
  have hqd (X : C) : TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (TauCeti.quantumDim X)) =
      (TauCeti.frobeniusPerronDim.{w} ℂ X : ℂ) := by
    rw [TauCeti.quantumDim_eq_leftDim, hpos X, End.of_smul, map_smul,
      show End.of (𝟙 (𝟙_ C)) = 1 from rfl, map_one, smul_eq_mul, mul_one]
  rw [hopfLink_def, doubleBraiding_eq_smul_twist A B, TauCeti.trace_smul, End.of_smul, map_smul,
    smul_eq_mul]
  congr 1
  obtain ⟨ι, hι, f, hf, hbf, ⟨d⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples (A.repr ⊗ B.repr)
  let _ := hι; let _ := hf; let _ := hbf
  have htr_d :
      TauCeti.trace (twistHom (A.repr ⊗ B.repr)) =
        ∑ a : ι, TauCeti.trace (twistHom (f a)) := by
    have hconj : d.inv ≫ twistHom (A.repr ⊗ B.repr) ≫ d.hom = twistHom (⨁ f) := by
      have hnat := twistHom_naturality d.hom
      rw [← hnat, Iso.inv_hom_id_assoc]
    rw [← TauCeti.trace_conj d, hconj, TauCeti.trace_biproduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hna := twistHom_naturality (biproduct.ι f a)
    rw [← assoc, hna, assoc, biproduct.ι_π_self, comp_id]
  rw [htr_d, end_of_sum, map_sum]
  have htr_f (a : ι) :
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (TauCeti.trace (twistHom (f a)))) =
        twistScalar (TauCeti.SimpleClasses.classOf (f a)) *
          (TauCeti.frobeniusPerronDim.{w} ℂ
            (TauCeti.SimpleClasses.classOf (f a)).repr : ℂ) := by
    rw [twistHom_of_simple (f a), TauCeti.trace_smul, TauCeti.trace_id, End.of_smul,
      map_smul, smul_eq_mul, hqd (f a),
      TauCeti.frobeniusPerronDim_eq_of_iso ℂ (TauCeti.SimpleClasses.classOfReprIso (f a)).symm]
  simp_rw [htr_f]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset ι))
    (t := (Finset.univ : Finset (TauCeti.SimpleClasses C)))
    (g := fun a ↦ TauCeti.SimpleClasses.classOf (f a)) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [Finset.sum_congr rfl (fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]), Finset.sum_const,
    nsmul_eq_mul, ← mul_assoc]
  congr 2
  have hcard : (Finset.univ.filter (fun a ↦ TauCeti.SimpleClasses.classOf (f a) = K)).card =
      TauCeti.fusionCoeff ℂ A B K := by
    rw [TauCeti.fusionCoeff_eq_simpleMultiplicities,
      TauCeti.simpleMultiplicities_apply_eq_card f d K, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [hcard]

private lemma sMatrix_character_and_dual [Fintype (TauCeti.SimpleClasses C)]
    [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (x : TauCeti.SimpleClasses C) :
    (∀ a b : TauCeti.SimpleClasses C,
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink a.repr x.repr)) *
        TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink b.repr x.repr)) =
      (TauCeti.frobeniusPerronDim.{w} ℂ x.repr : ℂ) *
        ∑ m : TauCeti.SimpleClasses C,
          (TauCeti.fusionCoeff ℂ a b m : ℂ) *
            TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink m.repr x.repr))) ∧
    (∀ a : TauCeti.SimpleClasses C,
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink a.dual.repr x.repr)) =
        star (TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink a.repr x.repr)))) := by
  have hdx_ne : (TauCeti.frobeniusPerronDim.{w} ℂ x.repr : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (fpDim_repr_pos x).ne'
  have hqd_x : TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (TauCeti.quantumDim x.repr)) =
      (TauCeti.frobeniusPerronDim.{w} ℂ x.repr : ℂ) := by
    rw [TauCeti.quantumDim_eq_leftDim, hpos x.repr, End.of_smul, map_smul,
      show End.of (𝟙 (𝟙_ C)) = 1 from rfl, map_one, smul_eq_mul, mul_one]
  let inv : TauCeti.SplitK0.AdditiveInvariant C ℂ :=
    { obj := fun A ↦
        TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink A x.repr)) /
          (TauCeti.frobeniusPerronDim.{w} ℂ x.repr : ℂ)
      map_iso := fun _ _ e ↦ by rw [hopfLink_eq_of_iso e (Iso.refl x.repr)]
      map_biprod := fun A₁ A₂ ↦ by
        rw [hopfLink_biprod_left, ← add_div]
        congr 1
        exact map_add (TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C))
          (End.of (hopfLink A₁ x.repr)) (End.of (hopfLink A₂ x.repr)) }
  have hone : inv.obj (𝟙_ C) = 1 := by
    change TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink (𝟙_ C) x.repr)) /
        (TauCeti.frobeniusPerronDim.{w} ℂ x.repr : ℂ) = 1
    rw [hopfLink_unit_left, hqd_x, div_self hdx_ne]
  have hmul (A B : C) : inv.obj (A ⊗ B) = inv.obj A * inv.obj B := by
    change TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink (A ⊗ B) x.repr)) /
        (TauCeti.frobeniusPerronDim.{w} ℂ x.repr : ℂ) =
      (TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink A x.repr)) /
        (TauCeti.frobeniusPerronDim.{w} ℂ x.repr : ℂ)) *
      (TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink B x.repr)) /
        (TauCeti.frobeniusPerronDim.{w} ℂ x.repr : ℂ))
    have h := hopfLink_tensor_left_simple A B x.repr
    rw [hqd_x] at h
    field_simp [hdx_ne]
    exact h
  let χ : TauCeti.SplitK0.{w} C →+* ℂ := TauCeti.SplitK0.liftRingHom inv hone hmul
  have hχ_of (A : C) : χ (TauCeti.SplitK0.of A) =
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink A x.repr)) /
        (TauCeti.frobeniusPerronDim.{w} ℂ x.repr : ℂ) :=
    TauCeti.SplitK0.liftRingHom_of inv hone hmul A
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
  · have hprod := congrArg χ (TauCeti.SplitK0.simpleBasis_mul_simpleBasis a b)
    rw [map_mul, map_sum] at hprod
    simp only [TauCeti.SplitK0.simpleBasis_apply, hχ_of, zsmul_eq_mul, map_mul, map_intCast,
      ← TauCeti.fusionCoeff_eq_simpleMultiplicities ℂ] at hprod
    have h2 := congrArg (· * ((TauCeti.frobeniusPerronDim.{w} ℂ x.repr : ℂ) ^ 2)) hprod
    simp only [Finset.sum_mul] at h2
    calc TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink a.repr x.repr)) *
            TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink b.repr x.repr))
        = (TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink a.repr x.repr)) /
            (TauCeti.frobeniusPerronDim.{w} ℂ x.repr : ℂ)) *
          (TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink b.repr x.repr)) /
            (TauCeti.frobeniusPerronDim.{w} ℂ x.repr : ℂ)) *
          (TauCeti.frobeniusPerronDim.{w} ℂ x.repr : ℂ) ^ 2 := by
          field_simp [hdx_ne]
      _ = ∑ m : TauCeti.SimpleClasses C,
            (TauCeti.fusionCoeff ℂ a b m : ℂ) *
              (TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink m.repr x.repr)) /
                (TauCeti.frobeniusPerronDim.{w} ℂ x.repr : ℂ)) *
              (TauCeti.frobeniusPerronDim.{w} ℂ x.repr : ℂ) ^ 2 := h2
      _ = (TauCeti.frobeniusPerronDim.{w} ℂ x.repr : ℂ) *
            ∑ m : TauCeti.SimpleClasses C,
              (TauCeti.fusionCoeff ℂ a b m : ℂ) *
                TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink m.repr x.repr)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by field_simp [hdx_ne]
  · have hdual := TauCeti.SplitK0.ringHom_apply_simpleBasis_dual ℂ χ a
    simp only [TauCeti.SplitK0.simpleBasis_apply, hχ_of, map_div₀, Complex.conj_ofReal] at hdual
    have h2 := congrArg (· * (TauCeti.frobeniusPerronDim.{w} ℂ x.repr : ℂ)) hdual
    rw [div_mul_cancel₀ _ hdx_ne, div_mul_cancel₀ _ hdx_ne] at h2
    simpa only [Complex.star_def] using h2

private lemma transparent_simple_eq_unit [Finite (TauCeti.SimpleClasses C)]
    [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C] [TauCeti.BalancedCategory C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hMuger : ∀ (Z : C) [Simple Z],
      (∀ Y : C, (β_ Z Y).hom ≫ (β_ Y Z).hom = 𝟙 (Z ⊗ Y)) → Nonempty (Z ≅ 𝟙_ C))
    (Z : TauCeti.SimpleClasses C)
    (hZ : ∀ A : TauCeti.SimpleClasses C,
      TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink A.repr Z.repr)) =
        (TauCeti.frobeniusPerronDim.{w} ℂ A.repr : ℂ) *
          (TauCeti.frobeniusPerronDim.{w} ℂ Z.repr : ℂ)) :
    Z = TauCeti.SimpleClasses.classOf (𝟙_ C) := by
  classical
  let _ : Fintype (TauCeti.SimpleClasses C) := Fintype.ofFinite (TauCeti.SimpleClasses C)
  let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  have hbr_simple (A : TauCeti.SimpleClasses C) :
      (β_ Z.repr A.repr).hom ≫ (β_ A.repr Z.repr).hom = 𝟙 (Z.repr ⊗ A.repr) := by
    have hbal := balancing_of_posDim hpos A Z
    rw [hZ A] at hbal
    let s : Finset (TauCeti.SimpleClasses C) :=
      Finset.univ.filter fun K ↦ TauCeti.fusionCoeff ℂ A Z K ≠ 0
    let w : TauCeti.SimpleClasses C → ℝ :=
      fun K ↦ (TauCeti.fusionCoeff ℂ A Z K : ℝ) * TauCeti.frobeniusPerronDim.{w} ℂ K.repr
    have hw_sum : ∑ K ∈ s, (w K : ℂ) =
        (TauCeti.frobeniusPerronDim.{w} ℂ A.repr : ℂ) *
          (TauCeti.frobeniusPerronDim.{w} ℂ Z.repr : ℂ) := by
      have hreal : ∑ K ∈ s, w K =
          TauCeti.frobeniusPerronDim.{w} ℂ A.repr *
            TauCeti.frobeniusPerronDim.{w} ℂ Z.repr := by
        rw [← sum_fusionCoeff_mul_fpDim A Z]
        refine Finset.sum_subset (Finset.subset_univ s) fun K _ hK ↦ ?_
        have h0 : TauCeti.fusionCoeff ℂ A Z K = 0 := by simpa [s] using hK
        simp [w, h0]
      exact_mod_cast hreal
    have hsum_eq : ∑ K ∈ s, (w K : ℂ) * twistScalar K =
        (twistScalar A * twistScalar Z) * ∑ K ∈ s, (w K : ℂ) := by
      rw [hw_sum]
      have hmul := congrArg ((twistScalar A * twistScalar Z) * ·) hbal.symm
      have hcancel :
          twistScalar A * twistScalar Z * ((twistScalar A)⁻¹ * (twistScalar Z)⁻¹) = 1 := by
        field_simp [twistScalar_ne_zero A, twistScalar_ne_zero Z]
      rw [← mul_assoc, hcancel, one_mul] at hmul
      rw [← hmul]
      refine (Finset.sum_subset (Finset.subset_univ s) fun K _ hK ↦ ?_).trans
        (Finset.sum_congr rfl fun K _ ↦ by
          simp only [w, Complex.ofReal_mul, Complex.ofReal_natCast]; ring)
      have h0 : TauCeti.fusionCoeff ℂ A Z K = 0 := by simpa [s] using hK
      simp [w, h0]
    have hθ_eq (K : TauCeti.SimpleClasses C) (hK : TauCeti.fusionCoeff ℂ A Z K ≠ 0) :
        twistScalar K = twistScalar A * twistScalar Z :=
      Complex.eq_of_sum_mul_eq_of_norm_eq_one
        (by rw [norm_mul, norm_twistScalar_eq_one A, norm_twistScalar_eq_one Z, mul_one])
        (fun L hL ↦ mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finset.mem_filter.mp hL).2))
          (fpDim_repr_pos L))
        (fun L _ ↦ norm_twistScalar_eq_one L)
        hsum_eq K (Finset.mem_filter.mpr ⟨Finset.mem_univ K, hK⟩)
    obtain ⟨ι, hι, f, hf, hbf, ⟨eAZ⟩⟩ :=
      TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples (A.repr ⊗ Z.repr)
    let _ := hι; let _ := hf; let _ := hbf
    have htw_AZ : twistHom (A.repr ⊗ Z.repr) =
        (twistScalar A * twistScalar Z) • 𝟙 (A.repr ⊗ Z.repr) := by
      rw [← cancel_mono eAZ.hom, Linear.smul_comp, id_comp]
      apply biproduct.hom_ext
      intro a
      have hnat := twistHom_naturality (eAZ.hom ≫ biproduct.π f a)
      rw [assoc, ← hnat, twistHom_of_simple (f a)]
      have hne : TauCeti.fusionCoeff ℂ A Z (TauCeti.SimpleClasses.classOf (f a)) ≠ 0 := by
        rw [TauCeti.fusionCoeff_eq_simpleMultiplicities,
          TauCeti.simpleMultiplicities_apply_eq_card f eAZ (TauCeti.SimpleClasses.classOf (f a)),
          Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact Finset.card_ne_zero.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
      rw [hθ_eq _ hne, Linear.comp_smul, Linear.smul_comp, comp_id]
    have hbr_AZ :
        (β_ A.repr Z.repr).hom ≫ (β_ Z.repr A.repr).hom = 𝟙 (A.repr ⊗ Z.repr) := by
      rw [doubleBraiding_eq_smul_twist A Z, htw_AZ, smul_smul]
      have h1 :
          (twistScalar A)⁻¹ * (twistScalar Z)⁻¹ * (twistScalar A * twistScalar Z) = 1 := by
        field_simp [twistScalar_ne_zero A, twistScalar_ne_zero Z]
      rw [h1, one_smul]
    calc (β_ Z.repr A.repr).hom ≫ (β_ A.repr Z.repr).hom
        = (β_ A.repr Z.repr).inv ≫ ((β_ A.repr Z.repr).hom ≫ (β_ Z.repr A.repr).hom) ≫
            (β_ A.repr Z.repr).hom := by simp
      _ = 𝟙 (Z.repr ⊗ A.repr) := by rw [hbr_AZ, id_comp, Iso.inv_hom_id]
  have hbr_all (Y : C) : (β_ Z.repr Y).hom ≫ (β_ Y Z.repr).hom = 𝟙 (Z.repr ⊗ Y) := by
    obtain ⟨ι, hι, f, hf, hbf, ⟨eY⟩⟩ :=
      TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples Y
    let _ := hι; let _ := hf; let _ := hbf
    let e1 : Z.repr ⊗ Y ≅ ⨁ (fun a ↦ Z.repr ⊗ f a) :=
      whiskerLeftIso Z.repr eY ≪≫ (tensorLeft Z.repr).mapBiproduct f
    rw [← cancel_mono e1.hom, id_comp]
    apply biproduct.hom_ext
    intro a
    have hπ : e1.hom ≫ biproduct.π (fun a ↦ Z.repr ⊗ f a) a =
        Z.repr ◁ (eY.hom ≫ biproduct.π f a) := by
      simp only [e1, Iso.trans_hom, whiskerLeftIso_hom, Functor.mapBiproduct_hom, assoc,
        MonoidalCategory.whiskerLeft_comp]
      congr 1
      exact biproduct.lift_π (fun j ↦ Z.repr ◁ biproduct.π f j) a
    have hfa := TauCeti.SimpleClasses.classOfReprIso (f a)
    have hbr_fa : (β_ Z.repr (f a)).hom ≫ (β_ (f a) Z.repr).hom = 𝟙 (Z.repr ⊗ f a) := by
      have h := congrArg (fun g ↦ (Z.repr ◁ hfa.inv) ≫ g ≫ (Z.repr ◁ hfa.hom))
        (hbr_simple (TauCeti.SimpleClasses.classOf (f a)))
      simp only [id_comp, ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id,
        whiskerLeft_id] at h
      rw [← h, assoc, braiding_naturality_right_assoc, braiding_naturality_left_assoc,
        ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, comp_id]
    rw [assoc, assoc, hπ, ← braiding_naturality_left, ← braiding_naturality_right_assoc,
      hbr_fa, comp_id]
  obtain ⟨e⟩ := hMuger Z.repr hbr_all
  rw [TauCeti.SimpleClasses.eq_iff_nonempty_iso]
  exact ⟨e ≪≫ (TauCeti.SimpleClasses.classOfReprIso (𝟙_ C)).symm⟩

/-- **Modularity of nondegenerate positive-dimensional ribbon fusion categories**:
any `ℂ`-linear finite semisimple braided spherical ribbon category `C` with simple tensor unit,
finitely many simple isomorphism classes, finite-dimensional Hom spaces, positive
Frobenius--Perron left dimensions, and trivial Müger center realizes a modular Verlinde fusion ring
`M : ModularFusionRing (Fin (n + 1))` of global dimension
`TauCeti.frobeniusPerronGlobalDim ℂ C`. -/
theorem exists_modularFusionRing_of_trivialMugerCenter [Finite (TauCeti.SimpleClasses C)]
    [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C] [TauCeti.BalancedCategory C]
    [TauCeti.RibbonCategory C]
    (hpos : ∀ X : C,
      TauCeti.leftDim X = (TauCeti.frobeniusPerronDim.{w} ℂ X : ℂ) • 𝟙 (𝟙_ C))
    (hMuger : ∀ (Z : C) [Simple Z],
      (∀ Y : C, (β_ Z Y).hom ≫ (β_ Y Z).hom = 𝟙 (Z ⊗ Y)) → Nonempty (Z ≅ 𝟙_ C)) :
    let _ : Fintype (TauCeti.SimpleClasses C) := Fintype.ofFinite (TauCeti.SimpleClasses C)
    ∃ (n : ℕ) (M : ModularFusionRing (Fin (n + 1))),
      HasModularRealization M C ∧
      M.globalDim = TauCeti.frobeniusPerronGlobalDim.{w} ℂ C := by
  classical
  let _ : Fintype (TauCeti.SimpleClasses C) := Fintype.ofFinite (TauCeti.SimpleClasses C)
  let I := TauCeti.SimpleClasses C
  let sFn : I → I → ℂ :=
    fun S T ↦ TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (hopfLink S.repr T.repr))
  let d : I → ℝ := fun S ↦ TauCeti.frobeniusPerronDim.{w} ℂ S.repr
  have hqd (X : C) : TauCeti.endAlgEquivOfSimple ℂ (𝟙_ C) (End.of (TauCeti.quantumDim X)) =
      (TauCeti.frobeniusPerronDim.{w} ℂ X : ℂ) := by
    rw [TauCeti.quantumDim_eq_leftDim, hpos X, End.of_smul, map_smul,
      show End.of (𝟙 (𝟙_ C)) = 1 from rfl, map_one, smul_eq_mul, mul_one]
  have hsFn_symm (i j : I) : sFn i j = sFn j i := by
    simp only [sFn, hopfLink_symm]
  have hsFn_unit (j : I) : sFn (TauCeti.SimpleClasses.classOf (𝟙_ C)) j = (d j : ℂ) := by
    simp only [sFn]
    rw [hopfLink_eq_of_iso (TauCeti.SimpleClasses.classOfReprIso (𝟙_ C)) (Iso.refl j.repr),
      hopfLink_unit_left, hqd j.repr]
  have hchar (a b x : I) :
      sFn a x * sFn b x =
        (d x : ℂ) * ∑ m : I, (TauCeti.fusionCoeff ℂ a b m : ℂ) * sFn m x :=
    (sMatrix_character_and_dual hpos x).1 a b
  have hdual_s (a x : I) : sFn a.dual x = star (sFn a x) :=
    (sMatrix_character_and_dual hpos x).2 a
  have hW_zero (m : I) (hm : m ≠ TauCeti.SimpleClasses.classOf (𝟙_ C)) :
      ∑ x : I, (d x : ℂ) * sFn m x = 0 := by
    by_contra hne
    have htr (a : I) : sFn a m = (d a : ℂ) * (d m : ℂ) := by
      have hmul : sFn a m * (∑ x : I, (d x : ℂ) * sFn m x) =
          (d a : ℂ) * (d m : ℂ) * (∑ x : I, (d x : ℂ) * sFn m x) := by
        calc sFn a m * (∑ x : I, (d x : ℂ) * sFn m x)
            = ∑ x : I, (d x : ℂ) * (sFn a m * sFn x m) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ ↦ by rw [hsFn_symm m x]; ring
          _ = ∑ x : I, (d x : ℂ) *
                ((d m : ℂ) * ∑ k : I, (TauCeti.fusionCoeff ℂ a x k : ℂ) * sFn k m) := by
              refine Finset.sum_congr rfl fun x _ ↦ by rw [hchar a x m]
          _ = (d m : ℂ) * ∑ k : I, sFn k m *
                (∑ x : I, (TauCeti.fusionCoeff ℂ a x k : ℂ) * (d x : ℂ)) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
          _ = (d m : ℂ) * ∑ k : I, sFn k m * ((d a : ℂ) * (d k : ℂ)) := by
              refine congrArg ((d m : ℂ) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
              have hl : ∑ x : I, (TauCeti.fusionCoeff ℂ a x k : ℂ) * (d x : ℂ) =
                  (d a : ℂ) * (d k : ℂ) := by
                exact_mod_cast sum_fusionCoeff_left_mul_fpDim a k
              rw [hl]
          _ = (d a : ℂ) * (d m : ℂ) * (∑ k : I, (d k : ℂ) * sFn m k) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ by rw [hsFn_symm k m]; ring
      exact mul_right_cancel₀ hne hmul
    exact hm (transparent_simple_eq_unit hpos hMuger m htr)
  have horthog (i j : I) :
      ∑ x : I, sFn i x * star (sFn j x) =
        if i = j then ((∑ m : I, d m ^ 2 : ℝ) : ℂ) else 0 := by
    calc ∑ x : I, sFn i x * star (sFn j x)
        = ∑ x : I, sFn i x * sFn j.dual x := by
          refine Finset.sum_congr rfl fun x _ ↦ by rw [hdual_s j x]
      _ = ∑ x : I, (d x : ℂ) *
            ∑ m : I, (TauCeti.fusionCoeff ℂ i j.dual m : ℂ) * sFn m x := by
          refine Finset.sum_congr rfl fun x _ ↦ hchar i j.dual x
      _ = ∑ m : I, (TauCeti.fusionCoeff ℂ i j.dual m : ℂ) *
            ∑ x : I, (d x : ℂ) * sFn m x := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (TauCeti.fusionCoeff ℂ i j.dual (TauCeti.SimpleClasses.classOf (𝟙_ C)) : ℂ) *
            ∑ x : I, (d x : ℂ) * sFn (TauCeti.SimpleClasses.classOf (𝟙_ C)) x := by
          rw [Finset.sum_eq_single (TauCeti.SimpleClasses.classOf (𝟙_ C))]
          · intro m _ hm; rw [hW_zero m hm, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
      _ = if i = j then ((∑ m : I, d m ^ 2 : ℝ) : ℂ) else 0 := by
          rw [TauCeti.fusionCoeff_classOf_unit, TauCeti.SimpleClasses.dual_dual]
          have hW1 : ∑ x : I, (d x : ℂ) * sFn (TauCeti.SimpleClasses.classOf (𝟙_ C)) x =
              ((∑ m : I, d m ^ 2 : ℝ) : ℂ) := by
            simp_rw [hsFn_unit, Complex.ofReal_sum, Complex.ofReal_pow, sq]
          rw [hW1]
          split_ifs <;> simp
  have hDpos : (0 : ℝ) < ∑ m : I, d m ^ 2 :=
    Finset.sum_pos (fun m _ ↦ sq_pos_of_pos (fpDim_repr_pos m))
      ⟨TauCeti.SimpleClasses.classOf (𝟙_ C), Finset.mem_univ _⟩
  let M0 : ModularFusionRing I :=
    { unit := TauCeti.SimpleClasses.classOf (𝟙_ C)
      dual := TauCeti.SimpleClasses.dual
      fusion := TauCeti.fusionCoeff ℂ
      qdim := d
      twist := twistScalar
      sMatrix := Matrix.of sFn
      dual_unit := dual_classOf_unit
      dual_dual := TauCeti.SimpleClasses.dual_dual
      fusion_comm := fusionCoeff_comm
      fusion_unit_left := fusionCoeff_unit_left
      fusion_dual := fun i j ↦ by
        rw [TauCeti.fusionCoeff_classOf_unit]
        by_cases h : j = i.dual
        · subst h; simp [TauCeti.SimpleClasses.dual_dual]
        · have h' : i ≠ j.dual := fun heq ↦ h (by rw [heq, TauCeti.SimpleClasses.dual_dual])
          simp [h, h']
      qdim_pos := fpDim_repr_pos
      qdim_unit := fpDim_unit
      qdim_dual := fpDim_dual
      twist_unit := twistScalar_unit
      twist_dual := twistScalar_dual
      norm_twist := norm_twistScalar_eq_one
      sMatrix_symm := hsFn_symm
      sMatrix_unit_left := hsFn_unit
      sMatrix_orthog := horthog
      balancing := balancing_of_posDim hpos
      verlinde := fun a b c ↦ by
        simp only [Matrix.of_apply]
        have hDne : ((∑ m : I, d m ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDpos.ne'
        have hsum :
            ∑ x : I, sFn a x * sFn b x * star (sFn c x) / (d x : ℂ) =
              (TauCeti.fusionCoeff ℂ a b c : ℂ) * ((∑ m : I, d m ^ 2 : ℝ) : ℂ) := by
          calc ∑ x : I, sFn a x * sFn b x * star (sFn c x) / (d x : ℂ)
              = ∑ x : I, (∑ m : I, (TauCeti.fusionCoeff ℂ a b m : ℂ) * sFn m x) *
                  star (sFn c x) := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                have hdx : (d x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fpDim_repr_pos x).ne'
                rw [mul_div_right_comm, hchar a b x, mul_div_cancel_left₀ _ hdx]
            _ = ∑ m : I, (TauCeti.fusionCoeff ℂ a b m : ℂ) *
                  ∑ x : I, sFn m x * star (sFn c x) := by
                simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
            _ = (TauCeti.fusionCoeff ℂ a b c : ℂ) * ((∑ m : I, d m ^ 2 : ℝ) : ℂ) := by
                rw [Finset.sum_eq_single c]
                · rw [horthog c c]; simp
                · intro m _ hmc; rw [horthog m c]; simp [hmc]
                · intro hc; exact (hc (Finset.mem_univ c)).elim
        rw [hsum]
        field_simp [hDne] }
  have hcard_pos : 0 < Fintype.card I :=
    Fintype.card_pos_iff.mpr ⟨TauCeti.SimpleClasses.classOf (𝟙_ C)⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hcard_pos.ne'
  let eFin : Fin (n + 1) ≃ I := (Fintype.equivFinOfCardEq hn).symm
  let M : ModularFusionRing (Fin (n + 1)) := M0.pullIdx eFin
  refine ⟨n, M, ⟨eFin, ?_⟩, ?_⟩
  · exact
      { map_unit := Equiv.apply_symm_apply eFin _
        map_fusion := fun i j k ↦
          (TauCeti.fusionCoeff_eq_simpleMultiplicities ℂ (eFin i) (eFin j) (eFin k)).symm
        map_qdim := fun i ↦ hqd (eFin i).repr
        map_twist := fun i ↦ twistHom_repr (eFin i)
        map_sMatrix := fun _ _ ↦ rfl }
  · rw [ModularFusionRing.pullIdx_globalDim, ModularFusionRing.globalDim_def,
      TauCeti.frobeniusPerronGlobalDim_def]

end ModularConstruction

end CategoryTheory
