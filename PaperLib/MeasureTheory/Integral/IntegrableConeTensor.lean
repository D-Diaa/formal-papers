module

public import PaperLib.MeasureTheory.Integral.IntegrableConeBilinear
public import PaperLib.MeasureTheory.Integral.IntegrableConeLimits
public import PaperLib.CategoryTheory.Yoneda.HomEquivIso
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# Tensor Product and Symmetric Monoidal Closed Structure on Integrable Cones

Given `Ctx : MeasurabilityBase.{u}`, this module proves that `MeasureTheory.linHomFunctor C`
preserves all small limits and therefore admits a left adjoint `MeasureTheory.coneTensorRight C`
by the Special Adjoint Functor Theorem for `MeasureTheory.IntegrableCone`. This constructs the
projective tensor product `MeasureTheory.coneTensor` and equips `IntegrableCone Ctx` with its
canonical `MonoidalCategory`, `SymmetricCategory`, and `MonoidalClosed` structures, together with
the measurable-path characterization `MeasureTheory.isMeasurablePath_linHom_tensor_unit`, the
currying isomorphism `MeasureTheory.coneTensorCurryIso`, the cross-norm theorem
`MeasureTheory.coneNorm_pureTensor`, and tensor-tree extensionality `MeasureTheory.ConeTensorTree`.

All definitions and results are universe-polymorphic and proved under standard Lean axioms.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory Order.PositiveCone
open scoped ENNReal NNReal

namespace MeasureTheory

universe u

private abbrev toILinT {Ctx : MeasurabilityBase.{u}} {C D : IntegrableCone Ctx}
    (f : linHomIntegrableCone C D) : IntegrableLinearMap C D := f
private abbrev toIHomT {Ctx : MeasurabilityBase.{u}} {C D : IntegrableCone Ctx}
    (f : C ⟶ D) : IntegrableConeHom C D := f
private abbrev toIPathT {Ctx : MeasurabilityBase.{u}} {B : IntegrableCone Ctx} {X : Ctx.Obj}
    (γ : pathIntegrableCone Ctx X B) : MeasurablePath B.toMeasurableCone X := γ
private theorem mem_unitTests_iff {Ctx : MeasurabilityBase.{u}} {X : Ctx.Obj}
    {m : Ctx.Carrier X → Order.ConeDual (unitIntegrableCone Ctx).toMeasurableCone} :
    m ∈ (unitIntegrableCone Ctx).ms.tests X ↔ m = fun _ ↦ uliftNNRealEval.{u} :=
  (Set.ext_iff.mp (unitMeasurabilityStructure_tests Ctx X) m).trans Set.mem_singleton_iff
private theorem coneNorm_inv_add_one_smul_le {C : Type*} [Order.PositiveCone C] (x : C)
    {M : ℝ≥0} (hM : coneNorm x ≤ M) : coneNorm ((M + 1)⁻¹ • x) ≤ 1 := by
  rw [coneNorm_smul]; exact inv_mul_le_one_of_le₀ (hM.trans le_self_add) zero_le
private theorem coneNorm_inv_smul_le {C : Type*} [Order.PositiveCone C] (x : C) :
    coneNorm ((coneNorm x)⁻¹ • x) ≤ 1 := by
  rw [coneNorm_smul]; by_cases h : coneNorm x = 0
  · rw [h, mul_zero]; exact zero_le
  · rw [inv_mul_cancel₀ h]
private theorem smul_inv_smul_coneNorm {C : Type*} [Order.PositiveCone C] (x : C) :
    coneNorm x • ((coneNorm x)⁻¹ • x) = x := by
  by_cases h : x = 0
  · subst h; simp only [Order.coneNorm_zero, zero_smul]
  · rw [smul_smul, mul_inv_cancel₀ (Order.coneNorm_pos_iff.mpr h).ne', one_smul]

/-! ### 1. Limit Preservation and Left Adjoint for `linHomFunctor` -/

section LimitPreservation
variable {Ctx : MeasurabilityBase.{u}}

private noncomputable def linHomPiInvVal (C : IntegrableCone Ctx) {I : Type u}
    (D : I → IntegrableCone Ctx) (f : conePiIntegrableCone fun i ↦ linHomIntegrableCone C (D i))
    (x : C) : Order.ConePi fun i : I ↦ (D i : Type u) :=
  Order.ConePi.mk' (fun i ↦ toILinT (f.toFun i) x) ⟨coneNorm f * coneNorm x, fun i ↦
    ((toILinT (f.toFun i)).coneNorm_apply_le x).trans
      (mul_le_mul_of_nonneg_right (Order.ConePi.coneNorm_apply_le f i) zero_le)⟩
private theorem linHomPiInvVal_toFun (C : IntegrableCone Ctx) {I : Type u}
    (D : I → IntegrableCone Ctx) (f : conePiIntegrableCone fun i ↦ linHomIntegrableCone C (D i))
    (x : C) (i : I) : (linHomPiInvVal C D f x).toFun i = toILinT (f.toFun i) x :=
  Order.ConePi.mk'_toFun _ _ i
private noncomputable def linHomPiInvFun (C : IntegrableCone Ctx) {I : Type u}
    (D : I → IntegrableCone Ctx) (f : conePiIntegrableCone fun i ↦ linHomIntegrableCone C (D i)) :
    IntegrableLinearMap C (conePiIntegrableCone D) where
  toFun := linHomPiInvVal C D f
  map_add' x y := Order.ConePi.ext (funext fun i ↦ (linHomPiInvVal_toFun C D f (x + y) i).trans <|
    ((toILinT (f.toFun i)).map_add x y).trans <|
      congrArg₂ (· + ·) (linHomPiInvVal_toFun C D f x i).symm (linHomPiInvVal_toFun C D f y i).symm)
  map_smul' a x := Order.ConePi.ext (funext fun i ↦ (linHomPiInvVal_toFun C D f (a • x) i).trans <|
    ((toILinT (f.toFun i)).map_smul a x).trans <|
      congrArg (a • ·) (linHomPiInvVal_toFun C D f x i).symm)
  omegaContinuous' := Order.isOmegaContinuous_iff_isLUB.mpr fun _ _ hu hx ↦
    (Order.ConePi.isLUB_iff (P := fun i ↦ (D i : Type u))).mpr fun i ↦ by
      simp only [linHomPiInvVal_toFun]
      exact Order.isOmegaContinuous_iff_isLUB.mp (toILinT (f.toFun i)).omegaContinuous hu hx
  map_measurablePath' X γ hγ := by
    let γ' : MeasurablePath C.toMeasurableCone X := ⟨γ, hγ⟩; rw [isMeasurablePath_iff]
    refine ⟨Order.isConeBounded_iff.mpr ⟨coneNorm f * γ'.pathNorm, fun _ ⟨r, hr⟩ ↦ hr ▸
      (Order.ConePi.coneNorm_le_iff _ _).mpr fun i ↦ by
        change coneNorm ((linHomPiInvVal C D f (γ r)).toFun i) ≤ _; rw [linHomPiInvVal_toFun]
        exact ((toILinT (f.toFun i)).coneNorm_apply_le (γ r)).trans <| mul_le_mul
          (Order.ConePi.coneNorm_apply_le f i) (γ'.coneNorm_apply_le_pathNorm r) zero_le zero_le⟩,
      fun Y p hp ↦ ?_⟩
    change p ∈ (conePiMeasurabilityStructure fun j ↦ (D j).toMeasurableCone).tests Y at hp
    rw [conePiMeasurabilityStructure_tests] at hp; rcases hp with ⟨i, m, hm, rfl⟩
    exact Eq.mp (congrArg Measurable (funext fun q ↦
      (congrArg (m q.1) (linHomPiInvVal_toFun C D f (γ q.2) i)).symm.trans
        (conePiTest_apply (fun j ↦ (D j).toMeasurableCone) i m q.1 _).symm))
      (((toILinT (f.toFun i)).map_isMeasurablePath hγ).measurable_pair hm)
  map_coneIntegral' X β μ _ := Order.ConePi.ext (funext fun i ↦ by
    rw [conePiIntegrableCone_coneIntegral_apply D _ μ i]
    change (linHomPiInvVal C D f (C.coneIntegral β μ)).toFun i = _
    rw [linHomPiInvVal_toFun, (toILinT (f.toFun i)).map_coneIntegral β μ]
    exact congrArg (fun ξ ↦ (D i).coneIntegral ξ μ) (MeasurablePath.ext fun r ↦
      (linHomPiInvVal_toFun C D f (β r) i).symm.trans
        (conePiProjMeasurableHom_apply (fun j ↦ (D j).toMeasurableCone) i _).symm))
private theorem coneNorm_linHomPiInvFun_le (C : IntegrableCone Ctx) {I : Type u}
    (D : I → IntegrableCone Ctx) (f : conePiIntegrableCone fun i ↦ linHomIntegrableCone C (D i)) :
    coneNorm (linHomPiInvFun C D f) ≤ coneNorm f :=
  IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun x hx ↦
    (Order.ConePi.coneNorm_le_iff _ _).mpr fun i ↦ by
      change coneNorm ((linHomPiInvVal C D f x).toFun i) ≤ coneNorm f; rw [linHomPiInvVal_toFun]
      exact ((toILinT (f.toFun i)).coneNorm_apply_le x).trans <|
        (mul_le_mul_of_nonneg_right (Order.ConePi.coneNorm_apply_le f i) zero_le).trans <|
          (mul_le_mul_of_nonneg_left (Order.mem_unitBall_iff.mp hx) zero_le).trans_eq (mul_one _)

/-- Canonical product-preservation isomorphism
`linHomIntegrableCone C (conePiIntegrableCone D) ≅
conePiIntegrableCone (fun i ↦ linHomIntegrableCone C (D i))` in `IntegrableCone Ctx`. -/
noncomputable def linHomPiIso (C : IntegrableCone Ctx) {I : Type u} (D : I → IntegrableCone Ctx) :
    linHomIntegrableCone C (conePiIntegrableCone D) ≅
      conePiIntegrableCone fun i ↦ linHomIntegrableCone C (D i) where
  hom := conePiLift fun i ↦ (linHomFunctor C).map (conePiProj D i)
  inv :=
    { toFun := linHomPiInvFun C D
      map_add' := fun _ _ ↦ IntegrableLinearMap.ext fun _ ↦ Order.ConePi.ext (funext fun _ ↦ by
        change (linHomPiInvVal C D _ _).toFun _ =
          (linHomPiInvVal C D _ _).toFun _ + (linHomPiInvVal C D _ _).toFun _
        simp only [linHomPiInvVal_toFun]; rfl)
      map_smul' := fun _ _ ↦ IntegrableLinearMap.ext fun _ ↦ Order.ConePi.ext (funext fun _ ↦ by
        change (linHomPiInvVal C D _ _).toFun _ = _ • (linHomPiInvVal C D _ _).toFun _
        simp only [linHomPiInvVal_toFun]; rfl)
      omegaContinuous' := Order.isOmegaContinuous_iff_isLUB.mpr fun u f hu hf ↦ by
        have hmono : Monotone fun n ↦ linHomPiInvFun C D (u n) := fun _ _ hmn x i ↦ by
          change (linHomPiInvVal C D (u _) x).toFun i ≤ (linHomPiInvVal C D (u _) x).toFun i
          simp only [linHomPiInvVal_toFun]; exact hu hmn i x
        refine (IntegrableLinearMap.isLUB_iff hmono).mpr fun x ↦
          (Order.ConePi.isLUB_iff (P := fun i ↦ (D i : Type u))).mpr fun i ↦ by
            change IsLUB (Set.range fun n ↦ (linHomPiInvVal C D (u n) x).toFun i)
              ((linHomPiInvVal C D f x).toFun i); simp only [linHomPiInvVal_toFun]
            exact (IntegrableLinearMap.isLUB_iff (fun _ _ hmn y ↦ hu hmn i y)).mp
              ((Order.ConePi.isLUB_iff
                (P := fun j ↦ (linHomIntegrableCone C (D j) : Type u))).mp hf i) x
      coneNorm_le' := coneNorm_linHomPiInvFun_le C D
      map_measurablePath' := fun X η hη ↦ by
        let η' : MeasurablePath (conePiIntegrableCone fun i ↦
            linHomIntegrableCone C (D i)).toMeasurableCone X := ⟨η, hη⟩
        refine isMeasurablePath_linHom_iff.mpr ⟨Order.isConeBounded_iff.mpr ⟨η'.pathNorm,
          fun _ ⟨r, hr⟩ ↦ hr ▸ (coneNorm_linHomPiInvFun_le C D (η r)).trans
            (η'.coneNorm_apply_le_pathNorm r)⟩, fun Y γ p hp ↦ ?_⟩
        change p ∈ (conePiMeasurabilityStructure fun j ↦ (D j).toMeasurableCone).tests Y at hp
        rw [conePiMeasurabilityStructure_tests] at hp; rcases hp with ⟨i, m, hm, rfl⟩
        have hηi := (conePiProj (fun j ↦ linHomIntegrableCone C (D j)) i).map_isMeasurablePath hη
        exact Eq.mp (congrArg Measurable (funext fun q ↦
          (congrArg (m q.1) ((linHomPiInvVal_toFun C D (η q.2) (γ q.1) i).trans <|
            congrArg (fun g : IntegrableLinearMap C (D i) ↦ g (γ q.1))
              (conePiProj_apply (fun j ↦ linHomIntegrableCone C (D j)) i _).symm)).symm.trans
          (conePiTest_apply (fun j ↦ (D j).toMeasurableCone) i m q.1 _).symm))
          ((isMeasurablePath_linHom_iff.mp hηi).2 Y γ m hm)
      map_coneIntegral' := fun X η μ _ ↦ IntegrableLinearMap.ext fun x ↦
        Order.ConePi.ext (funext fun i ↦ by
          rw [linHomIntegrableCone_coneIntegral_coe_apply, conePiIntegrableCone_coneIntegral_apply]
          change (linHomPiInvVal C D _ x).toFun i = _
          rw [linHomPiInvVal_toFun, conePiIntegrableCone_coneIntegral_apply
            (fun j ↦ linHomIntegrableCone C (D j)) η μ i,
              linHomIntegrableCone_coneIntegral_coe_apply]
          exact congrArg (fun ξ ↦ (D i).coneIntegral ξ μ) (MeasurablePath.ext fun r ↦
            (congrArg (fun g : IntegrableLinearMap C (D i) ↦ g x) (conePiProjMeasurableHom_apply
              (fun j ↦ (linHomIntegrableCone C (D j)).toMeasurableCone) i (η r))).trans <|
              (linHomPiInvVal_toFun C D (η r) x i).symm.trans
                (conePiProjMeasurableHom_apply (fun j ↦ (D j).toMeasurableCone) i _).symm)) }
  hom_inv_id := IntegrableCone.hom_ext fun f ↦ IntegrableLinearMap.ext fun x ↦
    Order.ConePi.ext (funext fun i ↦ by
      change (linHomPiInvVal C D _ x).toFun i = (toILinT f x).toFun i; rw [linHomPiInvVal_toFun]
      exact (congrArg (fun g : IntegrableLinearMap C (D i) ↦ g x) (conePiLift_apply _ f i)).trans <|
        (linHomMap_apply (IntegrableConeHom.id C) (conePiProj D i) f x).trans
          (conePiProj_apply D i (toILinT f x)))
  inv_hom_id := IntegrableCone.hom_ext fun f ↦ Order.ConePi.ext (funext fun i ↦
    IntegrableLinearMap.ext fun x ↦
      (congrArg (fun g : IntegrableLinearMap C (D i) ↦ g x)
        (conePiLift_apply (fun j ↦ (linHomFunctor C).map (conePiProj D j)) _ i)).trans <|
        (linHomMap_apply (IntegrableConeHom.id C) (conePiProj D i) _ x).trans <|
          (conePiProj_apply D i _).trans (linHomPiInvVal_toFun C D f x i))

/-- Inverse evaluation of `MeasureTheory.linHomPiIso`. -/
theorem linHomPiIso_inv_apply (C : IntegrableCone Ctx) {I : Type u}
    (D : I → IntegrableCone Ctx) (f : conePiIntegrableCone fun i ↦ linHomIntegrableCone C (D i))
    (x : C) (i : I) :
    (DFunLike.coe (F := IntegrableLinearMap C (conePiIntegrableCone D))
      (DFunLike.coe (F := IntegrableConeHom
        (conePiIntegrableCone fun j ↦ linHomIntegrableCone C (D j))
        (linHomIntegrableCone C (conePiIntegrableCone D))) (linHomPiIso C D).inv f) x).toFun i =
      DFunLike.coe (F := IntegrableLinearMap C (D i)) (f.toFun i) x := by
  unfold linHomPiIso; exact linHomPiInvVal_toFun C D f x i

private noncomputable def linHomEqVal (C : IntegrableCone Ctx) {D₁ D₂ H : IntegrableCone Ctx}
    (f g : D₁ ⟶ D₂) (h : H ⟶ linHomIntegrableCone C D₁)
    (hh : h ≫ (linHomFunctor C).map f = h ≫ (linHomFunctor C).map g) (z : H) (x : C) :
    Order.ConeEqualizer f.toConeHom g.toConeHom :=
  ⟨toILinT (toIHomT h z) x, (linHomMap_apply (IntegrableConeHom.id C) f _ x).symm.trans <|
    (DFunLike.congr_fun (F := IntegrableLinearMap C D₂)
      (DFunLike.congr_fun (F := IntegrableConeHom H (linHomIntegrableCone C D₂)) hh z) x).trans
      (linHomMap_apply (IntegrableConeHom.id C) g _ x)⟩
private noncomputable def linHomEqualizerLiftFun (C : IntegrableCone Ctx)
    {D₁ D₂ H : IntegrableCone Ctx} (f g : D₁ ⟶ D₂) (h : H ⟶ linHomIntegrableCone C D₁)
    (hh : h ≫ (linHomFunctor C).map f = h ≫ (linHomFunctor C).map g) (z : H) :
    IntegrableLinearMap C (coneEqualizerIntegrableCone f g) where
  toFun := linHomEqVal C f g h hh z
  map_add' x y := Order.ConeEqualizer.ext ((toILinT (toIHomT h z)).map_add x y)
  map_smul' a x := Order.ConeEqualizer.ext ((toILinT (toIHomT h z)).map_smul a x)
  omegaContinuous' := Order.isOmegaContinuous_iff_isLUB.mpr fun _ _ hu hx ↦
    (Order.ConeEqualizer.isLUB_iff (f := f.toConeHom) (g := g.toConeHom) fun _ _ hmn ↦
      Order.ConeEqualizer.incl_reflects_le ((toILinT (toIHomT h z)).monotone (hu hmn))).mpr
      (Order.isOmegaContinuous_iff_isLUB.mp (toILinT (toIHomT h z)).omegaContinuous hu hx)
  map_measurablePath' X γ hγ := by
    rw [isMeasurablePath_iff]; have hmap := (toILinT (toIHomT h z)).map_isMeasurablePath hγ
    refine ⟨?_, fun Y p hp ↦ ?_⟩
    · rcases Order.isConeBounded_iff.mp hmap.isConeBounded with ⟨c, hc⟩
      exact Order.isConeBounded_iff.mpr ⟨c, fun _ ⟨r, hr⟩ ↦
        hr ▸ (Order.ConeEqualizer.coneNorm_eq _).trans_le (hc _ ⟨r, rfl⟩)⟩
    · change p ∈ (coneEqualizerMeasurabilityStructure f.toMeasurableConeHom
        g.toMeasurableConeHom).tests Y at hp
      rw [coneEqualizerMeasurabilityStructure_tests] at hp; rcases hp with ⟨m, hm, rfl⟩
      exact Eq.mp (congrArg Measurable (funext fun q ↦ (coneEqualizerTest_apply _ _ m q.1 _).symm))
        (hmap.measurable_pair hm)
  map_coneIntegral' X β μ _ := Order.ConeEqualizer.ext <| by
    rw [coneEqualizerIntegrableCone_coneIntegral_val f g _ μ]
    exact ((toILinT (toIHomT h z)).map_coneIntegral β μ).trans <|
      congrArg (fun ξ ↦ D₁.coneIntegral ξ μ) (MeasurablePath.ext fun r ↦
        (coneEqualizerInclMeasurableHom_apply f.toMeasurableConeHom g.toMeasurableConeHom
          (linHomEqVal C f g h hh z (β r))).symm)
private theorem coneNorm_linHomEqualizerLiftFun_le (C : IntegrableCone Ctx)
    {D₁ D₂ H : IntegrableCone Ctx} (f g : D₁ ⟶ D₂) (h : H ⟶ linHomIntegrableCone C D₁)
    (hh : h ≫ (linHomFunctor C).map f = h ≫ (linHomFunctor C).map g) (z : H) :
    coneNorm (linHomEqualizerLiftFun C f g h hh z) ≤ coneNorm z :=
  (IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun x hx ↦
    (Order.ConeEqualizer.coneNorm_eq _).trans_le <| ((toILinT (toIHomT h z)).coneNorm_apply_le x
      ).trans <| (mul_le_mul_of_nonneg_left (Order.mem_unitBall_iff.mp hx) zero_le).trans_eq
      (mul_one _)).trans ((toIHomT h).coneNorm_le z)
private noncomputable def linHomEqualizerLift (C : IntegrableCone Ctx)
    {D₁ D₂ H : IntegrableCone Ctx} (f g : D₁ ⟶ D₂) (h : H ⟶ linHomIntegrableCone C D₁)
    (hh : h ≫ (linHomFunctor C).map f = h ≫ (linHomFunctor C).map g) :
    H ⟶ linHomIntegrableCone C (coneEqualizerIntegrableCone f g) where
  toFun := linHomEqualizerLiftFun C f g h hh
  map_add' z₁ z₂ := IntegrableLinearMap.ext fun x ↦ Order.ConeEqualizer.ext <|
    DFunLike.congr_fun (F := IntegrableLinearMap C D₁) ((toIHomT h).map_add z₁ z₂) x
  map_smul' a z := IntegrableLinearMap.ext fun x ↦ Order.ConeEqualizer.ext <|
    DFunLike.congr_fun (F := IntegrableLinearMap C D₁) ((toIHomT h).map_smul a z) x
  omegaContinuous' := Order.isOmegaContinuous_iff_isLUB.mpr fun u z hu hz ↦ by
    have hmono : Monotone fun n ↦ linHomEqualizerLiftFun C f g h hh (u n) :=
      fun _ _ hmn x ↦ Order.ConeEqualizer.incl_reflects_le (((toIHomT h).monotone (hu hmn)) x)
    refine (IntegrableLinearMap.isLUB_iff hmono).mpr fun x ↦
      (Order.ConeEqualizer.isLUB_iff (f := f.toConeHom) (g := g.toConeHom)
        fun _ _ hmn ↦ hmono hmn x).mpr <|
      (IntegrableLinearMap.isLUB_iff (fun _ _ hmn ↦ (toIHomT h).monotone (hu hmn))).mp
        (Order.isOmegaContinuous_iff_isLUB.mp (toIHomT h).omegaContinuous hu hz) x
  coneNorm_le' := coneNorm_linHomEqualizerLiftFun_le C f g h hh
  map_measurablePath' X γ hγ := by
    let γ' : MeasurablePath H.toMeasurableCone X := ⟨γ, hγ⟩
    refine isMeasurablePath_linHom_iff.mpr ⟨Order.isConeBounded_iff.mpr ⟨γ'.pathNorm,
      fun _ ⟨r, hr⟩ ↦ hr ▸ (coneNorm_linHomEqualizerLiftFun_le C f g h hh (γ r)).trans
        (γ'.coneNorm_apply_le_pathNorm r)⟩, fun Y β p hp ↦ ?_⟩
    change p ∈ (coneEqualizerMeasurabilityStructure f.toMeasurableConeHom
      g.toMeasurableConeHom).tests Y at hp
    rw [coneEqualizerMeasurabilityStructure_tests] at hp; rcases hp with ⟨m, hm, rfl⟩
    exact Eq.mp (congrArg Measurable (funext fun q ↦ (coneEqualizerTest_apply _ _ m q.1 _).symm))
      ((isMeasurablePath_linHom_iff.mp ((toIHomT h).map_isMeasurablePath hγ)).2 Y β m hm)
  map_coneIntegral' X β μ _ := IntegrableLinearMap.ext fun x ↦ Order.ConeEqualizer.ext <| by
    rw [linHomIntegrableCone_coneIntegral_coe_apply, coneEqualizerIntegrableCone_coneIntegral_val]
    change toILinT (toIHomT h (H.coneIntegral β μ)) x = _
    rw [(toIHomT h).map_coneIntegral β μ, linHomIntegrableCone_coneIntegral_coe_apply]
    exact congrArg (fun ξ ↦ D₁.coneIntegral ξ μ) (MeasurablePath.ext fun r ↦
      (coneEqualizerInclMeasurableHom_apply f.toMeasurableConeHom g.toMeasurableConeHom
        (linHomEqVal C f g h hh (β r) x)).symm)

/-- For each `I : Type u`, `linHomFunctor C` preserves products of shape `Discrete I`. -/
instance instPreservesProductsOfShapeLinHomFunctor (C : IntegrableCone Ctx) (I : Type u) :
    PreservesLimitsOfShape (Discrete I) (linHomFunctor C) := by
  have : ∀ D : I → IntegrableCone Ctx, PreservesLimit (Discrete.functor D) (linHomFunctor C) :=
    fun D ↦ preservesLimit_of_preserves_limit_cone
      (Fan.IsLimit.mk (Fan.mk (conePiIntegrableCone D) (conePiProj D)) (fun s ↦ conePiLift s.proj)
        (fun s i ↦ IntegrableConeHom.ext fun x ↦
          (conePiProj_apply D i _).trans (conePiLift_apply s.proj x i))
        (fun s m hm ↦ IntegrableConeHom.ext fun x ↦ Order.ConePi.ext (funext fun i ↦
          (conePiProj_apply D i _).symm.trans <|
            (DFunLike.congr_fun (F := IntegrableConeHom s.pt (D i)) (hm i) x).trans
              (conePiLift_apply s.proj x i).symm))) <|
      (isLimitMapConeFanMkEquiv (linHomFunctor C) (f := D) (conePiProj D)).symm <|
      Fan.IsLimit.mk _ (fun s ↦ conePiLift s.proj ≫ (linHomPiIso C D).inv)
        (fun s i ↦ IntegrableCone.hom_ext fun z ↦ IntegrableLinearMap.ext fun x ↦
          (linHomMap_apply (IntegrableConeHom.id C) (conePiProj D i) _ x).trans <|
            (conePiProj_apply D i _).trans <| (linHomPiIso_inv_apply C D _ x i).trans <|
              congrArg (fun g : IntegrableLinearMap C (D i) ↦ g x) (conePiLift_apply s.proj z i))
        (fun s m hm ↦ IntegrableCone.hom_ext fun z ↦ IntegrableLinearMap.ext fun x ↦
          Order.ConePi.ext (funext fun i ↦
            ((linHomMap_apply (IntegrableConeHom.id C) (conePiProj D i) _ x).trans
              (conePiProj_apply D i _)).symm.trans <|
              (DFunLike.congr_fun (F := IntegrableLinearMap C (D i))
                (DFunLike.congr_fun (F := IntegrableConeHom s.pt _) (hm i) z) x).trans <|
                (congrArg (fun g : IntegrableLinearMap C (D i) ↦ g x)
                  (conePiLift_apply s.proj z i).symm).trans
                  (linHomPiIso_inv_apply C D _ x i).symm))
  exact preservesLimitsOfShape_of_discrete (linHomFunctor C)

/-- `linHomFunctor C` preserves equalizers. -/
instance instPreservesEqualizersLinHomFunctor (C : IntegrableCone Ctx) :
    PreservesLimitsOfShape WalkingParallelPair (linHomFunctor C) := by
  refine ⟨fun {K} ↦ ?_⟩
  let f : K.obj .zero ⟶ K.obj .one := K.map WalkingParallelPairHom.left
  let g : K.obj .zero ⟶ K.obj .one := K.map WalkingParallelPairHom.right
  have hw : coneEqualizerIncl f g ≫ f = coneEqualizerIncl f g ≫ g := IntegrableConeHom.ext fun x ↦
    (congrArg (toIHomT f) (coneEqualizerIncl_apply f g x)).trans <|
      x.eq'.trans (congrArg (toIHomT g) (coneEqualizerIncl_apply f g x)).symm
  have : PreservesLimit (parallelPair f g) (linHomFunctor C) :=
    preservesLimit_of_preserves_limit_cone
      (Fork.IsLimit.mk (Fork.ofι (P := coneEqualizerIntegrableCone f g) (coneEqualizerIncl f g) hw)
        (fun s ↦ coneEqualizerLift s.ι s.condition)
        (fun s ↦ IntegrableConeHom.ext fun x ↦
          (coneEqualizerIncl_apply f g _).trans (coneEqualizerLift_apply s.ι s.condition x))
        (fun s m hm ↦ IntegrableConeHom.ext fun x ↦ Order.ConeEqualizer.ext <|
          (coneEqualizerIncl_apply f g _).symm.trans <|
            (DFunLike.congr_fun (F := IntegrableConeHom s.pt _) hm x).trans
              (coneEqualizerLift_apply s.ι s.condition x).symm)) <|
      (isLimitMapConeForkEquiv (linHomFunctor C) hw).symm <|
      Fork.IsLimit.mk _ (fun s ↦ linHomEqualizerLift C f g s.ι s.condition)
        (fun s ↦ IntegrableCone.hom_ext fun z ↦ IntegrableLinearMap.ext fun x ↦
          (linHomMap_apply (IntegrableConeHom.id C) (coneEqualizerIncl f g) _ x).trans
            (coneEqualizerIncl_apply f g _))
        (fun s m hm ↦ IntegrableCone.hom_ext fun z ↦ IntegrableLinearMap.ext fun x ↦
          Order.ConeEqualizer.ext <|
            ((linHomMap_apply (IntegrableConeHom.id C) (coneEqualizerIncl f g) _ x).trans
              (coneEqualizerIncl_apply f g _)).symm.trans <|
              DFunLike.congr_fun (F := IntegrableLinearMap C _)
                (DFunLike.congr_fun (F := IntegrableConeHom s.pt _) hm z) x)
  exact preservesLimit_of_iso_diagram (linHomFunctor C) (diagramIsoParallelPair K).symm

/-- For every integrable cone `C`, `linHomFunctor C` preserves all small limits. -/
instance instPreservesLimitsLinHomFunctor (C : IntegrableCone Ctx) :
    PreservesLimitsOfSize.{u, u} (linHomFunctor C) :=
  preservesLimits_of_preservesEqualizers_and_products (linHomFunctor C)

/-- For every integrable cone `C`, `linHomFunctor C` is a right adjoint. -/
instance instIsRightAdjointLinHomFunctor (C : IntegrableCone Ctx) :
    (linHomFunctor C).IsRightAdjoint :=
  isRightAdjoint_of_preservesLimits_integrableCone (linHomFunctor C)

end LimitPreservation

/-! ### 2. Tensor Product Bifunctor, Adjunction, and Pure Tensors -/

section TensorBifunctor
variable {Ctx : MeasurabilityBase.{u}}

/-- The left adjoint `(-) ⊗ C` of `linHomFunctor C`. -/
@[expose] noncomputable def coneTensorRight (C : IntegrableCone Ctx) :
    IntegrableCone Ctx ⥤ IntegrableCone Ctx := (linHomFunctor C).leftAdjoint

/-- The adjunction `coneTensorRight C ⊣ linHomFunctor C`. -/
noncomputable def coneTensorRightAdj (C : IntegrableCone Ctx) :
    coneTensorRight C ⊣ linHomFunctor C := Adjunction.ofIsRightAdjoint (linHomFunctor C)

/-- The tensor product object `B ⊗ C` of two integrable cones `B` and `C`. -/
@[expose] noncomputable def coneTensorObj (B C : IntegrableCone Ctx) : IntegrableCone Ctx :=
  (coneTensorRight C).obj B

/-- The adjunction bijection `(coneTensorObj B C ⟶ D) ≃ (B ⟶ linHomIntegrableCone C D)`. -/
noncomputable def coneTensorHomEquiv (B C D : IntegrableCone Ctx) :
    (coneTensorObj B C ⟶ D) ≃ (B ⟶ linHomIntegrableCone C D) := (coneTensorRightAdj C).homEquiv B D

/-- Universal bilinear morphism `Tensor_{B,C} : B ⟶ linHomIntegrableCone C (coneTensorObj B C)`. -/
noncomputable def coneTensorHom (B C : IntegrableCone Ctx) :
    B ⟶ linHomIntegrableCone C (coneTensorObj B C) := coneTensorHomEquiv B C _ (𝟙 _)

/-- Pure tensor `x ⊗ y` in `coneTensorObj B C` for `x : B` and `y : C`. -/
noncomputable def pureTensor {B C : IntegrableCone Ctx} (x : B) (y : C) : coneTensorObj B C :=
  DFunLike.coe (F := IntegrableLinearMap C (coneTensorObj B C))
    (DFunLike.coe (F := IntegrableConeHom B (linHomIntegrableCone C (coneTensorObj B C)))
      (coneTensorHom B C) x) y

/-- `coneTensorHomEquiv` acts by postcomposition with `linHomFunctor C`. -/
theorem coneTensorHomEquiv_eq_comp {B C D : IntegrableCone Ctx} (f : coneTensorObj B C ⟶ D) :
    coneTensorHomEquiv B C D f = coneTensorHom B C ≫ (linHomFunctor C).map f := by
  change (coneTensorRightAdj C).homEquiv B D f = _; conv_lhs => rw [← Category.id_comp f]
  exact (coneTensorRightAdj C).homEquiv_naturality_right (𝟙 _) f

/-- Pointwise evaluation of `coneTensorHomEquiv`: `Φ(f)(x)(y) = f(x ⊗ y)`. -/
theorem coneTensorHomEquiv_apply {B C D : IntegrableCone Ctx} (f : coneTensorObj B C ⟶ D)
    (x : B) (y : C) :
    DFunLike.coe (F := IntegrableLinearMap C D) (DFunLike.coe
      (F := IntegrableConeHom B (linHomIntegrableCone C D)) (coneTensorHomEquiv B C D f) x) y =
      DFunLike.coe (F := IntegrableConeHom (coneTensorObj B C) D) f (pureTensor x y) := by
  rw [coneTensorHomEquiv_eq_comp]; exact linHomMap_apply (IntegrableConeHom.id C) f _ y

/-- Pointwise evaluation of `(coneTensorHomEquiv B C D).symm` on pure tensors. -/
@[simp] theorem coneTensorHomEquiv_symm_pureTensor {B C D : IntegrableCone Ctx}
    (g : B ⟶ linHomIntegrableCone C D) (x : B) (y : C) :
    DFunLike.coe (F := IntegrableConeHom (coneTensorObj B C) D)
      ((coneTensorHomEquiv B C D).symm g) (pureTensor x y) =
      DFunLike.coe (F := IntegrableLinearMap C D)
        (DFunLike.coe (F := IntegrableConeHom B (linHomIntegrableCone C D)) g x) y := by
  have h := coneTensorHomEquiv_apply ((coneTensorHomEquiv B C D).symm g) x y
  rw [(coneTensorHomEquiv B C D).apply_symm_apply] at h; exact h.symm

/-- Left additivity of `pureTensor`. -/
theorem pureTensor_add_left {B C : IntegrableCone Ctx} (x₁ x₂ : B) (y : C) :
    pureTensor (x₁ + x₂) y = pureTensor x₁ y + pureTensor x₂ y :=
  DFunLike.congr_fun (F := IntegrableLinearMap C _) ((toIHomT (coneTensorHom B C)).map_add x₁ x₂) y
/-- Left scalar homogeneity of `pureTensor`. -/
theorem pureTensor_smul_left {B C : IntegrableCone Ctx} (a : ℝ≥0) (x : B) (y : C) :
    pureTensor (a • x) y = a • pureTensor x y :=
  DFunLike.congr_fun (F := IntegrableLinearMap C _) ((toIHomT (coneTensorHom B C)).map_smul a x) y
/-- Right additivity of `pureTensor`. -/
theorem pureTensor_add_right {B C : IntegrableCone Ctx} (x : B) (y₁ y₂ : C) :
    pureTensor x (y₁ + y₂) = pureTensor x y₁ + pureTensor x y₂ :=
  (toILinT (toIHomT (coneTensorHom B C) x)).map_add y₁ y₂
/-- Right scalar homogeneity of `pureTensor`. -/
theorem pureTensor_smul_right {B C : IntegrableCone Ctx} (a : ℝ≥0) (x : B) (y : C) :
    pureTensor x (a • y) = a • pureTensor x y :=
  (toILinT (toIHomT (coneTensorHom B C) x)).map_smul a y
/-- Zero annihilation on the left of `pureTensor`. -/
@[simp] theorem pureTensor_zero_left {B C : IntegrableCone Ctx} (y : C) :
    pureTensor (0 : B) y = 0 :=
  DFunLike.congr_fun (F := IntegrableLinearMap C _) (toIHomT (coneTensorHom B C)).map_zero y
/-- Zero annihilation on the right of `pureTensor`. -/
@[simp] theorem pureTensor_zero_right {B C : IntegrableCone Ctx} (x : B) :
    pureTensor x (0 : C) = 0 := (toILinT (toIHomT (coneTensorHom B C) x)).map_zero
/-- Upper norm bound `coneNorm (pureTensor x y) ≤ coneNorm x * coneNorm y`. -/
theorem coneNorm_pureTensor_le {B C : IntegrableCone Ctx} (x : B) (y : C) :
    coneNorm (pureTensor x y) ≤ coneNorm x * coneNorm y :=
  ((toILinT (toIHomT (coneTensorHom B C) x)).coneNorm_apply_le y).trans
    (mul_le_mul_of_nonneg_right ((toIHomT (coneTensorHom B C)).coneNorm_le x) zero_le)

/-- Morphisms out of `coneTensorObj B C` are uniquely determined by their values on pure tensors. -/
theorem coneTensor_hom_ext {B C D : IntegrableCone Ctx} {f₁ f₂ : coneTensorObj B C ⟶ D}
    (h : ∀ (x : B) (y : C),
      DFunLike.coe (F := IntegrableConeHom (coneTensorObj B C) D) f₁ (pureTensor x y) =
      DFunLike.coe (F := IntegrableConeHom (coneTensorObj B C) D) f₂ (pureTensor x y)) : f₁ = f₂ :=
  (coneTensorHomEquiv B C D).injective <| IntegrableCone.hom_ext fun x ↦
    IntegrableLinearMap.ext fun y ↦ by rw [coneTensorHomEquiv_apply, coneTensorHomEquiv_apply, h]

/-- Integrable linear maps out of `coneTensorObj B C` are uniquely determined on pure tensors. -/
theorem coneTensor_linearMap_ext {B C D : IntegrableCone Ctx}
    {f₁ f₂ : IntegrableLinearMap (coneTensorObj B C) D}
    (h : ∀ (x : B) (y : C), f₁ (pureTensor x y) = f₂ (pureTensor x y)) : f₁ = f₂ := by
  let c : ℝ≥0 := coneNorm f₁ + coneNorm f₂ + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos zero_le one_pos
  have hhom : (c⁻¹ • f₁).toIntegrableConeHom (coneNorm_inv_add_one_smul_le f₁ le_self_add) =
      (c⁻¹ • f₂).toIntegrableConeHom (coneNorm_inv_add_one_smul_le f₂ le_add_self) :=
    coneTensor_hom_ext fun x y ↦ congrArg (c⁻¹ • ·) (h x y)
  refine IntegrableLinearMap.ext fun z ↦ ?_
  simpa only [IntegrableLinearMap.coe_toIntegrableConeHom, IntegrableLinearMap.smul_apply,
    smul_smul, mul_inv_cancel₀ hc.ne', one_smul] using
    congrArg (c • ·) (DFunLike.congr_fun (F := IntegrableConeHom (coneTensorObj B C) D) hhom z)

/-- Functorial action `f ⊗ g : coneTensorObj B₁ C₁ ⟶ coneTensorObj B₂ C₂` on morphisms. -/
noncomputable def coneTensorMap {B₁ B₂ C₁ C₂ : IntegrableCone Ctx}
    (f : B₁ ⟶ B₂) (g : C₁ ⟶ C₂) : coneTensorObj B₁ C₁ ⟶ coneTensorObj B₂ C₂ :=
  (coneTensorHomEquiv B₁ C₁ _).symm (f ≫ coneTensorHom B₂ C₂ ≫ linHomMap g (IntegrableConeHom.id _))

/-- Evaluation of `coneTensorMap f g` on a pure tensor. -/
@[simp] theorem coneTensorMap_pureTensor {B₁ B₂ C₁ C₂ : IntegrableCone Ctx}
    (f : B₁ ⟶ B₂) (g : C₁ ⟶ C₂) (x : B₁) (y : C₁) :
    DFunLike.coe (F := IntegrableConeHom (coneTensorObj B₁ C₁) (coneTensorObj B₂ C₂))
      (coneTensorMap f g) (pureTensor x y) = pureTensor (DFunLike.coe (F := IntegrableConeHom B₁ B₂)
        f x) (DFunLike.coe (F := IntegrableConeHom C₁ C₂) g y) := by
  unfold coneTensorMap; rw [coneTensorHomEquiv_symm_pureTensor]
  exact linHomMap_apply g (IntegrableConeHom.id _) (toIHomT (coneTensorHom B₂ C₂) (toIHomT f x)) y
/-- `coneTensorMap (𝟙 B) (𝟙 C) = 𝟙 (coneTensorObj B C)`. -/
@[simp] theorem coneTensorMap_id (B C : IntegrableCone Ctx) :
    coneTensorMap (𝟙 B) (𝟙 C) = 𝟙 (coneTensorObj B C) :=
  coneTensor_hom_ext fun _ _ ↦ by simp only [coneTensorMap_pureTensor, IntegrableCone.id_coe_apply]
/-- Composition law for `coneTensorMap`. -/
theorem coneTensorMap_comp {B₁ B₂ B₃ C₁ C₂ C₃ : IntegrableCone Ctx}
    (f₁ : B₁ ⟶ B₂) (f₂ : B₂ ⟶ B₃) (g₁ : C₁ ⟶ C₂) (g₂ : C₂ ⟶ C₃) :
    coneTensorMap (f₁ ≫ f₂) (g₁ ≫ g₂) = coneTensorMap f₁ g₁ ≫ coneTensorMap f₂ g₂ :=
  coneTensor_hom_ext fun _ _ ↦ by simp only [coneTensorMap_pureTensor,
    IntegrableCone.comp_coe_apply]

/-- `coneTensorMap f (𝟙 C)` agrees with `(coneTensorRight C).map f`. -/
theorem coneTensorMap_id_right {B₁ B₂ : IntegrableCone Ctx} (f : B₁ ⟶ B₂)
    (C : IntegrableCone Ctx) : coneTensorMap f (𝟙 C) = (coneTensorRight C).map f := by
  apply (coneTensorHomEquiv B₁ C (coneTensorObj B₂ C)).injective
  have h : (coneTensorRightAdj C).homEquiv B₁ _ ((coneTensorRight C).map f) =
      f ≫ coneTensorHom B₂ C := by
    conv_lhs => rw [← Category.comp_id ((coneTensorRight C).map f)]
    exact (coneTensorRightAdj C).homEquiv_naturality_left f (𝟙 _)
  exact (IntegrableCone.hom_ext fun x ↦ IntegrableLinearMap.ext fun y ↦ by
    rw [coneTensorHomEquiv_apply, coneTensorMap_pureTensor, IntegrableCone.id_coe_apply]; rfl
    ).trans h.symm

/-- Naturality of `coneTensorHomEquiv` in the first variable `B`. -/
theorem coneTensorHomEquiv_natural_left {B₁ B₂ C D : IntegrableCone Ctx}
    (f : B₁ ⟶ B₂) (h : coneTensorObj B₂ C ⟶ D) :
    coneTensorHomEquiv B₁ C D (coneTensorMap f (𝟙 C) ≫ h) = f ≫ coneTensorHomEquiv B₂ C D h :=
  IntegrableCone.hom_ext fun x ↦ IntegrableLinearMap.ext fun y ↦ by
    rw [coneTensorHomEquiv_apply, IntegrableCone.comp_coe_apply, coneTensorMap_pureTensor,
      IntegrableCone.id_coe_apply]; exact (coneTensorHomEquiv_apply h (toIHomT f x) y).symm
/-- Naturality of `coneTensorHomEquiv` in the second variable `C`. -/
theorem coneTensorHomEquiv_natural_middle {B C₁ C₂ D : IntegrableCone Ctx}
    (g : C₁ ⟶ C₂) (h : coneTensorObj B C₂ ⟶ D) :
    coneTensorHomEquiv B C₁ D (coneTensorMap (𝟙 B) g ≫ h) =
      coneTensorHomEquiv B C₂ D h ≫ linHomMap g (IntegrableConeHom.id D) :=
  IntegrableCone.hom_ext fun x ↦ IntegrableLinearMap.ext fun y ↦ by
    rw [coneTensorHomEquiv_apply, IntegrableCone.comp_coe_apply, coneTensorMap_pureTensor,
      IntegrableCone.id_coe_apply]
    exact (coneTensorHomEquiv_apply h x (toIHomT g y)).symm.trans
      (linHomMap_apply g (IntegrableConeHom.id D) (toIHomT (coneTensorHomEquiv B C₂ D h) x) y).symm
/-- Naturality of `coneTensorHomEquiv` in the third variable `D`. -/
theorem coneTensorHomEquiv_natural_right {B C D₁ D₂ : IntegrableCone Ctx}
    (h : coneTensorObj B C ⟶ D₁) (k : D₁ ⟶ D₂) :
    coneTensorHomEquiv B C D₂ (h ≫ k) = coneTensorHomEquiv B C D₁ h ≫ (linHomFunctor C).map k :=
  (coneTensorRightAdj C).homEquiv_naturality_right h k

/-- Curried tensor bifunctor `IntegrableCone Ctx ⥤ IntegrableCone Ctx ⥤ IntegrableCone Ctx`. -/
@[expose] noncomputable def coneTensor (Ctx : MeasurabilityBase.{u}) :
    IntegrableCone Ctx ⥤ IntegrableCone Ctx ⥤ IntegrableCone Ctx where
  obj B :=
    { obj := fun C ↦ coneTensorObj B C, map := fun g ↦ coneTensorMap (𝟙 B) g
      map_id := fun C ↦ coneTensorMap_id B C
      map_comp := fun _ _ ↦ by rw [← coneTensorMap_comp, Category.comp_id] }
  map f :=
    { app := fun C ↦ coneTensorMap f (𝟙 C)
      naturality := fun _ _ _ ↦ by
        simp only [← coneTensorMap_comp, Category.id_comp, Category.comp_id] }
  map_id B := NatTrans.ext (funext fun C ↦ coneTensorMap_id B C)
  map_comp _ _ := NatTrans.ext (funext fun _ ↦ by
    dsimp only [NatTrans.comp_app]; rw [← coneTensorMap_comp, Category.comp_id])

/-- Object action of `MeasureTheory.coneTensor`. -/
@[simp] theorem coneTensor_obj_obj (B C : IntegrableCone Ctx) :
    ((coneTensor Ctx).obj B).obj C = coneTensorObj B C := rfl
/-- Right morphism action of `MeasureTheory.coneTensor`. -/
@[simp] theorem coneTensor_obj_map (B : IntegrableCone Ctx) {C₁ C₂ : IntegrableCone Ctx}
    (g : C₁ ⟶ C₂) : ((coneTensor Ctx).obj B).map g = coneTensorMap (𝟙 B) g := rfl
/-- Left morphism action of `MeasureTheory.coneTensor`. -/
@[simp] theorem coneTensor_map_app {B₁ B₂ : IntegrableCone Ctx} (f : B₁ ⟶ B₂)
    (C : IntegrableCone Ctx) : ((coneTensor Ctx).map f).app C = coneTensorMap f (𝟙 C) := rfl

end TensorBifunctor

/-! ### 3. Measurable Paths into `Lin(B ⊗ C, 1)` and Currying Isomorphism -/

section PathAndCurrying
variable {Ctx : MeasurabilityBase.{u}}

private structure TensorUnitPathData (B C : IntegrableCone Ctx) (X : Ctx.Obj) where
  η : Ctx.Carrier X → linHomIntegrableCone (coneTensorObj B C) (unitIntegrableCone Ctx)
  hnorm : ∀ r, coneNorm (η r) ≤ 1
  hmeas : ∀ (Y : Ctx.Obj) (β : MeasurablePath B.toMeasurableCone Y)
    (γ : MeasurablePath C.toMeasurableCone Y), Measurable fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
      Order.ULiftCone.down (toILinT (η p.2) (pureTensor (β p.1) (γ p.1)))
private noncomputable def tensorUnitPathEval {B C : IntegrableCone Ctx} {X : Ctx.Obj}
    (d : TensorUnitPathData B C X) (x : B) (y : C) :
    pathIntegrableCone Ctx X (unitIntegrableCone Ctx) where
  toFun r := toILinT (d.η r) (pureTensor x y)
  isMeasurablePath' := isMeasurablePath_iff.mpr
    ⟨Order.isConeBounded_iff.mpr ⟨coneNorm x * coneNorm y, fun _ ⟨r, hr⟩ ↦ by
      subst hr; exact ((toILinT (d.η r)).coneNorm_apply_le _).trans <|
        (mul_le_mul (d.hnorm r) (coneNorm_pureTensor_le x y) zero_le zero_le).trans_eq (one_mul _)⟩,
      fun Y m hm ↦ by
        rw [mem_unitTests_iff.mp hm]
        exact Eq.mp (congrArg Measurable (funext fun _ ↦ (uliftNNRealEval_apply _).symm))
          (d.hmeas Y (MeasurablePath.const B.toMeasurableCone Y x)
            (MeasurablePath.const C.toMeasurableCone Y y))⟩
private theorem pathNorm_tensorUnitPathEval_le {B C : IntegrableCone Ctx} {X : Ctx.Obj}
    (d : TensorUnitPathData B C X) (x : B) (y : C) :
    (tensorUnitPathEval d x y).pathNorm ≤ coneNorm x * coneNorm y :=
  MeasurablePath.pathNorm_le_of_forall fun r ↦ ((toILinT (d.η r)).coneNorm_apply_le _).trans <|
    (mul_le_mul (d.hnorm r) (coneNorm_pureTensor_le x y) zero_le zero_le).trans_eq (one_mul _)
private noncomputable def tensorUnitLinMap {B C : IntegrableCone Ctx} {X : Ctx.Obj}
    (d : TensorUnitPathData B C X) (x : B) :
    IntegrableLinearMap C (pathIntegrableCone Ctx X (unitIntegrableCone Ctx)) where
  toFun y := tensorUnitPathEval d x y
  map_add' y₁ y₂ := MeasurablePath.ext fun r ↦ by
    change toILinT (d.η r) (pureTensor x (y₁ + y₂)) = _
    rw [pureTensor_add_right, (toILinT (d.η r)).map_add]; rfl
  map_smul' a y := MeasurablePath.ext fun r ↦ by
    change toILinT (d.η r) (pureTensor x (a • y)) = _
    rw [pureTensor_smul_right, (toILinT (d.η r)).map_smul]; rfl
  omegaContinuous' := Order.isOmegaContinuous_iff_isLUB.mpr fun _ _ hu hy ↦
    (MeasurablePath.isLUB_iff fun _ _ hmn r ↦ (toILinT (d.η r)).monotone
      ((toILinT (toIHomT (coneTensorHom B C) x)).monotone (hu hmn))).mpr fun r ↦
      Order.isOmegaContinuous_iff_isLUB.mp ((toILinT (d.η r)).omegaContinuous.comp
        (toILinT (toIHomT (coneTensorHom B C) x)).omegaContinuous) hu hy
  map_measurablePath' Y γ hγ := by
    let γ' : MeasurablePath C.toMeasurableCone Y := ⟨γ, hγ⟩; rw [isMeasurablePath_iff]
    refine ⟨Order.isConeBounded_iff.mpr ⟨coneNorm x * γ'.pathNorm, fun _ ⟨s, hs⟩ ↦ by
      subst hs; exact (MeasurablePath.coneNorm_eq _).le.trans <|
        (pathNorm_tensorUnitPathEval_le d x (γ s)).trans
          (mul_le_mul_of_nonneg_left (γ'.coneNorm_apply_le_pathNorm s) zero_le)⟩, fun Z p hp ↦ ?_⟩
    change p ∈ (pathMeasurableCone Ctx X (unitIntegrableCone Ctx).toMeasurableCone).ms.tests Z at hp
    rw [pathMeasurableCone_tests] at hp; rcases hp with ⟨φ, hφ, m, hm, rfl⟩
    have hm' := mem_unitTests_iff.mp hm
    exact Eq.mp (congrArg Measurable (funext fun q ↦ ((pathTest_apply φ hφ m hm q.1 _).trans <|
        by rw [hm']; exact uliftNNRealEval_apply _).symm))
      ((d.hmeas Y (MeasurablePath.const B.toMeasurableCone Y x) γ').comp
        (measurable_snd.prodMk (hφ.comp measurable_fst)))
  map_coneIntegral' Y β μ _ := MeasurablePath.ext fun r ↦ by
    change toILinT (d.η r) ((toILinT (toIHomT (coneTensorHom B C) x)) (C.coneIntegral β μ)) = _
    rw [(toILinT (toIHomT (coneTensorHom B C) x)).map_coneIntegral β μ,
      (toILinT (d.η r)).map_coneIntegral _ μ]
    exact (congrArg (fun ξ ↦ (unitIntegrableCone Ctx).coneIntegral ξ μ)
      (MeasurablePath.ext fun s ↦ by
        refine (IntegrableLinearMap.mapPath_apply _ _ s).trans <|
          (congrArg (toILinT (d.η r)) (IntegrableLinearMap.mapPath_apply _ _ s)).trans ?_
        symm; exact (MeasurablePath.evalAt_apply r _ s).trans rfl)).trans
      (pathIntegrableCone_coneIntegral_apply Ctx X (unitIntegrableCone Ctx) _ μ r).symm
private theorem coneNorm_tensorUnitLinMap_le {B C : IntegrableCone Ctx} {X : Ctx.Obj}
    (d : TensorUnitPathData B C X) (x : B) : coneNorm (tensorUnitLinMap d x) ≤ coneNorm x :=
  IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun y hy ↦
    (MeasurablePath.coneNorm_eq _).le.trans <| (pathNorm_tensorUnitPathEval_le d x y).trans <|
      (mul_le_mul_of_nonneg_left (Order.mem_unitBall_iff.mp hy) zero_le).trans_eq (mul_one _)
private noncomputable def tensorUnitBilinHom {B C : IntegrableCone Ctx} {X : Ctx.Obj}
    (d : TensorUnitPathData B C X) :
    B ⟶ linHomIntegrableCone C (pathIntegrableCone Ctx X (unitIntegrableCone Ctx)) where
  toFun := tensorUnitLinMap d
  map_add' x₁ x₂ := IntegrableLinearMap.ext fun y ↦ MeasurablePath.ext fun r ↦ by
    change toILinT (d.η r) (pureTensor (x₁ + x₂) y) = _
    rw [pureTensor_add_left, (toILinT (d.η r)).map_add]; rfl
  map_smul' a x := IntegrableLinearMap.ext fun y ↦ MeasurablePath.ext fun r ↦ by
    change toILinT (d.η r) (pureTensor (a • x) y) = _
    rw [pureTensor_smul_left, (toILinT (d.η r)).map_smul]; rfl
  omegaContinuous' := Order.isOmegaContinuous_iff_isLUB.mpr fun u x hu hx ↦ by
    have hmono : Monotone fun n ↦ tensorUnitLinMap d (u n) := fun _ _ hmn y r ↦
      (toILinT (d.η r)).monotone (((toIHomT (coneTensorHom B C)).monotone (hu hmn)) y)
    refine (IntegrableLinearMap.isLUB_iff hmono).mpr fun y ↦
      (MeasurablePath.isLUB_iff fun _ _ hmn r ↦ hmono hmn y r).mpr fun r ↦ ?_
    have hmt : Monotone fun n ↦ toILinT (toIHomT (coneTensorHom B C) (u n)) :=
      fun _ _ hmn ↦ (toIHomT (coneTensorHom B C)).monotone (hu hmn)
    exact Order.isOmegaContinuous_iff_isLUB.mp (toILinT (d.η r)).omegaContinuous
      (fun _ _ hmn ↦ hmt hmn y) ((IntegrableLinearMap.isLUB_iff hmt).mp
        (Order.isOmegaContinuous_iff_isLUB.mp (toIHomT (coneTensorHom B C)).omegaContinuous
          hu hx) y)
  coneNorm_le' := coneNorm_tensorUnitLinMap_le d
  map_measurablePath' Z β hβ := by
    let β' : MeasurablePath B.toMeasurableCone Z := ⟨β, hβ⟩
    refine isMeasurablePath_linHom_iff.mpr ⟨Order.isConeBounded_iff.mpr ⟨β'.pathNorm,
      fun _ ⟨r, hr⟩ ↦ hr ▸ (coneNorm_tensorUnitLinMap_le d (β r)).trans
        (β'.coneNorm_apply_le_pathNorm r)⟩, fun Y γ p hp ↦ ?_⟩
    change p ∈ (pathMeasurableCone Ctx X (unitIntegrableCone Ctx).toMeasurableCone).ms.tests Y at hp
    rw [pathMeasurableCone_tests] at hp; rcases hp with ⟨φ, hφ, m, hm, rfl⟩
    have hm' := mem_unitTests_iff.mp hm
    let β₂ := β'.precomp (fun t ↦ (Ctx.prodEquiv Y Z t).2)
      (measurable_snd.comp (Ctx.prodEquiv Y Z).measurable)
    let γ₂ := γ.precomp (fun t ↦ (Ctx.prodEquiv Y Z t).1)
      (measurable_fst.comp (Ctx.prodEquiv Y Z).measurable)
    have heq : (fun q : Ctx.Carrier Y × Ctx.Carrier Z ↦
        pathTest φ hφ m hm q.1 (tensorUnitLinMap d (β q.2) (γ q.1))) =
        fun q ↦ Order.ULiftCone.down (toILinT (d.η (φ q.1))
          (pureTensor (β₂ ((Ctx.prodEquiv Y Z).symm q)) (γ₂ ((Ctx.prodEquiv Y Z).symm q)))) :=
      funext fun q ↦ (pathTest_apply φ hφ m hm q.1 _).trans <| by
        rw [hm']; refine (uliftNNRealEval_apply _).trans ?_
        simp only [β₂, γ₂, MeasurablePath.precomp_apply, MeasurableEquiv.apply_symm_apply]; rfl
    exact Eq.mp (congrArg Measurable heq.symm) ((d.hmeas (Ctx.prod Y Z) β₂ γ₂).comp
      ((Ctx.prodEquiv Y Z).symm.measurable.prodMk (hφ.comp measurable_fst)))
  map_coneIntegral' Z β μ _ := IntegrableLinearMap.ext fun y ↦ MeasurablePath.ext fun r ↦ by
    rw [linHomIntegrableCone_coneIntegral_coe_apply]
    change toILinT (d.η r) (toILinT (toIHomT (coneTensorHom B C) (B.coneIntegral β μ)) y) = _
    rw [(toIHomT (coneTensorHom B C)).map_coneIntegral β μ,
      linHomIntegrableCone_coneIntegral_coe_apply, (toILinT (d.η r)).map_coneIntegral _ μ]
    exact (congrArg (fun ξ ↦ (unitIntegrableCone Ctx).coneIntegral ξ μ)
      (MeasurablePath.ext fun s ↦ by
        refine (IntegrableLinearMap.mapPath_apply _ _ s).trans <|
          (congrArg (toILinT (d.η r)) (linHomEvalPath_apply _ y s)).trans ?_
        symm; exact (MeasurablePath.evalAt_apply r _ s).trans
          ((congrArg (fun ξ : MeasurablePath (unitIntegrableCone Ctx).toMeasurableCone X ↦ ξ r)
            (linHomEvalPath_apply _ y s)).trans rfl))).trans
      (pathIntegrableCone_coneIntegral_apply Ctx X (unitIntegrableCone Ctx) _ μ r).symm
private theorem isMeasurablePath_of_tensorUnitPathData {B C : IntegrableCone Ctx} {X : Ctx.Obj}
    (d : TensorUnitPathData B C X) :
    IsMeasurablePath (linHomIntegrableCone (coneTensorObj B C)
      (unitIntegrableCone Ctx)).toMeasurableCone X d.η := by
  let η' := tensorUnitBilinHom d
  let η'' := (coneTensorHomEquiv B C (pathIntegrableCone Ctx X (unitIntegrableCone Ctx))).symm η'
  let η''' := η'' ≫ ((pathIntegrableFunctor Ctx).obj (Opposite.op X)).map
    (linHomUnitIsoSelf (unitIntegrableCone Ctx)).inv
  let ξ : MeasurablePath (linHomIntegrableCone (coneTensorObj B C)
      (unitIntegrableCone Ctx)).toMeasurableCone X :=
    toIPathT (toIHomT (linHomPathSwap η''') (Order.ULiftCone.up (1 : ℝ≥0)))
  have hEq : d.η = ξ := funext fun r ↦ coneTensor_linearMap_ext fun x y ↦ by
    have hmap : toIPathT (toIHomT η''' (pureTensor x y)) r =
        ptLinearMap (toIPathT (toIHomT η'' (pureTensor x y)) r) :=
      (congrArg (fun f : pathIntegrableCone Ctx X _ ⟶ pathIntegrableCone Ctx X _ ↦
        toIPathT (toIHomT f (toIHomT η'' (pureTensor x y))) r)
        (pathIntegrableFunctor_obj_map Ctx (Opposite.op X) _)).trans <|
        (pathFunctorHom_apply id measurable_id _ (toIHomT η'' (pureTensor x y)) r).trans
          (linHomUnitIsoSelf_inv_apply _ _)
    exact ((linHomPathSwap_apply η''' (Order.ULiftCone.up 1) r (pureTensor x y)).trans <|
      (congrArg (fun k : IntegrableLinearMap _ _ ↦ k (Order.ULiftCone.up 1)) hmap).trans <|
        (ptLinearMap_apply _ _).trans <| (one_smul ℝ≥0 _).trans <|
          congrArg (fun γ : MeasurablePath _ X ↦ γ r)
            (coneTensorHomEquiv_symm_pureTensor η' x y)).symm
  rw [hEq]; exact ξ.isMeasurablePath

/-- Characterization of measurable paths into
`linHomIntegrableCone (coneTensorObj B C) (unitIntegrableCone Ctx)` on pure tensors. -/
theorem isMeasurablePath_linHom_tensor_unit {B C : IntegrableCone Ctx} {X : Ctx.Obj}
    {η : Ctx.Carrier X → linHomIntegrableCone (coneTensorObj B C) (unitIntegrableCone Ctx)}
    (hbdd : Order.IsConeBounded (Set.range η))
    (hmeas : ∀ (Y : Ctx.Obj) (β : MeasurablePath B.toMeasurableCone Y)
      (γ : MeasurablePath C.toMeasurableCone Y),
      Measurable fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
        Order.ULiftCone.down (DFunLike.coe (F := IntegrableLinearMap (coneTensorObj B C)
          (unitIntegrableCone Ctx)) (η p.2) (pureTensor (β p.1) (γ p.1)))) :
    IsMeasurablePath
      (linHomIntegrableCone (coneTensorObj B C) (unitIntegrableCone Ctx)).toMeasurableCone X η := by
  rcases Order.isConeBounded_iff.mp hbdd with ⟨M, hM⟩
  let d : TensorUnitPathData B C X :=
    { η := fun r ↦ (M + 1)⁻¹ • η r
      hnorm := fun r ↦ coneNorm_inv_add_one_smul_le (η r) (hM _ ⟨r, rfl⟩)
      hmeas := fun Y β γ ↦ measurable_const.mul (hmeas Y β γ) }
  rw [show η = fun r ↦ (M + 1) • d.η r from funext fun r ↦ by
    simp only [d, smul_smul, mul_inv_cancel₀ (add_pos_of_nonneg_of_pos zero_le one_pos).ne',
      one_smul]]
  exact (isMeasurablePath_of_tensorUnitPathData d).smul (M + 1)

private noncomputable def coneTensorCurryFun (B C D : IntegrableCone Ctx)
    (f : IntegrableLinearMap (coneTensorObj B C) D) :
    IntegrableLinearMap B (linHomIntegrableCone C D) :=
  coneNorm f • (coneTensorHomEquiv B C D
    (((coneNorm f)⁻¹ • f).toIntegrableConeHom (coneNorm_inv_smul_le f))).toIntegrableLinearMap
private theorem coneTensorCurryFun_apply (B C D : IntegrableCone Ctx)
    (f : IntegrableLinearMap (coneTensorObj B C) D) (x : B) (y : C) :
    toILinT (coneTensorCurryFun B C D f x) y = f (pureTensor x y) := by
  change coneNorm f • toILinT (toIHomT (coneTensorHomEquiv B C D _) x) y = _
  rw [coneTensorHomEquiv_apply]; exact DFunLike.congr_fun (smul_inv_smul_coneNorm f) _
private theorem coneNorm_coneTensorCurryFun_le (B C D : IntegrableCone Ctx)
    (f : IntegrableLinearMap (coneTensorObj B C) D) :
    coneNorm (coneTensorCurryFun B C D f) ≤ coneNorm f := by
  unfold coneTensorCurryFun; rw [coneNorm_smul]
  exact (mul_le_mul_of_nonneg_left (IntegrableConeHom.coneNorm_toIntegrableLinearMap_le _)
    zero_le).trans_eq (mul_one _)
private noncomputable def coneTensorUncurryFun (B C D : IntegrableCone Ctx)
    (g : IntegrableLinearMap B (linHomIntegrableCone C D)) :
    IntegrableLinearMap (coneTensorObj B C) D :=
  coneNorm g • ((coneTensorHomEquiv B C D).symm
    (((coneNorm g)⁻¹ • g).toIntegrableConeHom (coneNorm_inv_smul_le g))).toIntegrableLinearMap
private theorem coneTensorUncurryFun_pureTensor (B C D : IntegrableCone Ctx)
    (g : IntegrableLinearMap B (linHomIntegrableCone C D)) (x : B) (y : C) :
    coneTensorUncurryFun B C D g (pureTensor x y) = toILinT (g x) y := by
  change coneNorm g • toIHomT ((coneTensorHomEquiv B C D).symm _) (pureTensor x y) = _
  rw [coneTensorHomEquiv_symm_pureTensor]
  exact DFunLike.congr_fun (F := IntegrableLinearMap C D)
    (DFunLike.congr_fun (smul_inv_smul_coneNorm g) x) y
private theorem coneTensorCurry_uncurry (B C D : IntegrableCone Ctx)
    (g : IntegrableLinearMap B (linHomIntegrableCone C D)) :
    coneTensorCurryFun B C D (coneTensorUncurryFun B C D g) = g :=
  IntegrableLinearMap.ext fun x ↦ IntegrableLinearMap.ext fun y ↦
    (coneTensorCurryFun_apply B C D _ x y).trans (coneTensorUncurryFun_pureTensor B C D g x y)
private theorem coneTensorUncurry_curry (B C D : IntegrableCone Ctx)
    (f : IntegrableLinearMap (coneTensorObj B C) D) :
    coneTensorUncurryFun B C D (coneTensorCurryFun B C D f) = f :=
  coneTensor_linearMap_ext fun x y ↦
    (coneTensorUncurryFun_pureTensor B C D _ x y).trans (coneTensorCurryFun_apply B C D f x y)
private theorem coneNorm_coneTensorUncurryFun_le (B C D : IntegrableCone Ctx)
    (g : IntegrableLinearMap B (linHomIntegrableCone C D)) :
    coneNorm (coneTensorUncurryFun B C D g) ≤ coneNorm g := by
  unfold coneTensorUncurryFun; rw [coneNorm_smul]
  exact (mul_le_mul_of_nonneg_left (IntegrableConeHom.coneNorm_toIntegrableLinearMap_le _)
    zero_le).trans_eq (mul_one _)
private noncomputable def coneTensorCurryHom (B C D : IntegrableCone Ctx) :
    linHomIntegrableCone (coneTensorObj B C) D ⟶
      linHomIntegrableCone B (linHomIntegrableCone C D) where
  toFun := coneTensorCurryFun B C D
  map_add' f₁ f₂ := IntegrableLinearMap.ext fun x ↦ IntegrableLinearMap.ext fun y ↦
    (coneTensorCurryFun_apply B C D (toILinT f₁ + toILinT f₂) x y).trans <|
      congrArg₂ (· + ·) (coneTensorCurryFun_apply B C D f₁ x y).symm
        (coneTensorCurryFun_apply B C D f₂ x y).symm
  map_smul' a f := IntegrableLinearMap.ext fun x ↦ IntegrableLinearMap.ext fun y ↦
    (coneTensorCurryFun_apply B C D (a • toILinT f) x y).trans <|
      congrArg (a • ·) (coneTensorCurryFun_apply B C D f x y).symm
  omegaContinuous' := Order.isOmegaContinuous_iff_isLUB.mpr fun u f hu hf ↦ by
    have hmono : Monotone fun n ↦ coneTensorCurryFun B C D (u n) := fun _ _ hmn x y ↦
      (coneTensorCurryFun_apply B C D (u _) x y).trans_le <|
        (hu hmn (pureTensor x y)).trans_eq (coneTensorCurryFun_apply B C D (u _) x y).symm
    refine (IntegrableLinearMap.isLUB_iff hmono).mpr fun x ↦
      (IntegrableLinearMap.isLUB_iff fun _ _ hmn ↦ hmono hmn x).mpr fun y ↦ ?_
    have hseq : (fun n ↦ toILinT (coneTensorCurryFun B C D (u n) x) y) =
        fun n ↦ toILinT (u n) (pureTensor x y) :=
          funext fun n ↦ coneTensorCurryFun_apply B C D _ x y
    exact hseq.symm ▸ (coneTensorCurryFun_apply B C D f x y).symm ▸
      (IntegrableLinearMap.isLUB_iff hu).mp hf (pureTensor x y)
  coneNorm_le' := coneNorm_coneTensorCurryFun_le B C D
  map_measurablePath' X η hη := by
    let η' : MeasurablePath (linHomIntegrableCone (coneTensorObj B C) D).toMeasurableCone X :=
      ⟨η, hη⟩
    refine isMeasurablePath_linHom_iff.mpr ⟨Order.isConeBounded_iff.mpr ⟨η'.pathNorm,
      fun _ ⟨r, hr⟩ ↦ hr ▸ (coneNorm_coneTensorCurryFun_le B C D (η r)).trans
        (η'.coneNorm_apply_le_pathNorm r)⟩, fun Y β p hp ↦ ?_⟩
    change p ∈ (linHomMeasurableCone C D).ms.tests Y at hp
    rw [linHomMeasurableCone_tests] at hp; rcases hp with ⟨γ, _, m, hm, rfl⟩
    let θ : MeasurablePath (coneTensorObj B C).toMeasurableCone Y :=
      ⟨fun s ↦ pureTensor (β s) (γ s), bilin_mapPath (coneTensorHom B C).toIntegrableLinearMap β γ⟩
    exact Eq.mp (congrArg Measurable (funext fun q ↦
      ((linHomTest_apply γ m hm q.1 _).trans <|
        congrArg (m q.1) (coneTensorCurryFun_apply B C D (η q.2) (β q.1) (γ q.1))).symm))
      ((isMeasurablePath_linHom_iff.mp hη).2 Y θ m hm)
  map_coneIntegral' X η μ _ := IntegrableLinearMap.ext fun x ↦ IntegrableLinearMap.ext fun y ↦ by
    have hL := (coneTensorCurryFun_apply B C D _ x y).trans
      (linHomIntegrableCone_coneIntegral_coe_apply (coneTensorObj B C) D η μ (pureTensor x y))
    rw [bilinIntegrableCone_coneIntegral_apply (C₁ := B) (C₂ := C) (D := D) _ μ x y]
    exact hL.trans <| congrArg (fun ξ ↦ D.coneIntegral ξ μ)
      (MeasurablePath.ext fun r ↦ (coneTensorCurryFun_apply B C D (η r) x y).symm)
private noncomputable def coneTensorUncurryTestPath {B C D : IntegrableCone Ctx} {X Y : Ctx.Obj}
    (η : Ctx.Carrier X → linHomIntegrableCone B (linHomIntegrableCone C D))
    (m : Ctx.Carrier Y → Order.ConeDual D.toMeasurableCone) (hm : m ∈ D.ms.tests Y)
    (t : Ctx.Carrier (Ctx.prod Y X)) :
    linHomIntegrableCone (coneTensorObj B C) (unitIntegrableCone Ctx) :=
  (coneUnitTestHom (fun _ : Ctx.Carrier Ctx.zero ↦ m (Ctx.prodEquiv Y X t).1)
    (D.ms.comp_mem hm measurable_const)).toIntegrableLinearMap.comp
    (coneTensorUncurryFun B C D (η (Ctx.prodEquiv Y X t).2))
private theorem coneTensorUncurryTestPath_apply {B C D : IntegrableCone Ctx} {X Y : Ctx.Obj}
    (η : Ctx.Carrier X → linHomIntegrableCone B (linHomIntegrableCone C D))
    (m : Ctx.Carrier Y → Order.ConeDual D.toMeasurableCone) (hm : m ∈ D.ms.tests Y)
    (t : Ctx.Carrier (Ctx.prod Y X)) (z : coneTensorObj B C) :
    Order.ULiftCone.down (toILinT (coneTensorUncurryTestPath η m hm t) z) =
      m (Ctx.prodEquiv Y X t).1 (coneTensorUncurryFun B C D (η (Ctx.prodEquiv Y X t).2) z) :=
  congrArg Order.ULiftCone.down (coneUnitTestHom_apply _ _ _)
private theorem isMeasurablePath_coneTensorUncurryTestPath {B C D : IntegrableCone Ctx}
    {X Y : Ctx.Obj} (η : MeasurablePath
      (linHomIntegrableCone B (linHomIntegrableCone C D)).toMeasurableCone X)
    (m : Ctx.Carrier Y → Order.ConeDual D.toMeasurableCone) (hm : m ∈ D.ms.tests Y) :
    IsMeasurablePath (linHomIntegrableCone (coneTensorObj B C)
      (unitIntegrableCone Ctx)).toMeasurableCone (Ctx.prod Y X)
      (coneTensorUncurryTestPath η m hm) := by
  refine isMeasurablePath_linHom_tensor_unit (Order.isConeBounded_iff.mpr ⟨η.pathNorm,
    fun _ ⟨t, ht⟩ ↦ ht ▸ IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun z hz ↦
      ((coneUnitTestHom _ _).coneNorm_le _).trans <|
        ((coneTensorUncurryFun B C D _).coneNorm_apply_le z).trans <|
          (mul_le_mul ((coneNorm_coneTensorUncurryFun_le B C D _).trans
            (η.coneNorm_apply_le_pathNorm _)) (Order.mem_unitBall_iff.mp hz)
            zero_le zero_le).trans_eq (mul_one _)⟩) fun Y' β γ ↦ ?_
  let Z := Ctx.prod Y' Y; let cγ : ℝ≥0 := γ.pathNorm + 1
  have hcγ : 0 < cγ := add_pos_of_nonneg_of_pos zero_le one_pos
  let βZ := β.precomp (fun z ↦ (Ctx.prodEquiv Y' Y z).1)
    (measurable_fst.comp (Ctx.prodEquiv Y' Y).measurable)
  let γZ := (cγ⁻¹ • γ).precomp (fun z ↦ (Ctx.prodEquiv Y' Y z).1)
    (measurable_fst.comp (Ctx.prodEquiv Y' Y).measurable)
  have hγZ : γZ.pathNorm ≤ 1 := MeasurablePath.pathNorm_le_of_forall fun z ↦
    coneNorm_inv_add_one_smul_le (γ (Ctx.prodEquiv Y' Y z).1) (γ.coneNorm_apply_le_pathNorm _)
  let mZ := fun z ↦ m (Ctx.prodEquiv Y' Y z).2
  have hmZ : mZ ∈ D.ms.tests Z :=
    D.ms.comp_mem hm (measurable_snd.comp (Ctx.prodEquiv Y' Y).measurable)
  have hη_pair := (isMeasurablePath_linHom_iff.mp η.isMeasurablePath).2 Z βZ
    (linHomTest γZ mZ hmZ) (linHomTest_mem_tests γZ hγZ mZ hmZ)
  have hφ : Measurable fun p : Ctx.Carrier Y' × Ctx.Carrier (Ctx.prod Y X) ↦
      ((Ctx.prodEquiv Y' Y).symm (p.1, (Ctx.prodEquiv Y X p.2).1), (Ctx.prodEquiv Y X p.2).2) :=
    ((Ctx.prodEquiv Y' Y).symm.measurable.comp (measurable_fst.prodMk
      (measurable_fst.comp ((Ctx.prodEquiv Y X).measurable.comp measurable_snd)))).prodMk
      (measurable_snd.comp ((Ctx.prodEquiv Y X).measurable.comp measurable_snd))
  have heq : (fun p : Ctx.Carrier Y' × Ctx.Carrier (Ctx.prod Y X) ↦
      Order.ULiftCone.down (toILinT (coneTensorUncurryTestPath η m hm p.2)
        (pureTensor (β p.1) (γ p.1)))) = fun p ↦ cγ * linHomTest γZ mZ hmZ
        ((Ctx.prodEquiv Y' Y).symm (p.1, (Ctx.prodEquiv Y X p.2).1))
        (toILinT (η (Ctx.prodEquiv Y X p.2).2)
          (βZ ((Ctx.prodEquiv Y' Y).symm (p.1, (Ctx.prodEquiv Y X p.2).1)))) := funext fun p ↦ by
    have hL := (coneTensorUncurryTestPath_apply η m hm p.2 (pureTensor (β p.1) (γ p.1))).trans <|
      congrArg (m (Ctx.prodEquiv Y X p.2).1)
        (coneTensorUncurryFun_pureTensor B C D (η (Ctx.prodEquiv Y X p.2).2) (β p.1) (γ p.1))
    have hR : linHomTest γZ mZ hmZ ((Ctx.prodEquiv Y' Y).symm (p.1, (Ctx.prodEquiv Y X p.2).1))
        (toILinT (η (Ctx.prodEquiv Y X p.2).2)
          (βZ ((Ctx.prodEquiv Y' Y).symm (p.1, (Ctx.prodEquiv Y X p.2).1)))) =
        cγ⁻¹ * m (Ctx.prodEquiv Y X p.2).1
          (toILinT (toILinT (η (Ctx.prodEquiv Y X p.2).2) (β p.1)) (γ p.1)) := by
      refine (linHomTest_apply γZ mZ hmZ _ _).trans ?_
      simp only [βZ, γZ, mZ, MeasurablePath.precomp_apply, MeasurablePath.smul_apply,
        MeasurableEquiv.apply_symm_apply]
      rw [(toILinT (toILinT (η (Ctx.prodEquiv Y X p.2).2) (β p.1))).map_smul,
        (m (Ctx.prodEquiv Y X p.2).1).map_smul, smul_eq_mul]
    rw [hL, hR, ← mul_assoc, mul_inv_cancel₀ hcγ.ne', one_mul]
  exact heq ▸ measurable_const.mul (hη_pair.comp hφ)
private theorem coneTensorUncurryFun_map_measurablePath (B C D : IntegrableCone Ctx)
    (X : Ctx.Obj) (η : Ctx.Carrier X → linHomIntegrableCone B (linHomIntegrableCone C D))
    (hη : IsMeasurablePath (linHomIntegrableCone B (linHomIntegrableCone C D)).toMeasurableCone
      X η) : IsMeasurablePath (linHomIntegrableCone (coneTensorObj B C) D).toMeasurableCone X
      (coneTensorUncurryFun B C D ∘ η) := by
  let η' : MeasurablePath
      (linHomIntegrableCone B (linHomIntegrableCone C D)).toMeasurableCone X := ⟨η, hη⟩
  refine isMeasurablePath_linHom_iff.mpr ⟨Order.isConeBounded_iff.mpr ⟨η'.pathNorm,
    fun _ ⟨r, hr⟩ ↦ hr ▸ (coneNorm_coneTensorUncurryFun_le B C D (η r)).trans
      (η'.coneNorm_apply_le_pathNorm r)⟩, fun Y θ m hm ↦ ?_⟩
  have hpair := (isMeasurablePath_linHom_iff.mp
    (isMeasurablePath_coneTensorUncurryTestPath η' m hm)).2 Y θ
    (fun _ ↦ uliftNNRealEval.{u}) (mem_unitTests_iff.mpr rfl)
  refine Eq.mp (congrArg Measurable (funext fun p ↦ ?_))
    (hpair.comp (measurable_fst.prodMk (Ctx.prodEquiv Y X).symm.measurable))
  refine (uliftNNRealEval_apply _).trans <|
    (coneTensorUncurryTestPath_apply η' m hm ((Ctx.prodEquiv Y X).symm p) (θ p.1)).trans ?_
  simp only [MeasurableEquiv.apply_symm_apply]; rfl

/-- Canonical currying isomorphism in `IntegrableCone Ctx`:
`linHomIntegrableCone (coneTensorObj B C) D ≅ linHomIntegrableCone B (linHomIntegrableCone C D)`. -/
noncomputable def coneTensorCurryIso (B C D : IntegrableCone Ctx) :
    linHomIntegrableCone (coneTensorObj B C) D ≅
      linHomIntegrableCone B (linHomIntegrableCone C D) where
  hom := coneTensorCurryHom B C D
  inv :=
    { toFun := coneTensorUncurryFun B C D
      map_add' := fun g₁ g₂ ↦ coneTensor_linearMap_ext fun x y ↦
        (coneTensorUncurryFun_pureTensor B C D (toILinT g₁ + toILinT g₂) x y).trans <|
          congrArg₂ (· + ·) (coneTensorUncurryFun_pureTensor B C D g₁ x y).symm
            (coneTensorUncurryFun_pureTensor B C D g₂ x y).symm
      map_smul' := fun a g ↦ coneTensor_linearMap_ext fun x y ↦
        (coneTensorUncurryFun_pureTensor B C D (a • toILinT g) x y).trans <|
          congrArg (a • ·) (coneTensorUncurryFun_pureTensor B C D g x y).symm
      omegaContinuous' := by
        have hle : ∀ g₁ g₂ : IntegrableLinearMap B (linHomIntegrableCone C D),
            g₁ ≤ g₂ ↔ coneTensorUncurryFun B C D g₁ ≤ coneTensorUncurryFun B C D g₂ :=
          fun g₁ g₂ ↦ ⟨fun h ↦ by
              rcases (Order.Precone.le_iff_exists_add g₁ g₂).mp h with ⟨k, rfl⟩
              rw [show coneTensorUncurryFun B C D (g₁ + k) =
                coneTensorUncurryFun B C D g₁ + coneTensorUncurryFun B C D k from
                coneTensor_linearMap_ext fun x y ↦
                  (coneTensorUncurryFun_pureTensor B C D (g₁ + k) x y).trans <| congrArg₂ (· + ·)
                    (coneTensorUncurryFun_pureTensor B C D g₁ x y).symm
                    (coneTensorUncurryFun_pureTensor B C D k x y).symm]
              exact Order.Precone.le_add_right _ _,
            fun h x y ↦ by
              have hxy := h (pureTensor x y)
              rwa [coneTensorUncurryFun_pureTensor, coneTensorUncurryFun_pureTensor] at hxy⟩
        exact Order.isOmegaContinuous_iff_isLUB.mpr fun _ g _ hg ↦
          ⟨fun _ ⟨n, hn⟩ ↦ hn ▸ (hle _ _).mp (hg.1 ⟨n, rfl⟩), fun y hy ↦ by
            have hgy : g ≤ coneTensorCurryFun B C D y := hg.2 fun _ ⟨n, hn⟩ ↦ by
              subst hn; have hn' := hy ⟨n, rfl⟩
              rw [← coneTensorUncurry_curry B C D y] at hn'; exact (hle _ _).mpr hn'
            rw [← coneTensorUncurry_curry B C D y]; exact (hle _ _).mp hgy⟩
      coneNorm_le' := coneNorm_coneTensorUncurryFun_le B C D
      map_measurablePath' := coneTensorUncurryFun_map_measurablePath B C D
      map_coneIntegral' := fun X η μ _ ↦
        Function.LeftInverse.injective (coneTensorUncurry_curry B C D) <|
          (coneTensorCurry_uncurry B C D _).trans <| (congrArg (fun ξ ↦
            (linHomIntegrableCone B (linHomIntegrableCone C D)).coneIntegral ξ μ)
            (MeasurablePath.ext fun r ↦ (coneTensorCurry_uncurry B C D (η r)).symm)).trans
            ((coneTensorCurryHom B C D).map_coneIntegral ⟨coneTensorUncurryFun B C D ∘ η,
              coneTensorUncurryFun_map_measurablePath B C D X η η.isMeasurablePath⟩ μ).symm }
  hom_inv_id := IntegrableCone.hom_ext fun f ↦ coneTensorUncurry_curry B C D f
  inv_hom_id := IntegrableCone.hom_ext fun g ↦ coneTensorCurry_uncurry B C D g

/-- Evaluation of `(coneTensorCurryIso B C D).hom`. -/
theorem coneTensorCurryIso_hom_apply (B C D : IntegrableCone Ctx)
    (f : linHomIntegrableCone (coneTensorObj B C) D) (x : B) (y : C) :
    DFunLike.coe (F := IntegrableLinearMap C D) (DFunLike.coe
      (F := IntegrableLinearMap B (linHomIntegrableCone C D)) (DFunLike.coe
        (F := IntegrableConeHom (linHomIntegrableCone (coneTensorObj B C) D)
          (linHomIntegrableCone B (linHomIntegrableCone C D)))
        (coneTensorCurryIso B C D).hom f) x) y =
      DFunLike.coe (F := IntegrableLinearMap (coneTensorObj B C) D) f (pureTensor x y) :=
  coneTensorCurryFun_apply B C D f x y

/-- Evaluation of `(coneTensorCurryIso B C D).inv` on pure tensors. -/
theorem coneTensorCurryIso_inv_apply (B C D : IntegrableCone Ctx)
    (g : linHomIntegrableCone B (linHomIntegrableCone C D)) (x : B) (y : C) :
    DFunLike.coe (F := IntegrableLinearMap (coneTensorObj B C) D) (DFunLike.coe
      (F := IntegrableConeHom (linHomIntegrableCone B (linHomIntegrableCone C D))
        (linHomIntegrableCone (coneTensorObj B C) D)) (coneTensorCurryIso B C D).inv g)
        (pureTensor x y) = DFunLike.coe (F := IntegrableLinearMap C D)
          (DFunLike.coe (F := IntegrableLinearMap B (linHomIntegrableCone C D)) g x) y :=
  coneTensorUncurryFun_pureTensor B C D g x y

end PathAndCurrying

/-! ### 4. Cross-Norm Theorem for Pure Tensors -/

section CrossNorm
variable {Ctx : MeasurabilityBase.{u}}

private theorem exists_unitHom_ge_of_lt {B : IntegrableCone Ctx} {x : B} {a : ℝ≥0}
    (ha : a < coneNorm x) : ∃ φ : B ⟶ unitIntegrableCone Ctx, a ≤ (toIHomT φ x).down := by
  have hx : x ≠ 0 := fun h0 ↦ by subst h0; rw [Order.coneNorm_zero] at ha; exact not_lt_zero ha
  rcases B.ms.norm_le_div_add_of_pos hx (tsub_pos_of_lt ha) with ⟨m, hm, _, hxm⟩
  let c : ℝ≥0 := Order.coneDualNorm (m default)
  let f : IntegrableLinearMap B (unitIntegrableCone Ctx) :=
    c⁻¹ • (coneUnitTestHom m hm).toIntegrableLinearMap
  have hf_norm : coneNorm f ≤ 1 := IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun u hu ↦ by
    change coneNorm (c⁻¹ • coneUnitTestHom m hm u) ≤ 1; rw [coneNorm_smul, coneUnitTestHom_apply]
    exact inv_mul_le_one_of_le₀ (by
      dsimp only [c]; rw [Order.coneDualNorm_def]
      exact le_csSup (B.ms.bddAbove_image_unitBall hm default) ⟨u, hu, rfl⟩) zero_le
  refine ⟨f.toIntegrableConeHom hf_norm, ?_⟩
  rw [show (toIHomT (f.toIntegrableConeHom hf_norm) x).down = m default x / c from
    (congrArg (c⁻¹ * ·) (congrArg Order.ULiftCone.down (coneUnitTestHom_apply m hm x))).trans
      (div_eq_inv_mul _ _).symm]
  have hsub : coneNorm x - (coneNorm x - a) ≤ m default x / c := tsub_le_iff_right.mpr hxm
  rwa [tsub_tsub_cancel_of_le ha.le] at hsub

/-- Cross-norm theorem: `coneNorm (pureTensor x y) = coneNorm x * coneNorm y`. -/
theorem coneNorm_pureTensor {B C : IntegrableCone Ctx} (x : B) (y : C) :
    coneNorm (pureTensor x y) = coneNorm x * coneNorm y := by
  apply le_antisymm (coneNorm_pureTensor_le x y); by_contra hlt; push Not at hlt
  have hy_pos : 0 < coneNorm y := pos_of_mul_pos_right (lt_of_le_of_lt zero_le hlt) zero_le
  have h1 : coneNorm (pureTensor x y) / coneNorm y < coneNorm x := (div_lt_iff₀ hy_pos).mpr hlt
  let a : ℝ≥0 := (coneNorm (pureTensor x y) / coneNorm y + coneNorm x) / 2
  have ha_gt : coneNorm (pureTensor x y) / coneNorm y < a := left_lt_add_div_two.mpr h1
  have ha_pos : 0 < a := lt_of_le_of_lt zero_le ha_gt
  have h2 : coneNorm (pureTensor x y) / a < coneNorm y :=
    (div_lt_iff₀ ha_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hy_pos).mp ha_gt)
  rcases exists_unitHom_ge_of_lt (add_div_two_lt_right.mpr h1) with ⟨φ, hφ⟩
  rcases exists_unitHom_ge_of_lt (add_div_two_lt_right.mpr h2) with ⟨ψ, hψ⟩
  let g : B ⟶ linHomIntegrableCone C (unitIntegrableCone Ctx) :=
    φ ≫ (linHomUnitIsoSelf _).inv ≫ linHomMap ψ (IntegrableConeHom.id _)
  let z' := (coneTensorHomEquiv B C (unitIntegrableCone Ctx)).symm g
  have hz'_val : (toIHomT z' (pureTensor x y)).down = (toIHomT φ x).down * (toIHomT ψ y).down :=
    (congrArg Order.ULiftCone.down <| (coneTensorHomEquiv_symm_pureTensor g x y).trans <|
      (linHomMap_apply ψ (IntegrableConeHom.id _) _ y).trans <|
        (congrArg (fun f : IntegrableLinearMap _ _ ↦ f (toIHomT ψ y))
          (linHomUnitIsoSelf_inv_apply _ (toIHomT φ x))).trans (ptLinearMap_apply _ _)).trans
      (mul_comm _ _)
  exact not_lt_of_ge ((mul_le_mul' hφ hψ).trans <|
    hz'_val.symm.le.trans ((toIHomT z').coneNorm_le (pureTensor x y)))
    (by rw [mul_comm]; exact (div_lt_iff₀ ha_pos).mp (left_lt_add_div_two.mpr h2))

end CrossNorm

/-! ### 5. Binary Tensor Trees and Characterization of Morphisms -/

section TensorTrees

/-- Binary trees specifying parenthesized tensor product expressions of integrable cones. -/
inductive ConeTensorTree : Type
  /-- A single leaf representing one integrable cone factor. -/
  | leaf : ConeTensorTree
  /-- An internal node representing the tensor product of two subtrees. -/
  | node : ConeTensorTree → ConeTensorTree → ConeTensorTree
  deriving DecidableEq

namespace ConeTensorTree

/-- Number of leaves of a `MeasureTheory.ConeTensorTree`. -/
@[expose] def numLeaves : ConeTensorTree → ℕ
  | .leaf => 1
  | .node t₁ t₂ => t₁.numLeaves + t₂.numLeaves
/-- `numLeaves` of a leaf is `1`. -/
@[simp] theorem numLeaves_leaf : numLeaves .leaf = 1 := rfl
/-- `numLeaves` of a node is the sum of the leaf counts of its children. -/
@[simp] theorem numLeaves_node (t₁ t₂ : ConeTensorTree) :
    numLeaves (.node t₁ t₂) = t₁.numLeaves + t₂.numLeaves := rfl

/-- Evaluate a `ConeTensorTree` on a tuple of integrable cones. -/
@[expose] noncomputable def evalObj {Ctx : MeasurabilityBase.{u}} :
    (t : ConeTensorTree) → (Fin t.numLeaves → IntegrableCone Ctx) → IntegrableCone Ctx
  | .leaf, B => B ⟨0, Nat.zero_lt_one⟩
  | .node t₁ t₂, B => coneTensorObj (t₁.evalObj fun i ↦ B (Fin.castAdd t₂.numLeaves i))
      (t₂.evalObj fun j ↦ B (Fin.natAdd t₁.numLeaves j))
/-- Evaluating a leaf tree returns its single cone factor. -/
@[simp] theorem evalObj_leaf {Ctx : MeasurabilityBase.{u}}
    (B : Fin ConeTensorTree.leaf.numLeaves → IntegrableCone Ctx) :
    ConeTensorTree.leaf.evalObj B = B ⟨0, Nat.zero_lt_one⟩ := rfl
/-- Evaluating a node tree returns the tensor product of the two subtree evaluations. -/
@[simp] theorem evalObj_node {Ctx : MeasurabilityBase.{u}} (t₁ t₂ : ConeTensorTree)
    (B : Fin (ConeTensorTree.node t₁ t₂).numLeaves → IntegrableCone Ctx) :
    (ConeTensorTree.node t₁ t₂).evalObj B = coneTensorObj
      (t₁.evalObj fun i ↦ B (Fin.castAdd t₂.numLeaves i))
      (t₂.evalObj fun j ↦ B (Fin.natAdd t₁.numLeaves j)) := rfl

/-- Evaluate a `ConeTensorTree` on elements `x_i ∈ B_i` to form the iterated pure tensor. -/
@[expose] noncomputable def evalElem {Ctx : MeasurabilityBase.{u}} :
    (t : ConeTensorTree) → (B : Fin t.numLeaves → IntegrableCone Ctx) →
      (∀ i : Fin t.numLeaves, B i) → t.evalObj B
  | .leaf, _, x => x ⟨0, Nat.zero_lt_one⟩
  | .node t₁ t₂, B, x => pureTensor
      (t₁.evalElem (fun i ↦ B (Fin.castAdd t₂.numLeaves i)) (fun i ↦ x (Fin.castAdd _ i)))
      (t₂.evalElem (fun j ↦ B (Fin.natAdd t₁.numLeaves j)) (fun j ↦ x (Fin.natAdd _ j)))
/-- Evaluating a leaf tree on elements returns the single element. -/
@[simp] theorem evalElem_leaf {Ctx : MeasurabilityBase.{u}}
    (B : Fin ConeTensorTree.leaf.numLeaves → IntegrableCone Ctx)
    (x : ∀ i : Fin ConeTensorTree.leaf.numLeaves, B i) :
    ConeTensorTree.leaf.evalElem B x = x ⟨0, Nat.zero_lt_one⟩ := rfl
/-- Evaluating a node tree on elements returns the pure tensor of the subtree evaluations. -/
@[simp] theorem evalElem_node {Ctx : MeasurabilityBase.{u}} (t₁ t₂ : ConeTensorTree)
    (B : Fin (ConeTensorTree.node t₁ t₂).numLeaves → IntegrableCone Ctx)
    (x : ∀ i : Fin (ConeTensorTree.node t₁ t₂).numLeaves, B i) :
    (ConeTensorTree.node t₁ t₂).evalElem B x = pureTensor
      (t₁.evalElem (fun i ↦ B (Fin.castAdd t₂.numLeaves i)) (fun i ↦ x (Fin.castAdd _ i)))
      (t₂.evalElem (fun j ↦ B (Fin.natAdd t₁.numLeaves j)) (fun j ↦ x (Fin.natAdd _ j))) := rfl

/-- Integrable linear maps out of `t.evalObj B` are uniquely determined on `t.evalElem B x`. -/
theorem linearMap_eq_of_eq_on_tensorTree {Ctx : MeasurabilityBase.{u}} :
    ∀ (t : ConeTensorTree) (B : Fin t.numLeaves → IntegrableCone Ctx)
      (C : IntegrableCone Ctx) (f g : IntegrableLinearMap (t.evalObj B) C),
      (∀ x : ∀ i : Fin t.numLeaves, B i, f (t.evalElem B x) = g (t.evalElem B x)) → f = g
  | .leaf, B, _, _, _, h => IntegrableLinearMap.ext fun x₀ ↦
      h fun i ↦ Eq.rec (motive := fun k _ ↦ (B k : Type u)) x₀
        (Fin.ext (by change (0 : ℕ) = i.val; have := i.isLt; change i.val < 1 at this; omega))
  | .node t₁ t₂, B, C, f, g, h =>
      Function.LeftInverse.injective (coneTensorUncurry_curry _ _ C) <|
        linearMap_eq_of_eq_on_tensorTree t₁ _ (linHomIntegrableCone _ C) _ _ fun x₁ ↦
          linearMap_eq_of_eq_on_tensorTree t₂ _ C _ _ fun x₂ ↦ by
            let x : ∀ k : Fin (t₁.numLeaves + t₂.numLeaves), B k := Fin.addCases x₁ x₂
            have h0 := h x
            change f (pureTensor (t₁.evalElem _ fun i ↦ x (Fin.castAdd t₂.numLeaves i))
                (t₂.evalElem _ fun j ↦ x (Fin.natAdd t₁.numLeaves j))) =
              g (pureTensor (t₁.evalElem _ fun i ↦ x (Fin.castAdd t₂.numLeaves i))
                (t₂.evalElem _ fun j ↦ x (Fin.natAdd t₁.numLeaves j))) at h0
            rw [show (fun i ↦ x (Fin.castAdd t₂.numLeaves i)) = x₁ from funext Fin.addCases_left,
              show (fun j ↦ x (Fin.natAdd t₁.numLeaves j)) = x₂ from funext Fin.addCases_right]
              at h0
            exact (coneTensorCurryFun_apply _ _ C f _ _).trans
              (h0.trans (coneTensorCurryFun_apply _ _ C g _ _).symm)

/-- Morphisms in `IntegrableCone Ctx` out of `t.evalObj B` are uniquely determined on
`t.evalElem B x`. -/
theorem eq_of_eq_on_tensorTree {Ctx : MeasurabilityBase.{u}}
    (t : ConeTensorTree) (B : Fin t.numLeaves → IntegrableCone Ctx)
    (C : IntegrableCone Ctx) (f g : t.evalObj B ⟶ C)
    (h : ∀ x : ∀ i : Fin t.numLeaves, B i,
      DFunLike.coe (F := IntegrableConeHom (t.evalObj B) C) f (t.evalElem B x) =
      DFunLike.coe (F := IntegrableConeHom (t.evalObj B) C) g (t.evalElem B x)) : f = g :=
  IntegrableCone.hom_ext fun z ↦ DFunLike.congr_fun (F := IntegrableLinearMap (t.evalObj B) C)
    (linearMap_eq_of_eq_on_tensorTree t B C
      (toIHomT f).toIntegrableLinearMap (toIHomT g).toIntegrableLinearMap h) z

end ConeTensorTree

private theorem coneTensor_hom_ext₃_left {Ctx : MeasurabilityBase.{u}}
    {B₁ B₂ B₃ C : IntegrableCone Ctx} {f g : coneTensorObj (coneTensorObj B₁ B₂) B₃ ⟶ C}
    (h : ∀ (x₁ : B₁) (x₂ : B₂) (x₃ : B₃), toIHomT f (pureTensor (pureTensor x₁ x₂) x₃) =
      toIHomT g (pureTensor (pureTensor x₁ x₂) x₃)) : f = g :=
  (coneTensorHomEquiv _ B₃ C).injective <| coneTensor_hom_ext fun x₁ x₂ ↦
    IntegrableLinearMap.ext fun x₃ ↦ by
      rw [coneTensorHomEquiv_apply, coneTensorHomEquiv_apply]; exact h x₁ x₂ x₃
private theorem coneTensor_hom_ext₃_right {Ctx : MeasurabilityBase.{u}}
    {B₁ B₂ B₃ C : IntegrableCone Ctx} {f g : coneTensorObj B₁ (coneTensorObj B₂ B₃) ⟶ C}
    (h : ∀ (x₁ : B₁) (x₂ : B₂) (x₃ : B₃), toIHomT f (pureTensor x₁ (pureTensor x₂ x₃)) =
      toIHomT g (pureTensor x₁ (pureTensor x₂ x₃))) : f = g :=
  (coneTensorHomEquiv B₁ _ C).injective <| IntegrableCone.hom_ext fun x₁ ↦
    coneTensor_linearMap_ext fun x₂ x₃ ↦ by
      rw [coneTensorHomEquiv_apply, coneTensorHomEquiv_apply]; exact h x₁ x₂ x₃
private theorem coneTensor_hom_ext₄_left {Ctx : MeasurabilityBase.{u}}
    {B₁ B₂ B₃ B₄ C : IntegrableCone Ctx}
    {f g : coneTensorObj (coneTensorObj (coneTensorObj B₁ B₂) B₃) B₄ ⟶ C}
    (h : ∀ (x₁ : B₁) (x₂ : B₂) (x₃ : B₃) (x₄ : B₄),
      toIHomT f (pureTensor (pureTensor (pureTensor x₁ x₂) x₃) x₄) =
      toIHomT g (pureTensor (pureTensor (pureTensor x₁ x₂) x₃) x₄)) : f = g :=
  (coneTensorHomEquiv _ B₄ C).injective <| coneTensor_hom_ext₃_left fun x₁ x₂ x₃ ↦
    IntegrableLinearMap.ext fun x₄ ↦ by
      rw [coneTensorHomEquiv_apply, coneTensorHomEquiv_apply]; exact h x₁ x₂ x₃ x₄

end TensorTrees

/-! ### 6. Symmetric Monoidal Closed Structure on `IntegrableCone Ctx` -/

section SymmetricMonoidalClosed
variable {Ctx : MeasurabilityBase.{u}}

private noncomputable def isoOfHomEquiv {A B : IntegrableCone Ctx}
    (ψ : ∀ D : IntegrableCone Ctx, (B ⟶ D) ≃ (A ⟶ D))
    (hright : ∀ {D D' : IntegrableCone Ctx} (g : B ⟶ D) (h : D ⟶ D'), ψ D' (g ≫ h) = ψ D g ≫ h) :
    A ≅ B :=
  (Functor.natIsoOfHomEquiv (F := (Functor.const PUnit.{u + 1}).obj B)
    (G := (Functor.const PUnit.{u + 1}).obj A) (fun _ D ↦ ψ D)
    (fun _ _ ↦ by simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp])
    (fun g h ↦ hright g h)).app PUnit.unit
private theorem isoOfHomEquiv_hom {A B : IntegrableCone Ctx}
    {ψ : ∀ D : IntegrableCone Ctx, (B ⟶ D) ≃ (A ⟶ D)}
    {hright : ∀ {D D' : IntegrableCone Ctx} (g : B ⟶ D) (h : D ⟶ D'), ψ D' (g ≫ h) = ψ D g ≫ h} :
    (isoOfHomEquiv ψ hright).hom = ψ B (𝟙 B) :=
  Functor.natIsoOfHomEquiv_hom_app (F := (Functor.const PUnit.{u + 1}).obj B)
    (G := (Functor.const PUnit.{u + 1}).obj A) (fun _ D ↦ ψ D)
    (fun _ _ ↦ by simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp])
    (fun g h ↦ hright g h) PUnit.unit
private noncomputable def swapHomEquiv (B C D : IntegrableCone Ctx) :
    (B ⟶ linHomIntegrableCone C D) ≃ (C ⟶ linHomIntegrableCone B D) where
  toFun f := (toIHomT (linHomSwapIso B C D).hom f.toIntegrableLinearMap).toIntegrableConeHom
    (((linHomSwapIso B C D).hom : IntegrableConeHom _ _).coneNorm_le f.toIntegrableLinearMap
      |>.trans f.coneNorm_toIntegrableLinearMap_le)
  invFun g := (toIHomT (linHomSwapIso B C D).inv g.toIntegrableLinearMap).toIntegrableConeHom
    (((linHomSwapIso B C D).inv : IntegrableConeHom _ _).coneNorm_le g.toIntegrableLinearMap
      |>.trans g.coneNorm_toIntegrableLinearMap_le)
  left_inv _ := IntegrableCone.hom_ext fun x ↦ IntegrableLinearMap.ext fun y ↦
    (linHomSwapIso_inv_apply B C D _ x y).trans (linHomSwapIso_hom_apply B C D _ y x)
  right_inv _ := IntegrableCone.hom_ext fun y ↦ IntegrableLinearMap.ext fun x ↦
    (linHomSwapIso_hom_apply B C D _ y x).trans (linHomSwapIso_inv_apply B C D _ x y)
private noncomputable def assocHomEquiv (B₁ B₂ B₃ D : IntegrableCone Ctx) :
    (coneTensorObj B₁ (coneTensorObj B₂ B₃) ⟶ D) ≃
      (coneTensorObj (coneTensorObj B₁ B₂) B₃ ⟶ D) :=
  ((coneTensorHomEquiv B₁ (coneTensorObj B₂ B₃) D).trans
    (Iso.homCongr (Iso.refl B₁) (coneTensorCurryIso B₂ B₃ D))).trans
    ((coneTensorHomEquiv B₁ B₂ _).symm.trans (coneTensorHomEquiv _ B₃ D).symm)
private theorem assocHomEquiv_pt {B₁ B₂ B₃ D : IntegrableCone Ctx}
    (f : coneTensorObj B₁ (coneTensorObj B₂ B₃) ⟶ D) (x₁ : B₁) (x₂ : B₂) (x₃ : B₃) :
    toIHomT (assocHomEquiv B₁ B₂ B₃ D f) (pureTensor (pureTensor x₁ x₂) x₃) =
      toIHomT f (pureTensor x₁ (pureTensor x₂ x₃)) := by
  unfold assocHomEquiv; simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv,
    Category.id_comp, coneTensorHomEquiv_symm_pureTensor]
  exact (coneTensorCurryIso_hom_apply B₂ B₃ D _ x₂ x₃).trans (coneTensorHomEquiv_apply f x₁ _)
private theorem assocHomEquiv_nat (B₁ B₂ B₃ : IntegrableCone Ctx) {D D' : IntegrableCone Ctx}
    (g : coneTensorObj B₁ (coneTensorObj B₂ B₃) ⟶ D) (h : D ⟶ D') :
    assocHomEquiv B₁ B₂ B₃ D' (g ≫ h) = assocHomEquiv B₁ B₂ B₃ D g ≫ h :=
  coneTensor_hom_ext₃_left fun _ _ _ ↦ by
    simp only [assocHomEquiv_pt, IntegrableCone.comp_coe_apply]

/-- Canonical associator isomorphism in `IntegrableCone Ctx`. -/
noncomputable def coneAssociator (B₁ B₂ B₃ : IntegrableCone Ctx) :
    coneTensorObj (coneTensorObj B₁ B₂) B₃ ≅ coneTensorObj B₁ (coneTensorObj B₂ B₃) :=
  isoOfHomEquiv (assocHomEquiv B₁ B₂ B₃) (assocHomEquiv_nat B₁ B₂ B₃)

private theorem coneAssociator_hom_pt (B₁ B₂ B₃ : IntegrableCone Ctx) (x₁ : B₁) (x₂ : B₂)
    (x₃ : B₃) : toIHomT (coneAssociator B₁ B₂ B₃).hom (pureTensor (pureTensor x₁ x₂) x₃) =
      pureTensor x₁ (pureTensor x₂ x₃) := by
  rw [show (coneAssociator B₁ B₂ B₃).hom = assocHomEquiv B₁ B₂ B₃ _ (𝟙 _) from
    isoOfHomEquiv_hom (hright := assocHomEquiv_nat B₁ B₂ B₃)]; exact assocHomEquiv_pt _ x₁ x₂ x₃
private theorem coneAssociator_inv_pt (B₁ B₂ B₃ : IntegrableCone Ctx) (x₁ : B₁) (x₂ : B₂)
    (x₃ : B₃) : toIHomT (coneAssociator B₁ B₂ B₃).inv (pureTensor x₁ (pureTensor x₂ x₃)) =
      pureTensor (pureTensor x₁ x₂) x₃ := by
  have h := DFunLike.congr_fun (F := IntegrableConeHom _ _) (coneAssociator B₁ B₂ B₃).hom_inv_id
    (pureTensor (pureTensor x₁ x₂) x₃)
  rwa [IntegrableCone.comp_coe_apply, coneAssociator_hom_pt, IntegrableCone.id_coe_apply] at h
private noncomputable def rightUnitorHomEquiv (B D : IntegrableCone Ctx) :
    (B ⟶ D) ≃ (coneTensorObj B (unitIntegrableCone Ctx) ⟶ D) :=
  (Iso.homCongr (Iso.refl B) (linHomUnitIsoSelf D).symm).trans
    (coneTensorHomEquiv B (unitIntegrableCone Ctx) D).symm
private theorem rightUnitorHomEquiv_pt {B D : IntegrableCone Ctx} (g : B ⟶ D) (x : B)
    (u : unitIntegrableCone Ctx) :
    toIHomT (rightUnitorHomEquiv B D g) (pureTensor x u) = u.down • toIHomT g x := by
  unfold rightUnitorHomEquiv; simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv,
    Iso.symm_hom, Category.id_comp, coneTensorHomEquiv_symm_pureTensor]
  exact (congrArg (fun k : IntegrableLinearMap _ D ↦ k u)
    (linHomUnitIsoSelf_inv_apply D (toIHomT g x))).trans (ptLinearMap_apply _ u)
private theorem rightUnitorHomEquiv_nat (B : IntegrableCone Ctx) {D D' : IntegrableCone Ctx}
    (g : B ⟶ D) (h : D ⟶ D') : rightUnitorHomEquiv B D' (g ≫ h) = rightUnitorHomEquiv B D g ≫ h :=
  coneTensor_hom_ext fun _ _ ↦ by
    rw [IntegrableCone.comp_coe_apply, rightUnitorHomEquiv_pt, rightUnitorHomEquiv_pt,
      (toIHomT h).map_smul]; rfl

/-- Canonical right unitor isomorphism `coneTensorObj B (unitIntegrableCone Ctx) ≅ B`. -/
noncomputable def coneRightUnitor (B : IntegrableCone Ctx) :
    coneTensorObj B (unitIntegrableCone Ctx) ≅ B :=
  isoOfHomEquiv (rightUnitorHomEquiv B) (rightUnitorHomEquiv_nat B)

private theorem coneRightUnitor_hom_pt (B : IntegrableCone Ctx) (x : B)
    (u : unitIntegrableCone Ctx) : toIHomT (coneRightUnitor B).hom (pureTensor x u) = u.down • x :=
  by rw [show (coneRightUnitor B).hom = rightUnitorHomEquiv B B (𝟙 B) from
      isoOfHomEquiv_hom (hright := rightUnitorHomEquiv_nat B)]; exact rightUnitorHomEquiv_pt _ x u
private noncomputable def braidingHomEquiv (B C D : IntegrableCone Ctx) :
    (coneTensorObj C B ⟶ D) ≃ (coneTensorObj B C ⟶ D) :=
  ((coneTensorHomEquiv C B D).trans (swapHomEquiv C B D)).trans (coneTensorHomEquiv B C D).symm
private theorem braidingHomEquiv_pt {B C D : IntegrableCone Ctx} (g : coneTensorObj C B ⟶ D)
    (x : B) (y : C) : toIHomT (braidingHomEquiv B C D g) (pureTensor x y) =
      toIHomT g (pureTensor y x) := by
  unfold braidingHomEquiv swapHomEquiv
  simp only [Equiv.trans_apply, Equiv.coe_fn_mk, coneTensorHomEquiv_symm_pureTensor]
  exact (linHomSwapIso_hom_apply C B D _ x y).trans (coneTensorHomEquiv_apply g y x)
private theorem braidingHomEquiv_nat (B C : IntegrableCone Ctx) {D D' : IntegrableCone Ctx}
    (g : coneTensorObj C B ⟶ D) (h : D ⟶ D') :
    braidingHomEquiv B C D' (g ≫ h) = braidingHomEquiv B C D g ≫ h :=
  coneTensor_hom_ext fun _ _ ↦ by simp only [braidingHomEquiv_pt, IntegrableCone.comp_coe_apply]

/-- Canonical symmetry (braiding) isomorphism `coneTensorObj B C ≅ coneTensorObj C B`. -/
noncomputable def coneBraiding (B C : IntegrableCone Ctx) :
    coneTensorObj B C ≅ coneTensorObj C B :=
  isoOfHomEquiv (braidingHomEquiv B C) (braidingHomEquiv_nat B C)

private theorem coneBraiding_hom_pt (B C : IntegrableCone Ctx) (x : B) (y : C) :
    toIHomT (coneBraiding B C).hom (pureTensor x y) = pureTensor y x := by
  rw [show (coneBraiding B C).hom = braidingHomEquiv B C _ (𝟙 _) from
    isoOfHomEquiv_hom (hright := braidingHomEquiv_nat B C)]; exact braidingHomEquiv_pt _ x y
private theorem coneBraiding_inv_pt (B C : IntegrableCone Ctx) (y : C) (x : B) :
    toIHomT (coneBraiding B C).inv (pureTensor y x) = pureTensor x y := by
  have h := DFunLike.congr_fun (F := IntegrableConeHom _ _) (coneBraiding B C).hom_inv_id
    (pureTensor x y)
  rwa [IntegrableCone.comp_coe_apply, coneBraiding_hom_pt, IntegrableCone.id_coe_apply] at h

/-- Canonical left unitor isomorphism `coneTensorObj (unitIntegrableCone Ctx) B ≅ B`. -/
noncomputable def coneLeftUnitor (B : IntegrableCone Ctx) :
    coneTensorObj (unitIntegrableCone Ctx) B ≅ B :=
  coneBraiding (unitIntegrableCone Ctx) B ≪≫ coneRightUnitor B

private theorem coneLeftUnitor_hom_pt (B : IntegrableCone Ctx) (u : unitIntegrableCone Ctx)
    (x : B) : toIHomT (coneLeftUnitor B).hom (pureTensor u x) = u.down • x := by
  change toIHomT (coneRightUnitor B).hom
    (toIHomT (coneBraiding (unitIntegrableCone Ctx) B).hom (pureTensor u x)) = _
  rw [coneBraiding_hom_pt, coneRightUnitor_hom_pt]

/-- Canonical `MonoidalCategory` structure on `IntegrableCone Ctx`. -/
noncomputable instance instMonoidalCategoryIntegrableCone (Ctx : MeasurabilityBase.{u}) :
    MonoidalCategory (IntegrableCone Ctx) :=
  @MonoidalCategory.ofTensorHom (IntegrableCone Ctx) _
    { tensorObj := coneTensorObj, whiskerLeft := fun B _ _ g ↦ coneTensorMap (𝟙 B) g
      whiskerRight := fun f C ↦ coneTensorMap f (𝟙 C), tensorHom := fun f g ↦ coneTensorMap f g
      tensorUnit := unitIntegrableCone Ctx, associator := coneAssociator
      leftUnitor := coneLeftUnitor, rightUnitor := coneRightUnitor }
    (id_tensorHom_id := coneTensorMap_id) (id_tensorHom := fun _ {_ _} _ ↦ rfl)
    (tensorHom_id := fun {_ _} _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ (coneTensorMap_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := fun _ _ _ ↦ by
      exact coneTensor_hom_ext₃_left fun _ _ _ ↦ by
        simp only [IntegrableCone.comp_coe_apply, coneTensorMap_pureTensor, coneAssociator_hom_pt])
    (leftUnitor_naturality := fun f ↦ coneTensor_hom_ext fun u x ↦ by
      simp only [IntegrableCone.comp_coe_apply, coneTensorMap_pureTensor,
        IntegrableCone.id_coe_apply, coneLeftUnitor_hom_pt]
      exact ((f : IntegrableConeHom _ _).map_smul u.down x).symm)
    (rightUnitor_naturality := fun f ↦ coneTensor_hom_ext fun x u ↦ by
      simp only [IntegrableCone.comp_coe_apply, coneTensorMap_pureTensor,
        IntegrableCone.id_coe_apply, coneRightUnitor_hom_pt]
      exact ((f : IntegrableConeHom _ _).map_smul u.down x).symm)
    (pentagon := fun _ _ _ _ ↦ by
      exact coneTensor_hom_ext₄_left fun _ _ _ _ ↦ by
        simp only [IntegrableCone.comp_coe_apply, coneTensorMap_pureTensor,
          IntegrableCone.id_coe_apply, coneAssociator_hom_pt])
    (triangle := fun _ _ ↦ by
      exact coneTensor_hom_ext₃_left fun _ _ _ ↦ by
        simp only [IntegrableCone.comp_coe_apply, coneTensorMap_pureTensor,
          IntegrableCone.id_coe_apply, coneAssociator_hom_pt, coneLeftUnitor_hom_pt,
          coneRightUnitor_hom_pt, pureTensor_smul_left, pureTensor_smul_right])

/-- The monoidal tensor unit of `IntegrableCone Ctx` is `unitIntegrableCone Ctx`. -/
@[simp] theorem tensorUnit_eq (Ctx : MeasurabilityBase.{u}) :
    (𝟙_ (IntegrableCone Ctx)) = unitIntegrableCone Ctx := rfl
/-- Explicit action of the associator on pure tensors. -/
@[simp] theorem associator_pureTensor (B₁ B₂ B₃ : IntegrableCone Ctx) (x₁ : B₁) (x₂ : B₂)
    (x₃ : B₃) : DFunLike.coe (F := IntegrableConeHom
      (coneTensorObj (coneTensorObj B₁ B₂) B₃) (coneTensorObj B₁ (coneTensorObj B₂ B₃)))
      (α_ B₁ B₂ B₃).hom (pureTensor (pureTensor x₁ x₂) x₃) = pureTensor x₁ (pureTensor x₂ x₃) :=
  coneAssociator_hom_pt B₁ B₂ B₃ x₁ x₂ x₃
/-- Explicit action of the left unitor on pure tensors. -/
@[simp] theorem leftUnitor_pureTensor (B : IntegrableCone Ctx) (u : unitIntegrableCone Ctx)
    (x : B) : DFunLike.coe (F := IntegrableConeHom (coneTensorObj (unitIntegrableCone Ctx) B) B)
      (λ_ B).hom (pureTensor u x) = u.down • x := coneLeftUnitor_hom_pt B u x
/-- Explicit action of the right unitor on pure tensors. -/
@[simp] theorem rightUnitor_pureTensor (B : IntegrableCone Ctx) (x : B)
    (u : unitIntegrableCone Ctx) :
    DFunLike.coe (F := IntegrableConeHom (coneTensorObj B (unitIntegrableCone Ctx)) B)
      (ρ_ B).hom (pureTensor x u) = u.down • x := coneRightUnitor_hom_pt B x u

/-- Canonical `SymmetricCategory` structure on `IntegrableCone Ctx`. -/
noncomputable instance instSymmetricCategoryIntegrableCone (Ctx : MeasurabilityBase.{u}) :
    SymmetricCategory (IntegrableCone Ctx) where
  braiding := coneBraiding
  braiding_naturality_left := fun {_ _} f Z ↦ coneTensor_hom_ext fun x z ↦ by
    change toIHomT (coneBraiding _ Z).hom (toIHomT (coneTensorMap f (𝟙 Z)) (pureTensor x z)) =
      toIHomT (coneTensorMap (𝟙 Z) f) (toIHomT (coneBraiding _ Z).hom (pureTensor x z))
    simp only [coneTensorMap_pureTensor, IntegrableCone.id_coe_apply, coneBraiding_hom_pt]
  braiding_naturality_right := fun X {_ _} g ↦ coneTensor_hom_ext fun x y ↦ by
    change toIHomT (coneBraiding X _).hom (toIHomT (coneTensorMap (𝟙 X) g) (pureTensor x y)) =
      toIHomT (coneTensorMap g (𝟙 X)) (toIHomT (coneBraiding X _).hom (pureTensor x y))
    simp only [coneTensorMap_pureTensor, IntegrableCone.id_coe_apply, coneBraiding_hom_pt]
  hexagon_forward := fun X Y Z ↦ by
    exact coneTensor_hom_ext₃_left fun x y z ↦ by
      change toIHomT (coneAssociator Y Z X).hom (toIHomT (coneBraiding X _).hom
          (toIHomT (coneAssociator X Y Z).hom (pureTensor (pureTensor x y) z))) =
        toIHomT (coneTensorMap (𝟙 Y) (coneBraiding X Z).hom) (toIHomT (coneAssociator Y X Z).hom
          (toIHomT (coneTensorMap (coneBraiding X Y).hom (𝟙 Z)) (pureTensor (pureTensor x y) z)))
      simp only [coneTensorMap_pureTensor, IntegrableCone.id_coe_apply,
        coneAssociator_hom_pt, coneBraiding_hom_pt]
  hexagon_reverse := fun X Y Z ↦ by
    exact coneTensor_hom_ext₃_right fun x y z ↦ by
      change toIHomT (coneAssociator Z X Y).inv (toIHomT (coneBraiding _ Z).hom
          (toIHomT (coneAssociator X Y Z).inv (pureTensor x (pureTensor y z)))) =
        toIHomT (coneTensorMap (coneBraiding X Z).hom (𝟙 Y)) (toIHomT (coneAssociator X Z Y).inv
          (toIHomT (coneTensorMap (𝟙 X) (coneBraiding Y Z).hom) (pureTensor x (pureTensor y z))))
      simp only [coneAssociator_inv_pt, coneBraiding_hom_pt,
        coneTensorMap_pureTensor, IntegrableCone.id_coe_apply]
  symmetry := fun X Y ↦ coneTensor_hom_ext fun x y ↦ by
    change toIHomT (coneBraiding Y X).hom (toIHomT (coneBraiding X Y).hom (pureTensor x y)) =
      pureTensor x y
    rw [coneBraiding_hom_pt, coneBraiding_hom_pt]

/-- Explicit action of the symmetric braiding on pure tensors. -/
@[simp] theorem braiding_pureTensor (B C : IntegrableCone Ctx) (x : B) (y : C) :
    DFunLike.coe (F := IntegrableConeHom (coneTensorObj B C) (coneTensorObj C B))
      (β_ B C).hom (pureTensor x y) = pureTensor y x := coneBraiding_hom_pt B C x y

/-- Canonical `MonoidalClosed` structure on `IntegrableCone Ctx` with internal hom
`linHomFunctor X`. -/
noncomputable instance instMonoidalClosedIntegrableCone (Ctx : MeasurabilityBase.{u}) :
    MonoidalClosed (IntegrableCone Ctx) where
  closed X :=
    { rightAdj := linHomFunctor X
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := fun Y Z ↦
            (Iso.homCongr (coneBraiding X Y) (Iso.refl Z)).trans (coneTensorHomEquiv Y X Z)
          homEquiv_naturality_left_symm := fun {Y' Y Z} f g ↦ coneTensor_hom_ext fun x y' ↦ by
            let g' : Y ⟶ linHomIntegrableCone X Z := g
            change toIHomT ((coneTensorHomEquiv Y' X Z).symm (f ≫ g'))
                (toIHomT (coneBraiding X Y').hom (pureTensor x y')) =
              toIHomT ((coneTensorHomEquiv Y X Z).symm g') (toIHomT (coneBraiding X Y).hom
                (toIHomT (coneTensorMap (𝟙 X) f) (pureTensor x y')))
            rw [coneBraiding_hom_pt, coneTensorMap_pureTensor, IntegrableCone.id_coe_apply,
              coneBraiding_hom_pt, coneTensorHomEquiv_symm_pureTensor,
              coneTensorHomEquiv_symm_pureTensor]; rfl
          homEquiv_naturality_right := fun {Y Z Z'} f g ↦ by
            change coneTensorHomEquiv Y X Z' ((coneBraiding X Y).inv ≫ (f ≫ g)) =
              coneTensorHomEquiv Y X Z ((coneBraiding X Y).inv ≫ f) ≫ (linHomFunctor X).map g
            rw [← Category.assoc, coneTensorHomEquiv_natural_right] } }

/-- The internal hom object `(ihom B).obj C` in `IntegrableCone Ctx` is
`linHomIntegrableCone B C`. -/
@[simp] theorem ihom_obj (B C : IntegrableCone Ctx) :
    (ihom B).obj C = linHomIntegrableCone B C := rfl

end SymmetricMonoidalClosed

/-! ### 7. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for the tensor product and cross-norm on `unitIntegrableCone Ctx`. -/
theorem coneTensor_unit_witness (Ctx : MeasurabilityBase.{u}) :
    let U := unitIntegrableCone Ctx
    let one : U := Order.ULiftCone.up (1 : ℝ≥0)
    pureTensor one one ≠ 0 ∧ coneNorm (pureTensor one one) = 1 ∧
      DFunLike.coe (F := IntegrableConeHom (coneTensorObj U U) U)
        (λ_ U).hom (pureTensor one one) = one ∧
      DFunLike.coe (F := IntegrableConeHom (coneTensorObj U U) U)
        (ρ_ U).hom (pureTensor one one) = one := by
  intro U one
  have hnorm : coneNorm (pureTensor one one) = 1 :=
    (coneNorm_pureTensor one one).trans (mul_one (1 : ℝ≥0))
  exact ⟨fun h0 ↦ zero_ne_one (by rwa [h0, Order.coneNorm_zero] at hnorm), hnorm,
    by rw [leftUnitor_pureTensor]; exact one_smul ℝ≥0 one,
    by rw [rightUnitor_pureTensor]; exact one_smul ℝ≥0 one⟩

/-- Non-vacuity witness for the symmetric monoidal closed structure on `IntegrableCone Ctx`. -/
theorem coneTensor_monoidalClosed_witness (Ctx : MeasurabilityBase.{u}) :
    let U := unitIntegrableCone Ctx
    let one : U := Order.ULiftCone.up (1 : ℝ≥0)
    let cur : U ⟶ linHomIntegrableCone U U := MonoidalClosed.curry (λ_ U).hom
    DFunLike.coe (F := IntegrableLinearMap U U)
      (DFunLike.coe (F := IntegrableConeHom U (linHomIntegrableCone U U)) cur one) one = one ∧
      coneNorm (DFunLike.coe (F :=
        IntegrableConeHom U (linHomIntegrableCone U U)) cur one) = 1 := by
  intro U one cur
  have hcur : cur = coneTensorHomEquiv U U U ((coneBraiding U U).inv ≫ (λ_ U).hom) := by
    dsimp only [cur, MonoidalClosed.curry, ihom.adjunction, Closed.adj,
      instMonoidalClosedIntegrableCone]
    refine (DFunLike.congr_fun (congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv
      (F := MonoidalCategory.tensorLeft U) (G := linHomFunctor U) _) U) U) (λ_ U).hom).trans ?_
    change coneTensorHomEquiv U U U ((coneBraiding U U).inv ≫ (λ_ U).hom ≫ 𝟙 U) = _
    rw [Category.comp_id]
  have heval : ∀ x : U, toILinT (toIHomT cur one) x = x := fun x ↦ by
    rw [hcur, coneTensorHomEquiv_apply, IntegrableCone.comp_coe_apply, coneBraiding_inv_pt,
      leftUnitor_pureTensor]
    exact Order.ULiftCone.ext (mul_one x.down)
  refine ⟨heval one, ?_⟩
  have hid : DFunLike.coe (F := IntegrableConeHom U (linHomIntegrableCone U U)) cur one =
      IntegrableLinearMap.id U := IntegrableLinearMap.ext heval
  rw [hid]; exact (linHomIntegrableCone_unit_witness Ctx).2.1

end Witnesses

end MeasureTheory
