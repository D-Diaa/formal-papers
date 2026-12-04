module

public import PaperLib.Order.Domain.ConeProduct
public import PaperLib.MeasureTheory.Integral.IntegrableConeHom

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Bilinear Maps, Symmetry, Bifunctoriality, and Left Unit for Integrable Cones

This module develops the closed-category structure of the internal linear hom cone
`MeasureTheory.linHomIntegrableCone` over an arbitrary measurability context
`MeasureTheory.MeasurabilityBase`: argument-swapping symmetry, integrable bilinear maps with
joint $\omega$-continuity and Fubini compatibility, the internal hom bifunctor, the left unit
isomorphism, linear–path argument swapping, and concrete non-vacuity witnesses.

## Main declarations

- `MeasureTheory.linHomSwapIso`: symmetry isomorphism
  `linHomIntegrableCone B₁ (linHomIntegrableCone B₂ C) ≅
  linHomIntegrableCone B₂ (linHomIntegrableCone B₁ C)` in `IntegrableCone Ctx`.
- `MeasureTheory.bilinIntegrableCone`, `MeasureTheory.bilin_isOmegaContinuous_coneProd`,
  `MeasureTheory.bilin_isOmegaContinuous_prod`, `MeasureTheory.bilin_mapPath`,
  `MeasureTheory.bilin_mapPath_prod`, `MeasureTheory.bilinPathProd`,
  `MeasureTheory.bilin_map_coneIntegral_prod`,
  `MeasureTheory.bilinIntegrableCone_coneIntegral_apply`: integrable bilinear maps, joint
  $\omega$-continuity, joint path measurability, and Fubini compatibility.
- `MeasureTheory.linHomMap`, `MeasureTheory.linHomBifunctor`, `MeasureTheory.linHomFunctor`:
  contravariant–covariant functoriality of `linHomIntegrableCone`.
- `MeasureTheory.ptLinearMap`, `MeasureTheory.coneNorm_ptLinearMap`,
  `MeasureTheory.ptIntegrableConeHom`, `MeasureTheory.linHomUnitIsoSelf`: canonical point maps
  and the left unit isomorphism `linHomIntegrableCone (unitIntegrableCone Ctx) C ≅ C`.
- `MeasureTheory.linHomPathSwapIso`, `MeasureTheory.linHomPathSwap`: argument-swapping
  isomorphism and morphism operation for linear maps into path cones of linear maps.
- `MeasureTheory.linHomIntegrableCone_unit_witness`,
  `MeasureTheory.linHomIntegrableCone_coneIntegral_witness`: non-vacuity witnesses on
  `unitIntegrableCone Ctx`.

All definitions and results are universe-polymorphic and proved under standard Lean axioms.
-/

public section

open CategoryTheory
open Order.PositiveCone
open scoped ENNReal NNReal

namespace MeasureTheory

universe u

private noncomputable def unitScalePathBilin {Ctx : MeasurabilityBase.{u}} {B : MeasurableCone Ctx}
    {X : Ctx.Obj} (γ : MeasurablePath B X) :
    { p : MeasurablePath B X × ℝ≥0 // p.1.pathNorm ≤ 1 ∧ 0 < p.2 ∧ p.2 • p.1 = γ } :=
  let c : ℝ≥0 := γ.pathNorm + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos zero_le one_pos
  let γ₀ : MeasurablePath B X := c⁻¹ • γ
  have hγ₀ : γ₀.pathNorm ≤ 1 := by
    refine MeasurablePath.pathNorm_le_of_forall fun s ↦ ?_
    rw [MeasurablePath.smul_apply, coneNorm_smul]
    exact (mul_le_mul_right (γ.coneNorm_apply_le_pathNorm s) c⁻¹).trans
      (inv_mul_le_one_of_le₀ le_self_add zero_le)
  have hmul : c • γ₀ = γ := by
    ext s
    rw [MeasurablePath.smul_apply, MeasurablePath.smul_apply, smul_smul,
      mul_inv_cancel₀ hc.ne', one_smul]
  ⟨(γ₀, c), hγ₀, hc, hmul⟩

private theorem measurable_pair_comp_prodEquiv_symm_bilin {Ctx : MeasurabilityBase.{u}}
    {D : MeasurableCone Ctx} {Y X : Ctx.Obj}
    (η_flat : MeasurablePath D (Ctx.prod Y X))
    {m : Ctx.Carrier Y → Order.ConeDual D} (hm : m ∈ D.ms.tests Y) :
    Measurable fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
      m p.1 (η_flat ((Ctx.prodEquiv Y X).symm p)) :=
  (η_flat.isMeasurablePath.measurable_pair hm).comp
    (measurable_fst.prodMk (Ctx.prodEquiv Y X).symm.measurable)

private abbrev toMHomB {Ctx : MeasurabilityBase.{u}} {B C : MeasurableCone Ctx}
    (φ : B ⟶ C) : MeasurableConeHom B C := φ

private abbrev toIHomB {Ctx : MeasurabilityBase.{u}} {B C : IntegrableCone Ctx}
    (φ : B ⟶ C) : IntegrableConeHom B C := φ

private abbrev toLinM {Ctx : MeasurabilityBase.{u}} {C D : IntegrableCone Ctx}
    (f : linHomMeasurableCone C D) : IntegrableLinearMap C D := f

private abbrev toILin {Ctx : MeasurabilityBase.{u}} {C D : IntegrableCone Ctx}
    (f : linHomIntegrableCone C D) : IntegrableLinearMap C D := f

/-! ### 1. Argument Swapping Between Linear Maps -/

section LinHomSwap
variable {Ctx : MeasurabilityBase.{u}}

private noncomputable def linHomEvalFun {B₁ B₂ C : IntegrableCone Ctx}
    (f : IntegrableLinearMap B₁ (linHomIntegrableCone B₂ C)) (x₂ : B₂) :
    IntegrableLinearMap B₁ C where
  toFun x₁ := toILin (f x₁) x₂
  map_add' x₁ y₁ :=
    congrArg (fun g : linHomIntegrableCone B₂ C ↦ toILin g x₂) (f.map_add x₁ y₁)
  map_smul' a x₁ :=
    congrArg (fun g : linHomIntegrableCone B₂ C ↦ toILin g x₂) (f.map_smul a x₁)
  omegaContinuous' := by
    rw [Order.isOmegaContinuous_iff_isLUB]
    intro u x₁ hu hx₁
    have hf_mono : Monotone fun n ↦ toILin (f (u n)) := fun _ _ hmn ↦ f.monotone (hu hmn)
    have hflub : IsLUB (Set.range fun n ↦ toILin (f (u n))) (toILin (f x₁)) :=
      Order.isOmegaContinuous_iff_isLUB.mp f.omegaContinuous hu hx₁
    exact (IntegrableLinearMap.isLUB_iff hf_mono).mp hflub x₂
  map_measurablePath' X γ₁ hγ₁ := by
    let γ₁' : MeasurablePath B₁.toMeasurableCone X := ⟨γ₁, hγ₁⟩
    let η : MeasurablePath (linHomMeasurableCone B₂ C) X :=
      ⟨f.mapPath γ₁', (f.mapPath γ₁').isMeasurablePath⟩
    exact (linHomEvalPath η x₂).isMeasurablePath
  map_coneIntegral' X β₁ μ _ := by
    have h1 : toILin (f (B₁.coneIntegral β₁ μ)) x₂ =
        toILin ((linHomIntegrableCone B₂ C).coneIntegral (f.mapPath β₁) μ) x₂ :=
      congrArg (fun g : linHomIntegrableCone B₂ C ↦ toILin g x₂) (f.map_coneIntegral β₁ μ)
    have h2 := linHomIntegrableCone_coneIntegral_coe_apply B₂ C (f.mapPath β₁) μ x₂
    exact h1.trans (h2.trans
      (congrArg (fun ξ ↦ C.coneIntegral ξ μ) (MeasurablePath.ext fun _ ↦ rfl)))

private theorem coneNorm_linHom_apply_le {B₁ B₂ C : IntegrableCone Ctx}
    (f : IntegrableLinearMap B₁ (linHomIntegrableCone B₂ C)) (x₁ : B₁) (x₂ : B₂) :
    coneNorm (toILin (f x₁) x₂) ≤ coneNorm f * coneNorm x₁ * coneNorm x₂ :=
  ((toILin (f x₁)).coneNorm_apply_le x₂).trans
    (mul_le_mul_of_nonneg_right (f.coneNorm_apply_le x₁) zero_le)

private noncomputable def linHomSwapFun (B₁ B₂ C : IntegrableCone Ctx)
    (f : IntegrableLinearMap B₁ (linHomIntegrableCone B₂ C)) :
    IntegrableLinearMap B₂ (linHomIntegrableCone B₁ C) where
  toFun x₂ := linHomEvalFun f x₂
  map_add' x₂ y₂ := IntegrableLinearMap.ext fun x₁ ↦ (toILin (f x₁)).map_add x₂ y₂
  map_smul' a x₂ := IntegrableLinearMap.ext fun x₁ ↦ (toILin (f x₁)).map_smul a x₂
  omegaContinuous' := by
    change Order.IsOmegaContinuous (linHomEvalFun f)
    rw [Order.isOmegaContinuous_iff_isLUB]
    intro u x₂ hu hx₂
    have hmono : Monotone fun n ↦ linHomEvalFun f (u n) :=
      fun _ _ hmn x₁ ↦ (toILin (f x₁)).monotone (hu hmn)
    exact (IntegrableLinearMap.isLUB_iff hmono).mpr fun x₁ ↦
      Order.isOmegaContinuous_iff_isLUB.mp (toILin (f x₁)).omegaContinuous hu hx₂
  map_measurablePath' X γ₂ hγ₂ := by
    let γ₂' : MeasurablePath B₂.toMeasurableCone X := ⟨γ₂, hγ₂⟩
    refine isMeasurablePath_linHom_iff.mpr ?_
    refine ⟨Order.isConeBounded_iff.mpr ⟨coneNorm f * γ₂'.pathNorm, ?_⟩, fun Y γ₁ m hm ↦ ?_⟩
    · rintro _ ⟨r, rfl⟩
      refine IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun x₁ hx₁ ↦ ?_
      exact (coneNorm_linHom_apply_le f x₁ (γ₂ r)).trans
        (mul_le_mul
          ((mul_le_mul_of_nonneg_left (Order.mem_unitBall_iff.mp hx₁) zero_le).trans_eq
            (mul_one _))
          (γ₂'.coneNorm_apply_le_pathNorm r) zero_le zero_le)
    · let Z := Ctx.prod Y X
      let γ₂Z : MeasurablePath B₂.toMeasurableCone Z :=
        γ₂'.precomp (fun z ↦ (Ctx.prodEquiv Y X z).2)
          (measurable_snd.comp (Ctx.prodEquiv Y X).measurable)
      let mZ : Ctx.Carrier Z → Order.ConeDual C.toMeasurableCone :=
        fun z ↦ m (Ctx.prodEquiv Y X z).1
      have hmZ : mZ ∈ C.ms.tests Z :=
        C.ms.comp_mem hm (measurable_fst.comp (Ctx.prodEquiv Y X).measurable)
      have hpair :=
        (isMeasurablePath_linHom_iff.mp (f.mapPath γ₁).isMeasurablePath).2 Z γ₂Z mZ hmZ
      let g : Ctx.Carrier Y × Ctx.Carrier X → Ctx.Carrier Z × Ctx.Carrier Y :=
        fun p ↦ ((Ctx.prodEquiv Y X).symm p, p.1)
      have hg : Measurable g := (Ctx.prodEquiv Y X).symm.measurable.prodMk measurable_fst
      have heq : (fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
          mZ (g p).1 (toILin ((f.mapPath γ₁) (g p).2) (γ₂Z (g p).1))) =
          fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
            m p.1 (toILin (f (γ₁ p.1)) (γ₂ p.2)) := by
        funext p
        dsimp only [g, mZ, γ₂Z]
        rw [MeasurablePath.precomp_apply, (Ctx.prodEquiv Y X).apply_symm_apply]
        rfl
      exact heq ▸ (hpair.comp hg)
  map_coneIntegral' X β₂ μ _ := by
    refine IntegrableLinearMap.ext fun x₁ ↦ ?_
    refine ((toILin (f x₁)).map_coneIntegral β₂ μ).trans ?_
    refine Eq.trans ?_ (linHomIntegrableCone_coneIntegral_coe_apply B₁ C _ μ x₁).symm
    exact congrArg (fun ξ ↦ C.coneIntegral ξ μ) (MeasurablePath.ext fun _ ↦ rfl)

private theorem coneNorm_linHomSwapFun (B₁ B₂ C : IntegrableCone Ctx)
    (f : IntegrableLinearMap B₁ (linHomIntegrableCone B₂ C)) :
    coneNorm (linHomSwapFun B₁ B₂ C f) = coneNorm f := by
  apply le_antisymm
  · refine IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun x₂ hx₂ ↦
      IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun x₁ hx₁ ↦ ?_
    exact (coneNorm_linHom_apply_le f x₁ x₂).trans
      ((mul_le_mul
        ((mul_le_mul_of_nonneg_left (Order.mem_unitBall_iff.mp hx₁) zero_le).trans_eq (mul_one _))
        (Order.mem_unitBall_iff.mp hx₂) zero_le zero_le).trans_eq (mul_one _))
  · refine IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun x₁ hx₁ ↦
      IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun x₂ hx₂ ↦ ?_
    exact (coneNorm_linHom_apply_le (linHomSwapFun B₁ B₂ C f) x₂ x₁).trans
      ((mul_le_mul
        ((mul_le_mul_of_nonneg_left (Order.mem_unitBall_iff.mp hx₂) zero_le).trans_eq (mul_one _))
        (Order.mem_unitBall_iff.mp hx₁) zero_le zero_le).trans_eq (mul_one _))

private noncomputable def linHomSwapHom (B₁ B₂ C : IntegrableCone Ctx) :
    IntegrableConeHom (linHomIntegrableCone B₁ (linHomIntegrableCone B₂ C))
      (linHomIntegrableCone B₂ (linHomIntegrableCone B₁ C)) where
  toFun := linHomSwapFun B₁ B₂ C
  map_add' _ _ := IntegrableLinearMap.ext fun _ ↦ IntegrableLinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := IntegrableLinearMap.ext fun _ ↦ IntegrableLinearMap.ext fun _ ↦ rfl
  omegaContinuous' := by
    change Order.IsOmegaContinuous (linHomSwapFun B₁ B₂ C)
    rw [Order.isOmegaContinuous_iff_isLUB]
    intro u f hu hf
    have hu_mono : Monotone fun n ↦ linHomSwapFun B₁ B₂ C (u n) :=
      fun _ _ hmn x₂ x₁ ↦ hu hmn x₁ x₂
    refine (IntegrableLinearMap.isLUB_iff hu_mono).mpr fun x₂ ↦ ?_
    have hux₂_mono : Monotone fun n ↦ linHomSwapFun B₁ B₂ C (u n) x₂ :=
      fun _ _ hmn x₁ ↦ hu hmn x₁ x₂
    refine (IntegrableLinearMap.isLUB_iff hux₂_mono).mpr fun x₁ ↦ ?_
    have hux₁_mono : Monotone fun n ↦ toILin (toILin (u n) x₁) :=
      fun _ _ hmn ↦ hu hmn x₁
    exact (IntegrableLinearMap.isLUB_iff hux₁_mono).mp
      ((IntegrableLinearMap.isLUB_iff hu).mp hf x₁) x₂
  coneNorm_le' f := (coneNorm_linHomSwapFun B₁ B₂ C f).le
  map_measurablePath' X Φ hΦ := by
    refine isMeasurablePath_linHom_iff.mpr ?_
    refine ⟨Order.isConeBounded_iff.mpr ?_, fun Y γ₂ q hq ↦ ?_⟩
    · rcases Order.isConeBounded_iff.mp (isMeasurablePath_linHom_iff.mp hΦ).1 with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rintro _ ⟨r, rfl⟩
      exact (coneNorm_linHomSwapFun B₁ B₂ C (Φ r)).le.trans (hc _ ⟨r, rfl⟩)
    · change q ∈ (linHomMeasurableCone B₁ C).ms.tests Y at hq
      rw [linHomMeasurableCone_tests] at hq
      rcases hq with ⟨γ₁, _, m, hm, rfl⟩
      rcases unitScalePathBilin γ₂ with ⟨⟨γ₂₀, c⟩, hγ₂₀, _, hmul⟩
      let q' := linHomTest γ₂₀ m hm
      have hpair := (isMeasurablePath_linHom_iff.mp hΦ).2 Y γ₁ q'
        (linHomTest_mem_tests γ₂₀ hγ₂₀ m hm)
      have heq : (fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
          c * q' p.1 (toILin (Φ p.2) (γ₁ p.1))) =
          fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
            (linHomTest γ₁ m hm : Ctx.Carrier Y →
              Order.ConeDual (linHomIntegrableCone B₁ C))
              p.1 (linHomSwapFun B₁ B₂ C (Φ p.2) (γ₂ p.1)) := by
        funext p
        have hγ₂_eq : γ₂ p.1 = c • γ₂₀ p.1 := (DFunLike.congr_fun hmul p.1).symm
        have hL : q' p.1 (toILin (Φ p.2) (γ₁ p.1)) =
            m p.1 (toILin (toILin (Φ p.2) (γ₁ p.1)) (γ₂₀ p.1)) :=
          linHomTest_apply γ₂₀ m hm p.1 (toILin (Φ p.2) (γ₁ p.1))
        have hR : linHomTest γ₁ m hm p.1 (linHomSwapFun B₁ B₂ C (Φ p.2) (γ₂ p.1)) =
            m p.1 (toILin (toILin (Φ p.2) (γ₁ p.1)) (γ₂ p.1)) :=
          linHomTest_apply γ₁ m hm p.1 (linHomSwapFun B₁ B₂ C (Φ p.2) (γ₂ p.1))
        refine (congrArg (c * ·) hL).trans (Eq.trans ?_ hR.symm)
        rw [hγ₂_eq, IntegrableLinearMap.map_smul, (m p.1).map_smul]
        rfl
      exact heq ▸ (hpair.const_mul c)
  map_coneIntegral' X η μ _ := by
    refine IntegrableLinearMap.ext fun x₂ ↦ IntegrableLinearMap.ext fun x₁ ↦ ?_
    have hL :
        toILin (toILin ((linHomIntegrableCone B₁ (linHomIntegrableCone B₂ C)).coneIntegral η μ)
            x₁) x₂ =
          C.coneIntegral (linHomEvalPath (linHomEvalPath ⟨η, η.isMeasurablePath⟩ x₁) x₂) μ := by
      have h1 := linHomIntegrableCone_coneIntegral_coe_apply B₁ (linHomIntegrableCone B₂ C) η μ x₁
      have h1' : toILin (toILin ((linHomIntegrableCone B₁
            (linHomIntegrableCone B₂ C)).coneIntegral η μ) x₁) x₂ =
          toILin ((linHomIntegrableCone B₂ C).coneIntegral
            (linHomEvalPath ⟨η, η.isMeasurablePath⟩ x₁) μ) x₂ :=
        congrArg (fun g : linHomIntegrableCone B₂ C ↦ toILin g x₂) h1
      exact h1'.trans (linHomIntegrableCone_coneIntegral_apply B₂ C _ μ x₂)
    refine hL.trans ?_
    refine Eq.trans ?_ (congrArg (fun g : linHomIntegrableCone B₁ C ↦ toILin g x₁)
      (linHomIntegrableCone_coneIntegral_coe_apply B₂ (linHomIntegrableCone B₁ C) _ μ x₂)).symm
    refine Eq.trans ?_ (linHomIntegrableCone_coneIntegral_apply B₁ C _ μ x₁).symm
    exact congrArg (fun ξ ↦ C.coneIntegral ξ μ) (MeasurablePath.ext fun _ ↦ rfl)

/-- Argument-swapping isomorphism
`linHomIntegrableCone B₁ (linHomIntegrableCone B₂ C) ≅
linHomIntegrableCone B₂ (linHomIntegrableCone B₁ C)` in `IntegrableCone Ctx`. -/
noncomputable def linHomSwapIso (B₁ B₂ C : IntegrableCone Ctx) :
    linHomIntegrableCone B₁ (linHomIntegrableCone B₂ C) ≅
      linHomIntegrableCone B₂ (linHomIntegrableCone B₁ C) where
  hom := linHomSwapHom B₁ B₂ C
  inv := linHomSwapHom B₂ B₁ C
  hom_inv_id := IntegrableCone.hom_ext fun _ ↦ IntegrableLinearMap.ext fun _ ↦
    IntegrableLinearMap.ext fun _ ↦ rfl
  inv_hom_id := IntegrableCone.hom_ext fun _ ↦ IntegrableLinearMap.ext fun _ ↦
    IntegrableLinearMap.ext fun _ ↦ rfl

/-- Unfolding identity for `MeasureTheory.linHomSwapIso`. -/
theorem linHomSwapIso_def (B₁ B₂ C : IntegrableCone Ctx) :
    (∀ (f : linHomIntegrableCone B₁ (linHomIntegrableCone B₂ C)) (x₂ : B₂) (x₁ : B₁),
      DFunLike.coe (F := IntegrableLinearMap B₁ C)
        (DFunLike.coe (F := IntegrableLinearMap B₂ (linHomIntegrableCone B₁ C))
          (DFunLike.coe (F := IntegrableConeHom
            (linHomIntegrableCone B₁ (linHomIntegrableCone B₂ C))
            (linHomIntegrableCone B₂ (linHomIntegrableCone B₁ C)))
            (linHomSwapIso B₁ B₂ C).hom f) x₂) x₁ =
        DFunLike.coe (F := IntegrableLinearMap B₂ C)
          (DFunLike.coe (F := IntegrableLinearMap B₁ (linHomIntegrableCone B₂ C)) f x₁) x₂) ∧
    (∀ (f : linHomIntegrableCone B₂ (linHomIntegrableCone B₁ C)) (x₁ : B₁) (x₂ : B₂),
      DFunLike.coe (F := IntegrableLinearMap B₂ C)
        (DFunLike.coe (F := IntegrableLinearMap B₁ (linHomIntegrableCone B₂ C))
          (DFunLike.coe (F := IntegrableConeHom
            (linHomIntegrableCone B₂ (linHomIntegrableCone B₁ C))
            (linHomIntegrableCone B₁ (linHomIntegrableCone B₂ C)))
            (linHomSwapIso B₁ B₂ C).inv f) x₁) x₂ =
        DFunLike.coe (F := IntegrableLinearMap B₁ C)
          (DFunLike.coe (F := IntegrableLinearMap B₂ (linHomIntegrableCone B₁ C)) f x₂) x₁) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Evaluation of `(linHomSwapIso B₁ B₂ C).hom`. -/
theorem linHomSwapIso_hom_apply (B₁ B₂ C : IntegrableCone Ctx)
    (f : linHomIntegrableCone B₁ (linHomIntegrableCone B₂ C)) (x₂ : B₂) (x₁ : B₁) :
    DFunLike.coe (F := IntegrableLinearMap B₁ C)
      (DFunLike.coe (F := IntegrableLinearMap B₂ (linHomIntegrableCone B₁ C))
        (DFunLike.coe (F := IntegrableConeHom
          (linHomIntegrableCone B₁ (linHomIntegrableCone B₂ C))
          (linHomIntegrableCone B₂ (linHomIntegrableCone B₁ C)))
          (linHomSwapIso B₁ B₂ C).hom f) x₂) x₁ =
      DFunLike.coe (F := IntegrableLinearMap B₂ C)
        (DFunLike.coe (F := IntegrableLinearMap B₁ (linHomIntegrableCone B₂ C)) f x₁) x₂ := by
  rfl

/-- Evaluation of `(linHomSwapIso B₁ B₂ C).inv`. -/
theorem linHomSwapIso_inv_apply (B₁ B₂ C : IntegrableCone Ctx)
    (f : linHomIntegrableCone B₂ (linHomIntegrableCone B₁ C)) (x₁ : B₁) (x₂ : B₂) :
    DFunLike.coe (F := IntegrableLinearMap B₂ C)
      (DFunLike.coe (F := IntegrableLinearMap B₁ (linHomIntegrableCone B₂ C))
        (DFunLike.coe (F := IntegrableConeHom
          (linHomIntegrableCone B₂ (linHomIntegrableCone B₁ C))
          (linHomIntegrableCone B₁ (linHomIntegrableCone B₂ C)))
          (linHomSwapIso B₁ B₂ C).inv f) x₁) x₂ =
      DFunLike.coe (F := IntegrableLinearMap B₁ C)
        (DFunLike.coe (F := IntegrableLinearMap B₂ (linHomIntegrableCone B₁ C)) f x₂) x₁ := by
  rfl

end LinHomSwap

/-! ### 2. Integrable Bilinear Maps -/

section Bilinear
variable {Ctx : MeasurabilityBase.{u}}

/-- The integrable cone `linHomIntegrableCone C₁ (linHomIntegrableCone C₂ D)` of integrable
bilinear maps `C₁, C₂ → D`. -/
noncomputable abbrev bilinIntegrableCone (C₁ C₂ D : IntegrableCone Ctx) : IntegrableCone Ctx :=
  linHomIntegrableCone C₁ (linHomIntegrableCone C₂ D)

/-- Every element of `bilinIntegrableCone C₁ C₂ D` is jointly $\omega$-continuous on
`Order.ConeProd C₁ C₂`. -/
theorem bilin_isOmegaContinuous_coneProd {C₁ C₂ D : IntegrableCone Ctx}
    (f : bilinIntegrableCone C₁ C₂ D) :
    Order.IsOmegaContinuous (fun p : Order.ConeProd C₁ C₂ ↦
      DFunLike.coe (F := IntegrableLinearMap C₂ D)
        (DFunLike.coe (F := IntegrableLinearMap C₁ (linHomIntegrableCone C₂ D)) f p.fst)
        p.snd) := by
  let fLin : IntegrableLinearMap C₁ (linHomIntegrableCone C₂ D) := f
  let A : Set C₁ := Set.univ
  let B : Set C₂ := Set.univ
  let g : A × B → D := fun q ↦ toILin (fLin q.1.1) q.2.1
  have hg₁ : ∀ y : B, Order.IsOmegaContinuous (fun x : A ↦ g (x, y)) := fun y ↦ by
    rw [Order.isOmegaContinuous_iff_isLUB]
    intro u x hu hx
    have hx' : IsLUB (Set.range fun n ↦ (u n).1) x.1 :=
      ⟨by rintro _ ⟨n, rfl⟩; exact hx.1 ⟨n, rfl⟩,
        fun b hb ↦ hx.2 (show (⟨b, trivial⟩ : A) ∈ upperBounds (Set.range u) by
          rintro _ ⟨n, rfl⟩; exact hb ⟨n, rfl⟩)⟩
    have hf_mono : Monotone fun n ↦ toILin (fLin (u n).1) :=
      fun _ _ hmn ↦ fLin.monotone (hu hmn)
    have hflub : IsLUB (Set.range fun n ↦ toILin (fLin (u n).1)) (toILin (fLin x.1)) :=
      Order.isOmegaContinuous_iff_isLUB.mp fLin.omegaContinuous (fun _ _ hmn ↦ hu hmn) hx'
    exact (IntegrableLinearMap.isLUB_iff hf_mono).mp hflub y.1
  have hg₂ : ∀ x : A, Order.IsOmegaContinuous (fun y : B ↦ g (x, y)) := fun x ↦ by
    rw [Order.isOmegaContinuous_iff_isLUB]
    intro u y hu hy
    have hy' : IsLUB (Set.range fun n ↦ (u n).1) y.1 :=
      ⟨by rintro _ ⟨n, rfl⟩; exact hy.1 ⟨n, rfl⟩,
        fun b hb ↦ hy.2 (show (⟨b, trivial⟩ : B) ∈ upperBounds (Set.range u) by
          rintro _ ⟨n, rfl⟩; exact hb ⟨n, rfl⟩)⟩
    exact Order.isOmegaContinuous_iff_isLUB.mp (toILin (fLin x.1)).omegaContinuous
      (fun _ _ hmn ↦ hu hmn) hy'
  let e : Order.ConeProd C₁ C₂ ≃o A × B :=
    { toFun := fun p ↦ (⟨p.fst, trivial⟩, ⟨p.snd, trivial⟩)
      invFun := fun q ↦ ⟨q.1.1, q.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have he : Order.IsOmegaContinuous e :=
    Order.isOmegaContinuous_iff_isLUB.mpr fun u p _ hp ↦ by
      simpa [Set.range_comp] using (OrderIso.isLUB_image' (f := e)).mpr hp
  exact (Order.isOmegaContinuous_of_separate g hg₁ hg₂).comp he

/-- Every element of `bilinIntegrableCone C₁ C₂ D` is jointly $\omega$-continuous on `C₁ × C₂`. -/
theorem bilin_isOmegaContinuous_prod {C₁ C₂ D : IntegrableCone Ctx}
    (f : bilinIntegrableCone C₁ C₂ D) :
    Order.IsOmegaContinuous (fun p : C₁ × C₂ ↦
      DFunLike.coe (F := IntegrableLinearMap C₂ D)
        (DFunLike.coe (F := IntegrableLinearMap C₁ (linHomIntegrableCone C₂ D)) f p.1)
        p.2) := by
  have he : Order.IsOmegaContinuous
      (Order.ConeProd.orderIsoProd (P := C₁) (Q := C₂)).symm :=
    Order.isOmegaContinuous_iff_isLUB.mpr fun u p _ hp ↦ by
      simpa [Set.range_comp] using
        (OrderIso.isLUB_image' (f := (Order.ConeProd.orderIsoProd (P := C₁) (Q := C₂)).symm)).mpr hp
  exact (bilin_isOmegaContinuous_coneProd f).comp he

/-- Diagonal path measurability for `bilinIntegrableCone C₁ C₂ D`. -/
theorem bilin_mapPath {C₁ C₂ D : IntegrableCone Ctx} (f : bilinIntegrableCone C₁ C₂ D)
    {X : Ctx.Obj} (γ₁ : MeasurablePath C₁.toMeasurableCone X)
    (γ₂ : MeasurablePath C₂.toMeasurableCone X) :
    IsMeasurablePath D.toMeasurableCone X (fun r ↦
      DFunLike.coe (F := IntegrableLinearMap C₂ D)
        (DFunLike.coe (F := IntegrableLinearMap C₁ (linHomIntegrableCone C₂ D)) f (γ₁ r))
        (γ₂ r)) := by
  let fLin : IntegrableLinearMap C₁ (linHomIntegrableCone C₂ D) := f
  refine isMeasurablePath_iff.mpr
    ⟨Order.isConeBounded_iff.mpr ⟨coneNorm fLin * γ₁.pathNorm * γ₂.pathNorm, ?_⟩,
      fun Y m hm ↦ ?_⟩
  · rintro _ ⟨r, rfl⟩
    exact (coneNorm_linHom_apply_le fLin (γ₁ r) (γ₂ r)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (γ₁.coneNorm_apply_le_pathNorm r) zero_le)
        (γ₂.coneNorm_apply_le_pathNorm r) zero_le zero_le)
  · let Z := Ctx.prod Y X
    let γ₂Z : MeasurablePath C₂.toMeasurableCone Z :=
      γ₂.precomp (fun z ↦ (Ctx.prodEquiv Y X z).2)
        (measurable_snd.comp (Ctx.prodEquiv Y X).measurable)
    let mZ : Ctx.Carrier Z → Order.ConeDual D.toMeasurableCone :=
      fun z ↦ m (Ctx.prodEquiv Y X z).1
    have hmZ : mZ ∈ D.ms.tests Z :=
      D.ms.comp_mem hm (measurable_fst.comp (Ctx.prodEquiv Y X).measurable)
    have hpair :=
      (isMeasurablePath_linHom_iff.mp (fLin.mapPath γ₁).isMeasurablePath).2 Z γ₂Z mZ hmZ
    let g : Ctx.Carrier Y × Ctx.Carrier X → Ctx.Carrier Z × Ctx.Carrier X :=
      fun p ↦ ((Ctx.prodEquiv Y X).symm p, p.2)
    have hg : Measurable g := (Ctx.prodEquiv Y X).symm.measurable.prodMk measurable_snd
    have heq : (fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
        mZ (g p).1 (toILin ((fLin.mapPath γ₁) (g p).2) (γ₂Z (g p).1))) =
        fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
          m p.1 (toILin (fLin (γ₁ p.2)) (γ₂ p.2)) := by
      funext p
      dsimp only [g, mZ, γ₂Z]
      rw [MeasurablePath.precomp_apply, (Ctx.prodEquiv Y X).apply_symm_apply]
      rfl
    exact heq ▸ (hpair.comp hg)

/-- Joint product path measurability for `bilinIntegrableCone C₁ C₂ D`. -/
theorem bilin_mapPath_prod {C₁ C₂ D : IntegrableCone Ctx} (f : bilinIntegrableCone C₁ C₂ D)
    {X₁ X₂ : Ctx.Obj} (γ₁ : MeasurablePath C₁.toMeasurableCone X₁)
    (γ₂ : MeasurablePath C₂.toMeasurableCone X₂) :
    IsMeasurablePath D.toMeasurableCone (Ctx.prod X₁ X₂) (fun t ↦
      DFunLike.coe (F := IntegrableLinearMap C₂ D)
        (DFunLike.coe (F := IntegrableLinearMap C₁ (linHomIntegrableCone C₂ D)) f
          (γ₁ (Ctx.prodEquiv X₁ X₂ t).1))
        (γ₂ (Ctx.prodEquiv X₁ X₂ t).2)) :=
  bilin_mapPath f
    (γ₁.precomp (fun t ↦ (Ctx.prodEquiv X₁ X₂ t).1)
      (measurable_fst.comp (Ctx.prodEquiv X₁ X₂).measurable))
    (γ₂.precomp (fun t ↦ (Ctx.prodEquiv X₁ X₂ t).2)
      (measurable_snd.comp (Ctx.prodEquiv X₁ X₂).measurable))

/-- Bundled product measurable path `t ↦ f (γ₁ (e t).1) (γ₂ (e t).2)` for a bilinear map
`f : bilinIntegrableCone C₁ C₂ D`. -/
@[expose] noncomputable def bilinPathProd {C₁ C₂ D : IntegrableCone Ctx}
    (f : bilinIntegrableCone C₁ C₂ D) {X₁ X₂ : Ctx.Obj}
    (γ₁ : MeasurablePath C₁.toMeasurableCone X₁) (γ₂ : MeasurablePath C₂.toMeasurableCone X₂) :
    MeasurablePath D.toMeasurableCone (Ctx.prod X₁ X₂) where
  toFun t :=
    DFunLike.coe (F := IntegrableLinearMap C₂ D)
      (DFunLike.coe (F := IntegrableLinearMap C₁ (linHomIntegrableCone C₂ D)) f
        (γ₁ (Ctx.prodEquiv X₁ X₂ t).1))
      (γ₂ (Ctx.prodEquiv X₁ X₂ t).2)
  isMeasurablePath' := bilin_mapPath_prod f γ₁ γ₂

/-- Evaluation of `MeasureTheory.bilinPathProd`. -/
@[simp] theorem bilinPathProd_apply {C₁ C₂ D : IntegrableCone Ctx}
    (f : bilinIntegrableCone C₁ C₂ D) {X₁ X₂ : Ctx.Obj}
    (γ₁ : MeasurablePath C₁.toMeasurableCone X₁) (γ₂ : MeasurablePath C₂.toMeasurableCone X₂)
    (t : Ctx.Carrier (Ctx.prod X₁ X₂)) :
    bilinPathProd f γ₁ γ₂ t =
      DFunLike.coe (F := IntegrableLinearMap C₂ D)
        (DFunLike.coe (F := IntegrableLinearMap C₁ (linHomIntegrableCone C₂ D)) f
          (γ₁ (Ctx.prodEquiv X₁ X₂ t).1))
        (γ₂ (Ctx.prodEquiv X₁ X₂ t).2) := rfl

/-- Fubini compatibility of `bilinIntegrableCone C₁ C₂ D` with double product integrals. -/
theorem bilin_map_coneIntegral_prod {C₁ C₂ D : IntegrableCone Ctx}
    (f : bilinIntegrableCone C₁ C₂ D) {X₁ X₂ : Ctx.Obj}
    (β₁ : MeasurablePath C₁.toMeasurableCone X₁)
    (β₂ : MeasurablePath C₂.toMeasurableCone X₂)
    (μ₁ : Measure (Ctx.Carrier X₁)) [IsFiniteMeasure μ₁]
    (μ₂ : Measure (Ctx.Carrier X₂)) [IsFiniteMeasure μ₂] :
    DFunLike.coe (F := IntegrableLinearMap C₂ D)
        (DFunLike.coe (F := IntegrableLinearMap C₁ (linHomIntegrableCone C₂ D)) f
          (C₁.coneIntegral β₁ μ₁))
        (C₂.coneIntegral β₂ μ₂) =
      D.coneIntegral (bilinPathProd f β₁ β₂)
        ((μ₁.prod μ₂).map (Ctx.prodEquiv X₁ X₂).symm) := by
  let fLin : IntegrableLinearMap C₁ (linHomIntegrableCone C₂ D) := f
  let η : MeasurablePath (pathMeasurableCone Ctx X₂ D.toMeasurableCone) X₁ :=
    pathUnflattenHom D.toMeasurableCone X₁ X₂ (bilinPathProd f β₁ β₂)
  let η_swap : MeasurablePath (pathMeasurableCone Ctx X₁ D.toMeasurableCone) X₂ :=
    toMHomB (pathSwapIso D.toMeasurableCone X₁ X₂).hom η
  have h1 : toILin (fLin (C₁.coneIntegral β₁ μ₁)) (C₂.coneIntegral β₂ μ₂) =
      D.coneIntegral ((pathIntegrableCone Ctx X₁ D).coneIntegral η_swap μ₂) μ₁ := by
    have ha := congrArg (fun g : linHomIntegrableCone C₂ D ↦ toILin g (C₂.coneIntegral β₂ μ₂))
      (fLin.map_coneIntegral β₁ μ₁)
    have hb := linHomIntegrableCone_coneIntegral_coe_apply C₂ D (fLin.mapPath β₁) μ₁
      (C₂.coneIntegral β₂ μ₂)
    refine ha.trans (hb.trans (congrArg (fun ξ ↦ D.coneIntegral ξ μ₁) ?_))
    refine MeasurablePath.ext fun r₁ ↦ ?_
    have hc := (toILin (fLin (β₁ r₁))).map_coneIntegral β₂ μ₂
    have hd := pathIntegrableCone_coneIntegral_apply Ctx X₁ D η_swap μ₂ r₁
    refine (linHomEvalPath_apply _ _ r₁).trans <| hc.trans <|
      (congrArg (fun ξ ↦ D.coneIntegral ξ μ₂) ?_).trans hd.symm
    refine MeasurablePath.ext fun r₂ ↦ ?_
    have hsw := pathSwapIso_hom_apply D.toMeasurableCone X₁ X₂ η r₂ r₁
    have hunf := pathUnflattenHom_apply D.toMeasurableCone X₁ X₂ (bilinPathProd f β₁ β₂) r₁ r₂
    have hbp := bilinPathProd_apply f β₁ β₂ ((Ctx.prodEquiv X₁ X₂).symm (r₁, r₂))
    rw [(Ctx.prodEquiv X₁ X₂).apply_symm_apply] at hbp
    exact hbp.symm.trans
      (hunf.symm.trans (hsw.symm.trans (MeasurablePath.evalAt_apply r₁ η_swap r₂).symm))
  have h2 : D.coneIntegral ((pathIntegrableCone Ctx X₁ D).coneIntegral η_swap μ₂) μ₁ =
      D.coneIntegral (pathFlattenHom D.toMeasurableCone X₁ X₂ η)
        ((μ₁.prod μ₂).map (Ctx.prodEquiv X₁ X₂).symm) :=
    (coneIntegral_fubini_swap D X₁ X₂ η μ₁ μ₂).symm.trans
      (coneIntegral_fubini D X₁ X₂ η μ₁ μ₂)
  have hflat : pathFlattenHom D.toMeasurableCone X₁ X₂ η = bilinPathProd f β₁ β₂ := by
    refine MeasurablePath.ext fun t ↦ ?_
    exact (pathFlattenHom_apply D.toMeasurableCone X₁ X₂ η t).trans <|
      (pathUnflattenHom_apply D.toMeasurableCone X₁ X₂ (bilinPathProd f β₁ β₂)
        (Ctx.prodEquiv X₁ X₂ t).1 (Ctx.prodEquiv X₁ X₂ t).2).trans
        (congrArg (bilinPathProd f β₁ β₂) ((Ctx.prodEquiv X₁ X₂).symm_apply_apply t))
  exact h1.trans (h2.trans (by rw [hflat]))

/-- Pointwise evaluation of cone integration in `bilinIntegrableCone C₁ C₂ D`. -/
theorem bilinIntegrableCone_coneIntegral_apply {C₁ C₂ D : IntegrableCone Ctx}
    {X : Ctx.Obj} (η : MeasurablePath (bilinIntegrableCone C₁ C₂ D).toMeasurableCone X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] (x₁ : C₁) (x₂ : C₂) :
    DFunLike.coe (F := IntegrableLinearMap C₂ D)
        (DFunLike.coe (F := IntegrableLinearMap C₁ (linHomIntegrableCone C₂ D))
          ((bilinIntegrableCone C₁ C₂ D).coneIntegral η μ) x₁) x₂ =
      D.coneIntegral (linHomEvalPath (linHomEvalPath ⟨η, η.isMeasurablePath⟩ x₁) x₂) μ := by
  have h1 := linHomIntegrableCone_coneIntegral_coe_apply C₁ (linHomIntegrableCone C₂ D) η μ x₁
  have h1' : toILin (toILin ((bilinIntegrableCone C₁ C₂ D).coneIntegral η μ) x₁) x₂ =
      toILin ((linHomIntegrableCone C₂ D).coneIntegral
        (linHomEvalPath ⟨η, η.isMeasurablePath⟩ x₁) μ) x₂ :=
    congrArg (fun g : linHomIntegrableCone C₂ D ↦ toILin g x₂) h1
  exact h1'.trans (linHomIntegrableCone_coneIntegral_apply C₂ D _ μ x₂)

end Bilinear

/-! ### 3. Linear Hom Bifunctor, Unit Isomorphism, and Linear–Path Swap -/

section BifunctorAndUnit
variable {Ctx : MeasurabilityBase.{u}}

private noncomputable def linHomCompFun {C₁ C₂ D₁ D₂ : IntegrableCone Ctx}
    (h : IntegrableConeHom C₂ C₁) (g : IntegrableConeHom D₁ D₂)
    (f : IntegrableLinearMap C₁ D₁) : IntegrableLinearMap C₂ D₂ where
  toConeLinearMap :=
    g.toMeasurableConeHom.toConeHom.toConeLinearMap.comp
      (f.toConeLinearMap.comp h.toMeasurableConeHom.toConeHom.toConeLinearMap)
  map_measurablePath' := fun _ _ hγ ↦
    g.map_isMeasurablePath (f.map_isMeasurablePath (h.map_isMeasurablePath hγ))
  map_coneIntegral' := fun _ β μ _ ↦ by
    change g (f (h (C₂.coneIntegral β μ))) = D₂.coneIntegral _ μ
    rw [h.map_coneIntegral β μ, f.map_coneIntegral (h.toMeasurableConeHom.mapPath β) μ,
      g.map_coneIntegral (f.mapPath (h.toMeasurableConeHom.mapPath β)) μ]
    congr 1

/-- Action of the internal linear hom on morphisms: given `h : IntegrableConeHom C₂ C₁` and
`g : IntegrableConeHom D₁ D₂`, `linHomMap h g` sends `f ↦ g ∘ f ∘ h`. -/
noncomputable def linHomMap {C₁ C₂ D₁ D₂ : IntegrableCone Ctx}
    (h : IntegrableConeHom C₂ C₁) (g : IntegrableConeHom D₁ D₂) :
    IntegrableConeHom (linHomIntegrableCone C₁ D₁) (linHomIntegrableCone C₂ D₂) where
  toFun := linHomCompFun h g
  map_add' f₁ f₂ := IntegrableLinearMap.ext fun x ↦
    g.map_add (toILin f₁ (h x)) (toILin f₂ (h x))
  map_smul' a f := IntegrableLinearMap.ext fun x ↦ g.map_smul a (toILin f (h x))
  omegaContinuous' := by
    change Order.IsOmegaContinuous (linHomCompFun h g)
    rw [Order.isOmegaContinuous_iff_isLUB]
    intro u f hu hf
    have hmono : Monotone fun n ↦ linHomCompFun h g (u n) :=
      fun _ _ hmn x ↦ g.monotone (hu hmn (h x))
    exact (IntegrableLinearMap.isLUB_iff hmono).mpr fun x ↦
      Order.isOmegaContinuous_iff_isLUB.mp g.omegaContinuous
        (fun _ _ hmn ↦ hu hmn (h x)) ((IntegrableLinearMap.isLUB_iff hu).mp hf (h x))
  coneNorm_le' f := by
    refine IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun x hx ↦ ?_
    change coneNorm (g (toILin f (h x))) ≤ coneNorm (toILin f)
    calc coneNorm (g (toILin f (h x))) ≤ coneNorm (toILin f (h x)) := g.coneNorm_le _
      _ ≤ coneNorm (toILin f) * coneNorm (h x) := (toILin f).coneNorm_apply_le (h x)
      _ ≤ coneNorm (toILin f) * coneNorm x :=
          mul_le_mul_of_nonneg_left (h.coneNorm_le x) zero_le
      _ ≤ coneNorm (toILin f) * 1 :=
          mul_le_mul_of_nonneg_left (Order.mem_unitBall_iff.mp hx) zero_le
      _ = coneNorm (toILin f) := mul_one _
  map_measurablePath' X η₁ hη₁ := by
    let η₁' : MeasurablePath (linHomMeasurableCone C₁ D₁) X := ⟨η₁, hη₁⟩
    refine isMeasurablePath_linHom_iff.mpr ?_
    refine ⟨Order.isConeBounded_iff.mpr ⟨η₁'.pathNorm, ?_⟩, fun Y γ m hm ↦ ?_⟩
    · rintro _ ⟨r, rfl⟩
      refine IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun x hx ↦ ?_
      change coneNorm (g (toILin (η₁ r) (h x))) ≤ η₁'.pathNorm
      calc coneNorm (g (toILin (η₁ r) (h x))) ≤ coneNorm (toILin (η₁ r) (h x)) := g.coneNorm_le _
        _ ≤ coneNorm (toILin (η₁ r)) * coneNorm (h x) := (toILin (η₁ r)).coneNorm_apply_le (h x)
        _ ≤ η₁'.pathNorm * 1 := mul_le_mul (η₁'.coneNorm_apply_le_pathNorm r)
            ((h.coneNorm_le x).trans (Order.mem_unitBall_iff.mp hx)) zero_le zero_le
        _ = η₁'.pathNorm := mul_one _
    · let δ₁ := linHomEvalPathFamily η₁' (h.toMeasurableConeHom.mapPath γ)
      have hmeas := measurable_pair_comp_prodEquiv_symm_bilin
        (g.toMeasurableConeHom.mapPath (pathFlattenHom D₁.toMeasurableCone Y X δ₁)) hm
      have heq : (fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
          m p.1 ((g.toMeasurableConeHom.mapPath
            (pathFlattenHom D₁.toMeasurableCone Y X δ₁)) ((Ctx.prodEquiv Y X).symm p))) =
          fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
            m p.1 (g (toILin (η₁ p.2) (h (γ p.1)))) := by
        funext p
        have h1 := MeasurableConeHom.mapPath_apply g.toMeasurableConeHom
          (pathFlattenHom D₁.toMeasurableCone Y X δ₁) ((Ctx.prodEquiv Y X).symm p)
        have h2 := pathFlattenHom_apply D₁.toMeasurableCone Y X δ₁ ((Ctx.prodEquiv Y X).symm p)
        have h3 := congrArg (fun q : Ctx.Carrier Y × Ctx.Carrier X ↦
            DFunLike.coe (F := MeasurablePath D₁.toMeasurableCone X) (δ₁ q.1) q.2)
          ((Ctx.prodEquiv Y X).apply_symm_apply p)
        have h4 := congrArg (fun ξ : MeasurablePath D₁.toMeasurableCone X ↦ ξ p.2)
          (linHomEvalPathFamily_apply η₁' (h.toMeasurableConeHom.mapPath γ) p.1)
        exact congrArg (m p.1) (h1.trans (congrArg g (h2.trans (h3.trans h4))))
      exact heq ▸ hmeas
  map_coneIntegral' X η₁ μ _ := by
    refine IntegrableLinearMap.ext fun x ↦ ?_
    have h1 := linHomIntegrableCone_coneIntegral_coe_apply C₁ D₁ η₁ μ (h x)
    have hL : g (toILin ((linHomIntegrableCone C₁ D₁).coneIntegral η₁ μ) (h x)) =
        D₂.coneIntegral (g.toMeasurableConeHom.mapPath
          (linHomEvalPath ⟨η₁, η₁.isMeasurablePath⟩ (h x))) μ :=
      (congrArg g h1).trans (g.map_coneIntegral _ μ)
    refine hL.trans ?_
    refine Eq.trans ?_ (linHomIntegrableCone_coneIntegral_coe_apply C₂ D₂ _ μ x).symm
    exact congrArg (fun ξ ↦ D₂.coneIntegral ξ μ) (MeasurablePath.ext fun _ ↦ rfl)

/-- Unfolding identity for `MeasureTheory.linHomMap`. -/
theorem linHomMap_def {C₁ C₂ D₁ D₂ : IntegrableCone Ctx}
    (h : IntegrableConeHom C₂ C₁) (g : IntegrableConeHom D₁ D₂)
    (f : linHomIntegrableCone C₁ D₁) (x : C₂) :
    DFunLike.coe (F := IntegrableLinearMap C₂ D₂) (linHomMap h g f) x =
      g (DFunLike.coe (F := IntegrableLinearMap C₁ D₁) f (h x)) := by
  rfl

/-- Evaluation of `MeasureTheory.linHomMap`. -/
theorem linHomMap_apply {C₁ C₂ D₁ D₂ : IntegrableCone Ctx}
    (h : IntegrableConeHom C₂ C₁) (g : IntegrableConeHom D₁ D₂)
    (f : linHomIntegrableCone C₁ D₁) (x : C₂) :
    DFunLike.coe (F := IntegrableLinearMap C₂ D₂) (linHomMap h g f) x =
      g (DFunLike.coe (F := IntegrableLinearMap C₁ D₁) f (h x)) := by
  rfl

/-- `linHomMap` preserves identity morphisms. -/
@[simp] theorem linHomMap_id (C D : IntegrableCone Ctx) :
    linHomMap (IntegrableConeHom.id C) (IntegrableConeHom.id D) =
      IntegrableConeHom.id (linHomIntegrableCone C D) :=
  IntegrableConeHom.ext fun _ ↦ IntegrableLinearMap.ext fun _ ↦ rfl

/-- `linHomMap` preserves composition contravariantly in the first argument and covariantly in
the second argument. -/
theorem linHomMap_comp {C₁ C₂ C₃ D₁ D₂ D₃ : IntegrableCone Ctx}
    (h₁ : IntegrableConeHom C₂ C₁) (h₂ : IntegrableConeHom C₃ C₂)
    (g₁ : IntegrableConeHom D₁ D₂) (g₂ : IntegrableConeHom D₂ D₃) :
    linHomMap (h₁.comp h₂) (g₂.comp g₁) = (linHomMap h₂ g₂).comp (linHomMap h₁ g₁) :=
  IntegrableConeHom.ext fun _ ↦ IntegrableLinearMap.ext fun _ ↦ rfl

/-- The internal linear hom bifunctor
`linHomBifunctor : (IntegrableCone Ctx)ᵒᵖ ⥤ IntegrableCone Ctx ⥤ IntegrableCone Ctx`. -/
@[expose] noncomputable def linHomBifunctor (Ctx : MeasurabilityBase.{u}) :
    (IntegrableCone Ctx)ᵒᵖ ⥤ IntegrableCone Ctx ⥤ IntegrableCone Ctx where
  obj C :=
    { obj := fun D ↦ linHomIntegrableCone C.unop D
      map := fun g ↦ linHomMap (IntegrableConeHom.id C.unop) g
      map_id := fun D ↦ linHomMap_id C.unop D
      map_comp := fun f g ↦ IntegrableCone.hom_ext fun φ ↦ IntegrableLinearMap.ext fun x ↦ by
        simp only [IntegrableCone.comp_coe_apply, linHomMap_apply, IntegrableConeHom.id_apply] }
  map h :=
    { app := fun D ↦ linHomMap h.unop (IntegrableConeHom.id D)
      naturality := fun _ _ g ↦ IntegrableCone.hom_ext fun φ ↦ IntegrableLinearMap.ext fun x ↦ by
        simp only [IntegrableCone.comp_coe_apply, linHomMap_apply, IntegrableConeHom.id_apply] }
  map_id C := NatTrans.ext (funext fun D ↦ linHomMap_id C.unop D)
  map_comp f g := NatTrans.ext (funext fun D ↦ IntegrableCone.hom_ext fun φ ↦
    IntegrableLinearMap.ext fun x ↦ by
      simp only [NatTrans.comp_app, IntegrableCone.comp_coe_apply, linHomMap_apply,
        IntegrableConeHom.id_apply]
      rfl)

/-- Unfolding identity for `MeasureTheory.linHomBifunctor`. -/
theorem linHomBifunctor_def (Ctx : MeasurabilityBase.{u}) (C : (IntegrableCone Ctx)ᵒᵖ)
    (D : IntegrableCone Ctx) :
    ((linHomBifunctor Ctx).obj C).obj D = linHomIntegrableCone C.unop D := rfl

/-- Object action of `MeasureTheory.linHomBifunctor`. -/
@[simp] theorem linHomBifunctor_obj_obj (Ctx : MeasurabilityBase.{u}) (C : (IntegrableCone Ctx)ᵒᵖ)
    (D : IntegrableCone Ctx) :
    ((linHomBifunctor Ctx).obj C).obj D = linHomIntegrableCone C.unop D := rfl

/-- Covariant morphism action of `MeasureTheory.linHomBifunctor`. -/
@[simp] theorem linHomBifunctor_obj_map (Ctx : MeasurabilityBase.{u}) (C : (IntegrableCone Ctx)ᵒᵖ)
    {D₁ D₂ : IntegrableCone Ctx} (g : D₁ ⟶ D₂) :
    ((linHomBifunctor Ctx).obj C).map g = linHomMap (IntegrableConeHom.id C.unop) g := rfl

/-- Contravariant morphism action of `MeasureTheory.linHomBifunctor`. -/
@[simp] theorem linHomBifunctor_map_app (Ctx : MeasurabilityBase.{u})
    {C₁ C₂ : (IntegrableCone Ctx)ᵒᵖ} (h : C₁ ⟶ C₂) (D : IntegrableCone Ctx) :
    ((linHomBifunctor Ctx).map h).app D = linHomMap h.unop (IntegrableConeHom.id D) := rfl

/-- Covariant internal linear hom functor
`linHomFunctor C : IntegrableCone Ctx ⥤ IntegrableCone Ctx`. -/
@[expose] noncomputable def linHomFunctor {Ctx : MeasurabilityBase.{u}} (C : IntegrableCone Ctx) :
    IntegrableCone Ctx ⥤ IntegrableCone Ctx :=
  (linHomBifunctor Ctx).obj (Opposite.op C)

/-- Unfolding identity for `MeasureTheory.linHomFunctor`. -/
theorem linHomFunctor_def {Ctx : MeasurabilityBase.{u}} (C : IntegrableCone Ctx) :
    linHomFunctor C = (linHomBifunctor Ctx).obj (Opposite.op C) := rfl

/-- Object action of `MeasureTheory.linHomFunctor`. -/
@[simp] theorem linHomFunctor_obj {Ctx : MeasurabilityBase.{u}} (C D : IntegrableCone Ctx) :
    (linHomFunctor C).obj D = linHomIntegrableCone C D := rfl

/-- Morphism action of `MeasureTheory.linHomFunctor`. -/
@[simp] theorem linHomFunctor_map {Ctx : MeasurabilityBase.{u}} (C : IntegrableCone Ctx)
    {D₁ D₂ : IntegrableCone Ctx} (g : D₁ ⟶ D₂) :
    (linHomFunctor C).map g = linHomMap (IntegrableConeHom.id C) g := rfl

private theorem unit_lintegral_ne_top {Ctx : MeasurabilityBase.{u}} {X : Ctx.Obj}
    (β : MeasurablePath (unitIntegrableCone Ctx).toMeasurableCone X)
    (μ : Measure (Ctx.Carrier X)) [IsFiniteMeasure μ] :
    (∫⁻ r, ((β r).down : ℝ≥0∞) ∂μ) ≠ ⊤ := by
  have hle : (∫⁻ r, ((β r).down : ℝ≥0∞) ∂μ) ≤ (β.pathNorm : ℝ≥0∞) * μ Set.univ := by
    calc ∫⁻ r, ((β r).down : ℝ≥0∞) ∂μ
        ≤ ∫⁻ _, (β.pathNorm : ℝ≥0∞) ∂μ :=
          lintegral_mono fun r ↦ ENNReal.coe_le_coe.mpr (β.coneNorm_apply_le_pathNorm r)
      _ = (β.pathNorm : ℝ≥0∞) * μ Set.univ := lintegral_const _
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top μ Set.univ)) hle

private theorem uliftNNRealEval_mem_unitTests (Ctx : MeasurabilityBase.{u}) :
    (fun _ : Ctx.Carrier Ctx.zero ↦ uliftNNRealEval.{u}) ∈
      (unitMeasurableCone Ctx).ms.tests Ctx.zero := by
  change (fun _ : Ctx.Carrier Ctx.zero ↦ uliftNNRealEval.{u}) ∈
    (unitMeasurabilityStructure Ctx).tests Ctx.zero
  rw [unitMeasurabilityStructure_tests]
  exact Set.mem_singleton _

/-- Canonical integrable linear map `ptLinearMap x : unitIntegrableCone Ctx → C` mapping
`u ↦ u.down • x` for any `x : C`. -/
noncomputable def ptLinearMap {Ctx : MeasurabilityBase.{u}} {C : IntegrableCone Ctx} (x : C) :
    IntegrableLinearMap (unitIntegrableCone Ctx) C where
  toFun u := u.down • x
  map_add' u₁ u₂ := add_smul u₁.down u₂.down x
  map_smul' a u := mul_smul a u.down x
  omegaContinuous' := by
    have hdown : Order.IsOmegaContinuous (Order.ULiftCone.down : unitIntegrableCone Ctx → ℝ≥0) := by
      rw [Order.isOmegaContinuous_iff_isLUB]
      intro u a _ ha
      refine ⟨by rintro _ ⟨n, rfl⟩; exact (Order.ULiftCone.le_iff _ _).mp (ha.1 ⟨n, rfl⟩),
        fun b hb ↦ (Order.ULiftCone.le_iff a (Order.ULiftCone.up b)).mp
          (ha.2 (by rintro _ ⟨n, rfl⟩; exact (Order.ULiftCone.le_iff _ _).mpr (hb ⟨n, rfl⟩)))⟩
    exact hdown.smul_of_isOmegaContinuous (Order.isOmegaContinuous_const x)
  map_measurablePath' X β hβ := by
    let β' : MeasurablePath (unitMeasurableCone Ctx) X := ⟨β, hβ⟩
    refine isMeasurablePath_iff.mpr
      ⟨Order.isConeBounded_iff.mpr ⟨β'.pathNorm * coneNorm x, ?_⟩, fun Y m hm ↦ ?_⟩
    · rintro _ ⟨r, rfl⟩
      change coneNorm ((β r).down • x) ≤ β'.pathNorm * coneNorm x
      rw [coneNorm_smul]
      exact mul_le_mul_of_nonneg_right (β'.coneNorm_apply_le_pathNorm r) zero_le
    · change Measurable fun p : Ctx.Carrier Y × Ctx.Carrier X ↦ m p.1 ((β p.2).down • x)
      have heq : (fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
            uliftNNRealEval.{u} (β' p.2) * m p.1 x) =
          fun p : Ctx.Carrier Y × Ctx.Carrier X ↦ m p.1 ((β p.2).down • x) := by
        funext p
        exact (congrArg (· * m p.1 x) (uliftNNRealEval_apply (β' p.2))).trans
          ((m p.1).map_smul (β p.2).down x).symm
      exact heq ▸ (((β'.measurable_test_comp (uliftNNRealEval_mem_unitTests Ctx)).comp
        measurable_snd).mul ((C.ms.measurable_eval hm x).comp measurable_fst))
  map_coneIntegral' X β μ _ := by
    refine C.ms.sep _ _ fun m hm ↦ ENNReal.coe_inj.mp ?_
    change (m default (((unitIntegrableCone Ctx).coneIntegral β μ).down • x) : ℝ≥0∞) = _
    rw [unitIntegrableCone_coneIntegral_eq]
    have hβ_meas : Measurable fun r : Ctx.Carrier X ↦ ((β r).down : ℝ≥0∞) := by
      have hm0 := (β.measurable_test_comp (uliftNNRealEval_mem_unitTests Ctx)).coe_nnreal_ennreal
      have heq : (fun r : Ctx.Carrier X ↦ ((uliftNNRealEval.{u} (β r) : ℝ≥0) : ℝ≥0∞)) =
          fun r : Ctx.Carrier X ↦ ((β r).down : ℝ≥0∞) :=
        funext fun r ↦ congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (uliftNNRealEval_apply (β r))
      exact heq ▸ hm0
    refine Eq.trans ?_ (C.test_coneIntegral _ μ hm).symm
    calc (m default (((∫⁻ r, ((β r).down : ℝ≥0∞) ∂μ).toNNReal) • x) : ℝ≥0∞)
        = ((∫⁻ r, ((β r).down : ℝ≥0∞) ∂μ).toNNReal : ℝ≥0∞) * (m default x : ℝ≥0∞) := by
          rw [(m default).map_smul, smul_eq_mul, ENNReal.coe_mul]
      _ = (∫⁻ r, ((β r).down : ℝ≥0∞) ∂μ) * (m default x : ℝ≥0∞) := by
          rw [ENNReal.coe_toNNReal (unit_lintegral_ne_top β μ)]
      _ = ∫⁻ r, ((β r).down : ℝ≥0∞) * (m default x : ℝ≥0∞) ∂μ :=
          (lintegral_mul_const _ hβ_meas).symm
      _ = ∫⁻ r, (m default ((β r).down • x) : ℝ≥0∞) ∂μ :=
          lintegral_congr fun r ↦ by rw [(m default).map_smul, smul_eq_mul, ENNReal.coe_mul]

/-- Evaluation of `MeasureTheory.ptLinearMap`. -/
theorem ptLinearMap_apply {Ctx : MeasurabilityBase.{u}} {C : IntegrableCone Ctx}
    (x : C) (u : unitIntegrableCone Ctx) : ptLinearMap x u = u.down • x := by
  rfl

/-- The operator cone norm of `MeasureTheory.ptLinearMap x` equals `coneNorm x`. -/
theorem coneNorm_ptLinearMap {Ctx : MeasurabilityBase.{u}} {C : IntegrableCone Ctx}
    (x : C) : coneNorm (ptLinearMap x) = coneNorm x := by
  apply le_antisymm
  · refine IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun u hu ↦ ?_
    change coneNorm (u.down • x) ≤ coneNorm x
    rw [coneNorm_smul]
    exact (mul_le_mul_of_nonneg_right (Order.mem_unitBall_iff.mp hu) zero_le).trans_eq (one_mul _)
  · have h1 : ptLinearMap x (Order.ULiftCone.up (1 : ℝ≥0)) = x :=
      (ptLinearMap_apply x (Order.ULiftCone.up (1 : ℝ≥0))).trans (one_smul ℝ≥0 x)
    calc coneNorm x = coneNorm (ptLinearMap x (Order.ULiftCone.up (1 : ℝ≥0))) :=
          congrArg coneNorm h1.symm
      _ ≤ coneNorm (ptLinearMap x) * coneNorm (Order.ULiftCone.up (1 : ℝ≥0) :
            unitIntegrableCone Ctx) := (ptLinearMap x).coneNorm_apply_le _
      _ = coneNorm (ptLinearMap x) := mul_one _

/-- Canonical morphism `ptIntegrableConeHom x hx : IntegrableConeHom (unitIntegrableCone Ctx) C`
for any element `x : C` with `coneNorm x ≤ 1`. -/
noncomputable def ptIntegrableConeHom {Ctx : MeasurabilityBase.{u}} {C : IntegrableCone Ctx}
    (x : C) (hx : coneNorm x ≤ 1) : IntegrableConeHom (unitIntegrableCone Ctx) C :=
  (ptLinearMap x).toIntegrableConeHom ((coneNorm_ptLinearMap x).le.trans hx)

/-- Evaluation of `MeasureTheory.ptIntegrableConeHom`. -/
theorem ptIntegrableConeHom_apply {Ctx : MeasurabilityBase.{u}} {C : IntegrableCone Ctx}
    (x : C) (hx : coneNorm x ≤ 1) (u : unitIntegrableCone Ctx) :
    ptIntegrableConeHom x hx u = u.down • x := by
  rfl

/-- Left unit isomorphism `linHomIntegrableCone (unitIntegrableCone Ctx) C ≅ C` in
`IntegrableCone Ctx` identifying `f` with `f (ULiftCone.up 1)` and `x` with `ptLinearMap x`. -/
noncomputable def linHomUnitIsoSelf (C : IntegrableCone Ctx) :
    linHomIntegrableCone (unitIntegrableCone Ctx) C ≅ C where
  hom :=
    { toFun := fun f ↦ toILin f (Order.ULiftCone.up (1 : ℝ≥0))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      omegaContinuous' := Order.isOmegaContinuous_iff_isLUB.mpr fun _ _ hu hf ↦
        (IntegrableLinearMap.isLUB_iff hu).mp hf (Order.ULiftCone.up (1 : ℝ≥0))
      coneNorm_le' := fun f ↦
        ((toILin f).coneNorm_apply_le (Order.ULiftCone.up (1 : ℝ≥0))).trans_eq (mul_one _)
      map_measurablePath' := fun X η hη ↦
        (linHomEvalPath ⟨η, hη⟩ (Order.ULiftCone.up (1 : ℝ≥0))).isMeasurablePath
      map_coneIntegral' := fun X η μ _ ↦ by
        have h1 := linHomIntegrableCone_coneIntegral_coe_apply (unitIntegrableCone Ctx) C η μ
          (Order.ULiftCone.up (1 : ℝ≥0))
        exact h1.trans (congrArg (fun ξ ↦ C.coneIntegral ξ μ) (MeasurablePath.ext fun _ ↦ rfl)) }
  inv :=
    { toFun := ptLinearMap
      map_add' := fun x y ↦ IntegrableLinearMap.ext fun u ↦ smul_add u.down x y
      map_smul' := fun a x ↦ IntegrableLinearMap.ext fun u ↦ smul_comm u.down a x
      omegaContinuous' := by
        change Order.IsOmegaContinuous (fun x : C ↦ ptLinearMap x)
        rw [Order.isOmegaContinuous_iff_isLUB]
        intro u x hu hx
        have hmono : Monotone fun n ↦ ptLinearMap (u n) :=
          fun _ _ hmn v ↦ Order.Precone.smul_le_smul_left (hu hmn)
        refine (IntegrableLinearMap.isLUB_iff hmono).mpr fun v ↦ ?_
        exact Order.isOmegaContinuous_iff_isLUB.mp
          (Order.IsOmegaContinuous.const_smul v.down Order.IsOmegaContinuous.id) hu hx
      coneNorm_le' := fun x ↦ (coneNorm_ptLinearMap x).le
      map_measurablePath' := fun X γ hγ ↦ by
        let γ' : MeasurablePath C.toMeasurableCone X := ⟨γ, hγ⟩
        refine isMeasurablePath_linHom_iff.mpr ?_
        refine ⟨Order.isConeBounded_iff.mpr ⟨γ'.pathNorm, ?_⟩, fun Y β m hm ↦ ?_⟩
        · rintro _ ⟨r, rfl⟩
          exact (coneNorm_ptLinearMap (γ r)).le.trans (γ'.coneNorm_apply_le_pathNorm r)
        · have heq : (fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
              uliftNNRealEval.{u} (β p.1) * m p.1 (γ p.2)) =
              fun p : Ctx.Carrier Y × Ctx.Carrier X ↦
                m p.1 (ptLinearMap (γ p.2) (β p.1)) := by
            funext p
            exact (congrArg (· * m p.1 (γ p.2)) (uliftNNRealEval_apply (β p.1))).trans <|
              ((m p.1).map_smul (β p.1).down (γ p.2)).symm.trans
                (congrArg (m p.1) (ptLinearMap_apply (γ p.2) (β p.1)).symm)
          exact heq ▸ (((β.measurable_test_comp (uliftNNRealEval_mem_unitTests Ctx)).comp
            measurable_fst).mul (γ'.isMeasurablePath.measurable_pair hm))
      map_coneIntegral' := fun X β μ _ ↦ by
        refine IntegrableLinearMap.ext fun u ↦ ?_
        have h1 : ptLinearMap (C.coneIntegral β μ) u = u.down • C.coneIntegral β μ :=
          ptLinearMap_apply (C.coneIntegral β μ) u
        have h2 : u.down • C.coneIntegral β μ =
            C.coneIntegral ⟨fun r ↦ u.down • β r, β.isMeasurablePath.smul u.down⟩ μ :=
          (C.coneIntegral_smul u.down β μ).symm
        exact h1.trans <| h2.trans <|
          (congrArg (fun ξ ↦ C.coneIntegral ξ μ)
            (MeasurablePath.ext fun r ↦ (ptLinearMap_apply (β r) u).symm)).trans
            (linHomIntegrableCone_coneIntegral_coe_apply (unitIntegrableCone Ctx) C _ μ u).symm }
  hom_inv_id := IntegrableCone.hom_ext fun f ↦ IntegrableLinearMap.ext fun u ↦ by
    let u' : Order.ULiftCone ℝ≥0 := u
    have hu : u'.down • (Order.ULiftCone.up (1 : ℝ≥0) : unitIntegrableCone Ctx) = u :=
      Order.ULiftCone.ext (by simp [u'])
    have h1 : ptLinearMap (toILin f (Order.ULiftCone.up (1 : ℝ≥0))) u =
        u'.down • toILin f (Order.ULiftCone.up (1 : ℝ≥0)) :=
      ptLinearMap_apply _ u
    exact h1.trans (((toILin f).map_smul u'.down (Order.ULiftCone.up (1 : ℝ≥0))).symm.trans
      (congrArg (toILin f) hu))
  inv_hom_id := IntegrableCone.hom_ext fun x ↦ one_smul ℝ≥0 x

/-- Evaluation of `(linHomUnitIsoSelf C).hom`. -/
theorem linHomUnitIsoSelf_hom_apply (C : IntegrableCone Ctx)
    (f : linHomIntegrableCone (unitIntegrableCone Ctx) C) :
    DFunLike.coe (F := IntegrableConeHom (linHomIntegrableCone (unitIntegrableCone Ctx) C) C)
        (linHomUnitIsoSelf C).hom f =
      DFunLike.coe (F := IntegrableLinearMap (unitIntegrableCone Ctx) C) f
        (Order.ULiftCone.up (1 : ℝ≥0)) := by
  rfl

/-- Evaluation of `(linHomUnitIsoSelf C).inv`. -/
theorem linHomUnitIsoSelf_inv_apply (C : IntegrableCone Ctx) (x : C) :
    DFunLike.coe (F := IntegrableConeHom C (linHomIntegrableCone (unitIntegrableCone Ctx) C))
      (linHomUnitIsoSelf C).inv x = ptLinearMap x := by
  rfl

/-- Canonical isomorphism
`linHomIntegrableCone B (pathIntegrableCone Ctx X (linHomIntegrableCone C D)) ≅
linHomIntegrableCone C (pathIntegrableCone Ctx X (linHomIntegrableCone B D))`
in `IntegrableCone Ctx`. -/
@[expose] noncomputable def linHomPathSwapIso (B C D : IntegrableCone Ctx) (X : Ctx.Obj) :
    linHomIntegrableCone B (pathIntegrableCone Ctx X (linHomIntegrableCone C D)) ≅
      linHomIntegrableCone C (pathIntegrableCone Ctx X (linHomIntegrableCone B D)) :=
  (linHomFunctor B).mapIso (linPathSwapIntegrableIso C X D).symm ≪≫
    linHomSwapIso B C (pathIntegrableCone Ctx X D) ≪≫
    (linHomFunctor C).mapIso (linPathSwapIntegrableIso B X D)

/-- Argument-swapping operation: given
`f : IntegrableConeHom B (pathIntegrableCone Ctx X (linHomIntegrableCone C D))`,
produces `IntegrableConeHom C (pathIntegrableCone Ctx X (linHomIntegrableCone B D))` mapping
`y ↦ fun r x ↦ f x r y`. -/
@[expose] noncomputable def linHomPathSwap {B C D : IntegrableCone Ctx} {X : Ctx.Obj}
    (f : IntegrableConeHom B (pathIntegrableCone Ctx X (linHomIntegrableCone C D))) :
    IntegrableConeHom C (pathIntegrableCone Ctx X (linHomIntegrableCone B D)) :=
  (DFunLike.coe (F := IntegrableConeHom
      (linHomIntegrableCone B (pathIntegrableCone Ctx X (linHomIntegrableCone C D)))
      (linHomIntegrableCone C (pathIntegrableCone Ctx X (linHomIntegrableCone B D))))
    (linHomPathSwapIso B C D X).hom f.toIntegrableLinearMap).toIntegrableConeHom
    (((linHomPathSwapIso B C D X).hom : IntegrableConeHom _ _).coneNorm_le
      f.toIntegrableLinearMap |>.trans f.coneNorm_toIntegrableLinearMap_le)

/-- Unfolding identity for `MeasureTheory.linHomPathSwap`. -/
theorem linHomPathSwap_def {B C D : IntegrableCone Ctx} {X : Ctx.Obj}
    (f : IntegrableConeHom B (pathIntegrableCone Ctx X (linHomIntegrableCone C D))) :
    (linHomPathSwap f : C → pathIntegrableCone Ctx X (linHomIntegrableCone B D)) =
      DFunLike.coe (F := IntegrableLinearMap C
        (pathIntegrableCone Ctx X (linHomIntegrableCone B D)))
        (DFunLike.coe (F := IntegrableConeHom
          (linHomIntegrableCone B (pathIntegrableCone Ctx X (linHomIntegrableCone C D)))
          (linHomIntegrableCone C (pathIntegrableCone Ctx X (linHomIntegrableCone B D))))
          (linHomPathSwapIso B C D X).hom f.toIntegrableLinearMap) := by
  rfl

/-- Evaluation of `MeasureTheory.linHomPathSwap`. -/
theorem linHomPathSwap_apply {B C D : IntegrableCone Ctx} {X : Ctx.Obj}
    (f : IntegrableConeHom B (pathIntegrableCone Ctx X (linHomIntegrableCone C D)))
    (y : C) (r : Ctx.Carrier X) (x : B) :
    DFunLike.coe (F := IntegrableLinearMap B D)
        (DFunLike.coe (F := MeasurablePath (linHomMeasurableCone B D) X)
          (linHomPathSwap f y) r) x =
      DFunLike.coe (F := IntegrableLinearMap C D)
        (DFunLike.coe (F := MeasurablePath (linHomMeasurableCone C D) X) (f x) r) y := by
  let f₁ : linHomIntegrableCone B (linHomIntegrableCone C (pathIntegrableCone Ctx X D)) :=
    linHomMap (IntegrableConeHom.id B) (linPathSwapIntegrableIso C X D).inv
      f.toIntegrableLinearMap
  let f₂ : linHomIntegrableCone C (linHomIntegrableCone B (pathIntegrableCone Ctx X D)) :=
    toIHomB (linHomSwapIso B C (pathIntegrableCone Ctx X D)).hom f₁
  let f₃ : linHomIntegrableCone C (pathIntegrableCone Ctx X (linHomIntegrableCone B D)) :=
    linHomMap (IntegrableConeHom.id C) (linPathSwapIntegrableIso B X D).hom f₂
  have h0 : linHomPathSwap f y = toILin f₃ y := rfl
  have h1 : toILin f₃ y =
      toIHomB (linPathSwapIntegrableIso B X D).hom (toILin f₂ y) :=
    linHomMap_apply (IntegrableConeHom.id C) (linPathSwapIntegrableIso B X D).hom f₂ y
  have h2 := linPathSwapIntegrableIso_hom_apply B X D (toILin f₂ y) r x
  have h3 := linHomSwapIso_hom_apply B C (pathIntegrableCone Ctx X D) f₁ y x
  have h4 := linHomMap_apply (IntegrableConeHom.id B) (linPathSwapIntegrableIso C X D).inv
    f.toIntegrableLinearMap x
  have h5 := linPathSwapIntegrableIso_inv_apply C X D (f x) y r
  have h01 :
      DFunLike.coe (F := IntegrableLinearMap B D)
          (DFunLike.coe (F := MeasurablePath (linHomMeasurableCone B D) X)
            (linHomPathSwap f y) r) x =
        DFunLike.coe (F := IntegrableLinearMap B D)
          (DFunLike.coe (F := MeasurablePath (linHomMeasurableCone B D) X)
            (toIHomB (linPathSwapIntegrableIso B X D).hom (toILin f₂ y)) r) x :=
    congrArg (fun γ : pathIntegrableCone Ctx X (linHomIntegrableCone B D) ↦
      DFunLike.coe (F := IntegrableLinearMap B D)
        (DFunLike.coe (F := MeasurablePath (linHomMeasurableCone B D) X) γ r) x)
      (h0.trans h1)
  have h34 :
      DFunLike.coe (F := MeasurablePath D.toMeasurableCone X) (toILin (toILin f₂ y) x) r =
        DFunLike.coe (F := MeasurablePath D.toMeasurableCone X)
          (toILin (toIHomB (linPathSwapIntegrableIso C X D).inv (f x)) y) r :=
    congrArg (fun γ : pathIntegrableCone Ctx X D ↦
      DFunLike.coe (F := MeasurablePath D.toMeasurableCone X) γ r)
      (h3.trans (congrArg (fun g : linHomIntegrableCone C (pathIntegrableCone Ctx X D) ↦
        toILin g y) h4))
  exact h01.trans (h2.trans (h34.trans h5))

end BifunctorAndUnit

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness: on `C = unitIntegrableCone Ctx`, the identity morphism in
`linHomIntegrableCone C C` is nonzero, has operator cone norm `1`, and is detected by an
arity-zero `linHomTest` evaluating to `1`. -/
theorem linHomIntegrableCone_unit_witness (Ctx : MeasurabilityBase.{u}) :
    let C := unitIntegrableCone Ctx
    let idLin := IntegrableLinearMap.id C
    idLin ≠ 0 ∧ coneNorm idLin = 1 ∧
      ∃ t ∈ (linHomIntegrableCone C C).ms.tests Ctx.zero, t default idLin = 1 := by
  intro C idLin
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    exact one_ne_zero (congrArg Order.ULiftCone.down
      (DFunLike.congr_fun h0 (Order.ULiftCone.up (1 : ℝ≥0))))
  · apply le_antisymm
    · exact IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun u hu ↦
        Order.mem_unitBall_iff.mp hu
    · calc (1 : ℝ≥0) = coneNorm (idLin (Order.ULiftCone.up (1 : ℝ≥0))) := rfl
        _ ≤ coneNorm idLin * coneNorm (Order.ULiftCone.up (1 : ℝ≥0) : C) :=
          idLin.coneNorm_apply_le _
        _ = coneNorm idLin := mul_one _
  · let γ := MeasurablePath.const C.toMeasurableCone Ctx.zero
      (Order.ULiftCone.up (1 : ℝ≥0) : C)
    have hγ : γ.pathNorm ≤ 1 := by
      refine MeasurablePath.pathNorm_le_of_forall fun _ ↦ le_rfl
    let m : Ctx.Carrier Ctx.zero → Order.ConeDual C.toMeasurableCone :=
      fun _ ↦ uliftNNRealEval.{u}
    have hm : m ∈ C.ms.tests Ctx.zero := uliftNNRealEval_mem_unitTests Ctx
    refine ⟨linHomTest γ m hm, linHomTest_mem_tests γ hγ m hm, ?_⟩
    exact (linHomTest_apply γ m hm default idLin).trans
      (uliftNNRealEval_apply (Order.ULiftCone.up (1 : ℝ≥0)))

/-- Non-vacuity witness for cone integration in `linHomIntegrableCone C C`: integrating the
constant path at `IntegrableLinearMap.id C` against `Measure.dirac r₀ + Measure.dirac r₀`
yields `2 • IntegrableLinearMap.id C ≠ 0` of cone norm `2`. -/
theorem linHomIntegrableCone_coneIntegral_witness (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (r₀ : Ctx.Carrier X) :
    let C := unitIntegrableCone Ctx
    let η : MeasurablePath (linHomIntegrableCone C C).toMeasurableCone X :=
      MeasurablePath.const (linHomIntegrableCone C C).toMeasurableCone X
        (IntegrableLinearMap.id C)
    let μ : Measure (Ctx.Carrier X) := Measure.dirac r₀ + Measure.dirac r₀
    (linHomIntegrableCone C C).coneIntegral η μ = (2 : ℝ≥0) • IntegrableLinearMap.id C ∧
      ((2 : ℝ≥0) • IntegrableLinearMap.id C : linHomIntegrableCone C C) ≠ 0 ∧
      coneNorm ((2 : ℝ≥0) • IntegrableLinearMap.id C : linHomIntegrableCone C C) = 2 := by
  intro C η μ
  have hmass : (μ Set.univ).toNNReal = 2 := by
    simp only [μ, FunLike.coe_add, Pi.add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, one_add_one_eq_two]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have hconst := (linHomIntegrableCone C C).coneIntegral_const X
      (IntegrableLinearMap.id C : linHomIntegrableCone C C) μ
    exact hconst.trans (by rw [hmass]; rfl)
  · intro h0
    have h := congrArg Order.ULiftCone.down
      (DFunLike.congr_fun (show (2 : ℝ≥0) • IntegrableLinearMap.id C = 0 from h0)
        (Order.ULiftCone.up (1 : ℝ≥0)))
    have hL : (((2 : ℝ≥0) • IntegrableLinearMap.id C) (Order.ULiftCone.up (1 : ℝ≥0))).down = 2 :=
      mul_one (2 : ℝ≥0)
    have h2 : (2 : ℝ≥0) = 0 := hL.symm.trans h
    norm_num at h2
  · rw [coneNorm_smul, (linHomIntegrableCone_unit_witness Ctx).2.1, mul_one]

end Witnesses

end MeasureTheory
