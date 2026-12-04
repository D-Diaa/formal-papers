module

public import PaperLib.MeasureTheory.Integral.IntegrableConeTensor
public import PaperLib.MeasureTheory.Integral.IntegrableConeCategory
public import PaperLib.CategoryTheory.Yoneda.HomEquivIso
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Path–Integral Isomorphism, Substochastic Kernels, and Monoidal Measure Functor

Categorical properties of cone integration over `Ctx : MeasurabilityBase.{u}` under standard Lean
axioms: the path–integral natural isomorphism (`coneIntegralPathIso`, `coneIntegralPathNatIso`),
Dirac density (`eq_of_eq_on_finiteMeasureDirac`, `coneTensor_finiteMeasure_hom_ext`), the path
adjunction (`tensorLeftFiniteMeasureAdj`), the category `SubStochKernel Ctx` with its full and
faithful embedding `subStochKernelToIntegrableCone` and equivalence
`subStochKernelEquivProbabilityKernel`, the cartesian monoidal structure on `Ctx.Obj` and strong
monoidal structure on `finiteMeasureIntegrableFunctor Ctx` (`finiteMeasureZeroIsoUnit`,
`finiteMeasureProdIsoTensor`, `instMonoidalFiniteMeasureIntegrableFunctor`), and non-vacuity
witnesses (`coneIntegralPathIso_witness`, `subStochKernel_witness`).
-/

public section

open CategoryTheory MonoidalCategory Order.PositiveCone
open scoped NNReal ENNReal

namespace MeasureTheory

universe u

variable {Ctx : MeasurabilityBase.{u}}

/-! ### 1. Path–Integral Isomorphism -/

section PathIntegralIso

private theorem measure_map_dirac_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {f : α → β} (hf : Measurable f) (a : α) :
    Measure.map f (Measure.dirac a) = Measure.dirac (f a) := by
  ext s hs
  rw [Measure.map_apply hf hs, Measure.dirac_apply' a (hf hs), Measure.dirac_apply' (f a) hs]; rfl

private theorem measurable_finiteMeasurePath_toMeasure {X Y : Ctx.Obj}
    (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx (Ctx.Carrier X)) Y) :
    Measurable (fun s ↦ ((κ s).toFiniteMeasure : Measure (Ctx.Carrier X))) := by
  refine Measure.measurable_of_measurable_coe _ fun U hU ↦ ?_
  have heq : (fun s ↦ ((κ s).toFiniteMeasure : Measure (Ctx.Carrier X)) U) =
      ENNReal.ofNNReal ∘ fun s ↦ (κ s).toFiniteMeasure U :=
    funext fun s ↦ (FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure _ U).symm
  rw [heq]; exact measurable_coe_nnreal_ennreal.comp
    (measurable_finiteMeasure_apply_of_measurablePath κ hU)

private theorem finiteMeasureCone_integral_toMeasure_eq_bind {X Y : Ctx.Obj}
    (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx (Ctx.Carrier X)) Y)
    (ν : Measure (Ctx.Carrier Y)) [IsFiniteMeasure ν] :
    (((finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)).coneIntegral κ ν).toFiniteMeasure :
      Measure (Ctx.Carrier X)) =
      ν.bind (fun s ↦ ((κ s).toFiniteMeasure : Measure (Ctx.Carrier X))) := by
  ext U hU
  rw [Measure.bind_apply hU (measurable_finiteMeasurePath_toMeasure κ).aemeasurable,
    ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact (finiteMeasureIntegrableCone_coneIntegral_apply Ctx (Ctx.Carrier X) κ ν hU).trans
    (lintegral_congr fun s ↦ FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure _ U)

/-- Integrating a measurable path `β` against a cone integral of finite measures equals
integrating `s ↦ B.coneIntegral β (κ s)` against `ν`. -/
theorem coneIntegral_finiteMeasureIntegral (B : IntegrableCone Ctx) {X Y : Ctx.Obj}
    (β : MeasurablePath B.toMeasurableCone X)
    (κ : MeasurablePath (finiteMeasureMeasurableCone Ctx (Ctx.Carrier X)) Y)
    (ν : Measure (Ctx.Carrier Y)) [IsFiniteMeasure ν] :
    B.coneIntegral β
        (((finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)).coneIntegral κ ν).toFiniteMeasure :
          Measure (Ctx.Carrier X)) =
      B.coneIntegral (measurablePathConeIntegral B
        (MeasurablePath.const (pathMeasurableCone Ctx X B.toMeasurableCone) Y β) κ) ν := by
  refine B.coneIntegral_eq_of_hasConeIntegral (hasConeIntegral_iff.mpr fun m hm ↦ ?_)
  have hmeas_mβ : Measurable (fun r : Ctx.Carrier X ↦ (m default (β r) : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp (β.measurable_test_comp hm)
  rw [B.test_coneIntegral _ ν hm, finiteMeasureCone_integral_toMeasure_eq_bind κ ν,
    Measure.lintegral_bind (measurable_finiteMeasurePath_toMeasure κ).aemeasurable
      hmeas_mβ.aemeasurable]
  refine lintegral_congr fun s ↦ ?_
  rw [measurablePathConeIntegral_apply]
  exact B.test_coneIntegral β ((κ s).toFiniteMeasure : Measure (Ctx.Carrier X)) hm

/-- Cone integration of a measurable path `β : pathIntegrableCone Ctx X B` against finite
measures defines an integrable linear map `finiteMeasureIntegrableCone Ctx (Ctx.Carrier X) → B`. -/
noncomputable def coneIntegralLinearMap (B : IntegrableCone Ctx) (X : Ctx.Obj)
    (β : pathIntegrableCone Ctx X B) :
    linHomIntegrableCone (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B where
  toFun μ := B.coneIntegral β (μ.toFiniteMeasure : Measure (Ctx.Carrier X))
  map_add' μ₁ μ₂ := by
    have h := coneIntegralPair_add_right B X β μ₁ μ₂
    rw [coneIntegralPair_apply, coneIntegralPair_apply, coneIntegralPair_apply] at h; exact h
  map_smul' a μ := by
    have h := coneIntegralPair_smul_right B X a β μ
    rw [coneIntegralPair_apply, coneIntegralPair_apply] at h; exact h
  omegaContinuous' := isOmegaContinuous_coneIntegral_right B X β
  map_measurablePath' Y κ hκ :=
    isMeasurablePath_coneIntegral B
      (MeasurablePath.const (pathMeasurableCone Ctx X B.toMeasurableCone) Y β) ⟨κ, hκ⟩
  map_coneIntegral' Y κ ν _ := by
    let β' : MeasurablePath B.toMeasurableCone X := β
    let κ' : MeasurablePath (finiteMeasureMeasurableCone Ctx (Ctx.Carrier X)) Y := κ
    refine (coneIntegral_finiteMeasureIntegral B β' κ' ν).trans
      (congrArg (fun p ↦ B.coneIntegral p ν) (MeasurablePath.ext fun s ↦ ?_))
    exact measurablePathConeIntegral_apply B
      (MeasurablePath.const (pathMeasurableCone Ctx X B.toMeasurableCone) Y β') κ' s

/-- Pointwise evaluation of `coneIntegralLinearMap`. -/
@[simp] theorem coneIntegralLinearMap_apply (B : IntegrableCone Ctx) (X : Ctx.Obj)
    (β : pathIntegrableCone Ctx X B) (μ : finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) :
    DFunLike.coe (F := IntegrableLinearMap (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B)
      (coneIntegralLinearMap B X β) μ =
      B.coneIntegral β (μ.toFiniteMeasure : Measure (Ctx.Carrier X)) := by rfl

/-- The operator norm of `coneIntegralLinearMap B X β` is bounded by `coneNorm β`. -/
theorem coneNorm_coneIntegralLinearMap_le (B : IntegrableCone Ctx) (X : Ctx.Obj)
    (β : pathIntegrableCone Ctx X B) :
    coneNorm (coneIntegralLinearMap B X β) ≤ coneNorm β := by
  let β' : MeasurablePath B.toMeasurableCone X := β
  refine IntegrableLinearMap.coneNorm_le_of_forall_unitBall fun μ hμ ↦ ?_
  let μ' : FiniteMeasureCone (Ctx.Carrier X) := μ
  rw [coneIntegralLinearMap_apply]
  change coneNorm (B.coneIntegral β' (μ'.toFiniteMeasure : Measure (Ctx.Carrier X))) ≤ coneNorm β'
  rw [MeasurablePath.coneNorm_eq]
  have hm : ((μ'.toFiniteMeasure : Measure (Ctx.Carrier X)) Set.univ).toNNReal ≤ 1 := by
    have h1 : coneNorm μ' ≤ 1 := Order.mem_unitBall_iff.mp hμ
    rwa [FiniteMeasureCone.coneNorm_eq] at h1
  exact (B.coneNorm_coneIntegral_le β' _).trans <|
    (mul_le_mul_of_nonneg_left hm bot_le).trans (mul_one _).le

/-- Forward morphism of the path–integral isomorphism. -/
noncomputable def coneIntegralPathHom (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : IntegrableCone Ctx) :
    pathIntegrableCone Ctx X B ⟶
      linHomIntegrableCone (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B where
  toFun := coneIntegralLinearMap B X
  map_add' β₁ β₂ := IntegrableLinearMap.ext fun μ ↦ by
    have h := coneIntegralPair_add_left B X β₁ β₂ μ
    rw [coneIntegralPair_apply, coneIntegralPair_apply, coneIntegralPair_apply] at h; exact h
  map_smul' a β := IntegrableLinearMap.ext fun μ ↦ by
    have h := coneIntegralPair_smul_left B X a β μ
    rw [coneIntegralPair_apply, coneIntegralPair_apply] at h; exact h
  omegaContinuous' := fun u s ⟨hu, hs⟩ ↦ by
    have hmono : Monotone fun n ↦ coneIntegralLinearMap B X (u n) := fun i j hij ↦
      IntegrableLinearMap.le_iff.mpr fun μ ↦
        (isOmegaContinuous_coneIntegral_left B X _ ⟨hu, hs⟩).1 hij
    exact ⟨hmono, (IntegrableLinearMap.isLUB_iff hmono).mpr fun μ ↦
      (isOmegaContinuous_coneIntegral_left B X _ ⟨hu, hs⟩).2⟩
  coneNorm_le' β := coneNorm_coneIntegralLinearMap_le B X β
  map_measurablePath' Y η hη := by
    let ηP : MeasurablePath (pathMeasurableCone Ctx X B.toMeasurableCone) Y := ⟨η, hη⟩
    let g : Ctx.Carrier Y →
        linHomMeasurableCone (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B :=
      fun s ↦ coneIntegralLinearMap B X (ηP s)
    change IsMeasurablePath _ Y g
    rw [isMeasurablePath_linHom_iff]
    refine ⟨Order.isConeBounded_iff.mpr ⟨ηP.pathNorm, fun _ ⟨s, hs⟩ ↦ hs ▸
      (coneNorm_coneIntegralLinearMap_le B X (ηP s)).trans (ηP.coneNorm_apply_le_pathNorm s)⟩, ?_⟩
    intro Z κ m hm
    let η' := ηP.precomp (fun t ↦ (Ctx.prodEquiv Z Y t).2)
      (measurable_snd.comp (Ctx.prodEquiv Z Y).measurable)
    let κ' := κ.precomp (fun t ↦ (Ctx.prodEquiv Z Y t).1)
      (measurable_fst.comp (Ctx.prodEquiv Z Y).measurable)
    let θ := measurablePathConeIntegral B η' κ'
    have hcomp := (θ.isMeasurablePath.measurable_pair hm).comp
      (measurable_fst.prodMk (Ctx.prodEquiv Z Y).symm.measurable)
    have heq : (fun p : Ctx.Carrier Z × Ctx.Carrier Y ↦
        m p.1 (DFunLike.coe (F := IntegrableLinearMap _ B) (g p.2) (κ p.1))) =
        (fun q : Ctx.Carrier Z × Ctx.Carrier (Ctx.prod Z Y) ↦ m q.1 (θ q.2)) ∘
          fun p : Ctx.Carrier Z × Ctx.Carrier Y ↦ (p.1, (Ctx.prodEquiv Z Y).symm p) :=
      funext fun p ↦ congrArg (m p.1) <|
        (show B.coneIntegral (ηP p.2) ((κ p.1).toFiniteMeasure : Measure (Ctx.Carrier X)) =
            B.coneIntegral (η' ((Ctx.prodEquiv Z Y).symm p))
              ((κ' ((Ctx.prodEquiv Z Y).symm p)).toFiniteMeasure : Measure (Ctx.Carrier X)) by
          simp [η', κ']).trans
          (measurablePathConeIntegral_apply B η' κ' ((Ctx.prodEquiv Z Y).symm p)).symm
    rw [heq]; exact hcomp
  map_coneIntegral' Y η ν _ := IntegrableLinearMap.ext fun μ ↦ by
    rw [coneIntegralLinearMap_apply, linHomIntegrableCone_coneIntegral_coe_apply]
    refine (coneIntegral_fubini_swap B Y X η ν (μ.toFiniteMeasure : Measure (Ctx.Carrier X))).trans
      (congrArg (fun p ↦ B.coneIntegral p ν) (MeasurablePath.ext fun s ↦ ?_))
    let η' : MeasurablePath (pathMeasurableCone Ctx X B.toMeasurableCone) Y := η
    exact (pathIntegrableCone_coneIntegral_apply Ctx Y B
      (DFunLike.coe (F := MeasurableConeHom _ _) (pathSwapIso B.toMeasurableCone Y X).hom η')
      (μ.toFiniteMeasure : Measure (Ctx.Carrier X)) s).trans <|
      congrArg (fun p ↦ B.coneIntegral p (μ.toFiniteMeasure : Measure (Ctx.Carrier X)))
        (MeasurablePath.ext fun r ↦
          (MeasurablePath.evalAt_apply s
            (DFunLike.coe (F := MeasurableConeHom _ _) (pathSwapIso B.toMeasurableCone Y X).hom η')
            r).trans (pathSwapIso_hom_apply B.toMeasurableCone Y X η' r s))

private theorem coneNorm_mapPath_dirac_le {X : Ctx.Obj} {B : IntegrableCone Ctx}
    (f : IntegrableLinearMap (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B) :
    coneNorm (f.mapPath (finiteMeasureDiracPath Ctx X)) ≤ coneNorm f := by
  rw [MeasurablePath.coneNorm_eq]
  refine MeasurablePath.pathNorm_le_of_forall fun r ↦ ?_
  change coneNorm (f (finiteMeasureDirac r)) ≤ coneNorm f
  exact (f.coneNorm_apply_le _).trans (by
    change coneNorm f * coneNorm (finiteMeasureDirac r : FiniteMeasureCone _) ≤ _
    rw [coneNorm_finiteMeasureDirac, mul_one])

private noncomputable def coneIntegralPathInvMeas (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : IntegrableCone Ctx) :
    MeasurableConeHom
      (linHomIntegrableCone (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B).toMeasurableCone
      (pathIntegrableCone Ctx X B).toMeasurableCone where
  toFun f := (f : IntegrableLinearMap _ B).mapPath (finiteMeasureDiracPath Ctx X)
  map_add' f g :=
    MeasurablePath.ext fun r ↦ IntegrableLinearMap.add_apply f g (finiteMeasureDirac r)
  map_smul' a f := MeasurablePath.ext fun r ↦
    IntegrableLinearMap.smul_apply a f (finiteMeasureDirac r)
  omegaContinuous' := fun u s ⟨hu, hs⟩ ↦ by
    let u' : ℕ → IntegrableLinearMap (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B := u
    have hmono : Monotone fun n ↦ (u' n).mapPath (finiteMeasureDiracPath Ctx X) := fun i j hij ↦
      (MeasurablePath.le_iff _ _).mpr fun r ↦ (IntegrableLinearMap.le_iff.mp (hu hij)) _
    exact ⟨hmono, (MeasurablePath.isLUB_iff hmono).mpr fun r ↦
      (IntegrableLinearMap.isLUB_iff hu).mp hs (finiteMeasureDirac r)⟩
  coneNorm_le' f := coneNorm_mapPath_dirac_le f
  map_measurablePath' Y η hη := by
    let ηP : MeasurablePath
      (linHomMeasurableCone (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B) Y := ⟨η, hη⟩
    let g : Ctx.Carrier Y → pathMeasurableCone Ctx X B.toMeasurableCone :=
      fun s ↦ (ηP s : IntegrableLinearMap _ B).mapPath (finiteMeasureDiracPath Ctx X)
    change IsMeasurablePath (pathMeasurableCone Ctx X B.toMeasurableCone) Y g
    rw [isMeasurablePath_iff]
    refine ⟨Order.isConeBounded_iff.mpr ⟨ηP.pathNorm, fun _ ⟨s, hs⟩ ↦ hs ▸
      (coneNorm_mapPath_dirac_le (ηP s)).trans (ηP.coneNorm_apply_le_pathNorm s)⟩, ?_⟩
    intro Z p hp; rw [pathMeasurableCone_tests] at hp; rcases hp with ⟨φ, hφ, m, hm, rfl⟩
    let δφ := (finiteMeasureDiracPath Ctx X).precomp φ hφ
    have hδφ : δφ.pathNorm ≤ 1 := MeasurablePath.pathNorm_le_of_forall fun z ↦ by
      rw [MeasurablePath.precomp_apply, finiteMeasureDiracPath_apply]
      change coneNorm (finiteMeasureDirac (φ z) : FiniteMeasureCone _) ≤ 1
      rw [coneNorm_finiteMeasureDirac]
    have hmeas := ηP.isMeasurablePath.measurable_pair <|
      linHomTest_mem_tests (C := finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) (D := B)
        δφ hδφ m hm
    have heq : (fun q : Ctx.Carrier Z × Ctx.Carrier Y ↦ pathTest φ hφ m hm q.1 (g q.2)) =
        fun q : Ctx.Carrier Z × Ctx.Carrier Y ↦ linHomTest δφ m hm q.1 (ηP q.2) :=
      funext fun q ↦ (pathTest_apply φ hφ m hm q.1 (g q.2)).trans
        (linHomTest_apply (C := finiteMeasureIntegrableCone Ctx (Ctx.Carrier X))
          (D := B) δφ m hm q.1 (ηP q.2)).symm
    exact heq.symm ▸ hmeas

/-- Inverse morphism of the path–integral isomorphism, evaluating at the Dirac path. -/
noncomputable def coneIntegralPathInv (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : IntegrableCone Ctx) :
    linHomIntegrableCone (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B ⟶
      pathIntegrableCone Ctx X B where
  toMeasurableConeHom := coneIntegralPathInvMeas Ctx X B
  map_coneIntegral' Y η ν _ := MeasurablePath.ext fun r ↦ by
    have hL := linHomIntegrableCone_coneIntegral_coe_apply
      (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B η ν (finiteMeasureDirac r)
    have hR := pathIntegrableCone_coneIntegral_apply Ctx X B
      ((coneIntegralPathInvMeas Ctx X B).mapPath η) ν r
    refine hL.trans ((congrArg (fun p ↦ B.coneIntegral p ν) (MeasurablePath.ext fun s ↦ ?_)).trans
      hR.symm)
    exact (linHomEvalPath_apply (η := (⟨η, η.isMeasurablePath⟩ : MeasurablePath
      (linHomMeasurableCone (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B) Y))
      (finiteMeasureDirac r) s).trans
      (MeasurablePath.evalAt_apply r ((coneIntegralPathInvMeas Ctx X B).mapPath η) s).symm

/-- The path–integral isomorphism `pathIntegrableCone Ctx X B ≅
linHomIntegrableCone (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B`. -/
noncomputable def coneIntegralPathIso (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : IntegrableCone Ctx) :
    pathIntegrableCone Ctx X B ≅
      linHomIntegrableCone (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B where
  hom := coneIntegralPathHom Ctx X B
  inv := coneIntegralPathInv Ctx X B
  hom_inv_id := IntegrableCone.hom_ext fun β ↦ MeasurablePath.ext fun r ↦ by
    let β' : MeasurablePath B.toMeasurableCone X := β
    change B.coneIntegral β' ((finiteMeasureDirac r).toFiniteMeasure : Measure (Ctx.Carrier X)) = _
    rw [finiteMeasureDirac_def]; exact B.coneIntegral_dirac β' r
  inv_hom_id := IntegrableCone.hom_ext fun f ↦ IntegrableLinearMap.ext fun μ ↦ by
    let f' : IntegrableLinearMap (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B := f
    change B.coneIntegral (f'.mapPath (finiteMeasureDiracPath Ctx X))
        (μ.toFiniteMeasure : Measure (Ctx.Carrier X)) = f' μ
    rw [← f'.map_coneIntegral (finiteMeasureDiracPath Ctx X) _,
      finiteMeasureIntegrableCone_coneIntegral_diracPath_finiteMeasure]; rfl

/-- Evaluation of the forward morphism of `coneIntegralPathIso`. -/
theorem coneIntegralPathIso_hom_apply (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : IntegrableCone Ctx) (β : pathIntegrableCone Ctx X B)
    (μ : finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) :
    DFunLike.coe (F := IntegrableLinearMap (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B)
      (DFunLike.coe (F := IntegrableConeHom (pathIntegrableCone Ctx X B)
        (linHomIntegrableCone (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B))
        (coneIntegralPathIso Ctx X B).hom β) μ =
      B.coneIntegral β (μ.toFiniteMeasure : Measure (Ctx.Carrier X)) := by rfl

/-- Evaluation of the inverse morphism of `coneIntegralPathIso`. -/
theorem coneIntegralPathIso_inv_apply (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : IntegrableCone Ctx)
    (f : linHomIntegrableCone (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B)
    (r : Ctx.Carrier X) :
    DFunLike.coe (F := MeasurablePath B.toMeasurableCone X)
      (DFunLike.coe (F := IntegrableConeHom
        (linHomIntegrableCone (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B)
        (pathIntegrableCone Ctx X B))
        (coneIntegralPathIso Ctx X B).inv f) r =
      DFunLike.coe (F := IntegrableLinearMap (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B)
        f (finiteMeasureDirac r) := by rfl

/-- `coneIntegralPathIso` is an isometry on cone norms. -/
theorem coneNorm_coneIntegralPathIso_hom (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (B : IntegrableCone Ctx) (β : pathIntegrableCone Ctx X B) :
    coneNorm (DFunLike.coe (F := IntegrableConeHom (pathIntegrableCone Ctx X B)
      (linHomIntegrableCone (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B))
      (coneIntegralPathIso Ctx X B).hom β) = coneNorm β := by
  apply le_antisymm ((coneIntegralPathIso Ctx X B).hom.coneNorm_le β)
  have hinv := (coneIntegralPathIso Ctx X B).inv.coneNorm_le
    (DFunLike.coe (F := IntegrableConeHom _ _) (coneIntegralPathIso Ctx X B).hom β)
  have h := congrArg (fun k ↦ DFunLike.coe (F := IntegrableConeHom _ _) k β)
    (coneIntegralPathIso Ctx X B).hom_inv_id
  simp only [IntegrableCone.comp_coe_apply, IntegrableCone.id_coe_apply] at h; rwa [h] at hinv

/-- Naturality of `coneIntegralPathIso` in the target integrable cone `B`. -/
theorem coneIntegralPathIso_natural_right (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    {B C : IntegrableCone Ctx} (g : B ⟶ C) :
    ((pathIntegrableFunctor Ctx).obj (Opposite.op X)).map g ≫ (coneIntegralPathIso Ctx X C).hom =
      (coneIntegralPathIso Ctx X B).hom ≫
        (linHomFunctor (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X))).map g :=
  IntegrableCone.hom_ext fun β ↦ IntegrableLinearMap.ext fun μ ↦ by
    have hL := (congrArg (fun k ↦ DFunLike.coe (F := IntegrableLinearMap _ C) k μ)
      (IntegrableCone.comp_coe_apply (((pathIntegrableFunctor Ctx).obj (Opposite.op X)).map g)
        (coneIntegralPathIso Ctx X C).hom β)).trans (coneIntegralPathIso_hom_apply Ctx X C _ μ)
    have hR := (congrArg (fun k ↦ DFunLike.coe (F := IntegrableLinearMap _ C) k μ)
      (IntegrableCone.comp_coe_apply (coneIntegralPathIso Ctx X B).hom
        ((linHomFunctor (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X))).map g) β)).trans <|
      (linHomMap_apply (IntegrableConeHom.id _) g _ μ).trans <|
        congrArg (DFunLike.coe (F := IntegrableConeHom B C) g)
          (coneIntegralPathIso_hom_apply Ctx X B β μ)
    refine hL.trans (Eq.trans ?_ hR.symm)
    rw [g.map_coneIntegral β (μ.toFiniteMeasure : Measure (Ctx.Carrier X))]
    exact congrArg (fun p ↦ C.coneIntegral p _) (MeasurablePath.ext fun r ↦
      pathFunctorHom_apply (id : Ctx.Carrier X → Ctx.Carrier X) measurable_id g β r)

/-- Naturality of `coneIntegralPathIso` in the measurability-context arity `X`. -/
theorem coneIntegralPathIso_natural_left (Ctx : MeasurabilityBase.{u}) {X Y : Ctx.Obj}
    (φ : Y ⟶ X) (B : IntegrableCone Ctx) :
    ((pathIntegrableFunctor Ctx).map φ.op).app B ≫ (coneIntegralPathIso Ctx Y B).hom =
      (coneIntegralPathIso Ctx X B).hom ≫
        ((linHomBifunctor Ctx).map ((finiteMeasureIntegrableFunctor Ctx).map φ).op).app B :=
  IntegrableCone.hom_ext fun β ↦ IntegrableLinearMap.ext fun μ ↦ by
    have hL := (congrArg (fun k ↦ DFunLike.coe (F := IntegrableLinearMap _ B) k μ)
      (IntegrableCone.comp_coe_apply (((pathIntegrableFunctor Ctx).map φ.op).app B)
        (coneIntegralPathIso Ctx Y B).hom β)).trans (coneIntegralPathIso_hom_apply Ctx Y B _ μ)
    have hR : DFunLike.coe (F := IntegrableLinearMap _ B)
        (DFunLike.coe (F := IntegrableConeHom _ _)
          ((coneIntegralPathIso Ctx X B).hom ≫
            (((linHomBifunctor Ctx).map ((finiteMeasureIntegrableFunctor Ctx).map φ).op).app B))
          β) μ =
        B.coneIntegral β (Measure.map φ.toFun (μ.toFiniteMeasure : Measure (Ctx.Carrier Y))) :=
      (congrArg (fun k ↦ DFunLike.coe (F := IntegrableLinearMap _ B) k μ)
        (IntegrableCone.comp_coe_apply (coneIntegralPathIso Ctx X B).hom _ β)).trans <|
        (linHomMap_apply ((finiteMeasureIntegrableFunctor Ctx).map φ) (IntegrableConeHom.id B)
          _ μ).trans <| (coneIntegralPathIso_hom_apply Ctx X B β _).trans <| by
          rw [finiteMeasureIntegrableFunctor_map]
          exact congrArg (fun ν : FiniteMeasureCone (Ctx.Carrier X) ↦
            B.coneIntegral β (ν.toFiniteMeasure : Measure (Ctx.Carrier X)))
            (finiteMeasurePushforwardIntegrable_apply Ctx φ.toFun φ.measurable μ)
    refine hL.trans (Eq.trans ?_ hR.symm)
    rw [B.coneIntegral_map β φ.toFun φ.measurable (μ.toFiniteMeasure : Measure (Ctx.Carrier Y))]
    exact congrArg (fun p ↦ B.coneIntegral p _) (MeasurablePath.ext fun s ↦
      pathFunctorHom_apply φ.toFun φ.measurable (IntegrableConeHom.id B) β s)

/-- Natural isomorphism of curried bifunctors
`pathIntegrableFunctor Ctx ≅ (finiteMeasureIntegrableFunctor Ctx).op ⋙ linHomBifunctor Ctx`. -/
noncomputable def coneIntegralPathNatIso (Ctx : MeasurabilityBase.{u}) :
    pathIntegrableFunctor Ctx ≅
      (finiteMeasureIntegrableFunctor Ctx).op ⋙ linHomBifunctor Ctx :=
  NatIso.ofComponents (fun X ↦ NatIso.ofComponents (fun B ↦ coneIntegralPathIso Ctx X.unop B)
    (fun g ↦ coneIntegralPathIso_natural_right Ctx X.unop g))
    (fun φ ↦ NatTrans.ext (funext fun B ↦ coneIntegralPathIso_natural_left Ctx φ.unop B))

end PathIntegralIso

/-! ### 2. Dirac Density -/

section DiracDensity

/-- Two integrable linear maps out of `finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)` that agree
on all Dirac measures are equal. -/
theorem linearMap_eq_of_eq_on_finiteMeasureDirac {X : Ctx.Obj} {B : IntegrableCone Ctx}
    {f₁ f₂ : IntegrableLinearMap (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B}
    (h : ∀ r : Ctx.Carrier X, f₁ (finiteMeasureDirac r) = f₂ (finiteMeasureDirac r)) :
    f₁ = f₂ := by
  let g₁ : linHomIntegrableCone (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B := f₁
  let g₂ : linHomIntegrableCone (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B := f₂
  have hinv : DFunLike.coe (F := IntegrableConeHom _ _) (coneIntegralPathIso Ctx X B).inv g₁ =
      DFunLike.coe (F := IntegrableConeHom _ _) (coneIntegralPathIso Ctx X B).inv g₂ :=
    MeasurablePath.ext fun r ↦ (coneIntegralPathIso_inv_apply Ctx X B g₁ r).trans
      ((h r).trans (coneIntegralPathIso_inv_apply Ctx X B g₂ r).symm)
  have hid : ∀ g : linHomIntegrableCone (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B,
      DFunLike.coe (F := IntegrableConeHom _ _) (coneIntegralPathIso Ctx X B).hom
        (DFunLike.coe (F := IntegrableConeHom _ _) (coneIntegralPathIso Ctx X B).inv g) = g :=
    fun g ↦ by
      have hk := congrArg (fun k ↦ DFunLike.coe (F := IntegrableConeHom _ _) k g)
        (coneIntegralPathIso Ctx X B).inv_hom_id
      simpa only [IntegrableCone.comp_coe_apply, IntegrableCone.id_coe_apply] using hk
  exact (hid g₁).symm.trans ((congrArg (DFunLike.coe (F := IntegrableConeHom _ _)
    (coneIntegralPathIso Ctx X B).hom) hinv).trans (hid g₂))

/-- Dirac density: two integrable cone morphisms out of
`finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)` that agree on all Dirac measures are equal. -/
theorem eq_of_eq_on_finiteMeasureDirac {X : Ctx.Obj} {B : IntegrableCone Ctx}
    {f₁ f₂ : finiteMeasureIntegrableCone Ctx (Ctx.Carrier X) ⟶ B}
    (h : ∀ r : Ctx.Carrier X,
      DFunLike.coe (F := IntegrableConeHom (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B)
        f₁ (finiteMeasureDirac r) =
      DFunLike.coe (F := IntegrableConeHom (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B)
        f₂ (finiteMeasureDirac r)) : f₁ = f₂ :=
  IntegrableCone.hom_ext fun μ ↦ by
    simpa only [IntegrableConeHom.coe_toIntegrableLinearMap] using congrArg (fun k ↦ k μ)
      (linearMap_eq_of_eq_on_finiteMeasureDirac
        (f₁ := f₁.toIntegrableLinearMap) (f₂ := f₂.toIntegrableLinearMap) h)

/-- Two morphisms out of a tensor product of two finite-measure cones that agree on pure tensors
of Dirac measures are equal. -/
theorem coneTensor_finiteMeasure_hom_ext {X Y : Ctx.Obj} {B : IntegrableCone Ctx}
    {f₁ f₂ : coneTensorObj (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X))
      (finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y)) ⟶ B}
    (h : ∀ (r : Ctx.Carrier X) (s : Ctx.Carrier Y),
      DFunLike.coe (F := IntegrableConeHom _ B) f₁
        (pureTensor (finiteMeasureDirac r) (finiteMeasureDirac s)) =
      DFunLike.coe (F := IntegrableConeHom _ B) f₂
        (pureTensor (finiteMeasureDirac r) (finiteMeasureDirac s))) : f₁ = f₂ :=
  (coneTensorHomEquiv _ _ B).injective <| eq_of_eq_on_finiteMeasureDirac fun r ↦
    linearMap_eq_of_eq_on_finiteMeasureDirac fun s ↦
      (coneTensorHomEquiv_apply f₁ (finiteMeasureDirac r) (finiteMeasureDirac s)).trans
        ((h r s).trans (coneTensorHomEquiv_apply f₂ _ _).symm)

end DiracDensity

/-! ### 3. Left Adjoint of the Path Functor -/

section PathAdjunction

private theorem coneBraiding_inv_pureTensor (A B : IntegrableCone Ctx) (x : B) (y : A) :
    DFunLike.coe (F := IntegrableConeHom _ _) (coneBraiding A B).inv (pureTensor x y) =
      pureTensor y x := by
  have hsym : (coneBraiding A B).hom ≫ (coneBraiding B A).hom = 𝟙 (coneTensorObj A B) :=
    (instSymmetricCategoryIntegrableCone Ctx).symmetry A B
  have hinv : (coneBraiding A B).inv = (coneBraiding B A).hom := by
    calc (coneBraiding A B).inv = (coneBraiding A B).inv ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = (coneBraiding A B).inv ≫ ((coneBraiding A B).hom ≫ (coneBraiding B A).hom) := by rw [hsym]
      _ = (coneBraiding B A).hom := by rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [hinv]; exact braiding_pureTensor B A x y

private theorem coneTensorHomEquiv_braid_apply {A B C : IntegrableCone Ctx}
    (f : coneTensorObj A B ⟶ C) (x : B) (y : A) :
    DFunLike.coe (F := IntegrableLinearMap A C)
      (DFunLike.coe (F := IntegrableConeHom B (linHomIntegrableCone A C))
        (coneTensorHomEquiv B A C ((coneBraiding A B).inv ≫ f)) x) y =
      DFunLike.coe (F := IntegrableConeHom (coneTensorObj A B) C) f (pureTensor y x) :=
  (coneTensorHomEquiv_apply ((coneBraiding A B).inv ≫ f) x y).trans <|
    (IntegrableCone.comp_coe_apply (coneBraiding A B).inv f _).trans <|
      congrArg (DFunLike.coe (F := IntegrableConeHom _ C) f) (coneBraiding_inv_pureTensor A B x y)

/-- For each arity `X : Ctx.Obj`, tensoring on the left with
`finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)` is left adjoint to the path functor
`(pathIntegrableFunctor Ctx).obj (Opposite.op X)`. -/
noncomputable def tensorLeftFiniteMeasureAdj (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj) :
    MonoidalCategory.tensorLeft (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) ⊣
      (pathIntegrableFunctor Ctx).obj (Opposite.op X) :=
  (ihom.adjunction (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X))).ofNatIsoRight
    (((coneIntegralPathNatIso Ctx).app (Opposite.op X)).symm)

/-- Pointwise evaluation of the forward adjunction equivalence of `tensorLeftFiniteMeasureAdj`. -/
theorem tensorLeftFiniteMeasureAdj_homEquiv_apply (Ctx : MeasurabilityBase.{u})
    (X : Ctx.Obj) (B C : IntegrableCone Ctx)
    (f : coneTensorObj (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B ⟶ C)
    (x : B) (r : Ctx.Carrier X) :
    DFunLike.coe (F := MeasurablePath C.toMeasurableCone X)
      (DFunLike.coe (F := IntegrableConeHom B (pathIntegrableCone Ctx X C))
        ((tensorLeftFiniteMeasureAdj Ctx X).homEquiv B C f) x) r =
      DFunLike.coe (F := IntegrableConeHom
        (coneTensorObj (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B) C)
        f (pureTensor (finiteMeasureDirac r) x) := by
  let A := finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)
  let e : ihom A ≅ (pathIntegrableFunctor Ctx).obj (Opposite.op X) :=
    ((coneIntegralPathNatIso Ctx).app (Opposite.op X)).symm
  have hnat : (tensorLeftFiniteMeasureAdj Ctx X).homEquiv B C f =
      ((ihom.adjunction A).homEquiv B C f) ≫ (coneIntegralPathIso Ctx X C).inv := by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
    have hne : (ihom A).map f ≫ e.hom.app C =
        e.hom.app (A ⊗ B) ≫ ((pathIntegrableFunctor Ctx).obj (Opposite.op X)).map f :=
      e.hom.naturality f
    change (ihom.adjunction A).unit.app B ≫ e.hom.app (A ⊗ B) ≫
        ((pathIntegrableFunctor Ctx).obj (Opposite.op X)).map f =
      ((ihom.adjunction A).unit.app B ≫ (ihom A).map f) ≫ e.hom.app C
    rw [Category.assoc, hne]
  have hcur : (ihom.adjunction A).homEquiv B C f =
      coneTensorHomEquiv B A C ((coneBraiding A B).inv ≫ f) := by
    dsimp only [ihom.adjunction, Closed.adj, instMonoidalClosedIntegrableCone]
    refine (DFunLike.congr_fun (congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv
      (F := MonoidalCategory.tensorLeft A) (G := linHomFunctor A) _) B) C) f).trans ?_
    change coneTensorHomEquiv B A C ((coneBraiding A B).inv ≫ f ≫ 𝟙 C) = _
    rw [Category.comp_id]
  rw [hnat, hcur]
  exact (congrArg (fun p ↦ DFunLike.coe (F := MeasurablePath C.toMeasurableCone X) p r)
    (IntegrableCone.comp_coe_apply _ (coneIntegralPathIso Ctx X C).inv x)).trans <|
    (coneIntegralPathIso_inv_apply Ctx X C _ r).trans
      (coneTensorHomEquiv_braid_apply f x (finiteMeasureDirac r))

/-- Pointwise evaluation on pure tensors of the inverse adjunction equivalence of
`tensorLeftFiniteMeasureAdj`. -/
theorem tensorLeftFiniteMeasureAdj_homEquiv_symm_pureTensor (Ctx : MeasurabilityBase.{u})
    (X : Ctx.Obj) (B C : IntegrableCone Ctx) (g : B ⟶ pathIntegrableCone Ctx X C)
    (μ : finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) (x : B) :
    DFunLike.coe (F := IntegrableConeHom
        (coneTensorObj (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)) B) C)
      (((tensorLeftFiniteMeasureAdj Ctx X).homEquiv B C).symm g) (pureTensor μ x) =
      C.coneIntegral
        (DFunLike.coe (F := IntegrableConeHom B (pathIntegrableCone Ctx X C)) g x)
        (μ.toFiniteMeasure : Measure (Ctx.Carrier X)) := by
  let A := finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)
  let f : coneTensorObj A B ⟶ C := ((tensorLeftFiniteMeasureAdj Ctx X).homEquiv B C).symm g
  have hfg : (tensorLeftFiniteMeasureAdj Ctx X).homEquiv B C f = g :=
    ((tensorLeftFiniteMeasureAdj Ctx X).homEquiv B C).apply_symm_apply g
  let h₁ : IntegrableLinearMap A C :=
    DFunLike.coe (F := IntegrableConeHom B (linHomIntegrableCone A C))
      (coneTensorHomEquiv B A C ((coneBraiding A B).inv ≫ f)) x
  let h₂ : IntegrableLinearMap A C :=
    coneIntegralLinearMap C X (DFunLike.coe (F := IntegrableConeHom _ _) g x)
  have heq : h₁ = h₂ := linearMap_eq_of_eq_on_finiteMeasureDirac fun r ↦ by
    have hr := congrArg (fun k ↦ DFunLike.coe (F := MeasurablePath C.toMeasurableCone X)
      (DFunLike.coe (F := IntegrableConeHom B (pathIntegrableCone Ctx X C)) k x) r) hfg
    rw [tensorLeftFiniteMeasureAdj_homEquiv_apply] at hr
    exact (coneTensorHomEquiv_braid_apply f x (finiteMeasureDirac r)).trans <|
      hr.trans <| ((coneIntegralLinearMap_apply C X _ (finiteMeasureDirac r)).trans
        (by rw [finiteMeasureDirac_def]; exact C.coneIntegral_dirac _ r)).symm
  exact (coneTensorHomEquiv_braid_apply f x μ).symm.trans <|
    (congrArg (fun k ↦ k μ) heq).trans (coneIntegralLinearMap_apply C X _ μ)

end PathAdjunction

/-! ### 4. Category of Substochastic Kernels -/

section SubStochKernelCategory

/-- Wrapper type for objects of the category of substochastic kernels over a measurability
context `Ctx`, keeping its category structure distinct from `MeasurabilityBase.instCategoryObj`. -/
structure SubStochKernel (Ctx : MeasurabilityBase.{u}) : Type u where
  /-- The underlying object of the measurability context `Ctx`. -/
  obj : Ctx.Obj

namespace SubStochKernel

/-- Substochastic kernels from `X` to `Y`: elements of the unit ball of the measurable path cone
`MeasurablePath (finiteMeasureMeasurableCone Ctx (Ctx.Carrier Y.obj)) X.obj`. -/
abbrev Hom (X Y : SubStochKernel Ctx) : Type u :=
  Order.unitBall (MeasurablePath (finiteMeasureMeasurableCone Ctx (Ctx.Carrier Y.obj)) X.obj)

/-- Convert a substochastic kernel `κ : Hom X Y` to the corresponding integrable cone morphism
between finite-measure cones via `coneIntegralPathIso`. -/
noncomputable def toConeHom {X Y : SubStochKernel Ctx} (κ : Hom X Y) :
    finiteMeasureIntegrableCone Ctx (Ctx.Carrier X.obj) ⟶
      finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y.obj) :=
  let B := finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y.obj)
  let β : pathIntegrableCone Ctx X.obj B := κ.1
  (DFunLike.coe (F := IntegrableConeHom _ _) (coneIntegralPathIso Ctx X.obj B).hom
    β).toIntegrableConeHom
    (((coneIntegralPathIso Ctx X.obj B).hom.coneNorm_le β).trans (Order.mem_unitBall_iff.mp κ.2))

/-- Evaluation of `SubStochKernel.toConeHom`. -/
@[simp] theorem toConeHom_apply {X Y : SubStochKernel Ctx} (κ : Hom X Y)
    (μ : finiteMeasureIntegrableCone Ctx (Ctx.Carrier X.obj)) :
    DFunLike.coe (F := IntegrableConeHom _ _) (toConeHom κ) μ =
      (finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y.obj)).coneIntegral κ.1
        (μ.toFiniteMeasure : Measure (Ctx.Carrier X.obj)) :=
  coneIntegralPathIso_hom_apply Ctx X.obj
    (finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y.obj)) κ.1 μ

/-- The identity substochastic kernel on `X`, given by the Dirac path. -/
noncomputable def id (X : SubStochKernel Ctx) : Hom X X :=
  ⟨finiteMeasureDiracPath Ctx X.obj, Order.mem_unitBall_iff.mpr <| by
    rw [MeasurablePath.coneNorm_eq, pathNorm_finiteMeasureDiracPath]⟩

/-- Composition of substochastic kernels (in diagrammatic order `κ₁ : X → Y`, `κ₂ : Y → Z`),
defined by cone integration `(κ₁ ≫ κ₂) r = ∫ κ₂ d(κ₁ r)`. -/
noncomputable def comp {X Y Z : SubStochKernel Ctx} (κ₁ : Hom X Y) (κ₂ : Hom Y Z) : Hom X Z :=
  ⟨(toConeHom κ₂).toMeasurableConeHom.mapPath κ₁.1, Order.mem_unitBall_iff.mpr (by
    change coneNorm (MeasurableConeHom.mapPath (toConeHom κ₂).toMeasurableConeHom κ₁.1) ≤ 1
    rw [MeasurablePath.coneNorm_eq]; refine MeasurablePath.pathNorm_le_of_forall fun r ↦ ?_
    have hk : κ₁.1.pathNorm ≤ 1 := by
      have h : coneNorm κ₁.1 ≤ 1 := Order.mem_unitBall_iff.mp κ₁.2
      rwa [MeasurablePath.coneNorm_eq] at h
    exact ((toConeHom κ₂).coneNorm_le (κ₁.1 r)).trans
      ((κ₁.1.coneNorm_apply_le_pathNorm r).trans hk))⟩

/-- `toConeHom` preserves identity kernels. -/
theorem toConeHom_id (X : SubStochKernel Ctx) :
    toConeHom (SubStochKernel.id X) = 𝟙 (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X.obj)) :=
  IntegrableCone.hom_ext fun μ ↦ by
    rw [toConeHom_apply, IntegrableCone.id_coe_apply]
    exact finiteMeasureIntegrableCone_coneIntegral_diracPath_finiteMeasure Ctx X.obj
      μ.toFiniteMeasure

/-- `toConeHom` preserves composition of kernels. -/
theorem toConeHom_comp {X Y Z : SubStochKernel Ctx} (κ₁ : Hom X Y) (κ₂ : Hom Y Z) :
    toConeHom (SubStochKernel.comp κ₁ κ₂) = toConeHom κ₁ ≫ toConeHom κ₂ :=
  IntegrableCone.hom_ext fun μ ↦ by
    rw [toConeHom_apply, IntegrableCone.comp_coe_apply, toConeHom_apply]
    exact ((toConeHom κ₂).map_coneIntegral κ₁.1 _).symm

/-- `toConeHom` is injective on substochastic kernels. -/
theorem toConeHom_injective {X Y : SubStochKernel Ctx} :
    Function.Injective (toConeHom (X := X) (Y := Y)) := fun κ₁ κ₂ h ↦
  Subtype.ext (MeasurablePath.ext fun r ↦ by
    have h1 := (toConeHom_apply κ₁ (finiteMeasureDirac r)).symm.trans <|
      (congrArg (fun k ↦ DFunLike.coe (F := IntegrableConeHom
        (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X.obj))
        (finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y.obj))) k (finiteMeasureDirac r))
        h).trans (toConeHom_apply κ₂ (finiteMeasureDirac r))
    rw [finiteMeasureDirac_def] at h1
    let BY := finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y.obj)
    exact (BY.coneIntegral_dirac κ₁.1 r).symm.trans (h1.trans (BY.coneIntegral_dirac κ₂.1 r)))

end SubStochKernel

/-- Category structure on `SubStochKernel Ctx` with substochastic kernels as morphisms. -/
noncomputable instance instCategorySubStochKernel (Ctx : MeasurabilityBase.{u}) :
    Category.{u} (SubStochKernel Ctx) where
  Hom X Y := SubStochKernel.Hom X Y
  id X := SubStochKernel.id X
  comp κ₁ κ₂ := SubStochKernel.comp κ₁ κ₂
  id_comp _ := SubStochKernel.toConeHom_injective <| by
    rw [SubStochKernel.toConeHom_comp, SubStochKernel.toConeHom_id, Category.id_comp]
  comp_id _ := SubStochKernel.toConeHom_injective <| by
    rw [SubStochKernel.toConeHom_comp, SubStochKernel.toConeHom_id, Category.comp_id]
  assoc _ _ _ := SubStochKernel.toConeHom_injective <| by
    simp only [SubStochKernel.toConeHom_comp, Category.assoc]

namespace SubStochKernel

/-- Extensionality for morphisms in `SubStochKernel Ctx`. -/
@[ext] theorem hom_ext {X Y : SubStochKernel Ctx} {κ₁ κ₂ : X ⟶ Y}
    (h : ∀ r : Ctx.Carrier X.obj, κ₁.1 r = κ₂.1 r) : κ₁ = κ₂ := Subtype.ext (MeasurablePath.ext h)

/-- Pointwise evaluation of the identity morphism in `SubStochKernel Ctx`. -/
@[simp] theorem id_apply (X : SubStochKernel Ctx) (r : Ctx.Carrier X.obj) :
    (𝟙 X : X ⟶ X).1 r = finiteMeasureDirac r := by rfl

/-- Pointwise evaluation of composition in `SubStochKernel Ctx`. -/
@[simp] theorem comp_val_apply {X Y Z : SubStochKernel Ctx} (κ₁ : X ⟶ Y) (κ₂ : Y ⟶ Z)
    (r : Ctx.Carrier X.obj) :
    (κ₁ ≫ κ₂).1 r =
      (finiteMeasureIntegrableCone Ctx (Ctx.Carrier Z.obj)).coneIntegral κ₂.1
        ((κ₁.1 r).toFiniteMeasure : Measure (Ctx.Carrier Y.obj)) :=
  SubStochKernel.toConeHom_apply κ₂ (κ₁.1 r)

end SubStochKernel

private theorem toNNReal_le_one_of_le_one {x : ℝ≥0∞} (hx : x ≤ 1) : x.toNNReal ≤ 1 := by
  rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top hx)]
  exact hx

/-- Equivalence between morphisms `X ⟶ Y` in `SubStochKernel Ctx` and substochastic
`ProbabilityTheory.Kernel`s from `Ctx.Carrier X.obj` to `Ctx.Carrier Y.obj`. -/
noncomputable def subStochKernelEquivProbabilityKernel (Ctx : MeasurabilityBase.{u})
    (X Y : SubStochKernel Ctx) :
    (X ⟶ Y) ≃
      { κ : ProbabilityTheory.Kernel (Ctx.Carrier X.obj) (Ctx.Carrier Y.obj) //
        ∀ r : Ctx.Carrier X.obj, κ r Set.univ ≤ 1 } where
  toFun κ :=
    ⟨{ toFun := fun r ↦ ((κ.1 r).toFiniteMeasure : Measure (Ctx.Carrier Y.obj))
       measurable' := measurable_finiteMeasurePath_toMeasure κ.1 },
     fun r ↦ by
       change ((κ.1 r).toFiniteMeasure : Measure (Ctx.Carrier Y.obj)) Set.univ ≤ 1
       have h1 : coneNorm (κ.1 r) ≤ 1 := by
         have hk : coneNorm κ.1 ≤ 1 := Order.mem_unitBall_iff.mp κ.2
         rw [MeasurablePath.coneNorm_eq] at hk
         exact (κ.1.coneNorm_apply_le_pathNorm r).trans hk
       have h2 : (κ.1 r).toFiniteMeasure.mass ≤ 1 := by
         rwa [← FiniteMeasureCone.coneNorm_eq (κ.1 r)]
       rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]; exact_mod_cast h2⟩
  invFun K :=
    ⟨⟨fun r ↦ FiniteMeasureCone.of ⟨K.1 r, ⟨lt_of_le_of_lt (K.2 r) ENNReal.one_lt_top⟩⟩, by
        rw [isMeasurablePath_finiteMeasure_iff]
        exact ⟨⟨1, fun r ↦ toNNReal_le_one_of_le_one (K.2 r)⟩, fun U hU ↦
          ENNReal.measurable_toNNReal.comp (ProbabilityTheory.Kernel.measurable_coe K.1 hU)⟩⟩,
      Order.mem_unitBall_iff.mpr (by
        rw [MeasurablePath.coneNorm_eq]; refine MeasurablePath.pathNorm_le_of_forall fun r ↦ ?_
        change coneNorm (FiniteMeasureCone.of
          ⟨K.1 r, ⟨lt_of_le_of_lt (K.2 r) ENNReal.one_lt_top⟩⟩) ≤ 1
        rw [FiniteMeasureCone.coneNorm_eq]; exact toNNReal_le_one_of_le_one (K.2 r))⟩
  left_inv _ := SubStochKernel.hom_ext fun _ ↦ FiniteMeasureCone.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (ProbabilityTheory.Kernel.ext fun _ ↦ rfl)

/-- Pointwise evaluation of `subStochKernelEquivProbabilityKernel`. -/
@[simp] theorem subStochKernelEquivProbabilityKernel_apply (Ctx : MeasurabilityBase.{u})
    (X Y : SubStochKernel Ctx) (κ : X ⟶ Y) (r : Ctx.Carrier X.obj) :
    (subStochKernelEquivProbabilityKernel Ctx X Y κ).1 r =
      ((κ.1 r).toFiniteMeasure : Measure (Ctx.Carrier Y.obj)) := by rfl

/-- `subStochKernelEquivProbabilityKernel` sends `𝟙 X` to `ProbabilityTheory.Kernel.id`. -/
theorem subStochKernelEquivProbabilityKernel_id (Ctx : MeasurabilityBase.{u})
    (X : SubStochKernel Ctx) :
    (subStochKernelEquivProbabilityKernel Ctx X X (𝟙 X)).1 = ProbabilityTheory.Kernel.id := by
  ext r U hU
  rw [subStochKernelEquivProbabilityKernel_apply, SubStochKernel.id_apply,
    ProbabilityTheory.Kernel.id_apply, finiteMeasureDirac_def]; rfl

/-- `subStochKernelEquivProbabilityKernel` sends `κ₁ ≫ κ₂` to `ProbabilityTheory.Kernel.comp`. -/
theorem subStochKernelEquivProbabilityKernel_comp (Ctx : MeasurabilityBase.{u})
    {X Y Z : SubStochKernel Ctx} (κ₁ : X ⟶ Y) (κ₂ : Y ⟶ Z) :
    (subStochKernelEquivProbabilityKernel Ctx X Z (κ₁ ≫ κ₂)).1 =
      (subStochKernelEquivProbabilityKernel Ctx Y Z κ₂).1.comp
        (subStochKernelEquivProbabilityKernel Ctx X Y κ₁).1 := by
  ext r U hU
  rw [subStochKernelEquivProbabilityKernel_apply, SubStochKernel.comp_val_apply,
    ProbabilityTheory.Kernel.comp_apply,
    finiteMeasureCone_integral_toMeasure_eq_bind κ₂.1
      ((κ₁.1 r).toFiniteMeasure : Measure (Ctx.Carrier Y.obj))]; rfl

/-- Functor embedding `SubStochKernel Ctx` into `IntegrableCone Ctx`. -/
@[expose] noncomputable def subStochKernelToIntegrableCone (Ctx : MeasurabilityBase.{u}) :
    SubStochKernel Ctx ⥤ IntegrableCone Ctx where
  obj X := finiteMeasureIntegrableCone Ctx (Ctx.Carrier X.obj)
  map κ := SubStochKernel.toConeHom κ
  map_id X := SubStochKernel.toConeHom_id X
  map_comp κ₁ κ₂ := SubStochKernel.toConeHom_comp κ₁ κ₂

/-- Object action of `subStochKernelToIntegrableCone`. -/
@[simp] theorem subStochKernelToIntegrableCone_obj (Ctx : MeasurabilityBase.{u})
    (X : SubStochKernel Ctx) :
    (subStochKernelToIntegrableCone Ctx).obj X =
      finiteMeasureIntegrableCone Ctx (Ctx.Carrier X.obj) := by rfl

/-- Pointwise morphism action of `subStochKernelToIntegrableCone`. -/
@[simp] theorem subStochKernelToIntegrableCone_map_apply (Ctx : MeasurabilityBase.{u})
    {X Y : SubStochKernel Ctx} (κ : X ⟶ Y)
    (μ : finiteMeasureIntegrableCone Ctx (Ctx.Carrier X.obj)) :
    DFunLike.coe (F := IntegrableConeHom _ _) ((subStochKernelToIntegrableCone Ctx).map κ) μ =
      (finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y.obj)).coneIntegral κ.1
        (μ.toFiniteMeasure : Measure (Ctx.Carrier X.obj)) := SubStochKernel.toConeHom_apply κ μ

/-- The deterministic substochastic kernel `r ↦ finiteMeasureDirac (φ r)` for `φ : X ⟶ Y`. -/
noncomputable def diracKernelComp (Ctx : MeasurabilityBase.{u}) {X Y : Ctx.Obj} (φ : X ⟶ Y) :
    SubStochKernel.mk X ⟶ SubStochKernel.mk Y :=
  ⟨(finiteMeasureDiracPath Ctx Y).precomp φ.toFun φ.measurable, Order.mem_unitBall_iff.mpr (by
    rw [MeasurablePath.coneNorm_eq]; refine MeasurablePath.pathNorm_le_of_forall fun r ↦ ?_
    rw [MeasurablePath.precomp_apply, finiteMeasureDiracPath_apply]
    change coneNorm (finiteMeasureDirac (φ.toFun r) : FiniteMeasureCone _) ≤ 1
    rw [coneNorm_finiteMeasureDirac])⟩

/-- Pointwise evaluation of `diracKernelComp`. -/
@[simp] theorem diracKernelComp_apply (Ctx : MeasurabilityBase.{u}) {X Y : Ctx.Obj} (φ : X ⟶ Y)
    (r : Ctx.Carrier X) : (diracKernelComp Ctx φ).1 r = finiteMeasureDirac (φ.toFun r) := by rfl

/-- Pushforward of finite measures along `φ : X ⟶ Y` coincides with the image of
`diracKernelComp Ctx φ` under `subStochKernelToIntegrableCone`. -/
theorem finiteMeasureIntegrableFunctor_map_eq_subStochKernel (Ctx : MeasurabilityBase.{u})
    {X Y : Ctx.Obj} (φ : X ⟶ Y) :
    (finiteMeasureIntegrableFunctor Ctx).map φ =
      (subStochKernelToIntegrableCone Ctx).map (diracKernelComp Ctx φ) :=
  IntegrableCone.hom_ext fun μ ↦ by
    have hL : DFunLike.coe (F := IntegrableConeHom _ _)
        ((finiteMeasureIntegrableFunctor Ctx).map φ) μ =
        FiniteMeasureCone.of (μ.toFiniteMeasure.map φ.toFun) := by
      rw [finiteMeasureIntegrableFunctor_map]
      exact finiteMeasurePushforwardIntegrable_apply Ctx φ.toFun φ.measurable μ
    have hmap := (finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y)).coneIntegral_map
      (finiteMeasureDiracPath Ctx Y) φ.toFun φ.measurable
      (μ.toFiniteMeasure : Measure (Ctx.Carrier X))
    have hdir := finiteMeasureIntegrableCone_coneIntegral_diracPath Ctx Y
      (Measure.map φ.toFun (μ.toFiniteMeasure : Measure (Ctx.Carrier X)))
    exact hL.trans <| (FiniteMeasureCone.ext
      (Subtype.ext (FiniteMeasure.toMeasure_map μ.toFiniteMeasure φ.toFun))).trans <|
      hdir.symm.trans <| hmap.trans
        (subStochKernelToIntegrableCone_map_apply Ctx (diracKernelComp Ctx φ) μ).symm

/-- `subStochKernelToIntegrableCone Ctx` is faithful. -/
instance instFaithfulSubStochKernelToIntegrableCone (Ctx : MeasurabilityBase.{u}) :
    (subStochKernelToIntegrableCone Ctx).Faithful := ⟨fun h ↦ SubStochKernel.toConeHom_injective h⟩

/-- `subStochKernelToIntegrableCone Ctx` is full. -/
noncomputable instance instFullSubStochKernelToIntegrableCone (Ctx : MeasurabilityBase.{u}) :
    (subStochKernelToIntegrableCone Ctx).Full :=
  Functor.Full.mk fun {X Y} f ↦ by
    let A := finiteMeasureIntegrableCone Ctx (Ctx.Carrier X.obj)
    let B := finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y.obj)
    let f' : IntegrableConeHom A B := f
    let β : MeasurablePath (finiteMeasureMeasurableCone Ctx (Ctx.Carrier Y.obj)) X.obj :=
      DFunLike.coe (F := IntegrableConeHom (linHomIntegrableCone A B)
        (pathIntegrableCone Ctx X.obj B))
        (coneIntegralPathIso Ctx X.obj B).inv f'.toIntegrableLinearMap
    have hβ : β ∈ Order.unitBall
        (MeasurablePath (finiteMeasureMeasurableCone Ctx (Ctx.Carrier Y.obj)) X.obj) :=
      Order.mem_unitBall_iff.mpr <|
        ((coneIntegralPathIso Ctx X.obj B).inv.coneNorm_le f'.toIntegrableLinearMap).trans
          f'.coneNorm_toIntegrableLinearMap_le
    refine ⟨⟨β, hβ⟩, IntegrableCone.hom_ext fun μ ↦ ?_⟩
    have h2 : DFunLike.coe (F := IntegrableConeHom (pathIntegrableCone Ctx X.obj B)
        (linHomIntegrableCone A B)) (coneIntegralPathIso Ctx X.obj B).hom β =
        f'.toIntegrableLinearMap :=
      (IntegrableCone.comp_coe_apply (coneIntegralPathIso Ctx X.obj B).inv
        (coneIntegralPathIso Ctx X.obj B).hom f'.toIntegrableLinearMap).symm.trans <|
      (congrArg (fun k ↦ DFunLike.coe (F := IntegrableConeHom (linHomIntegrableCone A B)
        (linHomIntegrableCone A B)) k f'.toIntegrableLinearMap)
        (coneIntegralPathIso Ctx X.obj B).inv_hom_id).trans
      (IntegrableCone.id_coe_apply (linHomIntegrableCone A B) f'.toIntegrableLinearMap)
    exact (subStochKernelToIntegrableCone_map_apply Ctx ⟨β, hβ⟩ μ).trans <|
      (coneIntegralPathIso_hom_apply Ctx X.obj B β μ).symm.trans
        (congrArg (fun k ↦ DFunLike.coe (F := IntegrableLinearMap A B) k μ) h2)

end SubStochKernelCategory

/-! ### 5. Cartesian Monoidal Structure on `Ctx.Obj` and Strong Monoidal Measure Functor -/

section MonoidalMeasureFunctor

namespace MeasurabilityBase

/-- The terminal limit cone at `Ctx.zero` in `Ctx.Obj`. -/
@[expose] def terminalLimitCone (Ctx : MeasurabilityBase.{u}) :
    Limits.LimitCone (Functor.empty Ctx.Obj) where
  cone := Limits.asEmptyCone Ctx.zero
  isLimit := Limits.IsTerminal.ofUniqueHom (fun X ↦ ⟨Ctx.toZero X, Ctx.measurable_toZero X⟩)
    (fun _ _ ↦ Hom.ext fun _ ↦ Subsingleton.elim _ _)

/-- The chosen binary product limit cone at `Ctx.prod X Y` in `Ctx.Obj`. -/
@[expose] def binaryProductLimitCone (Ctx : MeasurabilityBase.{u}) (X Y : Ctx.Obj) :
    Limits.LimitCone (Limits.pair X Y) where
  cone := Limits.BinaryFan.mk (P := Ctx.prod X Y)
    ⟨fun t ↦ (Ctx.prodEquiv X Y t).1, measurable_fst.comp (Ctx.prodEquiv X Y).measurable⟩
    ⟨fun t ↦ (Ctx.prodEquiv X Y t).2, measurable_snd.comp (Ctx.prodEquiv X Y).measurable⟩
  isLimit := Limits.BinaryFan.isLimitMk
    (fun s ↦ ⟨fun w ↦ (Ctx.prodEquiv X Y).symm (s.fst.toFun w, s.snd.toFun w),
      (Ctx.prodEquiv X Y).symm.measurable.comp (s.fst.measurable.prodMk s.snd.measurable)⟩)
    (fun s ↦ Hom.ext fun w ↦ by
      change (Ctx.prodEquiv X Y ((Ctx.prodEquiv X Y).symm _)).1 = _
      rw [(Ctx.prodEquiv X Y).apply_symm_apply]; rfl)
    (fun s ↦ Hom.ext fun w ↦ by
      change (Ctx.prodEquiv X Y ((Ctx.prodEquiv X Y).symm _)).2 = _
      rw [(Ctx.prodEquiv X Y).apply_symm_apply]; rfl)
    (fun s m hfst hsnd ↦ Hom.ext fun w ↦ by
      change m.toFun w = (Ctx.prodEquiv X Y).symm (s.fst.toFun w, s.snd.toFun w)
      have hp : Ctx.prodEquiv X Y (m.toFun w) = (s.fst.toFun w, s.snd.toFun w) :=
        Prod.ext (congrArg (fun k : s.pt ⟶ X ↦ k.toFun w) hfst)
          (congrArg (fun k : s.pt ⟶ Y ↦ k.toFun w) hsnd)
      simpa only [(Ctx.prodEquiv X Y).symm_apply_apply] using congrArg (Ctx.prodEquiv X Y).symm hp)

/-- Canonical cartesian monoidal category structure on `Ctx.Obj`. -/
noncomputable instance instCartesianMonoidalCategoryObj (Ctx : MeasurabilityBase.{u}) :
    CartesianMonoidalCategory Ctx.Obj :=
  CartesianMonoidalCategory.ofChosenFiniteProducts
    (terminalLimitCone Ctx) (binaryProductLimitCone Ctx)

/-- The monoidal tensor unit of `Ctx.Obj` is `Ctx.zero`. -/
@[simp] theorem tensorUnit_obj_eq (Ctx : MeasurabilityBase.{u}) : (𝟙_ Ctx.Obj) = Ctx.zero := by rfl

/-- The monoidal tensor product of `X, Y : Ctx.Obj` is `Ctx.prod X Y`. -/
@[simp] theorem tensorObj_obj_eq (Ctx : MeasurabilityBase.{u}) (X Y : Ctx.Obj) :
    (X ⊗ Y) = Ctx.prod X Y := by rfl

/-- Pointwise action of `tensorHom` on `Ctx.Obj`. -/
@[simp] theorem tensorHom_obj_apply (Ctx : MeasurabilityBase.{u}) {X₁ Y₁ X₂ Y₂ : Ctx.Obj}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (t : Ctx.Carrier (Ctx.prod X₁ X₂)) :
    (f ⊗ₘ g).toFun t = (Ctx.prodEquiv Y₁ Y₂).symm
      (f.toFun (Ctx.prodEquiv X₁ X₂ t).1, g.toFun (Ctx.prodEquiv X₁ X₂ t).2) := by rfl

/-- Pointwise action of `whiskerRight` on `Ctx.Obj`. -/
@[simp] theorem whiskerRight_obj_apply (Ctx : MeasurabilityBase.{u}) {X Y : Ctx.Obj}
    (f : X ⟶ Y) (Z : Ctx.Obj) (t : Ctx.Carrier (Ctx.prod X Z)) :
    (f ▷ Z).toFun t = (Ctx.prodEquiv Y Z).symm
      (f.toFun (Ctx.prodEquiv X Z t).1, (Ctx.prodEquiv X Z t).2) := by rfl

/-- Pointwise action of `whiskerLeft` on `Ctx.Obj`. -/
@[simp] theorem whiskerLeft_obj_apply (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj) {Y Z : Ctx.Obj}
    (g : Y ⟶ Z) (t : Ctx.Carrier (Ctx.prod X Y)) :
    (X ◁ g).toFun t = (Ctx.prodEquiv X Z).symm
      ((Ctx.prodEquiv X Y t).1, g.toFun (Ctx.prodEquiv X Y t).2) := by rfl

/-- Pointwise action of the associator in `Ctx.Obj`. -/
@[simp] theorem associator_obj_hom_apply (Ctx : MeasurabilityBase.{u}) (X Y Z : Ctx.Obj)
    (t : Ctx.Carrier (Ctx.prod (Ctx.prod X Y) Z)) :
    (α_ X Y Z).hom.toFun t = (Ctx.prodEquiv X (Ctx.prod Y Z)).symm
      ((Ctx.prodEquiv X Y (Ctx.prodEquiv (Ctx.prod X Y) Z t).1).1, (Ctx.prodEquiv Y Z).symm
        ((Ctx.prodEquiv X Y (Ctx.prodEquiv (Ctx.prod X Y) Z t).1).2,
          (Ctx.prodEquiv (Ctx.prod X Y) Z t).2)) := by rfl

/-- Pointwise action of the left unitor in `Ctx.Obj`. -/
@[simp] theorem leftUnitor_obj_hom_apply (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (t : Ctx.Carrier (Ctx.prod Ctx.zero X)) : (λ_ X).hom.toFun t = (Ctx.prodEquiv Ctx.zero X t).2 :=
  by rfl

/-- Pointwise action of the right unitor in `Ctx.Obj`. -/
@[simp] theorem rightUnitor_obj_hom_apply (Ctx : MeasurabilityBase.{u}) (X : Ctx.Obj)
    (t : Ctx.Carrier (Ctx.prod X Ctx.zero)) : (ρ_ X).hom.toFun t = (Ctx.prodEquiv X Ctx.zero t).1 :=
  by rfl

end MeasurabilityBase

/-- Canonical isomorphism `unitIntegrableCone Ctx ≅
finiteMeasureIntegrableCone Ctx (Ctx.Carrier Ctx.zero)`. -/
noncomputable def finiteMeasureZeroIsoUnit (Ctx : MeasurabilityBase.{u}) :
    unitIntegrableCone Ctx ≅ finiteMeasureIntegrableCone Ctx (Ctx.Carrier Ctx.zero) where
  hom := ptIntegrableConeHom (C := finiteMeasureIntegrableCone Ctx (Ctx.Carrier Ctx.zero))
    (finiteMeasureDirac (default : Ctx.Carrier Ctx.zero))
    (le_of_eq (coneNorm_finiteMeasureDirac default))
  inv := (DFunLike.coe (F := IntegrableConeHom _ _)
      (coneIntegralPathIso Ctx Ctx.zero (unitIntegrableCone Ctx)).hom
      (MeasurablePath.const (unitIntegrableCone Ctx).toMeasurableCone Ctx.zero
        (Order.ULiftCone.up (1 : ℝ≥0)))).toIntegrableConeHom (by
      let c1 : MeasurablePath (unitIntegrableCone Ctx).toMeasurableCone Ctx.zero :=
        MeasurablePath.const _ Ctx.zero (Order.ULiftCone.up (1 : ℝ≥0))
      have h1 : coneNorm c1 = 1 := by
        rw [MeasurablePath.coneNorm_eq]
        exact (MeasurablePath.pathNorm_const _ Ctx.zero _).trans Order.coneNorm_unitCone_one.{u}
      exact ((coneIntegralPathIso Ctx Ctx.zero (unitIntegrableCone Ctx)).hom.coneNorm_le c1).trans
        (le_of_eq h1))
  hom_inv_id := IntegrableCone.hom_ext fun u ↦ by
    rw [IntegrableCone.comp_coe_apply, IntegrableCone.id_coe_apply]
    let δ₀ : finiteMeasureIntegrableCone Ctx (Ctx.Carrier Ctx.zero) :=
      finiteMeasureDirac (default : Ctx.Carrier Ctx.zero)
    let h := ptIntegrableConeHom (C := finiteMeasureIntegrableCone Ctx (Ctx.Carrier Ctx.zero))
      δ₀ (le_of_eq (coneNorm_finiteMeasureDirac default))
    change (unitIntegrableCone Ctx).coneIntegral (MeasurablePath.const
        (unitIntegrableCone Ctx).toMeasurableCone Ctx.zero (Order.ULiftCone.up (1 : ℝ≥0)))
      ((DFunLike.coe (F := IntegrableConeHom _ _) h u).toFiniteMeasure :
        Measure (Ctx.Carrier Ctx.zero)) = u
    rw [ptIntegrableConeHom_apply,
      (unitIntegrableCone Ctx).coneIntegral_const Ctx.zero (Order.ULiftCone.up (1 : ℝ≥0))]
    have hmass : (((u.down • δ₀ : FiniteMeasureCone (Ctx.Carrier Ctx.zero)).toFiniteMeasure :
        Measure (Ctx.Carrier Ctx.zero)) Set.univ).toNNReal = u.down := by
      have h1 : coneNorm (u.down • (finiteMeasureDirac (default : Ctx.Carrier Ctx.zero) :
          FiniteMeasureCone _)) = u.down := by
            rw [coneNorm_smul, coneNorm_finiteMeasureDirac, mul_one]
      rwa [FiniteMeasureCone.coneNorm_eq] at h1
    change (((u.down • δ₀ : FiniteMeasureCone (Ctx.Carrier Ctx.zero)).toFiniteMeasure :
      Measure (Ctx.Carrier Ctx.zero)) Set.univ).toNNReal • Order.ULiftCone.up (1 : ℝ≥0) = u
    rw [hmass]; exact Order.ULiftCone.ext (mul_one u.down)
  inv_hom_id := eq_of_eq_on_finiteMeasureDirac fun r ↦ by
    obtain rfl : r = default := Subsingleton.elim r default
    let δ₀ : finiteMeasureIntegrableCone Ctx (Ctx.Carrier Ctx.zero) :=
      finiteMeasureDirac (default : Ctx.Carrier Ctx.zero)
    let h := ptIntegrableConeHom (C := finiteMeasureIntegrableCone Ctx (Ctx.Carrier Ctx.zero))
      δ₀ (le_of_eq (coneNorm_finiteMeasureDirac default))
    change DFunLike.coe (F := IntegrableConeHom _ _) h ((unitIntegrableCone Ctx).coneIntegral
      (MeasurablePath.const (unitIntegrableCone Ctx).toMeasurableCone Ctx.zero
        (Order.ULiftCone.up (1 : ℝ≥0))) (δ₀.toFiniteMeasure : Measure _)) = δ₀
    rw [ptIntegrableConeHom_apply,
      (unitIntegrableCone Ctx).coneIntegral_const Ctx.zero (Order.ULiftCone.up (1 : ℝ≥0))]
    have hmass : ((δ₀.toFiniteMeasure : Measure (Ctx.Carrier Ctx.zero)) Set.univ).toNNReal = 1 := by
      have h1 := coneNorm_finiteMeasureDirac (default : Ctx.Carrier Ctx.zero)
      rwa [FiniteMeasureCone.coneNorm_eq] at h1
    rw [hmass]; change (1 * 1 : ℝ≥0) • δ₀ = δ₀; rw [mul_one, one_smul]

/-- Pointwise evaluation of `(finiteMeasureZeroIsoUnit Ctx).hom`. -/
theorem finiteMeasureZeroIsoUnit_hom_apply (Ctx : MeasurabilityBase.{u})
    (u : unitIntegrableCone Ctx) :
    DFunLike.coe (F := IntegrableConeHom _ _) (finiteMeasureZeroIsoUnit Ctx).hom u =
      u.down • finiteMeasureDirac (default : Ctx.Carrier Ctx.zero) :=
        ptIntegrableConeHom_apply _ _ u

/-- Pointwise evaluation of `(finiteMeasureZeroIsoUnit Ctx).inv`. -/
theorem finiteMeasureZeroIsoUnit_inv_apply (Ctx : MeasurabilityBase.{u})
    (μ : finiteMeasureIntegrableCone Ctx (Ctx.Carrier Ctx.zero)) :
    DFunLike.coe (F := IntegrableConeHom _ _) (finiteMeasureZeroIsoUnit Ctx).inv μ =
      Order.ULiftCone.up μ.toFiniteMeasure.mass := by
  change (unitIntegrableCone Ctx).coneIntegral (MeasurablePath.const
    (unitIntegrableCone Ctx).toMeasurableCone Ctx.zero (Order.ULiftCone.up (1 : ℝ≥0)))
    (μ.toFiniteMeasure : Measure (Ctx.Carrier Ctx.zero)) = _
  rw [(unitIntegrableCone Ctx).coneIntegral_const Ctx.zero (Order.ULiftCone.up (1 : ℝ≥0))]
  exact Order.ULiftCone.ext (mul_one _)

private noncomputable def unitBallEquivOfIso {A B : IntegrableCone Ctx} (e : A ≅ B) :
    Order.unitBall A ≃ Order.unitBall B where
  toFun x := ⟨DFunLike.coe (F := IntegrableConeHom _ _) e.hom x.1,
    Order.mem_unitBall_iff.mpr ((e.hom.coneNorm_le x.1).trans (Order.mem_unitBall_iff.mp x.2))⟩
  invFun y := ⟨DFunLike.coe (F := IntegrableConeHom _ _) e.inv y.1,
    Order.mem_unitBall_iff.mpr ((e.inv.coneNorm_le y.1).trans (Order.mem_unitBall_iff.mp y.2))⟩
  left_inv x := Subtype.ext <| by
    have h := congrArg (fun k ↦ DFunLike.coe (F := IntegrableConeHom _ _) k x.1) e.hom_inv_id
    simpa only [IntegrableCone.comp_coe_apply, IntegrableCone.id_coe_apply] using h
  right_inv y := Subtype.ext <| by
    have h := congrArg (fun k ↦ DFunLike.coe (F := IntegrableConeHom _ _) k y.1) e.inv_hom_id
    simpa only [IntegrableCone.comp_coe_apply, IntegrableCone.id_coe_apply] using h

private noncomputable def prodTensorMidEquiv (Ctx : MeasurabilityBase.{u}) (X Y : Ctx.Obj)
    (B : IntegrableCone Ctx) :
    (finiteMeasureIntegrableCone Ctx (Ctx.Carrier (Ctx.prod X Y)) ⟶ B) ≃
      Order.unitBall (pathIntegrableCone Ctx X
        (linHomIntegrableCone (finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y)) B)) :=
  (integrableConeHomEquivUnitBall _ B).trans <|
  (unitBallEquivOfIso (coneIntegralPathIso Ctx (Ctx.prod X Y) B).symm).trans <|
  (unitBallEquivOfIso (pathFlattenIntegrableIso B X Y).symm).trans <|
  unitBallEquivOfIso (((pathIntegrableFunctor Ctx).obj (Opposite.op X)).mapIso
    (coneIntegralPathIso Ctx Y B))

private noncomputable def prodTensorHomEquiv (Ctx : MeasurabilityBase.{u}) (X Y : Ctx.Obj)
    (B : IntegrableCone Ctx) :
    (finiteMeasureIntegrableCone Ctx (Ctx.Carrier (Ctx.prod X Y)) ⟶ B) ≃
      (coneTensorObj (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X))
        (finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y)) ⟶ B) :=
  (prodTensorMidEquiv Ctx X Y B).trans <|
  (unitBallEquivOfIso (coneIntegralPathIso Ctx X _)).trans <|
  (integrableConeHomEquivUnitBall _ _).symm.trans (coneTensorHomEquiv _ _ B).symm

private theorem prodTensorMidEquiv_eval (Ctx : MeasurabilityBase.{u}) (X Y : Ctx.Obj)
    (B : IntegrableCone Ctx)
    (g : finiteMeasureIntegrableCone Ctx (Ctx.Carrier (Ctx.prod X Y)) ⟶ B)
    (r : Ctx.Carrier X) (ν : finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y)) :
    let AY := finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y)
    let η : MeasurablePath (linHomIntegrableCone AY B).toMeasurableCone X :=
      (prodTensorMidEquiv Ctx X Y B g).1
    DFunLike.coe (F := IntegrableLinearMap AY B) (η r) ν =
      B.coneIntegral
        ((DFunLike.coe (F := IntegrableConeHom _ _)
          (coneIntegralPathIso Ctx (Ctx.prod X Y) B).inv g.toIntegrableLinearMap).precomp
          (fun s ↦ (Ctx.prodEquiv X Y).symm (r, s))
          ((Ctx.prodEquiv X Y).symm.measurable.comp (measurable_const.prodMk measurable_id)))
        (ν.toFiniteMeasure : Measure (Ctx.Carrier Y)) := by
  intro AY η
  let β0 : pathIntegrableCone Ctx (Ctx.prod X Y) B :=
    DFunLike.coe (F := IntegrableConeHom _ _)
      (coneIntegralPathIso Ctx (Ctx.prod X Y) B).inv g.toIntegrableLinearMap
  let β1 : pathIntegrableCone Ctx X (pathIntegrableCone Ctx Y B) :=
    DFunLike.coe (F := IntegrableConeHom _ _) (pathFlattenIntegrableIso B X Y).inv β0
  have hηr : η r = DFunLike.coe (F := IntegrableConeHom _ _)
      (coneIntegralPathIso Ctx Y B).hom (DFunLike.coe (F := MeasurablePath _ X) β1 r) :=
    pathFunctorHom_apply (id : Ctx.Carrier X → Ctx.Carrier X) measurable_id
      (coneIntegralPathIso Ctx Y B).hom β1 r
  rw [hηr, coneIntegralPathIso_hom_apply]
  exact congrArg (fun p ↦ B.coneIntegral p _)
    (MeasurablePath.ext fun s ↦ pathUnflattenIntegrableHom_apply B X Y β0 r s)

private theorem prodTensorHomEquiv_pureTensor_dirac (Ctx : MeasurabilityBase.{u})
    (X Y : Ctx.Obj) (B : IntegrableCone Ctx)
    (g : finiteMeasureIntegrableCone Ctx (Ctx.Carrier (Ctx.prod X Y)) ⟶ B)
    (r : Ctx.Carrier X) (s : Ctx.Carrier Y) :
    DFunLike.coe (F := IntegrableConeHom _ B) (prodTensorHomEquiv Ctx X Y B g)
        (pureTensor (finiteMeasureDirac r) (finiteMeasureDirac s)) =
      DFunLike.coe (F := IntegrableConeHom _ B) g
        (finiteMeasureDirac ((Ctx.prodEquiv X Y).symm (r, s))) := by
  let AY := finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y)
  let η : MeasurablePath (linHomIntegrableCone AY B).toMeasurableCone X :=
    (prodTensorMidEquiv Ctx X Y B g).1
  refine (coneTensorHomEquiv_symm_pureTensor
    ((integrableConeHomEquivUnitBall _ _).symm <|
      unitBallEquivOfIso (coneIntegralPathIso Ctx X _) (prodTensorMidEquiv Ctx X Y B g))
    (finiteMeasureDirac r) (finiteMeasureDirac s)).trans ?_
  change DFunLike.coe (F := IntegrableLinearMap AY B)
    ((linHomIntegrableCone AY B).coneIntegral η
      ((finiteMeasureDirac r).toFiniteMeasure : Measure (Ctx.Carrier X)))
    (finiteMeasureDirac s) = _
  have hdir1 : (linHomIntegrableCone AY B).coneIntegral η
      ((finiteMeasureDirac r).toFiniteMeasure : Measure (Ctx.Carrier X)) = η r := by
    rw [finiteMeasureDirac_def]; exact (linHomIntegrableCone AY B).coneIntegral_dirac η r
  rw [hdir1]
  refine (prodTensorMidEquiv_eval Ctx X Y B g r (finiteMeasureDirac s)).trans ?_
  rw [finiteMeasureDirac_def]
  exact (B.coneIntegral_dirac _ s).trans
    (coneIntegralPathIso_inv_apply Ctx (Ctx.prod X Y) B g.toIntegrableLinearMap
      ((Ctx.prodEquiv X Y).symm (r, s)))

private theorem prodTensorHomEquiv_pureTensor_id (Ctx : MeasurabilityBase.{u}) (X Y : Ctx.Obj)
    (μ : finiteMeasureIntegrableCone Ctx (Ctx.Carrier X))
    (ν : finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y)) :
    DFunLike.coe (F := IntegrableConeHom _ _) (prodTensorHomEquiv Ctx X Y
        (finiteMeasureIntegrableCone Ctx (Ctx.Carrier (Ctx.prod X Y))) (𝟙 _)) (pureTensor μ ν) =
      FiniteMeasureCone.of
        ((μ.toFiniteMeasure.prod ν.toFiniteMeasure).map (Ctx.prodEquiv X Y).symm) := by
  let AY := finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y)
  let B := finiteMeasureIntegrableCone Ctx (Ctx.Carrier (Ctx.prod X Y))
  let η : MeasurablePath (linHomIntegrableCone AY B).toMeasurableCone X :=
    (prodTensorMidEquiv Ctx X Y B (𝟙 B)).1
  refine (coneTensorHomEquiv_symm_pureTensor
    ((integrableConeHomEquivUnitBall _ _).symm <|
      unitBallEquivOfIso (coneIntegralPathIso Ctx X _) (prodTensorMidEquiv Ctx X Y B (𝟙 B)))
    μ ν).trans <| (linHomIntegrableCone_coneIntegral_coe_apply AY B η _ ν).trans
      (FiniteMeasureCone.ext (Subtype.ext ?_))
  ext W hW
  have happ := finiteMeasureIntegrableCone_coneIntegral_apply Ctx (Ctx.Carrier (Ctx.prod X Y))
    (linHomEvalPath ⟨η, η.isMeasurablePath⟩ ν) (μ.toFiniteMeasure : Measure (Ctx.Carrier X)) hW
  rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at happ; refine happ.trans ?_
  change _ = (((μ.toFiniteMeasure.prod ν.toFiniteMeasure).map (Ctx.prodEquiv X Y).symm :
    FiniteMeasure _) : Measure _) W
  rw [FiniteMeasure.toMeasure_map, Measure.map_apply (Ctx.prodEquiv X Y).symm.measurable hW,
    FiniteMeasure.toMeasure_prod, Measure.prod_apply ((Ctx.prodEquiv X Y).symm.measurable hW)]
  refine lintegral_congr fun r ↦ ?_
  change (((DFunLike.coe (F := IntegrableLinearMap AY B) (η r) ν).toFiniteMeasure W : ℝ≥0) :
    ℝ≥0∞) = _
  rw [prodTensorMidEquiv_eval Ctx X Y B (𝟙 B) r ν]
  refine (finiteMeasureIntegrableCone_coneIntegral_apply Ctx (Ctx.Carrier (Ctx.prod X Y))
    _ (ν.toFiniteMeasure : Measure (Ctx.Carrier Y)) hW).trans <| (lintegral_congr fun s ↦ ?_).trans
    (lintegral_indicator_one
      (((Ctx.prodEquiv X Y).symm.measurable hW).preimage measurable_prodMk_left))
  have hinv := congrArg (fun (m : FiniteMeasureCone (Ctx.Carrier (Ctx.prod X Y))) ↦
      ((m.toFiniteMeasure W : ℝ≥0) : ℝ≥0∞))
    (coneIntegralPathIso_inv_apply Ctx (Ctx.prod X Y) B
      (IntegrableConeHom.id B).toIntegrableLinearMap ((Ctx.prodEquiv X Y).symm (r, s)))
  refine hinv.trans ?_
  rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, finiteMeasureDirac_def]
  exact Measure.dirac_apply' _ hW

/-- Functor `(X, Y) ↦ finiteMeasureIntegrableCone Ctx (Ctx.Carrier (Ctx.prod X Y))`. -/
@[expose] noncomputable def finiteMeasureProdFunctor (Ctx : MeasurabilityBase.{u}) :
    Ctx.Obj × Ctx.Obj ⥤ IntegrableCone Ctx where
  obj p := finiteMeasureIntegrableCone Ctx (Ctx.Carrier (Ctx.prod p.1 p.2))
  map {p q} φ := (finiteMeasureIntegrableFunctor Ctx).map (φ.1 ⊗ₘ φ.2)
  map_id p := by
    change (finiteMeasureIntegrableFunctor Ctx).map (𝟙 p.1 ⊗ₘ 𝟙 p.2) = _
    rw [id_tensorHom_id, (finiteMeasureIntegrableFunctor Ctx).map_id]; rfl
  map_comp φ ψ := by
    change (finiteMeasureIntegrableFunctor Ctx).map ((φ.1 ≫ ψ.1) ⊗ₘ (φ.2 ≫ ψ.2)) = _
    rw [← tensorHom_comp_tensorHom, (finiteMeasureIntegrableFunctor Ctx).map_comp]; rfl

/-- Functor `(X, Y) ↦ Cmeas(X) ⊗ Cmeas(Y)` on `Ctx.Obj × Ctx.Obj`. -/
@[expose] noncomputable def finiteMeasureTensorFunctor (Ctx : MeasurabilityBase.{u}) :
    Ctx.Obj × Ctx.Obj ⥤ IntegrableCone Ctx where
  obj p := coneTensorObj (finiteMeasureIntegrableCone Ctx (Ctx.Carrier p.1))
    (finiteMeasureIntegrableCone Ctx (Ctx.Carrier p.2))
  map {p q} φ := coneTensorMap ((finiteMeasureIntegrableFunctor Ctx).map φ.1)
    ((finiteMeasureIntegrableFunctor Ctx).map φ.2)
  map_id p := by
    change coneTensorMap ((finiteMeasureIntegrableFunctor Ctx).map (𝟙 p.1))
      ((finiteMeasureIntegrableFunctor Ctx).map (𝟙 p.2)) = _
    rw [(finiteMeasureIntegrableFunctor Ctx).map_id,
      (finiteMeasureIntegrableFunctor Ctx).map_id, coneTensorMap_id]; rfl
  map_comp φ ψ := by
    change coneTensorMap ((finiteMeasureIntegrableFunctor Ctx).map (φ.1 ≫ ψ.1))
      ((finiteMeasureIntegrableFunctor Ctx).map (φ.2 ≫ ψ.2)) = _
    rw [(finiteMeasureIntegrableFunctor Ctx).map_comp,
      (finiteMeasureIntegrableFunctor Ctx).map_comp, coneTensorMap_comp]; rfl

private theorem pushforward_finiteMeasureDirac (Ctx : MeasurabilityBase.{u}) {X Y : Ctx.Obj}
    (φ : X ⟶ Y) (r : Ctx.Carrier X) :
    DFunLike.coe (F := IntegrableConeHom _ _)
      ((finiteMeasureIntegrableFunctor Ctx).map φ) (finiteMeasureDirac r) =
      finiteMeasureDirac (φ.toFun r) := by
  have hL : DFunLike.coe (F := IntegrableConeHom _ _)
      ((finiteMeasureIntegrableFunctor Ctx).map φ) (finiteMeasureDirac r) =
      FiniteMeasureCone.of ((finiteMeasureDirac r).toFiniteMeasure.map φ.toFun) := by
    rw [finiteMeasureIntegrableFunctor_map]
    exact finiteMeasurePushforwardIntegrable_apply Ctx φ.toFun φ.measurable (finiteMeasureDirac r)
  refine hL.trans (FiniteMeasureCone.ext (Subtype.ext ?_))
  change (((finiteMeasureDirac r).toFiniteMeasure.map φ.toFun :
    FiniteMeasure (Ctx.Carrier Y)) : Measure (Ctx.Carrier Y)) = _
  rw [FiniteMeasure.toMeasure_map, finiteMeasureDirac_def, finiteMeasureDirac_def]
  exact measure_map_dirac_of_measurable φ.measurable r

private theorem prodTensorHomEquiv_nat_left (Ctx : MeasurabilityBase.{u})
    {p p' : Ctx.Obj × Ctx.Obj} {B : IntegrableCone Ctx} (φ : p' ⟶ p)
    (g : (finiteMeasureProdFunctor Ctx).obj p ⟶ B) :
    prodTensorHomEquiv Ctx p'.1 p'.2 B ((finiteMeasureProdFunctor Ctx).map φ ≫ g) =
      (finiteMeasureTensorFunctor Ctx).map φ ≫ prodTensorHomEquiv Ctx p.1 p.2 B g :=
  coneTensor_finiteMeasure_hom_ext fun r s ↦ by
    have hL := (prodTensorHomEquiv_pureTensor_dirac Ctx p'.1 p'.2 B
      ((finiteMeasureProdFunctor Ctx).map φ ≫ g) r s).trans
      (IntegrableCone.comp_coe_apply ((finiteMeasureProdFunctor Ctx).map φ) g _)
    have hR := IntegrableCone.comp_coe_apply ((finiteMeasureTensorFunctor Ctx).map φ)
      (prodTensorHomEquiv Ctx p.1 p.2 B g)
        (pureTensor (finiteMeasureDirac r) (finiteMeasureDirac s))
    refine hL.trans (Eq.trans ?_ hR.symm)
    have hLHS : DFunLike.coe (F := IntegrableConeHom _ B) g
        (DFunLike.coe (F := IntegrableConeHom _ _)
          ((finiteMeasureIntegrableFunctor Ctx).map (φ.1 ⊗ₘ φ.2))
          (finiteMeasureDirac ((Ctx.prodEquiv p'.1 p'.2).symm (r, s)))) =
        DFunLike.coe (F := IntegrableConeHom _ B) g
          (finiteMeasureDirac ((Ctx.prodEquiv p.1 p.2).symm (φ.1.toFun r, φ.2.toFun s))) := by
      refine (congrArg (DFunLike.coe (F := IntegrableConeHom _ B) g)
        (pushforward_finiteMeasureDirac Ctx (φ.1 ⊗ₘ φ.2) _)).trans ?_
      rw [MeasurabilityBase.tensorHom_obj_apply, (Ctx.prodEquiv p'.1 p'.2).apply_symm_apply]; rfl
    have harg := (coneTensorMap_pureTensor ((finiteMeasureIntegrableFunctor Ctx).map φ.1)
      ((finiteMeasureIntegrableFunctor Ctx).map φ.2)
      (finiteMeasureDirac r) (finiteMeasureDirac s)).trans
      (congrArg₂ pureTensor (pushforward_finiteMeasureDirac Ctx φ.1 r)
        (pushforward_finiteMeasureDirac Ctx φ.2 s))
    exact hLHS.trans ((congrArg (DFunLike.coe (F := IntegrableConeHom _ B)
      (prodTensorHomEquiv Ctx p.1 p.2 B g)) harg).trans
      (prodTensorHomEquiv_pureTensor_dirac Ctx p.1 p.2 B g (φ.1.toFun r) (φ.2.toFun s))).symm

private theorem prodTensorHomEquiv_nat_right (Ctx : MeasurabilityBase.{u})
    {p : Ctx.Obj × Ctx.Obj} {B B' : IntegrableCone Ctx}
    (g : (finiteMeasureProdFunctor Ctx).obj p ⟶ B) (h : B ⟶ B') :
    prodTensorHomEquiv Ctx p.1 p.2 B' (g ≫ h) = prodTensorHomEquiv Ctx p.1 p.2 B g ≫ h :=
  coneTensor_finiteMeasure_hom_ext fun r s ↦
    ((prodTensorHomEquiv_pureTensor_dirac Ctx p.1 p.2 B' (g ≫ h) r s).trans
      (IntegrableCone.comp_coe_apply g h _)).trans <|
    (congrArg (DFunLike.coe (F := IntegrableConeHom B B') h)
      (prodTensorHomEquiv_pureTensor_dirac Ctx p.1 p.2 B g r s).symm).trans
    (IntegrableCone.comp_coe_apply (prodTensorHomEquiv Ctx p.1 p.2 B g) h _).symm

/-- Natural isomorphism between `finiteMeasureTensorFunctor Ctx` and
`finiteMeasureProdFunctor Ctx`, constructed via Yoneda (`Functor.natIsoOfHomEquiv`). -/
noncomputable def finiteMeasureProdNatIsoTensor (Ctx : MeasurabilityBase.{u}) :
    finiteMeasureTensorFunctor Ctx ≅ finiteMeasureProdFunctor Ctx :=
  Functor.natIsoOfHomEquiv (F := finiteMeasureProdFunctor Ctx) (G := finiteMeasureTensorFunctor Ctx)
    (fun p B ↦ prodTensorHomEquiv Ctx p.1 p.2 B) (fun φ g ↦ prodTensorHomEquiv_nat_left Ctx φ g)
    (fun g h ↦ prodTensorHomEquiv_nat_right Ctx g h)

/-- Canonical natural isomorphism `Cmeas(X) ⊗ Cmeas(Y) ≅ Cmeas(X × Y)`. -/
noncomputable def finiteMeasureProdIsoTensor (Ctx : MeasurabilityBase.{u}) (X Y : Ctx.Obj) :
    coneTensorObj (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X))
      (finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y)) ≅
      finiteMeasureIntegrableCone Ctx (Ctx.Carrier (Ctx.prod X Y)) :=
  (finiteMeasureProdNatIsoTensor Ctx).app (X, Y)

private theorem finiteMeasureProdIsoTensor_hom_eq (Ctx : MeasurabilityBase.{u}) (X Y : Ctx.Obj) :
    (finiteMeasureProdIsoTensor Ctx X Y).hom = prodTensorHomEquiv Ctx X Y
        (finiteMeasureIntegrableCone Ctx (Ctx.Carrier (Ctx.prod X Y))) (𝟙 _) :=
  Functor.natIsoOfHomEquiv_hom_app (F := finiteMeasureProdFunctor Ctx)
    (G := finiteMeasureTensorFunctor Ctx) (fun p B ↦ prodTensorHomEquiv Ctx p.1 p.2 B)
    (fun φ g ↦ prodTensorHomEquiv_nat_left Ctx φ g)
    (fun g h ↦ prodTensorHomEquiv_nat_right Ctx g h) (X, Y)

/-- Characterization of `finiteMeasureProdIsoTensor` on pure tensors: `μ ⊗ ν ↦ μ × ν`. -/
@[simp] theorem finiteMeasureProdIsoTensor_hom_pureTensor (Ctx : MeasurabilityBase.{u})
    (X Y : Ctx.Obj) (μ : finiteMeasureIntegrableCone Ctx (Ctx.Carrier X))
    (ν : finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y)) :
    DFunLike.coe (F := IntegrableConeHom _ _) (finiteMeasureProdIsoTensor Ctx X Y).hom
        (pureTensor μ ν) =
      FiniteMeasureCone.of
        ((μ.toFiniteMeasure.prod ν.toFiniteMeasure).map (Ctx.prodEquiv X Y).symm) :=
  (congrArg (fun f ↦ DFunLike.coe (F := IntegrableConeHom _ _) f (pureTensor μ ν))
    (finiteMeasureProdIsoTensor_hom_eq Ctx X Y)).trans <|
    prodTensorHomEquiv_pureTensor_id Ctx X Y μ ν

/-- Characterization of `finiteMeasureProdIsoTensor` on pure tensors of Dirac measures. -/
theorem finiteMeasureProdIsoTensor_hom_dirac (Ctx : MeasurabilityBase.{u}) (X Y : Ctx.Obj)
    (r : Ctx.Carrier X) (s : Ctx.Carrier Y) :
    DFunLike.coe (F := IntegrableConeHom _ _) (finiteMeasureProdIsoTensor Ctx X Y).hom
        (pureTensor (finiteMeasureDirac r) (finiteMeasureDirac s)) =
      finiteMeasureDirac ((Ctx.prodEquiv X Y).symm (r, s)) :=
  (congrArg (fun f ↦ DFunLike.coe (F := IntegrableConeHom _ _) f
    (pureTensor (finiteMeasureDirac r) (finiteMeasureDirac s)))
    (finiteMeasureProdIsoTensor_hom_eq Ctx X Y)).trans <|
    (prodTensorHomEquiv_pureTensor_dirac Ctx X Y _ (𝟙 _) r s).trans <|
      IntegrableCone.id_coe_apply _ _

private theorem coneTensor_finiteMeasure_hom_ext₃ {X Y Z : Ctx.Obj} {B : IntegrableCone Ctx}
    {f g : coneTensorObj (coneTensorObj (finiteMeasureIntegrableCone Ctx (Ctx.Carrier X))
      (finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y)))
      (finiteMeasureIntegrableCone Ctx (Ctx.Carrier Z)) ⟶ B}
    (h : ∀ (r : Ctx.Carrier X) (s : Ctx.Carrier Y) (t : Ctx.Carrier Z),
      DFunLike.coe (F := IntegrableConeHom _ B) f
        (pureTensor (pureTensor (finiteMeasureDirac r) (finiteMeasureDirac s))
          (finiteMeasureDirac t)) =
      DFunLike.coe (F := IntegrableConeHom _ B) g
        (pureTensor (pureTensor (finiteMeasureDirac r) (finiteMeasureDirac s))
          (finiteMeasureDirac t))) : f = g :=
  (coneTensorHomEquiv _ _ B).injective <| coneTensor_finiteMeasure_hom_ext fun r s ↦
    linearMap_eq_of_eq_on_finiteMeasureDirac fun t ↦
      (coneTensorHomEquiv_apply f _ (finiteMeasureDirac t)).trans
        ((h r s t).trans (coneTensorHomEquiv_apply g _ (finiteMeasureDirac t)).symm)

/-- Core strong monoidal structure on `finiteMeasureIntegrableFunctor Ctx`. -/
noncomputable def finiteMeasureIntegrableFunctorCoreMonoidal (Ctx : MeasurabilityBase.{u}) :
    (finiteMeasureIntegrableFunctor Ctx).CoreMonoidal where
  εIso := finiteMeasureZeroIsoUnit Ctx
  μIso X Y := finiteMeasureProdIsoTensor Ctx X Y
  μIso_hom_natural_left {X Y} f X' := by
    have hnat := (finiteMeasureProdNatIsoTensor Ctx).hom.naturality (X := (X, X')) (Y := (Y, X'))
      (f, 𝟙 X')
    change coneTensorMap ((finiteMeasureIntegrableFunctor Ctx).map f)
        ((finiteMeasureIntegrableFunctor Ctx).map (𝟙 X')) ≫
        (finiteMeasureProdIsoTensor Ctx Y X').hom =
      (finiteMeasureProdIsoTensor Ctx X X').hom ≫
        (finiteMeasureIntegrableFunctor Ctx).map (f ⊗ₘ 𝟙 X') at hnat
    rwa [(finiteMeasureIntegrableFunctor Ctx).map_id, tensorHom_id] at hnat
  μIso_hom_natural_right {X Y} X' f := by
    have hnat := (finiteMeasureProdNatIsoTensor Ctx).hom.naturality (X := (X', X)) (Y := (X', Y))
      (𝟙 X', f)
    change coneTensorMap ((finiteMeasureIntegrableFunctor Ctx).map (𝟙 X'))
        ((finiteMeasureIntegrableFunctor Ctx).map f) ≫
        (finiteMeasureProdIsoTensor Ctx X' Y).hom =
      (finiteMeasureProdIsoTensor Ctx X' X).hom ≫
        (finiteMeasureIntegrableFunctor Ctx).map (𝟙 X' ⊗ₘ f) at hnat
    rwa [(finiteMeasureIntegrableFunctor Ctx).map_id, id_tensorHom] at hnat
  associativity X Y Z := coneTensor_finiteMeasure_hom_ext₃ fun r s t ↦ by
    let AX := finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)
    let AY := finiteMeasureIntegrableCone Ctx (Ctx.Carrier Y)
    let AZ := finiteMeasureIntegrableCone Ctx (Ctx.Carrier Z)
    let δr : AX := finiteMeasureDirac r
    let δs : AY := finiteMeasureDirac s
    let δt : AZ := finiteMeasureDirac t
    let x : coneTensorObj (coneTensorObj AX AY) AZ := pureTensor (pureTensor δr δs) δt
    have hL : DFunLike.coe (F := IntegrableConeHom _ _)
        ((finiteMeasureProdIsoTensor Ctx X Y).hom ▷ AZ ≫
          (finiteMeasureProdIsoTensor Ctx (Ctx.prod X Y) Z).hom ≫
          (finiteMeasureIntegrableFunctor Ctx).map (α_ X Y Z).hom) x =
        finiteMeasureDirac ((Ctx.prodEquiv X (Ctx.prod Y Z)).symm
          (r, (Ctx.prodEquiv Y Z).symm (s, t))) := by
      change DFunLike.coe (F := IntegrableConeHom _ _)
          ((finiteMeasureIntegrableFunctor Ctx).map (α_ X Y Z).hom)
          (DFunLike.coe (F := IntegrableConeHom _ _)
            (finiteMeasureProdIsoTensor Ctx (Ctx.prod X Y) Z).hom
            (DFunLike.coe (F := IntegrableConeHom _ _)
              (coneTensorMap (finiteMeasureProdIsoTensor Ctx X Y).hom (𝟙 AZ)) x)) = _
      rw [coneTensorMap_pureTensor, IntegrableCone.id_coe_apply,
        finiteMeasureProdIsoTensor_hom_dirac, finiteMeasureProdIsoTensor_hom_dirac]
      exact (pushforward_finiteMeasureDirac Ctx (α_ X Y Z).hom _).trans <| by
        rw [MeasurabilityBase.associator_obj_hom_apply,
          (Ctx.prodEquiv (Ctx.prod X Y) Z).apply_symm_apply,
          (Ctx.prodEquiv X Y).apply_symm_apply]; rfl
    have hR : DFunLike.coe (F := IntegrableConeHom _ _)
        ((α_ AX AY AZ).hom ≫ AX ◁ (finiteMeasureProdIsoTensor Ctx Y Z).hom ≫
          (finiteMeasureProdIsoTensor Ctx X (Ctx.prod Y Z)).hom) x =
        finiteMeasureDirac ((Ctx.prodEquiv X (Ctx.prod Y Z)).symm
          (r, (Ctx.prodEquiv Y Z).symm (s, t))) := by
      change DFunLike.coe (F := IntegrableConeHom _ _)
          (finiteMeasureProdIsoTensor Ctx X (Ctx.prod Y Z)).hom
          (DFunLike.coe (F := IntegrableConeHom _ _)
            (coneTensorMap (𝟙 AX) (finiteMeasureProdIsoTensor Ctx Y Z).hom)
            (DFunLike.coe (F := IntegrableConeHom _ _) (α_ AX AY AZ).hom x)) = _
      rw [associator_pureTensor, coneTensorMap_pureTensor, IntegrableCone.id_coe_apply,
        finiteMeasureProdIsoTensor_hom_dirac, finiteMeasureProdIsoTensor_hom_dirac]
    exact hL.trans hR.symm
  left_unitality X := by
    let AX := finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)
    apply (coneTensorHomEquiv (unitIntegrableCone Ctx) AX AX).injective
    refine IntegrableCone.hom_ext fun u ↦ linearMap_eq_of_eq_on_finiteMeasureDirac fun r ↦ ?_
    let d0 : finiteMeasureIntegrableCone Ctx (Ctx.Carrier Ctx.zero) :=
      finiteMeasureDirac (default : Ctx.Carrier Ctx.zero)
    let dr : AX := finiteMeasureDirac r
    let μL := (finiteMeasureProdIsoTensor Ctx Ctx.zero X).hom
    let fL := (finiteMeasureIntegrableFunctor Ctx).map (λ_ X).hom
    refine (coneTensorHomEquiv_apply (λ_ AX).hom u dr).trans <|
      ((leftUnitor_pureTensor AX u dr).trans ?_).trans
      (coneTensorHomEquiv_apply ((finiteMeasureZeroIsoUnit Ctx).hom ▷ AX ≫ μL ≫ fL) u dr).symm
    have hs1 : DFunLike.coe (F := IntegrableConeHom _ _)
        (coneTensorMap (finiteMeasureZeroIsoUnit Ctx).hom (𝟙 AX)) (pureTensor u dr) =
        u.down • pureTensor d0 dr :=
      (coneTensorMap_pureTensor _ (𝟙 AX) u dr).trans <| by
        rw [IntegrableCone.id_coe_apply, finiteMeasureZeroIsoUnit_hom_apply]
        exact @pureTensor_smul_left Ctx _ AX u.down d0 dr
    have hs2 : DFunLike.coe (F := IntegrableConeHom _ _) μL (u.down • pureTensor d0 dr) =
        u.down • finiteMeasureDirac ((Ctx.prodEquiv Ctx.zero X).symm (default, r)) := by
      rw [IntegrableConeHom.map_smul, finiteMeasureProdIsoTensor_hom_dirac]; rfl
    have hs3 : DFunLike.coe (F := IntegrableConeHom _ _) fL
        (u.down • finiteMeasureDirac ((Ctx.prodEquiv Ctx.zero X).symm (default, r))) =
        u.down • dr :=
      (IntegrableConeHom.map_smul fL u.down _).trans <| congrArg (u.down • ·) <|
        (pushforward_finiteMeasureDirac Ctx (λ_ X).hom _).trans <| by
          rw [MeasurabilityBase.leftUnitor_obj_hom_apply,
            (Ctx.prodEquiv Ctx.zero X).apply_symm_apply]
    exact ((congrArg (fun x ↦ DFunLike.coe (F := IntegrableConeHom _ _) fL
      (DFunLike.coe (F := IntegrableConeHom _ _) μL x)) hs1).trans
      ((congrArg (DFunLike.coe (F := IntegrableConeHom _ _) fL) hs2).trans hs3)).symm
  right_unitality X := by
    let AX := finiteMeasureIntegrableCone Ctx (Ctx.Carrier X)
    apply (coneTensorHomEquiv AX (unitIntegrableCone Ctx) AX).injective
    refine eq_of_eq_on_finiteMeasureDirac fun r ↦ IntegrableLinearMap.ext fun u ↦ ?_
    let d0 : finiteMeasureIntegrableCone Ctx (Ctx.Carrier Ctx.zero) :=
      finiteMeasureDirac (default : Ctx.Carrier Ctx.zero)
    let dr : AX := finiteMeasureDirac r
    let μR := (finiteMeasureProdIsoTensor Ctx X Ctx.zero).hom
    let fR := (finiteMeasureIntegrableFunctor Ctx).map (ρ_ X).hom
    refine (coneTensorHomEquiv_apply (ρ_ AX).hom dr u).trans <|
      ((rightUnitor_pureTensor AX dr u).trans ?_).trans
      (coneTensorHomEquiv_apply (AX ◁ (finiteMeasureZeroIsoUnit Ctx).hom ≫ μR ≫ fR) dr u).symm
    have hs1 : DFunLike.coe (F := IntegrableConeHom _ _)
        (coneTensorMap (𝟙 AX) (finiteMeasureZeroIsoUnit Ctx).hom) (pureTensor dr u) =
        u.down • pureTensor dr d0 :=
      (coneTensorMap_pureTensor (𝟙 AX) _ dr u).trans <| by
        rw [IntegrableCone.id_coe_apply, finiteMeasureZeroIsoUnit_hom_apply]
        exact @pureTensor_smul_right Ctx AX _ u.down dr d0
    have hs2 : DFunLike.coe (F := IntegrableConeHom _ _) μR (u.down • pureTensor dr d0) =
        u.down • finiteMeasureDirac ((Ctx.prodEquiv X Ctx.zero).symm (r, default)) := by
      rw [IntegrableConeHom.map_smul, finiteMeasureProdIsoTensor_hom_dirac]; rfl
    have hs3 : DFunLike.coe (F := IntegrableConeHom _ _) fR
        (u.down • finiteMeasureDirac ((Ctx.prodEquiv X Ctx.zero).symm (r, default))) =
        u.down • dr :=
      (IntegrableConeHom.map_smul fR u.down _).trans <| congrArg (u.down • ·) <|
        (pushforward_finiteMeasureDirac Ctx (ρ_ X).hom _).trans <| by
          rw [MeasurabilityBase.rightUnitor_obj_hom_apply,
            (Ctx.prodEquiv X Ctx.zero).apply_symm_apply]
    exact ((congrArg (fun x ↦ DFunLike.coe (F := IntegrableConeHom _ _) fR
      (DFunLike.coe (F := IntegrableConeHom _ _) μR x)) hs1).trans
      ((congrArg (DFunLike.coe (F := IntegrableConeHom _ _) fR) hs2).trans hs3)).symm

/-- Strong monoidal functor instance for `finiteMeasureIntegrableFunctor Ctx`. -/
noncomputable instance instMonoidalFiniteMeasureIntegrableFunctor (Ctx : MeasurabilityBase.{u}) :
    (finiteMeasureIntegrableFunctor Ctx).Monoidal :=
  (finiteMeasureIntegrableFunctorCoreMonoidal Ctx).toMonoidal

end MonoidalMeasureFunctor

/-! ### 6. Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for `coneIntegralPathIso`, `finiteMeasureZeroIsoUnit`, and
`finiteMeasureProdIsoTensor` on any measurability context `Ctx`. -/
theorem coneIntegralPathIso_witness (Ctx : MeasurabilityBase.{u}) :
    let U := unitIntegrableCone Ctx
    let one : U := Order.ULiftCone.up (1 : ℝ≥0)
    let δ₀ : finiteMeasureIntegrableCone Ctx (Ctx.Carrier Ctx.zero) :=
      finiteMeasureDirac (default : Ctx.Carrier Ctx.zero)
    DFunLike.coe (F := IntegrableConeHom _ _) (finiteMeasureZeroIsoUnit Ctx).hom one = δ₀ ∧
      DFunLike.coe (F := IntegrableConeHom _ _) (finiteMeasureZeroIsoUnit Ctx).inv δ₀ = one ∧
      coneNorm (DFunLike.coe (F := IntegrableConeHom _ _)
        (finiteMeasureProdIsoTensor Ctx Ctx.zero Ctx.zero).hom (pureTensor δ₀ δ₀)) = 1 ∧
      DFunLike.coe (F := IntegrableConeHom _ _)
        (finiteMeasureProdIsoTensor Ctx Ctx.zero Ctx.zero).hom (pureTensor δ₀ δ₀) ≠ 0 := by
  intro U one δ₀
  have hnorm : coneNorm (DFunLike.coe (F := IntegrableConeHom _ _)
      (finiteMeasureProdIsoTensor Ctx Ctx.zero Ctx.zero).hom (pureTensor δ₀ δ₀)) = 1 := by
    rw [finiteMeasureProdIsoTensor_hom_dirac Ctx Ctx.zero Ctx.zero default default]
    exact coneNorm_finiteMeasureDirac ((Ctx.prodEquiv Ctx.zero Ctx.zero).symm (default, default))
  exact ⟨(finiteMeasureZeroIsoUnit_hom_apply Ctx one).trans (one_smul ℝ≥0 δ₀),
    (finiteMeasureZeroIsoUnit_inv_apply Ctx δ₀).trans <| Order.ULiftCone.ext <| by
      have hc := coneNorm_finiteMeasureDirac (default : Ctx.Carrier Ctx.zero)
      rwa [FiniteMeasureCone.coneNorm_eq] at hc,
    hnorm, fun h0 ↦ zero_ne_one (by rwa [h0, Order.coneNorm_zero] at hnorm)⟩

/-- Non-vacuity witness for `SubStochKernel Ctx` and `subStochKernelEquivProbabilityKernel` on
`Ctx.zero`, together with a nontrivial two-point substochastic kernel on `ULift.{u} Bool`. -/
theorem subStochKernel_witness (Ctx : MeasurabilityBase.{u}) :
    let X0 : SubStochKernel Ctx := ⟨Ctx.zero⟩
    let idK := (subStochKernelEquivProbabilityKernel Ctx X0 X0 (𝟙 X0)).1
    idK default Set.univ = 1 ∧
      ∃ κ : ProbabilityTheory.Kernel (ULift.{u} Bool) (ULift.{u} Bool),
        (∀ b, κ b Set.univ ≤ 1) ∧ κ (ULift.up true) {ULift.up false} = 1 := by
  intro X0 idK
  let κ : ProbabilityTheory.Kernel (ULift.{u} Bool) (ULift.{u} Bool) :=
    { toFun := fun b ↦ Measure.dirac (ULift.up (!b.down))
      measurable' := Measure.measurable_of_measurable_coe _ fun _ _ ↦ measurable_of_countable _ }
  refine ⟨?_, κ, fun b ↦ by simp [κ], ?_⟩
  · rw [subStochKernelEquivProbabilityKernel_apply, SubStochKernel.id_apply, finiteMeasureDirac_def]
    change Measure.dirac (default : Ctx.Carrier Ctx.zero) Set.univ = 1; simp
  · change Measure.dirac (ULift.up (!true)) {ULift.up false} = 1; simp

end Witnesses

end MeasureTheory
