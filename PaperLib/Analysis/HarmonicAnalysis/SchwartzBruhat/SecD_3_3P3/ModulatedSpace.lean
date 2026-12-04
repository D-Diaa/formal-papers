/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.ElementarySmooth
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.ModulatedStage
public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Exponential-Decay Schwartz–Bruhat Space `ModulatedExpDecaySchwartz M I`

This module constructs the locally convex inductive-limit space
`ModulatedExpDecaySchwartz M I` ($\mathcal{S}_I(G)$) of Schwartz–Bruhat functions with
$I$-exponential decay on an $\mathbb{R}_{>0}$-modulated locally compact abelian group
`M : ModulatedGroup G`.

## Main declarations

* `HarmonicAnalysis.SchwartzBruhat.ModulatedExpDecaySchwartz`: concrete realization of
  $\mathcal{S}_I(G)$ as functions `G → ℂ` arising from Fréchet stages `ModulatedStage M Γ I`,
  equipped with `TauCeti.finalLocallyConvexTopology`.
* `ModulatedExpDecaySchwartz.ofStageCLM`, `ModulatedExpDecaySchwartz.evalCLM`,
  `ModulatedExpDecaySchwartz.tmulStage`, `ModulatedExpDecaySchwartz.continuous_toFun`:
  stage embeddings, continuous point evaluation, pure tensors, and continuity on `G`.
* `ModulatedExpDecaySchwartz.topStageCLE`, `ModulatedExpDecaySchwartz.elementaryModulatedCLE`:
  topological linear isomorphisms in the finitely generated dual and elementary Lie group
  cases (`G¹ ≃ 𝕋^r × F`).
* `ModulatedExpDecaySchwartz.leftTranslateCLM`, `ModulatedExpDecaySchwartz.leftTranslateCLE`,
  `ModulatedExpDecaySchwartz.continuous_leftTranslate`: jointly continuous left-translation
  $G$-action on $\mathcal{S}_I(G)$.
* `ModulatedExpDecaySchwartz.isotypicProjCLM`,
  `ModulatedExpDecaySchwartz.isotypicProjCLM_apply_eq_isotypicProj`,
  `ModulatedExpDecaySchwartz.isotypicProjCLM_unique`,
  `ModulatedExpDecaySchwartz.mem_range_isotypicProjCLM_iff`,
  `ModulatedExpDecaySchwartz.isOpenQuotientMap_isotypicProjCLM_rangeRestrict`:
  continuous $\omega$-isotypic projectors $\Phi_{G,\omega}^I$ on $\mathcal{S}_I(G)$,
  uniqueness, commutation with $|·|_G^a$ and left translations, and openness onto the
  $\omega$-isotypic subspace.

## Source correspondence

Self-contained inductive-limit construction, continuous $G$-action, and $\omega$-isotypic
projectors for Schwartz–Bruhat spaces with $I$-exponential decay on $\mathbb{R}_{>0}$-modulated
locally compact abelian groups.
-/

public section

noncomputable section

open Complex Filter LocallyConvex MeasureTheory Set Topology
open scoped BigOperators HarmonicAnalysis.SchwartzBruhat NNReal Real TensorProduct

namespace HarmonicAnalysis.SchwartzBruhat

/-! ### The space `ModulatedExpDecaySchwartz M I` ($\mathcal{S}_I(G)$) -/

/-- The **Schwartz–Bruhat space with $I$-exponential decay** $\mathcal{S}_I(G)$ on a modulated
abelian topological group `M : ModulatedGroup G`, realized concretely as the union of the images
of the Fréchet stages `ModulatedStage M γ.toSubgroup I` in `G → ℂ`. -/
@[ext]
structure ModulatedExpDecaySchwartz {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (M : ModulatedGroup G) (I : Set ℝ) [Nonempty I] where
  /-- The underlying function `G → ℂ`. -/
  toFun : G → ℂ
  /-- Stage representation as an element of `ModulatedStage M γ.toSubgroup I` for some finitely
  generated dual subgroup `γ : FGSubgroup M.ker`. -/
  exists_stage : ∃ (γ : FGSubgroup M.ker) (u : ModulatedStage M γ.toSubgroup I),
    ∀ g : G, toFun g = stageToFun M γ.toSubgroup I u g

namespace ModulatedExpDecaySchwartz

section Algebraic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {M : ModulatedGroup G} {I : Set ℝ} [Nonempty I]

/-- Coercion from `ModulatedExpDecaySchwartz M I` to functions `G → ℂ`. -/
instance instFunLike : FunLike (ModulatedExpDecaySchwartz M I) G ℂ where
  coe := toFun
  coe_injective ϕ ψ h := by cases ϕ; cases ψ; congr

@[simp] theorem coe_mk (f : G → ℂ) (h) :
    ((⟨f, h⟩ : ModulatedExpDecaySchwartz M I) : G → ℂ) = f := by rfl

theorem exists_stage_apply (ϕ : ModulatedExpDecaySchwartz M I) :
    ∃ (γ : FGSubgroup M.ker) (u : ModulatedStage M γ.toSubgroup I),
      ∀ g : G, ϕ g = stageToFun M γ.toSubgroup I u g :=
  ϕ.exists_stage

/-- Zero element of `ModulatedExpDecaySchwartz M I`. -/
instance instZero : Zero (ModulatedExpDecaySchwartz M I) where
  zero := ⟨0, ⟨FGSubgroup.bot M.ker, 0, fun _ ↦ by simp⟩⟩

@[simp] theorem zero_apply (g : G) : (0 : ModulatedExpDecaySchwartz M I) g = 0 := by rfl

/-- Addition in `ModulatedExpDecaySchwartz M I`, passing to the join `γ₁.sup γ₂`. -/
instance instAdd : Add (ModulatedExpDecaySchwartz M I) where
  add ϕ₁ ϕ₂ :=
    ⟨fun g ↦ ϕ₁ g + ϕ₂ g, by
      obtain ⟨γ₁, u₁, hu₁⟩ := ϕ₁.exists_stage_apply
      obtain ⟨γ₂, u₂, hu₂⟩ := ϕ₂.exists_stage_apply
      refine ⟨γ₁.sup γ₂,
        stageMonoCLM M I (FGSubgroup.le_sup_left γ₁ γ₂) u₁ +
          stageMonoCLM M I (FGSubgroup.le_sup_right γ₁ γ₂) u₂,
        fun g ↦ ?_⟩
      rw [stageToFun_add, stageToFun_stageMonoCLM, stageToFun_stageMonoCLM, hu₁ g, hu₂ g]⟩

@[simp] theorem add_apply (ϕ₁ ϕ₂ : ModulatedExpDecaySchwartz M I) (g : G) :
    (ϕ₁ + ϕ₂) g = ϕ₁ g + ϕ₂ g := by rfl

/-- Negation in `ModulatedExpDecaySchwartz M I`. -/
instance instNeg : Neg (ModulatedExpDecaySchwartz M I) where
  neg ϕ :=
    ⟨fun g ↦ -ϕ g, by
      obtain ⟨γ, u, hu⟩ := ϕ.exists_stage_apply
      refine ⟨γ, (-1 : ℂ) • u, fun g ↦ ?_⟩
      rw [stageToFun_smul, hu g, neg_one_mul]⟩

@[simp] theorem neg_apply (ϕ : ModulatedExpDecaySchwartz M I) (g : G) :
    (-ϕ) g = -ϕ g := by rfl

/-- Subtraction in `ModulatedExpDecaySchwartz M I`. -/
instance instSub : Sub (ModulatedExpDecaySchwartz M I) where
  sub ϕ₁ ϕ₂ :=
    ⟨fun g ↦ ϕ₁ g - ϕ₂ g, by
      obtain ⟨γ₁, u₁, hu₁⟩ := ϕ₁.exists_stage_apply
      obtain ⟨γ₂, u₂, hu₂⟩ := ϕ₂.exists_stage_apply
      refine ⟨γ₁.sup γ₂,
        stageMonoCLM M I (FGSubgroup.le_sup_left γ₁ γ₂) u₁ +
          (-1 : ℂ) • stageMonoCLM M I (FGSubgroup.le_sup_right γ₁ γ₂) u₂,
        fun g ↦ ?_⟩
      rw [stageToFun_add, stageToFun_smul, stageToFun_stageMonoCLM, stageToFun_stageMonoCLM,
        hu₁ g, hu₂ g]
      ring⟩

@[simp] theorem sub_apply (ϕ₁ ϕ₂ : ModulatedExpDecaySchwartz M I) (g : G) :
    (ϕ₁ - ϕ₂) g = ϕ₁ g - ϕ₂ g := by rfl

/-- Scalar multiplication on `ModulatedExpDecaySchwartz M I`. -/
instance instSMul {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    SMul R (ModulatedExpDecaySchwartz M I) where
  smul r ϕ :=
    ⟨fun g ↦ r • ϕ g, by
      obtain ⟨γ, u, hu⟩ := ϕ.exists_stage_apply
      refine ⟨γ, (r • (1 : ℂ)) • u, fun g ↦ ?_⟩
      rw [stageToFun_smul, hu g, smul_mul_assoc, one_mul]⟩

@[simp] theorem smul_apply {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ]
    (r : R) (ϕ : ModulatedExpDecaySchwartz M I) (g : G) :
    (r • ϕ) g = r • ϕ g := by rfl

/-- Integer scalar multiplication on `ModulatedExpDecaySchwartz M I`. -/
instance instSMulInt : SMul ℤ (ModulatedExpDecaySchwartz M I) where
  smul n ϕ :=
    ⟨fun g ↦ n • ϕ g, by
      obtain ⟨γ, u, hu⟩ := ϕ.exists_stage_apply
      refine ⟨γ, (n : ℂ) • u, fun g ↦ ?_⟩
      rw [stageToFun_smul, hu g, zsmul_eq_mul]⟩

/-- `AddCommGroup` structure on `ModulatedExpDecaySchwartz M I`. -/
instance instAddCommGroup : AddCommGroup (ModulatedExpDecaySchwartz M I) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Module structure on `ModulatedExpDecaySchwartz M I`. -/
instance instModule {R : Type*} [Semiring R] [Module R ℂ] [IsScalarTower R ℂ ℂ] :
    Module R (ModulatedExpDecaySchwartz M I) :=
  DFunLike.coe_injective.module R
    { toFun := fun ϕ ↦ (ϕ : G → ℂ), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

/-- Scalar tower compatibility on `ModulatedExpDecaySchwartz M I`. -/
instance instIsScalarTower {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂] [SMul R₁ R₂]
    [Module R₁ ℂ] [Module R₂ ℂ] [IsScalarTower R₁ ℂ ℂ] [IsScalarTower R₂ ℂ ℂ]
    [IsScalarTower R₁ R₂ ℂ] :
    IsScalarTower R₁ R₂ (ModulatedExpDecaySchwartz M I) :=
  ⟨fun r₁ r₂ ϕ ↦ DFunLike.ext _ _ fun g ↦ smul_assoc r₁ r₂ (ϕ g)⟩

end Algebraic

/-! ### Stage inclusions and final locally convex topology -/

section Topology

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : ModulatedGroup G) (I : Set ℝ) [Nonempty I]

/-- Canonical `ℂ`-linear stage embedding `ModulatedStage M γ.toSubgroup I →ₗ[ℂ] S_I(G)`. -/
def ofStageLinear (γ : FGSubgroup M.ker) :
    ModulatedStage M γ.toSubgroup I →ₗ[ℂ] ModulatedExpDecaySchwartz M I where
  toFun u := ⟨stageToFun M γ.toSubgroup I u, ⟨γ, u, fun _ ↦ rfl⟩⟩
  map_add' u v := DFunLike.ext _ _ fun g ↦ stageToFun_add M γ.toSubgroup I u v g
  map_smul' c u := DFunLike.ext _ _ fun g ↦ stageToFun_smul M γ.toSubgroup I c u g

@[simp] theorem ofStageLinear_apply (γ : FGSubgroup M.ker)
    (u : ModulatedStage M γ.toSubgroup I) (g : G) :
    ofStageLinear M I γ u g = stageToFun M γ.toSubgroup I u g := by rfl

theorem ofStageLinear_stageMonoCLM {γ₁ γ₂ : FGSubgroup M.ker}
    (h : γ₁.toSubgroup ≤ γ₂.toSubgroup) (u : ModulatedStage M γ₁.toSubgroup I) :
    ofStageLinear M I γ₂ (stageMonoCLM M I h u) = ofStageLinear M I γ₁ u :=
  DFunLike.ext _ _ fun g ↦ stageToFun_stageMonoCLM M I h u g

/-- The locally convex inductive-limit topology on `ModulatedExpDecaySchwartz M I` generated by
all Fréchet stage embeddings `ofStageLinear M I γ`. -/
@[instance_reducible]
instance instTopologicalSpace : TopologicalSpace (ModulatedExpDecaySchwartz M I) :=
  TauCeti.finalLocallyConvexTopology
    (fun γ : FGSubgroup M.ker ↦ (ofStageLinear M I γ).restrictScalars ℝ)

/-- `ModulatedExpDecaySchwartz M I` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (ModulatedExpDecaySchwartz M I) :=
  show @IsTopologicalAddGroup (ModulatedExpDecaySchwartz M I)
      (TauCeti.finalLocallyConvexTopology
        (fun γ : FGSubgroup M.ker ↦ (ofStageLinear M I γ).restrictScalars ℝ)) _ from
    inferInstance

/-- Real scalar multiplication is continuous on `ModulatedExpDecaySchwartz M I`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (ModulatedExpDecaySchwartz M I) :=
  show @ContinuousSMul ℝ (ModulatedExpDecaySchwartz M I) _ _
      (TauCeti.finalLocallyConvexTopology
        (fun γ : FGSubgroup M.ker ↦ (ofStageLinear M I γ).restrictScalars ℝ)) from
    inferInstance

/-- `ModulatedExpDecaySchwartz M I` is locally convex over `ℝ`. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (ModulatedExpDecaySchwartz M I) :=
  show @LocallyConvexSpace ℝ (ModulatedExpDecaySchwartz M I) _ _ _ _
      (TauCeti.finalLocallyConvexTopology
        (fun γ : FGSubgroup M.ker ↦ (ofStageLinear M I γ).restrictScalars ℝ)) from
    inferInstance

/-- Complex scalar multiplication is continuous on `ModulatedExpDecaySchwartz M I`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (ModulatedExpDecaySchwartz M I) :=
  TauCeti.FinalLocallyConvexTopology.continuousSMul (ofStageLinear M I)

open scoped ComplexOrder in
/-- `ModulatedExpDecaySchwartz M I` is locally convex over `ℂ`. -/
instance instLocallyConvexSpaceComplex : LocallyConvexSpace ℂ (ModulatedExpDecaySchwartz M I) :=
  TauCeti.FinalLocallyConvexTopology.locallyConvexSpace (ofStageLinear M I)

/-- `ModulatedExpDecaySchwartz M I` is polynormable over `ℂ`. -/
instance instPolynormableSpaceComplex : PolynormableSpace ℂ (ModulatedExpDecaySchwartz M I) :=
  TauCeti.FinalLocallyConvexTopology.polynormableSpace (ofStageLinear M I)

/-- Every stage embedding `ofStageCLM M I γ : ModulatedStage M γ.toSubgroup I →L[ℂ] S_I(G)` is
continuous. -/
def ofStageCLM (γ : FGSubgroup M.ker) :
    ModulatedStage M γ.toSubgroup I →L[ℂ] ModulatedExpDecaySchwartz M I where
  __ := ofStageLinear M I γ
  cont := TauCeti.FinalLocallyConvexTopology.continuous
    (fun γ' : FGSubgroup M.ker ↦ (ofStageLinear M I γ').restrictScalars ℝ) γ

@[simp] theorem ofStageCLM_apply (γ : FGSubgroup M.ker)
    (u : ModulatedStage M γ.toSubgroup I) (g : G) :
    ofStageCLM M I γ u g = stageToFun M γ.toSubgroup I u g := by rfl

theorem ofStageCLM_stageMonoCLM {γ₁ γ₂ : FGSubgroup M.ker}
    (h : γ₁.toSubgroup ≤ γ₂.toSubgroup) (u : ModulatedStage M γ₁.toSubgroup I) :
    ofStageCLM M I γ₂ (stageMonoCLM M I h u) = ofStageCLM M I γ₁ u :=
  ofStageLinear_stageMonoCLM M I h u

/-- Every stage embedding `ofStageCLM M I γ` is injective when `I` is open and convex. -/
theorem ofStageCLM_injective (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (γ : FGSubgroup M.ker) :
    Function.Injective (ofStageCLM M I γ) := fun _ _ h ↦
  injective_stageToFun M γ.toSubgroup I hI_open hI_conv <| funext fun g ↦
    congrArg (fun ϕ : ModulatedExpDecaySchwartz M I ↦ ϕ g) h

/-- Pure tensor element `h ⊗ f` inside `ModulatedExpDecaySchwartz M I`. -/
def tmulStage (γ : FGSubgroup M.ker) (h : CompactSmoothSub M.ker γ.toSubgroup)
    (f : ExpDecaySchwartz I) : ModulatedExpDecaySchwartz M I :=
  ofStageCLM M I γ (CompletedProjectiveTensor.tmul ℂ _ _ h f)

@[simp] theorem tmulStage_apply (γ : FGSubgroup M.ker) (h : CompactSmoothSub M.ker γ.toSubgroup)
    (f : ExpDecaySchwartz I) (g : G) :
    tmulStage M I γ h f g = h (M.splitEquiv g).1 * f (M.splitEquiv g).2 := by
  rw [tmulStage, ofStageCLM_apply, stageToFun_tmul]

/-- Universal continuity criterion for `ℂ`-linear maps out of `ModulatedExpDecaySchwartz M I`
into a locally convex real topological vector space. -/
theorem continuous_linearMap_iff {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] (L : ModulatedExpDecaySchwartz M I →ₗ[ℂ] E) :
    Continuous L ↔ ∀ γ : FGSubgroup M.ker, Continuous (L ∘ ofStageLinear M I γ) :=
  TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun γ : FGSubgroup M.ker ↦ (ofStageLinear M I γ).restrictScalars ℝ) L

/-- Construct a continuous `ℂ`-linear map out of `ModulatedExpDecaySchwartz M I` by verifying
continuity on every stage `ModulatedStage M γ.toSubgroup I`. -/
def liftCLM {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (L : ModulatedExpDecaySchwartz M I →ₗ[ℂ] E)
    (hL : ∀ γ : FGSubgroup M.ker, Continuous (L ∘ ofStageLinear M I γ)) :
    ModulatedExpDecaySchwartz M I →L[ℂ] E where
  __ := L
  cont := (continuous_linearMap_iff M I L).mpr hL

@[simp] theorem liftCLM_apply {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] (L : ModulatedExpDecaySchwartz M I →ₗ[ℂ] E)
    (hL : ∀ γ : FGSubgroup M.ker, Continuous (L ∘ ofStageLinear M I γ))
    (ϕ : ModulatedExpDecaySchwartz M I) :
    liftCLM M I L hL ϕ = L ϕ := by rfl

/-- Point evaluation `ϕ ↦ ϕ g` on `ModulatedExpDecaySchwartz M I` is a continuous linear
functional for every `g : G`. -/
def evalCLM (g : G) : ModulatedExpDecaySchwartz M I →L[ℂ] ℂ :=
  let L : ModulatedExpDecaySchwartz M I →ₗ[ℂ] ℂ :=
    { toFun := fun ϕ ↦ ϕ g, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  liftCLM M I L fun γ ↦ by
    have heq : (L ∘ ofStageLinear M I γ) = stageEvalCLM M γ.toSubgroup I g :=
      funext fun u ↦ stageToFun_def M γ.toSubgroup I u g
    rw [heq]
    exact (stageEvalCLM M γ.toSubgroup I g).continuous

@[simp] theorem evalCLM_apply (g : G) (ϕ : ModulatedExpDecaySchwartz M I) :
    evalCLM M I g ϕ = ϕ g := by rfl

/-- `ModulatedExpDecaySchwartz M I` is Hausdorff (`T2Space`) since point evaluations separate
points. -/
instance instT2Space : T2Space (ModulatedExpDecaySchwartz M I) := by
  refine ⟨fun ϕ ψ hne ↦ ?_⟩
  have hex : ∃ g : G, ϕ g ≠ ψ g := by
    by_contra h; push Not at h; exact hne (DFunLike.ext _ _ h)
  obtain ⟨g, hg⟩ := hex
  obtain ⟨U, V, hU, hV, hϕU, hψV, hdisj⟩ := t2_separation hg
  exact ⟨evalCLM M I g ⁻¹' U, evalCLM M I g ⁻¹' V,
    hU.preimage (evalCLM M I g).continuous, hV.preimage (evalCLM M I g).continuous,
    hϕU, hψV, hdisj.preimage _⟩

/-- Every element of `ModulatedExpDecaySchwartz M I` is a continuous function on `G`. -/
theorem continuous_toFun (ϕ : ModulatedExpDecaySchwartz M I) : Continuous ϕ := by
  obtain ⟨γ, u, hu⟩ := ϕ.exists_stage_apply
  have heq : (ϕ : G → ℂ) = stageToFun M γ.toSubgroup I u := funext hu
  rw [heq]
  exact continuous_stageToFun M γ.toSubgroup I u

/-- Universal continuity criterion for complex seminorms on `ModulatedExpDecaySchwartz M I`. -/
theorem continuous_seminorm_iff (q : Seminorm ℂ (ModulatedExpDecaySchwartz M I)) :
    Continuous q ↔ ∀ γ : FGSubgroup M.ker, Continuous (q.comp (ofStageLinear M I γ)) :=
  TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff (ofStageLinear M I) q

/-! ### Top-stage and elementary compact Lie group isomorphisms -/

/-- When `PontryaginDual M.ker` is finitely generated (for example when `M.ker` is a compact
abelian Lie group), the top stage `ModulatedStage M ⊤ I` is topologically linearly isomorphic to
`ModulatedExpDecaySchwartz M I`. -/
def topStageCLE [Group.FG (PontryaginDual M.ker)] (hI_open : IsOpen I) (hI_conv : Convex ℝ I) :
    ModulatedStage M ⊤ I ≃L[ℂ] ModulatedExpDecaySchwartz M I := by
  let γTop : FGSubgroup M.ker :=
    ⟨⊤, Group.fg_of_surjective
      (f := (Subgroup.topEquiv (G := PontryaginDual M.ker)).symm.toMonoidHom)
      (Subgroup.topEquiv (G := PontryaginDual M.ker)).symm.surjective⟩
  let fwd : ModulatedStage M ⊤ I →L[ℂ] ModulatedExpDecaySchwartz M I :=
    ofStageCLM M I γTop
  have hbij : Function.Bijective fwd := by
    refine ⟨ofStageCLM_injective M I hI_open hI_conv γTop, fun ϕ ↦ ?_⟩
    obtain ⟨γ, u, hu⟩ := ϕ.exists_stage_apply
    refine ⟨stageMonoCLM M I (le_top : γ.toSubgroup ≤ ⊤) u, DFunLike.ext _ _ fun g ↦ ?_⟩
    rw [ofStageCLM_apply, stageToFun_stageMonoCLM, ← hu g]
  let e : ModulatedStage M ⊤ I ≃ₗ[ℂ] ModulatedExpDecaySchwartz M I :=
    LinearEquiv.ofBijective fwd.toLinearMap hbij
  have hinv_stage (γ : FGSubgroup M.ker) (u : ModulatedStage M γ.toSubgroup I) :
      e.symm (ofStageLinear M I γ u) = stageMonoCLM M I (le_top : γ.toSubgroup ≤ ⊤) u := by
    apply hbij.1
    change e (e.symm (ofStageLinear M I γ u)) = fwd (stageMonoCLM M I (le_top : γ.toSubgroup ≤ ⊤) u)
    rw [e.apply_symm_apply]
    exact (ofStageCLM_stageMonoCLM M I (le_top : γ.toSubgroup ≤ ⊤) u).symm
  have _ : ContinuousSMul ℝ (ModulatedStage M ⊤ I) := IsScalarTower.continuousSMul ℂ
  have _ : IsFrechetSpace ℂ (ExpDecaySchwartz I) :=
    ExpDecaySchwartz.isFrechetSpace hI_open hI_conv (Set.nonempty_coe_sort.mp inferInstance)
  have _ : IsFrechetSpace ℂ (ModulatedStage M ⊤ I) :=
    IsFrechetSpace.completedProjectiveTensor
  have _ : LocallyConvexSpace ℝ (ModulatedStage M ⊤ I) :=
    IsFrechetSpace.locallyConvexSpace (𝕜 := ℂ)
  let invCLM : ModulatedExpDecaySchwartz M I →L[ℂ] ModulatedStage M ⊤ I :=
    liftCLM M I e.symm.toLinearMap fun γ ↦ by
      have heq : (e.symm.toLinearMap ∘ ofStageLinear M I γ) =
          stageMonoCLM M I (le_top : γ.toSubgroup ≤ ⊤) :=
        funext (hinv_stage γ)
      rw [heq]
      exact (stageMonoCLM M I (le_top : γ.toSubgroup ≤ ⊤)).continuous
  exact ContinuousLinearEquiv.equivOfInverse fwd invCLM
    (fun u ↦ e.symm_apply_apply u) (fun ϕ ↦ e.apply_symm_apply ϕ)

@[simp] theorem topStageCLE_apply [Group.FG (PontryaginDual M.ker)]
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) (u : ModulatedStage M ⊤ I) (g : G) :
    topStageCLE M I hI_open hI_conv u g = stageToFun M ⊤ I u g := by
  rfl

end Topology

/-! ### Elementary Lie group isomorphism `SmoothElementary r F ⊗̂_π S_I(ℝ>0) ≃L[ℂ] S_I(G)` -/

section Elementary

private def prodCompactKerEquiv (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] :
    K ≃ₜ* (ModulatedGroup.prodCompact K).ker where
  toFun k := ⟨(k, 1), rfl⟩
  invFun p := p.1.1
  left_inv _ := rfl
  right_inv p := Subtype.ext <| Prod.ext rfl (MonoidHom.mem_ker.mp p.2).symm
  map_mul' _ _ := Subtype.ext <| Prod.ext rfl (mul_one 1).symm
  continuous_toFun := (continuous_id.prodMk continuous_const).subtype_mk _
  continuous_invFun := continuous_fst.comp continuous_subtype_val

private def prodCompactDualEquiv (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] :
    PontryaginDual K ≃* PontryaginDual (ModulatedGroup.prodCompact K).ker where
  toFun ω :=
    { toFun := fun p ↦ ω ((prodCompactKerEquiv K).symm p)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [map_mul]
      continuous_toFun := (map_continuous ω).comp (prodCompactKerEquiv K).symm.continuous }
  invFun χ :=
    { toFun := fun k ↦ χ (prodCompactKerEquiv K k)
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp [map_mul]
      continuous_toFun := (map_continuous χ).comp (prodCompactKerEquiv K).continuous }
  left_inv ω := PontryaginDual.ext fun k ↦ rfl
  right_inv χ := PontryaginDual.ext fun p ↦ by
    change χ (prodCompactKerEquiv K ((prodCompactKerEquiv K).symm p)) = χ p
    rw [(prodCompactKerEquiv K).apply_symm_apply]
  map_mul' _ _ := PontryaginDual.ext fun _ ↦ rfl

private lemma groupFG_dual_elem (r : ℕ) (F : Type*) [CommGroup F] [Finite F]
    [TopologicalSpace F] [DiscreteTopology F] :
    Group.FG (PontryaginDual (Multiplicative (UnitAddTorus (Fin r)) × F)) :=
  Group.fg_of_surjective
    (f := (Subgroup.topEquiv (G := PontryaginDual
      (Multiplicative (UnitAddTorus (Fin r)) × F))).toMonoidHom)
    (Subgroup.topEquiv (G := PontryaginDual
      (Multiplicative (UnitAddTorus (Fin r)) × F))).surjective

private lemma groupFG_dual_prodCompact_elem (r : ℕ) (F : Type*) [CommGroup F] [Finite F]
    [TopologicalSpace F] [DiscreteTopology F] :
    Group.FG (PontryaginDual
      (ModulatedGroup.prodCompact (Multiplicative (UnitAddTorus (Fin r)) × F)).ker) := by
  have _ : Group.FG (PontryaginDual (Multiplicative (UnitAddTorus (Fin r)) × F)) :=
    groupFG_dual_elem r F
  exact Group.fg_of_surjective
    (f := (prodCompactDualEquiv (Multiplicative (UnitAddTorus (Fin r)) × F)).toMonoidHom)
    (prodCompactDualEquiv (Multiplicative (UnitAddTorus (Fin r)) × F)).surjective

private def compactSmoothTopProdCompactEquiv (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [Group.FG (PontryaginDual K)]
    [Group.FG (PontryaginDual (ModulatedGroup.prodCompact K).ker)] :
    CompactSmoothSub K ⊤ ≃L[ℂ] CompactSmoothSub (ModulatedGroup.prodCompact K).ker ⊤ :=
  let eTop : (⊤ : Subgroup (PontryaginDual K)) ≃*
      (⊤ : Subgroup (PontryaginDual (ModulatedGroup.prodCompact K).ker)) :=
    { toFun := fun γ ↦ ⟨prodCompactDualEquiv K γ.1, trivial⟩
      invFun := fun χ ↦ ⟨(prodCompactDualEquiv K).symm χ.1, trivial⟩
      left_inv := fun γ ↦ Subtype.ext ((prodCompactDualEquiv K).symm_apply_apply γ.1)
      right_inv := fun χ ↦ Subtype.ext ((prodCompactDualEquiv K).apply_symm_apply χ.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  (compactInvFourierCLE K ⊤).trans <|
    (RapidDecaySeq.congrMulEquiv eTop).trans
      (compactInvFourierCLE (ModulatedGroup.prodCompact K).ker ⊤).symm

variable (r : ℕ) (F : Type*) [CommGroup F] [Fintype F]
  [TopologicalSpace F] [DiscreteTopology F]
variable (I : Set ℝ) [Nonempty I]

/-- For an elementary compact abelian Lie group `K = 𝕋^r × F`, the classical smooth tensor product
`SmoothElementary r F ⊗̂_π ExpDecaySchwartz I` is topologically linearly isomorphic to
`ModulatedExpDecaySchwartz (ModulatedGroup.prodCompact K) I`. -/
def elementaryModulatedCLE (hI_open : IsOpen I) (hI_conv : Convex ℝ I) :
    CompletedProjectiveTensor ℂ (SmoothElementary r F) (ExpDecaySchwartz I) ≃L[ℂ]
      ModulatedExpDecaySchwartz
        (ModulatedGroup.prodCompact (Multiplicative (UnitAddTorus (Fin r)) × F)) I := by
  have _ : Group.FG (PontryaginDual (Multiplicative (UnitAddTorus (Fin r)) × F)) :=
    groupFG_dual_elem r F
  have _ : Group.FG (PontryaginDual
      (ModulatedGroup.prodCompact (Multiplicative (UnitAddTorus (Fin r)) × F)).ker) :=
    groupFG_dual_prodCompact_elem r F
  let eK := (smoothElementaryEquivCompactSmoothSub r F).trans
    (compactSmoothTopProdCompactEquiv (Multiplicative (UnitAddTorus (Fin r)) × F))
  exact (completedProjectiveTensorCongr eK
    (ContinuousLinearEquiv.refl ℂ (ExpDecaySchwartz I))).trans
    (topStageCLE (ModulatedGroup.prodCompact (Multiplicative (UnitAddTorus (Fin r)) × F)) I
      hI_open hI_conv)

theorem elementaryModulatedCLE_tmul (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (h : SmoothElementary r F) (f : ExpDecaySchwartz I)
    (z : Multiplicative (UnitAddTorus (Fin r))) (a : F) (t : ℝ≥0ˣ) :
    elementaryModulatedCLE r F I hI_open hI_conv
        (CompletedProjectiveTensor.tmul ℂ _ _ h f) ((z, a), t) =
      h (z.toAdd, a) * f t := by
  let K := Multiplicative (UnitAddTorus (Fin r)) × F
  let M := ModulatedGroup.prodCompact K
  have _ : Group.FG (PontryaginDual K) := groupFG_dual_elem r F
  have _ : Group.FG (PontryaginDual M.ker) := groupFG_dual_prodCompact_elem r F
  have hsplit : M.splitEquiv ((z, a), t) = (prodCompactKerEquiv K (z, a), t) := by
    apply Prod.ext
    · apply Subtype.ext
      rw [M.coe_splitEquiv_fst]
      change ((z, a), t) * (1, t)⁻¹ = ((z, a), 1)
      simp
    · rw [M.splitEquiv_snd]
      rfl
  have heK_val :
      compactSmoothTopProdCompactEquiv K (smoothElementaryEquivCompactSmoothSub r F h)
          (prodCompactKerEquiv K (z, a)) = h (z.toAdd, a) := by
    let eTop : (⊤ : Subgroup (PontryaginDual K)) ≃*
        (⊤ : Subgroup (PontryaginDual M.ker)) :=
      { toFun := fun γ ↦ ⟨prodCompactDualEquiv K γ.1, trivial⟩
        invFun := fun χ ↦ ⟨(prodCompactDualEquiv K).symm χ.1, trivial⟩
        left_inv := fun γ ↦ Subtype.ext ((prodCompactDualEquiv K).symm_apply_apply γ.1)
        right_inv := fun χ ↦ Subtype.ext ((prodCompactDualEquiv K).apply_symm_apply χ.1)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
    change fourierSynth M.ker ⊤
      (RapidDecaySeq.congrMulEquiv eTop
        (compactInvFourierCLE K ⊤ (smoothElementaryEquivCompactSmoothSub r F h)))
      (prodCompactKerEquiv K (z, a)) = h (z.toAdd, a)
    rw [fourierSynth_def, ← Equiv.tsum_eq eTop.toEquiv]
    have hterm (γ : (⊤ : Subgroup (PontryaginDual K))) :
        RapidDecaySeq.congrMulEquiv eTop
            (compactInvFourierCLE K ⊤ (smoothElementaryEquivCompactSmoothSub r F h))
            (eTop.toEquiv γ) *
          star (((eTop.toEquiv γ).1 (prodCompactKerEquiv K (z, a)) : Circle) : ℂ) =
        compactInvFourierCLE K ⊤ (smoothElementaryEquivCompactSmoothSub r F h) γ *
          star ((γ.1 (z, a) : Circle) : ℂ) := by
      change RapidDecaySeq.congrMulEquiv eTop _ (eTop γ) *
        star (((prodCompactDualEquiv K γ.1) (prodCompactKerEquiv K (z, a)) : Circle) : ℂ) = _
      rw [RapidDecaySeq.congrMulEquiv_apply, MulEquiv.symm_apply_apply]
      rfl
    rw [tsum_congr hterm, ← fourierSynth_def]
    have hcoeff : fourierSynth K ⊤
        (compactInvFourierCLE K ⊤ (smoothElementaryEquivCompactSmoothSub r F h)) (z, a) =
        smoothElementaryEquivCompactSmoothSub r F h (z, a) :=
      CompactSmoothSub.fourierSynth_coeff (smoothElementaryEquivCompactSmoothSub r F h) (z, a)
    rw [hcoeff, smoothElementaryEquivCompactSmoothSub_apply]
  change topStageCLE M I hI_open hI_conv
    (completedProjectiveTensorCongr
      ((smoothElementaryEquivCompactSmoothSub r F).trans (compactSmoothTopProdCompactEquiv K))
      (ContinuousLinearEquiv.refl ℂ (ExpDecaySchwartz I))
      (CompletedProjectiveTensor.tmul ℂ _ _ h f)) ((z, a), t) = _
  rw [completedProjectiveTensorCongr_tmul, topStageCLE_apply, stageToFun_tmul, hsplit]
  exact congrArg (· * f t) heK_val

end Elementary

/-! ### Jointly continuous left-translation action of `G` on `ModulatedExpDecaySchwartz M I` -/

section LeftTranslate

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : ModulatedGroup G) (I : Set ℝ) [Nonempty I]

private def leftTranslateLinear (g : G) :
    ModulatedExpDecaySchwartz M I →ₗ[ℂ] ModulatedExpDecaySchwartz M I where
  toFun ϕ :=
    ⟨leftTranslate g ϕ, by
      obtain ⟨γ, u, hu⟩ := ϕ.exists_stage_apply
      refine ⟨γ, stageLeftTranslateCLM M γ.toSubgroup I g u, fun x ↦ ?_⟩
      rw [stageToFun_stageLeftTranslateCLM, leftTranslate_apply, leftTranslate_apply, hu (g⁻¹ * x)]⟩
  map_add' _ _ := DFunLike.ext _ _ fun _ ↦ rfl
  map_smul' _ _ := DFunLike.ext _ _ fun _ ↦ rfl

/-- Left-translation operator `(leftTranslateCLM M I g ϕ) x = ϕ (g⁻¹ * x)` on
`ModulatedExpDecaySchwartz M I`. -/
def leftTranslateCLM (g : G) :
    ModulatedExpDecaySchwartz M I →L[ℂ] ModulatedExpDecaySchwartz M I :=
  liftCLM M I (leftTranslateLinear M I g) fun γ ↦ by
    have heq : (leftTranslateLinear M I g ∘ ofStageLinear M I γ) =
        (ofStageCLM M I γ).comp (stageLeftTranslateCLM M γ.toSubgroup I g) := by
      funext u
      exact DFunLike.ext _ _ fun x ↦ by
        change stageToFun M γ.toSubgroup I u (g⁻¹ * x) =
          stageToFun M γ.toSubgroup I (stageLeftTranslateCLM M γ.toSubgroup I g u) x
        rw [stageToFun_stageLeftTranslateCLM, leftTranslate_apply]
    rw [heq]
    exact ((ofStageCLM M I γ).comp (stageLeftTranslateCLM M γ.toSubgroup I g)).continuous

@[simp] theorem leftTranslateCLM_apply (g : G) (ϕ : ModulatedExpDecaySchwartz M I) (x : G) :
    leftTranslateCLM M I g ϕ x = leftTranslate g ϕ x := by rfl

theorem leftTranslateCLM_ofStageCLM (g : G) (γ : FGSubgroup M.ker)
    (u : ModulatedStage M γ.toSubgroup I) :
    leftTranslateCLM M I g (ofStageCLM M I γ u) =
      ofStageCLM M I γ (stageLeftTranslateCLM M γ.toSubgroup I g u) :=
  DFunLike.ext _ _ fun x ↦ by
    rw [leftTranslateCLM_apply, leftTranslate_apply, ofStageCLM_apply, ofStageCLM_apply,
      stageToFun_stageLeftTranslateCLM, leftTranslate_apply]

theorem leftTranslateCLM_one :
    leftTranslateCLM M I 1 = ContinuousLinearMap.id ℂ (ModulatedExpDecaySchwartz M I) :=
  ContinuousLinearMap.ext fun ϕ ↦ DFunLike.ext _ _ fun x ↦ by
    simp

theorem leftTranslateCLM_mul (g₁ g₂ : G) :
    leftTranslateCLM M I (g₁ * g₂) =
      (leftTranslateCLM M I g₁).comp (leftTranslateCLM M I g₂) :=
  ContinuousLinearMap.ext fun ϕ ↦ DFunLike.ext _ _ fun x ↦ by
    simp [mul_inv_rev, mul_assoc]

/-- Left translation by `g : G` on `ModulatedExpDecaySchwartz M I` as a continuous linear
equivalence. -/
def leftTranslateCLE (g : G) :
    ModulatedExpDecaySchwartz M I ≃L[ℂ] ModulatedExpDecaySchwartz M I :=
  ContinuousLinearEquiv.equivOfInverse
    (leftTranslateCLM M I g) (leftTranslateCLM M I g⁻¹)
    (fun ϕ ↦ by
      rw [← ContinuousLinearMap.comp_apply, ← leftTranslateCLM_mul, inv_mul_cancel,
        leftTranslateCLM_one]; rfl)
    (fun ϕ ↦ by
      rw [← ContinuousLinearMap.comp_apply, ← leftTranslateCLM_mul, mul_inv_cancel,
        leftTranslateCLM_one]; rfl)

@[simp] theorem leftTranslateCLE_apply (g : G) (ϕ : ModulatedExpDecaySchwartz M I) :
    leftTranslateCLE M I g ϕ = leftTranslateCLM M I g ϕ := by rfl

@[simp] theorem leftTranslateCLE_symm_apply (g : G) (ϕ : ModulatedExpDecaySchwartz M I) :
    (leftTranslateCLE M I g).symm ϕ = leftTranslateCLM M I g⁻¹ ϕ := by rfl

private lemma exists_bound_translate_seminorm
    (q : Seminorm ℂ (ModulatedExpDecaySchwartz M I)) (hq : Continuous q) {R : ℝ} (hR : 0 ≤ R)
    (ϕ : ModulatedExpDecaySchwartz M I) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ g : G, |Real.log (M.realNorm g)| ≤ R → q (leftTranslateCLM M I g ϕ) ≤ C := by
  obtain ⟨γ, u, hu⟩ := ϕ.exists_stage
  have hϕ : ϕ = ofStageCLM M I γ u := DFunLike.ext _ _ hu
  have hqγ : Continuous (q.comp (ofStageLinear M I γ)) :=
    (continuous_seminorm_iff M I q).mp hq γ
  obtain ⟨q', -, hbound⟩ :=
    stageLeftTranslateCLM_seminorm_uniform_bound M γ.toSubgroup I
      (q.comp (ofStageLinear M I γ)) hqγ hR
  refine ⟨q' u, apply_nonneg _ _, fun g hg ↦ ?_⟩
  rw [hϕ, leftTranslateCLM_ofStageCLM]
  exact hbound g hg u

private def translateSupSeminorm
    (q : Seminorm ℂ (ModulatedExpDecaySchwartz M I)) (hq : Continuous q) {R : ℝ} (hR : 0 ≤ R) :
    Seminorm ℂ (ModulatedExpDecaySchwartz M I) where
  toFun ϕ := sInf {C : ℝ | 0 ≤ C ∧
    ∀ g : G, |Real.log (M.realNorm g)| ≤ R → q (leftTranslateCLM M I g ϕ) ≤ C}
  map_zero' := le_antisymm
    (csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨le_rfl, fun _ _ ↦ by simp⟩)
    (le_csInf ⟨0, le_rfl, fun _ _ ↦ by simp⟩ fun _ hx ↦ hx.1)
  add_le' ϕ₁ ϕ₂ := by
    obtain ⟨C₁, hC₁, hϕ₁⟩ := exists_bound_translate_seminorm M I q hq hR ϕ₁
    obtain ⟨C₂, hC₂, hϕ₂⟩ := exists_bound_translate_seminorm M I q hq hR ϕ₂
    have hbd (ψ : ModulatedExpDecaySchwartz M I) :
        BddBelow {C : ℝ | 0 ≤ C ∧
          ∀ g : G, |Real.log (M.realNorm g)| ≤ R → q (leftTranslateCLM M I g ψ) ≤ C} :=
      ⟨0, fun _ hx ↦ hx.1⟩
    have hne₁ : {C : ℝ | 0 ≤ C ∧
        ∀ g : G, |Real.log (M.realNorm g)| ≤ R → q (leftTranslateCLM M I g ϕ₁) ≤ C}.Nonempty :=
      ⟨C₁, hC₁, hϕ₁⟩
    have hne₂ : {C : ℝ | 0 ≤ C ∧
        ∀ g : G, |Real.log (M.realNorm g)| ≤ R → q (leftTranslateCLM M I g ϕ₂) ≤ C}.Nonempty :=
      ⟨C₂, hC₂, hϕ₂⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨M₁, ⟨hM₁0, hM₁⟩, hlt₁⟩ :=
      exists_lt_of_csInf_lt hne₁ (lt_add_of_pos_right _ (half_pos hε))
    obtain ⟨M₂, ⟨hM₂0, hM₂⟩, hlt₂⟩ :=
      exists_lt_of_csInf_lt hne₂ (lt_add_of_pos_right _ (half_pos hε))
    have hle : sInf {C : ℝ | 0 ≤ C ∧
        ∀ g : G, |Real.log (M.realNorm g)| ≤ R → q (leftTranslateCLM M I g (ϕ₁ + ϕ₂)) ≤ C} ≤
        M₁ + M₂ :=
      csInf_le (hbd (ϕ₁ + ϕ₂)) ⟨add_nonneg hM₁0 hM₂0, fun g hg ↦ by
        rw [map_add]
        exact (map_add_le_add q _ _).trans (add_le_add (hM₁ g hg) (hM₂ g hg))⟩
    linarith
  neg' ϕ := by
    congr 1; ext C; simp only [Set.mem_ofPred_eq, map_neg, map_neg_eq_map]
  smul' c ϕ := by
    obtain ⟨C₀, hC₀, hϕ₀⟩ := exists_bound_translate_seminorm M I q hq hR ϕ
    have hne : {C : ℝ | 0 ≤ C ∧
        ∀ g : G, |Real.log (M.realNorm g)| ≤ R → q (leftTranslateCLM M I g ϕ) ≤ C}.Nonempty :=
      ⟨C₀, hC₀, hϕ₀⟩
    by_cases hc : c = 0
    · subst hc
      simp only [zero_smul, norm_zero, zero_mul]
      exact le_antisymm
        (csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨le_rfl, fun _ _ ↦ by simp⟩)
        (le_csInf ⟨0, le_rfl, fun _ _ ↦ by simp⟩ fun _ hx ↦ hx.1)
    · have hcp : 0 < ‖c‖ := norm_pos_iff.mpr hc
      refine le_antisymm ?_ ?_
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨M₀, ⟨hM₀0, hM₀⟩, hlt⟩ :=
          exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ (div_pos hε hcp))
        have hle : sInf {C : ℝ | 0 ≤ C ∧
            ∀ g : G, |Real.log (M.realNorm g)| ≤ R → q (leftTranslateCLM M I g (c • ϕ)) ≤ C} ≤
            ‖c‖ * M₀ :=
          csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨mul_nonneg hcp.le hM₀0, fun g hg ↦ by
            rw [map_smul, map_smul_eq_mul]
            exact mul_le_mul_of_nonneg_left (hM₀ g hg) hcp.le⟩
        have hmul : ‖c‖ * M₀ < ‖c‖ *
            (sInf {C : ℝ | 0 ≤ C ∧
              ∀ g : G, |Real.log (M.realNorm g)| ≤ R → q (leftTranslateCLM M I g ϕ) ≤ C} +
                ε / ‖c‖) :=
          mul_lt_mul_of_pos_left hlt hcp
        rw [mul_add, mul_div_cancel₀ _ hcp.ne'] at hmul
        linarith
      · refine le_csInf ⟨‖c‖ * C₀, mul_nonneg hcp.le hC₀, fun g hg ↦ by
          rw [map_smul, map_smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hϕ₀ g hg) hcp.le⟩ ?_
        rintro M₀ ⟨hM₀0, hM₀⟩
        have hle : sInf {C : ℝ | 0 ≤ C ∧
            ∀ g : G, |Real.log (M.realNorm g)| ≤ R → q (leftTranslateCLM M I g ϕ) ≤ C} ≤
            M₀ / ‖c‖ :=
          csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨div_nonneg hM₀0 hcp.le, fun g hg ↦ by
            rw [le_div_iff₀' hcp]
            simpa only [map_smul, map_smul_eq_mul] using hM₀ g hg⟩
        have := mul_le_mul_of_nonneg_left hle hcp.le
        rwa [mul_div_cancel₀ _ hcp.ne'] at this

private lemma le_translateSupSeminorm
    (q : Seminorm ℂ (ModulatedExpDecaySchwartz M I)) (hq : Continuous q) {R : ℝ} (hR : 0 ≤ R)
    (ϕ : ModulatedExpDecaySchwartz M I) {g : G} (hg : |Real.log (M.realNorm g)| ≤ R) :
    q (leftTranslateCLM M I g ϕ) ≤ translateSupSeminorm M I q hq hR ϕ := by
  obtain ⟨C₀, hC₀, hϕ₀⟩ := exists_bound_translate_seminorm M I q hq hR ϕ
  exact le_csInf ⟨C₀, hC₀, hϕ₀⟩ fun _ hx ↦ hx.2 g hg

private lemma continuous_seminorm_of_le {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] {p q : Seminorm ℂ E}
    (hq : Continuous q) (hle : ∀ x, p x ≤ q x) : Continuous p := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hq0 : ContinuousAt (fun x : E ↦ q (x - x₀)) x₀ :=
    (hq.comp (continuous_id.sub continuous_const)).continuousAt
  have hmem : ∀ᶠ x : E in 𝓝 x₀, q (x - x₀) < ε := by
    have h0 := hq0.tendsto
    rw [sub_self, map_zero] at h0
    exact h0.eventually (Iio_mem_nhds hε)
  filter_upwards [hmem] with x hx
  rw [Real.dist_eq]
  exact (abs_sub_map_le_sub p x x₀).trans_lt ((hle (x - x₀)).trans_lt hx)

/-- **Uniform equicontinuity on norm-bounded subsets**: for every continuous seminorm `q` on
`ModulatedExpDecaySchwartz M I` and `R ≥ 0`, there is a continuous seminorm `q'` on
`ModulatedExpDecaySchwartz M I` dominating `q ∘ leftTranslateCLM g` uniformly for
`|log (M.realNorm g)| ≤ R`. -/
theorem leftTranslateCLM_seminorm_uniform_bound
    (q : Seminorm ℂ (ModulatedExpDecaySchwartz M I)) (hq : Continuous q) {R : ℝ} (hR : 0 ≤ R) :
    ∃ q' : Seminorm ℂ (ModulatedExpDecaySchwartz M I), Continuous q' ∧
      ∀ g : G, |Real.log (M.realNorm g)| ≤ R →
        ∀ ϕ : ModulatedExpDecaySchwartz M I, q (leftTranslateCLM M I g ϕ) ≤ q' ϕ := by
  refine ⟨translateSupSeminorm M I q hq hR, ?_, fun g hg ϕ ↦
    le_translateSupSeminorm M I q hq hR ϕ hg⟩
  rw [continuous_seminorm_iff]
  intro γ
  have hqγ : Continuous (q.comp (ofStageLinear M I γ)) :=
    (continuous_seminorm_iff M I q).mp hq γ
  obtain ⟨q', hq'_cont, hbound⟩ :=
    stageLeftTranslateCLM_seminorm_uniform_bound M γ.toSubgroup I
      (q.comp (ofStageLinear M I γ)) hqγ hR
  refine continuous_seminorm_of_le hq'_cont fun u ↦ ?_
  refine csInf_le ⟨0, fun _ hx ↦ hx.1⟩ ⟨apply_nonneg _ _, fun g hg ↦ ?_⟩
  change q (leftTranslateCLM M I g (ofStageCLM M I γ u)) ≤ q' u
  rw [leftTranslateCLM_ofStageCLM]
  exact hbound g hg u

/-- **Joint continuity of the $G$-action on $\mathcal{S}_I(G)$**: the left-translation action
`G × ModulatedExpDecaySchwartz M I → ModulatedExpDecaySchwartz M I` is jointly continuous. -/
theorem continuous_leftTranslate :
    Continuous (fun p : G × ModulatedExpDecaySchwartz M I ↦ leftTranslateCLM M I p.1 p.2) := by
  have hws : WithSeminorms
      (fun p : {q : Seminorm ℂ (ModulatedExpDecaySchwartz M I) // Continuous q} ↦ p.1) :=
    PolynormableSpace.withSeminorms ℂ (ModulatedExpDecaySchwartz M I)
  refine continuous_iff_continuousAt.mpr fun ⟨g₀, ϕ₀⟩ ↦
    (hws.tendsto_nhds
      (fun p : G × ModulatedExpDecaySchwartz M I ↦ leftTranslateCLM M I p.1 p.2)
      (leftTranslateCLM M I g₀ ϕ₀)).mpr fun q ε hε ↦ ?_
  set R : ℝ := |Real.log (M.realNorm g₀)| + 1
  have hR : 0 ≤ R := by positivity
  obtain ⟨q', hq'_cont, hq'_bound⟩ := leftTranslateCLM_seminorm_uniform_bound M I q.1 q.2 hR
  have hlog_cont : Continuous (fun g : G ↦ Real.log (M.realNorm g)) :=
    Real.continuousOn_log.comp_continuous M.continuous_realNorm M.realNorm_ne_zero
  have hnear_g : ∀ᶠ g : G in 𝓝 g₀, |Real.log (M.realNorm g)| ≤ R := by
    have hlt : ∀ᶠ g : G in 𝓝 g₀, |Real.log (M.realNorm g) - Real.log (M.realNorm g₀)| < 1 :=
      Metric.tendsto_nhds.mp (hlog_cont.tendsto g₀) 1 zero_lt_one
    filter_upwards [hlt] with g hg
    linarith [abs_sub_abs_le_abs_sub (Real.log (M.realNorm g)) (Real.log (M.realNorm g₀))]
  obtain ⟨γ₀, u₀, hu₀⟩ := ϕ₀.exists_stage_apply
  have hϕ₀ : ϕ₀ = ofStageCLM M I γ₀ u₀ := DFunLike.ext _ _ hu₀
  have horbit_cont : Continuous (fun g : G ↦ leftTranslateCLM M I g ϕ₀) := by
    have heq : (fun g : G ↦ leftTranslateCLM M I g ϕ₀) =
        fun g : G ↦ ofStageCLM M I γ₀ (stageLeftTranslateCLM M γ₀.toSubgroup I g u₀) :=
      funext fun g ↦ by rw [hϕ₀, leftTranslateCLM_ofStageCLM]
    rw [heq]
    have hpair : Continuous (fun g : G ↦ (g, u₀)) := continuous_id.prodMk continuous_const
    have htr : Continuous (fun g : G ↦ stageLeftTranslateCLM M γ₀.toSubgroup I g u₀) := by
      have hcomp := (continuous_stageLeftTranslate M γ₀.toSubgroup I).comp hpair
      simpa only [Function.comp_def] using hcomp
    have hcomp := (ofStageCLM M I γ₀).continuous.comp htr
    simpa only [Function.comp_def] using hcomp
  have horbit : ∀ᶠ g : G in 𝓝 g₀,
      q.1 (leftTranslateCLM M I g ϕ₀ - leftTranslateCLM M I g₀ ϕ₀) < ε / 2 := by
    have hsub : Continuous (fun g : G ↦ leftTranslateCLM M I g ϕ₀ - leftTranslateCLM M I g₀ ϕ₀) :=
      horbit_cont.sub continuous_const
    have h0 := (q.2.comp hsub).tendsto g₀
    rw [Function.comp_apply, sub_self, map_zero] at h0
    exact h0.eventually (Iio_mem_nhds (half_pos hε))
  have hϕ_near : ∀ᶠ ϕ : ModulatedExpDecaySchwartz M I in 𝓝 ϕ₀, q' (ϕ - ϕ₀) < ε / 2 := by
    have hsub : Continuous (fun ϕ : ModulatedExpDecaySchwartz M I ↦ ϕ - ϕ₀) :=
      continuous_id.sub continuous_const
    have h0 := (hq'_cont.comp hsub).tendsto ϕ₀
    rw [Function.comp_apply, sub_self, map_zero] at h0
    exact h0.eventually (Iio_mem_nhds (half_pos hε))
  rw [nhds_prod_eq]
  filter_upwards [(hnear_g.and horbit).prod_mk hϕ_near] with ⟨g, ϕ⟩ ⟨⟨hgR, hgo⟩, hϕ⟩
  have hdecomp : leftTranslateCLM M I g ϕ - leftTranslateCLM M I g₀ ϕ₀ =
      leftTranslateCLM M I g (ϕ - ϕ₀) +
        (leftTranslateCLM M I g ϕ₀ - leftTranslateCLM M I g₀ ϕ₀) := by
    rw [map_sub]; abel
  have h1 : q.1 (leftTranslateCLM M I g (ϕ - ϕ₀)) < ε / 2 := (hq'_bound g hgR (ϕ - ϕ₀)).trans_lt hϕ
  rw [hdecomp]
  exact (map_add_le_add q.1 _ _).trans_lt (by linarith)

end LeftTranslate

/-! ### Continuous $\omega$-isotypic projectors $\Phi_{G,\omega}^I$ on $\mathcal{S}_I(G)$ -/

section IsotypicProj

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : ModulatedGroup G) (I : Set ℝ) [Nonempty I]

private lemma stageIsotypicProjCLM_congr {γ₁ γ₂ : FGSubgroup M.ker}
    {u₁ : ModulatedStage M γ₁.toSubgroup I} {u₂ : ModulatedStage M γ₂.toSubgroup I}
    (heq : ∀ x : G, stageToFun M γ₁.toSubgroup I u₁ x = stageToFun M γ₂.toSubgroup I u₂ x)
    (ω : PontryaginDual M.ker) :
    ofStageCLM M I γ₁ (stageIsotypicProjCLM M γ₁.toSubgroup I ω u₁) =
      ofStageCLM M I γ₂ (stageIsotypicProjCLM M γ₂.toSubgroup I ω u₂) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  refine DFunLike.ext _ _ fun x ↦ ?_
  rw [ofStageCLM_apply, ofStageCLM_apply, stageToFun_stageIsotypicProjCLM,
    stageToFun_stageIsotypicProjCLM, funext heq]

private def isotypicProjLinear (ω : PontryaginDual M.ker) :
    ModulatedExpDecaySchwartz M I →ₗ[ℂ] ModulatedExpDecaySchwartz M I where
  toFun ϕ :=
    let γ := ϕ.exists_stage_apply.choose
    let u := ϕ.exists_stage_apply.choose_spec.choose
    ofStageCLM M I γ (stageIsotypicProjCLM M γ.toSubgroup I ω u)
  map_add' ϕ₁ ϕ₂ := by
    obtain ⟨γ₁, u₁, hu₁⟩ := ϕ₁.exists_stage_apply
    obtain ⟨γ₂, u₂, hu₂⟩ := ϕ₂.exists_stage_apply
    let γ := γ₁.sup γ₂
    let u₁' := stageMonoCLM M I (FGSubgroup.le_sup_left γ₁ γ₂) u₁
    let u₂' := stageMonoCLM M I (FGSubgroup.le_sup_right γ₁ γ₂) u₂
    have hsum : ∀ x : G, (ϕ₁ + ϕ₂) x = stageToFun M γ.toSubgroup I (u₁' + u₂') x := fun x ↦ by
      rw [add_apply, stageToFun_add, stageToFun_stageMonoCLM, stageToFun_stageMonoCLM, hu₁ x, hu₂ x]
    have hL := stageIsotypicProjCLM_congr M I
      (fun x ↦ ((ϕ₁ + ϕ₂).exists_stage_apply.choose_spec.choose_spec x).symm.trans (hsum x)) ω
    have h1 := stageIsotypicProjCLM_congr M I
      (fun x ↦ (ϕ₁.exists_stage_apply.choose_spec.choose_spec x).symm.trans (hu₁ x)) ω
    have h2 := stageIsotypicProjCLM_congr M I
      (fun x ↦ (ϕ₂.exists_stage_apply.choose_spec.choose_spec x).symm.trans (hu₂ x)) ω
    change _ = _ + _
    rw [hL, h1, h2, map_add, map_add]
    congr 1
    · rw [stageIsotypicProjCLM_stageMonoCLM, ofStageCLM_stageMonoCLM]
    · rw [stageIsotypicProjCLM_stageMonoCLM, ofStageCLM_stageMonoCLM]
  map_smul' c ϕ := by
    obtain ⟨γ, u, hu⟩ := ϕ.exists_stage_apply
    have hsc : ∀ x : G, (c • ϕ) x = stageToFun M γ.toSubgroup I (c • u) x := fun x ↦ by
      rw [smul_apply, stageToFun_smul, hu x, smul_eq_mul]
    have hL := stageIsotypicProjCLM_congr M I
      (fun x ↦ ((c • ϕ).exists_stage_apply.choose_spec.choose_spec x).symm.trans (hsc x)) ω
    have hR := stageIsotypicProjCLM_congr M I
      (fun x ↦ (ϕ.exists_stage_apply.choose_spec.choose_spec x).symm.trans (hu x)) ω
    change _ = c • _
    rw [hL, hR, map_smul, map_smul]

/-- The unique continuous **$\omega$-isotypic projector** $\Phi_{G,\omega}^I$ on
`ModulatedExpDecaySchwartz M I`. -/
def isotypicProjCLM (ω : PontryaginDual M.ker) :
    ModulatedExpDecaySchwartz M I →L[ℂ] ModulatedExpDecaySchwartz M I :=
  liftCLM M I (isotypicProjLinear M I ω) fun γ ↦ by
    have heq : (isotypicProjLinear M I ω ∘ ofStageLinear M I γ) =
        (ofStageCLM M I γ).comp (stageIsotypicProjCLM M γ.toSubgroup I ω) := by
      funext u
      exact stageIsotypicProjCLM_congr M I
        (fun x ↦ ((ofStageLinear M I γ u).exists_stage_apply.choose_spec.choose_spec x).symm) ω
    rw [heq]
    exact ((ofStageCLM M I γ).comp (stageIsotypicProjCLM M γ.toSubgroup I ω)).continuous

theorem isotypicProjCLM_ofStageCLM (ω : PontryaginDual M.ker) (γ : FGSubgroup M.ker)
    (u : ModulatedStage M γ.toSubgroup I) :
    isotypicProjCLM M I ω (ofStageCLM M I γ u) =
      ofStageCLM M I γ (stageIsotypicProjCLM M γ.toSubgroup I ω u) := by
  change isotypicProjLinear M I ω (ofStageLinear M I γ u) = _
  exact stageIsotypicProjCLM_congr M I
    (fun x ↦ ((ofStageLinear M I γ u).exists_stage_apply.choose_spec.choose_spec x).symm) ω

/-- Pointwise agreement of `isotypicProjCLM M I ω` with the Haar-averaging operator
`M.isotypicProj ω` on `G`. -/
theorem isotypicProjCLM_apply_eq_isotypicProj [MeasurableSpace G] [BorelSpace G]
    (ω : PontryaginDual M.ker) (ϕ : ModulatedExpDecaySchwartz M I) (x : G) :
    isotypicProjCLM M I ω ϕ x = M.isotypicProj ω ϕ x := by
  obtain ⟨γ, u, hu⟩ := ϕ.exists_stage_apply
  have hϕ : ϕ = ofStageCLM M I γ u := DFunLike.ext _ _ hu
  rw [hϕ, isotypicProjCLM_ofStageCLM, ofStageCLM_apply, stageToFun_stageIsotypicProjCLM]
  rfl

/-- Uniqueness of the $\omega$-isotypic projector on `ModulatedExpDecaySchwartz M I`: any map
agreeing pointwise with `M.isotypicProj ω` coincides with `isotypicProjCLM M I ω`. -/
theorem isotypicProjCLM_unique [MeasurableSpace G] [BorelSpace G]
    (ω : PontryaginDual M.ker)
    {P : ModulatedExpDecaySchwartz M I → ModulatedExpDecaySchwartz M I}
    (hP : ∀ ϕ x, P ϕ x = M.isotypicProj ω ϕ x) :
    P = isotypicProjCLM M I ω :=
  funext fun ϕ ↦ DFunLike.ext _ _ fun x ↦
    (hP ϕ x).trans (isotypicProjCLM_apply_eq_isotypicProj M I ω ϕ x).symm

/-- `isotypicProjCLM M I ω` is idempotent. -/
theorem isotypicProjCLM_idem (ω : PontryaginDual M.ker) (ϕ : ModulatedExpDecaySchwartz M I) :
    isotypicProjCLM M I ω (isotypicProjCLM M I ω ϕ) = isotypicProjCLM M I ω ϕ := by
  obtain ⟨γ, u, hu⟩ := ϕ.exists_stage_apply
  have hϕ : ϕ = ofStageCLM M I γ u := DFunLike.ext _ _ hu
  rw [hϕ, isotypicProjCLM_ofStageCLM, isotypicProjCLM_ofStageCLM, stageIsotypicProjCLM_idem]

/-- `isotypicProjCLM M I ω₁` and `isotypicProjCLM M I ω₂` are orthogonal for `ω₁ ≠ ω₂`. -/
theorem isotypicProjCLM_comp_of_ne {ω₁ ω₂ : PontryaginDual M.ker} (hne : ω₁ ≠ ω₂)
    (ϕ : ModulatedExpDecaySchwartz M I) :
    isotypicProjCLM M I ω₁ (isotypicProjCLM M I ω₂ ϕ) = 0 := by
  obtain ⟨γ, u, hu⟩ := ϕ.exists_stage_apply
  have hϕ : ϕ = ofStageCLM M I γ u := DFunLike.ext _ _ hu
  rw [hϕ, isotypicProjCLM_ofStageCLM, isotypicProjCLM_ofStageCLM,
    stageIsotypicProjCLM_comp_of_ne M γ.toSubgroup I hne, map_zero]

/-- `isotypicProjCLM M I ω ϕ` is `ω`-isotypic under left translation by `M.ker`. -/
theorem isotypicProjCLM_leftTranslate_ker (ω : PontryaginDual M.ker) (k : M.ker)
    (ϕ : ModulatedExpDecaySchwartz M I) :
    leftTranslateCLM M I (k : G) (isotypicProjCLM M I ω ϕ) =
      (ω k : ℂ) • isotypicProjCLM M I ω ϕ := by
  obtain ⟨γ, u, hu⟩ := ϕ.exists_stage_apply
  have hϕ : ϕ = ofStageCLM M I γ u := DFunLike.ext _ _ hu
  rw [hϕ, isotypicProjCLM_ofStageCLM, leftTranslateCLM_ofStageCLM,
    stageIsotypicProjCLM_leftTranslate_ker, map_smul]

/-- `isotypicProjCLM M I ω` commutes with left translation by every `g : G`. -/
theorem isotypicProjCLM_leftTranslateCLM (ω : PontryaginDual M.ker) (g : G)
    (ϕ : ModulatedExpDecaySchwartz M I) :
    isotypicProjCLM M I ω (leftTranslateCLM M I g ϕ) =
      leftTranslateCLM M I g (isotypicProjCLM M I ω ϕ) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  refine DFunLike.ext _ _ fun x ↦ ?_
  rw [isotypicProjCLM_apply_eq_isotypicProj, leftTranslateCLM_apply, leftTranslate_apply,
    isotypicProjCLM_apply_eq_isotypicProj, M.isotypicProj_def, M.isotypicProj_def]
  congr 1; funext k
  rw [leftTranslateCLM_apply, leftTranslate_apply]
  congr 2; ac_rfl

/-- Characterization of the range of `isotypicProjCLM M I ω`: an element `ϕ` lies in its range
if and only if `ϕ` is `ω`-isotypic under left translation by `M.ker`. -/
theorem mem_range_isotypicProjCLM_iff (ω : PontryaginDual M.ker)
    (ϕ : ModulatedExpDecaySchwartz M I) :
    ϕ ∈ LinearMap.range (isotypicProjCLM M I ω).toLinearMap ↔
      ∀ k : M.ker, leftTranslateCLM M I (k : G) ϕ = (ω k : ℂ) • ϕ := by
  constructor
  · rintro ⟨ψ, rfl⟩ k
    exact isotypicProjCLM_leftTranslate_ker M I ω k ψ
  · intro hω
    refine ⟨ϕ, ?_⟩
    let _ : MeasurableSpace G := borel G
    have _ : BorelSpace G := ⟨rfl⟩
    refine DFunLike.ext _ _ fun x ↦ ?_
    change isotypicProjCLM M I ω ϕ x = ϕ x
    rw [isotypicProjCLM_apply_eq_isotypicProj, M.isotypicProj_def]
    have hpt (k : M.ker) : (ω k : ℂ) * ϕ ((k : G) * x) = ϕ x := by
      have hk := congrArg (fun ψ : ModulatedExpDecaySchwartz M I ↦ ψ x) (hω k⁻¹)
      simp only [leftTranslateCLM_apply, leftTranslate_apply, Subgroup.coe_inv, inv_inv,
        smul_apply, smul_eq_mul, map_inv] at hk
      rw [hk, ← mul_assoc]
      have h1 : (ω k : ℂ) * ((ω k)⁻¹ : Circle) = 1 := by
        rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
      rw [h1, one_mul]
    simp_rw [hpt]
    simp

/-- Commutation of `isotypicProjCLM M I ω` with multiplication by real powers `|·|_G^a`. -/
theorem isotypicProjCLM_rpow_mul [MeasurableSpace G] [BorelSpace G] (ω : PontryaginDual M.ker)
    (a : ℝ) (ϕ : ModulatedExpDecaySchwartz M I) (x : G) :
    M.isotypicProj ω (fun y ↦ ((M.realNorm y ^ a : ℝ) : ℂ) * ϕ y) x =
      ((M.realNorm x ^ a : ℝ) : ℂ) * isotypicProjCLM M I ω ϕ x := by
  rw [M.isotypicProj_rpow_mul, isotypicProjCLM_apply_eq_isotypicProj]

/-- **Open quotient property**: the continuous idempotent projector `isotypicProjCLM M I ω` onto
the `ω`-isotypic subspace is an open quotient mapping (`IsOpenQuotientMap`). -/
theorem isOpenQuotientMap_isotypicProjCLM_rangeRestrict (ω : PontryaginDual M.ker) :
    IsOpenQuotientMap
      (isotypicProjCLM M I ω).toLinearMap.toAddMonoidHom.rangeRestrict :=
  isOpenQuotientMap_rangeRestrict_of_idempotent
    (isotypicProjCLM M I ω).toLinearMap.toAddMonoidHom
    (isotypicProjCLM M I ω).continuous
    (isotypicProjCLM_idem M I ω)

end IsotypicProj

end ModulatedExpDecaySchwartz

end HarmonicAnalysis.SchwartzBruhat
