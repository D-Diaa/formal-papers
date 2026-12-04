/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.HolomorphicStrip
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.ModulatedStage
public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import TauCeti.Analysis.LocallyConvex.FinalTopology

/-!
# Spectral Space `SpectralExpDecaySpace M I`

This module constructs the locally convex inductive-limit spectral space
`SpectralExpDecaySpace M I` ($\mathcal{S}(\widehat{G^1}) \otimes \mathcal{AS}(\mathbb{C}_I)$)
associated to an $\mathbb{R}_{>0}$-modulated locally compact abelian group `M : ModulatedGroup G`
and an open interval `I ⊆ ℝ`.

## Main declarations

* `HarmonicAnalysis.SchwartzBruhat.SpectralStage`: the completed projective tensor stage
  `CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) (AnalyticRapidDecay I)`.
* `HarmonicAnalysis.SchwartzBruhat.spectralStageCoord`, `spectralStageMonoCLM`,
  `spectralStageCharMulCLM`, `injective_spectralStageCoord`: stage coordinate extraction,
  extension-by-zero transition maps, character-multiplication operators, and stage injectivity.
* `HarmonicAnalysis.SchwartzBruhat.SpectralExpDecaySpace`: concrete realization of
  $\mathcal{S}(\widehat{G^1}) \otimes \mathcal{AS}(\mathbb{C}_I)$ as a subspace of
  `PontryaginDual M.ker → AnalyticRapidDecay I` equipped with `TauCeti.finalLocallyConvexTopology`.
* `SpectralExpDecaySpace.ofStageCLM`, `SpectralExpDecaySpace.coordCLM`,
  `SpectralExpDecaySpace.topStageCLE`, `SpectralExpDecaySpace.charMulCLM`,
  `SpectralExpDecaySpace.charMulCLE`, `SpectralExpDecaySpace.toHolomorphicCLM`,
  `SpectralExpDecaySpace.toHolomorphicCLM_injective`,
  `SpectralExpDecaySpace.toHolomorphicCLM_charMulCLM`: stage embeddings, top-stage isomorphism,
  character-multiplication $G$-action, and the continuous injective embedding into
  `PontryaginDual M.ker → HolomorphicOnStrip I`.

## Source correspondence

Spectral target space $\mathcal{S}(\widehat{G^1}) \otimes \mathcal{AS}(\mathbb{C}_I)$ and its
continuous injective embedding into $\mathcal{H}(\Omega(G)_I)$ for the Fourier–Mellin isomorphism.
-/

public section

noncomputable section

open Complex Filter LocallyConvex Set Topology
open scoped BigOperators NNReal Real TensorProduct

namespace HarmonicAnalysis.SchwartzBruhat

/-! ### Spectral tensor stages `SpectralStage M Γ I` -/

section SpectralStage

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : ModulatedGroup G) (Γ : Subgroup (PontryaginDual M.ker)) [Group.FG Γ] (I : Set ℝ)

/-- The spectral Fréchet stage
`CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) (AnalyticRapidDecay I)`. -/
abbrev SpectralStage : Type _ :=
  CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) (AnalyticRapidDecay I)

/-- The `ω`-th strip-rapid-decay coordinate of a spectral stage element `v : SpectralStage M Γ I`,
extended by `0` outside `Γ`. -/
def spectralStageCoord [Fact (IsOpen I)] (ω : PontryaginDual M.ker) :
    SpectralStage M Γ I →L[ℂ] AnalyticRapidDecay I := by
  classical
  exact if hω : ω ∈ Γ then
    rapidDecayTensorCoord (Γ := Γ) (V := AnalyticRapidDecay I) ⟨ω, hω⟩
  else 0

theorem spectralStageCoord_mem [Fact (IsOpen I)] {ω : PontryaginDual M.ker} (hω : ω ∈ Γ)
    (v : SpectralStage M Γ I) :
    spectralStageCoord M Γ I ω v =
      rapidDecayTensorCoord (Γ := Γ) (V := AnalyticRapidDecay I) ⟨ω, hω⟩ v := by
  classical simp [spectralStageCoord, hω]

theorem spectralStageCoord_notMem [Fact (IsOpen I)] {ω : PontryaginDual M.ker} (hω : ω ∉ Γ)
    (v : SpectralStage M Γ I) :
    spectralStageCoord M Γ I ω v = 0 := by
  classical simp [spectralStageCoord, hω]

theorem spectralStageCoord_tmul_mem [Fact (IsOpen I)] {ω : PontryaginDual M.ker} (hω : ω ∈ Γ)
    (a : RapidDecaySeq Γ) (F : AnalyticRapidDecay I) :
    spectralStageCoord M Γ I ω (CompletedProjectiveTensor.tmul ℂ _ _ a F) = a ⟨ω, hω⟩ • F := by
  rw [spectralStageCoord_mem M Γ I hω, rapidDecayTensorCoord_tmul]

/-- Extension-by-zero transition map between spectral stages for `Γ₁ ≤ Γ₂`. -/
def spectralStageMonoCLM {Γ₁ Γ₂ : Subgroup (PontryaginDual M.ker)} [Group.FG Γ₁] [Group.FG Γ₂]
    (h : Γ₁ ≤ Γ₂) : SpectralStage M Γ₁ I →L[ℂ] SpectralStage M Γ₂ I :=
  CompletedProjectiveTensor.map (RapidDecaySeq.extendByZeroCLM h)
    (ContinuousLinearMap.id ℂ (AnalyticRapidDecay I))

theorem spectralStageMonoCLM_def {Γ₁ Γ₂ : Subgroup (PontryaginDual M.ker)}
    [Group.FG Γ₁] [Group.FG Γ₂] (h : Γ₁ ≤ Γ₂) :
    spectralStageMonoCLM M I h =
      CompletedProjectiveTensor.map (RapidDecaySeq.extendByZeroCLM h)
        (ContinuousLinearMap.id ℂ (AnalyticRapidDecay I)) := by rfl

theorem spectralStageCoord_mono [Fact (IsOpen I)] {Γ₁ Γ₂ : Subgroup (PontryaginDual M.ker)}
    [Group.FG Γ₁] [Group.FG Γ₂] (h : Γ₁ ≤ Γ₂) (ω : PontryaginDual M.ker)
    (v : SpectralStage M Γ₁ I) :
    spectralStageCoord M Γ₂ I ω (spectralStageMonoCLM M I h v) =
      spectralStageCoord M Γ₁ I ω v := by
  by_cases hω₁ : ω ∈ Γ₁
  · have hω₂ : ω ∈ Γ₂ := h hω₁
    rw [spectralStageCoord_mem M Γ₂ I hω₂, spectralStageCoord_mem M Γ₁ I hω₁]
    exact rapidDecayTensorCoord_map_extendByZero_mem h ⟨ω, hω₁⟩ v
  · by_cases hω₂ : ω ∈ Γ₂
    · rw [spectralStageCoord_mem M Γ₂ I hω₂, spectralStageCoord_notMem M Γ₁ I hω₁]
      exact rapidDecayTensorCoord_map_extendByZero_notMem h (γ := ⟨ω, hω₂⟩) hω₁ v
    · rw [spectralStageCoord_notMem M Γ₂ I hω₂, spectralStageCoord_notMem M Γ₁ I hω₁]

/-- Injectivity of the full spectral coordinate family `v ↦ (ω ↦ spectralStageCoord ω v)`. -/
theorem injective_spectralStageCoord [Fact (IsOpen I)] {v₁ v₂ : SpectralStage M Γ I}
    (h : ∀ ω : PontryaginDual M.ker,
      spectralStageCoord M Γ I ω v₁ = spectralStageCoord M Γ I ω v₂) : v₁ = v₂ := by
  apply injective_rapidDecayTensorTheta
  funext γ
  simpa only [rapidDecayTensorTheta_apply, spectralStageCoord_mem M Γ I γ.2] using h γ.1

/-- Character-multiplication operator on `SpectralStage M Γ I` induced by `g : G`. -/
def spectralStageCharMulCLM (g : G) : SpectralStage M Γ I →L[ℂ] SpectralStage M Γ I :=
  CompletedProjectiveTensor.map
    (RapidDecaySeq.charMulCLM (M.splitEquiv g).1)
    (AnalyticRapidDecay.charMulCLM (M.splitEquiv g).2)

theorem spectralStageCharMulCLM_def (g : G) :
    spectralStageCharMulCLM M Γ I g =
      CompletedProjectiveTensor.map
        (RapidDecaySeq.charMulCLM (M.splitEquiv g).1)
        (AnalyticRapidDecay.charMulCLM (M.splitEquiv g).2) := by rfl

theorem spectralStageCoord_charMulCLM [Fact (IsOpen I)] (g : G) (ω : PontryaginDual M.ker)
    (v : SpectralStage M Γ I) :
    spectralStageCoord M Γ I ω (spectralStageCharMulCLM M Γ I g v) =
      (ω (M.splitEquiv g).1 : ℂ) •
        AnalyticRapidDecay.charMulCLM (M.splitEquiv g).2 (spectralStageCoord M Γ I ω v) := by
  by_cases hω : ω ∈ Γ
  · rw [spectralStageCoord_mem M Γ I hω, spectralStageCoord_mem M Γ I hω]
    have hclm :
        (rapidDecayTensorCoord (Γ := Γ) (V := AnalyticRapidDecay I) ⟨ω, hω⟩).comp
          (spectralStageCharMulCLM M Γ I g) =
        ((ω (M.splitEquiv g).1 : ℂ) • AnalyticRapidDecay.charMulCLM (M.splitEquiv g).2).comp
          (rapidDecayTensorCoord (Γ := Γ) (V := AnalyticRapidDecay I) ⟨ω, hω⟩) :=
      CompletedProjectiveTensor.continuousLinearMap_ext fun a F ↦ by
        simp only [ContinuousLinearMap.comp_apply, spectralStageCharMulCLM,
          CompletedProjectiveTensor.map_tmul, rapidDecayTensorCoord_tmul,
          RapidDecaySeq.charMulCLM_apply, smul_apply, map_smul, smul_smul,
          mul_comm]
    exact DFunLike.congr_fun hclm v
  · rw [spectralStageCoord_notMem M Γ I hω, spectralStageCoord_notMem M Γ I hω, map_zero, smul_zero]

theorem spectralStageCoord_stageFourierMellinCLE [Fact (IsOpen I)] (hI_conv : Convex ℝ I)
    [Nonempty I] (ω : PontryaginDual M.ker) (u : ModulatedStage M Γ I) :
    spectralStageCoord M Γ I ω (stageFourierMellinCLE M Γ I Fact.out hI_conv u) =
      stageSpectralCoord M Γ I Fact.out hI_conv ω u := by
  by_cases hω : ω ∈ Γ
  · rw [spectralStageCoord_mem M Γ I hω, stageSpectralCoord_mem M Γ I Fact.out hI_conv hω]
  · rw [spectralStageCoord_notMem M Γ I hω, stageSpectralCoord_notMem M Γ I Fact.out hI_conv hω]

end SpectralStage

/-! ### The inductive-limit spectral space `SpectralExpDecaySpace M I` -/

/-- The **spectral space** $\mathcal{S}(\widehat{G^1}) \otimes \mathcal{AS}(\mathbb{C}_I)$ of
rapidly decreasing strip-holomorphic families on `PontryaginDual M.ker`, realized concretely as
the union of the images of the Fréchet stages `SpectralStage M γ.toSubgroup I` in
`PontryaginDual M.ker → AnalyticRapidDecay I`. -/
@[ext]
structure SpectralExpDecaySpace {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] (M : ModulatedGroup G) (I : Set ℝ) [Fact (IsOpen I)] where
  /-- The underlying spectral family `PontryaginDual M.ker → AnalyticRapidDecay I`. -/
  toFun : PontryaginDual M.ker → AnalyticRapidDecay I
  /-- Stage representation as an element of `SpectralStage M γ.toSubgroup I` for some finitely
  generated dual subgroup `γ : FGSubgroup M.ker`. -/
  exists_stage : ∃ (γ : FGSubgroup M.ker) (v : SpectralStage M γ.toSubgroup I),
    ∀ ω : PontryaginDual M.ker, toFun ω = spectralStageCoord M γ.toSubgroup I ω v

namespace SpectralExpDecaySpace

section Algebraic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {M : ModulatedGroup G} {I : Set ℝ} [Fact (IsOpen I)]

/-- Coercion from `SpectralExpDecaySpace M I` to `PontryaginDual M.ker → AnalyticRapidDecay I`. -/
instance instFunLike :
    FunLike (SpectralExpDecaySpace M I) (PontryaginDual M.ker) (AnalyticRapidDecay I) where
  coe := toFun
  coe_injective Ψ₁ Ψ₂ h := by cases Ψ₁; cases Ψ₂; congr

@[simp] theorem coe_mk (f : PontryaginDual M.ker → AnalyticRapidDecay I) (h) :
    ((⟨f, h⟩ : SpectralExpDecaySpace M I) : PontryaginDual M.ker → AnalyticRapidDecay I) = f := by
  rfl

theorem exists_stage_apply (Ψ : SpectralExpDecaySpace M I) :
    ∃ (γ : FGSubgroup M.ker) (v : SpectralStage M γ.toSubgroup I),
      ∀ ω : PontryaginDual M.ker, Ψ ω = spectralStageCoord M γ.toSubgroup I ω v :=
  Ψ.exists_stage

/-- Zero element of `SpectralExpDecaySpace M I`. -/
instance instZero : Zero (SpectralExpDecaySpace M I) where
  zero := ⟨0, ⟨FGSubgroup.bot M.ker, 0, fun _ ↦ by simp⟩⟩

@[simp] theorem zero_apply (ω : PontryaginDual M.ker) :
    (0 : SpectralExpDecaySpace M I) ω = 0 := by rfl

/-- Addition in `SpectralExpDecaySpace M I`. -/
instance instAdd : Add (SpectralExpDecaySpace M I) where
  add Ψ₁ Ψ₂ :=
    ⟨fun ω ↦ Ψ₁ ω + Ψ₂ ω, by
      obtain ⟨γ₁, v₁, hv₁⟩ := Ψ₁.exists_stage_apply
      obtain ⟨γ₂, v₂, hv₂⟩ := Ψ₂.exists_stage_apply
      refine ⟨γ₁.sup γ₂,
        spectralStageMonoCLM M I (FGSubgroup.le_sup_left γ₁ γ₂) v₁ +
          spectralStageMonoCLM M I (FGSubgroup.le_sup_right γ₁ γ₂) v₂,
        fun ω ↦ ?_⟩
      rw [map_add, spectralStageCoord_mono, spectralStageCoord_mono, hv₁ ω, hv₂ ω]⟩

@[simp] theorem add_apply (Ψ₁ Ψ₂ : SpectralExpDecaySpace M I) (ω : PontryaginDual M.ker) :
    (Ψ₁ + Ψ₂) ω = Ψ₁ ω + Ψ₂ ω := by rfl

/-- Negation in `SpectralExpDecaySpace M I`. -/
instance instNeg : Neg (SpectralExpDecaySpace M I) where
  neg Ψ :=
    ⟨fun ω ↦ -Ψ ω, by
      obtain ⟨γ, v, hv⟩ := Ψ.exists_stage_apply
      refine ⟨γ, -v, fun ω ↦ ?_⟩
      rw [map_neg, hv ω]⟩

@[simp] theorem neg_apply (Ψ : SpectralExpDecaySpace M I) (ω : PontryaginDual M.ker) :
    (-Ψ) ω = -Ψ ω := by rfl

/-- Subtraction in `SpectralExpDecaySpace M I`. -/
instance instSub : Sub (SpectralExpDecaySpace M I) where
  sub Ψ₁ Ψ₂ :=
    ⟨fun ω ↦ Ψ₁ ω - Ψ₂ ω, by
      obtain ⟨γ₁, v₁, hv₁⟩ := Ψ₁.exists_stage_apply
      obtain ⟨γ₂, v₂, hv₂⟩ := Ψ₂.exists_stage_apply
      refine ⟨γ₁.sup γ₂,
        spectralStageMonoCLM M I (FGSubgroup.le_sup_left γ₁ γ₂) v₁ -
          spectralStageMonoCLM M I (FGSubgroup.le_sup_right γ₁ γ₂) v₂,
        fun ω ↦ ?_⟩
      rw [map_sub, spectralStageCoord_mono, spectralStageCoord_mono, hv₁ ω, hv₂ ω]⟩

@[simp] theorem sub_apply (Ψ₁ Ψ₂ : SpectralExpDecaySpace M I) (ω : PontryaginDual M.ker) :
    (Ψ₁ - Ψ₂) ω = Ψ₁ ω - Ψ₂ ω := by rfl

/-- Complex scalar multiplication on `SpectralExpDecaySpace M I`. -/
instance instSMulComplex : SMul ℂ (SpectralExpDecaySpace M I) where
  smul c Ψ :=
    ⟨fun ω ↦ c • Ψ ω, by
      obtain ⟨γ, v, hv⟩ := Ψ.exists_stage_apply
      refine ⟨γ, c • v, fun ω ↦ ?_⟩
      rw [map_smul, hv ω]⟩

@[simp] theorem smul_apply (c : ℂ) (Ψ : SpectralExpDecaySpace M I) (ω : PontryaginDual M.ker) :
    (c • Ψ) ω = c • Ψ ω := by rfl

/-- Real scalar multiplication on `SpectralExpDecaySpace M I`. -/
instance instSMulReal : SMul ℝ (SpectralExpDecaySpace M I) where
  smul r Ψ := (r : ℂ) • Ψ

@[simp] theorem real_smul_apply (r : ℝ) (Ψ : SpectralExpDecaySpace M I)
    (ω : PontryaginDual M.ker) :
    (r • Ψ) ω = r • Ψ ω := by
  change ((r : ℂ) • Ψ) ω = (r : ℂ) • Ψ ω
  rfl

/-- Natural-number scalar multiplication on `SpectralExpDecaySpace M I`. -/
instance instSMulNat : SMul ℕ (SpectralExpDecaySpace M I) where
  smul n Ψ := (n : ℂ) • Ψ

/-- Integer scalar multiplication on `SpectralExpDecaySpace M I`. -/
instance instSMulInt : SMul ℤ (SpectralExpDecaySpace M I) where
  smul n Ψ := (n : ℂ) • Ψ

/-- `AddCommGroup` structure on `SpectralExpDecaySpace M I`. -/
instance instAddCommGroup : AddCommGroup (SpectralExpDecaySpace M I) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun Ψ n ↦ funext fun ω ↦ by
      change (n : ℂ) • Ψ ω = n • Ψ ω
      exact Nat.cast_smul_eq_nsmul ℂ n (Ψ ω))
    (fun Ψ n ↦ funext fun ω ↦ by
      change (n : ℂ) • Ψ ω = n • Ψ ω
      exact Int.cast_smul_eq_zsmul ℂ n (Ψ ω))

/-- Complex module structure on `SpectralExpDecaySpace M I`. -/
instance instModuleComplex : Module ℂ (SpectralExpDecaySpace M I) :=
  DFunLike.coe_injective.module ℂ
    { toFun := fun Ψ ↦ (Ψ : PontryaginDual M.ker → AnalyticRapidDecay I)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

/-- Real module structure on `SpectralExpDecaySpace M I`. -/
instance instModuleReal : Module ℝ (SpectralExpDecaySpace M I) :=
  DFunLike.coe_injective.module ℝ
    { toFun := fun Ψ ↦ (Ψ : PontryaginDual M.ker → AnalyticRapidDecay I)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    fun _ _ ↦ rfl

/-- Real-complex scalar tower compatibility on `SpectralExpDecaySpace M I`. -/
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (SpectralExpDecaySpace M I) :=
  ⟨fun r c Ψ ↦ DFunLike.ext _ _ fun ω ↦ smul_assoc r c (Ψ ω)⟩

end Algebraic

/-! ### Stage inclusions, final locally convex topology, and top-stage isomorphism -/

section Topology

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : ModulatedGroup G) (I : Set ℝ) [Fact (IsOpen I)]

/-- Canonical `ℂ`-linear stage embedding `SpectralStage M γ.toSubgroup I →ₗ[ℂ] ...`. -/
def ofStageLinear (γ : FGSubgroup M.ker) :
    SpectralStage M γ.toSubgroup I →ₗ[ℂ] SpectralExpDecaySpace M I where
  toFun v := ⟨fun ω ↦ spectralStageCoord M γ.toSubgroup I ω v, ⟨γ, v, fun _ ↦ rfl⟩⟩
  map_add' v₁ v₂ := DFunLike.ext _ _ fun ω ↦ map_add (spectralStageCoord M γ.toSubgroup I ω) v₁ v₂
  map_smul' c v := DFunLike.ext _ _ fun ω ↦ by
    change spectralStageCoord M γ.toSubgroup I ω (c • v) =
      c • spectralStageCoord M γ.toSubgroup I ω v
    exact map_smul (spectralStageCoord M γ.toSubgroup I ω) c v

@[simp] theorem ofStageLinear_apply (γ : FGSubgroup M.ker) (v : SpectralStage M γ.toSubgroup I)
    (ω : PontryaginDual M.ker) :
    ofStageLinear M I γ v ω = spectralStageCoord M γ.toSubgroup I ω v := by rfl

theorem ofStageLinear_mono {γ₁ γ₂ : FGSubgroup M.ker} (h : γ₁.toSubgroup ≤ γ₂.toSubgroup)
    (v : SpectralStage M γ₁.toSubgroup I) :
    ofStageLinear M I γ₂ (spectralStageMonoCLM M I h v) = ofStageLinear M I γ₁ v :=
  DFunLike.ext _ _ fun ω ↦ spectralStageCoord_mono M I h ω v

/-- The locally convex inductive-limit topology on `SpectralExpDecaySpace M I` generated by
all Fréchet stage embeddings `ofStageLinear M I γ`. -/
@[instance_reducible]
instance instTopologicalSpace : TopologicalSpace (SpectralExpDecaySpace M I) :=
  TauCeti.finalLocallyConvexTopology
    (fun γ : FGSubgroup M.ker ↦ (ofStageLinear M I γ).restrictScalars ℝ)

/-- `SpectralExpDecaySpace M I` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (SpectralExpDecaySpace M I) :=
  show @IsTopologicalAddGroup (SpectralExpDecaySpace M I)
      (TauCeti.finalLocallyConvexTopology
        (fun γ : FGSubgroup M.ker ↦ (ofStageLinear M I γ).restrictScalars ℝ)) _ from
    inferInstance

/-- Real scalar multiplication is continuous on `SpectralExpDecaySpace M I`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (SpectralExpDecaySpace M I) :=
  show @ContinuousSMul ℝ (SpectralExpDecaySpace M I) _ _
      (TauCeti.finalLocallyConvexTopology
        (fun γ : FGSubgroup M.ker ↦ (ofStageLinear M I γ).restrictScalars ℝ)) from
    inferInstance

/-- `SpectralExpDecaySpace M I` is locally convex over `ℝ`. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (SpectralExpDecaySpace M I) :=
  show @LocallyConvexSpace ℝ (SpectralExpDecaySpace M I) _ _ _ _
      (TauCeti.finalLocallyConvexTopology
        (fun γ : FGSubgroup M.ker ↦ (ofStageLinear M I γ).restrictScalars ℝ)) from
    inferInstance

/-- Complex scalar multiplication is continuous on `SpectralExpDecaySpace M I`. -/
instance instContinuousSMulComplex : ContinuousSMul ℂ (SpectralExpDecaySpace M I) :=
  TauCeti.FinalLocallyConvexTopology.continuousSMul (ofStageLinear M I)

open scoped ComplexOrder in
/-- `SpectralExpDecaySpace M I` is locally convex over `ℂ`. -/
instance instLocallyConvexSpaceComplex : LocallyConvexSpace ℂ (SpectralExpDecaySpace M I) :=
  TauCeti.FinalLocallyConvexTopology.locallyConvexSpace (ofStageLinear M I)

/-- `SpectralExpDecaySpace M I` is polynormable over `ℂ`. -/
instance instPolynormableSpaceComplex : PolynormableSpace ℂ (SpectralExpDecaySpace M I) :=
  TauCeti.FinalLocallyConvexTopology.polynormableSpace (ofStageLinear M I)

/-- Every stage embedding `ofStageCLM M I γ : SpectralStage M γ.toSubgroup I →L[ℂ] ...` is
continuous. -/
def ofStageCLM (γ : FGSubgroup M.ker) :
    SpectralStage M γ.toSubgroup I →L[ℂ] SpectralExpDecaySpace M I where
  __ := ofStageLinear M I γ
  cont := TauCeti.FinalLocallyConvexTopology.continuous
    (fun γ' : FGSubgroup M.ker ↦ (ofStageLinear M I γ').restrictScalars ℝ) γ

@[simp] theorem ofStageCLM_apply (γ : FGSubgroup M.ker) (v : SpectralStage M γ.toSubgroup I)
    (ω : PontryaginDual M.ker) :
    ofStageCLM M I γ v ω = spectralStageCoord M γ.toSubgroup I ω v := by rfl

theorem ofStageCLM_mono {γ₁ γ₂ : FGSubgroup M.ker} (h : γ₁.toSubgroup ≤ γ₂.toSubgroup)
    (v : SpectralStage M γ₁.toSubgroup I) :
    ofStageCLM M I γ₂ (spectralStageMonoCLM M I h v) = ofStageCLM M I γ₁ v :=
  ofStageLinear_mono M I h v

/-- Every stage embedding `ofStageCLM M I γ` is injective. -/
theorem ofStageCLM_injective (γ : FGSubgroup M.ker) :
    Function.Injective (ofStageCLM M I γ) := fun _ _ h ↦
  injective_spectralStageCoord M γ.toSubgroup I fun ω ↦
    congrArg (fun Ψ : SpectralExpDecaySpace M I ↦ Ψ ω) h

/-- Universal continuity criterion for `ℂ`-linear maps out of `SpectralExpDecaySpace M I`. -/
theorem continuous_linearMap_iff {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] (L : SpectralExpDecaySpace M I →ₗ[ℂ] E) :
    Continuous L ↔ ∀ γ : FGSubgroup M.ker, Continuous (L ∘ ofStageLinear M I γ) :=
  TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun γ : FGSubgroup M.ker ↦ (ofStageLinear M I γ).restrictScalars ℝ) L

/-- Construct a continuous `ℂ`-linear map out of `SpectralExpDecaySpace M I` by checking
continuity on every stage `SpectralStage M γ.toSubgroup I`. -/
def liftCLM {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (L : SpectralExpDecaySpace M I →ₗ[ℂ] E)
    (hL : ∀ γ : FGSubgroup M.ker, Continuous (L ∘ ofStageLinear M I γ)) :
    SpectralExpDecaySpace M I →L[ℂ] E where
  __ := L
  cont := (continuous_linearMap_iff M I L).mpr hL

@[simp] theorem liftCLM_apply {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] (L : SpectralExpDecaySpace M I →ₗ[ℂ] E)
    (hL : ∀ γ : FGSubgroup M.ker, Continuous (L ∘ ofStageLinear M I γ))
    (Ψ : SpectralExpDecaySpace M I) :
    liftCLM M I L hL Ψ = L Ψ := by rfl

/-- Continuous coordinate evaluation `Ψ ↦ Ψ ω` into `AnalyticRapidDecay I`. -/
def coordCLM (ω : PontryaginDual M.ker) :
    SpectralExpDecaySpace M I →L[ℂ] AnalyticRapidDecay I := by
  have _ : ContinuousSMul ℝ (AnalyticRapidDecay I) := IsScalarTower.continuousSMul ℂ
  have _ : LocallyConvexSpace ℝ (AnalyticRapidDecay I) :=
    (AnalyticRapidDecay.withSeminorms I).toLocallyConvexSpace
  let L : SpectralExpDecaySpace M I →ₗ[ℂ] AnalyticRapidDecay I :=
    { toFun := fun Ψ ↦ Ψ ω, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact liftCLM M I L fun γ ↦ by
    have heq : (L ∘ ofStageLinear M I γ) = spectralStageCoord M γ.toSubgroup I ω :=
      funext fun _ ↦ rfl
    rw [heq]
    exact (spectralStageCoord M γ.toSubgroup I ω).continuous

@[simp] theorem coordCLM_apply (ω : PontryaginDual M.ker) (Ψ : SpectralExpDecaySpace M I) :
    coordCLM M I ω Ψ = Ψ ω := by rfl

/-- `SpectralExpDecaySpace M I` is Hausdorff (`T2Space`) since coordinates separate points. -/
instance instT2Space : T2Space (SpectralExpDecaySpace M I) := by
  refine ⟨fun Ψ₁ Ψ₂ hne ↦ ?_⟩
  have hex : ∃ ω : PontryaginDual M.ker, Ψ₁ ω ≠ Ψ₂ ω := by
    by_contra h; push Not at h; exact hne (DFunLike.ext _ _ h)
  obtain ⟨ω, hω⟩ := hex
  obtain ⟨U, V, hU, hV, h1, h2, hdisj⟩ := t2_separation hω
  exact ⟨coordCLM M I ω ⁻¹' U, coordCLM M I ω ⁻¹' V,
    hU.preimage (coordCLM M I ω).continuous, hV.preimage (coordCLM M I ω).continuous,
    h1, h2, hdisj.preimage _⟩

/-- When `PontryaginDual M.ker` is finitely generated, the top stage `SpectralStage M ⊤ I` is
topologically linearly isomorphic to `SpectralExpDecaySpace M I`. -/
def topStageCLE [Group.FG (PontryaginDual M.ker)] (hI_conv : Convex ℝ I) [Nonempty I] :
    SpectralStage M ⊤ I ≃L[ℂ] SpectralExpDecaySpace M I := by
  let γTop : FGSubgroup M.ker :=
    ⟨⊤, Group.fg_of_surjective
      (f := (Subgroup.topEquiv (G := PontryaginDual M.ker)).symm.toMonoidHom)
      (Subgroup.topEquiv (G := PontryaginDual M.ker)).symm.surjective⟩
  let fwd : SpectralStage M ⊤ I →L[ℂ] SpectralExpDecaySpace M I := ofStageCLM M I γTop
  have hbij : Function.Bijective fwd := by
    refine ⟨ofStageCLM_injective M I γTop, fun Ψ ↦ ?_⟩
    obtain ⟨γ, v, hv⟩ := Ψ.exists_stage_apply
    refine ⟨spectralStageMonoCLM M I (le_top : γ.toSubgroup ≤ ⊤) v, DFunLike.ext _ _ fun ω ↦ ?_⟩
    rw [ofStageCLM_apply, spectralStageCoord_mono, ← hv ω]
  let e : SpectralStage M ⊤ I ≃ₗ[ℂ] SpectralExpDecaySpace M I :=
    LinearEquiv.ofBijective fwd.toLinearMap hbij
  have hinv_stage (γ : FGSubgroup M.ker) (v : SpectralStage M γ.toSubgroup I) :
      e.symm (ofStageLinear M I γ v) = spectralStageMonoCLM M I (le_top : γ.toSubgroup ≤ ⊤) v := by
    apply hbij.1
    change e (e.symm (ofStageLinear M I γ v)) =
      fwd (spectralStageMonoCLM M I (le_top : γ.toSubgroup ≤ ⊤) v)
    rw [e.apply_symm_apply]
    exact (ofStageCLM_mono M I (le_top : γ.toSubgroup ≤ ⊤) v).symm
  have _ : ContinuousSMul ℝ (SpectralStage M ⊤ I) := IsScalarTower.continuousSMul ℂ
  have _ : IsFrechetSpace ℂ (AnalyticRapidDecay I) :=
    AnalyticRapidDecay.isFrechetSpace Fact.out hI_conv (Set.nonempty_coe_sort.mp inferInstance)
  have _ : IsFrechetSpace ℂ (SpectralStage M ⊤ I) :=
    IsFrechetSpace.completedProjectiveTensor
  have _ : LocallyConvexSpace ℝ (SpectralStage M ⊤ I) :=
    IsFrechetSpace.locallyConvexSpace (𝕜 := ℂ)
  let invCLM : SpectralExpDecaySpace M I →L[ℂ] SpectralStage M ⊤ I :=
    liftCLM M I e.symm.toLinearMap fun γ ↦ by
      have heq : (e.symm.toLinearMap ∘ ofStageLinear M I γ) =
          spectralStageMonoCLM M I (le_top : γ.toSubgroup ≤ ⊤) :=
        funext (hinv_stage γ)
      rw [heq]
      exact (spectralStageMonoCLM M I (le_top : γ.toSubgroup ≤ ⊤)).continuous
  exact ContinuousLinearEquiv.equivOfInverse fwd invCLM
    (fun v ↦ e.symm_apply_apply v) (fun Ψ ↦ e.apply_symm_apply Ψ)

@[simp] theorem topStageCLE_apply [Group.FG (PontryaginDual M.ker)] (hI_conv : Convex ℝ I)
    [Nonempty I] (v : SpectralStage M ⊤ I) (ω : PontryaginDual M.ker) :
    topStageCLE M I hI_conv v ω = spectralStageCoord M ⊤ I ω v := by rfl

/-! ### Character-multiplication action and embedding into strip-holomorphic functions -/

private def charMulLinear (g : G) :
    SpectralExpDecaySpace M I →ₗ[ℂ] SpectralExpDecaySpace M I where
  toFun Ψ :=
    ⟨fun ω ↦ (ω (M.splitEquiv g).1 : ℂ) • AnalyticRapidDecay.charMulCLM (M.splitEquiv g).2 (Ψ ω),
      by
        obtain ⟨γ, v, hv⟩ := Ψ.exists_stage_apply
        refine ⟨γ, spectralStageCharMulCLM M γ.toSubgroup I g v, fun ω ↦ ?_⟩
        rw [spectralStageCoord_charMulCLM, hv ω]⟩
  map_add' _ _ := DFunLike.ext _ _ fun _ ↦ by simp [map_add, smul_add]
  map_smul' c _ := DFunLike.ext _ _ fun _ ↦ by simp [map_smul, smul_comm c]

/-- Character-multiplication operator on `SpectralExpDecaySpace M I` dual to left translation
by `g : G`. -/
def charMulCLM (g : G) : SpectralExpDecaySpace M I →L[ℂ] SpectralExpDecaySpace M I :=
  liftCLM M I (charMulLinear M I g) fun γ ↦ by
    have heq : (charMulLinear M I g ∘ ofStageLinear M I γ) =
        (ofStageCLM M I γ).comp (spectralStageCharMulCLM M γ.toSubgroup I g) := by
      funext v
      exact DFunLike.ext _ _ fun ω ↦ (spectralStageCoord_charMulCLM M γ.toSubgroup I g ω v).symm
    rw [heq]
    exact ((ofStageCLM M I γ).comp (spectralStageCharMulCLM M γ.toSubgroup I g)).continuous

@[simp] theorem charMulCLM_apply (g : G) (Ψ : SpectralExpDecaySpace M I)
    (ω : PontryaginDual M.ker) :
    charMulCLM M I g Ψ ω =
      (ω (M.splitEquiv g).1 : ℂ) • AnalyticRapidDecay.charMulCLM (M.splitEquiv g).2 (Ψ ω) := by
  rfl

theorem charMulCLM_apply_eval (g : G) (Ψ : SpectralExpDecaySpace M I)
    (ω : PontryaginDual M.ker) (s : verticalStrip I) :
    charMulCLM M I g Ψ ω s = (M.quasiChar ω s.1 g : ℂ) * Ψ ω s := by
  rw [charMulCLM_apply, AnalyticRapidDecay.smul_apply, AnalyticRapidDecay.charMulCLM_apply,
    M.quasiChar_apply_coe, M.splitEquiv_snd, M.realNorm_def, mul_assoc]

theorem charMulCLM_ofStageCLM (g : G) (γ : FGSubgroup M.ker)
    (v : SpectralStage M γ.toSubgroup I) :
    charMulCLM M I g (ofStageCLM M I γ v) =
      ofStageCLM M I γ (spectralStageCharMulCLM M γ.toSubgroup I g v) :=
  DFunLike.ext _ _ fun ω ↦ (spectralStageCoord_charMulCLM M γ.toSubgroup I g ω v).symm

theorem charMulCLM_one :
    charMulCLM M I 1 = ContinuousLinearMap.id ℂ (SpectralExpDecaySpace M I) :=
  ContinuousLinearMap.ext fun Ψ ↦ DFunLike.ext _ _ fun ω ↦ by
    ext s
    rw [charMulCLM_apply_eval, map_one, Units.val_one, one_mul, ContinuousLinearMap.id_apply]

theorem charMulCLM_mul (g₁ g₂ : G) :
    charMulCLM M I (g₁ * g₂) = (charMulCLM M I g₁).comp (charMulCLM M I g₂) :=
  ContinuousLinearMap.ext fun Ψ ↦ DFunLike.ext _ _ fun ω ↦ by
    ext s
    simp only [charMulCLM_apply_eval, ContinuousLinearMap.comp_apply, map_mul, Units.val_mul]
    ring

/-- Character multiplication by `g : G` on `SpectralExpDecaySpace M I` as a continuous linear
equivalence. -/
def charMulCLE (g : G) : SpectralExpDecaySpace M I ≃L[ℂ] SpectralExpDecaySpace M I :=
  ContinuousLinearEquiv.equivOfInverse (charMulCLM M I g) (charMulCLM M I g⁻¹)
    (fun Ψ ↦ by
      rw [← ContinuousLinearMap.comp_apply, ← charMulCLM_mul, inv_mul_cancel, charMulCLM_one]; rfl)
    (fun Ψ ↦ by
      rw [← ContinuousLinearMap.comp_apply, ← charMulCLM_mul, mul_inv_cancel, charMulCLM_one]; rfl)

@[simp] theorem charMulCLE_apply (g : G) (Ψ : SpectralExpDecaySpace M I) :
    charMulCLE M I g Ψ = charMulCLM M I g Ψ := by rfl

/-- Canonical continuous embedding into `PontryaginDual M.ker → HolomorphicOnStrip I`,
forgetting vertical rapid decay while preserving the compact-open holomorphic topology on every
connected component of $\Omega(G)_I$. -/
def toHolomorphicCLM (hI_conv : Convex ℝ I) :
    SpectralExpDecaySpace M I →L[ℂ] (PontryaginDual M.ker → HolomorphicOnStrip I) :=
  let L : SpectralExpDecaySpace M I →ₗ[ℂ] (PontryaginDual M.ker → HolomorphicOnStrip I) :=
    { toFun := fun Ψ ω ↦ AnalyticRapidDecay.toHolomorphicCLM hI_conv (Ψ ω)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ map_smul _ _ _ }
  liftCLM M I L fun γ ↦ continuous_pi fun ω ↦ by
    change Continuous fun v : SpectralStage M γ.toSubgroup I ↦ L (ofStageLinear M I γ v) ω
    have heq : (fun v : SpectralStage M γ.toSubgroup I ↦ L (ofStageLinear M I γ v) ω) =
        (AnalyticRapidDecay.toHolomorphicCLM hI_conv).comp
          (spectralStageCoord M γ.toSubgroup I ω) :=
      funext fun _ ↦ rfl
    rw [heq]
    exact ((AnalyticRapidDecay.toHolomorphicCLM hI_conv).comp
      (spectralStageCoord M γ.toSubgroup I ω)).continuous

@[simp] theorem toHolomorphicCLM_apply (hI_conv : Convex ℝ I) (Ψ : SpectralExpDecaySpace M I)
    (ω : PontryaginDual M.ker) (s : verticalStrip I) :
    toHolomorphicCLM M I hI_conv Ψ ω s = Ψ ω s := by rfl

/-- The canonical embedding `SpectralExpDecaySpace.toHolomorphicCLM` is injective. -/
theorem toHolomorphicCLM_injective (hI_conv : Convex ℝ I) :
    Function.Injective (toHolomorphicCLM M I hI_conv) := fun _ _ h ↦
  DFunLike.ext _ _ fun ω ↦ AnalyticRapidDecay.toHolomorphicCLM_injective hI_conv (congrFun h ω)

/-- `toHolomorphicCLM` intertwines `SpectralExpDecaySpace.charMulCLM` with character
multiplication on `HolomorphicOnStrip I`. -/
theorem toHolomorphicCLM_charMulCLM (hI_conv : Convex ℝ I) (g : G)
    (Ψ : SpectralExpDecaySpace M I) (ω : PontryaginDual M.ker) :
    toHolomorphicCLM M I hI_conv (charMulCLM M I g Ψ) ω =
      (ω (M.splitEquiv g).1 : ℂ) •
        HolomorphicOnStrip.charMulCLM (M.norm g) (toHolomorphicCLM M I hI_conv Ψ ω) := by
  ext s
  rw [toHolomorphicCLM_apply, charMulCLM_apply_eval, HolomorphicOnStrip.smul_apply,
    HolomorphicOnStrip.charMulCLM_apply, toHolomorphicCLM_apply, M.quasiChar_apply_coe,
    M.realNorm_def, mul_assoc]

end Topology

end SpectralExpDecaySpace

end HarmonicAnalysis.SchwartzBruhat
