/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.ExpDecayAction
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.ProjectiveSeries

import Mathlib.GroupTheory.Finiteness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Fréchet Stages, Actions, Projectors, and Fourier–Mellin Integrals on Modulated Groups

This module develops the Fréchet stage spaces
`ModulatedStage M Γ I` (`C^∞_Γ(M.ker) ⊗̂_π S_I(ℝ>0)`) for a modulated abelian topological group
`M : ModulatedGroup G`, a finitely generated subgroup `Γ ≤ PontryaginDual M.ker`, and `I ⊆ ℝ`.

## Main declarations

* `HarmonicAnalysis.SchwartzBruhat.AnalyticRapidDecay.evalCLM`: continuous point evaluation on
  `AnalyticRapidDecay I`.
* `HarmonicAnalysis.SchwartzBruhat.completedProjectiveTensor_seminorm_map_le`: functorial
  cross-seminorm estimate for `CompletedProjectiveTensor.map`.
* `HarmonicAnalysis.SchwartzBruhat.FGSubgroup`: bundled finitely generated subgroups of
  `PontryaginDual K` closed under `bot`, `sup`, and `top`.
* `HarmonicAnalysis.SchwartzBruhat.ModulatedStage`, `stageEvalCLM`, `stageToFun`,
  `stageMonoCLM`: Fréchet stage spaces, concrete function realization on `G`, and transition maps.
* `HarmonicAnalysis.SchwartzBruhat.stageLeftTranslateCLM`, `stageLeftTranslateCLE`,
  `stageLeftTranslateCLM_seminorm_uniform_bound`, `continuous_stageLeftTranslate`,
  `continuous_stageToFun`: jointly continuous `G`-action on every stage.
* `HarmonicAnalysis.SchwartzBruhat.stageIsotypicProjCLM`, `stageToFun_stageIsotypicProjCLM`:
  continuous spectral `ω`-isotypic projectors matching `M.isotypicProj ω` pointwise.
* `HarmonicAnalysis.SchwartzBruhat.stageFourierMellinCLE`, `stageSpectralCoord`,
  `integrable_stageToFun_mul_quasiChar`, `integral_stageToFun_mul_quasiChar`,
  `hasSum_integral_stageToFun_grothendieck_series`, `injective_stageToFun`,
  `injective_stageMonoCLM`: stage-level Fourier–Mellin topological isomorphism, absolute
  integrability via Grothendieck series, term-by-term integral identity, and injectivity.

## Source correspondence

Self-contained Fréchet stage infrastructure for Schwartz–Bruhat spaces with $I$-exponential decay
and their Fourier–Mellin transforms on $\mathbb{R}_{>0}$-modulated locally compact abelian groups.
-/

public section

noncomputable section

open Complex Filter LocallyConvex MeasureTheory Set Topology
open scoped BigOperators ComplexOrder NNReal Real TensorProduct Uniformity

namespace HarmonicAnalysis.SchwartzBruhat

/-! ### Point evaluation on `AnalyticRapidDecay I` and cross-seminorm bounds -/

namespace AnalyticRapidDecay

/-- Continuous point evaluation `F ↦ F s` on `AnalyticRapidDecay I`. -/
def evalCLM {I : Set ℝ} (s : verticalStrip I) : AnalyticRapidDecay I →L[ℂ] ℂ :=
  have hab : Set.Icc s.1.re s.1.re ⊆ I := fun x hx ↦ by
    have hx_eq : x = s.1.re := le_antisymm hx.2 hx.1
    rw [hx_eq]
    exact mem_verticalStrip.mp s.property
  let f : AnalyticRapidDecay I →ₗ[ℂ] ℂ :=
    { toFun := fun F ↦ F s
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { __ := f
    cont := (withSeminorms I).continuous_normedSpace_rng ℂ f
      ⟨{⟨((s.1.re, s.1.re), 0), hab⟩}, 1, fun F ↦ by
        simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton, one_smul,
          seminormFamily_apply, f, LinearMap.coe_mk, AddHom.coe_mk]
        simpa only [pow_zero, one_mul] using
          le_seminorm s.1.re s.1.re hab 0 F (s := s.1) ⟨le_rfl, le_rfl⟩⟩ }

@[simp] theorem evalCLM_apply {I : Set ℝ} (s : verticalStrip I) (F : AnalyticRapidDecay I) :
    evalCLM s F = F s := by rfl

end AnalyticRapidDecay

/-- Functorial cross-seminorm bound for `CompletedProjectiveTensor.map`. -/
theorem completedProjectiveTensor_seminorm_map_le {E₁ E₂ F₁ F₂ : Type*}
    [AddCommGroup E₁] [Module ℂ E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module ℂ E₂] [TopologicalSpace E₂]
    [AddCommGroup F₁] [Module ℂ F₁] [TopologicalSpace F₁]
    [AddCommGroup F₂] [Module ℂ F₂] [TopologicalSpace F₂]
    {p₁ : Seminorm ℂ E₁} (hp₁ : Continuous p₁) {p₂ : Seminorm ℂ E₂} (hp₂ : Continuous p₂)
    {q₁ : Seminorm ℂ F₁} (hq₁ : Continuous q₁) {q₂ : Seminorm ℂ F₂} (hq₂ : Continuous q₂)
    (f : E₁ →L[ℂ] E₂) (g : F₁ →L[ℂ] F₂) {C₁ C₂ : ℝ}
    (hf : ∀ x, p₂ (f x) ≤ C₁ * p₁ x) (hg : ∀ y, q₂ (g y) ≤ C₂ * q₁ y)
    (u : CompletedProjectiveTensor ℂ E₁ F₁) :
    CompletedProjectiveTensor.seminorm hp₂ hq₂ (CompletedProjectiveTensor.map f g u) ≤
      (C₁ * C₂) * CompletedProjectiveTensor.seminorm hp₁ hq₁ u := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_le ((CompletedProjectiveTensor.continuous_seminorm hp₂ hq₂).comp
      (CompletedProjectiveTensor.map f g).continuous)
      (continuous_const.mul (CompletedProjectiveTensor.continuous_seminorm hp₁ hq₁))) fun z ↦ ?_
  rw [CompletedProjectiveTensor.map_coe, CompletedProjectiveTensor.seminorm_coe,
    CompletedProjectiveTensor.seminorm_coe]
  exact Seminorm.projectiveTensor_map_le hf hg z.toTensorProduct

private lemma continuous_finset_sup_seminorm {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] (s : Finset ι) (q : ι → Seminorm ℂ E) (hq : ∀ i ∈ s, Continuous (q i)) :
    Continuous (⇑(s.sup q)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sup_empty]
    exact continuous_const
  | insert a s ha ih =>
    rw [Finset.sup_insert]
    have ha_cont := hq a (Finset.mem_insert_self a s)
    have hs_cont := ih fun i hi ↦ hq i (Finset.mem_insert_of_mem hi)
    exact ha_cont.max hs_cont

/-! ### Finitely generated dual subgroups `FGSubgroup K` -/

/-- A bundled finitely generated subgroup of `PontryaginDual K`. -/
@[ext]
structure FGSubgroup (K : Type*) [CommGroup K] [TopologicalSpace K] where
  /-- The underlying subgroup of `PontryaginDual K`. -/
  toSubgroup : Subgroup (PontryaginDual K)
  /-- Witness that the subgroup is finitely generated. -/
  fg : Group.FG toSubgroup

namespace FGSubgroup

/-- The trivial subgroup `⊥` as a finitely generated subgroup of `PontryaginDual K`. -/
def bot (K : Type*) [CommGroup K] [TopologicalSpace K] : FGSubgroup K where
  toSubgroup := ⊥
  fg := (Group.fg_iff_subgroup_fg (⊥ : Subgroup (PontryaginDual K))).mpr Subgroup.FG.bot

@[simp] theorem toSubgroup_bot (K : Type*) [CommGroup K] [TopologicalSpace K] :
    (bot K).toSubgroup = ⊥ := by rfl

/-- The full dual group `⊤` as an `FGSubgroup K` when `PontryaginDual K` is finitely generated. -/
def top (K : Type*) [CommGroup K] [TopologicalSpace K] [Group.FG (PontryaginDual K)] :
    FGSubgroup K where
  toSubgroup := ⊤
  fg := (Group.fg_iff_subgroup_fg (⊤ : Subgroup (PontryaginDual K))).mpr
    (Group.fg_def.mp inferInstance)

@[simp] theorem toSubgroup_top (K : Type*) [CommGroup K] [TopologicalSpace K]
    [Group.FG (PontryaginDual K)] :
    (top K).toSubgroup = ⊤ := by rfl

variable {K : Type*} [CommGroup K] [TopologicalSpace K]

/-- Every `γ : FGSubgroup K` carries a `Group.FG` instance on `γ.toSubgroup`. -/
instance instGroupFG (γ : FGSubgroup K) : Group.FG γ.toSubgroup := γ.fg

/-- The supremum `γ₁ ⊔ γ₂` of two finitely generated subgroups of `PontryaginDual K`. -/
def sup (γ₁ γ₂ : FGSubgroup K) : FGSubgroup K where
  toSubgroup := γ₁.toSubgroup ⊔ γ₂.toSubgroup
  fg := (Group.fg_iff_subgroup_fg _).mpr <|
    Subgroup.FG.sup ((Group.fg_iff_subgroup_fg _).mp γ₁.fg)
      ((Group.fg_iff_subgroup_fg _).mp γ₂.fg)

@[simp] theorem toSubgroup_sup (γ₁ γ₂ : FGSubgroup K) :
    (sup γ₁ γ₂).toSubgroup = γ₁.toSubgroup ⊔ γ₂.toSubgroup := by rfl

theorem le_sup_left (γ₁ γ₂ : FGSubgroup K) : γ₁.toSubgroup ≤ (sup γ₁ γ₂).toSubgroup :=
  _root_.le_sup_left

theorem le_sup_right (γ₁ γ₂ : FGSubgroup K) : γ₂.toSubgroup ≤ (sup γ₁ γ₂).toSubgroup :=
  _root_.le_sup_right

theorem le_top [Group.FG (PontryaginDual K)] (γ : FGSubgroup K) :
    γ.toSubgroup ≤ (top K).toSubgroup :=
  _root_.le_top

end FGSubgroup

/-! ### Fréchet stage spaces `ModulatedStage M Γ I` and point evaluation -/

/-- The Fréchet stage space `C^∞_Γ(M.ker) ⊗̂_π S_I(ℝ>0)` for a modulated group `M`, finitely
generated dual subgroup `Γ ≤ PontryaginDual M.ker`, and real set `I ⊆ ℝ`. -/
abbrev ModulatedStage {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    (M : ModulatedGroup G) (Γ : Subgroup (PontryaginDual M.ker)) [Group.FG Γ]
    (I : Set ℝ) : Type _ :=
  CompletedProjectiveTensor ℂ (CompactSmoothSub M.ker Γ) (ExpDecaySchwartz I)

section StageBasics

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : ModulatedGroup G)
variable (Γ : Subgroup (PontryaginDual M.ker)) [Group.FG Γ]
variable (I : Set ℝ)

private lemma stageEval_bilinear_bound (a : I) (d : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hsup : ∀ (h : CompactSmoothSub M.ker Γ) (x : M.ker),
      ‖h x‖ ≤ C * CompactSmoothSub.seminorm d h)
    (g : G) (h : CompactSmoothSub M.ker Γ) (f : ExpDecaySchwartz I) :
    ‖h (M.splitEquiv g).1 * f (M.splitEquiv g).2‖ ≤
      (C * Real.exp (-(a.1 * Real.log (M.realNorm g)))) *
        CompactSmoothSub.seminorm d h * ExpDecaySchwartz.seminorm a 0 0 f := by
  set u : ℝ := Real.log (M.realNorm g)
  have ht : (M.splitEquiv g).2 = expPosReal u := by
    rw [M.splitEquiv_snd]
    exact (expPosReal_log (M.norm g)).symm
  have hf_bound : Real.exp (a.1 * u) * ‖f (M.splitEquiv g).2‖ ≤
      ExpDecaySchwartz.seminorm a 0 0 f := by
    have h0 := ExpDecaySchwartz.le_seminorm a 0 0 f u
    rw [pow_zero, one_mul, iteratedDeriv_zero, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), ← ht] at h0
    exact h0
  have hf_le : ‖f (M.splitEquiv g).2‖ ≤
      Real.exp (-(a.1 * u)) * ExpDecaySchwartz.seminorm a 0 0 f := by
    have hpos : 0 < Real.exp (a.1 * u) := Real.exp_pos _
    rw [Real.exp_neg]
    calc ‖f (M.splitEquiv g).2‖
        = (Real.exp (a.1 * u))⁻¹ * (Real.exp (a.1 * u) * ‖f (M.splitEquiv g).2‖) := by
            field_simp [hpos.ne']
      _ ≤ (Real.exp (a.1 * u))⁻¹ * ExpDecaySchwartz.seminorm a 0 0 f :=
            mul_le_mul_of_nonneg_left hf_bound (inv_nonneg.mpr hpos.le)
  rw [norm_mul]
  calc ‖h (M.splitEquiv g).1‖ * ‖f (M.splitEquiv g).2‖
      ≤ (C * CompactSmoothSub.seminorm d h) *
          (Real.exp (-(a.1 * u)) * ExpDecaySchwartz.seminorm a 0 0 f) :=
        mul_le_mul (hsup h _) hf_le (norm_nonneg _)
          (mul_nonneg hC (apply_nonneg _ _))
    _ = (C * Real.exp (-(a.1 * u))) *
          CompactSmoothSub.seminorm d h * ExpDecaySchwartz.seminorm a 0 0 f := by ring

private def stageEvalBilinear (g : G) :
    CompactSmoothSub M.ker Γ →ₗ[ℂ] ExpDecaySchwartz I →ₗ[ℂ] ℂ where
  toFun h :=
    { toFun := fun f ↦ h (M.splitEquiv g).1 * f (M.splitEquiv g).2
      map_add' := fun f₁ f₂ ↦ by simp [mul_add]
      map_smul' := fun c f ↦ by simp; ring }
  map_add' h₁ h₂ := LinearMap.ext fun f ↦ by simp [add_mul]
  map_smul' c h := LinearMap.ext fun f ↦ by simp [mul_assoc]

private lemma stageEvalBilinear_bound [Nonempty I] (g : G) :
    ∀ _ : Unit,
      ∃ (p : Seminorm ℂ (CompactSmoothSub M.ker Γ)) (q : Seminorm ℂ (ExpDecaySchwartz I))
        (C : ℝ≥0), Continuous p ∧ Continuous q ∧
        ∀ (h : CompactSmoothSub M.ker Γ) (f : ExpDecaySchwartz I),
          normSeminorm ℂ ℂ (stageEvalBilinear M Γ I g h f) ≤ C * p h * q f := by
  intro _
  let a : I := Classical.arbitrary I
  obtain ⟨d, C, hC0, hsup⟩ := CompactSmoothSub.supNorm_le_seminorm M.ker Γ
  refine ⟨CompactSmoothSub.seminorm d, ExpDecaySchwartz.seminorm a 0 0,
    (C * Real.exp (-(a.1 * Real.log (M.realNorm g)))).toNNReal,
    (CompactSmoothSub.withSeminorms (K := M.ker) (Γ := Γ)).continuous_seminorm d,
    (ExpDecaySchwartz.withSeminorms I).continuous_seminorm (a, 0, 0),
    fun h f ↦ ?_⟩
  simp only [coe_normSeminorm, Real.coe_toNNReal _ (mul_nonneg hC0 (Real.exp_nonneg _))]
  exact stageEval_bilinear_bound M Γ I a d C hC0 hsup g h f

/-- Point evaluation `u ↦ u(g)` on `ModulatedStage M Γ I` as a continuous linear functional. -/
def stageEvalCLM [Nonempty I] (g : G) : ModulatedStage M Γ I →L[ℂ] ℂ :=
  liftCompletedProjectiveTensor (r := fun _ : Unit ↦ normSeminorm ℂ ℂ)
    (norm_withSeminorms ℂ ℂ) (stageEvalBilinear M Γ I g) (stageEvalBilinear_bound M Γ I g)

theorem stageEvalCLM_tmul [Nonempty I] (g : G)
    (h : CompactSmoothSub M.ker Γ) (f : ExpDecaySchwartz I) :
    stageEvalCLM M Γ I g (CompletedProjectiveTensor.tmul ℂ _ _ h f) =
      h (M.splitEquiv g).1 * f (M.splitEquiv g).2 :=
  liftCompletedProjectiveTensor_tmul (r := fun _ : Unit ↦ normSeminorm ℂ ℂ)
    (norm_withSeminorms ℂ ℂ) (stageEvalBilinear M Γ I g) (stageEvalBilinear_bound M Γ I g) h f

/-- Uniform cross-seminorm bound on `stageEvalCLM M Γ I g`, depending on `g` only through
`M.realNorm g`. -/
theorem norm_stageEvalCLM_le [Nonempty I] (a : I) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (g : G) (u : ModulatedStage M Γ I),
      ‖stageEvalCLM M Γ I g u‖ ≤
        (C * Real.exp (-(a.1 * Real.log (M.realNorm g)))) *
          CompletedProjectiveTensor.seminorm
            ((CompactSmoothSub.withSeminorms (K := M.ker) (Γ := Γ)).continuous_seminorm d)
            ((ExpDecaySchwartz.withSeminorms I).continuous_seminorm (a, 0, 0)) u := by
  obtain ⟨d, C, hC0, hsup⟩ := CompactSmoothSub.supNorm_le_seminorm M.ker Γ
  refine ⟨d, C, hC0, fun g u ↦ ?_⟩
  let q := CompletedProjectiveTensor.seminorm
    ((CompactSmoothSub.withSeminorms (K := M.ker) (Γ := Γ)).continuous_seminorm d)
    ((ExpDecaySchwartz.withSeminorms I).continuous_seminorm (a, 0, 0))
  have hle : ∀ z : ProjectiveTensor ℂ (CompactSmoothSub M.ker Γ) (ExpDecaySchwartz I),
      ‖stageEvalCLM M Γ I g (z : ModulatedStage M Γ I)‖ ≤
        (C * Real.exp (-(a.1 * Real.log (M.realNorm g)))) * q (z : ModulatedStage M Γ I) := by
    intro z
    rw [CompletedProjectiveTensor.seminorm_coe]
    have hlift : stageEvalCLM M Γ I g (z : ModulatedStage M Γ I) =
        TensorProduct.lift (stageEvalBilinear M Γ I g) z.toTensorProduct := by
      have hlm : (stageEvalCLM M Γ I g).toLinearMap.comp
          (UniformSpace.Completion.toComplL :
            ProjectiveTensor ℂ (CompactSmoothSub M.ker Γ) (ExpDecaySchwartz I) →L[ℂ]
              ModulatedStage M Γ I).toLinearMap =
          (TensorProduct.lift (stageEvalBilinear M Γ I g)).comp
            (ProjectiveTensor.equiv ℂ _ _).toLinearMap :=
        ProjectiveTensor.linearMap_ext fun h f ↦ by
          change stageEvalCLM M Γ I g (CompletedProjectiveTensor.tmul ℂ _ _ h f) =
            h (M.splitEquiv g).1 * f (M.splitEquiv g).2
          exact stageEvalCLM_tmul M Γ I g h f
      exact DFunLike.congr_fun hlm z
    rw [hlift]
    exact Seminorm.apply_lift_le_mul_projectiveTensor (CompactSmoothSub.seminorm d)
      (ExpDecaySchwartz.seminorm a 0 0) (normSeminorm ℂ ℂ) (stageEvalBilinear M Γ I g)
      (fun h f ↦ stageEval_bilinear_bound M Γ I a d C hC0 hsup g h f) z.toTensorProduct
  exact UniformSpace.Completion.induction_on u
    (isClosed_le (stageEvalCLM M Γ I g).continuous.norm
      (continuous_const.mul (CompletedProjectiveTensor.continuous_seminorm _ _))) hle

/-- Realization of a stage element `u : ModulatedStage M Γ I` as a function `G → ℂ`. -/
def stageToFun [Nonempty I] (u : ModulatedStage M Γ I) (g : G) : ℂ :=
  stageEvalCLM M Γ I g u

theorem stageToFun_def [Nonempty I] (u : ModulatedStage M Γ I) (g : G) :
    stageToFun M Γ I u g = stageEvalCLM M Γ I g u := by rfl

theorem stageToFun_tmul [Nonempty I] (h : CompactSmoothSub M.ker Γ)
    (f : ExpDecaySchwartz I) (g : G) :
    stageToFun M Γ I (CompletedProjectiveTensor.tmul ℂ _ _ h f) g =
      h (M.splitEquiv g).1 * f (M.splitEquiv g).2 :=
  stageEvalCLM_tmul M Γ I g h f

@[simp] theorem stageToFun_zero [Nonempty I] (g : G) :
    stageToFun M Γ I 0 g = 0 := map_zero _

@[simp] theorem stageToFun_add [Nonempty I] (u v : ModulatedStage M Γ I) (g : G) :
    stageToFun M Γ I (u + v) g = stageToFun M Γ I u g + stageToFun M Γ I v g := map_add _ _ _

@[simp] theorem stageToFun_smul [Nonempty I] (c : ℂ) (u : ModulatedStage M Γ I) (g : G) :
    stageToFun M Γ I (c • u) g = c * stageToFun M Γ I u g := map_smul _ _ _

/-- Functorial stage transition map `ModulatedStage M Γ₁ I →L[ℂ] ModulatedStage M Γ₂ I` along
`Γ₁ ≤ Γ₂`. -/
def stageMonoCLM {Γ₁ Γ₂ : Subgroup (PontryaginDual M.ker)} [Group.FG Γ₁] [Group.FG Γ₂]
    (h : Γ₁ ≤ Γ₂) : ModulatedStage M Γ₁ I →L[ℂ] ModulatedStage M Γ₂ I :=
  CompletedProjectiveTensor.map (CompactSmoothSub.monoCLM h)
    (ContinuousLinearMap.id ℂ (ExpDecaySchwartz I))

theorem stageMonoCLM_tmul {Γ₁ Γ₂ : Subgroup (PontryaginDual M.ker)}
    [Group.FG Γ₁] [Group.FG Γ₂] (h : Γ₁ ≤ Γ₂)
    (φ : CompactSmoothSub M.ker Γ₁) (f : ExpDecaySchwartz I) :
    stageMonoCLM M I h (CompletedProjectiveTensor.tmul ℂ _ _ φ f) =
      CompletedProjectiveTensor.tmul ℂ _ _ (CompactSmoothSub.monoCLM h φ) f :=
  CompletedProjectiveTensor.map_tmul _ _ φ f

theorem stageMonoCLM_refl :
    stageMonoCLM M I (le_refl Γ) = ContinuousLinearMap.id ℂ (ModulatedStage M Γ I) :=
  CompletedProjectiveTensor.continuousLinearMap_ext fun φ f ↦ by
    rw [stageMonoCLM_tmul, ContinuousLinearMap.id_apply]
    have hφ : CompactSmoothSub.monoCLM (le_refl Γ) φ = φ :=
      DFunLike.ext _ _ fun x ↦ CompactSmoothSub.monoCLM_apply (le_refl Γ) φ x
    rw [hφ]

theorem stageMonoCLM_comp {Γ₁ Γ₂ Γ₃ : Subgroup (PontryaginDual M.ker)}
    [Group.FG Γ₁] [Group.FG Γ₂] [Group.FG Γ₃] (h₁₂ : Γ₁ ≤ Γ₂) (h₂₃ : Γ₂ ≤ Γ₃) :
    (stageMonoCLM M I h₂₃).comp (stageMonoCLM M I h₁₂) = stageMonoCLM M I (h₁₂.trans h₂₃) :=
  CompletedProjectiveTensor.continuousLinearMap_ext fun φ f ↦ by
    simp only [ContinuousLinearMap.comp_apply, stageMonoCLM_tmul]
    have hφ : CompactSmoothSub.monoCLM h₂₃ (CompactSmoothSub.monoCLM h₁₂ φ) =
        CompactSmoothSub.monoCLM (h₁₂.trans h₂₃) φ :=
      DFunLike.ext _ _ fun x ↦ by simp only [CompactSmoothSub.monoCLM_apply]
    rw [hφ]

theorem stageEvalCLM_stageMonoCLM [Nonempty I] {Γ₁ Γ₂ : Subgroup (PontryaginDual M.ker)}
    [Group.FG Γ₁] [Group.FG Γ₂] (h : Γ₁ ≤ Γ₂) (g : G) (u : ModulatedStage M Γ₁ I) :
    stageEvalCLM M Γ₂ I g (stageMonoCLM M I h u) = stageEvalCLM M Γ₁ I g u := by
  have heq : (stageEvalCLM M Γ₂ I g).comp (stageMonoCLM M I h) = stageEvalCLM M Γ₁ I g :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun φ f ↦ by
      simp only [ContinuousLinearMap.comp_apply, stageMonoCLM_tmul, stageEvalCLM_tmul,
        CompactSmoothSub.monoCLM_apply]
  exact DFunLike.congr_fun heq u

@[simp] theorem stageToFun_stageMonoCLM [Nonempty I] {Γ₁ Γ₂ : Subgroup (PontryaginDual M.ker)}
    [Group.FG Γ₁] [Group.FG Γ₂] (h : Γ₁ ≤ Γ₂) (u : ModulatedStage M Γ₁ I) (g : G) :
    stageToFun M Γ₂ I (stageMonoCLM M I h u) g = stageToFun M Γ₁ I u g :=
  stageEvalCLM_stageMonoCLM M I h g u

/-! ### Left-translation action on `ModulatedStage M Γ I` -/

/-- Left-translation operator by `g : G` on `ModulatedStage M Γ I`. -/
def stageLeftTranslateCLM (g : G) : ModulatedStage M Γ I →L[ℂ] ModulatedStage M Γ I :=
  CompletedProjectiveTensor.map
    (CompactSmoothSub.leftTranslateCLM (M.splitEquiv g).1)
    (ExpDecaySchwartz.leftTranslateCLM (M.splitEquiv g).2)

theorem stageLeftTranslateCLM_tmul (g : G)
    (h : CompactSmoothSub M.ker Γ) (f : ExpDecaySchwartz I) :
    stageLeftTranslateCLM M Γ I g (CompletedProjectiveTensor.tmul ℂ _ _ h f) =
      CompletedProjectiveTensor.tmul ℂ _ _
        (CompactSmoothSub.leftTranslateCLM (M.splitEquiv g).1 h)
        (ExpDecaySchwartz.leftTranslateCLM (M.splitEquiv g).2 f) :=
  CompletedProjectiveTensor.map_tmul _ _ h f

theorem stageLeftTranslateCLM_one :
    stageLeftTranslateCLM M Γ I 1 = ContinuousLinearMap.id ℂ (ModulatedStage M Γ I) := by
  rw [stageLeftTranslateCLM, map_one, Prod.fst_one, Prod.snd_one,
    CompactSmoothSub.leftTranslateCLM_one, ExpDecaySchwartz.leftTranslateCLM_one,
    CompletedProjectiveTensor.map_id]

theorem stageLeftTranslateCLM_mul (g₁ g₂ : G) :
    stageLeftTranslateCLM M Γ I (g₁ * g₂) =
      (stageLeftTranslateCLM M Γ I g₁).comp (stageLeftTranslateCLM M Γ I g₂) := by
  rw [stageLeftTranslateCLM, map_mul, Prod.fst_mul, Prod.snd_mul,
    CompactSmoothSub.leftTranslateCLM_mul, ExpDecaySchwartz.leftTranslateCLM_mul,
    CompletedProjectiveTensor.map_comp]
  rfl

/-- Left translation by `g : G` on `ModulatedStage M Γ I` as a continuous linear equivalence. -/
def stageLeftTranslateCLE (g : G) : ModulatedStage M Γ I ≃L[ℂ] ModulatedStage M Γ I :=
  ContinuousLinearEquiv.equivOfInverse
    (stageLeftTranslateCLM M Γ I g) (stageLeftTranslateCLM M Γ I g⁻¹)
    (fun u ↦ by
      rw [← ContinuousLinearMap.comp_apply, ← stageLeftTranslateCLM_mul, inv_mul_cancel,
        stageLeftTranslateCLM_one]; rfl)
    (fun u ↦ by
      rw [← ContinuousLinearMap.comp_apply, ← stageLeftTranslateCLM_mul, mul_inv_cancel,
        stageLeftTranslateCLM_one]; rfl)

@[simp] theorem stageLeftTranslateCLE_apply (g : G) (u : ModulatedStage M Γ I) :
    stageLeftTranslateCLE M Γ I g u = stageLeftTranslateCLM M Γ I g u := by rfl

@[simp] theorem stageLeftTranslateCLE_symm_apply (g : G) (u : ModulatedStage M Γ I) :
    (stageLeftTranslateCLE M Γ I g).symm u = stageLeftTranslateCLM M Γ I g⁻¹ u := by rfl

theorem stageLeftTranslateCLM_stageMonoCLM {Γ₁ Γ₂ : Subgroup (PontryaginDual M.ker)}
    [Group.FG Γ₁] [Group.FG Γ₂] (h : Γ₁ ≤ Γ₂) (g : G) (u : ModulatedStage M Γ₁ I) :
    stageLeftTranslateCLM M Γ₂ I g (stageMonoCLM M I h u) =
      stageMonoCLM M I h (stageLeftTranslateCLM M Γ₁ I g u) := by
  have heq : (stageLeftTranslateCLM M Γ₂ I g).comp (stageMonoCLM M I h) =
      (stageMonoCLM M I h).comp (stageLeftTranslateCLM M Γ₁ I g) :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun φ f ↦ by
      simp only [ContinuousLinearMap.comp_apply, stageMonoCLM_tmul, stageLeftTranslateCLM_tmul,
        CompactSmoothSub.leftTranslateCLM_monoCLM]
  exact DFunLike.congr_fun heq u

@[simp] theorem stageToFun_stageLeftTranslateCLM [Nonempty I] (g : G)
    (u : ModulatedStage M Γ I) (x : G) :
    stageToFun M Γ I (stageLeftTranslateCLM M Γ I g u) x =
      leftTranslate g (stageToFun M Γ I u) x := by
  have heq : (stageEvalCLM M Γ I x).comp (stageLeftTranslateCLM M Γ I g) =
      stageEvalCLM M Γ I (g⁻¹ * x) :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun h f ↦ by
      simp only [ContinuousLinearMap.comp_apply, stageLeftTranslateCLM_tmul, stageEvalCLM_tmul,
        CompactSmoothSub.leftTranslateCLM_apply, ExpDecaySchwartz.leftTranslateCLM_apply,
        map_mul, map_inv, Prod.fst_mul, Prod.fst_inv, Prod.snd_mul, Prod.snd_inv]
  exact DFunLike.congr_fun heq u

private lemma compactSmoothSub_seminorm_leftTranslate (k₀ : M.ker) (d : ℕ)
    (h : CompactSmoothSub M.ker Γ) :
    CompactSmoothSub.seminorm d (CompactSmoothSub.leftTranslateCLM k₀ h) =
      CompactSmoothSub.seminorm d h := by
  have h1 : (CompactSmoothSub.leftTranslateCLM k₀ h).coeff =
      RapidDecaySeq.charMulCLM k₀ h.coeff := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      compactInvFourierCLE_apply] using
      congrArg (fun T : CompactSmoothSub M.ker Γ →L[ℂ] RapidDecaySeq Γ ↦ T h)
        (compactInvFourierCLE_leftTranslateCLM_eq (K := M.ker) (Γ := Γ) k₀)
  change RapidDecaySeq.seminorm d (CompactSmoothSub.leftTranslateCLM k₀ h).coeff =
    RapidDecaySeq.seminorm d h.coeff
  rw [h1, RapidDecaySeq.seminorm_charMulCLM]

private lemma compactSmoothSub_seminorm_uniform_bound
    (p : Seminorm ℂ (CompactSmoothSub M.ker Γ)) (hp : Continuous p) :
    ∃ p' : Seminorm ℂ (CompactSmoothSub M.ker Γ), Continuous p' ∧
      ∀ (k₀ : M.ker) (h : CompactSmoothSub M.ker Γ),
        p (CompactSmoothSub.leftTranslateCLM k₀ h) ≤ p' h := by
  obtain ⟨s, C, -, hp_le⟩ :=
    Seminorm.bound_of_continuous (CompactSmoothSub.withSeminorms (K := M.ker) (Γ := Γ)) p hp
  refine ⟨C • s.sup (CompactSmoothSub.seminorm (K := M.ker) (Γ := Γ)),
    (continuous_const_smul C).comp (continuous_finset_sup_seminorm s _ fun d _ ↦
      (CompactSmoothSub.withSeminorms (K := M.ker) (Γ := Γ)).continuous_seminorm d),
    fun k₀ h ↦ (hp_le _).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ C.coe_nonneg
  refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun d hd ↦ ?_
  rw [compactSmoothSub_seminorm_leftTranslate]
  exact Seminorm.le_def.mp
    (Finset.le_sup (f := CompactSmoothSub.seminorm (K := M.ker) (Γ := Γ)) hd) h

private lemma expDecaySchwartz_seminorm_uniform_bound
    (q : Seminorm ℂ (ExpDecaySchwartz I)) (hq : Continuous q) {R : ℝ} (hR : 0 ≤ R) :
    ∃ q' : Seminorm ℂ (ExpDecaySchwartz I), Continuous q' ∧
      ∀ (t₀ : ℝ≥0ˣ), |Real.log ((t₀ : ℝ≥0) : ℝ)| ≤ R →
        ∀ f : ExpDecaySchwartz I, q (ExpDecaySchwartz.leftTranslateCLM t₀ f) ≤ q' f := by
  obtain ⟨s, C, -, hq_le⟩ :=
    Seminorm.bound_of_continuous (ExpDecaySchwartz.withSeminorms I) q hq
  let B : I × ℕ × ℕ → ℝ := fun idx ↦ Real.exp (|idx.1.1| * R) * (1 + R) ^ idx.2.1
  let Q : I × ℕ × ℕ → Seminorm ℂ (ExpDecaySchwartz I) := fun idx ↦
    (B idx).toNNReal •
      (Finset.range (idx.2.1 + 1)).sup (fun j ↦ ExpDecaySchwartz.seminorm idx.1 j idx.2.2)
  have hQ_cont : ∀ idx, Continuous (Q idx) := fun idx ↦
    (continuous_const_smul _).comp (continuous_finset_sup_seminorm _ _ fun j _ ↦
      (ExpDecaySchwartz.withSeminorms I).continuous_seminorm (idx.1, j, idx.2.2))
  refine ⟨C • s.sup Q, (continuous_const_smul C).comp
    (continuous_finset_sup_seminorm s Q fun idx _ ↦ hQ_cont idx), fun t₀ ht₀ f ↦ ?_⟩
  refine (hq_le _).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun idx hidx ↦ ?_
  have hB_nn : 0 ≤ B idx := by positivity
  have hexp_le : Real.exp (idx.1.1 * Real.log ((t₀ : ℝ≥0) : ℝ)) *
      (1 + |Real.log ((t₀ : ℝ≥0) : ℝ)|) ^ idx.2.1 ≤ B idx := by
    have h1 : idx.1.1 * Real.log ((t₀ : ℝ≥0) : ℝ) ≤ |idx.1.1| * R :=
      (le_abs_self _).trans <| by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht₀ (abs_nonneg _)
    exact mul_le_mul (Real.exp_le_exp.mpr h1)
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (Real.exp_nonneg _)
  have hstep := (ExpDecaySchwartz.seminorm_leftTranslateCLM_le idx.1 idx.2.1 idx.2.2 t₀ f).trans
    (mul_le_mul_of_nonneg_right hexp_le (apply_nonneg _ _))
  exact hstep.trans <| by
    have hQle := Seminorm.le_def.mp (Finset.le_sup (f := Q) hidx) f
    simpa only [Q, smul_apply, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ hB_nn] using hQle

private lemma stage_withSeminorms :
    WithSeminorms (fun pq :
      {p : Seminorm ℂ (CompactSmoothSub M.ker Γ) // Continuous p} ×
      {q : Seminorm ℂ (ExpDecaySchwartz I) // Continuous q} ↦
      CompletedProjectiveTensor.seminorm pq.1.2 pq.2.2) :=
  (ProjectiveTensor.withSeminorms (𝕜 := ℂ) (E := CompactSmoothSub M.ker Γ)
    (F := ExpDecaySchwartz I)).completion

/-- Uniform equicontinuity of `stageLeftTranslateCLM M Γ I g` over every norm-bounded subset
`{g : G | |log (M.realNorm g)| ≤ R}` for any continuous seminorm `q` on `ModulatedStage M Γ I`. -/
theorem stageLeftTranslateCLM_seminorm_uniform_bound
    (q : Seminorm ℂ (ModulatedStage M Γ I)) (hq : Continuous q) {R : ℝ} (hR : 0 ≤ R) :
    ∃ q' : Seminorm ℂ (ModulatedStage M Γ I), Continuous q' ∧
      ∀ g : G, |Real.log (M.realNorm g)| ≤ R →
        ∀ u : ModulatedStage M Γ I, q (stageLeftTranslateCLM M Γ I g u) ≤ q' u := by
  obtain ⟨s, C, -, hq_le⟩ := Seminorm.bound_of_continuous (stage_withSeminorms M Γ I) q hq
  let Q : {p : Seminorm ℂ (CompactSmoothSub M.ker Γ) // Continuous p} ×
      {q : Seminorm ℂ (ExpDecaySchwartz I) // Continuous q} →
      Seminorm ℂ (ModulatedStage M Γ I) := fun pq ↦
    let hp' := compactSmoothSub_seminorm_uniform_bound M Γ pq.1.1 pq.1.2
    let hq' := expDecaySchwartz_seminorm_uniform_bound I pq.2.1 pq.2.2 hR
    CompletedProjectiveTensor.seminorm hp'.choose_spec.1 hq'.choose_spec.1
  have hQ_cont : ∀ pq, Continuous (Q pq) := fun pq ↦
    CompletedProjectiveTensor.continuous_seminorm _ _
  refine ⟨C • s.sup Q, (continuous_const_smul C).comp
    (continuous_finset_sup_seminorm s Q fun pq _ ↦ hQ_cont pq), fun g hg u ↦ ?_⟩
  refine (hq_le _).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
  refine Seminorm.finset_sup_apply_le (apply_nonneg _ _) fun pq hpq ↦ ?_
  have hp' := compactSmoothSub_seminorm_uniform_bound M Γ pq.1.1 pq.1.2
  have hq' := expDecaySchwartz_seminorm_uniform_bound I pq.2.1 pq.2.2 hR
  have hlog : Real.log (((M.splitEquiv g).2 : ℝ≥0) : ℝ) = Real.log (M.realNorm g) := by
    rw [M.splitEquiv_snd, M.realNorm_def]
  have hmap := completedProjectiveTensor_seminorm_map_le
    hp'.choose_spec.1 pq.1.2 hq'.choose_spec.1 pq.2.2
    (CompactSmoothSub.leftTranslateCLM (M.splitEquiv g).1)
    (ExpDecaySchwartz.leftTranslateCLM (M.splitEquiv g).2)
    (C₁ := 1) (C₂ := 1)
    (fun h ↦ by rw [one_mul]; exact hp'.choose_spec.2 (M.splitEquiv g).1 h)
    (fun f ↦ by rw [one_mul]; exact hq'.choose_spec.2 (M.splitEquiv g).2 (by rwa [hlog]) f) u
  rw [one_mul, one_mul] at hmap
  exact hmap.trans (Seminorm.le_def.mp (Finset.le_sup (f := Q) hpq) u)

private lemma continuous_stageLeftTranslate_tmul
    (h : CompactSmoothSub M.ker Γ) (f : ExpDecaySchwartz I) :
    Continuous (fun g : G ↦
      stageLeftTranslateCLM M Γ I g (CompletedProjectiveTensor.tmul ℂ _ _ h f)) := by
  simp_rw [stageLeftTranslateCLM_tmul]
  have hp1 : Continuous (fun g : G ↦ ((M.splitEquiv g).1, h)) :=
    (continuous_fst.comp M.splitEquiv.continuous).prodMk continuous_const
  have h1 : Continuous (fun g : G ↦ CompactSmoothSub.leftTranslateCLM (M.splitEquiv g).1 h) := by
    have hcomp := (CompactSmoothSub.continuous_leftTranslate (K := M.ker) (Γ := Γ)).comp hp1
    simpa only [Function.comp_def] using hcomp
  have hp2 : Continuous (fun g : G ↦ ((M.splitEquiv g).2, f)) :=
    (continuous_snd.comp M.splitEquiv.continuous).prodMk continuous_const
  have h2 : Continuous (fun g : G ↦ ExpDecaySchwartz.leftTranslateCLM (M.splitEquiv g).2 f) := by
    have hcomp := (ExpDecaySchwartz.continuous_leftTranslate (I := I)).comp hp2
    simpa only [Function.comp_def] using hcomp
  have htmul : Continuous (fun p : CompactSmoothSub M.ker Γ × ExpDecaySchwartz I ↦
      CompletedProjectiveTensor.tmul ℂ (CompactSmoothSub M.ker Γ) (ExpDecaySchwartz I) p.1 p.2) :=
    UniformSpace.Completion.continuous_coe _ |>.comp
      (ProjectiveTensor.continuous_tmul (𝕜 := ℂ) (E := CompactSmoothSub M.ker Γ)
        (F := ExpDecaySchwartz I))
  have hcomp := htmul.comp (h1.prodMk h2)
  simpa only [Function.comp_def] using hcomp

private lemma continuous_stageLeftTranslate_coe
    (z : ProjectiveTensor ℂ (CompactSmoothSub M.ker Γ) (ExpDecaySchwartz I)) :
    Continuous (fun g : G ↦ stageLeftTranslateCLM M Γ I g (z : ModulatedStage M Γ I)) := by
  rcases z with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul h f =>
    exact continuous_stageLeftTranslate_tmul M Γ I h f
  | add t₁ t₂ ht₁ ht₂ =>
    have hadd (g : G) :
        stageLeftTranslateCLM M Γ I g
          ((ProjectiveTensor.mk (t₁ + t₂) :
            ProjectiveTensor ℂ (CompactSmoothSub M.ker Γ) (ExpDecaySchwartz I)) :
            ModulatedStage M Γ I) =
          stageLeftTranslateCLM M Γ I g
            ((ProjectiveTensor.mk t₁ :
              ProjectiveTensor ℂ (CompactSmoothSub M.ker Γ) (ExpDecaySchwartz I)) :
              ModulatedStage M Γ I) +
          stageLeftTranslateCLM M Γ I g
            ((ProjectiveTensor.mk t₂ :
              ProjectiveTensor ℂ (CompactSmoothSub M.ker Γ) (ExpDecaySchwartz I)) :
              ModulatedStage M Γ I) := by
      rw [ProjectiveTensor.mk_add, UniformSpace.Completion.coe_add, map_add]
    simp_rw [hadd]
    exact ht₁.add ht₂

/-- The left-translation action `G × ModulatedStage M Γ I → ModulatedStage M Γ I` is jointly
continuous. -/
theorem continuous_stageLeftTranslate :
    Continuous (fun p : G × ModulatedStage M Γ I ↦ stageLeftTranslateCLM M Γ I p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr fun ⟨g₀, u₀⟩ ↦
    ((stage_withSeminorms M Γ I).tendsto_nhds
      (fun p : G × ModulatedStage M Γ I ↦ stageLeftTranslateCLM M Γ I p.1 p.2)
      (stageLeftTranslateCLM M Γ I g₀ u₀)).mpr fun pq ε hε ↦ ?_
  set r := CompletedProjectiveTensor.seminorm pq.1.2 pq.2.2
  set R : ℝ := |Real.log (M.realNorm g₀)| + 1
  have hR : 0 ≤ R := by positivity
  obtain ⟨r', hr'_cont, hr'_bound⟩ :=
    stageLeftTranslateCLM_seminorm_uniform_bound M Γ I r
      (CompletedProjectiveTensor.continuous_seminorm pq.1.2 pq.2.2) hR
  have hlog_cont : Continuous (fun g : G ↦ Real.log (M.realNorm g)) :=
    Real.continuousOn_log.comp_continuous M.continuous_realNorm M.realNorm_ne_zero
  have hnear_g : ∀ᶠ g : G in 𝓝 g₀, |Real.log (M.realNorm g)| ≤ R := by
    have hlt : ∀ᶠ g : G in 𝓝 g₀, |Real.log (M.realNorm g) - Real.log (M.realNorm g₀)| < 1 :=
      Metric.tendsto_nhds.mp (hlog_cont.tendsto g₀) 1 zero_lt_one
    filter_upwards [hlt] with g hg
    linarith [abs_sub_abs_le_abs_sub (Real.log (M.realNorm g)) (Real.log (M.realNorm g₀))]
  have hg₀_le : |Real.log (M.realNorm g₀)| ≤ R := by linarith
  have hdense : DenseRange
      ((↑) : ProjectiveTensor ℂ (CompactSmoothSub M.ker Γ) (ExpDecaySchwartz I) →
        ModulatedStage M Γ I) := UniformSpace.Completion.denseRange_coe
  have hopen : IsOpen {u : ModulatedStage M Γ I | r' (u - u₀) < ε / 4} :=
    isOpen_lt (hr'_cont.comp (continuous_id.sub continuous_const)) continuous_const
  have hmem : u₀ ∈ {u : ModulatedStage M Γ I | r' (u - u₀) < ε / 4} := by
    simp only [mem_ofPred_eq, sub_self, map_zero, Nat.ofNat_pos, div_pos_iff_of_pos_right]
    exact hε
  obtain ⟨z, hz⟩ := hdense.exists_mem_open hopen ⟨u₀, hmem⟩
  have hz_bound : r' ((z : ModulatedStage M Γ I) - u₀) < ε / 4 := hz
  have hcont_z := continuous_stageLeftTranslate_coe M Γ I z
  have htz : ∀ᶠ g : G in 𝓝 g₀,
      r (stageLeftTranslateCLM M Γ I g (z : ModulatedStage M Γ I) -
        stageLeftTranslateCLM M Γ I g₀ (z : ModulatedStage M Γ I)) < ε / 4 := by
    have hsub : Continuous (fun g : G ↦
        stageLeftTranslateCLM M Γ I g (z : ModulatedStage M Γ I) -
          stageLeftTranslateCLM M Γ I g₀ (z : ModulatedStage M Γ I)) :=
      hcont_z.sub continuous_const
    have h0 := ((CompletedProjectiveTensor.continuous_seminorm pq.1.2 pq.2.2).comp hsub).tendsto g₀
    rw [Function.comp_apply, sub_self, map_zero] at h0
    exact h0.eventually (Iio_mem_nhds (by positivity))
  have hu_near : ∀ᶠ u : ModulatedStage M Γ I in 𝓝 u₀, r' (u - u₀) < ε / 4 := by
    have hsub_u : Continuous (fun u : ModulatedStage M Γ I ↦ u - u₀) :=
      continuous_id.sub continuous_const
    have h0 := (hr'_cont.comp hsub_u).tendsto u₀
    rw [Function.comp_apply, sub_self, map_zero] at h0
    exact h0.eventually (Iio_mem_nhds (by positivity))
  rw [nhds_prod_eq]
  filter_upwards [(hnear_g.and htz).prod_mk hu_near] with ⟨g, u⟩ ⟨⟨hgR, hgz⟩, hu⟩
  set T := stageLeftTranslateCLM M Γ I
  have hdecomp : T g u - T g₀ u₀ =
      T g (u - u₀) + T g (u₀ - (z : ModulatedStage M Γ I)) +
      (T g (z : ModulatedStage M Γ I) - T g₀ (z : ModulatedStage M Γ I)) +
      T g₀ ((z : ModulatedStage M Γ I) - u₀) := by
    simp only [map_sub]; abel
  have h1 : r (T g (u - u₀)) < ε / 4 := (hr'_bound g hgR (u - u₀)).trans_lt hu
  have h2 : r (T g (u₀ - (z : ModulatedStage M Γ I))) < ε / 4 := by
    refine (hr'_bound g hgR _).trans_lt ?_
    rwa [show u₀ - (z : ModulatedStage M Γ I) = -((z : ModulatedStage M Γ I) - u₀) by abel,
      map_neg_eq_map]
  have h4 : r (T g₀ ((z : ModulatedStage M Γ I) - u₀)) < ε / 4 :=
    (hr'_bound g₀ hg₀_le _).trans_lt hz_bound
  have htri1 := map_add_le_add r
    (T g (u - u₀) + T g (u₀ - (z : ModulatedStage M Γ I)) +
      (T g (z : ModulatedStage M Γ I) - T g₀ (z : ModulatedStage M Γ I)))
    (T g₀ ((z : ModulatedStage M Γ I) - u₀))
  have htri2 := map_add_le_add r
    (T g (u - u₀) + T g (u₀ - (z : ModulatedStage M Γ I)))
    (T g (z : ModulatedStage M Γ I) - T g₀ (z : ModulatedStage M Γ I))
  have htri3 := map_add_le_add r
    (T g (u - u₀)) (T g (u₀ - (z : ModulatedStage M Γ I)))
  rw [hdecomp]
  linarith

/-- Every stage element `u : ModulatedStage M Γ I` defines a continuous function on `G`. -/
theorem continuous_stageToFun [Nonempty I] (u : ModulatedStage M Γ I) :
    Continuous (stageToFun M Γ I u) := by
  have heq : stageToFun M Γ I u =
      fun g : G ↦ stageEvalCLM M Γ I 1 (stageLeftTranslateCLM M Γ I g⁻¹ u) := by
    funext g
    have h1 := stageToFun_stageLeftTranslateCLM M Γ I g⁻¹ u 1
    rw [leftTranslate_apply, inv_inv, mul_one] at h1
    exact h1.symm
  rw [heq]
  have hpair : Continuous (fun g : G ↦ (g⁻¹, u)) := continuous_inv.prodMk continuous_const
  have htr : Continuous (fun g : G ↦ stageLeftTranslateCLM M Γ I g⁻¹ u) := by
    have hcomp := (continuous_stageLeftTranslate M Γ I).comp hpair
    simpa only [Function.comp_def] using hcomp
  have heval := (stageEvalCLM M Γ I 1).continuous.comp htr
  simpa only [Function.comp_def] using heval

/-! ### Spectral `ω`-isotypic projectors on `ModulatedStage M Γ I` -/

/-- The spectral `ω`-isotypic projector on `ModulatedStage M Γ I`. -/
def stageIsotypicProjCLM (ω : PontryaginDual M.ker) :
    ModulatedStage M Γ I →L[ℂ] ModulatedStage M Γ I :=
  CompletedProjectiveTensor.map
    (CompactSmoothSub.isotypicProjCLM ω)
    (ContinuousLinearMap.id ℂ (ExpDecaySchwartz I))

theorem stageIsotypicProjCLM_tmul (ω : PontryaginDual M.ker)
    (h : CompactSmoothSub M.ker Γ) (f : ExpDecaySchwartz I) :
    stageIsotypicProjCLM M Γ I ω (CompletedProjectiveTensor.tmul ℂ _ _ h f) =
      CompletedProjectiveTensor.tmul ℂ _ _ (CompactSmoothSub.isotypicProjCLM ω h) f :=
  CompletedProjectiveTensor.map_tmul _ _ h f

theorem stageIsotypicProjCLM_idem (ω : PontryaginDual M.ker) (u : ModulatedStage M Γ I) :
    stageIsotypicProjCLM M Γ I ω (stageIsotypicProjCLM M Γ I ω u) =
      stageIsotypicProjCLM M Γ I ω u := by
  have heq : (stageIsotypicProjCLM M Γ I ω).comp (stageIsotypicProjCLM M Γ I ω) =
      stageIsotypicProjCLM M Γ I ω :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun h f ↦ by
      simp only [ContinuousLinearMap.comp_apply, stageIsotypicProjCLM_tmul,
        CompactSmoothSub.isotypicProjCLM_idem]
  exact DFunLike.congr_fun heq u

theorem stageIsotypicProjCLM_comp_of_ne {ω₁ ω₂ : PontryaginDual M.ker} (hne : ω₁ ≠ ω₂)
    (u : ModulatedStage M Γ I) :
    stageIsotypicProjCLM M Γ I ω₁ (stageIsotypicProjCLM M Γ I ω₂ u) = 0 := by
  have heq : (stageIsotypicProjCLM M Γ I ω₁).comp (stageIsotypicProjCLM M Γ I ω₂) = 0 :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun h f ↦ by
      simp only [ContinuousLinearMap.comp_apply, stageIsotypicProjCLM_tmul,
        CompactSmoothSub.isotypicProjCLM_comp_of_ne hne, map_zero, LinearMap.zero_apply,
        zero_apply]
  exact DFunLike.congr_fun heq u

theorem stageIsotypicProjCLM_stageMonoCLM {Γ₁ Γ₂ : Subgroup (PontryaginDual M.ker)}
    [Group.FG Γ₁] [Group.FG Γ₂] (h : Γ₁ ≤ Γ₂) (ω : PontryaginDual M.ker)
    (u : ModulatedStage M Γ₁ I) :
    stageIsotypicProjCLM M Γ₂ I ω (stageMonoCLM M I h u) =
      stageMonoCLM M I h (stageIsotypicProjCLM M Γ₁ I ω u) := by
  have heq : (stageIsotypicProjCLM M Γ₂ I ω).comp (stageMonoCLM M I h) =
      (stageMonoCLM M I h).comp (stageIsotypicProjCLM M Γ₁ I ω) :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun φ f ↦ by
      simp only [ContinuousLinearMap.comp_apply, stageMonoCLM_tmul, stageIsotypicProjCLM_tmul,
        CompactSmoothSub.isotypicProjCLM_monoCLM]
  exact DFunLike.congr_fun heq u

theorem stageIsotypicProjCLM_leftTranslate_ker (ω : PontryaginDual M.ker) (k : M.ker)
    (u : ModulatedStage M Γ I) :
    stageLeftTranslateCLM M Γ I (k : G) (stageIsotypicProjCLM M Γ I ω u) =
      (ω k : ℂ) • stageIsotypicProjCLM M Γ I ω u := by
  have hsplit : M.splitEquiv (k : G) = (k, 1) := by
    apply Prod.ext
    · apply Subtype.ext
      rw [M.coe_splitEquiv_fst, M.mem_ker_iff.mp k.2, map_one, inv_one, mul_one]
    · rw [M.splitEquiv_snd, M.mem_ker_iff.mp k.2]
  have heq : (stageLeftTranslateCLM M Γ I (k : G)).comp (stageIsotypicProjCLM M Γ I ω) =
      (ω k : ℂ) • stageIsotypicProjCLM M Γ I ω :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun h f ↦ by
      simp only [ContinuousLinearMap.comp_apply, stageIsotypicProjCLM_tmul,
        stageLeftTranslateCLM_tmul, hsplit, ExpDecaySchwartz.leftTranslateCLM_one,
        ContinuousLinearMap.id_apply, CompactSmoothSub.isotypicProjCLM_leftTranslateCLM,
        smul_apply, map_smul, LinearMap.smul_apply]
  exact DFunLike.congr_fun heq u

/-- Pointwise agreement of `stageIsotypicProjCLM M Γ I ω` with the Haar-averaging projector
`M.isotypicProj ω` on `G`. -/
theorem stageToFun_stageIsotypicProjCLM [MeasurableSpace G] [BorelSpace G] [Nonempty I]
    (ω : PontryaginDual M.ker) (u : ModulatedStage M Γ I) (x : G) :
    stageToFun M Γ I (stageIsotypicProjCLM M Γ I ω u) x =
      M.isotypicProj ω (stageToFun M Γ I u) x := by
  have hint (w : ModulatedStage M Γ I) :
      Integrable (fun k : M.ker ↦ (ω k : ℂ) * stageToFun M Γ I w ((k : G) * x)) M.kerHaar := by
    have hcont : Continuous (fun k : M.ker ↦ (ω k : ℂ) * stageToFun M Γ I w ((k : G) * x)) :=
      (continuous_subtype_val.comp ω.continuous).mul
        ((continuous_stageToFun M Γ I w).comp (continuous_subtype_val.mul continuous_const))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨d, C, hC0, hbound⟩ := norm_stageEvalCLM_le M Γ I (Classical.arbitrary I)
  set a : I := Classical.arbitrary I
  set q := CompletedProjectiveTensor.seminorm
    ((CompactSmoothSub.withSeminorms (K := M.ker) (Γ := Γ)).continuous_seminorm d)
    ((ExpDecaySchwartz.withSeminorms I).continuous_seminorm (a, 0, 0))
  set K₀ : ℝ := C * Real.exp (-(a.1 * Real.log (M.realNorm x)))
  have hK₀ : 0 ≤ K₀ := mul_nonneg hC0 (Real.exp_nonneg _)
  let rhsLM : ModulatedStage M Γ I →ₗ[ℂ] ℂ :=
    { toFun := fun w ↦ M.isotypicProj ω (stageToFun M Γ I w) x
      map_add' := fun w₁ w₂ ↦ by
        simp only [M.isotypicProj_def, stageToFun_add, mul_add]
        exact integral_add (hint w₁) (hint w₂)
      map_smul' := fun c w ↦ by
        simp only [M.isotypicProj_def, stageToFun_smul, RingHom.id_apply, smul_eq_mul]
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun k ↦ by ring) }
  have hrhs_le (w : ModulatedStage M Γ I) : ‖rhsLM w‖ ≤ K₀ * q w := by
    calc ‖M.isotypicProj ω (stageToFun M Γ I w) x‖
        ≤ ∫ k : M.ker, ‖(ω k : ℂ) * stageToFun M Γ I w ((k : G) * x)‖ ∂M.kerHaar :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _k : M.ker, K₀ * q w ∂M.kerHaar := by
          refine integral_mono (hint w).norm (integrable_const _) fun k ↦ ?_
          rw [norm_mul, Circle.norm_coe, one_mul]
          have hnorm : M.realNorm ((k : G) * x) = M.realNorm x := by
            rw [M.realNorm_mul, (M.realNorm_eq_one_iff_mem_ker (k : G)).mpr k.2, one_mul]
          simpa only [stageToFun, hnorm, K₀] using hbound ((k : G) * x) w
      _ = K₀ * q w := by simp
  let rhsCLM : ModulatedStage M Γ I →L[ℂ] ℂ :=
    { __ := rhsLM
      cont := (stage_withSeminorms M Γ I).continuous_normedSpace_rng ℂ rhsLM
        ⟨{(⟨CompactSmoothSub.seminorm d,
             (CompactSmoothSub.withSeminorms (K := M.ker) (Γ := Γ)).continuous_seminorm d⟩,
           ⟨ExpDecaySchwartz.seminorm a 0 0,
             (ExpDecaySchwartz.withSeminorms I).continuous_seminorm (a, 0, 0)⟩)},
          K₀.toNNReal, fun w ↦ by
            simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton,
              smul_apply, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hK₀]
            exact hrhs_le w⟩ }
  have heq : (stageEvalCLM M Γ I x).comp (stageIsotypicProjCLM M Γ I ω) = rhsCLM :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun h f ↦ by
      simp only [ContinuousLinearMap.comp_apply, stageIsotypicProjCLM_tmul, stageEvalCLM_tmul]
      change CompactSmoothSub.isotypicProjCLM ω h (M.splitEquiv x).1 * f (M.splitEquiv x).2 =
        ∫ k : M.ker, (ω k : ℂ) *
          stageToFun M Γ I (CompletedProjectiveTensor.tmul ℂ _ _ h f) ((k : G) * x) ∂M.kerHaar
      rw [CompactSmoothSub.isotypicProjCLM_apply_eq_integral M.kerHaar ω h (M.splitEquiv x).1,
        ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun k ↦ ?_)
      have hsplit : M.splitEquiv ((k : G) * x) = (k * (M.splitEquiv x).1, (M.splitEquiv x).2) := by
        rw [map_mul]
        have hk : M.splitEquiv (k : G) = (k, 1) := by
          apply Prod.ext
          · apply Subtype.ext
            rw [M.coe_splitEquiv_fst, M.mem_ker_iff.mp k.2, map_one, inv_one, mul_one]
          · rw [M.splitEquiv_snd, M.mem_ker_iff.mp k.2]
        rw [hk, Prod.mk_mul_mk, one_mul]
      dsimp only
      rw [stageToFun_tmul, hsplit, mul_assoc]
  exact DFunLike.congr_fun heq u

end StageBasics

/-! ### Stage Fourier–Mellin isomorphism, Grothendieck series, and injectivity -/

section StageFourierMellin

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : ModulatedGroup G)
variable (Γ : Subgroup (PontryaginDual M.ker)) [Group.FG Γ]
variable (I : Set ℝ)

/-- Stage-level Fourier–Mellin topological linear isomorphism
`C^∞_Γ(M.ker) ⊗̂_π S_I(ℝ>0) ≃L[ℂ] S(Γ) ⊗̂_π AS(ℂ_I)` equal to `F̌_{G¹} ⊗̂ M_I`. -/
def stageFourierMellinCLE (hI_open : IsOpen I) (hI_conv : Convex ℝ I) [Nonempty I] :
    ModulatedStage M Γ I ≃L[ℂ]
      CompletedProjectiveTensor ℂ (RapidDecaySeq Γ) (AnalyticRapidDecay I) :=
  completedProjectiveTensorCongr
    (compactInvFourierCLE M.ker Γ)
    (mellinCLE I hI_open hI_conv (Set.nonempty_coe_sort.mp inferInstance))

theorem stageFourierMellinCLE_tmul (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    [Nonempty I] (h : CompactSmoothSub M.ker Γ) (f : ExpDecaySchwartz I) :
    stageFourierMellinCLE M Γ I hI_open hI_conv
        (CompletedProjectiveTensor.tmul ℂ _ _ h f) =
      CompletedProjectiveTensor.tmul ℂ _ _
        (compactInvFourierCLE M.ker Γ h)
        (mellinCLE I hI_open hI_conv (Set.nonempty_coe_sort.mp inferInstance) f) :=
  completedProjectiveTensorCongr_tmul _ _ h f

private lemma compactInvFourierCLE_monoCLM {Γ₁ Γ₂ : Subgroup (PontryaginDual M.ker)}
    [Group.FG Γ₁] [Group.FG Γ₂] (h : Γ₁ ≤ Γ₂) (φ : CompactSmoothSub M.ker Γ₁) :
    compactInvFourierCLE M.ker Γ₂ (CompactSmoothSub.monoCLM h φ) =
      RapidDecaySeq.extendByZeroCLM h (compactInvFourierCLE M.ker Γ₁ φ) := by
  let _ : MeasurableSpace M.ker := borel M.ker
  have _ : BorelSpace M.ker := ⟨rfl⟩
  let μ : Measure M.ker := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts M.ker)
  have _ : IsProbabilityMeasure μ :=
    ⟨by simpa [TopologicalSpace.PositiveCompacts.coe_top] using
      Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts M.ker))⟩
  refine DFunLike.ext _ _ fun γ ↦ ?_
  rw [compactInvFourierCLE_apply_eq_integral M.ker Γ₂ μ (CompactSmoothSub.monoCLM h φ) γ]
  simp_rw [CompactSmoothSub.monoCLM_apply]
  by_cases hγ : γ.1 ∈ Γ₁
  · have h1 := RapidDecaySeq.extendByZeroCLM_apply_mem h (compactInvFourierCLE M.ker Γ₁ φ)
      ⟨γ.1, hγ⟩
    have h2 : (⟨γ.1, h hγ⟩ : Γ₂) = γ := Subtype.ext rfl
    rw [h2] at h1
    rw [h1, compactInvFourierCLE_apply_eq_integral M.ker Γ₁ μ φ ⟨γ.1, hγ⟩]
  · rw [RapidDecaySeq.extendByZeroCLM_apply_notMem h _ hγ,
      integral_mul_char_eq_zero_of_notMem M.ker Γ₁ μ φ hγ]

theorem stageFourierMellinCLE_stageMonoCLM {Γ₁ Γ₂ : Subgroup (PontryaginDual M.ker)}
    [Group.FG Γ₁] [Group.FG Γ₂] (h : Γ₁ ≤ Γ₂) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    [Nonempty I] (u : ModulatedStage M Γ₁ I) :
    stageFourierMellinCLE M Γ₂ I hI_open hI_conv (stageMonoCLM M I h u) =
      CompletedProjectiveTensor.map (RapidDecaySeq.extendByZeroCLM h)
        (ContinuousLinearMap.id ℂ (AnalyticRapidDecay I))
        (stageFourierMellinCLE M Γ₁ I hI_open hI_conv u) := by
  have heq : (stageFourierMellinCLE M Γ₂ I hI_open hI_conv).toContinuousLinearMap.comp
        (stageMonoCLM M I h) =
      (CompletedProjectiveTensor.map (RapidDecaySeq.extendByZeroCLM h)
        (ContinuousLinearMap.id ℂ (AnalyticRapidDecay I))).comp
        (stageFourierMellinCLE M Γ₁ I hI_open hI_conv).toContinuousLinearMap :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun φ f ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        stageMonoCLM_tmul, stageFourierMellinCLE_tmul, CompletedProjectiveTensor.map_tmul,
        ContinuousLinearMap.id_apply]
      rw [compactInvFourierCLE_monoCLM M h φ]
  exact DFunLike.congr_fun heq u

theorem stageFourierMellinCLE_stageLeftTranslateCLM (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    [Nonempty I] (g : G) (u : ModulatedStage M Γ I) :
    stageFourierMellinCLE M Γ I hI_open hI_conv (stageLeftTranslateCLM M Γ I g u) =
      CompletedProjectiveTensor.map
        (RapidDecaySeq.charMulCLM (M.splitEquiv g).1)
        (AnalyticRapidDecay.charMulCLM (M.splitEquiv g).2)
        (stageFourierMellinCLE M Γ I hI_open hI_conv u) := by
  have heq : (stageFourierMellinCLE M Γ I hI_open hI_conv).toContinuousLinearMap.comp
        (stageLeftTranslateCLM M Γ I g) =
      (CompletedProjectiveTensor.map
        (RapidDecaySeq.charMulCLM (M.splitEquiv g).1)
        (AnalyticRapidDecay.charMulCLM (M.splitEquiv g).2)).comp
        (stageFourierMellinCLE M Γ I hI_open hI_conv).toContinuousLinearMap :=
    CompletedProjectiveTensor.continuousLinearMap_ext fun h f ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        stageLeftTranslateCLM_tmul, stageFourierMellinCLE_tmul, CompletedProjectiveTensor.map_tmul]
      have h1 :
          compactInvFourierCLE M.ker Γ
              (CompactSmoothSub.leftTranslateCLM (M.splitEquiv g).1 h) =
            RapidDecaySeq.charMulCLM (M.splitEquiv g).1 (compactInvFourierCLE M.ker Γ h) := by
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using
          congrArg (fun T : CompactSmoothSub M.ker Γ →L[ℂ] RapidDecaySeq Γ ↦ T h)
            (compactInvFourierCLE_leftTranslateCLM_eq (K := M.ker) (Γ := Γ) (M.splitEquiv g).1)
      have h2 : mellinCLE I hI_open hI_conv (Set.nonempty_coe_sort.mp inferInstance)
            (ExpDecaySchwartz.leftTranslateCLM (M.splitEquiv g).2 f) =
          AnalyticRapidDecay.charMulCLM (M.splitEquiv g).2
            (mellinCLE I hI_open hI_conv (Set.nonempty_coe_sort.mp inferInstance) f) := by
        rw [mellinCLE_apply, mellinCLE_apply]
        exact mellinCLM_leftTranslate hI_open hI_conv (Set.nonempty_coe_sort.mp inferInstance)
          (M.splitEquiv g).2 f
      rw [h1, h2]
  exact DFunLike.congr_fun heq u

/-- The `ω`-th strip-holomorphic coordinate of a stage element `u : ModulatedStage M Γ I`,
extended by `0` outside `Γ`. -/
def stageSpectralCoord (hI_open : IsOpen I) (hI_conv : Convex ℝ I) [Nonempty I]
    (ω : PontryaginDual M.ker) : ModulatedStage M Γ I →L[ℂ] AnalyticRapidDecay I := by
  classical
  have : Fact (IsOpen I) := ⟨hI_open⟩
  exact if hω : ω ∈ Γ then
    (rapidDecayTensorCoord (Γ := Γ) (V := AnalyticRapidDecay I) ⟨ω, hω⟩).comp
      (stageFourierMellinCLE M Γ I hI_open hI_conv).toContinuousLinearMap
  else 0

theorem stageSpectralCoord_mem (hI_open : IsOpen I) (hI_conv : Convex ℝ I) [Nonempty I]
    {ω : PontryaginDual M.ker} (hω : ω ∈ Γ) (u : ModulatedStage M Γ I) :
    have : Fact (IsOpen I) := ⟨hI_open⟩
    stageSpectralCoord M Γ I hI_open hI_conv ω u =
      rapidDecayTensorCoord (Γ := Γ) (V := AnalyticRapidDecay I) ⟨ω, hω⟩
        (stageFourierMellinCLE M Γ I hI_open hI_conv u) := by
  classical simp [stageSpectralCoord, hω]

theorem stageSpectralCoord_notMem (hI_open : IsOpen I) (hI_conv : Convex ℝ I) [Nonempty I]
    {ω : PontryaginDual M.ker} (hω : ω ∉ Γ) (u : ModulatedStage M Γ I) :
    stageSpectralCoord M Γ I hI_open hI_conv ω u = 0 := by
  classical simp [stageSpectralCoord, hω]

theorem stageSpectralCoord_stageMonoCLM {Γ₁ Γ₂ : Subgroup (PontryaginDual M.ker)}
    [Group.FG Γ₁] [Group.FG Γ₂] (h : Γ₁ ≤ Γ₂) (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    [Nonempty I] (ω : PontryaginDual M.ker) (u : ModulatedStage M Γ₁ I) :
    stageSpectralCoord M Γ₂ I hI_open hI_conv ω (stageMonoCLM M I h u) =
      stageSpectralCoord M Γ₁ I hI_open hI_conv ω u := by
  have : Fact (IsOpen I) := ⟨hI_open⟩
  by_cases hω₁ : ω ∈ Γ₁
  · have hω₂ : ω ∈ Γ₂ := h hω₁
    rw [stageSpectralCoord_mem M Γ₂ I hI_open hI_conv hω₂,
      stageSpectralCoord_mem M Γ₁ I hI_open hI_conv hω₁,
      stageFourierMellinCLE_stageMonoCLM M I h hI_open hI_conv u]
    exact rapidDecayTensorCoord_map_extendByZero_mem h ⟨ω, hω₁⟩ _
  · rw [stageSpectralCoord_notMem M Γ₁ I hI_open hI_conv hω₁]
    by_cases hω₂ : ω ∈ Γ₂
    · rw [stageSpectralCoord_mem M Γ₂ I hI_open hI_conv hω₂,
        stageFourierMellinCLE_stageMonoCLM M I h hI_open hI_conv u]
      exact rapidDecayTensorCoord_map_extendByZero_notMem h (γ := ⟨ω, hω₂⟩) hω₁ _
    · rw [stageSpectralCoord_notMem M Γ₂ I hI_open hI_conv hω₂]

private lemma integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℂ} {f : α → ℂ}
    (hF_int : ∀ n, Integrable (F n) μ)
    (hF_sum : Summable (fun n ↦ ∫ a, ‖F n a‖ ∂μ))
    (hsum : ∀ a, HasSum (fun n ↦ F n a) (f a)) :
    Integrable f μ ∧ HasSum (fun n ↦ ∫ a, F n a ∂μ) (∫ a, f a ∂μ) := by
  have hf_eq : f = fun a ↦ ∑' n, F n a := funext fun a ↦ (hsum a).tsum_eq.symm
  have haesm : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (f := fun N a ↦ ∑ i ∈ Finset.range N, F i a)
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ (hF_int n).aestronglyMeasurable)
      (.of_forall fun a ↦ (hsum a).tendsto_sum_nat)
  have hfin : HasFiniteIntegral f μ := by
    have hpt (a : α) : ‖f a‖ₑ ≤ ∑' n, ‖F n a‖ₑ := by
      have h1 : ‖f a‖ₑ = ‖∑' n, F n a‖ₑ := by rw [hf_eq]
      rw [h1]
      exact eNorm_tsum_le_tsum_eNorm
    have hlint : ∫⁻ a, ‖f a‖ₑ ∂μ ≤ ∑' n, ∫⁻ a, ‖F n a‖ₑ ∂μ :=
      (lintegral_mono hpt).trans_eq
        (lintegral_tsum fun n ↦ (hF_int n).aestronglyMeasurable.eNorm)
    have hterm (n : ℕ) : ∫⁻ a, ‖F n a‖ₑ ∂μ = ENNReal.ofReal (∫ a, ‖F n a‖ ∂μ) :=
      (ofReal_integral_norm_eq_lintegral_eNorm (hF_int n)).symm
    have hne_top : ∑' n, ∫⁻ a, ‖F n a‖ₑ ∂μ ≠ ⊤ := by
      simp_rw [hterm]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum]
      exact ENNReal.ofReal_ne_top
    exact lt_of_le_of_lt hlint hne_top.lt_top
  have hhas := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  rw [← hf_eq] at hhas
  exact ⟨⟨haesm, hfin⟩, hhas⟩

private lemma grothendieck_series_integrability [MeasurableSpace G] [BorelSpace G]
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) [Nonempty I]
    {lam : ℕ → ℂ} {h : ℕ → CompactSmoothSub M.ker Γ} {f : ℕ → ExpDecaySchwartz I}
    {u : ModulatedStage M Γ I}
    (hlam : Summable (fun n ↦ ‖lam n‖))
    (hh : Tendsto h atTop (𝓝 0)) (hf : Tendsto f atTop (𝓝 0))
    (hu : HasSum (fun n ↦ lam n • CompletedProjectiveTensor.tmul ℂ _ _ (h n) (f n)) u)
    (ω : PontryaginDual M.ker) (s : verticalStrip I) :
    Integrable (fun g : G ↦ stageToFun M Γ I u g * (M.quasiChar ω s.1 g : ℂ)) M.haarMeasure ∧
      HasSum
        (fun n ↦ lam n * (∫ k : M.ker, h n k * (ω k : ℂ) ∂M.kerHaar) *
          mellinCLM I hI_open hI_conv (Set.nonempty_coe_sort.mp inferInstance) (f n) s)
        (∫ g : G, stageToFun M Γ I u g * (M.quasiChar ω s.1 g : ℂ) ∂M.haarMeasure) := by
  let μp : Measure (M.ker × ℝ) := M.kerHaar.prod (volume : Measure ℝ)
  let F : ℕ → M.ker × ℝ → ℂ := fun n p ↦
    (lam n * (h n p.1 * (ω p.1 : ℂ))) * (f n (expPosReal p.2) * Complex.exp (s.1 * (p.2 : ℂ)))
  let Φ : M.ker × ℝ → ℂ := fun p ↦
    stageToFun M Γ I u ((p.1 : G) * M.sectionHom (expPosReal p.2)) *
      (M.quasiChar ω s.1 ((p.1 : G) * M.sectionHom (expPosReal p.2)) : ℂ)
  obtain ⟨d, C, hC0, hsup⟩ := CompactSmoothSub.supNorm_le_seminorm M.ker Γ
  have hp_tendsto : Tendsto (fun n ↦ CompactSmoothSub.seminorm d (h n)) atTop (𝓝 0) := by
    have hcont := (CompactSmoothSub.withSeminorms (K := M.ker) (Γ := Γ)).continuous_seminorm d
    simpa only [map_zero, Function.comp_def] using (hcont.tendsto 0).comp hh
  obtain ⟨B₀, hB₀⟩ := hp_tendsto.isBoundedUnder_le
  set B : ℝ := max 0 (C * B₀)
  have hB_nn : 0 ≤ B := le_max_left _ _
  have hf_int_tendsto := ExpDecaySchwartz.tendsto_integral_norm_exp_mul_zero hf ⟨s.1.re, s.2⟩
  obtain ⟨K₀, hK₀⟩ := hf_int_tendsto.isBoundedUnder_le
  set K : ℝ := max 0 K₀
  have hK_nn : 0 ≤ K := le_max_left _ _
  have hF_split (n : ℕ) :
      Integrable (fun k : M.ker ↦ h n k * (ω k : ℂ)) M.kerHaar ∧
      Integrable (fun v : ℝ ↦ f n (expPosReal v) * Complex.exp (s.1 * (v : ℂ))) volume := by
    refine ⟨((h n).continuous.mul
        (continuous_subtype_val.comp ω.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _), ?_⟩
    have hwt : Integrable (fun v : ℝ ↦ (Real.exp (s.1.re * v) : ℂ) * f n (expPosReal v)) volume :=
      (f n).integrable_exp_mul s.2
    refine hwt.norm.mono' ?_ (.of_forall fun v ↦ ?_)
    · have hcont_f : Continuous (fun v : ℝ ↦ f n (expPosReal v)) := by
        have h1 : Continuous (fun v : ℝ ↦ (Real.exp (-(s.1.re * v)) : ℂ) *
            (ExpDecaySchwartz.weightSchwartz ⟨s.1.re, s.2⟩ (f n) : ℝ → ℂ) v) :=
          (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul continuous_id).neg)).mul
            (ExpDecaySchwartz.weightSchwartz ⟨s.1.re, s.2⟩ (f n)).continuous
        refine h1.congr fun v ↦ ?_
        rw [ExpDecaySchwartz.weightSchwartz_apply, ← mul_assoc, ← Complex.ofReal_mul,
          ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
      exact (hcont_f.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        mul_comm]
  have hF_int (n : ℕ) : Integrable (F n) μp :=
    ((hF_split n).1.const_mul (lam n)).mul_prod (hF_split n).2
  have hF_norm_le (n : ℕ) :
      ∫ p : M.ker × ℝ, ‖F n p‖ ∂μp ≤
        ‖lam n‖ * (C * CompactSmoothSub.seminorm d (h n)) *
          ∫ v : ℝ, Real.exp (s.1.re * v) * ‖f n (expPosReal v)‖ := by
    have heq : (fun p : M.ker × ℝ ↦ ‖F n p‖) =
        fun p : M.ker × ℝ ↦ (‖lam n‖ * ‖h n p.1‖) *
          (Real.exp (s.1.re * p.2) * ‖f n (expPosReal p.2)‖) := by
      funext ⟨k, v⟩
      simp only [F, norm_mul, Circle.norm_coe, mul_one, Complex.norm_exp, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    rw [heq]
    dsimp only [μp]
    rw [integral_prod_mul (f := fun k : M.ker ↦ ‖lam n‖ * ‖h n k‖)
      (g := fun v : ℝ ↦ Real.exp (s.1.re * v) * ‖f n (expPosReal v)‖)]
    have hleft : ∫ k : M.ker, ‖lam n‖ * ‖h n k‖ ∂M.kerHaar ≤
        ‖lam n‖ * (C * CompactSmoothSub.seminorm d (h n)) := by
      have hint_k : Integrable (fun k : M.ker ↦ ‖lam n‖ * ‖h n k‖) M.kerHaar :=
        (continuous_const.mul (h n).continuous.norm).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc ∫ k : M.ker, ‖lam n‖ * ‖h n k‖ ∂M.kerHaar
          ≤ ∫ _k : M.ker, ‖lam n‖ * (C * CompactSmoothSub.seminorm d (h n)) ∂M.kerHaar :=
            integral_mono hint_k (integrable_const _) fun k ↦
              mul_le_mul_of_nonneg_left (hsup (h n) k) (norm_nonneg _)
        _ = ‖lam n‖ * (C * CompactSmoothSub.seminorm d (h n)) := by simp
    exact mul_le_mul_of_nonneg_right hleft
      (integral_nonneg fun v ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
  have hF_sum : Summable (fun n ↦ ∫ p : M.ker × ℝ, ‖F n p‖ ∂μp) := by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hB₀
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hK₀
    refine Summable.of_norm_bounded_eventually_nat (g := fun n ↦ ‖lam n‖ * (B * K))
      (hlam.mul_right (B * K)) ?_
    filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
    have h1 : C * CompactSmoothSub.seminorm d (h n) ≤ B :=
      (mul_le_mul_of_nonneg_left (hN₁ n ((le_max_left N₁ N₂).trans hn)) hC0).trans
        (le_max_right _ _)
    have h2 : ∫ v : ℝ, Real.exp (s.1.re * v) * ‖f n (expPosReal v)‖ ≤ K :=
      (hN₂ n ((le_max_right N₁ N₂).trans hn)).trans (le_max_right _ _)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    calc ∫ p : M.ker × ℝ, ‖F n p‖ ∂μp
        ≤ ‖lam n‖ * (C * CompactSmoothSub.seminorm d (h n)) *
            ∫ v : ℝ, Real.exp (s.1.re * v) * ‖f n (expPosReal v)‖ := hF_norm_le n
      _ ≤ ‖lam n‖ * B * K :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
            (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) hB_nn)
      _ = ‖lam n‖ * (B * K) := by ring
  have hpt_sum (p : M.ker × ℝ) : HasSum (fun n ↦ F n p) (Φ p) := by
    set g : G := (p.1 : G) * M.sectionHom (expPosReal p.2)
    have hsplit : M.splitEquiv g = (p.1, expPosReal p.2) := by
      have h0 := M.splitEquiv.apply_symm_apply (p.1, expPosReal p.2)
      rwa [M.splitEquiv_symm_apply] at h0
    have hnorm : M.realNorm g = Real.exp p.2 := by
      rw [M.realNorm_def, ← M.splitEquiv_snd, hsplit, expPosReal_coe]
    have hchar : (M.quasiChar ω s.1 g : ℂ) =
        (ω p.1 : ℂ) * Complex.exp (s.1 * (p.2 : ℂ)) := by
      rw [M.quasiChar_apply_coe, hsplit, hnorm, Real.log_exp]
    have hgeval := hasSum_map_grothendieck_series hu (stageEvalCLM M Γ I g)
    have hmul := hgeval.mul_right (M.quasiChar ω s.1 g : ℂ)
    refine hmul.congr_fun fun n ↦ ?_
    simp only [F, stageEvalCLM_tmul, hsplit, hchar, smul_eq_mul]
    ring
  obtain ⟨hΦ_int, hΦ_hasSum⟩ := integrable_tsum_of_summable_integral_norm hF_int hF_sum hpt_sum
  have hint_G : Integrable (fun g : G ↦ stageToFun M Γ I u g * (M.quasiChar ω s.1 g : ℂ))
      M.haarMeasure := M.integrable_haarMeasure_iff.mpr hΦ_int
  have heq_G : ∫ g : G, stageToFun M Γ I u g * (M.quasiChar ω s.1 g : ℂ) ∂M.haarMeasure =
      ∫ p : M.ker × ℝ, Φ p ∂μp := by
    rw [M.integral_haarMeasure_eq hint_G, integral_prod _ hΦ_int]
  refine ⟨hint_G, ?_⟩
  rw [heq_G]
  refine hΦ_hasSum.congr_fun fun n ↦ ?_
  have hterm : ∫ p : M.ker × ℝ, F n p ∂μp =
      lam n * (∫ k : M.ker, h n k * (ω k : ℂ) ∂M.kerHaar) *
        ∫ v : ℝ, f n (expPosReal v) * Complex.exp (s.1 * (v : ℂ)) := by
    dsimp only [μp, F]
    rw [integral_prod_mul (f := fun k : M.ker ↦ lam n * (h n k * (ω k : ℂ)))
      (g := fun v : ℝ ↦ f n (expPosReal v) * Complex.exp (s.1 * (v : ℂ))), integral_const_mul]
  rw [hterm, mellinCLM_apply]

/-- **Absolute convergence on stages**: for every `u : ModulatedStage M Γ I` and every
quasi-character `c ∈ M.quasiCharStrip I`, `g ↦ stageToFun M Γ I u g * c g` is integrable
against `M.haarMeasure`. -/
theorem integrable_stageToFun_mul_quasiChar [MeasurableSpace G] [BorelSpace G]
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) [Nonempty I]
    (u : ModulatedStage M Γ I) {c : G →ₜ* ℂˣ} (hc : c ∈ M.quasiCharStrip I) :
    Integrable (fun g : G ↦ stageToFun M Γ I u g * (c g : ℂ)) M.haarMeasure := by
  have hI_ne : I.Nonempty := Set.nonempty_coe_sort.mp inferInstance
  have : IsFrechetSpace ℂ (ExpDecaySchwartz I) :=
    ExpDecaySchwartz.isFrechetSpace hI_open hI_conv hI_ne
  obtain ⟨lam, h, f, hlam, hh, hf, hu⟩ := exists_grothendieck_series u
  obtain ⟨⟨ω, s⟩, rfl⟩ := M.quasiCharEquiv.surjective c
  have hs : s ∈ verticalStrip I := by
    simpa only [ModulatedGroup.mem_quasiCharStrip,
      ModulatedGroup.quasiCharEquiv_apply, ModulatedGroup.quasiCharRe_quasiChar,
      mem_verticalStrip] using hc
  exact (grothendieck_series_integrability M Γ I hI_open hI_conv hlam hh hf hu ω ⟨s, hs⟩).1

/-- **Grothendieck-series Fourier–Mellin identity**: integrating a Grothendieck series
`u = ∑' n, lam n • (h n ⊗ f n)` against `M.quasiChar ω s` yields the convergent series
`∑' n, lam n * (∫ h n * ω) * mellinCLM (f n) s`. -/
theorem hasSum_integral_stageToFun_grothendieck_series [MeasurableSpace G] [BorelSpace G]
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) [Nonempty I]
    {lam : ℕ → ℂ} {h : ℕ → CompactSmoothSub M.ker Γ} {f : ℕ → ExpDecaySchwartz I}
    {u : ModulatedStage M Γ I}
    (hlam : Summable (fun n ↦ ‖lam n‖))
    (hh : Tendsto h atTop (𝓝 0)) (hf : Tendsto f atTop (𝓝 0))
    (hu : HasSum (fun n ↦ lam n • CompletedProjectiveTensor.tmul ℂ _ _ (h n) (f n)) u)
    (ω : PontryaginDual M.ker) (s : verticalStrip I) :
    HasSum
      (fun n ↦ lam n * (∫ k : M.ker, h n k * (ω k : ℂ) ∂M.kerHaar) *
        mellinCLM I hI_open hI_conv (Set.nonempty_coe_sort.mp inferInstance) (f n) s)
      (∫ g : G, stageToFun M Γ I u g * (M.quasiChar ω s.1 g : ℂ) ∂M.haarMeasure) :=
  (grothendieck_series_integrability M Γ I hI_open hI_conv hlam hh hf hu ω s).2

/-- **Exact stage Fourier–Mellin integral identity**: for every `u : ModulatedStage M Γ I`,
`ω : PontryaginDual M.ker`, and `s : verticalStrip I`, the Fourier–Mellin integral against
`M.haarMeasure` coincides with `stageSpectralCoord M Γ I hI_open hI_conv ω u s`. -/
theorem integral_stageToFun_mul_quasiChar [MeasurableSpace G] [BorelSpace G]
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) [Nonempty I]
    (u : ModulatedStage M Γ I) (ω : PontryaginDual M.ker) (s : verticalStrip I) :
    ∫ g : G, stageToFun M Γ I u g * (M.quasiChar ω s.1 g : ℂ) ∂M.haarMeasure =
      stageSpectralCoord M Γ I hI_open hI_conv ω u s := by
  have hI_ne : I.Nonempty := Set.nonempty_coe_sort.mp inferInstance
  have : Fact (IsOpen I) := ⟨hI_open⟩
  have : IsFrechetSpace ℂ (ExpDecaySchwartz I) :=
    ExpDecaySchwartz.isFrechetSpace hI_open hI_conv hI_ne
  obtain ⟨lam, h, f, hlam, hh, hf, hu⟩ := exists_grothendieck_series u
  have hInt := hasSum_integral_stageToFun_grothendieck_series M Γ I hI_open hI_conv
    hlam hh hf hu ω s
  by_cases hω : ω ∈ Γ
  · rw [stageSpectralCoord_mem M Γ I hI_open hI_conv hω]
    have hmap := hasSum_map_grothendieck_series hu
      (stageFourierMellinCLE M Γ I hI_open hI_conv).toContinuousLinearMap
    have hcoord := hasSum_rapidDecayTensorTheta_of_grothendieck_series
      (h := fun n ↦ compactInvFourierCLE M.ker Γ (h n))
      (v := fun n ↦ mellinCLE I hI_open hI_conv hI_ne (f n))
      (by simpa only [ContinuousLinearEquiv.coe_coe, stageFourierMellinCLE_tmul] using hmap)
      ⟨ω, hω⟩
    have heval := hcoord.map (AnalyticRapidDecay.evalCLM s).toLinearMap.toAddMonoidHom
      (AnalyticRapidDecay.evalCLM s).continuous
    have heval' : HasSum
        (fun n ↦ lam n * (∫ k : M.ker, h n k * (ω k : ℂ) ∂M.kerHaar) *
          mellinCLM I hI_open hI_conv hI_ne (f n) s)
        (rapidDecayTensorCoord (Γ := Γ) (V := AnalyticRapidDecay I) ⟨ω, hω⟩
          (stageFourierMellinCLE M Γ I hI_open hI_conv u) s) := by
      refine heval.congr_fun fun n ↦ ?_
      simp only [Function.comp_def, LinearMap.toAddMonoidHom_coe, ContinuousLinearMap.coe_coe,
        map_smul, AnalyticRapidDecay.evalCLM_apply, mellinCLE_apply, smul_eq_mul,
        compactInvFourierCLE_apply_eq_integral M.ker Γ M.kerHaar (h n) ⟨ω, hω⟩]
    exact hInt.unique heval'
  · rw [stageSpectralCoord_notMem M Γ I hI_open hI_conv hω]
    have hzero : HasSum
        (fun n ↦ lam n * (∫ k : M.ker, h n k * (ω k : ℂ) ∂M.kerHaar) *
          mellinCLM I hI_open hI_conv hI_ne (f n) s) (0 : ℂ) := by
      have hz : (fun n ↦ lam n * (∫ k : M.ker, h n k * (ω k : ℂ) ∂M.kerHaar) *
          mellinCLM I hI_open hI_conv hI_ne (f n) s) = 0 := by
        funext n
        rw [integral_mul_char_eq_zero_of_notMem M.ker Γ M.kerHaar (h n) hω, mul_zero, zero_mul]
        rfl
      rw [hz]; exact hasSum_zero
    exact hInt.unique hzero

/-- **Injectivity of `stageToFun`**: distinct elements of `ModulatedStage M Γ I` define distinct
functions on `G`. -/
theorem injective_stageToFun (hI_open : IsOpen I) (hI_conv : Convex ℝ I) [Nonempty I] :
    Function.Injective (stageToFun M Γ I) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  have : Fact (IsOpen I) := ⟨hI_open⟩
  intro u₁ u₂ hfun
  apply (stageFourierMellinCLE M Γ I hI_open hI_conv).injective
  apply injective_rapidDecayTensorTheta
  funext γ
  ext s
  have h1 := integral_stageToFun_mul_quasiChar M Γ I hI_open hI_conv u₁ γ.1 s
  have h2 := integral_stageToFun_mul_quasiChar M Γ I hI_open hI_conv u₂ γ.1 s
  rw [stageSpectralCoord_mem M Γ I hI_open hI_conv γ.2] at h1 h2
  rw [rapidDecayTensorTheta_apply, rapidDecayTensorTheta_apply, ← h1, ← h2, hfun]

/-- Every stage transition map `stageMonoCLM M I h` is injective. -/
theorem injective_stageMonoCLM {Γ₁ Γ₂ : Subgroup (PontryaginDual M.ker)}
    [Group.FG Γ₁] [Group.FG Γ₂] (h : Γ₁ ≤ Γ₂)
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) [Nonempty I] :
    Function.Injective (stageMonoCLM M I h) := fun u₁ u₂ heq ↦
  injective_stageToFun M Γ₁ I hI_open hI_conv <| funext fun g ↦ by
    rw [← stageToFun_stageMonoCLM M I h u₁ g, heq, stageToFun_stageMonoCLM M I h u₂ g]

end StageFourierMellin

end HarmonicAnalysis.SchwartzBruhat
