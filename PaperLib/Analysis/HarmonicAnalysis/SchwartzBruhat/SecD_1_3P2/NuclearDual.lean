/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.Analysis.LocallyConvex.NuclearFactorization
public import PaperLib.Analysis.LocallyConvex.NuclearKernel
public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.LocallyConvex.Montel

import PaperLib.Analysis.LocallyConvex.BanachDisk
import PaperLib.Analysis.LocallyConvex.Bornological
import PaperLib.Analysis.LocallyConvex.MackeyTopology
import PaperLib.Analysis.LocallyConvex.OpenMapping.Ptak
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.UniformSpace.Ascoli
import TauCeti.Analysis.LocallyConvex.Bipolar

/-!
# Strong Duals of Nuclear Fréchet Spaces and Tensor Products of Dual Elements

This module develops the strong-dual structure theory for Fréchet–Montel and nuclear Fréchet spaces
over `[RCLike 𝕜]`, together with the binary tensor product of continuous linear functionals on
completed projective tensor products:

1. **Montel property and strong dual seminorms**: every nuclear Fréchet space is Montel
   (`IsNuclearSpace.montelSpace_of_frechet`); the strong topology on `StrongDual 𝕜 E` is generated
   by the bounded-set seminorms `StrongDual.boundedSeminorm B hB`, and `StrongDual 𝕜 E` is complete
   for every Fréchet space `E`.
2. **Reflexivity, Montel, and barrelled properties of `StrongDual 𝕜 E`**: for a Fréchet–Montel
   space `E`, canonical evaluation gives a topological linear isomorphism
   `StrongDual.canonicalEvalCLE : E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)`, and `StrongDual 𝕜 E` is
   both Montel and barrelled.
3. **Nuclearity of the strong dual (Trèves, Prop. 50.6)**: for a nuclear Fréchet space `E`,
   `StrongDual 𝕜 E` is nuclear (`StrongDual.isNuclearSpace_of_frechet_nuclear`).
4. **Binary tensor product of dual elements**: for Fréchet spaces `E₁` and `E₂`,
   `StrongDual.tensorProd T S` defines a jointly continuous (when `E₁` is nuclear) bilinear map
   into `StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 E₁ E₂)`, extends to a continuous linear map
   `StrongDual.tensorProdCompletedCLM`, and preserves equicontinuity on products.

## Main declarations

- `IsNuclearSpace.montelSpace_of_frechet`
- `StrongDual.boundedSeminorm`, `StrongDual.boundedSeminorm_apply`,
  `StrongDual.norm_apply_le_boundedSeminorm`, `StrongDual.boundedSeminorm_le_iff`,
  `StrongDual.boundedSeminorm_mono`, `StrongDual.withSeminorms_bounded`,
  `StrongDual.completeSpace_of_frechet`
- `StrongDual.canonicalEvalCLM`, `StrongDual.canonicalEvalCLM_apply`,
  `StrongDual.canonicalEvalCLE`, `StrongDual.canonicalEvalCLE_apply`,
  `StrongDual.montelSpace_of_frechet_montel`, `StrongDual.barrelledSpace_of_frechet_montel`
- `StrongDual.isNuclearSpace_of_frechet_nuclear`
- `StrongDual.tensorProd`, `StrongDual.tensorProd_tmul`,
  `StrongDual.tensorProd_eq_comp_contractLeft`, `StrongDual.tensorProdBilin`,
  `StrongDual.tensorProdBilin_apply`, `StrongDual.boundedSeminorm_tensorProd_le`,
  `StrongDual.continuous_tensorProd`, `StrongDual.continuous_tensorProd_left`,
  `StrongDual.continuous_tensorProd_right`, `StrongDual.tensorProdCompletedCLM`,
  `StrongDual.tensorProdCompletedCLM_tmul`, `StrongDual.equicontinuous_image2_tensorProd`
-/

public section

open Bornology Filter Function Set Topology UniformSpace
open scoped CompactConvergenceCLM ComplexOrder ENNReal NNReal Pointwise TensorProduct Uniformity

/-! ### Section 1: Montel property of nuclear Fréchet spaces and strong dual seminorms -/

section MontelAndBoundedSeminorms

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- Every nuclear Fréchet space over `[RCLike 𝕜]` is a Montel space. -/
theorem IsNuclearSpace.montelSpace_of_frechet [UniformSpace E] [hF : IsFrechetSpace 𝕜 E]
    [IsNuclearSpace 𝕜 E] : MontelSpace 𝕜 E := by
  have := hF.isUniformAddGroup
  have := hF.completeSpace
  have : IsSchwartzSpace 𝕜 E := IsNuclearSpace.toIsSchwartzSpace
  exact ⟨fun _ hclosed hbdd ↦ IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded hclosed hbdd⟩

namespace StrongDual

section BoundedSeminormDefs

variable [TopologicalSpace E]

private theorem bddAbove_norm_image_insert_zero {B : Set E} (hB : IsVonNBounded 𝕜 B)
    (f : StrongDual 𝕜 E) : BddAbove ((fun x ↦ ‖f x‖) '' insert 0 B) := by
  have himg : Bornology.IsBounded (f '' B) :=
    (NormedSpace.isVonNBounded_iff 𝕜).mp (hB.image f)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp himg
  refine ⟨max 0 C, ?_⟩
  rintro _ ⟨x, rfl | hx, rfl⟩
  · simp only [map_zero, norm_zero, le_max_left]
  · exact (hC (f x) (mem_image_of_mem f hx)).trans (le_max_right 0 C)

/-- The strong-dual seminorm `f ↦ sup_{x ∈ insert 0 B} ‖f x‖` associated to a von Neumann bounded
subset `B ⊆ E`. -/
noncomputable def boundedSeminorm (B : Set E) (hB : IsVonNBounded 𝕜 B) :
    Seminorm 𝕜 (StrongDual 𝕜 E) :=
  Seminorm.ofSMulLE (fun f ↦ sSup ((fun x ↦ ‖f x‖) '' insert 0 B))
    (by
      have heq : (fun x : E ↦ ‖(0 : StrongDual 𝕜 E) x‖) '' insert 0 B = {0} := by
        ext r; simp only [zero_apply, norm_zero, mem_image, mem_singleton_iff]
        exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun hr ↦ ⟨0, mem_insert 0 B, hr.symm⟩⟩
      rw [heq, csSup_singleton])
    (fun f g ↦ csSup_le ((insert_nonempty 0 B).image _) <| by
      rintro _ ⟨x, hx, rfl⟩
      exact (norm_add_le (f x) (g x)).trans (add_le_add
        (le_csSup (bddAbove_norm_image_insert_zero hB f) (mem_image_of_mem _ hx))
        (le_csSup (bddAbove_norm_image_insert_zero hB g) (mem_image_of_mem _ hx))))
    (fun c f ↦ csSup_le ((insert_nonempty 0 B).image _) <| by
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (le_csSup (bddAbove_norm_image_insert_zero hB f) (mem_image_of_mem _ hx))
        (norm_nonneg c))

@[simp]
theorem boundedSeminorm_apply (B : Set E) (hB : IsVonNBounded 𝕜 B) (f : StrongDual 𝕜 E) :
    boundedSeminorm B hB f = sSup ((fun x ↦ ‖f x‖) '' insert 0 B) := by rfl

/-- Evaluation on any `x ∈ B` is bounded by `StrongDual.boundedSeminorm B hB f`. -/
theorem norm_apply_le_boundedSeminorm {B : Set E} (hB : IsVonNBounded 𝕜 B)
    (f : StrongDual 𝕜 E) {x : E} (hx : x ∈ B) : ‖f x‖ ≤ boundedSeminorm B hB f :=
  le_csSup (bddAbove_norm_image_insert_zero hB f) (mem_image_of_mem _ (mem_insert_of_mem 0 hx))

/-- Threshold characterization: `boundedSeminorm B hB f ≤ C` iff `0 ≤ C` and `‖f x‖ ≤ C` on `B`. -/
theorem boundedSeminorm_le_iff {B : Set E} (hB : IsVonNBounded 𝕜 B) (f : StrongDual 𝕜 E) {C : ℝ} :
    boundedSeminorm B hB f ≤ C ↔ 0 ≤ C ∧ ∀ x ∈ B, ‖f x‖ ≤ C := by
  rw [boundedSeminorm_apply,
    csSup_le_iff (bddAbove_norm_image_insert_zero hB f) ((insert_nonempty 0 B).image _)]
  constructor
  · intro h
    refine ⟨?_, fun x hx ↦ h _ (mem_image_of_mem _ (mem_insert_of_mem 0 hx))⟩
    simpa only [map_zero, norm_zero] using h _ (mem_image_of_mem _ (mem_insert 0 B))
  · rintro ⟨hC, h⟩ _ ⟨x, rfl | hx, rfl⟩
    · simpa only [map_zero, norm_zero] using hC
    · exact h x hx

/-- Monotonicity of `StrongDual.boundedSeminorm` with respect to set inclusion. -/
theorem boundedSeminorm_mono {B₁ B₂ : Set E} (hB₁ : IsVonNBounded 𝕜 B₁) (hB₂ : IsVonNBounded 𝕜 B₂)
    (h : B₁ ⊆ B₂) : boundedSeminorm B₁ hB₁ ≤ boundedSeminorm B₂ hB₂ := fun f ↦
  (boundedSeminorm_le_iff hB₁ f).mpr
    ⟨apply_nonneg (boundedSeminorm B₂ hB₂) f,
      fun _ hx ↦ norm_apply_le_boundedSeminorm hB₂ f (h hx)⟩

private theorem isVonNBounded_biUnion_finset (s : Finset {B : Set E // IsVonNBounded 𝕜 B}) :
    IsVonNBounded 𝕜 (⋃ B ∈ s, B.1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isVonNBounded_empty]
  | insert a s _ ih =>
    have heq : ⋃ B ∈ insert a s, B.1 = a.1 ∪ ⋃ B ∈ s, B.1 := by ext x; simp
    rw [heq]
    exact a.2.union ih

/-- The strong topology on `StrongDual 𝕜 E` is generated by the family of bounded-set seminorms
`StrongDual.boundedSeminorm B hB`. -/
theorem withSeminorms_bounded :
    WithSeminorms (fun B : {B : Set E // IsVonNBounded 𝕜 B} ↦
      boundedSeminorm B.1 B.2 :
      SeminormFamily 𝕜 (StrongDual 𝕜 E) {B : Set E // IsVonNBounded 𝕜 B}) := by
  let p : SeminormFamily 𝕜 (StrongDual 𝕜 E) {B : Set E // IsVonNBounded 𝕜 B} :=
    fun B ↦ boundedSeminorm B.1 B.2
  rw [p.withSeminorms_iff_nhds_eq_iInf]
  have hclm := ContinuousLinearMap.hasBasis_nhds_zero_of_basis (𝕜₁ := 𝕜) (σ := RingHom.id 𝕜)
    (E := E) (F := 𝕜) Metric.nhds_basis_ball
  have hsem : (⨅ B : {B : Set E // IsVonNBounded 𝕜 B},
      (𝓝 (0 : ℝ)).comap (p B)).HasBasis
      (fun sr : Finset {B : Set E // IsVonNBounded 𝕜 B} × ℝ ↦ 0 < sr.2)
      (fun sr ↦ (sr.1.sup p).ball 0 sr.2) := by
    let _ : TopologicalSpace (StrongDual 𝕜 E) := p.moduleFilterBasis.topology
    have : IsTopologicalAddGroup (StrongDual 𝕜 E) := p.addGroupFilterBasis.isTopologicalAddGroup
    have hp_ws : WithSeminorms p := ⟨rfl⟩
    rw [← p.withSeminorms_iff_nhds_eq_iInf.mp hp_ws]
    exact hp_ws.hasBasis_zero_ball
  refine le_antisymm ?_ ?_
  · rw [hclm.le_basis_iff hsem]
    rintro ⟨s, ε⟩ hε
    let U : Set E := ⋃ B ∈ s, B.1
    have hU : IsVonNBounded 𝕜 U := isVonNBounded_biUnion_finset s
    refine ⟨(U, ε / 2), ⟨hU, half_pos hε⟩, fun f hf ↦ ?_⟩
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hε fun B hB ↦ ?_
    have hle : p B f ≤ ε / 2 := (boundedSeminorm_le_iff B.2 f).mpr
      ⟨(half_pos hε).le, fun x hx ↦ by
        have hfx := hf x (mem_biUnion hB hx)
        rw [Metric.mem_ball, dist_zero_right] at hfx
        exact hfx.le⟩
    linarith
  · rw [hsem.le_basis_iff hclm]
    rintro ⟨B, ε⟩ ⟨hB, hε⟩
    refine ⟨({⟨B, hB⟩}, ε), hε, fun f hf x hx ↦ ?_⟩
    rw [Seminorm.mem_ball_zero, Finset.sup_singleton] at hf
    rw [Metric.mem_ball, dist_zero_right]
    exact (norm_apply_le_boundedSeminorm hB f hx).trans_lt hf

end BoundedSeminormDefs

/-- The strong dual of every Fréchet space over `[RCLike 𝕜]` is complete. -/
theorem completeSpace_of_frechet [UniformSpace E] [hF : IsFrechetSpace 𝕜 E] :
    CompleteSpace (StrongDual 𝕜 E) := by
  have := hF.isUniformAddGroup
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have := hF.firstCountableTopology
  exact ContinuousLinearMap.instCompleteSpace

end StrongDual

end MontelAndBoundedSeminorms

/-! ### Section 2: Reflexivity, Montel, and barrelledness of `StrongDual 𝕜 E` -/

section ReflexivityMontelBarrelled

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E] [hF : IsFrechetSpace 𝕜 E]

namespace StrongDual

private theorem norm_apply_le_seminorm_of_mem_polar
    {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (r : Seminorm 𝕜 F) {U : Set F} (hrU : r.ball 0 1 ⊆ U)
    {φ : StrongDual 𝕜 F} (hφ : φ ∈ StrongDual.polar 𝕜 U) (x : F) : ‖φ x‖ ≤ r x := by
  by_cases hrx : r x = 0
  · by_contra hgt
    push Not at hgt
    have hpos : 0 < ‖φ x‖ := by linarith [hrx]
    have hmem : (((2 / ‖φ x‖ : ℝ) : 𝕜) • x) ∈ r.ball 0 1 := by
      rw [Seminorm.mem_ball_zero, map_smul_eq_mul, hrx, mul_zero]; exact zero_lt_one
    have h1 := (StrongDual.mem_polar_iff (𝕜 := 𝕜) U).mp hφ _ (hrU hmem)
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (div_pos two_pos hpos),
      div_mul_cancel₀ 2 hpos.ne'] at h1
    linarith
  · have hrx_pos : 0 < r x := lt_of_le_of_ne (apply_nonneg r x) (Ne.symm hrx)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hmem : ((((r x + ε)⁻¹ : ℝ) : 𝕜) • x) ∈ r.ball 0 1 := by
      rw [Seminorm.mem_ball_zero, map_smul_eq_mul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr (by linarith)), inv_mul_lt_iff₀ (by linarith), mul_one]
      linarith
    have h1 := (StrongDual.mem_polar_iff (𝕜 := 𝕜) U).mp hφ _ (hrU hmem)
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (by linarith)),
      inv_mul_le_iff₀ (by linarith), mul_one] at h1
    exact h1

/-- Canonical evaluation map `E →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)` sending `x` to `f ↦ f x`. -/
noncomputable def canonicalEvalCLM : E →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) where
  toFun x :=
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := by
        have := hF.isUniformAddGroup
        have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
        have hx : IsVonNBounded 𝕜 ({x} : Set E) := isVonNBounded_singleton x
        refine WithSeminorms.continuous_of_isBounded (withSeminorms_bounded (𝕜 := 𝕜) (E := E))
          (norm_withSeminorms 𝕜 𝕜)
          ({ toFun := fun f : StrongDual 𝕜 E ↦ f x
             map_add' := fun _ _ ↦ rfl
             map_smul' := fun _ _ ↦ rfl } : StrongDual 𝕜 E →ₗ[𝕜] 𝕜) fun _ ↦ ?_
        refine ⟨{⟨{x}, hx⟩}, 1, fun f ↦ ?_⟩
        rw [Finset.sup_singleton, one_smul]
        exact norm_apply_le_boundedSeminorm hx f (mem_singleton x) }
  map_add' x y := by ext f; exact map_add f x y
  map_smul' c x := by ext f; exact map_smul f c x
  cont := by
    have := hF.isUniformAddGroup
    have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
    have hbar : BarrelledSpace 𝕜 E := IsFrechetSpace.barrelledSpace
    let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
    have : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
    let evalFun : E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
      { toFun := fun x ↦
          { toFun := fun f ↦ f x
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            cont := by
              have hx : IsVonNBounded 𝕜 ({x} : Set E) := isVonNBounded_singleton x
              refine WithSeminorms.continuous_of_isBounded
                (withSeminorms_bounded (𝕜 := 𝕜) (E := E)) (norm_withSeminorms 𝕜 𝕜)
                ({ toFun := fun f : StrongDual 𝕜 E ↦ f x
                   map_add' := fun _ _ ↦ rfl
                   map_smul' := fun _ _ ↦ rfl } : StrongDual 𝕜 E →ₗ[𝕜] 𝕜) fun _ ↦ ?_
              refine ⟨{⟨{x}, hx⟩}, 1, fun f ↦ ?_⟩
              rw [Finset.sup_singleton, one_smul]
              exact norm_apply_le_boundedSeminorm hx f (mem_singleton x) }
        map_add' := fun x y ↦ by ext f; exact map_add f x y
        map_smul' := fun c x ↦ by ext f; exact map_smul f c x }
    refine WithSeminorms.continuous_of_isBounded (PolynormableSpace.withSeminorms 𝕜 E)
      (withSeminorms_bounded (𝕜 := 𝕜) (E := StrongDual 𝕜 E)) evalFun fun H ↦ ?_
    have hpt : ∀ x : E, BddAbove ((fun f : StrongDual 𝕜 E ↦ ‖f x‖) '' H.1) := fun x ↦ by
      have hx : IsVonNBounded 𝕜 ({x} : Set E) := isVonNBounded_singleton x
      obtain ⟨C, _, hC⟩ :=
        (withSeminorms_bounded (𝕜 := 𝕜) (E := E)).isVonNBounded_iff_seminorm_bounded.mp H.2
          ⟨{x}, hx⟩
      refine ⟨C, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      exact (norm_apply_le_boundedSeminorm hx f (mem_singleton x)).trans (hC f hf).le
    obtain ⟨U, hU, hHU⟩ := (barrelledSpace_iff_polar_of_pointwise_bddAbove (𝕜 := 𝕜)).mp hbar H.1 hpt
    obtain ⟨p, hp, hpU⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.mp hU
    refine ⟨{⟨p, hp⟩}, 1, fun x ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    change boundedSeminorm H.1 H.2 (evalFun x) ≤ p x
    rw [boundedSeminorm_le_iff]
    exact ⟨apply_nonneg p x, fun f hf ↦ norm_apply_le_seminorm_of_mem_polar p hpU (hHU hf) x⟩

@[simp]
theorem canonicalEvalCLM_apply (x : E) (f : StrongDual 𝕜 E) :
    canonicalEvalCLM (𝕜 := 𝕜) x f = f x := by rfl

private theorem canonicalEvalCLM_bijective [MontelSpace 𝕜 E] :
    Bijective (canonicalEvalCLM (𝕜 := 𝕜) (E := E)) := by
  have := hF.isUniformAddGroup; have := hF.t2Space
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
  constructor
  · intro x y hxy
    apply eq_of_sub_eq_zero
    by_contra hne
    have hmem : x - y ∉ closure ({0} : Set E) := by
      rw [isClosed_singleton.closure_eq, mem_singleton_iff]; exact hne
    have habs : AbsConvex 𝕜 ({0} : Set E) :=
      ⟨fun c _ ↦ by rw [smul_set_singleton, smul_zero], convex_singleton 0⟩
    obtain ⟨f, _, hf⟩ := habs.exists_mem_polar_norm_apply_gt_one (singleton_nonempty 0) hmem
    have hfx : f (x - y) = 0 := by
      rw [map_sub, ← canonicalEvalCLM_apply x f, ← canonicalEvalCLM_apply y f, hxy, sub_self]
    rw [hfx, norm_zero] at hf
    linarith
  · intro Φ
    obtain ⟨s, C, hC_ne, hΦ⟩ := Seminorm.bound_of_continuous
      (withSeminorms_bounded (𝕜 := 𝕜) (E := E))
      ((normSeminorm 𝕜 𝕜).comp Φ.toLinearMap) (continuous_norm.comp Φ.continuous)
    let U : Set E := ⋃ B ∈ s, B.1
    have hU : IsVonNBounded 𝕜 U := isVonNBounded_biUnion_finset s
    let B : Set E := ((C : ℝ) : 𝕜) • insert 0 U
    have hB : IsVonNBounded 𝕜 B :=
      (hU.insert 0).image (((C : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 E)
    let K : Set E := closedAbsConvexHull 𝕜 (insert 0 B)
    have hK_bdd : IsVonNBounded 𝕜 K := (hB.insert 0).closedAbsConvexHull
    have hK_cpt : IsCompact K :=
      MontelSpace.isCompact_of_isClosed_of_isVonNBounded 𝕜 isClosed_closedAbsConvexHull hK_bdd
    let P := topDualPairing 𝕜 E
    have htoWeak_cont : Continuous (toWeakBilin P.flip) :=
      WeakBilin.continuous_of_continuous_eval P.flip fun f ↦ f.continuous
    have hK_disk : P.IsMackeyDisk K :=
      ⟨subset_closedAbsConvexHull (mem_insert 0 B), absConvex_convexClosedHull.1,
        convex_RCLike_iff_convex_real.mp absConvex_convexClosedHull.2,
        hK_cpt.image htoWeak_cont⟩
    have hΦ_le : ∀ f : StrongDual 𝕜 E, P.mackeySeminorm K hK_disk f ≤ 1 → ‖Φ f‖ ≤ 1 := by
      intro f hf
      have h1 : ‖Φ f‖ ≤ (C : ℝ) * boundedSeminorm U hU f := by
        have h2 := hΦ f
        change ‖Φ f‖ ≤ (C : ℝ) * (s.sup (fun B : {B : Set E // IsVonNBounded 𝕜 B} ↦
          boundedSeminorm B.1 B.2)) f at h2
        refine h2.trans (mul_le_mul_of_nonneg_left ?_ C.2)
        exact Finset.sup_le (fun B hB' ↦ boundedSeminorm_mono B.2 hU (subset_biUnion_of_mem hB')) f
      have h3 : (C : ℝ) * boundedSeminorm U hU f ≤ 1 := by
        have hC_pos : 0 < (C : ℝ) := lt_of_le_of_ne C.2 (Ne.symm (by exact_mod_cast hC_ne))
        rw [← le_div_iff₀' hC_pos, boundedSeminorm_le_iff]
        refine ⟨(div_pos one_pos hC_pos).le, fun x hx ↦ ?_⟩
        have hmemK : ((C : ℝ) : 𝕜) • x ∈ K :=
          subset_closedAbsConvexHull (mem_insert_of_mem 0
            (smul_mem_smul_set (mem_insert_of_mem 0 hx)))
        have hfx := ((P.mackeySeminorm_le_iff hK_disk).mp hf) _ hmemK
        change ‖f (((C : ℝ) : 𝕜) • x)‖ ≤ 1 at hfx
        rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hC_pos] at hfx
        exact (le_div_iff₀' hC_pos).mpr hfx
      exact h1.trans h3
    obtain ⟨x, _, hx⟩ := hK_disk.exists_mem_forall_apply_eq (φ := Φ.toLinearMap) hΦ_le
    exact ⟨x, ContinuousLinearMap.ext fun f ↦ (hx f).symm⟩

/-- Reflexivity of Fréchet–Montel spaces: canonical evaluation yields a topological linear
isomorphism `E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)`. -/
noncomputable def canonicalEvalCLE [MontelSpace 𝕜 E] :
    E ≃L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) where
  toLinearEquiv := LinearEquiv.ofBijective canonicalEvalCLM.toLinearMap canonicalEvalCLM_bijective
  continuous_toFun := canonicalEvalCLM.continuous
  continuous_invFun := by
    have := hF.isUniformAddGroup; have := hF.t2Space
    have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
    let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
    have : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
    let e : E ≃ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
      LinearEquiv.ofBijective canonicalEvalCLM.toLinearMap canonicalEvalCLM_bijective
    refine continuous_of_continuousAt_zero e.symm ?_
    rw [ContinuousAt, map_zero,
      ((withSeminorms_bounded (𝕜 := 𝕜) (E := StrongDual 𝕜 E)).hasBasis_zero_ball).tendsto_iff
        (PolynormableSpace.hasBasis_zero_ball 𝕜 E)]
    intro p hp
    let S : Set E := p.closedBall 0 (1 / 2)
    have hS_abs : AbsConvex 𝕜 S :=
      ⟨p.balanced_closedBall_zero (1 / 2),
        convex_RCLike_iff_convex_real.mpr (p.convex_closedBall 0 (1 / 2))⟩
    have hS_closed : IsClosed S := isClosed_le (hp.comp (continuous_id.sub continuous_const))
      continuous_const
    have hS_ne : S.Nonempty := ⟨0, by simp [S]⟩
    let H : Set (StrongDual 𝕜 E) := StrongDual.polar 𝕜 S
    have hH_bdd : IsVonNBounded 𝕜 H := by
      rw [(withSeminorms_bounded (𝕜 := 𝕜) (E := E)).isVonNBounded_iff_seminorm_bddAbove]
      rintro ⟨B, hB⟩
      obtain ⟨M, hM_pos, hM⟩ :=
        (PolynormableSpace.withSeminorms 𝕜 E).isVonNBounded_iff_seminorm_bounded.mp hB ⟨p, hp⟩
      refine ⟨2 * M, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      rw [boundedSeminorm_le_iff]
      refine ⟨by linarith, fun x hx ↦ ?_⟩
      have hmem : (((2 * M)⁻¹ : ℝ) : 𝕜) • x ∈ S := by
        rw [Seminorm.mem_closedBall_zero, map_smul_eq_mul, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr (by linarith))]
        calc (2 * M)⁻¹ * p x ≤ (2 * M)⁻¹ * M :=
              mul_le_mul_of_nonneg_left (hM x hx).le (inv_nonneg.mpr (by linarith))
          _ = 1 / 2 := by field_simp [hM_pos.ne']
      have h1 := (StrongDual.mem_polar_iff (𝕜 := 𝕜) S).mp hf _ hmem
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (by linarith)),
        inv_mul_le_iff₀ (by linarith), mul_one] at h1
      exact h1
    refine ⟨({⟨H, hH_bdd⟩}, 1), one_pos, fun Φ hΦ ↦ ?_⟩
    rw [Seminorm.mem_ball_zero, Finset.sup_singleton] at hΦ
    have hx_bip : e.symm Φ ∈ (topDualPairing 𝕜 E).polar (StrongDual.polar 𝕜 S) := by
      intro f hf
      have heval : f (e.symm Φ) = Φ f := by
        have h1 : canonicalEvalCLM (e.symm Φ) = Φ := e.apply_symm_apply Φ
        simpa only [canonicalEvalCLM_apply] using DFunLike.congr_fun h1 f
      change ‖f (e.symm Φ)‖ ≤ 1
      rw [heval]
      exact (norm_apply_le_boundedSeminorm hH_bdd Φ hf).trans hΦ.le
    rw [hS_abs.bipolar_eq_closure hS_ne, hS_closed.closure_eq,
      Seminorm.mem_closedBall_zero] at hx_bip
    rw [Seminorm.mem_ball_zero]
    exact lt_of_le_of_lt hx_bip (by norm_num)

@[simp]
theorem canonicalEvalCLE_apply [MontelSpace 𝕜 E] (x : E) (f : StrongDual 𝕜 E) :
    canonicalEvalCLE (𝕜 := 𝕜) x f = f x := by rfl

/-- The strong dual of a Fréchet–Montel space is a Montel space. -/
theorem montelSpace_of_frechet_montel [MontelSpace 𝕜 E] :
    MontelSpace 𝕜 (StrongDual 𝕜 E) := by
  have := hF.isUniformAddGroup; have := hF.t2Space
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have hbar : BarrelledSpace 𝕜 E := IsFrechetSpace.barrelledSpace
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
  refine ⟨fun H hH_closed hH_bdd ↦ ?_⟩
  have hpt : ∀ x : E, BddAbove ((fun f : StrongDual 𝕜 E ↦ ‖f x‖) '' H) := fun x ↦ by
    have hx : IsVonNBounded 𝕜 ({x} : Set E) := isVonNBounded_singleton x
    obtain ⟨C, _, hC⟩ :=
      (withSeminorms_bounded (𝕜 := 𝕜) (E := E)).isVonNBounded_iff_seminorm_bounded.mp hH_bdd
        ⟨{x}, hx⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact (norm_apply_le_boundedSeminorm hx f (mem_singleton x)).trans (hC f hf).le
  obtain ⟨U, hU, hHU⟩ := (barrelledSpace_iff_polar_of_pointwise_bddAbove (𝕜 := 𝕜)).mp hbar H hpt
  let P : Set (StrongDual 𝕜 E) := StrongDual.polar 𝕜 U
  have hP_equi : Equicontinuous (fun f : P ↦ (f.1 : E → 𝕜)) :=
    (StrongDual.equicontinuous_iff_exists_mem_nhds_polar (𝕜 := 𝕜) (H := P)).mpr ⟨U, hU, Subset.rfl⟩
  have hP_weak_cpt : IsCompact (WeakDual.polar 𝕜 U) :=
    WeakDual.isCompact_polar_of_mem_nhds hU
  let eC : StrongDual 𝕜 E ≃L[𝕜] (E →L_c[𝕜] 𝕜) :=
    ContinuousLinearEquiv.toCompactConvergenceCLM (RingHom.id 𝕜) E 𝕜
  have hP_cpt : IsCompact P := by
    let φ : P → (E → 𝕜) := fun f ↦ (f.1 : E → 𝕜)
    let 𝔖 : Set (Set E) := {K : Set E | IsCompact K}
    have h𝔖_cov : ⋃₀ 𝔖 = univ := eq_univ_iff_forall.mpr fun x ↦
      ⟨{x}, isCompact_singleton, mem_singleton x⟩
    have h𝔖_eq : ∀ K ∈ 𝔖, EquicontinuousOn φ K := fun K _ ↦ hP_equi.equicontinuousOn K
    have hind_c : IsInducing (UniformOnFun.ofFun 𝔖 ∘ φ) := by
      have h1 : IsInducing (fun f : E →L_c[𝕜] 𝕜 ↦ UniformOnFun.ofFun 𝔖 (f : E → 𝕜)) :=
        (UniformConvergenceCLM.isEmbedding_coeFn (RingHom.id 𝕜) 𝕜 𝔖).isInducing
      have h2 : IsInducing (fun f : P ↦ eC f.1) :=
        eC.toHomeomorph.isInducing.comp IsInducing.subtypeVal
      exact h1.comp h2
    have hind_pi : IsInducing φ :=
      (EquicontinuousOn.isInducing_uniformOnFun_iff_pi h𝔖_cov (fun _ h ↦ h) h𝔖_eq).mp hind_c
    have hind_w : IsInducing (fun f : P ↦ StrongDual.toWeakDual f.1) := by
      have hw : IsInducing (fun f : WeakDual 𝕜 E ↦ (f : E → 𝕜)) :=
        (WeakBilin.isEmbedding ContinuousLinearMap.coe_injective).isInducing
      exact hw.of_comp_iff.mp hind_pi
    have hrange : range (fun f : P ↦ StrongDual.toWeakDual f.1) = WeakDual.polar 𝕜 U := by
      ext g
      constructor
      · rintro ⟨⟨f, hf⟩, rfl⟩; exact hf
      · intro hg; exact ⟨⟨g, hg⟩, rfl⟩
    have hcompP : CompactSpace P := by
      rw [← isCompact_univ_iff, hind_w.isCompact_iff, image_univ, hrange]
      exact hP_weak_cpt
    exact isCompact_iff_compactSpace.mpr hcompP
  exact hP_cpt.of_isClosed_subset hH_closed hHU

/-- The strong dual of a Fréchet–Montel space is barrelled. -/
theorem barrelledSpace_of_frechet_montel [MontelSpace 𝕜 E] :
    BarrelledSpace 𝕜 (StrongDual 𝕜 E) := by
  have := hF.isUniformAddGroup; have := hF.t2Space
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
  have : LocallyConvexSpace ℝ (StrongDual 𝕜 E) :=
    (withSeminorms_bounded (𝕜 := 𝕜) (E := E)).toLocallyConvexSpace
  rw [barrelledSpace_iff_forall_isBarrel_mem_nhds (𝕜 := 𝕜)]
  intro T hT
  let B : Set E := {x : E | ∀ f ∈ T, ‖f x‖ ≤ 1}
  have hB_bdd : IsVonNBounded 𝕜 B := by
    rw [Bornology.isVonNBounded_iff_forall_strongDual_isBounded (𝕜 := 𝕜)]
    intro f
    obtain ⟨r, hr_pos, hr⟩ := (hT.absorbent f).exists_pos
    rw [isBounded_iff_forall_norm_le]
    refine ⟨r, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g, hgT, hfg⟩ := hr r (by rw [Real.norm_of_nonneg hr_pos.le]) (mem_singleton f)
    have hfeq : f = (r : 𝕜) • g := ((RCLike.real_smul_eq_coe_smul r g).symm.trans hfg).symm
    rw [hfeq, smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos hr_pos]
    calc r * ‖g x‖ ≤ r * 1 := mul_le_mul_of_nonneg_left (hx g hgT) hr_pos.le
      _ = r := mul_one r
  have hpol_sub : StrongDual.polar 𝕜 B ⊆ T := by
    intro f hf
    have hbip : f ∈ (topDualPairing 𝕜 (StrongDual 𝕜 E)).polar (StrongDual.polar 𝕜 T) := by
      intro Φ hΦ
      let x : E := (canonicalEvalCLE (𝕜 := 𝕜)).symm Φ
      have hxΦ : canonicalEvalCLM x = Φ := (canonicalEvalCLE (𝕜 := 𝕜)).apply_symm_apply Φ
      have hxB : x ∈ B := fun g hg ↦ by
        have h1 := (StrongDual.mem_polar_iff (𝕜 := 𝕜) T).mp hΦ g hg
        rwa [← hxΦ, canonicalEvalCLM_apply] at h1
      change ‖Φ f‖ ≤ 1
      rw [← hxΦ, canonicalEvalCLM_apply]
      exact (StrongDual.mem_polar_iff (𝕜 := 𝕜) B).mp hf x hxB
    rw [hT.absConvex.bipolar_eq_closure hT.nonempty, hT.isClosed.closure_eq] at hbip
    exact hbip
  refine Filter.mem_of_superset ?_ hpol_sub
  have hball : (boundedSeminorm B hB_bdd).ball 0 1 ∈ 𝓝 (0 : StrongDual 𝕜 E) :=
    Seminorm.ball_mem_nhds
      ((withSeminorms_bounded (𝕜 := 𝕜) (E := E)).continuous_seminorm ⟨B, hB_bdd⟩) one_pos
  refine Filter.mem_of_superset hball fun f hf x hx ↦ ?_
  rw [Seminorm.mem_ball_zero] at hf
  exact (norm_apply_le_boundedSeminorm hB_bdd f hx).trans hf.le

end StrongDual

end ReflexivityMontelBarrelled

/-! ### Section 3: Nuclearity of the strong dual of a nuclear Fréchet space -/

section NuclearDualProof

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

private theorem dualMap_mem_nuclearOperators {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] {S : X →L[𝕜] Y} (hS : S ∈ TauCeti.nuclearOperators 𝕜 X Y) :
    ContinuousLinearMap.precomp (𝕜₃ := 𝕜) 𝕜 S ∈
      TauCeti.nuclearOperators 𝕜 (StrongDual 𝕜 Y) (StrongDual 𝕜 X) := by
  obtain ⟨g, z, hgz_sum, hS_sum⟩ := TauCeti.mem_nuclearOperators_iff_exists_hasSum.mp hS
  let ev : ℕ → StrongDual 𝕜 (StrongDual 𝕜 Y) := fun n ↦
    (ContinuousLinearMap.apply 𝕜 𝕜 (z n))
  have hev_norm : ∀ n, ‖ev n‖ ≤ ‖z n‖ := fun n ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ ↦ ?_
    simpa [ev, mul_comm] using φ.le_opNorm (z n)
  have hsum_norm : Summable fun n ↦ ‖ev n‖ * ‖g n‖ := by
    refine (hgz_sum.congr fun n ↦ mul_comm _ _).of_nonneg_of_le
      (fun n ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun n ↦
        mul_le_mul_of_nonneg_right (hev_norm n) (norm_nonneg _)
  rw [TauCeti.mem_nuclearOperators_iff_exists_hasSum]
  refine ⟨ev, g, hsum_norm, fun φ ↦ ?_⟩
  have hterm_sum : Summable fun n ↦ ev n φ • g n := by
    refine Summable.of_norm_bounded (g := fun n ↦ ‖φ‖ * (‖g n‖ * ‖z n‖))
      (hgz_sum.mul_left ‖φ‖) fun n ↦ ?_
    rw [norm_smul]
    calc ‖ev n φ‖ * ‖g n‖ = ‖φ (z n)‖ * ‖g n‖ := rfl
      _ ≤ (‖φ‖ * ‖z n‖) * ‖g n‖ := mul_le_mul_of_nonneg_right (φ.le_opNorm (z n)) (norm_nonneg _)
      _ = ‖φ‖ * (‖g n‖ * ‖z n‖) := by ring
  have hhas : HasSum (fun n ↦ ev n φ • g n) (∑' n, ev n φ • g n) := hterm_sum.hasSum
  convert hhas using 1
  ext x
  have h1 : HasSum (fun n ↦ (ev n φ • g n) x) ((∑' n, ev n φ • g n) x) :=
    hhas.map (ContinuousLinearMap.apply 𝕜 𝕜 x).toAddMonoidHom
      (ContinuousLinearMap.apply 𝕜 𝕜 x).continuous
  have h2 : HasSum (fun n ↦ φ (g n x • z n)) (φ (S x)) :=
    (hS_sum x).map φ.toAddMonoidHom φ.continuous
  have heq : (fun n ↦ (ev n φ • g n) x) = fun n ↦ φ (g n x • z n) := funext fun n ↦ by
    simp [ev, map_smul, smul_eq_mul, mul_comm]
  rw [heq] at h1
  exact h2.unique h1

private noncomputable def weightedHilbertSub (h : ℕ → Seminorm 𝕜 E) (ω : ℕ → ℝ) :
    Submodule 𝕜 (lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) where
  carrier := {u | ∃ x : E, ∀ k : ℕ, u k = (ω k : 𝕜) • (h k).toLocalCompletion x}
  add_mem' := by
    rintro u v ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, fun k ↦ by simp only [lp.coeFn_add, Pi.add_apply, hx k, hy k, map_add, smul_add]⟩
  zero_mem' := ⟨0, fun k ↦ by simp⟩
  smul_mem' := by
    rintro c u ⟨x, hx⟩
    exact ⟨c • x, fun k ↦ by
      simp only [lp.coeFn_smul, Pi.smul_apply, hx k, map_smul]; rw [smul_comm]⟩

private noncomputable def mkWeighted (h : ℕ → Seminorm 𝕜 E) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k)
    (x : E) (hx : Summable fun k : ℕ ↦ (ω k * h k x) ^ 2) : weightedHilbertSub h ω :=
  ⟨⟨fun k ↦ (ω k : 𝕜) • (h k).toLocalCompletion x, by
    change Memℓp (fun k ↦ (ω k : 𝕜) • (h k).toLocalCompletion x) 2
    rw [memℓp_gen_iff (by norm_num)]
    exact hx.congr fun k ↦ by simp [norm_smul, abs_of_pos (hω k)]⟩, ⟨x, fun _ ↦ rfl⟩⟩

private theorem norm_sq_mkWeighted (h : ℕ → Seminorm 𝕜 E) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k)
    (x : E) (hx : Summable fun k : ℕ ↦ (ω k * h k x) ^ 2) :
    ‖mkWeighted h hω x hx‖ ^ 2 = ∑' k : ℕ, (ω k * h k x) ^ 2 := by
  change ‖(mkWeighted h hω x hx : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2)‖ ^ 2 = _
  have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (mkWeighted h hω x hx : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
  rw [hlp]; exact tsum_congr fun k ↦ by simp [mkWeighted, norm_smul, abs_of_pos (hω k)]

private theorem isClosed_weightedHilbertSub [UniformSpace E] [hF : IsFrechetSpace 𝕜 E]
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k) :
    IsClosed (weightedHilbertSub h ω : Set (lp (fun k : ℕ ↦ (h k).LocalCompletion) 2)) := by
  have := hF.isUniformAddGroup; have := hF.t2Space; have := hF.completeSpace
  rw [← isSeqClosed_iff_isClosed]
  intro u u₀ hu hlim
  choose x hx using hu
  have hx_cauchy : CauchySeq x := by
    have hbasis : (𝓤 E).HasBasis (fun sr : Finset ℕ × ℝ ↦ 0 < sr.2)
        (fun sr ↦ {ab : E × E | ab.2 - ab.1 ∈ (sr.1.sup h).ball 0 sr.2}) := by
      rw [uniformity_eq_comap_nhds_zero E]; exact h_ws.hasBasis_zero_ball.comap _
    rw [hbasis.cauchySeq_iff]
    rintro ⟨s, ε⟩ hε
    have hc := Metric.cauchySeq_iff.mp hlim.cauchySeq
    have hstep : ∀ k ∈ s, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, h k (x n - x m) < ε := fun k _ ↦ by
      obtain ⟨N, hN⟩ := hc (ω k * ε) (mul_pos (hω k) hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hcoord := (lp.norm_apply_le_norm (by norm_num) (u n - u m) k).trans_lt
        (by simpa [dist_eq_norm] using hN n hn m hm)
      have hsub : (u n - u m) k = (ω k : 𝕜) • (h k).toLocalCompletion (x n - x m) := by
        simp only [lp.coeFn_sub, Pi.sub_apply, hx n k, hx m k, map_sub, smul_sub]
      rw [hsub, norm_smul, RCLike.norm_ofReal, abs_of_pos (hω k),
        Seminorm.norm_toLocalCompletion] at hcoord
      exact lt_of_mul_lt_mul_left hcoord (hω k).le
    choose N hN using hstep
    refine ⟨s.attach.sup (fun k ↦ N k.1 k.2), fun m hm n hn ↦ ?_⟩
    change x n - x m ∈ (s.sup h).ball 0 ε
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hε fun k hk ↦ ?_
    have hNk : N k hk ≤ s.attach.sup (fun j ↦ N j.1 j.2) :=
      Finset.le_sup (f := fun j : {j // j ∈ s} ↦ N j.1 j.2) (Finset.mem_attach s ⟨k, hk⟩)
    exact hN k hk m (hNk.trans hm) n (hNk.trans hn)
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hx_cauchy
  refine ⟨x₀, fun k ↦ ?_⟩
  have h1 : Tendsto (fun n ↦ u n k) atTop (𝓝 (u₀ k)) :=
    ((lp.evalCLM 𝕜 (fun k : ℕ ↦ (h k).LocalCompletion) (p := 2) k).continuous.tendsto u₀).comp hlim
  have h2 : Tendsto (fun n ↦ (ω k : 𝕜) • (h k).toLocalCompletion (x n)) atTop
      (𝓝 ((ω k : 𝕜) • (h k).toLocalCompletion x₀)) :=
    (((continuous_const_smul (ω k : 𝕜)).comp
      ((h k).continuous_toLocalCompletion (h_ws.continuous_seminorm k))).tendsto x₀).comp hx₀
  rw [show (fun n ↦ u n k) = fun n ↦ (ω k : 𝕜) • (h k).toLocalCompletion (x n)
    from funext fun n ↦ hx n k] at h1
  exact tendsto_nhds_unique h1 h2

private theorem weightedHilbertSub_unique [UniformSpace E] [hF : IsFrechetSpace 𝕜 E]
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k)
    {u : weightedHilbertSub h ω} {x₁ x₂ : E}
    (h₁ : ∀ k, (u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k =
      (ω k : 𝕜) • (h k).toLocalCompletion x₁)
    (h₂ : ∀ k, (u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k =
      (ω k : 𝕜) • (h k).toLocalCompletion x₂) : x₁ = x₂ := by
  have := hF.t2Space; have := hF.isUniformAddGroup
  have hzero : ∀ k, h k (x₁ - x₂) = 0 := fun k ↦ by
    have hω_ne : (ω k : 𝕜) ≠ 0 := by exact_mod_cast (hω k).ne'
    have hlc := smul_right_injective _ hω_ne ((h₁ k).symm.trans (h₂ k))
    rw [← Seminorm.norm_toLocalCompletion, map_sub, hlc, sub_self, norm_zero]
  apply eq_of_sub_eq_zero; by_contra hne
  obtain ⟨⟨s, r⟩, hr, hsub⟩ := h_ws.hasBasis_zero_ball.mem_iff.mp
    (isClosed_singleton.isOpen_compl.mem_nhds (by simp [Ne.symm hne] : (0 : E) ∈ ({x₁ - x₂}ᶜ)))
  refine hsub ?_ rfl
  rw [Seminorm.mem_ball_zero]
  exact Seminorm.finset_sup_apply_lt hr fun k _ ↦ by simpa [hzero k] using hr

private noncomputable def weightedToE [UniformSpace E] [IsFrechetSpace 𝕜 E]
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k) :
    weightedHilbertSub h ω →L[𝕜] E := by
  have := (‹IsFrechetSpace 𝕜 E›).isUniformAddGroup
  let f : weightedHilbertSub h ω →ₗ[𝕜] E :=
    { toFun := fun u ↦ u.2.choose
      map_add' := fun u v ↦
        weightedHilbertSub_unique h_ws hω (u := u + v) (u + v).2.choose_spec fun k ↦ by
          simp only [Submodule.coe_add, lp.coeFn_add, Pi.add_apply, u.2.choose_spec k,
            v.2.choose_spec k, map_add, smul_add]
      map_smul' := fun c u ↦
        weightedHilbertSub_unique h_ws hω (u := c • u) (c • u).2.choose_spec fun k ↦ by
          simp only [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, u.2.choose_spec k, map_smul,
            RingHom.id_apply]; rw [smul_comm] }
  refine ContinuousLinearMap.mk f (WithSeminorms.continuous_of_isBounded
    (norm_withSeminorms 𝕜 (weightedHilbertSub h ω)) h_ws f fun k ↦ ?_)
  refine ⟨{()}, ⟨(ω k)⁻¹, inv_nonneg.mpr (hω k).le⟩, fun u ↦ ?_⟩
  rw [Finset.sup_singleton]
  have h1 : ‖(u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k‖ ≤ ‖u‖ :=
    lp.norm_apply_le_norm (by norm_num) (u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k
  rw [u.2.choose_spec k, norm_smul, RCLike.norm_ofReal, abs_of_pos (hω k),
    Seminorm.norm_toLocalCompletion] at h1
  exact (le_inv_mul_iff₀ (hω k)).mpr h1

private theorem weightedToE_spec [UniformSpace E] [IsFrechetSpace 𝕜 E]
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k)
    (u : weightedHilbertSub h ω) (k : ℕ) :
    (u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k =
      (ω k : 𝕜) • (h k).toLocalCompletion (weightedToE h_ws hω u) :=
  u.2.choose_spec k

private theorem weightedToE_mkWeighted [UniformSpace E] [IsFrechetSpace 𝕜 E]
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h) {ω : ℕ → ℝ} (hω : ∀ k, 0 < ω k)
    (x : E) (hx : Summable fun k : ℕ ↦ (ω k * h k x) ^ 2) :
    weightedToE h_ws hω (mkWeighted h hω x hx) = x :=
  weightedHilbertSub_unique h_ws hω (weightedToE_spec h_ws hω _) (fun _ ↦ rfl)

/-- Every closed subspace of a Hilbert space's strong dual admits a continuous linear left inverse
of its isometric inclusion, obtained by transporting the orthogonal projection through the Riesz
representation `InnerProductSpace.toDual`. -/
private theorem exists_leftInverse_of_linearIsometry_strongDual {K X : Type*}
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (I : X →ₗᵢ[𝕜] StrongDual 𝕜 K) :
    ∃ R : StrongDual 𝕜 K →L[𝕜] X, R.comp I.toContinuousLinearMap = ContinuousLinearMap.id 𝕜 X := by
  let td := InnerProductSpace.toDual 𝕜 K
  let V : Submodule 𝕜 K :=
    { carrier := td.symm '' (LinearMap.range I.toLinearMap : Set (StrongDual 𝕜 K))
      add_mem' := by
        rintro _ _ ⟨_, ⟨x, rfl⟩, rfl⟩ ⟨_, ⟨y, rfl⟩, rfl⟩
        refine ⟨I (x + y), ⟨x + y, rfl⟩, ?_⟩
        rw [map_add, map_add]; rfl
      zero_mem' := ⟨0, ⟨0, map_zero I⟩, map_zero td.symm⟩
      smul_mem' := by
        rintro c _ ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨I ((starRingEnd 𝕜 c) • x), ⟨(starRingEnd 𝕜 c) • x, rfl⟩, ?_⟩
        rw [map_smul, td.symm.map_smulₛₗ, starRingEnd_self_apply]; rfl }
  have hI_closed : IsClosed (LinearMap.range I.toLinearMap : Set (StrongDual 𝕜 K)) :=
    I.isometry.isClosedEmbedding.isClosed_range
  have hV_closed : IsClosed (V : Set K) := by
    have heq : (V : Set K) = td ⁻¹' (LinearMap.range I.toLinearMap : Set (StrongDual 𝕜 K)) := by
      ext v; constructor
      · rintro ⟨w, hw, rfl⟩; simpa using hw
      · intro hv; exact ⟨td v, hv, td.symm_apply_apply v⟩
    rw [heq]
    exact hI_closed.preimage td.continuous
  have : CompleteSpace V := hV_closed.completeSpace_coe
  have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  let P : StrongDual 𝕜 K →L[𝕜] StrongDual 𝕜 K :=
    { toFun := fun ψ ↦ td (V.starProjection (td.symm ψ))
      map_add' := fun ψ₁ ψ₂ ↦ by simp only [map_add]
      map_smul' := fun c ψ ↦ by
        simp only [RingHom.id_apply, td.symm.map_smulₛₗ, map_smul, td.map_smulₛₗ,
          starRingEnd_self_apply]
      cont := td.continuous.comp (V.starProjection.continuous.comp td.symm.continuous) }
  have hP_mem : ∀ ψ, P ψ ∈ LinearMap.range I.toLinearMap := fun ψ ↦ by
    have hv : (V.starProjection (td.symm ψ) : K) ∈ V := by
      have : V.starProjection (td.symm ψ) = (V.orthogonalProjectionOnto (td.symm ψ) : K) := rfl
      rw [this]
      exact (V.orthogonalProjectionOnto (td.symm ψ)).2
    rcases hv with ⟨w, hw, hEq⟩
    change td (V.starProjection (td.symm ψ)) ∈ _
    rw [← hEq, td.apply_symm_apply]
    exact hw
  let W : Submodule 𝕜 (StrongDual 𝕜 K) := LinearMap.range I.toLinearMap
  let IW : X →ₗᵢ[𝕜] W :=
    { toLinearMap := I.toLinearMap.codRestrict W fun x ↦ LinearMap.mem_range_self _ x
      norm_map' := fun x ↦ I.norm_map x }
  let eW : X ≃ₗᵢ[𝕜] W := LinearIsometryEquiv.ofSurjective IW fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  let R : StrongDual 𝕜 K →L[𝕜] X :=
    eW.symm.toLinearIsometry.toContinuousLinearMap.comp (P.codRestrict W hP_mem)
  refine ⟨R, ContinuousLinearMap.ext fun x ↦ ?_⟩
  have hPx : P (I x) = I x := by
    have hmemV : td.symm (I x) ∈ V := ⟨I x, ⟨x, rfl⟩, rfl⟩
    have hproj : V.starProjection (td.symm (I x)) = td.symm (I x) :=
      Submodule.starProjection_eq_self_iff.mpr hmemV
    change td (V.starProjection (td.symm (I x))) = I x
    rw [hproj, td.apply_symm_apply]
  have hsub : P.codRestrict W hP_mem (I x) = eW x := Subtype.ext hPx
  change eW.symm (P.codRestrict W hP_mem (I x)) = x
  rw [hsub, eW.symm_apply_apply]

private noncomputable def shiftOp {H : ℕ → Type*} [∀ k, NormedAddCommGroup (H k)]
    [∀ k, NormedSpace 𝕜 (H k)] (α : ℕ → ℝ) (hα_pos : ∀ k, 0 < α k)
    (j : ∀ k, H (k + 1) →L[𝕜] H k) (hα_jk : ∀ k, α k * ‖j k‖ ≤ 1) :
    lp H 2 →L[𝕜] lp H 2 := by
  have hbound : ∀ (u : lp H 2) (k : ℕ), ‖((α k : ℝ) : 𝕜) • j k (u (k + 1))‖ ≤ ‖u (k + 1)‖ := by
    intro u k
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (hα_pos k)]
    calc α k * ‖j k (u (k + 1))‖ ≤ α k * (‖j k‖ * ‖u (k + 1)‖) :=
          mul_le_mul_of_nonneg_left ((j k).le_opNorm _) (hα_pos k).le
      _ = (α k * ‖j k‖) * ‖u (k + 1)‖ := by ring
      _ ≤ 1 * ‖u (k + 1)‖ := mul_le_mul_of_nonneg_right (hα_jk k) (norm_nonneg _)
      _ = ‖u (k + 1)‖ := one_mul _
  let Tfun : lp H 2 →ₗ[𝕜] lp H 2 :=
    { toFun := fun u ↦ ⟨fun k ↦ ((α k : ℝ) : 𝕜) • j k (u (k + 1)), by
        change Memℓp (fun k ↦ ((α k : ℝ) : 𝕜) • j k (u (k + 1))) 2
        rw [memℓp_gen_iff (by norm_num)]
        have hu2 : Summable fun k : ℕ ↦ ‖u (k + 1)‖ ^ (2 : ℝ) := by
          have h2 := lp.memℓp u
          rw [memℓp_gen_iff (by norm_num)] at h2
          exact h2.comp_injective Nat.succ_injective
        refine hu2.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound u k) 2⟩
      map_add' := fun u v ↦ by
        apply lp.ext; funext k
        simp only [lp.coeFn_add, Pi.add_apply, map_add, smul_add]
      map_smul' := fun a u ↦ by
        apply lp.ext; funext k
        simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply]
        exact smul_comm ((α k : ℝ) : 𝕜) a (j k (u (k + 1))) }
  refine Tfun.mkContinuous 1 fun u ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (Tfun u)
  have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) u
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  rw [h1, h2]
  have hu2 : Summable fun k : ℕ ↦ ‖u k‖ ^ 2 := by
    have hm := lp.memℓp u
    rw [memℓp_gen_iff (by norm_num)] at hm
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hm
  have hT2 : Summable fun k : ℕ ↦ ‖Tfun u k‖ ^ 2 := by
    have hm := lp.memℓp (Tfun u)
    rw [memℓp_gen_iff (by norm_num)] at hm
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hm
  have hshift : ∑' k : ℕ, ‖u (k + 1)‖ ^ 2 ≤ ∑' k : ℕ, ‖u k‖ ^ 2 := by
    rw [hu2.tsum_eq_zero_add]
    linarith [sq_nonneg ‖u 0‖]
  refine (hT2.tsum_le_tsum (fun k ↦ ?_) (hu2.comp_injective Nat.succ_injective)).trans hshift
  exact pow_le_pow_left₀ (norm_nonneg _) (hbound u k) 2

private theorem shiftOp_apply {H : ℕ → Type*} [∀ k, NormedAddCommGroup (H k)]
    [∀ k, NormedSpace 𝕜 (H k)] (α : ℕ → ℝ) (hα_pos : ∀ k, 0 < α k)
    (j : ∀ k, H (k + 1) →L[𝕜] H k) (hα_jk : ∀ k, α k * ‖j k‖ ≤ 1) (u : lp H 2) (k : ℕ) :
    shiftOp α hα_pos j hα_jk u k = ((α k : ℝ) : 𝕜) • j k (u (k + 1)) := rfl

private theorem shiftOp_mem_nuclearOperators {H : ℕ → Type*} [∀ k, NormedAddCommGroup (H k)]
    [∀ k, NormedSpace 𝕜 (H k)] [∀ k, CompleteSpace (H k)]
    (α : ℕ → ℝ) (hα_pos : ∀ k, 0 < α k) (j : ∀ k, H (k + 1) →L[𝕜] H k)
    (hα_jk : ∀ k, α k * ‖j k‖ ≤ 1)
    (fk : ∀ k, ℕ → StrongDual 𝕜 (H (k + 1))) (yk : ∀ k, ℕ → H k)
    (hfy_sum : ∀ k, Summable fun m ↦ ‖fk k m‖ * ‖yk k m‖)
    (hjk_sum : ∀ k v, HasSum (fun m ↦ fk k m v • yk k m) (j k v))
    (hcol : Summable fun k ↦ α k * ∑' m, ‖fk k m‖ * ‖yk k m‖) :
    shiftOp α hα_pos j hα_jk ∈ TauCeti.nuclearOperators 𝕜 (lp H 2) (lp H 2) := by
  let F : ℕ × ℕ → StrongDual 𝕜 (lp H 2) := fun km ↦
    ((α km.1 : ℝ) : 𝕜) • ((fk km.1 km.2).comp (lp.evalCLM 𝕜 H (p := 2) (km.1 + 1)))
  let Y : ℕ × ℕ → lp H 2 := fun km ↦ lp.single 2 km.1 (yk km.1 km.2)
  have hcost_km : ∀ k m, ‖F (k, m)‖ * ‖Y (k, m)‖ ≤ α k * (‖fk k m‖ * ‖yk k m‖) := fun k m ↦ by
    have hF_le : ‖F (k, m)‖ ≤ α k * ‖fk k m‖ := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (hα_pos k)]
      refine mul_le_mul_of_nonneg_left ?_ (hα_pos k).le
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
      exact ((fk k m).le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm (by norm_num) u (k + 1)) (norm_nonneg _))
    have hY_eq : ‖Y (k, m)‖ = ‖yk k m‖ := lp.norm_single (by norm_num) k (yk k m)
    rw [hY_eq]
    calc ‖F (k, m)‖ * ‖yk k m‖ ≤ (α k * ‖fk k m‖) * ‖yk k m‖ :=
          mul_le_mul_of_nonneg_right hF_le (norm_nonneg _)
      _ = α k * (‖fk k m‖ * ‖yk k m‖) := by ring
  have hcost_sum : Summable fun km : ℕ × ℕ ↦ ‖F km‖ * ‖Y km‖ := by
    have hrow : ∀ k, Summable fun m ↦ α k * (‖fk k m‖ * ‖yk k m‖) :=
      fun k ↦ (hfy_sum k).mul_left (α k)
    have hcol' : Summable fun k ↦ ∑' m, α k * (‖fk k m‖ * ‖yk k m‖) :=
      hcol.congr fun k ↦ (tsum_mul_left (a := α k)).symm
    have hprod : Summable fun km : ℕ × ℕ ↦ α km.1 * (‖fk km.1 km.2‖ * ‖yk km.1 km.2‖) :=
      (summable_prod_of_nonneg fun km ↦ mul_nonneg (hα_pos km.1).le
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr ⟨hrow, hcol'⟩
    exact hprod.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      fun ⟨k, m⟩ ↦ hcost_km k m
  have hT_hasSum : ∀ u : lp H 2, HasSum (fun km : ℕ × ℕ ↦ F km u • Y km)
      (shiftOp α hα_pos j hα_jk u) := fun u ↦ by
    have hsum_u : Summable fun km : ℕ × ℕ ↦ F km u • Y km := by
      refine Summable.of_norm_bounded (hcost_sum.mul_right ‖u‖) fun km ↦ ?_
      rw [norm_smul]
      calc ‖F km u‖ * ‖Y km‖ ≤ (‖F km‖ * ‖u‖) * ‖Y km‖ :=
            mul_le_mul_of_nonneg_right ((F km).le_opNorm u) (norm_nonneg _)
        _ = ‖F km‖ * ‖Y km‖ * ‖u‖ := by ring
    have hhas := hsum_u.hasSum
    convert hhas using 1
    apply lp.ext; funext k
    have hev := hhas.map (lp.evalCLM 𝕜 H (p := 2) k).toAddMonoidHom
      (lp.evalCLM 𝕜 H (p := 2) k).continuous
    have htsum_eq : (∑' km : ℕ × ℕ, F km u • Y km) k =
        ∑' km : ℕ × ℕ, (F km u • Y km) k := hev.tsum_eq.symm
    rw [htsum_eq]
    have hsum_k : Summable fun km : ℕ × ℕ ↦ (F km u • Y km) k := hev.summable
    have hprod_eq := hsum_k.tsum_prod' (fun k' ↦ hsum_k.comp_injective
      (fun _ _ hEq ↦ congrArg Prod.snd hEq : Injective fun m : ℕ ↦ (k', m)))
    rw [hprod_eq, tsum_eq_single k]
    · have hterm : ∀ m, (F (k, m) u • Y (k, m)) k =
          ((α k : ℝ) : 𝕜) • (fk k m (u (k + 1)) • yk k m) := fun m ↦ by
        simp only [F, Y, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, Pi.single_eq_same,
          smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, smul_smul]
        rfl
      simp_rw [hterm]
      have hsm := (hjk_sum k (u (k + 1))).map
        ((((α k : ℝ) : 𝕜) • ContinuousLinearMap.id 𝕜 (H k)).toAddMonoidHom)
        (continuous_const_smul ((α k : ℝ) : 𝕜))
      exact hsm.tsum_eq.symm
    · intro k' hk'
      have hzero : ∀ m, (F (k', m) u • Y (k', m)) k = 0 := fun m ↦ by
        simp [Y, lp.single_apply, Ne.symm hk']
      simp [hzero]
  rw [← TauCeti.nuclearGauge_lt_top_iff]
  refine (TauCeti.nuclearGauge_le_tsum_of_hasSum hT_hasSum).trans_lt ?_
  have hne : ∑' km : ℕ × ℕ, ENNReal.ofReal (‖F km‖ * ‖Y km‖) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      hcost_sum]
    exact ENNReal.ofReal_ne_top
  have heq : (fun km : ℕ × ℕ ↦ ‖F km‖ₑ * ‖Y km‖ₑ) =
      fun km ↦ ENNReal.ofReal (‖F km‖ * ‖Y km‖) := funext fun km ↦ by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  rw [heq]
  exact lt_top_iff_ne_top.mpr hne

private theorem opNorm_comp_eq_boundedSeminorm [TopologicalSpace E]
    {K : Type*} [NormedAddCommGroup K] [NormedSpace 𝕜 K]
    (e : K →L[𝕜] E) (hD : IsVonNBounded 𝕜 (e '' Metric.closedBall (0 : K) 1))
    (φ : StrongDual 𝕜 E) :
    ‖φ.comp e‖ = StrongDual.boundedSeminorm (e '' Metric.closedBall (0 : K) 1) hD φ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (apply_nonneg _ _) fun u ↦ ?_
    by_cases hu : u = 0
    · simp [hu]
    · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hmem : ((‖u‖⁻¹ : ℝ) : 𝕜) • u ∈ Metric.closedBall (0 : K) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, RCLike.norm_ofReal,
          abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
      have h1 := StrongDual.norm_apply_le_boundedSeminorm hD φ (mem_image_of_mem e hmem)
      rw [map_smul, map_smul, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos] at h1
      simpa [mul_comm] using h1
  · rw [StrongDual.boundedSeminorm_le_iff]
    refine ⟨norm_nonneg _, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    exact ((φ.comp e).le_opNorm u).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hu (norm_nonneg _))

private noncomputable def dualLocalCompletionIsometry [TopologicalSpace E]
    {K : Type*} [NormedAddCommGroup K] [NormedSpace 𝕜 K]
    (e : K →L[𝕜] E) (hD : IsVonNBounded 𝕜 (e '' Metric.closedBall (0 : K) 1)) :
    (StrongDual.boundedSeminorm (e '' Metric.closedBall (0 : K) 1) hD).LocalCompletion →ₗᵢ[𝕜]
      StrongDual 𝕜 K :=
  let p := StrongDual.boundedSeminorm (e '' Metric.closedBall (0 : K) 1) hD
  let pre : StrongDual 𝕜 E →ₗ[𝕜] StrongDual 𝕜 K :=
    { toFun := fun φ ↦ φ.comp e, map_add' := fun _ _ ↦ by ext _; rfl
      map_smul' := fun _ _ ↦ by ext _; rfl }
  let fI : p.LocalCompletion →L[𝕜] StrongDual 𝕜 K :=
    p.localCompletionLift pre 1 fun φ ↦ by
      rw [one_mul]; exact (opNorm_comp_eq_boundedSeminorm e hD φ).le
  { toLinearMap := fI.toLinearMap
    norm_map' := fun w ↦ by
      induction w using p.localCompletionInduction with
      | hclosed => exact isClosed_eq (continuous_norm.comp fI.continuous) continuous_norm
      | ih φ =>
        simp only [ContinuousLinearMap.coe_coe, fI,
          Seminorm.localCompletionLift_apply_toLocalCompletion, Seminorm.norm_toLocalCompletion]
        exact opNorm_comp_eq_boundedSeminorm e hD φ }

private theorem dualLocalCompletionIsometry_toLocalCompletion [TopologicalSpace E]
    {K : Type*} [NormedAddCommGroup K] [NormedSpace 𝕜 K]
    (e : K →L[𝕜] E) (hD : IsVonNBounded 𝕜 (e '' Metric.closedBall (0 : K) 1))
    (φ : StrongDual 𝕜 E) :
    dualLocalCompletionIsometry e hD
      ((StrongDual.boundedSeminorm (e '' Metric.closedBall (0 : K) 1) hD).toLocalCompletion φ) =
        φ.comp e := by
  change (StrongDual.boundedSeminorm (e '' Metric.closedBall (0 : K) 1) hD).localCompletionLift
    ({ toFun := fun ψ ↦ ψ.comp e, map_add' := fun _ _ ↦ by ext _; rfl
       map_smul' := fun _ _ ↦ by ext _; rfl } : StrongDual 𝕜 E →ₗ[𝕜] StrongDual 𝕜 K)
    1 (fun ψ ↦ by rw [one_mul]; exact (opNorm_comp_eq_boundedSeminorm e hD ψ).le)
    ((StrongDual.boundedSeminorm (e '' Metric.closedBall (0 : K) 1) hD).toLocalCompletion φ) =
      φ.comp e
  rw [Seminorm.localCompletionLift_apply_toLocalCompletion]
  rfl

private theorem localLinking_mem_nuclearOperators_of_hilbert_factorization [TopologicalSpace E]
    {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace 𝕜 K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [NormedSpace 𝕜 K₂] [CompleteSpace K₂]
    (e₁ : K₁ →L[𝕜] E) (e₂ : K₂ →L[𝕜] E)
    (hD₁ : IsVonNBounded 𝕜 (e₁ '' Metric.closedBall (0 : K₁) 1))
    (hD₂ : IsVonNBounded 𝕜 (e₂ '' Metric.closedBall (0 : K₂) 1))
    {B : Set E} (hB : IsVonNBounded 𝕜 B)
    (hB_sub : B ⊆ e₁ '' Metric.closedBall (0 : K₁) 1)
    (hB_le : StrongDual.boundedSeminorm B hB ≤
      (1 : ℝ≥0) • StrongDual.boundedSeminorm (e₂ '' Metric.closedBall (0 : K₂) 1) hD₂)
    (S : K₁ →L[𝕜] K₂) (hS_nuc : S ∈ TauCeti.nuclearOperators 𝕜 K₁ K₂)
    (hSe : ∀ u : K₁, e₂ (S u) = e₁ u) :
    Seminorm.localLinking hB_le ∈ TauCeti.nuclearOperators 𝕜
      (StrongDual.boundedSeminorm (e₂ '' Metric.closedBall (0 : K₂) 1) hD₂).LocalCompletion
      (StrongDual.boundedSeminorm B hB).LocalCompletion := by
  let p₁ := StrongDual.boundedSeminorm (e₁ '' Metric.closedBall (0 : K₁) 1) hD₁
  let p₂ := StrongDual.boundedSeminorm (e₂ '' Metric.closedBall (0 : K₂) 1) hD₂
  let I₁ : p₁.LocalCompletion →ₗᵢ[𝕜] StrongDual 𝕜 K₁ := dualLocalCompletionIsometry e₁ hD₁
  let I₂ : p₂.LocalCompletion →ₗᵢ[𝕜] StrongDual 𝕜 K₂ := dualLocalCompletionIsometry e₂ hD₂
  obtain ⟨R₁, hR₁⟩ := exists_leftInverse_of_linearIsometry_strongDual I₁
  let Sdual : StrongDual 𝕜 K₂ →L[𝕜] StrongDual 𝕜 K₁ :=
    ContinuousLinearMap.precomp (𝕜₃ := 𝕜) 𝕜 S
  have hSdual_nuc : Sdual ∈ TauCeti.nuclearOperators 𝕜 (StrongDual 𝕜 K₂) (StrongDual 𝕜 K₁) :=
    dualMap_mem_nuclearOperators hS_nuc
  let jB₁ : p₁.LocalCompletion →L[𝕜] (StrongDual.boundedSeminorm B hB).LocalCompletion :=
    Seminorm.localLinkingOfLe (StrongDual.boundedSeminorm_mono hB hD₁ hB_sub)
  have hfac : Seminorm.localLinking hB_le =
      (jB₁.comp R₁).comp (Sdual.comp I₂.toContinuousLinearMap) := by
    ext w
    induction w using p₂.localCompletionInduction with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih φ =>
      have hSdual_eq : Sdual (I₂ (p₂.toLocalCompletion φ)) = I₁ (p₁.toLocalCompletion φ) := by
        ext u
        simp only [Sdual, I₁, I₂, p₁, p₂, ContinuousLinearMap.precomp_apply,
          dualLocalCompletionIsometry_toLocalCompletion, ContinuousLinearMap.comp_apply, hSe u]
      have hRI : R₁ (I₁ (p₁.toLocalCompletion φ)) = p₁.toLocalCompletion φ :=
        DFunLike.congr_fun hR₁ (p₁.toLocalCompletion φ)
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        hSdual_eq, hRI, jB₁, Seminorm.localLinkingOfLe_apply_toLocalCompletion]
      exact Seminorm.localLinking_apply_toLocalCompletion hB_le φ
  rw [hfac]
  exact TauCeti.comp_left_mem_nuclearOperators _
    (TauCeti.comp_right_mem_nuclearOperators hSdual_nuc _)

private theorem restrict_shiftOp_mem_nuclearOperators {H : ℕ → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace 𝕜 (H k)]
    [∀ k, CompleteSpace (H k)]
    {K₁ K₂ : Submodule 𝕜 (lp H 2)} [CompleteSpace K₂]
    (T : lp H 2 →L[𝕜] lp H 2) (hT_nuc : T ∈ TauCeti.nuclearOperators 𝕜 (lp H 2) (lp H 2))
    (hT_maps : ∀ u : K₁, T (u : lp H 2) ∈ K₂) :
    (T.comp K₁.subtypeL).codRestrict K₂ hT_maps ∈ TauCeti.nuclearOperators 𝕜 K₁ K₂ := by
  have : K₂.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K₂
  have hSeq : (T.comp K₁.subtypeL).codRestrict K₂ hT_maps =
      K₂.orthogonalProjectionOnto.comp (T.comp K₁.subtypeL) :=
    ContinuousLinearMap.ext fun u ↦
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T (u : lp H 2), hT_maps u⟩).symm
  rw [hSeq]
  exact TauCeti.comp_left_mem_nuclearOperators _
    (TauCeti.comp_right_mem_nuclearOperators hT_nuc _)

private theorem subset_weightedToE_closedBall_of_seminorm_le [UniformSpace E] [IsFrechetSpace 𝕜 E]
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h) {B : Set E}
    {M : ℕ → ℝ} (hM_nonneg : ∀ k, 0 ≤ M k) (hM : ∀ k, ∀ x ∈ B, h k x ≤ M k)
    {ω : ℕ → ℝ} (hω_eq : ∀ k, ω k = ((2 : ℝ) ^ (k + 1) * (M k + 1))⁻¹)
    (hω_pos : ∀ k, 0 < ω k) :
    B ⊆ weightedToE h_ws hω_pos '' Metric.closedBall (0 : weightedHilbertSub h ω) 1 := by
  intro x hx
  have hterm : ∀ k : ℕ, (ω k * h k x) ^ 2 ≤ (1 / 4 : ℝ) ^ (k + 1) := fun k ↦ by
    have hc_pos : 0 < (2 : ℝ) ^ (k + 1) * (M k + 1) :=
      mul_pos (by positivity) (by linarith [hM_nonneg k])
    have h1 : ω k * h k x ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      rw [hω_eq k, ← div_eq_inv_mul, div_le_iff₀ hc_pos]
      calc h k x ≤ M k + 1 := by linarith [hM k x hx]
        _ = (1 / 2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (k + 1) * (M k + 1)) := by
            rw [← mul_assoc, ← mul_pow]; norm_num
    calc (ω k * h k x) ^ 2 ≤ ((1 / 2 : ℝ) ^ (k + 1)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (hω_pos k).le (apply_nonneg _ _)) h1 2
      _ = (1 / 4 : ℝ) ^ (k + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hgeom : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
  have hx_sum : Summable (fun k : ℕ ↦ (ω k * h k x) ^ 2) :=
    hgeom.of_nonneg_of_le (fun _ ↦ by positivity) hterm
  refine ⟨mkWeighted h hω_pos x hx_sum, ?_, weightedToE_mkWeighted h_ws hω_pos x hx_sum⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖mkWeighted h hω_pos x hx_sum‖ ^ 2 ≤ 1 := by
    rw [norm_sq_mkWeighted]
    have htsum : ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) = 1 / 3 := by
      have h1 := tsum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      have h2 : ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) * ∑' k : ℕ, (1 / 4 : ℝ) ^ k := by
        rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [pow_succ']
      rw [h2, h1]; norm_num
    exact (hx_sum.tsum_le_tsum hterm hgeom).trans (by linarith)
  nlinarith [norm_nonneg (mkWeighted h hω_pos x hx_sum)]

private theorem weightedToE_closedBall_subset_of_le [UniformSpace E] [IsFrechetSpace 𝕜 E]
    {h : ℕ → Seminorm 𝕜 E} (h_ws : WithSeminorms h) {ω₁ ω₂ : ℕ → ℝ}
    (hω₁ : ∀ k, 0 < ω₁ k) (hω₂ : ∀ k, 0 < ω₂ k) (hω_le : ∀ k, ω₂ k ≤ ω₁ k) :
    weightedToE h_ws hω₁ '' Metric.closedBall (0 : weightedHilbertSub h ω₁) 1 ⊆
      weightedToE h_ws hω₂ '' Metric.closedBall (0 : weightedHilbertSub h ω₂) 1 := by
  let ℋ := lp (fun k : ℕ ↦ (h k).LocalCompletion) 2
  rintro _ ⟨u, hu, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hu
  have hu_sum : Summable (fun k : ℕ ↦ ‖(u : ℋ) k‖ ^ 2) := by
    have h2 := lp.memℓp (u : ℋ); rw [memℓp_gen_iff (by norm_num)] at h2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h2
  have hcoord : ∀ k, (ω₂ k * h k (weightedToE h_ws hω₁ u)) ^ 2 ≤ ‖(u : ℋ) k‖ ^ 2 := fun k ↦ by
    rw [weightedToE_spec h_ws hω₁ u k, norm_smul, RCLike.norm_ofReal,
      abs_of_pos (hω₁ k), Seminorm.norm_toLocalCompletion]
    exact pow_le_pow_left₀ (mul_nonneg (hω₂ k).le (apply_nonneg _ _))
      (mul_le_mul_of_nonneg_right (hω_le k) (apply_nonneg _ _)) 2
  have hsum₂ : Summable (fun k : ℕ ↦ (ω₂ k * h k (weightedToE h_ws hω₁ u)) ^ 2) :=
    hu_sum.of_nonneg_of_le (fun _ ↦ by positivity) hcoord
  refine ⟨mkWeighted h hω₂ (weightedToE h_ws hω₁ u) hsum₂, ?_,
    weightedToE_mkWeighted h_ws hω₂ (weightedToE h_ws hω₁ u) hsum₂⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hlp := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (u : ℋ)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
  have hsq : ‖mkWeighted h hω₂ (weightedToE h_ws hω₁ u) hsum₂‖ ^ 2 ≤ 1 := by
    rw [norm_sq_mkWeighted]
    exact (hsum₂.tsum_le_tsum hcoord hu_sum).trans
      (by rw [← show ‖u‖ ^ 2 = ∑' k : ℕ, ‖(u : ℋ) k‖ ^ 2 from hlp]; nlinarith [norm_nonneg u])
  nlinarith [norm_nonneg (mkWeighted h hω₂ (weightedToE h_ws hω₁ u) hsum₂)]

private theorem opNorm_le_tsum_of_hasSum_rankOne {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (T : X →L[𝕜] Y) (f : ℕ → StrongDual 𝕜 X) (y : ℕ → Y)
    (hfy : Summable fun m ↦ ‖f m‖ * ‖y m‖)
    (hT : ∀ v, HasSum (fun m ↦ f m v • y m) (T v)) : ‖T‖ ≤ ∑' m, ‖f m‖ * ‖y m‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (tsum_nonneg fun m ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v ↦ ?_
  have hterm : ∀ m, ‖f m v • y m‖ ≤ ‖f m‖ * ‖y m‖ * ‖v‖ := fun m ↦ by
    rw [norm_smul]
    calc ‖f m v‖ * ‖y m‖ ≤ (‖f m‖ * ‖v‖) * ‖y m‖ :=
          mul_le_mul_of_nonneg_right ((f m).le_opNorm v) (norm_nonneg _)
      _ = ‖f m‖ * ‖y m‖ * ‖v‖ := by ring
  have hsum_v : Summable fun m ↦ ‖f m v • y m‖ :=
    (hfy.mul_right ‖v‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  calc ‖T v‖ = ‖∑' m, f m v • y m‖ := by rw [(hT v).tsum_eq]
    _ ≤ ∑' m, ‖f m v • y m‖ := norm_tsum_le_tsum_norm hsum_v
    _ ≤ ∑' m, ‖f m‖ * ‖y m‖ * ‖v‖ := hsum_v.tsum_le_tsum hterm (hfy.mul_right ‖v‖)
    _ = (∑' m, ‖f m‖ * ‖y m‖) * ‖v‖ := tsum_mul_right

private theorem localLinking_mem_nuclearOperators_of_lp_shift [TopologicalSpace E]
    {H : ℕ → Type*} [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace 𝕜 (H k)]
    [∀ k, CompleteSpace (H k)]
    {K₁ K₂ : Submodule 𝕜 (lp H 2)} [CompleteSpace K₁] [CompleteSpace K₂]
    (e₁ : K₁ →L[𝕜] E) (e₂ : K₂ →L[𝕜] E)
    (hD₁ : IsVonNBounded 𝕜 (e₁ '' Metric.closedBall (0 : K₁) 1))
    (hD₂ : IsVonNBounded 𝕜 (e₂ '' Metric.closedBall (0 : K₂) 1))
    {B : Set E} (hB : IsVonNBounded 𝕜 B)
    (hB_sub : B ⊆ e₁ '' Metric.closedBall (0 : K₁) 1)
    (hB_le : StrongDual.boundedSeminorm B hB ≤
      (1 : ℝ≥0) • StrongDual.boundedSeminorm (e₂ '' Metric.closedBall (0 : K₂) 1) hD₂)
    (T : lp H 2 →L[𝕜] lp H 2) (hT_nuc : T ∈ TauCeti.nuclearOperators 𝕜 (lp H 2) (lp H 2))
    (hT_maps : ∀ u : K₁, T (u : lp H 2) ∈ K₂)
    (hTe : ∀ u : K₁, e₂ ((T.comp K₁.subtypeL).codRestrict K₂ hT_maps u) = e₁ u) :
    Seminorm.localLinking hB_le ∈ TauCeti.nuclearOperators 𝕜
      (StrongDual.boundedSeminorm (e₂ '' Metric.closedBall (0 : K₂) 1) hD₂).LocalCompletion
      (StrongDual.boundedSeminorm B hB).LocalCompletion :=
  localLinking_mem_nuclearOperators_of_hilbert_factorization e₁ e₂ hD₁ hD₂ hB hB_sub hB_le
    ((T.comp K₁.subtypeL).codRestrict K₂ hT_maps)
    (restrict_shiftOp_mem_nuclearOperators T hT_nuc hT_maps) hTe

/-- **Nuclearity of the strong dual of a nuclear Fréchet space** (Trèves, Prop. 50.6):
for every nuclear Fréchet space `E` over `[RCLike 𝕜]`, `StrongDual 𝕜 E` is nuclear. -/
theorem StrongDual.isNuclearSpace_of_frechet_nuclear [UniformSpace E] [hF : IsFrechetSpace 𝕜 E]
    [IsNuclearSpace 𝕜 E] : IsNuclearSpace 𝕜 (StrongDual 𝕜 E) := by
  have := hF.isUniformAddGroup; have := hF.t2Space; have := hF.completeSpace
  have := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  obtain ⟨h, h_mono, h_ws, hh, h_nuc⟩ :=
    IsNuclearSpace.exists_monotone_hilbert_nuclear_seminorms (𝕜 := 𝕜) (E := E)
  have : Nonempty {B : Set E // IsVonNBounded 𝕜 B} := ⟨⟨∅, isVonNBounded_empty 𝕜 E⟩⟩
  have hdir : Directed (· ≤ ·) (fun B : {B : Set E // IsVonNBounded 𝕜 B} ↦
      StrongDual.boundedSeminorm B.1 B.2) := fun B₁ B₂ ↦
    ⟨⟨B₁.1 ∪ B₂.1, B₁.2.union B₂.2⟩,
      StrongDual.boundedSeminorm_mono B₁.2 (B₁.2.union B₂.2) subset_union_left,
      StrongDual.boundedSeminorm_mono B₂.2 (B₁.2.union B₂.2) subset_union_right⟩
  refine IsNuclearSpace.of_withSeminorms
    (StrongDual.withSeminorms_bounded (𝕜 := 𝕜) (E := E)) hdir fun ⟨B, hB⟩ ↦ ?_
  have hB_bdd : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ B, h k x ≤ M := fun k ↦ by
    obtain ⟨M, hM_pos, hM⟩ := (h_ws.isVonNBounded_iff_seminorm_bounded.mp hB) k
    exact ⟨M, hM_pos.le, fun x hx ↦ (hM x hx).le⟩
  choose M hM_nonneg hM using hB_bdd
  let c : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (k + 1) * (M k + 1)
  have hc_pos : ∀ k, 0 < c k := fun k ↦ mul_pos (by positivity) (by linarith [hM_nonneg k])
  let j : ∀ k, (h (k + 1)).LocalCompletion →L[𝕜] (h k).LocalCompletion :=
    fun k ↦ Seminorm.localLinkingOfLe (h_mono (Nat.le_succ k))
  have hj_rep : ∀ k : ℕ, ∃ (fk : ℕ → StrongDual 𝕜 (h (k + 1)).LocalCompletion)
      (yk : ℕ → (h k).LocalCompletion),
      Summable (fun m ↦ ‖fk m‖ * ‖yk m‖) ∧ ∀ v, HasSum (fun m ↦ fk m v • yk m) (j k v) :=
    fun k ↦ TauCeti.mem_nuclearOperators_iff_exists_hasSum.mp (h_nuc k)
  choose fk yk hfy_sum hjk_sum using hj_rep
  let ν : ℕ → ℝ := fun k ↦ ∑' m, ‖fk k m‖ * ‖yk k m‖
  have hν_nonneg : ∀ k, 0 ≤ ν k := fun k ↦
    tsum_nonneg fun m ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  let d : ℕ → ℝ := fun k ↦ max (c k) ((2 : ℝ) ^ (k + 1) * c (k + 1) * (ν k + 1))
  have hd_pos : ∀ k, 0 < d k := fun k ↦ lt_of_lt_of_le (hc_pos k) (le_max_left _ _)
  let ω₁ : ℕ → ℝ := fun k ↦ (c k)⁻¹
  let ω₂ : ℕ → ℝ := fun k ↦ (d k)⁻¹
  have hω₁_pos : ∀ k, 0 < ω₁ k := fun k ↦ inv_pos.mpr (hc_pos k)
  have hω₂_pos : ∀ k, 0 < ω₂ k := fun k ↦ inv_pos.mpr (hd_pos k)
  have hD₁_bdd : IsVonNBounded 𝕜
      (weightedToE h_ws hω₁_pos '' Metric.closedBall (0 : weightedHilbertSub h ω₁) 1) :=
    (NormedSpace.isVonNBounded_closedBall 𝕜 _ 1).image (weightedToE h_ws hω₁_pos)
  have hD₂_bdd : IsVonNBounded 𝕜
      (weightedToE h_ws hω₂_pos '' Metric.closedBall (0 : weightedHilbertSub h ω₂) 1) :=
    (NormedSpace.isVonNBounded_closedBall 𝕜 _ 1).image (weightedToE h_ws hω₂_pos)
  have hB_sub_D₁ :=
    subset_weightedToE_closedBall_of_seminorm_le h_ws hM_nonneg hM (fun _ ↦ rfl) hω₁_pos
  have hD₁_sub_D₂ := weightedToE_closedBall_subset_of_le h_ws hω₁_pos hω₂_pos
    fun k ↦ inv_anti₀ (hc_pos k) (le_max_left _ _)
  have hB_le_D₂ : StrongDual.boundedSeminorm B hB ≤
      (1 : ℝ≥0) • StrongDual.boundedSeminorm
        (weightedToE h_ws hω₂_pos '' Metric.closedBall (0 : weightedHilbertSub h ω₂) 1)
        hD₂_bdd := by
    simpa only [one_smul] using
      StrongDual.boundedSeminorm_mono hB hD₂_bdd (hB_sub_D₁.trans hD₁_sub_D₂)
  let α : ℕ → ℝ := fun k ↦ c (k + 1) / d k
  have hα_pos : ∀ k, 0 < α k := fun k ↦ div_pos (hc_pos (k + 1)) (hd_pos k)
  have hα_le : ∀ k, α k * (ν k + 1) ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    have h1 : c (k + 1) * (ν k + 1) / d k ≤ 1 / (2 : ℝ) ^ (k + 1) := by
      rw [div_le_div_iff₀ (hd_pos k) (by positivity)]
      linarith [le_max_right (c k) ((2 : ℝ) ^ (k + 1) * c (k + 1) * (ν k + 1))]
    simpa [α, div_mul_eq_mul_div, one_div, inv_pow] using h1
  have hα_jk : ∀ k, α k * ‖j k‖ ≤ 1 := fun k ↦
    (mul_le_mul_of_nonneg_left
      (by linarith [opNorm_le_tsum_of_hasSum_rankOne (j k) (fk k) (yk k) (hfy_sum k) (hjk_sum k)])
      (hα_pos k).le).trans ((hα_le k).trans (pow_le_one₀ (by norm_num) (by norm_num)))
  have hcol : Summable fun k ↦ α k * ν k :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
      Nat.succ_injective).of_nonneg_of_le (fun k ↦ mul_nonneg (hα_pos k).le (hν_nonneg k)) fun k ↦
      (mul_le_mul_of_nonneg_left (by linarith [hν_nonneg k]) (hα_pos k).le).trans (hα_le k)
  let T : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2 →L[𝕜]
      lp (fun k : ℕ ↦ (h k).LocalCompletion) 2 :=
    shiftOp (H := fun k : ℕ ↦ (h k).LocalCompletion) α hα_pos j hα_jk
  have hT_nuc : T ∈ TauCeti.nuclearOperators 𝕜
      (lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) (lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) :=
    shiftOp_mem_nuclearOperators (H := fun k : ℕ ↦ (h k).LocalCompletion)
      α hα_pos j hα_jk fk yk hfy_sum hjk_sum hcol
  have hT_coord : ∀ (u : weightedHilbertSub h ω₁) (k : ℕ),
      T (u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) k =
        (ω₂ k : 𝕜) • (h k).toLocalCompletion (weightedToE h_ws hω₁_pos u) := fun u k ↦ by
    rw [shiftOp_apply, weightedToE_spec h_ws hω₁_pos u (k + 1), map_smul,
      Seminorm.localLinkingOfLe_apply_toLocalCompletion, smul_smul]
    congr 1
    have hc_ne : c (k + 1) ≠ 0 := (hc_pos (k + 1)).ne'
    have hreal : α k * ω₁ (k + 1) = ω₂ k := by simp only [α, ω₁, ω₂]; field_simp [hc_ne]
    exact_mod_cast hreal
  have hT_maps : ∀ u : weightedHilbertSub h ω₁,
      T (u : lp (fun k : ℕ ↦ (h k).LocalCompletion) 2) ∈ weightedHilbertSub h ω₂ :=
    fun u ↦ ⟨weightedToE h_ws hω₁_pos u, hT_coord u⟩
  have hTe : ∀ u : weightedHilbertSub h ω₁,
      weightedToE h_ws hω₂_pos ((T.comp (weightedHilbertSub h ω₁).subtypeL).codRestrict
        (weightedHilbertSub h ω₂) hT_maps u) = weightedToE h_ws hω₁_pos u := fun u ↦
    weightedHilbertSub_unique h_ws hω₂_pos
      (u := (T.comp (weightedHilbertSub h ω₁).subtypeL).codRestrict
        (weightedHilbertSub h ω₂) hT_maps u)
      (weightedToE_spec h_ws hω₂_pos _) (hT_coord u)
  exact ⟨⟨_, hD₂_bdd⟩, 1, hB_le_D₂,
    @localLinking_mem_nuclearOperators_of_lp_shift 𝕜 E _ _ _ _
      (fun k ↦ (h k).LocalCompletion) _
      (fun k ↦ Seminorm.LocalCompletion.innerProductSpace (hh k)) _
      (weightedHilbertSub h ω₁) (weightedHilbertSub h ω₂)
      (isClosed_weightedHilbertSub h_ws hω₁_pos).completeSpace_coe
      (isClosed_weightedHilbertSub h_ws hω₂_pos).completeSpace_coe
      (weightedToE h_ws hω₁_pos) (weightedToE h_ws hω₂_pos)
      hD₁_bdd hD₂_bdd B hB hB_sub_D₁ hB_le_D₂ T hT_nuc hT_maps hTe⟩

end NuclearDualProof

/-! ### Section 4: Binary tensor product of dual elements -/

section TensorProdDual

variable {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [UniformSpace E₁] [hF₁ : IsFrechetSpace 𝕜 E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [UniformSpace E₂] [hF₂ : IsFrechetSpace 𝕜 E₂]

namespace StrongDual

/-- Tensor product of continuous linear functionals `T : StrongDual 𝕜 E₁` and
`S : StrongDual 𝕜 E₂` on the completed projective tensor product `E₁ ⊗̂_π E₂`. -/
noncomputable def tensorProd (T : StrongDual 𝕜 E₁) (S : StrongDual 𝕜 E₂) :
    StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E₁ E₂) :=
  T.comp (LocallyConvex.CompletedProjectiveTensor.contractRight S)

omit hF₂ in
/-- Evaluation of `StrongDual.tensorProd T S` on an elementary tensor `x ⊗ y`. -/
theorem tensorProd_tmul (T : StrongDual 𝕜 E₁) (S : StrongDual 𝕜 E₂) (x : E₁) (y : E₂) :
    tensorProd T S (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E₁ E₂ x y) = T x * S y := by
  simp only [tensorProd, ContinuousLinearMap.comp_apply,
    LocallyConvex.CompletedProjectiveTensor.contractRight_tmul, map_smul, smul_eq_mul, mul_comm]

/-- Fubini symmetry of `StrongDual.tensorProd`: contraction on the left yields the same functional
on `CompletedProjectiveTensor 𝕜 E₁ E₂`. -/
theorem tensorProd_eq_comp_contractLeft (T : StrongDual 𝕜 E₁) (S : StrongDual 𝕜 E₂) :
    tensorProd T S = S.comp (LocallyConvex.CompletedProjectiveTensor.contractLeft T) := by
  refine LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext fun x y ↦ ?_
  simp only [tensorProd_tmul, ContinuousLinearMap.comp_apply,
    LocallyConvex.CompletedProjectiveTensor.contractLeft_tmul, map_smul, smul_eq_mul]

/-- `StrongDual.tensorProd` packaged as a `𝕜`-bilinear map. -/
noncomputable def tensorProdBilin :
    StrongDual 𝕜 E₁ →ₗ[𝕜] StrongDual 𝕜 E₂ →ₗ[𝕜]
      StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E₁ E₂) where
  toFun T :=
    { toFun := fun S ↦ tensorProd T S
      map_add' := fun S₁ S₂ ↦
        LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext fun x y ↦ by
          simp only [tensorProd_tmul, add_apply, mul_add]
      map_smul' := fun c S ↦
        LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext fun x y ↦ by
          simp only [tensorProd_tmul, smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm] }
  map_add' T₁ T₂ := LinearMap.ext fun S ↦
    LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext fun x y ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, tensorProd_tmul,
        add_apply, add_mul]
  map_smul' c T := LinearMap.ext fun S ↦
    LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext fun x y ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
        tensorProd_tmul, smul_apply, smul_eq_mul, mul_assoc]

omit hF₂ in
@[simp]
theorem tensorProdBilin_apply (T : StrongDual 𝕜 E₁) (S : StrongDual 𝕜 E₂) :
    tensorProdBilin T S = tensorProd T S := by rfl

omit hF₂ in
/-- Bounded-set seminorm bound for `StrongDual.tensorProd` whenever `Ω` lies in the closed
absolutely convex hull of `Ω₁ ⊗ Ω₂`. -/
theorem boundedSeminorm_tensorProd_le
    {Ω : Set (LocallyConvex.CompletedProjectiveTensor 𝕜 E₁ E₂)} (hΩ : IsVonNBounded 𝕜 Ω)
    {Ω₁ : Set E₁} (hΩ₁ : IsVonNBounded 𝕜 Ω₁) {Ω₂ : Set E₂} (hΩ₂ : IsVonNBounded 𝕜 Ω₂)
    (hsub : Ω ⊆ closedAbsConvexHull 𝕜 (Set.image2
      (fun x y ↦ LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E₁ E₂ x y) Ω₁ Ω₂))
    (T : StrongDual 𝕜 E₁) (S : StrongDual 𝕜 E₂) :
    boundedSeminorm Ω hΩ (tensorProd T S) ≤
      boundedSeminorm Ω₁ hΩ₁ T * boundedSeminorm Ω₂ hΩ₂ S := by
  let M : ℝ := boundedSeminorm Ω₁ hΩ₁ T * boundedSeminorm Ω₂ hΩ₂ S
  have hM_nonneg : 0 ≤ M := mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  rw [boundedSeminorm_le_iff]
  refine ⟨hM_nonneg, fun z hz ↦ ?_⟩
  let r : Seminorm 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E₁ E₂) :=
    (normSeminorm 𝕜 𝕜).comp (tensorProd T S).toLinearMap
  let A : Set (LocallyConvex.CompletedProjectiveTensor 𝕜 E₁ E₂) := r.closedBall 0 M
  have hA_abs : AbsConvex 𝕜 A :=
    ⟨r.balanced_closedBall_zero M,
      convex_RCLike_iff_convex_real.mpr (r.convex_closedBall 0 M)⟩
  have hA_closed : IsClosed A :=
    isClosed_le ((continuous_norm.comp (tensorProd T S).continuous).comp
      (continuous_id.sub continuous_const)) continuous_const
  have hgen : Set.image2
      (fun x y ↦ LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E₁ E₂ x y) Ω₁ Ω₂ ⊆ A := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [Seminorm.mem_closedBall_zero]
    change ‖tensorProd T S (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E₁ E₂ x y)‖ ≤ M
    rw [tensorProd_tmul, norm_mul]
    exact mul_le_mul (norm_apply_le_boundedSeminorm hΩ₁ T hx)
      (norm_apply_le_boundedSeminorm hΩ₂ S hy) (norm_nonneg _) (apply_nonneg _ _)
  have hmem : z ∈ A := closedAbsConvexHull_min hgen hA_abs hA_closed (hsub hz)
  rwa [Seminorm.mem_closedBall_zero] at hmem

/-- Joint continuity of `(T, S) ↦ StrongDual.tensorProd T S` when `E₁` is nuclear Fréchet and
`E₂` is Fréchet. -/
theorem continuous_tensorProd [IsNuclearSpace 𝕜 E₁] :
    Continuous (fun p : StrongDual 𝕜 E₁ × StrongDual 𝕜 E₂ ↦ tensorProd p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨T₀, S₀⟩
  rw [ContinuousAt, (withSeminorms_bounded (𝕜 := 𝕜)
    (E := LocallyConvex.CompletedProjectiveTensor 𝕜 E₁ E₂)).tendsto_nhds]
  rintro ⟨Ω, hΩ⟩ ε hε
  obtain ⟨Ω₁, Ω₂, hΩ₁, hΩ₂, hsub⟩ :=
    IsNuclearSpace.exists_isVonNBounded_subset_closedAbsConvexHull_tmul hΩ
  let p₁ := boundedSeminorm Ω₁ hΩ₁
  let p₂ := boundedSeminorm Ω₂ hΩ₂
  have hp₁ : Continuous fun q : StrongDual 𝕜 E₁ × StrongDual 𝕜 E₂ ↦ p₁ (q.1 - T₀) :=
    ((withSeminorms_bounded (𝕜 := 𝕜) (E := E₁)).continuous_seminorm ⟨Ω₁, hΩ₁⟩).comp
      (continuous_fst.sub continuous_const)
  have hp₂ : Continuous fun q : StrongDual 𝕜 E₁ × StrongDual 𝕜 E₂ ↦ p₂ (q.2 - S₀) :=
    ((withSeminorms_bounded (𝕜 := 𝕜) (E := E₂)).continuous_seminorm ⟨Ω₂, hΩ₂⟩).comp
      (continuous_snd.sub continuous_const)
  have hcont : Continuous fun q : StrongDual 𝕜 E₁ × StrongDual 𝕜 E₂ ↦
      p₁ (q.1 - T₀) * p₂ (q.2 - S₀) + p₁ (q.1 - T₀) * p₂ S₀ + p₁ T₀ * p₂ (q.2 - S₀) :=
    ((hp₁.mul hp₂).add (hp₁.mul continuous_const)).add (continuous_const.mul hp₂)
  have hval : p₁ (T₀ - T₀) * p₂ (S₀ - S₀) + p₁ (T₀ - T₀) * p₂ S₀ + p₁ T₀ * p₂ (S₀ - S₀) = 0 := by
    simp
  filter_upwards [(hcont.tendsto (T₀, S₀)).eventually_lt_const (hval ▸ hε)] with q hq
  have hdiff : tensorProd q.1 q.2 - tensorProd T₀ S₀ =
      tensorProd (q.1 - T₀) (q.2 - S₀) + tensorProd (q.1 - T₀) S₀ +
        tensorProd T₀ (q.2 - S₀) := by
    refine LocallyConvex.CompletedProjectiveTensor.continuousLinearMap_ext fun x y ↦ ?_
    simp only [sub_apply, add_apply, tensorProd_tmul]
    ring
  change boundedSeminorm Ω hΩ (tensorProd q.1 q.2 - tensorProd T₀ S₀) < ε
  rw [hdiff]
  have h1 := map_add_le_add (boundedSeminorm Ω hΩ)
    (tensorProd (q.1 - T₀) (q.2 - S₀) + tensorProd (q.1 - T₀) S₀) (tensorProd T₀ (q.2 - S₀))
  have h2 := map_add_le_add (boundedSeminorm Ω hΩ)
    (tensorProd (q.1 - T₀) (q.2 - S₀)) (tensorProd (q.1 - T₀) S₀)
  have h3 := boundedSeminorm_tensorProd_le hΩ hΩ₁ hΩ₂ hsub (q.1 - T₀) (q.2 - S₀)
  have h4 := boundedSeminorm_tensorProd_le hΩ hΩ₁ hΩ₂ hsub (q.1 - T₀) S₀
  have h5 := boundedSeminorm_tensorProd_le hΩ hΩ₁ hΩ₂ hsub T₀ (q.2 - S₀)
  linarith

/-- Left partial continuity of `StrongDual.tensorProd` when `E₁` is nuclear Fréchet. -/
theorem continuous_tensorProd_left [IsNuclearSpace 𝕜 E₁] (S : StrongDual 𝕜 E₂) :
    Continuous (fun T : StrongDual 𝕜 E₁ ↦ tensorProd T S) :=
  continuous_tensorProd.comp (continuous_id.prodMk continuous_const)

/-- Right partial continuity of `StrongDual.tensorProd` when `E₁` is nuclear Fréchet. -/
theorem continuous_tensorProd_right [IsNuclearSpace 𝕜 E₁] (T : StrongDual 𝕜 E₁) :
    Continuous (fun S : StrongDual 𝕜 E₂ ↦ tensorProd T S) :=
  continuous_tensorProd.comp (continuous_const.prodMk continuous_id)

private noncomputable def tensorProdProjectiveCLM [IsNuclearSpace 𝕜 E₁] :
    LocallyConvex.ProjectiveTensor 𝕜 (StrongDual 𝕜 E₁) (StrongDual 𝕜 E₂) →L[𝕜]
      StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E₁ E₂) :=
  let f₀ : LocallyConvex.ProjectiveTensor 𝕜 (StrongDual 𝕜 E₁) (StrongDual 𝕜 E₂) →ₗ[𝕜]
      StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E₁ E₂) :=
    (TensorProduct.lift tensorProdBilin).comp
      (LocallyConvex.ProjectiveTensor.equiv 𝕜 (StrongDual 𝕜 E₁) (StrongDual 𝕜 E₂)).toLinearMap
  ContinuousLinearMap.mk f₀ <| by
    refine WithSeminorms.continuous_of_isBounded
      LocallyConvex.ProjectiveTensor.withSeminorms
      (withSeminorms_bounded (𝕜 := 𝕜) (E := LocallyConvex.CompletedProjectiveTensor 𝕜 E₁ E₂))
      f₀ fun Ω ↦ ?_
    obtain ⟨Ω₁, Ω₂, hΩ₁, hΩ₂, hsub⟩ :=
      IsNuclearSpace.exists_isVonNBounded_subset_closedAbsConvexHull_tmul Ω.2
    have hp₁ : Continuous (boundedSeminorm Ω₁ hΩ₁) :=
      (withSeminorms_bounded (𝕜 := 𝕜) (E := E₁)).continuous_seminorm ⟨Ω₁, hΩ₁⟩
    have hp₂ : Continuous (boundedSeminorm Ω₂ hΩ₂) :=
      (withSeminorms_bounded (𝕜 := 𝕜) (E := E₂)).continuous_seminorm ⟨Ω₂, hΩ₂⟩
    refine ⟨{(⟨boundedSeminorm Ω₁ hΩ₁, hp₁⟩, ⟨boundedSeminorm Ω₂ hΩ₂, hp₂⟩)}, 1, ?_⟩
    rw [Finset.sup_singleton, one_smul]
    refine Seminorm.le_def.mpr fun u ↦ ?_
    rw [Seminorm.comp_apply, LocallyConvex.ProjectiveTensor.seminormFamily_apply]
    change boundedSeminorm Ω.1 Ω.2 (TensorProduct.lift tensorProdBilin u.toTensorProduct) ≤ _
    simpa only [one_mul] using Seminorm.apply_lift_le_mul_projectiveTensor
      (boundedSeminorm Ω₁ hΩ₁) (boundedSeminorm Ω₂ hΩ₂) (boundedSeminorm Ω.1 Ω.2) tensorProdBilin
      (C := 1) (fun T S ↦ by
        simpa only [one_mul, tensorProdBilin_apply] using
          boundedSeminorm_tensorProd_le Ω.2 hΩ₁ hΩ₂ hsub T S) u.toTensorProduct

/-- Canonical continuous linear map from the completed projective tensor product of strong duals
`E₁' ⊗̂_π E₂'` into `(E₁ ⊗̂_π E₂)'` when `E₁` is nuclear Fréchet and `E₂` is Fréchet. -/
noncomputable def tensorProdCompletedCLM [IsNuclearSpace 𝕜 E₁] :
    LocallyConvex.CompletedProjectiveTensor 𝕜 (StrongDual 𝕜 E₁) (StrongDual 𝕜 E₂) →L[𝕜]
      StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E₁ E₂) :=
  let _ : IsFrechetSpace 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E₁ E₂) :=
    IsFrechetSpace.completedProjectiveTensor
  let _ : CompleteSpace (StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E₁ E₂)) :=
    completeSpace_of_frechet
  tensorProdProjectiveCLM.fromCompletion

/-- Evaluation of `StrongDual.tensorProdCompletedCLM` on an elementary tensor `T ⊗ S`. -/
theorem tensorProdCompletedCLM_tmul [IsNuclearSpace 𝕜 E₁]
    (T : StrongDual 𝕜 E₁) (S : StrongDual 𝕜 E₂) :
    tensorProdCompletedCLM (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜
      (StrongDual 𝕜 E₁) (StrongDual 𝕜 E₂) T S) = tensorProd T S := by
  let _ : IsFrechetSpace 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E₁ E₂) :=
    IsFrechetSpace.completedProjectiveTensor
  let _ : CompleteSpace (StrongDual 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E₁ E₂)) :=
    completeSpace_of_frechet
  rw [tensorProdCompletedCLM, LocallyConvex.CompletedProjectiveTensor.tmul_apply,
    ContinuousLinearMap.fromCompletion_apply_coe]
  exact TensorProduct.lift.tmul (f' := tensorProdBilin) T S

/-- Tensor products of equicontinuous subsets of `StrongDual 𝕜 E₁` and `StrongDual 𝕜 E₂` form an
equicontinuous subset of `StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 E₁ E₂)`. -/
theorem equicontinuous_image2_tensorProd
    {A : Set (StrongDual 𝕜 E₁)} {B : Set (StrongDual 𝕜 E₂)}
    (hA : Equicontinuous (fun T : A ↦ (T.1 : E₁ → 𝕜)))
    (hB : Equicontinuous (fun S : B ↦ (S.1 : E₂ → 𝕜))) :
    Equicontinuous (fun f : Set.image2 tensorProd A B ↦
      (f.1 : LocallyConvex.CompletedProjectiveTensor 𝕜 E₁ E₂ → 𝕜)) := by
  have := hF₁.isUniformAddGroup; have := (PolynormableSpace.withSeminorms 𝕜 E₁).continuousSMul
  have := hF₂.isUniformAddGroup; have := (PolynormableSpace.withSeminorms 𝕜 E₂).continuousSMul
  have hF₁₂ : IsFrechetSpace 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E₁ E₂) :=
    IsFrechetSpace.completedProjectiveTensor
  have := hF₁₂.isUniformAddGroup
  have := (PolynormableSpace.withSeminorms 𝕜
    (LocallyConvex.CompletedProjectiveTensor 𝕜 E₁ E₂)).continuousSMul
  obtain ⟨U₁, hU₁, hAU₁⟩ :=
    (StrongDual.equicontinuous_iff_exists_mem_nhds_polar (𝕜 := 𝕜) (H := A)).mp hA
  obtain ⟨U₂, hU₂, hBU₂⟩ :=
    (StrongDual.equicontinuous_iff_exists_mem_nhds_polar (𝕜 := 𝕜) (H := B)).mp hB
  obtain ⟨p, hp, hpU₁⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E₁).mem_iff.mp hU₁
  obtain ⟨q, hq, hqU₂⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E₂).mem_iff.mp hU₂
  let s : Seminorm 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E₁ E₂) :=
    LocallyConvex.CompletedProjectiveTensor.seminorm hp hq
  rw [StrongDual.equicontinuous_iff_exists_mem_nhds_polar (𝕜 := 𝕜)]
  refine ⟨s.ball 0 1,
    Seminorm.ball_mem_nhds
      (LocallyConvex.CompletedProjectiveTensor.continuous_seminorm hp hq) one_pos, ?_⟩
  rintro _ ⟨T, hT, S, hS, rfl⟩ z hz
  rw [Seminorm.mem_ball_zero] at hz
  have hTle : ∀ x, ‖T x‖ ≤ p x := norm_apply_le_seminorm_of_mem_polar p hpU₁ (hAU₁ hT)
  have hSle : ∀ y, ‖S y‖ ≤ 1 * q y := fun y ↦ by
    simpa only [one_mul] using norm_apply_le_seminorm_of_mem_polar q hqU₂ (hBU₂ hS) y
  change ‖T (LocallyConvex.CompletedProjectiveTensor.contractRight S z)‖ ≤ 1
  calc ‖T (LocallyConvex.CompletedProjectiveTensor.contractRight S z)‖
      ≤ p (LocallyConvex.CompletedProjectiveTensor.contractRight S z) := hTle _
    _ ≤ 1 * s z := LocallyConvex.CompletedProjectiveTensor.seminorm_contractRight_le hp hq hSle z
    _ ≤ 1 := by linarith

end StrongDual

end TensorProdDual
