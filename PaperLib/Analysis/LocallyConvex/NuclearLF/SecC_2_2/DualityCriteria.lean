/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.GrothendieckPietsch
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_2.Grothendieck
public import PaperLib.Analysis.LocallyConvex.ProjectiveTensor
public import Mathlib.Analysis.LocallyConvex.HahnBanach
public import TauCeti.Analysis.Normed.Module.TensorProduct.InjectiveSeminorm

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.LocallyConvex.Bipolar

/-!
# Equicontinuous Duality Criteria, Topological Embedding Criteria, and Nuclear Tensor Products

This module develops the equicontinuous duality criteria for continuity, topological embeddings,
topology comparison, Mackey space identities, and nuclear projective tensor product embeddings:

1. **Dual continuity criterion**: a linear map `u : E →ₗ[𝕜] F` between locally convex spaces is
   continuous if and only if its transpose maps equicontinuous subsets of `F'` into equicontinuous
   subsets of `E'`, and equivalently pulls back every continuous seminorm on `F` to a continuous
   seminorm on `E`.
2. **Topological embedding / inducing criterion**: for `u : E →L[𝕜] F` between
   locally convex spaces, a 5-way TFAE equating:
   - `IsInducing u`,
   - reflection of filter convergence to `0`,
   - equicontinuous lifting `∀ A, IsEquicontinuous A → ∃ B, IsEquicontinuous B ∧ A ⊆ (· ∘L u) '' B`,
   - weak-$*$ closed absolutely convex hull lifting
     `∀ A, IsEquicontinuous A → ∃ B, IsEquicontinuous B ∧`
     `toWeakDual '' A ⊆ closedAbsConvexHull 𝕜 (toWeakDual '' ((· ∘L u) '' B))`,
   - continuous seminorm domination `∀ p, Continuous p → ∃ q, Continuous q ∧ p ≤ q.comp u`.
   When `u` is moreover injective, this yields `IsEmbedding u`
   (`ContinuousLinearMap.isEmbedding_of_equicontinuous_lift`).
3. **Polar topology specialization**: inducing criterion for maps into polar topologies via
   duality-bornology lifting.
4. **Injective and nuclear projective tensor product embedding & isomorphism theorems**:
   for `u : ProjectiveTensor 𝕜 E F →L[𝕜] G`, if every pair of equicontinuous subsets `A ⊆ E'`,
   `B ⊆ F'` lifts to an equicontinuous subset `C ⊆ G'` with `χ (u (x ⊗ₜ y)) = φ x * ψ y`, then
   every injective cross-seminorm `p ⊗_ε q` is dominated by a continuous seminorm on `G` along `u`.
   When `E` is nuclear (`IsNuclearSpace 𝕜 E`), Grothendieck's $\pi = \varepsilon$ theorem yields
   `IsInducing u`, reflection of net convergence in `ProjectiveTensor 𝕜 E F`, and — when `u` is
   also injective with dense range into a complete Hausdorff space `G` — a topological linear
   isomorphism `CompletedProjectiveTensor 𝕜 E F ≃L[𝕜] G`.
5. **Topology comparison and Mackey spaces**: comparison of locally convex topologies via inclusion
   of their equicontinuous compactologies, and the classical theorem that every barrelled space and
   every bornological space carries its Mackey topology `τ(E, E')`.

## Main declarations

- `LinearMap.continuous_iff_transpose_equicontinuous`,
  `ContinuousLinearMap.isEquicontinuous_comp_image`
- `ContinuousLinearMap.isInducing_tfae`,
  `ContinuousLinearMap.isInducing_iff_equicontinuous_lift`,
  `ContinuousLinearMap.isInducing_iff_closedAbsConvexHull_lift`,
  `ContinuousLinearMap.isInducing_iff_forall_seminorm_le`,
  `ContinuousLinearMap.isEmbedding_of_equicontinuous_lift`,
  `LinearMap.isInducing_polarSpace_of_lift`
- `Seminorm.injectiveTensor_le_of_equicontinuous_tensor_lift`,
  `LocallyConvex.ProjectiveTensor.isInducing_of_equicontinuous_tensor_lift`,
  `LocallyConvex.ProjectiveTensor.tendsto_of_tendsto_comp_of_equicontinuous_tensor_lift`,
  `LocallyConvex.CompletedProjectiveTensor.equivOfEquicontinuousTensorLift`
- `LocallyConvexSpace.le_iff_equicontinuous_subset`,
  `LocallyConvexSpace.eq_iff_equicontinuous_eq`,
  `BarrelledSpace.topology_eq_mackeyTopology`,
  `BornologicalSpace.topology_eq_mackeyTopology`
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise TensorProduct

/-! ### Section 1: Dual continuity criterion via equicontinuous transpose -/

section ContinuityCriteria

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [AddCommGroup F] [Module 𝕜 F] [Module ℝ F]
  [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
  [LocallyConvexSpace ℝ F]

/-- Precomposition with a continuous linear map `u : E →L[𝕜] F` sends equicontinuous sets in `F'`
to equicontinuous sets in `E'`. -/
theorem ContinuousLinearMap.isEquicontinuous_comp_image (u : E →L[𝕜] F)
    {B : Set (StrongDual 𝕜 F)} (hB : StrongDual.IsEquicontinuous B) :
    StrongDual.IsEquicontinuous ((fun ψ : StrongDual 𝕜 F ↦ ψ.comp u) '' B) := by
  obtain ⟨q, hq_cont, hqB⟩ := StrongDual.isEquicontinuous_iff_exists_continuous_seminorm.mp hB
  refine StrongDual.isEquicontinuous_iff_exists_continuous_seminorm.mpr
    ⟨q.comp u.toLinearMap, hq_cont.comp u.continuous, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩ x
  exact hqB ψ hψ (u x)

/-- **Dual Continuity Criterion**: a linear map `u : E →ₗ[𝕜] F` between locally convex spaces is
continuous if and only if for every equicontinuous set `B ⊆ StrongDual 𝕜 F`, the transpose image
`{ψ ∘ u | ψ ∈ B}` consists of continuous linear functionals forming an equicontinuous subset of
`StrongDual 𝕜 E`. -/
theorem LinearMap.continuous_iff_transpose_equicontinuous (u : E →ₗ[𝕜] F) :
    Continuous u ↔
      ∀ B : Set (StrongDual 𝕜 F), StrongDual.IsEquicontinuous B →
        ∃ A : Set (StrongDual 𝕜 E), StrongDual.IsEquicontinuous A ∧
          ∀ ψ ∈ B, ∃ φ ∈ A, ∀ x : E, ψ (u x) = φ x := by
  constructor
  · intro hu B hB
    let uL : E →L[𝕜] F := ⟨u, hu⟩
    refine ⟨(fun ψ : StrongDual 𝕜 F ↦ ψ.comp uL) '' B,
      uL.isEquicontinuous_comp_image hB, fun ψ hψ ↦ ⟨ψ.comp uL, mem_image_of_mem _ hψ,
        fun _ ↦ rfl⟩⟩
  · intro htrans
    have hF_eq := LocallyConvexSpace.topology_eq_polarTopology_equicontinuous (𝕜 := 𝕜) (E := F)
    have hwsF : WithSeminorms ((topDualPairing 𝕜 F).polarSeminormFamily
        (StrongDual.equicontinuousBornology 𝕜 F)
        (StrongDual.isDualityBornology_equicontinuousBornology 𝕜 F)) := ⟨hF_eq⟩
    refine hwsF.continuous_of_continuous_comp u fun ⟨B, hB⟩ ↦ ?_
    obtain ⟨A, hA, hAB⟩ := htrans B hB
    obtain ⟨p, hp_cont, hpA⟩ := StrongDual.isEquicontinuous_iff_exists_continuous_seminorm.mp hA
    have hdom : ((topDualPairing 𝕜 F).polarSeminorm B
        ((StrongDual.isDualityBornology_equicontinuousBornology 𝕜 F).isVonNBounded hB)).comp u ≤
        p := by
      intro x
      refine ((topDualPairing 𝕜 F).polarSeminorm_le_iff
        ((StrongDual.isDualityBornology_equicontinuousBornology 𝕜 F).isVonNBounded hB)
        (apply_nonneg p x)).mpr fun ψ hψ ↦ ?_
      obtain ⟨φ, hφA, hφeq⟩ := hAB ψ hψ
      change ‖ψ (u x)‖ ≤ p x
      rw [hφeq x]
      exact hpA φ hφA x
    exact Seminorm.continuous_of_le hp_cont hdom

end ContinuityCriteria

/-! ### Section 2: Equicontinuous topological inducing and embedding criteria -/

section TopologicalInducingCriteria

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [AddCommGroup F] [Module 𝕜 F] [Module ℝ F]
  [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
  [LocallyConvexSpace ℝ F]

/-- **Topological Inducing Criterion for Locally Convex Spaces**: for a continuous
linear map `u : E →L[𝕜] F` between locally convex spaces over `[RCLike 𝕜]`, the following five
conditions are equivalent:
1. `u` is topologically inducing (`IsInducing u`, i.e., `E` carries the initial topology from `u`);
2. `u` reflects convergence to `0` of arbitrary filters `l` on `E` (equivalently nets);
3. every equicontinuous `A ⊆ StrongDual 𝕜 E` is contained in `(· ∘L u) '' B` for some
   equicontinuous `B ⊆ StrongDual 𝕜 F`;
4. every equicontinuous `A ⊆ StrongDual 𝕜 E` has its weak-$*$ image contained in the weak-$*$
   closed absolutely convex hull of `(· ∘L u) '' B` for some equicontinuous `B ⊆ StrongDual 𝕜 F`;
5. every continuous seminorm `p` on `E` is dominated by `q.comp u` for some continuous seminorm `q`
   on `F`. -/
theorem ContinuousLinearMap.isInducing_tfae (u : E →L[𝕜] F) :
    List.TFAE
      [ IsInducing u,
        ∀ (l : Filter E), Tendsto u l (𝓝 (0 : F)) → Tendsto id l (𝓝 (0 : E)),
        ∀ A : Set (StrongDual 𝕜 E), StrongDual.IsEquicontinuous A →
          ∃ B : Set (StrongDual 𝕜 F), StrongDual.IsEquicontinuous B ∧
            A ⊆ (fun ψ : StrongDual 𝕜 F ↦ ψ.comp u) '' B,
        ∀ A : Set (StrongDual 𝕜 E), StrongDual.IsEquicontinuous A →
          ∃ B : Set (StrongDual 𝕜 F), StrongDual.IsEquicontinuous B ∧
            StrongDual.toWeakDual '' A ⊆
              closedAbsConvexHull 𝕜
                (StrongDual.toWeakDual '' ((fun ψ : StrongDual 𝕜 F ↦ ψ.comp u) '' B)),
        ∀ p : Seminorm 𝕜 E, Continuous p →
          ∃ q : Seminorm 𝕜 F, Continuous q ∧ ∀ x : E, p x ≤ q (u x) ] := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  have hpolyF : PolynormableSpace 𝕜 F := by
    have hwsF : WithSeminorms ((topDualPairing 𝕜 F).polarSeminormFamily
        (StrongDual.equicontinuousDiskCompactology 𝕜 F)
        (StrongDual.isDualityBornology_equicontinuousDiskCompactology 𝕜 F)) :=
      ⟨LocallyConvexSpace.topology_eq_polarTopology_equicontinuousDiskCompactology⟩
    exact hwsF.toPolynormableSpace
  -- (1) → (2)
  tfae_have 1 → 2 := fun hind l hl ↦ by
    rw [hind.tendsto_nhds_iff]
    simpa only [Function.comp_id, map_zero] using hl
  -- (2) → (1)
  tfae_have 2 → 1 := fun hrefl ↦ by
    have hcomap_le : Filter.comap u (𝓝 (0 : F)) ≤ 𝓝 (0 : E) := by
      have ht : Tendsto u (Filter.comap u (𝓝 (0 : F))) (𝓝 (0 : F)) := tendsto_comap
      exact hrefl (Filter.comap u (𝓝 (0 : F))) ht
    have h0 : 𝓝 (0 : E) = Filter.comap u (𝓝 (0 : F)) := by
      refine le_antisymm ?_ hcomap_le
      rw [← Filter.tendsto_iff_comap]
      simpa only [map_zero] using u.continuous.tendsto (0 : E)
    rw [isInducing_iff]
    apply TopologicalSpace.ext_nhds
    intro x
    rw [nhds_induced]
    have htrans_E : 𝓝 x = Filter.map (x + ·) (𝓝 (0 : E)) := by simp
    have htrans_F : 𝓝 (u x) = Filter.map (u x + ·) (𝓝 (0 : F)) := by simp
    rw [htrans_E, h0, htrans_F]
    ext s
    constructor
    · intro hs
      rw [Filter.mem_map, Filter.mem_comap] at hs
      obtain ⟨t, ht, hts⟩ := hs
      rw [Filter.mem_comap]
      refine ⟨(u x + ·) '' t, ?_, ?_⟩
      · rw [Filter.mem_map]
        exact Filter.mem_of_superset ht fun v hv ↦ ⟨v, hv, rfl⟩
      · intro y hy
        rcases hy with ⟨v, hv, hv_eq⟩
        change u x + v = u y at hv_eq
        have hsub : u (y - x) = v := by
          rw [map_sub, ← hv_eq]
          exact add_sub_cancel_left (u x) v
        have hyx : y - x ∈ u ⁻¹' t := by
          change u (y - x) ∈ t
          rw [hsub]; exact hv
        simpa [add_sub_cancel] using hts hyx
    · intro hs
      rw [Filter.mem_comap] at hs
      obtain ⟨t, ht, hts⟩ := hs
      rw [Filter.mem_map] at ht
      rw [Filter.mem_map, Filter.mem_comap]
      refine ⟨(u x + ·) ⁻¹' t, ht, fun y hy ↦ ?_⟩
      apply hts
      change u (x + y) ∈ t
      rw [map_add]
      exact hy
  -- (1) → (5)
  tfae_have 1 → 5 := fun hind p hp ↦
    Seminorm.exists_le_comp_of_isInducing (f := u.toLinearMap) hp hind
  -- (5) → (3) via Hahn–Banach extension dominated by `q` on `F`
  tfae_have 5 → 3 := fun hsem A hA ↦ by
    obtain ⟨p, hp_cont, hpA⟩ := StrongDual.isEquicontinuous_iff_exists_continuous_seminorm.mp hA
    obtain ⟨q, hq_cont, hpq⟩ := hsem p hp_cont
    let B : Set (StrongDual 𝕜 F) := {ψ : StrongDual 𝕜 F | ∀ y : F, ‖ψ y‖ ≤ q y}
    have hB : StrongDual.IsEquicontinuous B :=
      StrongDual.isEquicontinuous_iff_exists_continuous_seminorm.mpr ⟨q, hq_cont, fun _ hψ ↦ hψ⟩
    refine ⟨B, hB, fun φ hφ ↦ ?_⟩
    -- Define `φ₀` on `S := LinearMap.range u.toLinearMap` by `φ₀ (u x) = φ x`.
    let S : Submodule 𝕜 F := LinearMap.range u.toLinearMap
    have hwelldef : ∀ x₁ x₂ : E, u x₁ = u x₂ → φ x₁ = φ x₂ := fun x₁ x₂ h12 ↦ by
      have h0 : ‖φ (x₁ - x₂)‖ ≤ 0 := by
        calc ‖φ (x₁ - x₂)‖ ≤ p (x₁ - x₂) := hpA φ hφ (x₁ - x₂)
          _ ≤ q (u (x₁ - x₂)) := hpq (x₁ - x₂)
          _ = 0 := by rw [map_sub, h12, sub_self, map_zero]
      exact sub_eq_zero.mp (by
        rw [← map_sub]
        exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _)))
    let φ₀ : Module.Dual 𝕜 S :=
      { toFun := fun z ↦ φ z.2.choose
        map_add' := fun z₁ z₂ ↦ by
          have h1 : u z₁.2.choose = z₁.1 := z₁.2.choose_spec
          have h2 : u z₂.2.choose = z₂.1 := z₂.2.choose_spec
          have h12 : u (z₁ + z₂).2.choose = (z₁ + z₂).1 := (z₁ + z₂).2.choose_spec
          rw [← map_add]
          exact hwelldef _ _ (by rw [h12, map_add, h1, h2]; rfl)
        map_smul' := fun c z ↦ by
          have h1 : u z.2.choose = z.1 := z.2.choose_spec
          have hc : u (c • z).2.choose = (c • z).1 := (c • z).2.choose_spec
          rw [RingHom.id_apply, ← φ.map_smul]
          exact hwelldef _ _ (by rw [hc, u.map_smul, h1]; rfl) }
    have hφ₀_le : ∀ z : S, ‖φ₀ z‖ ≤ q z.1 := fun z ↦ by
      have hz : u z.2.choose = z.1 := z.2.choose_spec
      calc ‖φ z.2.choose‖ ≤ p z.2.choose := hpA φ hφ _
        _ ≤ q (u z.2.choose) := hpq _
        _ = q z.1 := by rw [hz]
    obtain ⟨ψ, hψ_ext, hψ_le⟩ :=
      Module.Dual.exists_continuous_extension_of_le_seminorm S φ₀ hq_cont hφ₀_le
    refine ⟨ψ, hψ_le, ?_⟩
    ext x
    have hmem : u x ∈ S := ⟨x, rfl⟩
    have h1 : ψ (u x) = φ₀ ⟨u x, hmem⟩ := hψ_ext ⟨u x, hmem⟩
    exact h1.trans (hwelldef _ _ hmem.choose_spec)
  -- (3) → (4)
  tfae_have 3 → 4 := fun hlift A hA ↦ by
    obtain ⟨B, hB, hAB⟩ := hlift A hA
    exact ⟨B, hB, (image_mono hAB).trans subset_closedAbsConvexHull⟩
  -- (4) → (2)
  tfae_have 4 → 2 := fun hlift l hl ↦ by
    rw [LocallyConvexSpace.tendsto_iff_uniform_equicontinuous (𝕜 := 𝕜) (E := E)]
    intro A hA ε hε
    obtain ⟨B, hB, hAB⟩ := hlift A hA
    have hFu := (LocallyConvexSpace.tendsto_iff_uniform_equicontinuous (𝕜 := 𝕜) (E := F)).mp hl B hB
      ε hε
    filter_upwards [hFu] with x hx
    intro φ hφ
    have hmem_hull : StrongDual.toWeakDual φ ∈
        closedAbsConvexHull 𝕜
          (StrongDual.toWeakDual '' ((fun ψ : StrongDual 𝕜 F ↦ ψ.comp u) '' B)) :=
      hAB (mem_image_of_mem _ hφ)
    have hsub_pol : StrongDual.toWeakDual '' ((fun ψ : StrongDual 𝕜 F ↦ ψ.comp u) '' B) ⊆
        {η : WeakDual 𝕜 E | ‖(StrongDual.toWeakDual.symm η) x‖ ≤ ε} := by
      rintro _ ⟨_, ⟨ψ, hψB, rfl⟩, rfl⟩
      have hxψ := hx ψ hψB
      change ‖ψ (u x)‖ ≤ ε
      simpa only [sub_zero] using hxψ
    have hclosed : IsClosed {η : WeakDual 𝕜 E | ‖(StrongDual.toWeakDual.symm η) x‖ ≤ ε} :=
      isClosed_le (WeakDual.eval_continuous x).norm continuous_const
    have habs : AbsConvex 𝕜 {η : WeakDual 𝕜 E | ‖(StrongDual.toWeakDual.symm η) x‖ ≤ ε} := by
      refine ⟨?_, ?_⟩
      · intro c hc η hη
        rcases hη with ⟨ξ, hξ, rfl⟩
        change ‖c * (StrongDual.toWeakDual.symm ξ) x‖ ≤ ε
        rw [norm_mul]
        calc ‖c‖ * ‖(StrongDual.toWeakDual.symm ξ) x‖
            ≤ 1 * ε := mul_le_mul hc hξ (norm_nonneg _) zero_le_one
          _ = ε := one_mul ε
      · intro η₁ hη₁ η₂ hη₂ a b ha hb hab
        change ‖a * (StrongDual.toWeakDual.symm η₁) x +
            b * (StrongDual.toWeakDual.symm η₂) x‖ ≤ ε
        have ha_r : ‖a‖ = RCLike.re a := by
          have hi := (RCLike.nonneg_iff.mp ha).2
          have heq : a = (RCLike.re a : 𝕜) := by
            apply RCLike.ext <;> simp [hi]
          conv_lhs => rw [heq]
          rw [RCLike.norm_ofReal, abs_of_nonneg (RCLike.nonneg_iff.mp ha).1]
        have hb_r : ‖b‖ = RCLike.re b := by
          have hi := (RCLike.nonneg_iff.mp hb).2
          have heq : b = (RCLike.re b : 𝕜) := by
            apply RCLike.ext <;> simp [hi]
          conv_lhs => rw [heq]
          rw [RCLike.norm_ofReal, abs_of_nonneg (RCLike.nonneg_iff.mp hb).1]
        have hsum_r : RCLike.re a + RCLike.re b = 1 := by
          simpa only [map_add, RCLike.one_re] using congr_arg RCLike.re hab
        calc ‖a * (StrongDual.toWeakDual.symm η₁) x + b * (StrongDual.toWeakDual.symm η₂) x‖
            ≤ ‖a * (StrongDual.toWeakDual.symm η₁) x‖ +
                ‖b * (StrongDual.toWeakDual.symm η₂) x‖ := norm_add_le _ _
          _ = ‖a‖ * ‖(StrongDual.toWeakDual.symm η₁) x‖ +
                ‖b‖ * ‖(StrongDual.toWeakDual.symm η₂) x‖ := by rw [norm_mul, norm_mul]
          _ ≤ ‖a‖ * ε + ‖b‖ * ε := add_le_add
                (mul_le_mul_of_nonneg_left hη₁ (norm_nonneg a))
                (mul_le_mul_of_nonneg_left hη₂ (norm_nonneg b))
          _ = (RCLike.re a + RCLike.re b) * ε := by rw [ha_r, hb_r]; ring
          _ = ε := by rw [hsum_r, one_mul]
    have hval : ‖φ x‖ ≤ ε := closedAbsConvexHull_min hsub_pol habs hclosed hmem_hull
    simpa only [id_eq, sub_zero] using hval
  tfae_finish

/-- Equicontinuous lifting characterization of `IsInducing u`. -/
theorem ContinuousLinearMap.isInducing_iff_equicontinuous_lift (u : E →L[𝕜] F) :
    IsInducing u ↔
      ∀ A : Set (StrongDual 𝕜 E), StrongDual.IsEquicontinuous A →
        ∃ B : Set (StrongDual 𝕜 F), StrongDual.IsEquicontinuous B ∧
          A ⊆ (fun ψ : StrongDual 𝕜 F ↦ ψ.comp u) '' B :=
  (u.isInducing_tfae).out 1 3

/-- Weak-$*$ closed absolutely convex hull lifting characterization of `IsInducing u`. -/
theorem ContinuousLinearMap.isInducing_iff_closedAbsConvexHull_lift (u : E →L[𝕜] F) :
    IsInducing u ↔
      ∀ A : Set (StrongDual 𝕜 E), StrongDual.IsEquicontinuous A →
        ∃ B : Set (StrongDual 𝕜 F), StrongDual.IsEquicontinuous B ∧
          StrongDual.toWeakDual '' A ⊆
            closedAbsConvexHull 𝕜
              (StrongDual.toWeakDual '' ((fun ψ : StrongDual 𝕜 F ↦ ψ.comp u) '' B)) :=
  (u.isInducing_tfae).out 1 4

/-- Continuous seminorm domination characterization of `IsInducing u`. -/
theorem ContinuousLinearMap.isInducing_iff_forall_seminorm_le (u : E →L[𝕜] F) :
    IsInducing u ↔
      ∀ p : Seminorm 𝕜 E, Continuous p →
        ∃ q : Seminorm 𝕜 F, Continuous q ∧ ∀ x : E, p x ≤ q (u x) :=
  (u.isInducing_tfae).out 1 5

/-- **Topological Embedding Criterion**: an injective continuous linear map `u : E →L[𝕜] F`
satisfying the equicontinuous weak-$*$ closed absolutely convex hull lifting criterion is a
topological embedding (`IsEmbedding u`). -/
theorem ContinuousLinearMap.isEmbedding_of_equicontinuous_lift (u : E →L[𝕜] F)
    (hinj : Injective u)
    (hlift : ∀ A : Set (StrongDual 𝕜 E), StrongDual.IsEquicontinuous A →
      ∃ B : Set (StrongDual 𝕜 F), StrongDual.IsEquicontinuous B ∧
        StrongDual.toWeakDual '' A ⊆
          closedAbsConvexHull 𝕜
            (StrongDual.toWeakDual '' ((fun ψ : StrongDual 𝕜 F ↦ ψ.comp u) '' B))) :
    IsEmbedding u :=
  ⟨(u.isInducing_iff_closedAbsConvexHull_lift).mpr hlift, hinj⟩

/-- **Polar Topology Inducing Criterion**: for a linear map `u : E →ₗ[𝕜] PolarSpace B₂ 𝔖₂ h₂`
between polar spaces `PolarSpace B₁ 𝔖₁ h₁` and `PolarSpace B₂ 𝔖₂ h₂`, if every `A ∈ 𝔖₁` has its
image under `B₁` dominated by some `C ∈ 𝔖₂` pulled back along `u`, then `u` reflects convergence
and is topologically inducing (assuming `u` is continuous). -/
theorem LinearMap.isInducing_polarSpace_of_lift {E₁ F₁ E₂ F₂ : Type*}
    [AddCommGroup E₁] [Module 𝕜 E₁] [AddCommGroup F₁] [Module 𝕜 F₁]
    [AddCommGroup E₂] [Module 𝕜 E₂] [AddCommGroup F₂] [Module 𝕜 F₂]
    (B₁ : E₁ →ₗ[𝕜] F₁ →ₗ[𝕜] 𝕜) {𝔖₁ : Set (Set E₁)} (h₁ : B₁.IsDualityBornology 𝔖₁)
    (B₂ : E₂ →ₗ[𝕜] F₂ →ₗ[𝕜] 𝕜) {𝔖₂ : Set (Set E₂)} (h₂ : B₂.IsDualityBornology 𝔖₂)
    (u : PolarSpace B₁ 𝔖₁ h₁ →L[𝕜] PolarSpace B₂ 𝔖₂ h₂)
    (hlift : ∀ A ∈ 𝔖₁, ∃ C ∈ 𝔖₂, ∀ x ∈ A, ∃ y ∈ C, ∀ v : F₁,
      B₁ x v = B₂ y ((toPolarSpace B₂ 𝔖₂ h₂).symm (u (toPolarSpace B₁ 𝔖₁ h₁ v)))) :
    IsInducing u := by
  have h0 : 𝓝 (0 : PolarSpace B₁ 𝔖₁ h₁) = Filter.comap u (𝓝 (0 : PolarSpace B₂ 𝔖₂ h₂)) := by
    refine le_antisymm ?_ ?_
    · rw [← Filter.tendsto_iff_comap]
      simpa only [map_zero] using u.continuous.tendsto 0
    · intro U hU
      obtain ⟨A, hA, hAU⟩ := (PolarSpace.hasBasis_nhds_zero_polar B₁ 𝔖₁ h₁).mem_iff.mp hU
      obtain ⟨C, hC, hAC⟩ := hlift A hA
      have hC_mem : toPolarSpace B₂ 𝔖₂ h₂ '' B₂.polar C ∈ 𝓝 (0 : PolarSpace B₂ 𝔖₂ h₂) :=
        (PolarSpace.hasBasis_nhds_zero_polar B₂ 𝔖₂ h₂).mem_of_mem hC
      refine Filter.mem_comap.mpr ⟨toPolarSpace B₂ 𝔖₂ h₂ '' B₂.polar C, hC_mem, fun v hv ↦ ?_⟩
      obtain ⟨w, hw, hw_eq⟩ := hv
      refine hAU ⟨(toPolarSpace B₁ 𝔖₁ h₁).symm v, ?_, rfl⟩
      intro x hx
      obtain ⟨y, hyC, hxy⟩ := hAC x hx
      rw [hxy]
      have hw' : (toPolarSpace B₂ 𝔖₂ h₂).symm (u v) = w := by
        rw [← hw_eq]; rfl
      change ‖B₂ y ((toPolarSpace B₂ 𝔖₂ h₂).symm (u v))‖ ≤ 1
      rw [hw']
      exact hw y hyC
  rw [isInducing_iff]
  apply TopologicalSpace.ext_nhds
  intro x
  rw [nhds_induced]
  have htrans_1 : 𝓝 x = Filter.map (x + ·) (𝓝 (0 : PolarSpace B₁ 𝔖₁ h₁)) := by simp
  have htrans_2 : 𝓝 (u x) = Filter.map (u x + ·) (𝓝 (0 : PolarSpace B₂ 𝔖₂ h₂)) := by simp
  rw [htrans_1, h0, htrans_2]
  ext s
  constructor
  · intro hs
    rw [Filter.mem_map, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    rw [Filter.mem_comap]
    refine ⟨(u x + ·) '' t, ?_, ?_⟩
    · rw [Filter.mem_map]
      exact Filter.mem_of_superset ht fun v hv ↦ ⟨v, hv, rfl⟩
    · intro y hy
      rcases hy with ⟨v, hv, hv_eq⟩
      change u x + v = u y at hv_eq
      have hsub : u (y - x) = v := by
        rw [map_sub, ← hv_eq]
        exact add_sub_cancel_left (u x) v
      have hyx : y - x ∈ u ⁻¹' t := by
        change u (y - x) ∈ t
        rw [hsub]; exact hv
      simpa [add_sub_cancel] using hts hyx
  · intro hs
    rw [Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    rw [Filter.mem_map] at ht
    rw [Filter.mem_map, Filter.mem_comap]
    refine ⟨(u x + ·) ⁻¹' t, ht, fun y hy ↦ ?_⟩
    apply hts
    change u (x + y) ∈ t
    rw [map_add]
    exact hy

end TopologicalInducingCriteria

/-! ### Section 3: Injective and nuclear projective tensor product embedding theorems -/

section NuclearTensorEmbedding

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [LocallyConvexSpace ℝ F]
  [AddCommGroup G] [Module 𝕜 G] [Module ℝ G] [IsScalarTower ℝ 𝕜 G]
  [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul 𝕜 G] [LocallyConvexSpace ℝ G]

/-- **Injective Cross-Seminorm Domination via Equicontinuous Bilinear Lifting**: given a linear map
`u : E ⊗[𝕜] F →ₗ[𝕜] G`, if every pair of equicontinuous subsets `A ⊆ E'`, `B ⊆ F'` admits an
equicontinuous subset `C ⊆ G'` lifting all products `(x, y) ↦ φ x * ψ y`, then every continuous
injective cross-seminorm `p.injectiveTensor q` is dominated by a continuous seminorm `r` on `G`
pulled back along `u`. -/
theorem Seminorm.injectiveTensor_le_of_equicontinuous_tensor_lift
    (u : E ⊗[𝕜] F →ₗ[𝕜] G)
    (hlift : ∀ (A : Set (StrongDual 𝕜 E)) (B : Set (StrongDual 𝕜 F)),
      StrongDual.IsEquicontinuous A → StrongDual.IsEquicontinuous B →
      ∃ C : Set (StrongDual 𝕜 G), StrongDual.IsEquicontinuous C ∧
        ∀ φ ∈ A, ∀ ψ ∈ B, ∃ χ ∈ C, ∀ (x : E) (y : F), χ (u (x ⊗ₜ[𝕜] y)) = φ x * ψ y)
    {p : Seminorm 𝕜 E} {q : Seminorm 𝕜 F} (hp : Continuous p) (hq : Continuous q) :
    ∃ r : Seminorm 𝕜 G, Continuous r ∧ ∀ z : E ⊗[𝕜] F, (p.injectiveTensor q) z ≤ r (u z) := by
  let A : Set (StrongDual 𝕜 E) := {φ : StrongDual 𝕜 E | ∀ x : E, ‖φ x‖ ≤ p x}
  let B : Set (StrongDual 𝕜 F) := {ψ : StrongDual 𝕜 F | ∀ y : F, ‖ψ y‖ ≤ q y}
  have hA : StrongDual.IsEquicontinuous A :=
    StrongDual.isEquicontinuous_iff_exists_continuous_seminorm.mpr ⟨p, hp, fun _ hφ ↦ hφ⟩
  have hB : StrongDual.IsEquicontinuous B :=
    StrongDual.isEquicontinuous_iff_exists_continuous_seminorm.mpr ⟨q, hq, fun _ hψ ↦ hψ⟩
  obtain ⟨C, hC, hABC⟩ := hlift A B hA hB
  obtain ⟨r, hr_cont, hrC⟩ := StrongDual.isEquicontinuous_iff_exists_continuous_seminorm.mp hC
  refine ⟨r, hr_cont, fun z ↦ ?_⟩
  rw [Seminorm.injectiveTensor_def]
  refine (TensorProduct.injectiveSeminorm_le_iff_forall_norm_le_one (apply_nonneg r (u z))).mpr ?_
  intro f g hf hg
  -- Lift `f : StrongDual 𝕜 p.Pre` and `g : StrongDual 𝕜 q.Pre` to `φ ∈ A` and `ψ ∈ B`.
  let φ_lin : E →ₗ[𝕜] 𝕜 := f.toLinearMap.comp p.toPre.toLinearMap
  have hφ_dom : ∀ x : E, ‖φ_lin x‖ ≤ p x := fun x ↦ by
    calc ‖f (p.toPre x)‖ ≤ ‖f‖ * ‖p.toPre x‖ := f.le_opNorm _
      _ ≤ 1 * p x := mul_le_mul hf (le_of_eq (Seminorm.norm_toPre p x)) (norm_nonneg _) zero_le_one
      _ = p x := one_mul _
  have hφ_cont : Continuous φ_lin :=
    continuous_of_continuousAt_zero φ_lin (by
      change Tendsto φ_lin (𝓝 0) (𝓝 (φ_lin 0))
      rw [map_zero, Metric.tendsto_nhds]
      intro ε hε
      have hmem : p ⁻¹' Iio ε ∈ 𝓝 (0 : E) :=
        hp.continuousAt.preimage_mem_nhds (by simpa only [map_zero] using Iio_mem_nhds hε)
      filter_upwards [hmem] with x hx
      rw [dist_zero_right]
      exact (hφ_dom x).trans_lt hx)
  let φ : StrongDual 𝕜 E := { toLinearMap := φ_lin, cont := hφ_cont }
  let ψ_lin : F →ₗ[𝕜] 𝕜 := g.toLinearMap.comp q.toPre.toLinearMap
  have hψ_dom : ∀ y : F, ‖ψ_lin y‖ ≤ q y := fun y ↦ by
    calc ‖g (q.toPre y)‖ ≤ ‖g‖ * ‖q.toPre y‖ := g.le_opNorm _
      _ ≤ 1 * q y := mul_le_mul hg (le_of_eq (Seminorm.norm_toPre q y)) (norm_nonneg _) zero_le_one
      _ = q y := one_mul _
  have hψ_cont : Continuous ψ_lin :=
    continuous_of_continuousAt_zero ψ_lin (by
      change Tendsto ψ_lin (𝓝 0) (𝓝 (ψ_lin 0))
      rw [map_zero, Metric.tendsto_nhds]
      intro ε hε
      have hmem : q ⁻¹' Iio ε ∈ 𝓝 (0 : F) :=
        hq.continuousAt.preimage_mem_nhds (by simpa only [map_zero] using Iio_mem_nhds hε)
      filter_upwards [hmem] with y hy
      rw [dist_zero_right]
      exact (hψ_dom y).trans_lt hy)
  let ψ : StrongDual 𝕜 F := { toLinearMap := ψ_lin, cont := hψ_cont }
  have hφA : φ ∈ A := hφ_dom
  have hψB : ψ ∈ B := hψ_dom
  obtain ⟨χ, hχC, hχ_eq⟩ := hABC φ hφA ψ hψB
  have hval : g (TensorProduct.contractStrongDual 𝕜 p.Pre q.Pre
      (TensorProduct.congr p.toPre q.toPre z) f) = χ (u z) := by
    induction z with
    | tmul x y =>
      simp only [TensorProduct.congr_tmul, TensorProduct.contractStrongDual_tmul, map_smul,
        smul_eq_mul, hχ_eq x y]
      rfl
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, add_apply, hz₁, hz₂]
  rw [hval]
  exact hrC χ hχC (u z)

/-- **Nuclear Projective Tensor Product Inducing Theorem**:
when `E` is nuclear (`IsNuclearSpace 𝕜 E`), a continuous linear map
`u : LocallyConvex.ProjectiveTensor 𝕜 E F →L[𝕜] G` is topologically inducing (`IsInducing u`)
whenever every pair of equicontinuous subsets `A ⊆ E'`, `B ⊆ F'` lifts to an equicontinuous subset
`C ⊆ G'` satisfying `χ (u (x ⊗ₜ y)) = φ x * ψ y`. -/
theorem LocallyConvex.ProjectiveTensor.isInducing_of_equicontinuous_tensor_lift
    [IsNuclearSpace 𝕜 E]
    (u : LocallyConvex.ProjectiveTensor 𝕜 E F →L[𝕜] G)
    (hlift : ∀ (A : Set (StrongDual 𝕜 E)) (B : Set (StrongDual 𝕜 F)),
      StrongDual.IsEquicontinuous A → StrongDual.IsEquicontinuous B →
      ∃ C : Set (StrongDual 𝕜 G), StrongDual.IsEquicontinuous C ∧
        ∀ φ ∈ A, ∀ ψ ∈ B, ∃ χ ∈ C,
          ∀ (x : E) (y : F), χ (u (LocallyConvex.ProjectiveTensor.tmul 𝕜 E F x y)) = φ x * ψ y) :
    IsInducing u := by
  refine (u.isInducing_iff_forall_seminorm_le).mpr fun s hs ↦ ?_
  obtain ⟨t, D, -, ht⟩ :=
    Seminorm.bound_of_continuous LocallyConvex.ProjectiveTensor.withSeminorms s hs
  -- Dominate each projective cross-seminorm `(p, q) ∈ t` using nuclearity + equicontinuous lift.
  let uAlg : E ⊗[𝕜] F →ₗ[𝕜] G :=
    u.toLinearMap.comp (LocallyConvex.ProjectiveTensor.equiv 𝕜 E F).symm.toLinearMap
  have hlift_alg : ∀ (A : Set (StrongDual 𝕜 E)) (B : Set (StrongDual 𝕜 F)),
      StrongDual.IsEquicontinuous A → StrongDual.IsEquicontinuous B →
      ∃ C : Set (StrongDual 𝕜 G), StrongDual.IsEquicontinuous C ∧
        ∀ φ ∈ A, ∀ ψ ∈ B, ∃ χ ∈ C, ∀ (x : E) (y : F), χ (uAlg (x ⊗ₜ[𝕜] y)) = φ x * ψ y :=
    fun A B hA hB ↦ hlift A B hA hB
  have hdom_each : ∀ a ∈ t,
      ∃ r : Seminorm 𝕜 G, Continuous r ∧
        ∀ z : LocallyConvex.ProjectiveTensor 𝕜 E F,
          LocallyConvex.ProjectiveTensor.seminorm a.1.1 a.2.1 z ≤ r (u z) := by
    intro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ _
    obtain ⟨p', hp'_cont, -, C, hC_nonneg, hpi_eps⟩ :=
      IsNuclearSpace.projectiveTensor_le_mul_injectiveTensor hp q
    obtain ⟨r, hr_cont, hr_le⟩ :=
      Seminorm.injectiveTensor_le_of_equicontinuous_tensor_lift uAlg hlift_alg hp'_cont hq
    let Cnn : ℝ≥0 := ⟨C, hC_nonneg⟩
    refine ⟨Cnn • r, hr_cont.const_smul Cnn, fun z ↦ ?_⟩
    change (p.projectiveTensor q) z.toTensorProduct ≤ C * r (u z)
    calc (p.projectiveTensor q) z.toTensorProduct
        ≤ C * (p'.injectiveTensor q) z.toTensorProduct := hpi_eps z.toTensorProduct
      _ ≤ C * r (u z) := mul_le_mul_of_nonneg_left (hr_le z.toTensorProduct) hC_nonneg
  classical
  choose r hr_cont hr_le using hdom_each
  let R : Seminorm 𝕜 G := D • t.attach.sup (fun a ↦ r a.1 a.2)
  have hR_cont : Continuous R :=
    (Seminorm.continuous_finsetSup fun a _ ↦ hr_cont a.1 a.2).const_smul D
  refine ⟨R, hR_cont, fun z ↦ ?_⟩
  calc s z ≤ (D • t.sup (fun a ↦ LocallyConvex.ProjectiveTensor.seminorm a.1.1 a.2.1)) z := ht z
    _ = (D : ℝ) * (t.sup (fun a ↦ LocallyConvex.ProjectiveTensor.seminorm a.1.1 a.2.1)) z := rfl
    _ ≤ (D : ℝ) * (t.attach.sup (fun a ↦ r a.1 a.2)) (u z) := by
        refine mul_le_mul_of_nonneg_left ?_ D.coe_nonneg
        rw [Seminorm.finset_sup_apply]
        have hsup_le : (t.sup fun a ↦ (⟨LocallyConvex.ProjectiveTensor.seminorm a.1.1 a.2.1 z,
            apply_nonneg _ z⟩ : ℝ≥0)) ≤
            ⟨(t.attach.sup fun a ↦ r a.1 a.2) (u z), apply_nonneg _ (u z)⟩ :=
          Finset.sup_le fun a ha ↦ by
            refine NNReal.coe_le_coe.mp ?_
            exact (hr_le a ha z).trans
              ((Finset.le_sup (f := fun b : {x // x ∈ t} ↦ r b.1 b.2)
                (Finset.mem_attach t ⟨a, ha⟩)) (u z))
        exact NNReal.coe_le_coe.mpr hsup_le

/-- **Net Convergence Reflection for Nuclear Projective Tensor Products**: under the hypotheses of
`LocallyConvex.ProjectiveTensor.isInducing_of_equicontinuous_tensor_lift`, any filter/net in
`ProjectiveTensor 𝕜 E F` whose image under `u` converges in `G` already converges in
`ProjectiveTensor 𝕜 E F`. -/
theorem LocallyConvex.ProjectiveTensor.tendsto_of_tendsto_comp_of_equicontinuous_tensor_lift
    [IsNuclearSpace 𝕜 E]
    (u : LocallyConvex.ProjectiveTensor 𝕜 E F →L[𝕜] G)
    (hlift : ∀ (A : Set (StrongDual 𝕜 E)) (B : Set (StrongDual 𝕜 F)),
      StrongDual.IsEquicontinuous A → StrongDual.IsEquicontinuous B →
      ∃ C : Set (StrongDual 𝕜 G), StrongDual.IsEquicontinuous C ∧
        ∀ φ ∈ A, ∀ ψ ∈ B, ∃ χ ∈ C,
          ∀ (x : E) (y : F), χ (u (LocallyConvex.ProjectiveTensor.tmul 𝕜 E F x y)) = φ x * ψ y)
    {ι : Type*} {l : Filter ι} {f : ι → LocallyConvex.ProjectiveTensor 𝕜 E F}
    {z₀ : LocallyConvex.ProjectiveTensor 𝕜 E F}
    (hf : Tendsto (fun i ↦ u (f i)) l (𝓝 (u z₀))) :
    Tendsto f l (𝓝 z₀) :=
  (LocallyConvex.ProjectiveTensor.isInducing_of_equicontinuous_tensor_lift u hlift).tendsto_nhds_iff
    |>.mpr hf

end NuclearTensorEmbedding

section CompletedNuclearTensorIso

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
  [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [LocallyConvexSpace ℝ F]
  [AddCommGroup G] [Module 𝕜 G] [Module ℝ G] [IsScalarTower ℝ 𝕜 G]
  [UniformSpace G] [IsUniformAddGroup G] [ContinuousSMul 𝕜 G] [LocallyConvexSpace ℝ G]
  [CompleteSpace G] [T2Space G]

/-- **Kernel-Theorem Prototype (Completed Nuclear Projective Tensor Isomorphism)**: if `E` is
nuclear, `G` is complete and Hausdorff, and `u : LocallyConvex.ProjectiveTensor 𝕜 E F →L[𝕜] G`
has dense range and satisfies the equicontinuous tensor-lifting criterion, then `u` extends
uniquely to a topological linear isomorphism
`LocallyConvex.CompletedProjectiveTensor 𝕜 E F ≃L[𝕜] G`. -/
noncomputable def LocallyConvex.CompletedProjectiveTensor.equivOfEquicontinuousTensorLift
    [IsNuclearSpace 𝕜 E]
    (u : LocallyConvex.ProjectiveTensor 𝕜 E F →L[𝕜] G)
    (hdense : DenseRange u)
    (hlift : ∀ (A : Set (StrongDual 𝕜 E)) (B : Set (StrongDual 𝕜 F)),
      StrongDual.IsEquicontinuous A → StrongDual.IsEquicontinuous B →
      ∃ C : Set (StrongDual 𝕜 G), StrongDual.IsEquicontinuous C ∧
        ∀ φ ∈ A, ∀ ψ ∈ B, ∃ χ ∈ C,
          ∀ (x : E) (y : F), χ (u (LocallyConvex.ProjectiveTensor.tmul 𝕜 E F x y)) = φ x * ψ y) :
    LocallyConvex.CompletedProjectiveTensor 𝕜 E F ≃L[𝕜] G :=
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  have hind : IsInducing u :=
    LocallyConvex.ProjectiveTensor.isInducing_of_equicontinuous_tensor_lift u hlift
  have huind : IsUniformInducing u :=
    AddMonoidHom.isUniformInducing_of_isInducing (f := u.toAddMonoidHom) hind
  let toFun : LocallyConvex.CompletedProjectiveTensor 𝕜 E F →L[𝕜] G := u.fromCompletion
  let invFun : G →L[𝕜] LocallyConvex.CompletedProjectiveTensor 𝕜 E F :=
    (UniformSpace.Completion.toComplL :
      LocallyConvex.ProjectiveTensor 𝕜 E F →L[𝕜]
        LocallyConvex.CompletedProjectiveTensor 𝕜 E F).extend u
  { toLinearMap := toFun.toLinearMap
    invFun := invFun
    left_inv := fun z ↦ by
      have hcomp : invFun.comp toFun =
          ContinuousLinearMap.id 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) := by
        let iL : LocallyConvex.ProjectiveTensor 𝕜 E F →L[𝕜]
            LocallyConvex.CompletedProjectiveTensor 𝕜 E F :=
          UniformSpace.Completion.toComplL
        have h1 : iL.fromCompletion = invFun.comp toFun :=
          ContinuousLinearMap.fromCompletion_unique iL (invFun.comp toFun) fun x ↦ by
            simp only [ContinuousLinearMap.comp_apply, toFun, invFun, iL,
              ContinuousLinearMap.fromCompletion_apply_coe,
              ContinuousLinearMap.extend_eq _ hdense huind]
        have h2 : iL.fromCompletion =
            ContinuousLinearMap.id 𝕜 (LocallyConvex.CompletedProjectiveTensor 𝕜 E F) :=
          ContinuousLinearMap.fromCompletion_unique iL _ fun _ ↦ rfl
        exact h1.symm.trans h2
      exact congr_arg
        (fun f : LocallyConvex.CompletedProjectiveTensor 𝕜 E F →L[𝕜]
            LocallyConvex.CompletedProjectiveTensor 𝕜 E F ↦ f z) hcomp
    right_inv := fun y ↦ by
      have hcomp : toFun.comp invFun = ContinuousLinearMap.id 𝕜 G := by
        have h1 : (toFun.comp invFun).comp u = u := by
          ext x
          simp only [ContinuousLinearMap.comp_apply, toFun, invFun,
            ContinuousLinearMap.extend_eq _ hdense huind,
            UniformSpace.Completion.coe_toComplL, ContinuousLinearMap.fromCompletion_apply_coe]
        have h2 := ContinuousLinearMap.extend_unique u hdense huind (toFun.comp invFun) h1
        have h3 := ContinuousLinearMap.extend_unique u hdense huind
          (ContinuousLinearMap.id 𝕜 G) rfl
        exact h2.symm.trans h3
      exact congr_arg (fun f : G →L[𝕜] G ↦ f y) hcomp
    continuous_toFun := toFun.continuous
    continuous_invFun := invFun.continuous }

@[simp, grind =]
theorem LocallyConvex.CompletedProjectiveTensor.equivOfEquicontinuousTensorLift_coe
    [IsNuclearSpace 𝕜 E]
    (u : LocallyConvex.ProjectiveTensor 𝕜 E F →L[𝕜] G)
    (hdense : DenseRange u)
    (hlift : ∀ (A : Set (StrongDual 𝕜 E)) (B : Set (StrongDual 𝕜 F)),
      StrongDual.IsEquicontinuous A → StrongDual.IsEquicontinuous B →
      ∃ C : Set (StrongDual 𝕜 G), StrongDual.IsEquicontinuous C ∧
        ∀ φ ∈ A, ∀ ψ ∈ B, ∃ χ ∈ C,
          ∀ (x : E) (y : F), χ (u (LocallyConvex.ProjectiveTensor.tmul 𝕜 E F x y)) = φ x * ψ y)
    (z : LocallyConvex.ProjectiveTensor 𝕜 E F) :
    LocallyConvex.CompletedProjectiveTensor.equivOfEquicontinuousTensorLift u hdense hlift
        (z : LocallyConvex.CompletedProjectiveTensor 𝕜 E F) = u z := by
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  exact ContinuousLinearMap.fromCompletion_apply_coe u z

@[grind =]
theorem LocallyConvex.CompletedProjectiveTensor.equivOfEquicontinuousTensorLift_tmul
    [IsNuclearSpace 𝕜 E]
    (u : LocallyConvex.ProjectiveTensor 𝕜 E F →L[𝕜] G)
    (hdense : DenseRange u)
    (hlift : ∀ (A : Set (StrongDual 𝕜 E)) (B : Set (StrongDual 𝕜 F)),
      StrongDual.IsEquicontinuous A → StrongDual.IsEquicontinuous B →
      ∃ C : Set (StrongDual 𝕜 G), StrongDual.IsEquicontinuous C ∧
        ∀ φ ∈ A, ∀ ψ ∈ B, ∃ χ ∈ C,
          ∀ (x : E) (y : F), χ (u (LocallyConvex.ProjectiveTensor.tmul 𝕜 E F x y)) = φ x * ψ y)
    (x : E) (y : F) :
    LocallyConvex.CompletedProjectiveTensor.equivOfEquicontinuousTensorLift u hdense hlift
        (LocallyConvex.CompletedProjectiveTensor.tmul 𝕜 E F x y) =
      u (LocallyConvex.ProjectiveTensor.tmul 𝕜 E F x y) := by
  have := uniformContinuousConstSMul_of_continuousConstSMul 𝕜 G
  exact ContinuousLinearMap.fromCompletion_apply_coe u _

end CompletedNuclearTensorIso

/-! ### Section 4: Topology comparison via equicontinuous compactologies and Mackey spaces -/

section TopologyComparisonAndMackey

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E]

private def TopCopy {X : Type*} (_ : TopologicalSpace X) : Type _ := X

section TopCopyInst
variable {R₁ R₂ R X : Type*} (τ : TopologicalSpace X)
private instance [AddCommGroup X] : AddCommGroup (TopCopy τ) := inferInstanceAs (AddCommGroup X)

private instance [SMul R X] : SMul R (TopCopy τ) := inferInstanceAs (SMul R X)

private instance [Semiring R] [AddCommGroup X] [Module R X] : Module R (TopCopy τ) :=
  inferInstanceAs (Module R X)

private instance [SMul R₁ R₂] [SMul R₁ X] [SMul R₂ X] [IsScalarTower R₁ R₂ X] :
    IsScalarTower R₁ R₂ (TopCopy τ) := inferInstanceAs (IsScalarTower R₁ R₂ X)

private instance : TopologicalSpace (TopCopy τ) := τ
end TopCopyInst

/-- **Comparison of Locally Convex Topologies via Equicontinuous Compactologies**: for two locally
convex vector-space topologies `τ₁` and `τ₂` on `E`, `τ₁ ≤ τ₂` (`τ₁` is finer than `τ₂`) if and
only if every `τ₂`-equicontinuous family of linear functionals on `E` is `τ₁`-equicontinuous. -/
theorem LocallyConvexSpace.le_iff_equicontinuous_subset
    (τ₁ τ₂ : TopologicalSpace E)
    (hadd₁ : @IsTopologicalAddGroup E τ₁ _) (hsmul₁ : @ContinuousSMul 𝕜 E _ _ τ₁)
    (hlc₁ : @LocallyConvexSpace ℝ E _ _ _ _ τ₁)
    (hadd₂ : @IsTopologicalAddGroup E τ₂ _) (hsmul₂ : @ContinuousSMul 𝕜 E _ _ τ₂)
    (hlc₂ : @LocallyConvexSpace ℝ E _ _ _ _ τ₂) :
    τ₁ ≤ τ₂ ↔
      ∀ H : Set (E →ₗ[𝕜] 𝕜),
        (∃ U ∈ @nhds E τ₂ 0, ∀ f ∈ H, ∀ x ∈ U, ‖f x‖ ≤ 1) →
        ∃ V ∈ @nhds E τ₁ 0, ∀ f ∈ H, ∀ x ∈ V, ‖f x‖ ≤ 1 := by
  have : IsTopologicalAddGroup (TopCopy τ₁) := hadd₁
  have : ContinuousSMul 𝕜 (TopCopy τ₁) := hsmul₁
  have : LocallyConvexSpace ℝ (TopCopy τ₁) := hlc₁
  have : IsTopologicalAddGroup (TopCopy τ₂) := hadd₂
  have : ContinuousSMul 𝕜 (TopCopy τ₂) := hsmul₂
  have : LocallyConvexSpace ℝ (TopCopy τ₂) := hlc₂
  constructor
  · intro hle H ⟨U, hU, hHU⟩
    exact ⟨U, nhds_mono hle hU, hHU⟩
  · intro hsub
    let u : TopCopy τ₁ →ₗ[𝕜] TopCopy τ₂ := LinearMap.id
    have hcont : Continuous u := by
      refine (LinearMap.continuous_iff_transpose_equicontinuous u).mpr fun B hB ↦ ?_
      obtain ⟨U, hU, hBU⟩ := StrongDual.isEquicontinuous_iff_exists_mem_nhds_polar.mp hB
      let H : Set (E →ₗ[𝕜] 𝕜) := (fun ψ : StrongDual 𝕜 (TopCopy τ₂) ↦ ψ.toLinearMap) '' B
      have hH₂ : ∃ U ∈ @nhds E τ₂ 0, ∀ f ∈ H, ∀ x ∈ U, ‖f x‖ ≤ 1 :=
        ⟨U, hU, by rintro _ ⟨ψ, hψ, rfl⟩ x hx; exact hBU hψ x hx⟩
      obtain ⟨V, hV, hHV⟩ := hsub H hH₂
      let A : Set (StrongDual 𝕜 (TopCopy τ₁)) := StrongDual.polar 𝕜 V
      refine ⟨A, StrongDual.isEquicontinuous_polar_nhds hV, fun ψ hψ ↦ ?_⟩
      let ψ_lin : TopCopy τ₁ →ₗ[𝕜] 𝕜 := ψ.toLinearMap
      have hψ_cont₁ : Continuous ψ_lin := by
        have hmem : ψ.toLinearMap ∈ H := mem_image_of_mem _ hψ
        exact (LinearMap.continuous_iff_mem_algDual_polar_nhds_zero (𝕜 := 𝕜) (E := TopCopy τ₁)
          ψ_lin).mpr ⟨V, hV, fun x hx ↦ hHV _ hmem x hx⟩
      let φ : StrongDual 𝕜 (TopCopy τ₁) := { toLinearMap := ψ_lin, cont := hψ_cont₁ }
      have hφA : φ ∈ A := fun x hx ↦ hHV _ (mem_image_of_mem _ hψ) x hx
      exact ⟨φ, hφA, fun _ ↦ rfl⟩
    exact continuous_id_iff_le.mp hcont

/-- Two locally convex topologies on `E` are equal if and only if they have the exact same
equicontinuous sets of linear functionals. -/
theorem LocallyConvexSpace.eq_iff_equicontinuous_eq
    (τ₁ τ₂ : TopologicalSpace E)
    (hadd₁ : @IsTopologicalAddGroup E τ₁ _) (hsmul₁ : @ContinuousSMul 𝕜 E _ _ τ₁)
    (hlc₁ : @LocallyConvexSpace ℝ E _ _ _ _ τ₁)
    (hadd₂ : @IsTopologicalAddGroup E τ₂ _) (hsmul₂ : @ContinuousSMul 𝕜 E _ _ τ₂)
    (hlc₂ : @LocallyConvexSpace ℝ E _ _ _ _ τ₂) :
    τ₁ = τ₂ ↔
      ∀ H : Set (E →ₗ[𝕜] 𝕜),
        (∃ U ∈ @nhds E τ₁ 0, ∀ f ∈ H, ∀ x ∈ U, ‖f x‖ ≤ 1) ↔
        (∃ U ∈ @nhds E τ₂ 0, ∀ f ∈ H, ∀ x ∈ U, ‖f x‖ ≤ 1) := by
  rw [le_antisymm_iff,
    LocallyConvexSpace.le_iff_equicontinuous_subset (𝕜 := 𝕜) τ₁ τ₂
      hadd₁ hsmul₁ hlc₁ hadd₂ hsmul₂ hlc₂,
    LocallyConvexSpace.le_iff_equicontinuous_subset (𝕜 := 𝕜) τ₂ τ₁
      hadd₂ hsmul₂ hlc₂ hadd₁ hsmul₁ hlc₁]
  constructor
  · intro ⟨h12, h21⟩ H
    exact ⟨h21 H, h12 H⟩
  · intro h
    exact ⟨fun H ↦ (h H).mpr, fun H ↦ (h H).mp⟩

section MackeySpaces

variable [tE : TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E]

/-- **Barrelled Spaces Carry the Mackey Topology**: on any barrelled locally convex space `E` over
`[RCLike 𝕜]`, the original topology equals the Mackey topology `τ(E, E')`. -/
theorem BarrelledSpace.topology_eq_mackeyTopology [BarrelledSpace 𝕜 E] :
    tE = (topDualPairing 𝕜 E).flip.mackeyTopology := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have hcompat : (topDualPairing 𝕜 E).flip.IsCompatibleTopology tE :=
    LinearMap.topDualPairing_flip_isCompatibleTopology
  have hge : (topDualPairing 𝕜 E).flip.mackeyTopology ≤ tE :=
    ((LinearMap.isCompatibleTopology_iff_mackeyTopology_le_and_le_weakBilin
      (topDualPairing 𝕜 E).flip tE).mp hcompat).2.2.2.1
  have hle : tE ≤ (topDualPairing 𝕜 E).flip.mackeyTopology := by
    have hm : (topDualPairing 𝕜 E).polarTopology (topDualPairing 𝕜 E).mackeyBornology
        (topDualPairing 𝕜 E).isDualityBornology_mackeyBornology =
        (topDualPairing 𝕜 E).flip.mackeyTopology :=
      (topDualPairing 𝕜 E).polarTopology_mackeyBornology_eq_mackeyTopology
    have hpol_le : (topDualPairing 𝕜 E).polarTopology (StrongDual.equicontinuousBornology 𝕜 E)
        (StrongDual.isDualityBornology_equicontinuousBornology 𝕜 E) ≤
        (topDualPairing 𝕜 E).polarTopology (topDualPairing 𝕜 E).mackeyBornology
        (topDualPairing 𝕜 E).isDualityBornology_mackeyBornology := by
      refine (topDualPairing 𝕜 E).polarTopology_le_of_forall_subset
        (topDualPairing 𝕜 E).isDualityBornology_mackeyBornology
        (StrongDual.isDualityBornology_equicontinuousBornology 𝕜 E) fun K hK ↦ ?_
      have hbd : IsVonNBounded 𝕜 (StrongDual.toWeakDual '' K) := hK.isCompact.isVonNBounded 𝕜
      have heq : StrongDual.IsEquicontinuous K :=
        ((BarrelledSpace.isEquicontinuous_tfae (𝕜 := 𝕜) (E := E) K).out 1 4).mpr hbd
      exact ⟨K, heq, Subset.rfl⟩
    calc tE = (topDualPairing 𝕜 E).polarTopology (StrongDual.equicontinuousBornology 𝕜 E)
            (StrongDual.isDualityBornology_equicontinuousBornology 𝕜 E) :=
          LocallyConvexSpace.topology_eq_polarTopology_equicontinuous (𝕜 := 𝕜) (E := E)
      _ ≤ (topDualPairing 𝕜 E).polarTopology (topDualPairing 𝕜 E).mackeyBornology
            (topDualPairing 𝕜 E).isDualityBornology_mackeyBornology := hpol_le
      _ = (topDualPairing 𝕜 E).flip.mackeyTopology := hm
  exact le_antisymm hle hge

/-- **Bornological Spaces Carry the Mackey Topology**: on any bornological locally convex space `E`
over `[RCLike 𝕜]`, the original topology equals the Mackey topology `τ(E, E')`. -/
theorem BornologicalSpace.topology_eq_mackeyTopology [BornologicalSpace 𝕜 E] :
    tE = (topDualPairing 𝕜 E).flip.mackeyTopology := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have hcompat : (topDualPairing 𝕜 E).flip.IsCompatibleTopology tE :=
    LinearMap.topDualPairing_flip_isCompatibleTopology
  have hge : (topDualPairing 𝕜 E).flip.mackeyTopology ≤ tE :=
    ((LinearMap.isCompatibleTopology_iff_mackeyTopology_le_and_le_weakBilin
      (topDualPairing 𝕜 E).flip tE).mp hcompat).2.2.2.1
  have hle : tE ≤ (topDualPairing 𝕜 E).flip.mackeyTopology := by
    let f : E →ₗ[𝕜] MackeySpace (topDualPairing 𝕜 E).flip := LinearMap.id
    have hcont : Continuous f := by
      refine (MackeySpace.withSeminorms (topDualPairing 𝕜 E).flip).continuous_of_continuous_comp f
        fun ⟨K, hK⟩ ↦ ?_
      let p : Seminorm 𝕜 E := (topDualPairing 𝕜 E).flip.mackeySeminorm K hK
      have hp_born : p.IsBornivorous := by
        intro B hB
        have hB_weak : IsVonNBounded 𝕜 (toWeakBilin (topDualPairing 𝕜 E).flip '' B) :=
          Bornology.isVonNBounded_iff_isVonNBounded_toWeakSpace.mp hB
        have hB_mackey : IsVonNBounded 𝕜 (toMackeySpace (topDualPairing 𝕜 E).flip '' B) := by
          have himg : toMackeySpace (topDualPairing 𝕜 E).flip '' B =
              (B : Set (MackeySpace (topDualPairing 𝕜 E).flip)) := by
            ext x
            exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
          rw [himg]
          exact ((LinearMap.isCompatibleTopology_mackeyTopology
              (topDualPairing 𝕜 E).flip).isVonNBounded_iff_weakBilin B).mpr hB_weak
        obtain ⟨r, -, hr⟩ :=
          (MackeySpace.withSeminorms
            (topDualPairing 𝕜 E).flip).isVonNBounded_iff_seminorm_bounded.mp hB_mackey ⟨K, hK⟩
        refine ⟨r, ?_⟩
        rintro _ ⟨x, hxB, rfl⟩
        exact (hr (toMackeySpace (topDualPairing 𝕜 E).flip x) (mem_image_of_mem _ hxB)).le
      exact p.continuous_of_isBornivorous hp_born
    exact continuous_id_iff_le.mp hcont
  exact le_antisymm hle hge

end MackeySpaces

end TopologyComparisonAndMackey
