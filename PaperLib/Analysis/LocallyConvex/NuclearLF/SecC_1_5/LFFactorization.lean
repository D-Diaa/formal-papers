/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.HomomorphismDuality
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_5.DirectSum
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_5.StrictInductive
public import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
public import PaperLib.Analysis.LocallyConvex.OpenMapping.NonmeagreRange

/-!
# LF-Space Structure, Grothendieck's Factorization Theorem, and LF Open Mapping

This module establishes the structural, factorization, closed-graph, and open-mapping theory of
LF-spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$:

1. **Scalar transfer and structural properties of LF-spaces**: every LF-space is locally convex,
   polynormable, barrelled, bornological, and webbed; every strict LF-space is complete; every
   Hausdorff quotient of an LF-space by a closed submodule is again an LF-space; and countable
   locally convex direct sums of Fréchet spaces are strict LF-spaces.
2. **Grothendieck's Factorization Theorem**: every linear map with closed graph (in particular,
   every continuous linear map into a Hausdorff space) from a Fréchet space into a space covered
   by countably many continuous linear images of Fréchet spaces factors into a single step, and
   factors continuously when the step maps are injective (in particular, for every LF-space
   presentation).
3. **Closed Graph and Open Mapping Theorems for LF-spaces**: every linear map with closed graph
   from an LF-space into a webbed locally convex space (in particular, another LF-space) is
   continuous; every continuous linear surjection from a webbed locally convex space (in
   particular, an LF-space) onto an LF-space is open; every continuous linear bijection between
   LF-spaces is a topological isomorphism; and comparable LF-space topologies coincide.

## Main declarations

- `IsLFSpace.isTopologicalAddGroup`, `IsLFSpace.locallyConvexSpace_real`,
  `IsLFSpace.locallyConvexSpace`, `IsLFSpace.continuousSMul`, `IsLFSpace.polynormableSpace`,
  `IsLFSpace.barrelledSpace_real`, `IsLFSpace.barrelledSpace`,
  `IsLFSpace.bornologicalSpace_real`, `IsLFSpace.bornologicalSpace`,
  `IsLFSpace.webbedSpace`, `IsLFSpace.webbedSpace_real`, `IsStrictLFSpace.completeSpace`
- `IsLFSpacePresentation.quotient`, `IsLFSpace.quotient`,
  `LocallyConvexDirectSum.isInductiveLimitTopology_quotient`,
  `LocallyConvexDirectSum.natStepEmb`, `LocallyConvexDirectSum.natStepIncl`,
  `LocallyConvexDirectSum.isStrictLFSpacePresentation_nat`,
  `LocallyConvexDirectSum.isStrictLFSpace_nat`
- `LinearMap.exists_range_subset_of_isClosed_graph_frechet_cover`,
  `LinearMap.exists_continuous_factor_of_isClosed_graph_frechet_cover`,
  `ContinuousLinearMap.exists_factor_of_frechet_cover`,
  `IsLFSpacePresentation.exists_factor_continuousLinearMap`,
  `IsLFSpacePresentation.exists_factor_presentation`
- `LinearMap.continuous_of_isClosed_graph_of_isLFSpace_webbed`,
  `LinearMap.continuous_of_isClosed_graph_of_isLFSpace`,
  `LinearMap.isOpenMap_of_isLFSpace_of_webbed`, `LinearMap.isOpenMap_of_isLFSpace`,
  `ContinuousLinearMap.isOpenMap_of_isLFSpace`,
  `ContinuousLinearMap.isHomeomorph_of_bijective_of_isLFSpace`,
  `ContinuousLinearEquiv.ofBijectiveLF`, `IsLFSpace.eq_of_le`,
  `ContinuousLinearMap.quotientKerEquivLF`
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise Uniformity

universe u v

/-! ### Scalar transfer helpers -/

section ScalarTransfer

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]

/-- Every webbed space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is webbed over
$\mathbb{R}$. -/
private lemma webbedSpace_to_real [h : WebbedSpace 𝕜 E] : WebbedSpace ℝ E := by
  obtain ⟨W⟩ := h.nonempty_completingWeb
  refine ⟨⟨{
    sets := W.sets
    absConvex := fun k t ↦ ⟨fun r hr _ ⟨x, hx, hx'⟩ ↦ by
      dsimp only at hx'
      rw [← hx', RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      exact (W.absConvex k t).1 (r : 𝕜) (by simpa [RCLike.norm_ofReal] using hr)
        (smul_mem_smul_set hx), (W.absConvex k t).2.lift ℝ⟩
    iUnion_zero := W.iUnion_zero
    iUnion_succ := W.iUnion_succ
    exists_pos_summable := fun s ↦ by
      obtain ⟨lam, hlam_pos, hlam_sum⟩ := W.exists_pos_summable s
      refine ⟨lam, hlam_pos, fun y α hy hα ↦ ?_⟩
      obtain ⟨v, hv⟩ := hlam_sum y (fun k ↦ (α k : 𝕜)) hy fun k ↦ by
        simpa [RCLike.norm_ofReal] using hα k
      refine ⟨v, hv.congr_fun fun k ↦ RCLike.real_smul_eq_coe_smul (K := 𝕜) (α k) (y k)⟩ }⟩⟩

/-- Every barrelled space over $\mathbb{R}$ equipped with a compatible
$\mathbb{K}$-module structure ($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$) is barrelled over
$\mathbb{K}$. -/
private lemma barrelledSpace_of_real [BarrelledSpace ℝ E] : BarrelledSpace 𝕜 E where
  continuous_of_lowerSemicontinuous p hp := by
    let pR : Seminorm ℝ E :=
      { toFun := p
        map_zero' := map_zero p
        add_le' := map_add_le_add p
        neg' := map_neg_eq_map p
        smul' := fun r x ↦ by
          rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul_eq_mul, RCLike.norm_ofReal,
            Real.norm_eq_abs] }
    exact Seminorm.continuous_of_lowerSemicontinuous pR hp

/-- Every bornological space over $\mathbb{R}$ equipped with continuous scalar multiplication by
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is bornological over $\mathbb{K}$. -/
private lemma bornologicalSpace_of_real [ContinuousSMul 𝕜 E] [BornologicalSpace ℝ E] :
    BornologicalSpace 𝕜 E where
  continuous_of_isBornivorous p hp := by
    let pR : Seminorm ℝ E :=
      { toFun := p
        map_zero' := map_zero p
        add_le' := map_add_le_add p
        neg' := map_neg_eq_map p
        smul' := fun r x ↦ by
          rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul_eq_mul, RCLike.norm_ofReal,
            Real.norm_eq_abs] }
    refine BornologicalSpace.continuous_of_isBornivorous pR fun B hB ↦ ?_
    exact hp B (Bornology.isVonNBounded_rclike_iff_real.mpr hB)

end ScalarTransfer

/-! ### Structural properties of LF-spaces and strict LF-spaces -/

section LFSpaceProperties

/-- Private type wrapper equipping a submodule `S : Submodule 𝕜 L` with an explicit uniformity `u`,
avoiding typeclass diamonds with the subtype topology of `L`. -/
@[ext] private structure LFStep {𝕜 L : Type*} [RCLike 𝕜] [AddCommGroup L] [Module 𝕜 L]
    (S : Submodule 𝕜 L) (u : UniformSpace S) where
  val : S

section LFStepInsts
variable {𝕜 L : Type*} [RCLike 𝕜] [AddCommGroup L] [Module 𝕜 L]
  (S : Submodule 𝕜 L) (u : UniformSpace S)

private instance : AddCommGroup (LFStep S u) :=
  Equiv.addCommGroup ⟨LFStep.val, LFStep.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance : Module 𝕜 (LFStep S u) where
  smul c x := ⟨c • x.val⟩
  one_smul x := LFStep.ext (one_smul 𝕜 x.val)
  mul_smul c₁ c₂ x := LFStep.ext (mul_smul c₁ c₂ x.val)
  smul_zero c := LFStep.ext (smul_zero c)
  smul_add c x y := LFStep.ext (smul_add c x.val y.val)
  add_smul c₁ c₂ x := LFStep.ext (add_smul c₁ c₂ x.val)
  zero_smul x := LFStep.ext (zero_smul 𝕜 x.val)

private instance [Module ℝ L] [IsScalarTower ℝ 𝕜 L] : Module ℝ (LFStep S u) where
  smul r x := ⟨r • x.val⟩
  one_smul x := LFStep.ext (one_smul ℝ x.val)
  mul_smul r₁ r₂ x := LFStep.ext (mul_smul r₁ r₂ x.val)
  smul_zero r := LFStep.ext (smul_zero r)
  smul_add r x y := LFStep.ext (smul_add r x.val y.val)
  add_smul r₁ r₂ x := LFStep.ext (add_smul r₁ r₂ x.val)
  zero_smul x := LFStep.ext (zero_smul ℝ x.val)

private instance [Module ℝ L] [IsScalarTower ℝ 𝕜 L] : IsScalarTower ℝ 𝕜 (LFStep S u) :=
  ⟨fun r c x ↦ LFStep.ext (smul_assoc r c x.val)⟩

private instance : UniformSpace (LFStep S u) := u.comap LFStep.val

private def lfStepEquiv : LFStep S u ≃ₗ[𝕜] S where
  toFun := LFStep.val
  invFun := LFStep.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma lfStep_isFrechetSpace (hFr : @IsFrechetSpace 𝕜 S _ _ _ u) :
    IsFrechetSpace 𝕜 (LFStep S u) := by
  let _ : UniformSpace S := u
  have hue : IsUniformEmbedding (lfStepEquiv S u).toLinearMap :=
    ⟨⟨rfl⟩, fun _ _ h ↦ LFStep.ext h⟩
  have := hFr.isUniformAddGroup
  have := hFr.firstCountableTopology
  have := hFr.t2Space
  have := hFr.completeSpace
  obtain ⟨p, -, hp⟩ := hFr.exists_monotone_nat
  exact ⟨(hue.isEmbedding.isInducing.withSeminorms hp).toPolynormableSpace,
    IsUniformAddGroup.comap (lfStepEquiv S u).toLinearMap.toAddMonoidHom,
    hue.isEmbedding.isInducing.firstCountableTopology, hue.isEmbedding.t2Space,
    (hue.isUniformInducing.completeSpace_congr fun y ↦ ⟨⟨y⟩, rfl⟩).mpr hFr.completeSpace⟩

end LFStepInsts

private lemma lfStep_finalTopology_eq {𝕜 : Type*} {L : Type u} [RCLike 𝕜]
    [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L]
    (S : ℕ → Submodule 𝕜 L) (u : ∀ k, UniformSpace (S k)) :
    @TauCeti.finalLocallyConvexTopology ℕ (fun k ↦ S k) L _ _
        (fun k ↦ (u k).toTopologicalSpace) _ _ (fun k ↦ (S k).subtype.restrictScalars ℝ) =
      TauCeti.finalLocallyConvexTopology
        (fun k ↦ ((S k).subtype.comp (lfStepEquiv (S k) (u k)).toLinearMap).restrictScalars ℝ) := by
  refine @TauCeti.FinalLocallyConvexTopology.eq_of_sum_factor ℕ (fun k ↦ S k) L _ _
    (fun k ↦ (u k).toTopologicalSpace) _ _ (fun k ↦ (S k).subtype.restrictScalars ℝ)
    ℕ (fun k ↦ LFStep (S k) (u k)) _ _ _ _ ?_ ?_
  · intro k
    refine ⟨{k}, fun j ↦ if hj : j = k then hj ▸
      (lfStepEquiv (S k) (u k)).symm.toLinearMap.restrictScalars ℝ else 0,
      fun j hj ↦ ?_, by ext x; simp [lfStepEquiv]⟩
    obtain rfl := Finset.mem_singleton.mp hj
    simp only [↓reduceDIte]
    change @Continuous (S j) (LFStep (S j) (u j)) (u j).toTopologicalSpace
      ((u j).comap LFStep.val).toTopologicalSpace LFStep.mk
    rw [UniformSpace.toTopologicalSpace_comap, continuous_induced_rng]
    exact @continuous_id (S j) (u j).toTopologicalSpace
  · intro k
    refine ⟨{k}, fun j ↦ if hj : j = k then hj ▸
      (lfStepEquiv (S k) (u k)).toLinearMap.restrictScalars ℝ else 0,
      fun j hj ↦ ?_, by ext x; simp [lfStepEquiv]⟩
    obtain rfl := Finset.mem_singleton.mp hj
    simp only [↓reduceDIte]
    exact (continuous_iff_le_induced (t₁ := ((u j).comap LFStep.val).toTopologicalSpace)
      (t₂ := (u j).toTopologicalSpace) (f := LFStep.val)).mpr
      (by rw [UniformSpace.toTopologicalSpace_comap])

section LFSpaceInsts

variable {𝕜 : Type*} {L : Type u} [RCLike 𝕜] [AddCommGroup L] [Module 𝕜 L] [Module ℝ L]
  [IsScalarTower ℝ 𝕜 L] [tL : TopologicalSpace L]

/-- Every LF-space is a topological additive group. -/
theorem IsLFSpace.isTopologicalAddGroup [h : IsLFSpace 𝕜 L] : IsTopologicalAddGroup L := by
  obtain ⟨S, -, u, -, -, -, htL⟩ := h.exists_presentation
  rw [htL]; infer_instance

/-- Every LF-space is locally convex over `ℝ`. -/
theorem IsLFSpace.locallyConvexSpace_real [h : IsLFSpace 𝕜 L] : LocallyConvexSpace ℝ L := by
  obtain ⟨S, -, u, -, -, -, htL⟩ := h.exists_presentation
  rw [htL]; infer_instance

/-- Every LF-space is locally convex over `𝕜`. -/
theorem IsLFSpace.locallyConvexSpace [h : IsLFSpace 𝕜 L] : LocallyConvexSpace 𝕜 L := by
  have _ : LocallyConvexSpace ℝ L := h.locallyConvexSpace_real
  exact LocallyConvexSpace.of_real

/-- Scalar multiplication by `𝕜` is jointly continuous on every LF-space. -/
theorem IsLFSpace.continuousSMul [h : IsLFSpace 𝕜 L] : ContinuousSMul 𝕜 L := by
  obtain ⟨S, -, u, -, hFr, -, htL⟩ := h.exists_presentation
  have hFr' : ∀ k, IsFrechetSpace 𝕜 (LFStep (S k) (u k)) :=
    fun k ↦ lfStep_isFrechetSpace _ _ (hFr k)
  have _ : ∀ k, ContinuousSMul 𝕜 (LFStep (S k) (u k)) := fun k ↦
    (PolynormableSpace.withSeminorms 𝕜 (LFStep (S k) (u k))).continuousSMul
  rw [htL, lfStep_finalTopology_eq S u]
  exact TauCeti.FinalLocallyConvexTopology.continuousSMul
    (fun k ↦ (S k).subtype.comp (lfStepEquiv (S k) (u k)).toLinearMap)

/-- Every LF-space is polynormable over `𝕜`. -/
theorem IsLFSpace.polynormableSpace [h : IsLFSpace 𝕜 L] : PolynormableSpace 𝕜 L := by
  obtain ⟨S, -, u, -, hFr, -, htL⟩ := h.exists_presentation
  have hFr' : ∀ k, IsFrechetSpace 𝕜 (LFStep (S k) (u k)) :=
    fun k ↦ lfStep_isFrechetSpace _ _ (hFr k)
  have _ : ∀ k, ContinuousSMul 𝕜 (LFStep (S k) (u k)) := fun k ↦
    (PolynormableSpace.withSeminorms 𝕜 (LFStep (S k) (u k))).continuousSMul
  rw [htL, lfStep_finalTopology_eq S u]
  exact TauCeti.FinalLocallyConvexTopology.polynormableSpace
    (fun k ↦ (S k).subtype.comp (lfStepEquiv (S k) (u k)).toLinearMap)

/-- Every LF-space is barrelled over `ℝ`. -/
theorem IsLFSpace.barrelledSpace_real [h : IsLFSpace 𝕜 L] : BarrelledSpace ℝ L := by
  obtain ⟨S, -, u, -, hFr, -, htL⟩ := h.exists_presentation
  have hFr' : ∀ k, IsFrechetSpace 𝕜 (LFStep (S k) (u k)) :=
    fun k ↦ lfStep_isFrechetSpace _ _ (hFr k)
  have _ : ∀ k, IsUniformAddGroup (LFStep (S k) (u k)) := fun k ↦ (hFr' k).isUniformAddGroup
  have _ : ∀ k, BaireSpace (LFStep (S k) (u k)) := fun k ↦ (hFr' k).baireSpace
  have _ : ∀ k, ContinuousSMul 𝕜 (LFStep (S k) (u k)) := fun k ↦
    (PolynormableSpace.withSeminorms 𝕜 (LFStep (S k) (u k))).continuousSMul
  have _ : ∀ k, ContinuousSMul ℝ (LFStep (S k) (u k)) := fun k ↦ IsScalarTower.continuousSMul 𝕜
  have _ : ∀ k, BarrelledSpace ℝ (LFStep (S k) (u k)) := fun k ↦ inferInstance
  rw [htL, lfStep_finalTopology_eq S u]
  exact TauCeti.FinalLocallyConvexTopology.barrelledSpace _

/-- Every LF-space is barrelled over `𝕜`. -/
theorem IsLFSpace.barrelledSpace [h : IsLFSpace 𝕜 L] : BarrelledSpace 𝕜 L := by
  have _ : BarrelledSpace ℝ L := h.barrelledSpace_real
  exact barrelledSpace_of_real

/-- Every LF-space is bornological over `ℝ`. -/
theorem IsLFSpace.bornologicalSpace_real [h : IsLFSpace 𝕜 L] : BornologicalSpace ℝ L := by
  obtain ⟨S, -, u, -, hFr, -, htL⟩ := h.exists_presentation
  have hFr' : ∀ k, IsFrechetSpace 𝕜 (LFStep (S k) (u k)) :=
    fun k ↦ lfStep_isFrechetSpace _ _ (hFr k)
  have _ : ∀ k, IsUniformAddGroup (LFStep (S k) (u k)) := fun k ↦ (hFr' k).isUniformAddGroup
  have _ : ∀ k, FirstCountableTopology (LFStep (S k) (u k)) :=
    fun k ↦ (hFr' k).firstCountableTopology
  have _ : ∀ k, ContinuousSMul 𝕜 (LFStep (S k) (u k)) := fun k ↦
    (PolynormableSpace.withSeminorms 𝕜 (LFStep (S k) (u k))).continuousSMul
  have _ : ∀ k, ContinuousSMul ℝ (LFStep (S k) (u k)) := fun k ↦ IsScalarTower.continuousSMul 𝕜
  have _ : ∀ k, BornologicalSpace ℝ (LFStep (S k) (u k)) := fun k ↦ inferInstance
  rw [htL, lfStep_finalTopology_eq S u]
  exact TauCeti.FinalLocallyConvexTopology.bornologicalSpace _

/-- Every LF-space is bornological over `𝕜`. -/
theorem IsLFSpace.bornologicalSpace [h : IsLFSpace 𝕜 L] : BornologicalSpace 𝕜 L := by
  have _ : ContinuousSMul 𝕜 L := h.continuousSMul
  have _ : BornologicalSpace ℝ L := h.bornologicalSpace_real
  exact bornologicalSpace_of_real

/-- Every LF-space is webbed over `𝕜`. -/
theorem IsLFSpace.webbedSpace [h : IsLFSpace 𝕜 L] : WebbedSpace 𝕜 L := by
  obtain ⟨S, hS, u, hsup, hFr, -, htL⟩ := h.exists_presentation
  have hFr' : ∀ k, IsFrechetSpace 𝕜 (LFStep (S k) (u k)) :=
    fun k ↦ lfStep_isFrechetSpace _ _ (hFr k)
  have _ : ∀ k, WebbedSpace 𝕜 (LFStep (S k) (u k)) := fun k ↦ (hFr' k).webbedSpace
  let g : ∀ k, LFStep (S k) (u k) →ₗ[𝕜] L :=
    fun k ↦ (S k).subtype.comp (lfStepEquiv (S k) (u k)).toLinearMap
  have htL' : tL = TauCeti.finalLocallyConvexTopology (fun k ↦ (g k).restrictScalars ℝ) :=
    htL.trans (lfStep_finalTopology_eq S u)
  let ι : ∀ k, LFStep (S k) (u k) →L[𝕜] L := fun k ↦
    ⟨g k, htL'.symm ▸ TauCeti.FinalLocallyConvexTopology.continuous
      (fun j ↦ (g j).restrictScalars ℝ) k⟩
  refine WebbedSpace.of_iUnion_range_eq_univ ι ?_
  ext x
  simp only [mem_iUnion, mem_range, mem_univ, iff_true]
  obtain ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed S hS.directed_le).mp
    (show x ∈ ⨆ k, S k by rw [hsup]; trivial)
  exact ⟨k, ⟨⟨x, hk⟩⟩, rfl⟩

/-- Every LF-space is webbed over `ℝ`. -/
theorem IsLFSpace.webbedSpace_real [h : IsLFSpace 𝕜 L] : WebbedSpace ℝ L :=
  have _ : WebbedSpace 𝕜 L := h.webbedSpace
  webbedSpace_to_real (𝕜 := 𝕜)

/-- Every strict LF-space is complete in its canonical topological-group uniformity. -/
theorem IsStrictLFSpace.completeSpace [h : IsStrictLFSpace 𝕜 L] :
    @CompleteSpace L (@IsTopologicalAddGroup.rightUniformSpace L _ _
      h.toIsLFSpace.isTopologicalAddGroup) := by
  obtain ⟨S, hS, u, hsup, hFr, hemb, htL⟩ := h.exists_presentation
  let E : ℕ → Type u := fun k ↦ LFStep (S k) (u k)
  have hFrE : ∀ k, IsFrechetSpace 𝕜 (E k) := fun k ↦ lfStep_isFrechetSpace _ _ (hFr k)
  have _ : ∀ k, IsUniformAddGroup (E k) := fun k ↦ (hFrE k).isUniformAddGroup
  have _ : ∀ k, T2Space (E k) := fun k ↦ (hFrE k).t2Space
  have _ : ∀ k, CompleteSpace (E k) := fun k ↦ (hFrE k).completeSpace
  have _ : ∀ k, ContinuousSMul 𝕜 (E k) := fun k ↦
    (PolynormableSpace.withSeminorms 𝕜 (E k)).continuousSMul
  have _ : ∀ k, LocallyConvexSpace ℝ (E k) := fun k ↦ (hFrE k).locallyConvexSpace
  have hval_emb : ∀ k, @Topology.IsEmbedding (E k) (S k) _ (u k).toTopologicalSpace
      LFStep.val := fun k ↦
    @Topology.IsEmbedding.mk _ _ _ (u k).toTopologicalSpace _
      (@Topology.IsInducing.mk _ _ _ (u k).toTopologicalSpace _
        UniformSpace.toTopologicalSpace_comap) (fun _ _ hxy ↦ LFStep.ext hxy)
  let f : ∀ k, E k →L[𝕜] E (k + 1) := fun k ↦
    { toFun := fun x ↦ ⟨Submodule.inclusion (hS (Nat.le_succ k)) x.val⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := by
        change @Continuous (E k) (E (k + 1)) ((u k).comap LFStep.val).toTopologicalSpace
          ((u (k + 1)).comap LFStep.val).toTopologicalSpace _
        rw [UniformSpace.toTopologicalSpace_comap, continuous_induced_rng]
        exact @Continuous.comp _ _ _ _ (u k).toTopologicalSpace (u (k + 1)).toTopologicalSpace
          LFStep.val _ (@Topology.IsEmbedding.continuous _ _ _ (u k).toTopologicalSpace
            (u (k + 1)).toTopologicalSpace (hemb k))
          (@Topology.IsEmbedding.continuous _ _ _ _ (u k).toTopologicalSpace (hval_emb k)) }
  let g : ∀ k, E k →ₗ[𝕜] L := fun k ↦ (S k).subtype.comp (lfStepEquiv (S k) (u k)).toLinearMap
  have htL' : tL = TauCeti.finalLocallyConvexTopology (fun k ↦ (g k).restrictScalars ℝ) :=
    htL.trans (lfStep_finalTopology_eq S u)
  let ι : ∀ k, E k →L[𝕜] L := fun k ↦
    ⟨g k, htL'.symm ▸ TauCeti.FinalLocallyConvexTopology.continuous
      (fun j ↦ (g j).restrictScalars ℝ) k⟩
  have hstrict : IsStrictInductiveLimit 𝕜 f ι := by
    refine ⟨⟨fun k ↦ by ext x; rfl, fun k _ _ hxy ↦ LFStep.ext (Subtype.val_injective hxy),
      ?_, htL'⟩, fun k ↦ ?_⟩
    · ext x
      simp only [mem_iUnion, mem_range, mem_univ, iff_true]
      obtain ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed S hS.directed_le).mp
        (show x ∈ ⨆ k, S k by rw [hsup]; trivial)
      exact ⟨k, ⟨⟨x, hk⟩⟩, rfl⟩
    · exact (@Topology.IsEmbedding.of_comp_iff (E k) (E (k + 1)) (S (k + 1)) (f k) LFStep.val
        _ _ (u (k + 1)).toTopologicalSpace (hval_emb (k + 1))).mp
        (@Topology.IsEmbedding.comp (E k) (S k) (S (k + 1)) LFStep.val _ _
          (u k).toTopologicalSpace (u (k + 1)).toTopologicalSpace (hemb k) (hval_emb k))
  exact hstrict.completeSpace

end LFSpaceInsts

end LFSpaceProperties

/-! ### Quotients of LF-spaces and countable direct sums of Fréchet spaces -/

section QuotientAndDirectSumLF

section LFQuotient

variable {𝕜 : Type*} {E : ℕ → Type*} {L : Type*} [RCLike 𝕜]
  [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
  [∀ k, IsScalarTower ℝ 𝕜 (E k)] [∀ k, UniformSpace (E k)]
  [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [TopologicalSpace L]

/-- **Quotient of an LF-space presentation**: given an LF-space presentation `(f, ι)` of `L` and a
closed submodule `M ≤ L`, the step quotients `E k ⧸ M.comap (ι k)` (equipped with their canonical
right uniformities) form an LF-space presentation of the quotient `L ⧸ M`. -/
theorem IsLFSpacePresentation.quotient {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    (h : IsLFSpacePresentation 𝕜 f ι) (M : Submodule 𝕜 L) (hM : IsClosed (M : Set L)) :
    let _ : ∀ k, IsUniformAddGroup (E k) := fun k ↦ (h.1 k).isUniformAddGroup
    let Q : ℕ → Type _ := fun k ↦ E k ⧸ M.comap (ι k).toLinearMap
    let _ : ∀ k, UniformSpace (Q k) := fun k ↦ IsTopologicalAddGroup.rightUniformSpace (Q k)
    let fQ : ∀ k, Q k →L[𝕜] Q (k + 1) := fun k ↦
      ⟨Submodule.mapQ (M.comap (ι k).toLinearMap) (M.comap (ι (k + 1)).toLinearMap)
          (f k).toLinearMap fun x hx ↦ by
            have htr := DFunLike.congr_fun (h.2.2.comp_transition k) x
            simp only [ContinuousLinearMap.comp_apply] at htr
            change ι (k + 1) (f k x) ∈ M
            rwa [htr],
        (M.comap (ι k).toLinearMap).isQuotientMap_mkQ.continuous_iff.mpr
          ((M.comap (ι (k + 1)).toLinearMap).continuous_mkQ.comp (f k).continuous)⟩
    let ιQ : ∀ k, Q k →L[𝕜] L ⧸ M := fun k ↦
      ⟨(M.comap (ι k).toLinearMap).liftQ (M.mkQ.comp (ι k).toLinearMap) fun x hx ↦ by
          simpa [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hx,
        (M.comap (ι k).toLinearMap).isQuotientMap_mkQ.continuous_iff.mpr
          (M.continuous_mkQ.comp (ι k).continuous)⟩
    @IsLFSpacePresentation 𝕜 Q (L ⧸ M) _ _ _ _ _
      (fun k ↦ IsTopologicalAddGroup.rightUniformSpace (Q k)) _ _ _ _ _ fQ ιQ := by
  have _ : ∀ k, IsUniformAddGroup (E k) := fun k ↦ (h.1 k).isUniformAddGroup
  have _ : IsTopologicalAddGroup L := h.2.2.isInductiveLimitTopology.isTopologicalAddGroup
  have _ : T3Space (L ⧸ M) := Submodule.t3_quotient_of_isClosed M
  dsimp only
  refine ⟨fun k ↦ (h.1 k).quotient (M.comap (ι k).toLinearMap) (hM.preimage (ι k).continuous),
    inferInstance, fun k ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
  · ext q
    obtain ⟨x, rfl⟩ := (M.comap (ι k).toLinearMap).mkQ_surjective q
    have htr := DFunLike.congr_fun (h.2.2.comp_transition k) x
    simp only [ContinuousLinearMap.comp_apply] at htr
    change M.mkQ (ι (k + 1) (f k x)) = M.mkQ (ι k x)
    rw [htr]
  · intro q₁ q₂ hq
    obtain ⟨x₁, rfl⟩ := (M.comap (ι k).toLinearMap).mkQ_surjective q₁
    obtain ⟨x₂, rfl⟩ := (M.comap (ι k).toLinearMap).mkQ_surjective q₂
    change M.mkQ (ι k x₁) = M.mkQ (ι k x₂) at hq
    rw [← sub_eq_zero, ← map_sub] at hq ⊢
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq ⊢
    rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, map_sub]
    exact hq
  · ext q
    simp only [mem_iUnion, mem_range, mem_univ, iff_true]
    obtain ⟨x, rfl⟩ := M.mkQ_surjective q
    obtain ⟨k, y, rfl⟩ := h.2.2.exists_eq_apply x
    exact ⟨k, (M.comap (ι k).toLinearMap).mkQ y, rfl⟩
  · rw [isInductiveLimitTopology_iff]
    have ht : (inferInstance : TopologicalSpace L) =
        TauCeti.finalLocallyConvexTopology (fun k ↦ (ι k).toLinearMap.restrictScalars ℝ) :=
      h.2.2.isInductiveLimitTopology
    have hq := TauCeti.FinalLocallyConvexTopology.quotient_eq_inductive_quotients
      (fun k ↦ (ι k).toLinearMap) M
    convert hq using 1
    exact congrArg (fun t ↦ @QuotientModule.Quotient.topologicalSpace 𝕜 L _ _ _ t M) ht

end LFQuotient

section LFQuotientSpace

/-- **Quotient permanence of LF-spaces**: the quotient `L ⧸ M` of an LF-space `L` over
`[RCLike 𝕜]` by a closed submodule `M` is again an LF-space. -/
theorem IsLFSpace.quotient {𝕜 : Type*} {L : Type u} [RCLike 𝕜] [AddCommGroup L] [Module 𝕜 L]
    [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [tL : TopologicalSpace L] [h : IsLFSpace 𝕜 L]
    (M : Submodule 𝕜 L) (hM : IsClosed (M : Set L)) : IsLFSpace 𝕜 (L ⧸ M) := by
  have _ : IsTopologicalAddGroup L := h.isTopologicalAddGroup
  have _ : T3Space (L ⧸ M) := Submodule.t3_quotient_of_isClosed M
  obtain ⟨S, hS, u, hsup, hFr, hcont, htL⟩ := h.exists_presentation
  let E : ℕ → Type u := fun k ↦ LFStep (S k) (u k)
  have hFrE : ∀ k, IsFrechetSpace 𝕜 (E k) := fun k ↦ lfStep_isFrechetSpace _ _ (hFr k)
  have _ : ∀ k, IsUniformAddGroup (E k) := fun k ↦ (hFrE k).isUniformAddGroup
  have hval_emb : ∀ k, @Topology.IsEmbedding (E k) (S k) _ (u k).toTopologicalSpace LFStep.val :=
    fun k ↦ @Topology.IsEmbedding.mk _ _ _ (u k).toTopologicalSpace _
      (@Topology.IsInducing.mk _ _ _ (u k).toTopologicalSpace _
        UniformSpace.toTopologicalSpace_comap) (fun _ _ hxy ↦ LFStep.ext hxy)
  let f : ∀ k, E k →L[𝕜] E (k + 1) := fun k ↦
    { toFun := fun x ↦ ⟨Submodule.inclusion (hS (Nat.le_succ k)) x.val⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      cont := by
        change @Continuous (E k) (E (k + 1)) ((u k).comap LFStep.val).toTopologicalSpace
          ((u (k + 1)).comap LFStep.val).toTopologicalSpace _
        rw [UniformSpace.toTopologicalSpace_comap, continuous_induced_rng]
        exact @Continuous.comp _ _ _ _ (u k).toTopologicalSpace (u (k + 1)).toTopologicalSpace
          LFStep.val _ (hcont k)
          (@Topology.IsEmbedding.continuous _ _ _ _ (u k).toTopologicalSpace (hval_emb k)) }
  let g : ∀ k, E k →ₗ[𝕜] L := fun k ↦ (S k).subtype.comp (lfStepEquiv (S k) (u k)).toLinearMap
  have htL' : tL = TauCeti.finalLocallyConvexTopology (fun k ↦ (g k).restrictScalars ℝ) :=
    htL.trans (lfStep_finalTopology_eq S u)
  let ι : ∀ k, E k →L[𝕜] L := fun k ↦
    ⟨g k, htL'.symm ▸ TauCeti.FinalLocallyConvexTopology.continuous
      (fun j ↦ (g j).restrictScalars ℝ) k⟩
  have hpres : IsLFSpacePresentation 𝕜 f ι := by
    refine ⟨hFrE, h.t2Space, fun k ↦ by ext x; rfl,
      fun k _ _ hxy ↦ LFStep.ext (Subtype.val_injective hxy), ?_, htL'⟩
    ext x
    simp only [mem_iUnion, mem_range, mem_univ, iff_true]
    obtain ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed S hS.directed_le).mp
      (show x ∈ ⨆ k, S k by rw [hsup]; trivial)
    exact ⟨k, ⟨⟨x, hk⟩⟩, rfl⟩
  let Q : ℕ → Type u := fun k ↦ E k ⧸ M.comap (ι k).toLinearMap
  let _ : ∀ k, UniformSpace (Q k) := fun k ↦ IsTopologicalAddGroup.rightUniformSpace (Q k)
  have hQ := hpres.quotient M hM
  have _ : ∀ k, IsFrechetSpace 𝕜 (Q k) := hQ.1
  exact IsLFSpace.of_presentation hQ

end LFQuotientSpace

section DirectSumQuotientAndLF

/-- **Inductive-limit topology via quotient of a locally convex direct sum**: the quotient topology
on `LocallyConvexDirectSum 𝕜 E ⧸ N` coincides with the inductive limit topology generated by the
composed maps `N.mkQ ∘ lof 𝕜 E i`. -/
theorem LocallyConvexDirectSum.isInductiveLimitTopology_quotient {𝕜 ι : Type*} [DecidableEq ι]
    [RCLike 𝕜] {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)]
    [∀ i, Module ℝ (E i)] [∀ i, IsScalarTower ℝ 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
    (N : Submodule 𝕜 (LocallyConvexDirectSum 𝕜 E)) :
    IsInductiveLimitTopology 𝕜
      (fun i ↦ N.mkQ.comp (LocallyConvexDirectSum.lof 𝕜 E i).toLinearMap) :=
  TauCeti.FinalLocallyConvexTopology.quotient_eq (LocallyConvexDirectSum.lofLinearMap 𝕜 E) N

/-- Canonical zero-extension embedding from the `k`-th finite partial product
`∀ j : Fin (k + 1), E j.1` into the `(k + 1)`-st partial product. -/
def LocallyConvexDirectSum.natStepEmb (𝕜 : Type*) (E : ℕ → Type u) [RCLike 𝕜]
    [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, TopologicalSpace (E k)] (k : ℕ) :
    (∀ j : Fin (k + 1), E j.1) →L[𝕜] (∀ j : Fin (k + 2), E j.1) where
  toFun x j := if hj : j.1 < k + 1 then x ⟨j.1, hj⟩ else 0
  map_add' x y := by
    ext j
    change (if hj : j.1 < k + 1 then (x + y) ⟨j.1, hj⟩ else (0 : E j.1)) =
      (if hj : j.1 < k + 1 then x ⟨j.1, hj⟩ else (0 : E j.1)) +
        (if hj : j.1 < k + 1 then y ⟨j.1, hj⟩ else (0 : E j.1))
    by_cases hj : j.1 < k + 1
    · rw [dite_eq_left hj, dite_eq_left hj, dite_eq_left hj]; rfl
    · rw [dite_eq_right hj, dite_eq_right hj, dite_eq_right hj, add_zero]
  map_smul' c x := by
    ext j
    change (if hj : j.1 < k + 1 then (c • x) ⟨j.1, hj⟩ else (0 : E j.1)) =
      c • (if hj : j.1 < k + 1 then x ⟨j.1, hj⟩ else (0 : E j.1))
    by_cases hj : j.1 < k + 1
    · rw [dite_eq_left hj, dite_eq_left hj]; rfl
    · rw [dite_eq_right hj, dite_eq_right hj, smul_zero]
  cont := continuous_pi fun j ↦ by
    by_cases hj : j.1 < k + 1
    · simp only [hj, ↓reduceDIte]; exact continuous_apply (⟨j.1, hj⟩ : Fin (k + 1))
    · simp only [hj, ↓reduceDIte]; exact continuous_const

/-- Canonical inclusion of the `k`-th finite partial product `∀ j : Fin (k + 1), E j.1` into
`LocallyConvexDirectSum 𝕜 E`. -/
noncomputable def LocallyConvexDirectSum.natStepIncl (𝕜 : Type*) (E : ℕ → Type u) [RCLike 𝕜]
    [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
    [∀ k, IsScalarTower ℝ 𝕜 (E k)] [∀ k, TopologicalSpace (E k)] (k : ℕ) :
    (∀ j : Fin (k + 1), E j.1) →L[𝕜] LocallyConvexDirectSum 𝕜 E :=
  ∑ j : Fin (k + 1), (LocallyConvexDirectSum.lof 𝕜 E j.1).comp
    (ContinuousLinearMap.proj (R := 𝕜) (φ := fun i : Fin (k + 1) ↦ E i.1) j)

/-- **Canonical strict LF-space presentation of a countable locally convex direct sum**:
`LocallyConvexDirectSum 𝕜 E` of Fréchet spaces `E k` is strictly presented by its finite partial
products `∀ j : Fin (k + 1), E j.1` via `natStepEmb` and `natStepIncl`. -/
theorem LocallyConvexDirectSum.isStrictLFSpacePresentation_nat {𝕜 : Type*} {E : ℕ → Type u}
    [RCLike 𝕜] [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
    [∀ k, IsScalarTower ℝ 𝕜 (E k)] [∀ k, UniformSpace (E k)] [hFr : ∀ k, IsFrechetSpace 𝕜 (E k)] :
    IsStrictLFSpacePresentation 𝕜 (LocallyConvexDirectSum.natStepEmb 𝕜 E)
      (LocallyConvexDirectSum.natStepIncl 𝕜 E) := by
  have _ : ∀ k, IsUniformAddGroup (E k) := fun k ↦ (hFr k).isUniformAddGroup
  have _ : ∀ k, T2Space (E k) := fun k ↦ (hFr k).t2Space
  have _ : ∀ k, ContinuousSMul 𝕜 (E k) := fun k ↦
    (PolynormableSpace.withSeminorms 𝕜 (E k)).continuousSMul
  have _ : ∀ k, LocallyConvexSpace ℝ (E k) := fun k ↦ (hFr k).locallyConvexSpace
  have _ : T2Space (LocallyConvexDirectSum 𝕜 E) := LocallyConvexDirectSum.t2Space 𝕜 E
  let P : ℕ → Type u := fun k ↦ ∀ j : Fin (k + 1), E j.1
  have hFrP : ∀ k, IsFrechetSpace 𝕜 (P k) := fun k ↦ IsFrechetSpace.pi
  let stepEmb := LocallyConvexDirectSum.natStepEmb 𝕜 E
  let stepRet : ∀ k, P (k + 1) →L[𝕜] P k := fun k ↦
    { toFun := fun y j ↦ y j.castSucc
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_pi fun j ↦ continuous_apply j.castSucc }
  have hstep_emb : ∀ k, Topology.IsEmbedding (stepEmb k) := fun k ↦
    Function.LeftInverse.isEmbedding
      (show Function.LeftInverse (stepRet k) (stepEmb k) from fun x ↦ by
        ext j
        change (if hj : j.1 < k + 1 then x ⟨j.1, hj⟩ else (0 : E j.1)) = x j
        rw [dite_eq_left j.2])
      (stepRet k).continuous (stepEmb k).continuous
  let ι := LocallyConvexDirectSum.natStepIncl 𝕜 E
  have hι_coord : ∀ k (x : P k) (n : ℕ),
      (ι k x).toDirectSum n = if hn : n < k + 1 then x ⟨n, hn⟩ else 0 := by
    intro k x n
    have hval : ι k x = ∑ j : Fin (k + 1), LocallyConvexDirectSum.lof 𝕜 E j.1 (x j) := by
      simp only [ι, LocallyConvexDirectSum.natStepIncl, sum_apply, ContinuousLinearMap.comp_apply]
      rfl
    change LocallyConvexDirectSum.component 𝕜 E n (ι k x) = _
    rw [hval, map_sum]
    by_cases hn : n < k + 1
    · rw [dite_eq_left hn, Finset.sum_eq_single (⟨n, hn⟩ : Fin (k + 1))]
      · exact LocallyConvexDirectSum.component_lof_self 𝕜 E n (x ⟨n, hn⟩)
      · intro j _ hj
        exact LocallyConvexDirectSum.component_lof_of_ne 𝕜 E
          (fun h ↦ hj (Fin.ext h.symm)) (x j)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hn]
      exact Finset.sum_eq_zero fun j _ ↦
        LocallyConvexDirectSum.component_lof_of_ne 𝕜 E (fun h : n = j.1 ↦ hn (h ▸ j.2)) (x j)
  have hcompat : ∀ k, (ι (k + 1)).comp (stepEmb k) = ι k := fun k ↦ by
    ext x n
    change (ι (k + 1) (stepEmb k x)).toDirectSum n = (ι k x).toDirectSum n
    rw [hι_coord (k + 1), hι_coord k]
    by_cases hn : n < k + 1
    · rw [dite_eq_left (Nat.lt_succ_of_lt hn), dite_eq_left hn]
      change (if h : n < k + 1 then x ⟨n, h⟩ else (0 : E n)) = x ⟨n, hn⟩
      rw [dite_eq_left hn]
    · by_cases hn' : n < k + 2
      · rw [dite_eq_left hn', dite_eq_right hn]
        change (if h : n < k + 1 then x ⟨n, h⟩ else (0 : E n)) = (0 : E n)
        rw [dite_eq_right hn]
      · rw [dite_eq_right hn', dite_eq_right hn]
  have hinj : ∀ k, Injective (ι k) := fun k x y hxy ↦ by
    ext j
    have h1 := congr_arg (fun z : LocallyConvexDirectSum 𝕜 E ↦ z.toDirectSum j.1) hxy
    rw [hι_coord k x j.1, hι_coord k y j.1, dite_eq_left j.2, dite_eq_left j.2] at h1
    exact h1
  have hcov : (⋃ k, Set.range (ι k)) = univ := by
    classical
    ext z
    simp only [mem_iUnion, mem_range, mem_univ, iff_true]
    let k : ℕ := z.toDirectSum.support.sup id
    refine ⟨k, fun j ↦ z.toDirectSum j.1, LocallyConvexDirectSum.toDirectSum_injective ?_⟩
    ext n
    rw [hι_coord k]
    by_cases hn : n < k + 1
    · rw [dite_eq_left hn]
    · rw [dite_eq_right hn]
      symm
      by_contra hne
      have hle : n ≤ k := Finset.le_sup (f := id) ((DFinsupp.mem_support_toFun _ n).mpr hne)
      omega
  have htop : IsInductiveLimitTopology 𝕜 (fun k ↦ (ι k).toLinearMap) := by
    refine TauCeti.FinalLocallyConvexTopology.eq_of_sum_factor
      (fun i ↦ (LocallyConvexDirectSum.lofLinearMap 𝕜 E i).restrictScalars ℝ)
      (fun k ↦ (ι k).toLinearMap.restrictScalars ℝ) ?_ ?_
    · intro n
      refine ⟨{n}, fun k ↦ if hk : k = n then hk ▸
          LinearMap.single (R := ℝ) (φ := fun j : Fin (n + 1) ↦ E j.1)
            (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) else 0, fun k hk ↦ ?_, ?_⟩
      · obtain rfl := Finset.mem_singleton.mp hk
        simp only [↓reduceDIte]
        exact continuous_pi fun j ↦ by
          by_cases hj : j = ⟨k, Nat.lt_succ_self k⟩
          · subst hj
            exact (continuous_id : Continuous (id : E k → E k)).congr fun v ↦
              (Pi.single_eq_same (M := fun i : Fin (k + 1) ↦ E i.1)
                (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) v).symm
          · exact (continuous_const : Continuous (fun _ : E k ↦ (0 : E j.1))).congr fun v ↦
              (Pi.single_eq_of_ne (M := fun i : Fin (k + 1) ↦ E i.1) hj v).symm
      · ext v m
        simp only [Finset.sum_singleton, ↓reduceDIte, LinearMap.comp_apply,
          LinearMap.coe_restrictScalars, ContinuousLinearMap.coe_coe]
        change (ι n (Pi.single (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) v)).toDirectSum m =
          (LocallyConvexDirectSum.lofLinearMap 𝕜 E n v).toDirectSum m
        rw [hι_coord n]
        by_cases hmn : m = n
        · subst hmn
          rw [LocallyConvexDirectSum.toDirectSum_lofLinearMap_apply_self,
            dite_eq_left (Nat.lt_succ_self m), Pi.single_eq_same]
        · rw [LocallyConvexDirectSum.toDirectSum_lofLinearMap_apply_ne 𝕜 E hmn]
          split_ifs with hm
          · exact Pi.single_eq_of_ne (M := fun i : Fin (n + 1) ↦ E i.1)
              (show (⟨m, hm⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ from
                fun h ↦ hmn (congr_arg Fin.val h)) v
          · rfl
    · intro k
      refine ⟨Finset.range (k + 1), fun j ↦ if hj : j < k + 1 then
          LinearMap.proj (R := ℝ) (φ := fun i : Fin (k + 1) ↦ E i.1) ⟨j, hj⟩ else 0,
        fun j hj ↦ ?_, ?_⟩
      · have hj' : j < k + 1 := Finset.mem_range.mp hj
        simp only [hj', ↓reduceDIte]
        exact continuous_apply (⟨j, hj'⟩ : Fin (k + 1))
      · refine LinearMap.ext fun x ↦ LocallyConvexDirectSum.toDirectSum_injective
          (DFinsupp.ext fun m ↦ ?_)
        simp only [LinearMap.sum_apply, LinearMap.comp_apply]
        change LocallyConvexDirectSum.component 𝕜 E m
          (∑ j ∈ Finset.range (k + 1), LocallyConvexDirectSum.lof 𝕜 E j
            ((if hj : j < k + 1 then
              LinearMap.proj (R := ℝ) (φ := fun i : Fin (k + 1) ↦ E i.1) ⟨j, hj⟩
              else (0 : P k →ₗ[ℝ] E j)) x)) =
          (ι k x).toDirectSum m
        rw [map_sum, hι_coord k]
        by_cases hm : m < k + 1
        · rw [dite_eq_left hm, Finset.sum_eq_single m]
          · rw [LocallyConvexDirectSum.component_lof_self, dite_eq_left hm]; rfl
          · intro j _ hjm
            exact LocallyConvexDirectSum.component_lof_of_ne 𝕜 E hjm.symm _
          · intro h; exact absurd (Finset.mem_range.mpr hm) h
        · rw [dite_eq_right hm]
          exact Finset.sum_eq_zero fun j hj ↦
            LocallyConvexDirectSum.component_lof_of_ne 𝕜 E
              (fun h : m = j ↦ hm (h ▸ Finset.mem_range.mp hj)) _
  exact ⟨hFrP, inferInstance, ⟨⟨hcompat, hinj, hcov, htop⟩, hstep_emb⟩⟩

/-- **Countable locally convex direct sums of Fréchet spaces are strict LF-spaces**:
`LocallyConvexDirectSum 𝕜 E` admits a strict LF-space presentation by finite partial products
`Π j : Fin (k + 1), E j`. -/
theorem LocallyConvexDirectSum.isStrictLFSpace_nat {𝕜 : Type*} {E : ℕ → Type u} [RCLike 𝕜]
    [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
    [∀ k, IsScalarTower ℝ 𝕜 (E k)] [∀ k, UniformSpace (E k)] [hFr : ∀ k, IsFrechetSpace 𝕜 (E k)] :
    IsStrictLFSpace 𝕜 (LocallyConvexDirectSum 𝕜 E) := by
  have hpres := LocallyConvexDirectSum.isStrictLFSpacePresentation_nat (𝕜 := 𝕜) (E := E)
  have _ : ∀ k, IsFrechetSpace 𝕜 (∀ j : Fin (k + 1), E j.1) := hpres.1
  have _ : T2Space (LocallyConvexDirectSum 𝕜 E) := hpres.2.1
  exact IsStrictLFSpace.of_presentation hpres

end DirectSumQuotientAndLF

end QuotientAndDirectSumLF

/-! ### Grothendieck's Factorization Theorem -/

section GrothendieckFactorization

section GeneralFactorization

variable {𝕜 F E : Type*} {G : ℕ → Type*} [RCLike 𝕜]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [hF : IsFrechetSpace 𝕜 F]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [∀ m, AddCommGroup (G m)] [∀ m, Module 𝕜 (G m)] [∀ m, UniformSpace (G m)]
  [hG : ∀ m, IsFrechetSpace 𝕜 (G m)]

/-- **Grothendieck's Factorization Theorem (covering form)**: if `u : F →ₗ[𝕜] E` has closed graph
from a Fréchet space `F` into a topological module `E` covered by countably many continuous linear
images `g m : G m →L[𝕜] E` of Fréchet spaces `G m`, then `Set.range u ⊆ Set.range (g m)` for some
`m : ℕ`. -/
theorem LinearMap.exists_range_subset_of_isClosed_graph_frechet_cover
    (g : ∀ m : ℕ, G m →L[𝕜] E) (hcov : (⋃ m : ℕ, Set.range (g m)) = univ)
    (u : F →ₗ[𝕜] E) (hu_closed : IsClosed (u.graph : Set (F × E))) :
    ∃ m : ℕ, Set.range u ⊆ Set.range (g m) := by
  have _ := hF.isUniformAddGroup
  have _ := hF.firstCountableTopology
  have _ := hF.t2Space
  have _ := hF.completeSpace
  have _ : BaireSpace F := hF.baireSpace
  have _ : ContinuousSMul 𝕜 F := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
  let S : ∀ m : ℕ, Submodule 𝕜 (F × G m) := fun m ↦
    { carrier := { p | u p.1 = g m p.2 }
      add_mem' := fun {p q} hp hq ↦ by
        change u (p.1 + q.1) = g m (p.2 + q.2)
        rw [map_add, map_add, hp, hq]
      zero_mem' := by simp
      smul_mem' := fun c {p} hp ↦ by
        change u (c • p.1) = g m (c • p.2)
        rw [map_smul, map_smul, hp] }
  have hS_closed : ∀ m : ℕ, IsClosed (S m : Set (F × G m)) := fun m ↦ by
    have hpre : (S m : Set (F × G m)) =
        (fun p : F × G m ↦ (p.1, g m p.2)) ⁻¹' (u.graph : Set (F × E)) := by
      ext ⟨x, y⟩
      simp [S, LinearMap.mem_graph_iff, eq_comm]
    rw [hpre]
    exact hu_closed.preimage (continuous_fst.prodMk ((g m).continuous.comp continuous_snd))
  have hS_frechet : ∀ m : ℕ, IsFrechetSpace 𝕜 (S m) := fun m ↦
    (IsFrechetSpace.prod (E := F) (F := G m)).submodule_of_isClosed (hS_closed m)
  let π : ∀ m : ℕ, S m →L[𝕜] F := fun m ↦
    (ContinuousLinearMap.fst 𝕜 F (G m)).comp (S m).subtypeL
  have hπ_cov : (⋃ m : ℕ, Set.range (π m)) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨m, y, hy⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ (u x))
    exact ⟨m, ⟨(x, y), hy.symm⟩, rfl⟩
  have hex_nm : ∃ m : ℕ, ¬ IsMeagre (Set.range (π m)) := by
    by_contra! hall
    have hmeagre : IsMeagre (univ : Set F) := hπ_cov ▸ isMeagre_iUnion hall
    exact not_isMeagre_of_isOpen isOpen_univ (⟨0, trivial⟩ : (univ : Set F).Nonempty) hmeagre
  obtain ⟨m, hm_nm⟩ := hex_nm
  have _ : IsFrechetSpace 𝕜 (S m) := hS_frechet m
  have hsurj : Surjective (π m) := (π m).surjective_of_not_isMeagre_range_frechet hm_nm
  refine ⟨m, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨⟨⟨x', y⟩, hxy⟩, hx'⟩ := hsurj x
  change x' = x at hx'
  exact ⟨y, hx' ▸ hxy.symm⟩

/-- **Grothendieck's Factorization Theorem (closed-graph factorization form)**: if `u : F →ₗ[𝕜] E`
has closed graph from a Fréchet space `F` into a topological module `E` covered by countably many
injective continuous linear maps `g m : G m →L[𝕜] E` from Fréchet spaces `G m`, then there exist
`m : ℕ` and a continuous linear map `u' : F →L[𝕜] G m` with `∀ x, g m (u' x) = u x`. -/
theorem LinearMap.exists_continuous_factor_of_isClosed_graph_frechet_cover
    (g : ∀ m : ℕ, G m →L[𝕜] E) (hg_inj : ∀ m, Injective (g m))
    (hcov : (⋃ m : ℕ, Set.range (g m)) = univ)
    (u : F →ₗ[𝕜] E) (hu_closed : IsClosed (u.graph : Set (F × E))) :
    ∃ (m : ℕ) (u' : F →L[𝕜] G m), ∀ x : F, g m (u' x) = u x := by
  have _ := hF.isUniformAddGroup
  have _ := hF.firstCountableTopology
  have _ := hF.t2Space
  have _ := hF.completeSpace
  have _ : BaireSpace F := hF.baireSpace
  have _ : ContinuousSMul 𝕜 F := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
  let S : ∀ m : ℕ, Submodule 𝕜 (F × G m) := fun m ↦
    { carrier := { p | u p.1 = g m p.2 }
      add_mem' := fun {p q} hp hq ↦ by
        change u (p.1 + q.1) = g m (p.2 + q.2)
        rw [map_add, map_add, hp, hq]
      zero_mem' := by simp
      smul_mem' := fun c {p} hp ↦ by
        change u (c • p.1) = g m (c • p.2)
        rw [map_smul, map_smul, hp] }
  have hS_closed : ∀ m : ℕ, IsClosed (S m : Set (F × G m)) := fun m ↦ by
    have hpre : (S m : Set (F × G m)) =
        (fun p : F × G m ↦ (p.1, g m p.2)) ⁻¹' (u.graph : Set (F × E)) := by
      ext ⟨x, y⟩
      simp [S, LinearMap.mem_graph_iff, eq_comm]
    rw [hpre]
    exact hu_closed.preimage (continuous_fst.prodMk ((g m).continuous.comp continuous_snd))
  have hS_frechet : ∀ m : ℕ, IsFrechetSpace 𝕜 (S m) := fun m ↦
    (IsFrechetSpace.prod (E := F) (F := G m)).submodule_of_isClosed (hS_closed m)
  let π : ∀ m : ℕ, S m →L[𝕜] F := fun m ↦
    (ContinuousLinearMap.fst 𝕜 F (G m)).comp (S m).subtypeL
  have hπ_cov : (⋃ m : ℕ, Set.range (π m)) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨m, y, hy⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ (u x))
    exact ⟨m, ⟨(x, y), hy.symm⟩, rfl⟩
  have hex_nm : ∃ m : ℕ, ¬ IsMeagre (Set.range (π m)) := by
    by_contra! hall
    have hmeagre : IsMeagre (univ : Set F) := hπ_cov ▸ isMeagre_iUnion hall
    exact not_isMeagre_of_isOpen isOpen_univ (⟨0, trivial⟩ : (univ : Set F).Nonempty) hmeagre
  obtain ⟨m, hm_nm⟩ := hex_nm
  have _ : IsFrechetSpace 𝕜 (S m) := hS_frechet m
  have hsurj : Surjective (π m) := (π m).surjective_of_not_isMeagre_range_frechet hm_nm
  have hopen : IsOpenMap (π m) := (π m).isOpenMap_of_not_isMeagre_range_frechet hm_nm
  have hinj : Injective (π m) := fun ⟨⟨x₁, y₁⟩, h₁⟩ ⟨⟨x₂, y₂⟩, h₂⟩ hx ↦ by
    change x₁ = x₂ at hx
    subst hx
    have hy : y₁ = y₂ := hg_inj m (h₁.symm.trans h₂)
    subst hy
    rfl
  let e : S m ≃ₗ[𝕜] F := LinearEquiv.ofBijective (π m).toLinearMap ⟨hinj, hsurj⟩
  have he_symm_cont : Continuous e.symm := by
    rw [continuous_def]
    intro U hU
    have hpre : e.symm ⁻¹' U = π m '' U := by
      ext x
      constructor
      · intro hx
        exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
      · rintro ⟨p, hpU, rfl⟩
        change e.symm (e p) ∈ U
        rwa [e.symm_apply_apply]
    rw [hpre]
    exact hopen U hU
  let πInv : F →L[𝕜] S m := ⟨e.symm.toLinearMap, he_symm_cont⟩
  let u' : F →L[𝕜] G m := ((ContinuousLinearMap.snd 𝕜 F (G m)).comp (S m).subtypeL).comp πInv
  refine ⟨m, u', fun x ↦ ?_⟩
  have hmem : u (πInv x).1.1 = g m (πInv x).1.2 := (πInv x).2
  have hfst : (πInv x).1.1 = x := e.apply_symm_apply x
  simpa only [u', ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    ContinuousLinearMap.coe_snd', hfst] using hmem.symm

/-- **Grothendieck's Factorization Theorem (continuous linear map form)**: every continuous linear
map `u : F →L[𝕜] E` from a Fréchet space `F` into a Hausdorff space `E` covered by countably many
injective continuous linear maps `g m : G m →L[𝕜] E` from Fréchet spaces `G m` factors continuously
through some `g m`. -/
theorem ContinuousLinearMap.exists_factor_of_frechet_cover [T2Space E]
    (g : ∀ m : ℕ, G m →L[𝕜] E) (hg_inj : ∀ m, Injective (g m))
    (hcov : (⋃ m : ℕ, Set.range (g m)) = univ) (u : F →L[𝕜] E) :
    ∃ (m : ℕ) (u' : F →L[𝕜] G m), (g m).comp u' = u := by
  have hu_closed : IsClosed (u.toLinearMap.graph : Set (F × E)) := by
    have hgraph : (u.toLinearMap.graph : Set (F × E)) = { p : F × E | u p.1 = p.2 } := by
      ext ⟨x, y⟩; simp [LinearMap.mem_graph_iff, eq_comm]
    rw [hgraph]
    exact isClosed_eq (u.continuous.comp continuous_fst) continuous_snd
  obtain ⟨m, u', hu'⟩ :=
    u.toLinearMap.exists_continuous_factor_of_isClosed_graph_frechet_cover g hg_inj hcov hu_closed
  exact ⟨m, u', ContinuousLinearMap.ext hu'⟩

end GeneralFactorization

section LFPresentationFactorization

variable {𝕜 F L : Type*} {E : ℕ → Type*} [RCLike 𝕜]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [IsFrechetSpace 𝕜 F]
  [∀ k, AddCommGroup (E k)] [∀ k, Module 𝕜 (E k)] [∀ k, Module ℝ (E k)]
  [∀ k, IsScalarTower ℝ 𝕜 (E k)] [∀ k, UniformSpace (E k)]
  [AddCommGroup L] [Module 𝕜 L] [Module ℝ L] [IsScalarTower ℝ 𝕜 L] [TopologicalSpace L]

/-- **Grothendieck's Factorization Theorem for LF-space presentations**: every continuous linear map
`u : F →L[𝕜] L` from a Fréchet space `F` into a space `L` with LF-space presentation `(f, ι)`
factors continuously through some step `ι m : E m →L[𝕜] L`. -/
theorem IsLFSpacePresentation.exists_factor_continuousLinearMap
    {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L} (h : IsLFSpacePresentation 𝕜 f ι)
    (u : F →L[𝕜] L) :
    ∃ (m : ℕ) (u' : F →L[𝕜] E m), (ι m).comp u' = u := by
  have _ : ∀ k, IsFrechetSpace 𝕜 (E k) := h.1
  have _ : T2Space L := h.2.1
  exact u.exists_factor_of_frechet_cover ι h.2.2.injective h.2.2.iUnion_range

/-- **Comparison of LF-space presentations**: given two LF-space presentations `(f, ι)` and `(g, j)`
of the same topological vector space `L`, every step `E k` factors continuously through some step
`G m`. -/
theorem IsLFSpacePresentation.exists_factor_presentation {G : ℕ → Type*}
    [∀ m, AddCommGroup (G m)] [∀ m, Module 𝕜 (G m)] [∀ m, Module ℝ (G m)]
    [∀ m, IsScalarTower ℝ 𝕜 (G m)] [∀ m, UniformSpace (G m)]
    {f : ∀ k, E k →L[𝕜] E (k + 1)} {ι : ∀ k, E k →L[𝕜] L}
    {g : ∀ m, G m →L[𝕜] G (m + 1)} {j : ∀ m, G m →L[𝕜] L}
    (hE : IsLFSpacePresentation 𝕜 f ι) (hG : IsLFSpacePresentation 𝕜 g j) (k : ℕ) :
    ∃ (m : ℕ) (φ : E k →L[𝕜] G m), (j m).comp φ = ι k := by
  have _ : IsFrechetSpace 𝕜 (E k) := hE.1 k
  exact hG.exists_factor_continuousLinearMap (ι k)

end LFPresentationFactorization

end GrothendieckFactorization

/-! ### Closed Graph and Open Mapping Theorems for LF-spaces -/

section LFClosedGraphAndOpenMapping

section ClosedGraph

variable {𝕜 : Type*} {L₁ : Type u} {L₂ : Type v} [RCLike 𝕜]
  [AddCommGroup L₁] [Module 𝕜 L₁] [Module ℝ L₁] [IsScalarTower ℝ 𝕜 L₁] [t₁ : TopologicalSpace L₁]
  [AddCommGroup L₂] [Module 𝕜 L₂] [Module ℝ L₂] [IsScalarTower ℝ 𝕜 L₂] [TopologicalSpace L₂]

/-- **Closed Graph Theorem for LF-spaces (webbed codomain)**: every `𝕜`-linear map `T : L₁ →ₗ[𝕜] L₂`
with closed graph from an LF-space `L₁` into a webbed locally convex space `L₂` over
`[RCLike 𝕜]` is continuous. -/
theorem LinearMap.continuous_of_isClosed_graph_of_isLFSpace_webbed
    [h₁ : IsLFSpace 𝕜 L₁] [IsTopologicalAddGroup L₂] [ContinuousSMul 𝕜 L₂]
    [LocallyConvexSpace ℝ L₂] [WebbedSpace 𝕜 L₂]
    (T : L₁ →ₗ[𝕜] L₂) (hT_closed : IsClosed (T.graph : Set (L₁ × L₂))) : Continuous T := by
  have _ : ContinuousSMul ℝ L₂ := IsScalarTower.continuousSMul 𝕜
  have _ : WebbedSpace ℝ L₂ := webbedSpace_to_real (𝕜 := 𝕜)
  obtain ⟨S, -, u, -, hFr, -, htL⟩ := h₁.exists_presentation
  let E : ℕ → Type u := fun k ↦ LFStep (S k) (u k)
  have hFrE : ∀ k, IsFrechetSpace 𝕜 (E k) := fun k ↦ lfStep_isFrechetSpace _ _ (hFr k)
  have _ : ∀ k, IsUniformAddGroup (E k) := fun k ↦ (hFrE k).isUniformAddGroup
  have _ : ∀ k, FirstCountableTopology (E k) := fun k ↦ (hFrE k).firstCountableTopology
  have _ : ∀ k, BaireSpace (E k) := fun k ↦ (hFrE k).baireSpace
  have _ : ∀ k, ContinuousSMul 𝕜 (E k) := fun k ↦
    (PolynormableSpace.withSeminorms 𝕜 (E k)).continuousSMul
  have _ : ∀ k, ContinuousSMul ℝ (E k) := fun k ↦ IsScalarTower.continuousSMul 𝕜
  let g : ∀ k, E k →ₗ[ℝ] L₁ := fun k ↦
    ((S k).subtype.comp (lfStepEquiv (S k) (u k)).toLinearMap).restrictScalars ℝ
  have htL' : t₁ = TauCeti.finalLocallyConvexTopology g :=
    htL.trans (lfStep_finalTopology_eq S u)
  have hclosed_eq : @IsClosed (L₁ × L₂)
      (@instTopologicalSpaceProd L₁ L₂ (TauCeti.finalLocallyConvexTopology g) inferInstance)
      ((T.restrictScalars ℝ).graph : Set (L₁ × L₂)) := by
    have hgr : ((T.restrictScalars ℝ).graph : Set (L₁ × L₂)) = (T.graph : Set (L₁ × L₂)) := by
      ext ⟨x, y⟩; rfl
    rw [hgr, ← htL']
    exact hT_closed
  have hcont := TauCeti.FinalLocallyConvexTopology.continuous_of_isClosed_graph_webbed g
    (T.restrictScalars ℝ) hclosed_eq
  rw [htL']
  exact hcont

/-- **Closed Graph Theorem for LF-spaces**: every `𝕜`-linear map `T : L₁ →ₗ[𝕜] L₂` with closed graph
between LF-spaces over `[RCLike 𝕜]` is continuous. -/
theorem LinearMap.continuous_of_isClosed_graph_of_isLFSpace
    [IsLFSpace 𝕜 L₁] [h₂ : IsLFSpace 𝕜 L₂]
    (T : L₁ →ₗ[𝕜] L₂) (hT_closed : IsClosed (T.graph : Set (L₁ × L₂))) : Continuous T := by
  have _ : IsTopologicalAddGroup L₂ := h₂.isTopologicalAddGroup
  have _ : ContinuousSMul 𝕜 L₂ := h₂.continuousSMul
  have _ : LocallyConvexSpace ℝ L₂ := h₂.locallyConvexSpace_real
  have _ : WebbedSpace 𝕜 L₂ := h₂.webbedSpace
  exact T.continuous_of_isClosed_graph_of_isLFSpace_webbed hT_closed

end ClosedGraph

section OpenMapping

variable {𝕜 : Type*} {L₁ : Type u} {L₂ : Type v} [RCLike 𝕜]
  [AddCommGroup L₁] [Module 𝕜 L₁] [Module ℝ L₁] [IsScalarTower ℝ 𝕜 L₁] [TopologicalSpace L₁]
  [AddCommGroup L₂] [Module 𝕜 L₂] [Module ℝ L₂] [IsScalarTower ℝ 𝕜 L₂] [TopologicalSpace L₂]

/-- **Open Mapping Theorem for LF-spaces (webbed domain)**: every continuous `𝕜`-linear surjection
from a webbed locally convex space `L₁` onto an LF-space `L₂` over `[RCLike 𝕜]` is an open
mapping. -/
theorem LinearMap.isOpenMap_of_isLFSpace_of_webbed
    [IsTopologicalAddGroup L₁] [ContinuousSMul 𝕜 L₁] [LocallyConvexSpace ℝ L₁] [WebbedSpace 𝕜 L₁]
    [h₂ : IsLFSpace 𝕜 L₂] {T : L₁ →ₗ[𝕜] L₂} (hT_cont : Continuous T) (hT_surj : Surjective T) :
    IsOpenMap T := by
  have _ : T2Space L₂ := h₂.t2Space
  let N : Submodule 𝕜 L₁ := LinearMap.ker T
  have _ : IsTopologicalAddGroup (L₁ ⧸ N) := Submodule.isTopologicalAddGroup_quotient N
  have _ : ContinuousSMul 𝕜 (L₁ ⧸ N) := ⟨by
    rw [← (IsOpenQuotientMap.id.prodMap N.isOpenQuotientMap_mkQ).continuous_comp_iff]
    exact continuous_quot_mk.comp continuous_smul⟩
  have _ : LocallyConvexSpace ℝ (L₁ ⧸ N) := LocallyConvexSpace.quotient_real N
  have _ : WebbedSpace 𝕜 (L₁ ⧸ N) :=
    WebbedSpace.of_continuous_surjective N.mkQ N.continuous_mkQ N.mkQ_surjective
  let e : (L₁ ⧸ N) ≃ₗ[𝕜] L₂ := LinearEquiv.ofBijective (N.liftQ T le_rfl)
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot N T le_rfl le_rfl),
     fun y ↦ let ⟨x, hx⟩ := hT_surj y; ⟨N.mkQ x, hx⟩⟩
  have he_cont : Continuous e := N.isQuotientMap_mkQ.continuous_iff.mpr hT_cont
  have hgraph_closed : IsClosed (e.symm.toLinearMap.graph : Set (L₂ × (L₁ ⧸ N))) := by
    have heq : (e.symm.toLinearMap.graph : Set (L₂ × (L₁ ⧸ N))) = { p | e p.2 = p.1 } := by
      ext ⟨y, q⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, LinearEquiv.coe_coe, mem_ofPred_eq]
      exact ⟨fun h ↦ by rw [h, e.apply_symm_apply], fun h ↦ by rw [← h, e.symm_apply_apply]⟩
    exact heq ▸ isClosed_eq (he_cont.comp continuous_snd) continuous_fst
  have hsymm_cont : Continuous e.symm :=
    e.symm.toLinearMap.continuous_of_isClosed_graph_of_isLFSpace_webbed hgraph_closed
  exact (Homeomorph.mk e.toEquiv he_cont hsymm_cont).isOpenMap.comp N.isOpenMap_mkQ

/-- **Open Mapping Theorem for LF-spaces (unbundled linear map form)**: every continuous `𝕜`-linear
surjection between LF-spaces over `[RCLike 𝕜]` is an open mapping. -/
theorem LinearMap.isOpenMap_of_isLFSpace [h₁ : IsLFSpace 𝕜 L₁] [IsLFSpace 𝕜 L₂]
    {T : L₁ →ₗ[𝕜] L₂} (hT_cont : Continuous T) (hT_surj : Surjective T) : IsOpenMap T := by
  have _ : IsTopologicalAddGroup L₁ := h₁.isTopologicalAddGroup
  have _ : ContinuousSMul 𝕜 L₁ := h₁.continuousSMul
  have _ : LocallyConvexSpace ℝ L₁ := h₁.locallyConvexSpace_real
  have _ : WebbedSpace 𝕜 L₁ := h₁.webbedSpace
  exact T.isOpenMap_of_isLFSpace_of_webbed hT_cont hT_surj

/-- **Open Mapping Theorem for LF-spaces**: every continuous `𝕜`-linear surjection `T : L₁ →L[𝕜] L₂`
between LF-spaces over `[RCLike 𝕜]` is an open mapping. -/
theorem ContinuousLinearMap.isOpenMap_of_isLFSpace [IsLFSpace 𝕜 L₁] [IsLFSpace 𝕜 L₂]
    (T : L₁ →L[𝕜] L₂) (hT_surj : Surjective T) : IsOpenMap T :=
  T.toLinearMap.isOpenMap_of_isLFSpace T.continuous hT_surj

/-- **Topological isomorphism theorem for LF-spaces**: every continuous linear bijection
`T : L₁ →L[𝕜] L₂` between LF-spaces promotes to a continuous linear equivalence `L₁ ≃L[𝕜] L₂`. -/
noncomputable def ContinuousLinearEquiv.ofBijectiveLF [IsLFSpace 𝕜 L₁] [IsLFSpace 𝕜 L₂]
    (T : L₁ →L[𝕜] L₂) (hT_bij : Bijective T) : L₁ ≃L[𝕜] L₂ :=
  let e : L₁ ≃ₗ[𝕜] L₂ := LinearEquiv.ofBijective T.toLinearMap hT_bij
  let hopen : IsOpenMap T := T.isOpenMap_of_isLFSpace hT_bij.2
  { e with
    continuous_toFun := T.continuous
    continuous_invFun := by
      rw [continuous_def]
      intro U hU
      have hpre : e.invFun ⁻¹' U = T '' U := by
        ext y
        constructor
        · intro hy
          exact ⟨e.symm y, hy, e.apply_symm_apply y⟩
        · rintro ⟨x, hxU, rfl⟩
          change e.symm (e x) ∈ U
          rwa [e.symm_apply_apply]
      rw [hpre]
      exact hopen U hU }

@[simp] theorem ContinuousLinearEquiv.ofBijectiveLF_apply [IsLFSpace 𝕜 L₁]
    [IsLFSpace 𝕜 L₂] (T : L₁ →L[𝕜] L₂) (hT_bij : Bijective T) (x : L₁) :
    ContinuousLinearEquiv.ofBijectiveLF T hT_bij x = T x := rfl

/-- Every continuous linear bijection between LF-spaces over `[RCLike 𝕜]` is a homeomorphism. -/
theorem ContinuousLinearMap.isHomeomorph_of_bijective_of_isLFSpace [IsLFSpace 𝕜 L₁] [IsLFSpace 𝕜 L₂]
    (T : L₁ →L[𝕜] L₂) (hT_bij : Bijective T) : IsHomeomorph T :=
  (ContinuousLinearEquiv.ofBijectiveLF T hT_bij).toHomeomorph.isHomeomorph

/-- **Quotient isomorphism for LF-space surjections**: any continuous linear surjection
`T : L₁ →L[𝕜] L₂` between LF-spaces induces a continuous linear equivalence
`(L₁ ⧸ LinearMap.ker T.toLinearMap) ≃L[𝕜] L₂`. -/
noncomputable def ContinuousLinearMap.quotientKerEquivLF [h₁ : IsLFSpace 𝕜 L₁]
    [h₂ : IsLFSpace 𝕜 L₂] (T : L₁ →L[𝕜] L₂) (hT_surj : Surjective T) :
    (L₁ ⧸ LinearMap.ker T.toLinearMap) ≃L[𝕜] L₂ := by
  have _ : T2Space L₂ := h₂.t2Space
  have hker_closed : IsClosed (LinearMap.ker T.toLinearMap : Set L₁) :=
    isClosed_singleton.preimage T.continuous
  have _ : IsLFSpace 𝕜 (L₁ ⧸ LinearMap.ker T.toLinearMap) :=
    h₁.quotient (LinearMap.ker T.toLinearMap) hker_closed
  let qT : (L₁ ⧸ LinearMap.ker T.toLinearMap) →L[𝕜] L₂ :=
    ⟨(LinearMap.ker T.toLinearMap).liftQ T.toLinearMap le_rfl,
      (LinearMap.ker T.toLinearMap).isQuotientMap_mkQ.continuous_iff.mpr T.continuous⟩
  have hbij : Bijective qT :=
    ⟨LinearMap.ker_eq_bot.mp
      (Submodule.ker_liftQ_eq_bot (LinearMap.ker T.toLinearMap) T.toLinearMap le_rfl le_rfl),
     fun y ↦ let ⟨x, hx⟩ := hT_surj y; ⟨(LinearMap.ker T.toLinearMap).mkQ x, hx⟩⟩
  exact ContinuousLinearEquiv.ofBijectiveLF qT hbij

@[simp] theorem ContinuousLinearMap.quotientKerEquivLF_mk [IsLFSpace 𝕜 L₁]
    [IsLFSpace 𝕜 L₂] (T : L₁ →L[𝕜] L₂) (hT_surj : Surjective T) (x : L₁) :
    T.quotientKerEquivLF hT_surj (Submodule.Quotient.mk x) = T x := rfl

end OpenMapping

/-- **Uniqueness of comparable LF-space topologies**: if two LF-space topologies on the same
vector space satisfy `t₁ ≤ t₂`, then `t₁ = t₂`. -/
theorem IsLFSpace.eq_of_le {𝕜 : Type*} {L : Type u} [RCLike 𝕜] [AddCommGroup L] [Module 𝕜 L]
    [Module ℝ L] [IsScalarTower ℝ 𝕜 L] {t₁ t₂ : TopologicalSpace L}
    (h₁ : @IsLFSpace 𝕜 L _ _ _ _ _ t₁) (h₂ : @IsLFSpace 𝕜 L _ _ _ _ _ t₂) (hle : t₁ ≤ t₂) :
    t₁ = t₂ := by
  have hcont : @Continuous L L t₁ t₂ id := continuous_id_iff_le.mpr hle
  have hopen : @IsOpenMap L L t₁ t₂ id :=
    @LinearMap.isOpenMap_of_isLFSpace 𝕜 L L _ _ _ _ _ t₁ _ _ _ _ t₂ h₁ h₂
      (LinearMap.id (R := 𝕜) (M := L)) hcont surjective_id
  refine le_antisymm hle ?_
  rw [← continuous_id_iff_le]
  rw [continuous_def]
  intro U hU
  simpa only [preimage_id, image_id] using hopen U hU

end LFClosedGraphAndOpenMapping
