module

public import PaperLib.Topology.Algebra.Group.LocallyQuasiConvex
public import PaperLib.Topology.Algebra.Group.MackeyGroup
public import Mathlib.Topology.Algebra.FilterBasis
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.OpenSubgroup

import PaperLib.Topology.Algebra.Group.VectorSplitting
import PaperLib.Topology.Instances.AddCircle

/-!
# Außenhofer–Dikranjan Discrete Reduction for Locally Compact Abelian Groups

Using uniform character-ball group topologies (`TopologicalAddGroup.uniformCharBall` and
`TopologicalAddGroup.uniformCharTopology`), this module proves the Außenhofer–Dikranjan
(2020, Theorem C) discrete reduction under standard Lean axioms: for every locally compact
Hausdorff abelian topological group `G`, the poset `CompatibleQuasiConvexTopology G` is
order-isomorphic to `CompatibleQuasiConvexTopology D` for a discrete abelian group `D`
(`lcaProdQuotientOrderIso`, `realProdDiscreteOrderIso`,
`lcaCompatibleOrderIsoDiscreteProd`, `exists_orderIso_discrete_of_locallyCompactSpace`).
-/

public section
noncomputable section

open Filter Function Set Topology
open scoped Pointwise

universe u v

namespace TopologicalAddGroup

/-! ### Shared Helpers for Induced Topologies and Compact Polars -/

section SharedHelpers

private def mkChar {G : Type u} [AddCommGroup G] (t : TopologicalSpace G)
    (χ : G →+ UnitAddCircle) (hχ : @Continuous G UnitAddCircle t _ χ) :
    @ContinuousAddMonoidHom G UnitAddCircle _ _ t _ := let _ := t; ⟨χ, hχ⟩

private def charHom {G : Type u} [AddCommGroup G] {t : TopologicalSpace G}
    (χ : @ContinuousAddMonoidHom G UnitAddCircle _ _ t _) : G →+ UnitAddCircle :=
  @ContinuousAddMonoidHom.toAddMonoidHom G UnitAddCircle _ _ t _ χ

private lemma charCont {G : Type u} [AddCommGroup G] {t : TopologicalSpace G}
    (χ : @ContinuousAddMonoidHom G UnitAddCircle _ _ t _) :
    @Continuous G UnitAddCircle t _ (charHom χ) := χ.continuous_toFun

private def inducedAddGroupTopology {G : Type u} {H : Type v} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (ν : AddGroupTopology H) : AddGroupTopology G :=
  let _ := ν.toTopologicalSpace; have _ := ν.toIsTopologicalAddGroup
  ⟨TopologicalSpace.induced f ν.toTopologicalSpace, isTopologicalAddGroup_induced f⟩

private lemma inducedAddGroupTopology_mono {A H : Type*} [AddCommGroup A] [AddCommGroup H]
    (f : A →+ H) {ν₁ ν₂ : AddGroupTopology H} (h : ν₁ ≤ ν₂) :
    inducedAddGroupTopology f ν₁ ≤ inducedAddGroupTopology f ν₂ := induced_mono h

private lemma preimage_mem_nhds_induced {A H : Type*} [AddCommGroup A] [AddCommGroup H]
    (f : A →+ H) {ν₁ ν₂ : AddGroupTopology H} (hle : ν₁ ≤ ν₂) {U : Set H}
    (hU : U ∈ @nhds H ν₂.toTopologicalSpace 0) :
    f ⁻¹' U ∈ @nhds A (inducedAddGroupTopology f ν₁).toTopologicalSpace 0 := by
  rw [inducedAddGroupTopology, @nhds_induced, map_zero]
  exact Filter.mem_comap.mpr ⟨U,
    @nhds_mono H _ _ 0 (AddGroupTopology.toTopologicalSpace_le.mpr hle) _ hU, Subset.rfl⟩

private lemma le_inducedAddGroupTopology_iff {A H : Type*} [AddCommGroup A] [AddCommGroup H]
    (f : A →+ H) (νA : AddGroupTopology A) (νH : AddGroupTopology H) :
    νA ≤ inducedAddGroupTopology f νH ↔
      @Continuous A H νA.toTopologicalSpace νH.toTopologicalSpace f := by
  rw [← AddGroupTopology.toTopologicalSpace_le]
  change νA.toTopologicalSpace ≤ TopologicalSpace.induced f νH.toTopologicalSpace ↔ _
  rw [← @continuous_id_iff_le A νA.toTopologicalSpace
      (TopologicalSpace.induced f νH.toTopologicalSpace),
    @continuous_induced_rng A H A f id νH.toTopologicalSpace νA.toTopologicalSpace]; rfl

private lemma isLocallyQuasiConvex_induced {A H : Type*} [AddCommGroup A] [AddCommGroup H]
    (f : A →+ H) (ν : AddGroupTopology H) (hν : @IsLocallyQuasiConvex H _ ν.toTopologicalSpace) :
    @IsLocallyQuasiConvex A _ (inducedAddGroupTopology f ν).toTopologicalSpace :=
  let _ := (inducedAddGroupTopology f ν).toTopologicalSpace; let _ := ν.toTopologicalSpace
  @IsLocallyQuasiConvex.of_isInducing A H _ _ _ _ f continuous_induced_dom ⟨rfl⟩ hν

private lemma t2Space_induced {A H : Type*} [AddCommGroup A] [AddCommGroup H]
    (f : A →+ H) (hf : Function.Injective f) (ν : AddGroupTopology H)
    (hν : @T2Space H ν.toTopologicalSpace) :
    @T2Space A (inducedAddGroupTopology f ν).toTopologicalSpace :=
  let _ := (inducedAddGroupTopology f ν).toTopologicalSpace
  let _ := ν.toTopologicalSpace; have _ := hν
  Topology.IsEmbedding.t2Space (f := f) ⟨⟨rfl⟩, hf⟩

private lemma biInter_nsmul_preimage_mem_nhds {A : Type*} [AddCommGroup A]
    (ν : AddGroupTopology A) {S : Set A} (hS : S ∈ @nhds A ν.toTopologicalSpace 0) (k : ℕ) :
    (⋂ j ∈ Finset.Icc 1 k, (fun a : A ↦ j • a) ⁻¹' S) ∈ @nhds A ν.toTopologicalSpace 0 := by
  let _ := ν.toTopologicalSpace; have _ := ν.toIsTopologicalAddGroup
  exact (Filter.biInter_finset_mem (Finset.Icc 1 k)).mpr fun j _ ↦
    (continuous_nsmul j).continuousAt.preimage_mem_nhds (by simpa [nsmul_zero] using hS)

private lemma continuous_of_nhds_zero_mem {A H : Type*} [AddCommGroup A] [AddCommGroup H]
    (νA : AddGroupTopology A) (νH : AddGroupTopology H) (f : A →+ H)
    (hf : ∀ W ∈ @nhds H νH.toTopologicalSpace 0,
      f ⁻¹' W ∈ @nhds A νA.toTopologicalSpace 0) :
    @Continuous A H νA.toTopologicalSpace νH.toTopologicalSpace f := by
  let _ := νA.toTopologicalSpace; let _ := νH.toTopologicalSpace
  have _ := νA.toIsTopologicalAddGroup; have _ := νH.toIsTopologicalAddGroup
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_; change Filter.Tendsto f (𝓝 x) (𝓝 (f x))
  rw [← map_add_left_nhds_zero x, ← map_add_left_nhds_zero (f x), Filter.tendsto_map'_iff,
    show (f ∘ fun y ↦ x + y) = (fun z ↦ f x + z) ∘ f by ext y; simp [map_add]]
  exact Filter.tendsto_map.comp (Filter.tendsto_def.mpr hf)

private lemma addGroupTopology_le_of_nhds_zero_le {G : Type u} [AddCommGroup G]
    {ν₁ ν₂ : AddGroupTopology G}
    (h : @nhds G ν₁.toTopologicalSpace 0 ≤ @nhds G ν₂.toTopologicalSpace 0) : ν₁ ≤ ν₂ :=
  (AddGroupTopology.toTopologicalSpace_le).mp
    ((@continuous_id_iff_le G ν₁.toTopologicalSpace ν₂.toTopologicalSpace).mp
      (continuous_of_nhds_zero_mem ν₁ ν₂ (AddMonoidHom.id G) fun _ hU ↦ h hU))

private lemma mem_nhds_zero_inf_iff {G : Type u} [AddCommGroup G]
    (s₁ s₂ : AddGroupTopology G) (U : Set G) :
    U ∈ @nhds G (s₁ ⊓ s₂).toTopologicalSpace 0 ↔
      ∃ U₁ ∈ @nhds G s₁.toTopologicalSpace 0, ∃ U₂ ∈ @nhds G s₂.toTopologicalSpace 0,
        U₁ ∩ U₂ ⊆ U := by
  rw [AddGroupTopology.toTopologicalSpace_inf, nhds_inf, Filter.mem_inf_iff_superset]

private lemma exists_nhds_zero_add_subset_addGroup {G : Type u} [AddCommGroup G]
    (ν : AddGroupTopology G) {W : Set G} (hW : W ∈ @nhds G ν.toTopologicalSpace 0) :
    ∃ V ∈ @nhds G ν.toTopologicalSpace 0,
      (0 : G) ∈ V ∧ V ⊆ W ∧ ∀ a ∈ V, ∀ b ∈ V, a + b ∈ W := by
  let _ := ν.toTopologicalSpace; have _ := ν.toIsTopologicalAddGroup
  have hadd : (fun p : G × G ↦ p.1 + p.2) ⁻¹' W ∈
      @nhds (G × G) (@instTopologicalSpaceProd G G ν.toTopologicalSpace ν.toTopologicalSpace)
        ((0 : G), (0 : G)) :=
    continuous_add.continuousAt.preimage_mem_nhds (by simpa using hW)
  rcases Filter.mem_prod_iff.mp
      ((@nhds_prod_eq G G ν.toTopologicalSpace ν.toTopologicalSpace 0 0) ▸ hadd) with
    ⟨U₁, hU₁, U₂, hU₂, hUsub⟩
  exact ⟨W ∩ (U₁ ∩ U₂), Filter.inter_mem hW (Filter.inter_mem hU₁ hU₂),
    ⟨mem_of_mem_nhds hW, mem_of_mem_nhds hU₁, mem_of_mem_nhds hU₂⟩, Set.inter_subset_left,
    fun _ ha _ hb ↦ hUsub (Set.mk_mem_prod ha.2.1 hb.2.2)⟩

private lemma exists_quasiConvex_nhds_subset {G : Type u} [AddCommGroup G]
    [TopologicalSpace G] (ν : CompatibleQuasiConvexTopology G) {U : Set G}
    (hU : U ∈ @nhds G ν.toAddGroupTopology.toTopologicalSpace 0) :
    ∃ W ∈ @nhds G ν.toAddGroupTopology.toTopologicalSpace 0,
      W ⊆ U ∧ @IsQuasiConvex G _ ν.toAddGroupTopology.toTopologicalSpace W :=
  @IsLocallyQuasiConvex.nhds_zero_basis_isQuasiConvex G _
    ν.toAddGroupTopology.toTopologicalSpace ν.isLocallyQuasiConvex U hU

private lemma isCompact_homPolar_of_compatible {G : Type u} [AddCommGroup G]
    [TopologicalSpace G] (ν : CompatibleQuasiConvexTopology G) {W : Set G}
    (hW : W ∈ @nhds G ν.toAddGroupTopology.toTopologicalSpace 0) :
    IsCompact ((fun χ : G →ₜ+ UnitAddCircle ↦ (χ : G → UnitAddCircle)) ''
      {χ : G →ₜ+ UnitAddCircle | ∀ w ∈ W, χ w ∈ UnitAddCircle.polarBall}) := by
  have hadd : IsClosed {f : G → UnitAddCircle | ∀ x y, f (x + y) = f x + f y} := by
    rw [show {f : G → UnitAddCircle | ∀ x y, f (x + y) = f x + f y} =
        ⋂ x : G, ⋂ y : G, {f : G → UnitAddCircle | f (x + y) = f x + f y} by ext; simp]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_eq (continuous_apply (x + y)) ((continuous_apply x).add (continuous_apply y))
  have hpol : IsClosed {f : G → UnitAddCircle | ∀ w ∈ W, f w ∈ UnitAddCircle.polarBall} := by
    rw [show {f : G → UnitAddCircle | ∀ w ∈ W, f w ∈ UnitAddCircle.polarBall} =
        ⋂ w ∈ W, (fun f : G → UnitAddCircle ↦ f w) ⁻¹' UnitAddCircle.polarBall by ext; simp]
    exact isClosed_biInter fun w _ ↦
      UnitAddCircle.isClosed_polarBall.preimage (continuous_apply w)
  have hcl : IsClosed {f : G → UnitAddCircle | f 0 = 0 ∧
      (∀ x y : G, f (x + y) = f x + f y) ∧ ∀ w ∈ W, f w ∈ UnitAddCircle.polarBall} :=
    (isClosed_eq (continuous_apply (0 : G)) continuous_const).inter (hadd.inter hpol)
  rw [show {f : G → UnitAddCircle | f 0 = 0 ∧ (∀ x y : G, f (x + y) = f x + f y) ∧
        ∀ w ∈ W, f w ∈ UnitAddCircle.polarBall} =
      (fun χ : G →ₜ+ UnitAddCircle ↦ (χ : G → UnitAddCircle)) ''
        {χ : G →ₜ+ UnitAddCircle | ∀ w ∈ W, χ w ∈ UnitAddCircle.polarBall} from
    Subset.antisymm (fun f ⟨hf0, hfadd, hfpol⟩ ↦
      let χ₀ : G →+ UnitAddCircle := { toFun := f, map_zero' := hf0, map_add' := hfadd }
      ⟨⟨χ₀, (ν.compatible_char χ₀).mp (@continuous_char_of_polarBall_mem_nhds G _
        ν.toAddGroupTopology.toTopologicalSpace ν.toAddGroupTopology.toIsTopologicalAddGroup χ₀
        (@Filter.mem_of_superset G (@nhds G ν.toAddGroupTopology.toTopologicalSpace 0) _ _
          hW hfpol))⟩, hfpol, rfl⟩)
      (fun _ ⟨χ, hχ, hEq⟩ ↦ hEq ▸ ⟨map_zero χ, fun x y ↦ map_add χ x y, hχ⟩)] at hcl
  exact hcl.isCompact

private lemma isCompact_precomp_pointwise {A B : Type*} [AddCommGroup A] [TopologicalSpace A]
    [AddCommGroup B] [TopologicalSpace B] {E : Set (A →ₜ+ UnitAddCircle)}
    (hE : IsCompact ((fun χ : A →ₜ+ UnitAddCircle ↦ (χ : A → UnitAddCircle)) '' E))
    (f : B →ₜ+ A) :
    IsCompact ((fun ψ : B →ₜ+ UnitAddCircle ↦ (ψ : B → UnitAddCircle)) ''
      ((fun χ : A →ₜ+ UnitAddCircle ↦ χ.comp f) '' E)) := by
  rw [show (fun ψ : B →ₜ+ UnitAddCircle ↦ (ψ : B → UnitAddCircle)) ''
      ((fun χ : A →ₜ+ UnitAddCircle ↦ χ.comp f) '' E) =
      (fun (g : A → UnitAddCircle) (b : B) ↦ g (f b)) ''
        ((fun χ : A →ₜ+ UnitAddCircle ↦ (χ : A → UnitAddCircle)) '' E) by
    ext g; simp only [Set.mem_image, exists_exists_and_eq_and]; rfl]
  exact hE.image (continuous_pi fun b ↦ continuous_apply (f b))

private lemma locallyCompactSpace_of_discrete {D : Type u} [TopologicalSpace D]
    [DiscreteTopology D] : LocallyCompactSpace D :=
  ⟨fun x _ hn ↦ ⟨{x}, (isOpen_discrete _).mem_nhds rfl,
    Set.singleton_subset_iff.mpr (mem_of_mem_nhds hn), isCompact_singleton⟩⟩

end SharedHelpers

/-! ### 1. Uniform Character-Ball Group Topologies -/

section UniformCharTopology

/-- The `1 / (4 * k)` norm-ball associated to an algebraic set of characters `S`. -/
@[expose] def uniformCharBall {G : Type u} [AddCommGroup G] (S : Set (G →+ UnitAddCircle))
    (k : ℕ) : Set G :=
  {x : G | ∀ χ ∈ S, ‖χ x‖ ≤ 1 / (4 * (k : ℝ))}

/-- Definitional unfolding of `TopologicalAddGroup.uniformCharBall`. -/
theorem uniformCharBall_def {G : Type u} [AddCommGroup G] (S : Set (G →+ UnitAddCircle))
    (k : ℕ) :
    uniformCharBall S k = {x : G | ∀ χ ∈ S, ‖χ x‖ ≤ 1 / (4 * (k : ℝ))} := rfl

/-- Membership characterization for `TopologicalAddGroup.uniformCharBall`. -/
@[simp, grind =]
theorem mem_uniformCharBall_iff {G : Type u} [AddCommGroup G] (S : Set (G →+ UnitAddCircle))
    (k : ℕ) (x : G) :
    x ∈ uniformCharBall S k ↔ ∀ χ ∈ S, ‖χ x‖ ≤ 1 / (4 * (k : ℝ)) := Iff.rfl

/-- `0` lies in every `uniformCharBall S k`. -/
theorem zero_mem_uniformCharBall {G : Type u} [AddCommGroup G] (S : Set (G →+ UnitAddCircle))
    (k : ℕ) : (0 : G) ∈ uniformCharBall S k := fun _ _ ↦ by rw [map_zero, norm_zero]; positivity

/-- `uniformCharBall S k` is symmetric under negation. -/
theorem neg_mem_uniformCharBall {G : Type u} [AddCommGroup G] {S : Set (G →+ UnitAddCircle)}
    {k : ℕ} {x : G} (hx : x ∈ uniformCharBall S k) : -x ∈ uniformCharBall S k := fun χ hχ ↦ by
  simpa [map_neg, norm_neg] using hx χ hχ

/-- The `AddGroupFilterBasis` of uniform character balls `{uniformCharBall S k | 1 ≤ k}`. -/
@[expose, instance_reducible]
def uniformCharFilterBasis {G : Type u} [AddCommGroup G]
    (S : Set (G →+ UnitAddCircle)) : AddGroupFilterBasis G :=
  addGroupFilterBasisOfComm
    {U : Set G | ∃ k : ℕ, 1 ≤ k ∧ U = uniformCharBall S k} ⟨uniformCharBall S 1, 1, le_rfl, rfl⟩
    (by
      rintro _ _ ⟨k₁, hk₁, rfl⟩ ⟨k₂, _, rfl⟩
      exact ⟨uniformCharBall S (max k₁ k₂), ⟨max k₁ k₂, le_max_of_le_left hk₁, rfl⟩,
        fun _ hx ↦ ⟨fun χ hχ ↦ (hx χ hχ).trans (by gcongr; exact le_max_left k₁ k₂),
          fun χ hχ ↦ (hx χ hχ).trans (by gcongr; exact le_max_right k₁ k₂)⟩⟩)
    (by rintro _ ⟨k, _, rfl⟩; exact zero_mem_uniformCharBall S k)
    (by
      rintro _ ⟨k, hk, rfl⟩
      refine ⟨uniformCharBall S (2 * k), ⟨2 * k, by omega, rfl⟩,
        fun _ ⟨_, hx, _, hy, hxy⟩ χ hχ ↦ ?_⟩
      calc ‖χ _‖ = ‖χ _ + χ _‖ := by rw [← hxy, map_add]
        _ ≤ ‖χ _‖ + ‖χ _‖ := norm_add_le _ _
        _ ≤ 1 / (4 * ((2 * k : ℕ) : ℝ)) + 1 / (4 * ((2 * k : ℕ) : ℝ)) :=
            add_le_add (hx χ hχ) (hy χ hχ)
        _ = 1 / (4 * (k : ℝ)) := by push_cast; ring)
    (by
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨uniformCharBall S k, ⟨k, hk, rfl⟩, fun _ hx ↦ neg_mem_uniformCharBall hx⟩)

/-- The **uniform character group topology** `uniformCharTopology S` on `G` generated by the
0-neighborhood base `{x : G | ∀ χ ∈ S, ‖χ x‖ ≤ 1 / (4 * k)}` (`1 ≤ k`). Every `χ ∈ S` is
continuous in `uniformCharTopology S`, and every `uniformCharBall S k` (`1 ≤ k`) is
quasi-convex. -/
@[expose] def uniformCharTopology {G : Type u} [AddCommGroup G]
    (S : Set (G →+ UnitAddCircle)) : AddGroupTopology G :=
  ⟨(uniformCharFilterBasis S).topology, (uniformCharFilterBasis S).isTopologicalAddGroup⟩

/-- Definitional unfolding of `TopologicalAddGroup.uniformCharTopology`. -/
theorem uniformCharTopology_def {G : Type u} [AddCommGroup G]
    (S : Set (G →+ UnitAddCircle)) :
    uniformCharTopology S =
      ⟨(uniformCharFilterBasis S).topology, (uniformCharFilterBasis S).isTopologicalAddGroup⟩ :=
  rfl

/-- Zero-neighborhood characterization for `TopologicalAddGroup.uniformCharTopology`. -/
theorem mem_nhds_zero_uniformCharTopology_iff {G : Type u} [AddCommGroup G]
    (S : Set (G →+ UnitAddCircle)) (U : Set G) :
    U ∈ @nhds G (uniformCharTopology S).toTopologicalSpace 0 ↔
      ∃ k : ℕ, 1 ≤ k ∧ uniformCharBall S k ⊆ U := by
  rw [uniformCharTopology_def, AddGroupTopology.toTopologicalSpace,
    (uniformCharFilterBasis S).nhds_zero_hasBasis.mem_iff]
  exact ⟨fun ⟨_, ⟨k, hk, rfl⟩, h⟩ ↦ ⟨k, hk, h⟩, fun ⟨k, hk, h⟩ ↦ ⟨_, ⟨k, hk, rfl⟩, h⟩⟩

/-- Every `χ ∈ S` is continuous with respect to `uniformCharTopology S`. -/
theorem continuous_of_mem_uniformCharTopology {G : Type u} [AddCommGroup G]
    {S : Set (G →+ UnitAddCircle)} {χ : G →+ UnitAddCircle} (hχ : χ ∈ S) :
    @Continuous G UnitAddCircle (uniformCharTopology S).toTopologicalSpace _ χ := by
  refine @continuous_char_of_polarBall_mem_nhds G _
    (uniformCharTopology S).toTopologicalSpace
    (uniformCharTopology S).toIsTopologicalAddGroup χ ?_
  rw [mem_nhds_zero_uniformCharTopology_iff]
  exact ⟨1, le_rfl, fun _ hx ↦ by simpa [UnitAddCircle.mem_polarBall_iff] using hx χ hχ⟩

/-- Every `uniformCharBall S k` (`1 ≤ k`) is quasi-convex in `uniformCharTopology S`. -/
theorem isQuasiConvex_uniformCharBall_uniformCharTopology {G : Type u} [AddCommGroup G]
    (S : Set (G →+ UnitAddCircle)) {k : ℕ} (hk : 1 ≤ k) :
    @IsQuasiConvex G _ (uniformCharTopology S).toTopologicalSpace (uniformCharBall S k) := by
  let tS := (uniformCharTopology S).toTopologicalSpace
  let E : Set (@ContinuousAddMonoidHom G UnitAddCircle _ _ tS _) :=
    {ψ | ∃ χ ∈ S, ∃ j ∈ Finset.Icc 1 k, charHom ψ = j • χ}
  have heq : uniformCharBall S k = @prepolar G _ tS E := by
    ext x; rw [mem_uniformCharBall_iff, @mem_prepolar_iff G _ tS]
    refine ⟨fun hx ψ ⟨χ, hχ, j, hj, hψ⟩ ↦ ?_, fun h χ hχ ↦ ?_⟩
    · rw [show ψ x = j • χ x by simpa [charHom] using DFunLike.congr_fun hψ x]
      exact (UnitAddCircle.forall_nsmul_mem_polarBall_iff hk).mpr (hx χ hχ) j hj
    · exact (UnitAddCircle.forall_nsmul_mem_polarBall_iff hk).mp fun j hj ↦
        h (mkChar tS (j • χ) ((continuous_nsmul j).comp
          (continuous_of_mem_uniformCharTopology hχ))) ⟨χ, hχ, j, hj, rfl⟩
  exact heq ▸ @isQuasiConvex_prepolar G _ tS E

/-- `uniformCharTopology S` is always locally quasi-convex. -/
theorem isLocallyQuasiConvex_uniformCharTopology {G : Type u} [AddCommGroup G]
    (S : Set (G →+ UnitAddCircle)) :
    @IsLocallyQuasiConvex G _ (uniformCharTopology S).toTopologicalSpace :=
  @IsLocallyQuasiConvex.mk G _ (uniformCharTopology S).toTopologicalSpace fun _ hU ↦
    let ⟨k, hk, hkU⟩ := (mem_nhds_zero_uniformCharTopology_iff S _).mp hU
    ⟨uniformCharBall S k, (mem_nhds_zero_uniformCharTopology_iff S _).mpr ⟨k, hk, Subset.rfl⟩,
      hkU, isQuasiConvex_uniformCharBall_uniformCharTopology S hk⟩

/-- If `algPrepolar S ∈ 𝓝 0` on `G`, then `uniformCharTopology S` is coarser than
`origAddGroupTopology G`. -/
theorem origAddGroupTopology_le_uniformCharTopology_of_algPrepolar_mem_nhds
    {G : Type u} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    {S : Set (G →+ UnitAddCircle)} (hS : algPrepolar S ∈ 𝓝 (0 : G)) :
    origAddGroupTopology G ≤ uniformCharTopology S :=
  addGroupTopology_le_of_nhds_zero_le fun _ hU ↦
    let ⟨k, hk, hkU⟩ := (mem_nhds_zero_uniformCharTopology_iff S _).mp hU
    Filter.mem_of_superset (biInter_nsmul_preimage_mem_nhds (origAddGroupTopology G) hS k)
      fun _ hx ↦ hkU fun χ hχ ↦ (UnitAddCircle.forall_nsmul_mem_polarBall_iff hk).mp
        fun j hj ↦ by rw [← map_nsmul]; exact Set.mem_iInter₂.mp hx j hj χ hχ

/-- If every `uniformCharBall S k` (`1 ≤ k`) is an original `0`-neighborhood, then
`uniformCharTopology S` is coarser than `origAddGroupTopology G`. -/
theorem origAddGroupTopology_le_uniformCharTopology_of_equicontinuous
    {G : Type u} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    {S : Set (G →+ UnitAddCircle)} (hS : ∀ k : ℕ, 1 ≤ k → uniformCharBall S k ∈ 𝓝 (0 : G)) :
    origAddGroupTopology G ≤ uniformCharTopology S :=
  addGroupTopology_le_of_nhds_zero_le fun _ hU ↦
    let ⟨k, hk, hkU⟩ := (mem_nhds_zero_uniformCharTopology_iff S _).mp hU
    Filter.mem_of_superset (hS k hk) hkU

/-- On a discrete abelian group `G`, `origAddGroupTopology G ≤ uniformCharTopology S`. -/
theorem origAddGroupTopology_le_uniformCharTopology {G : Type u} [AddCommGroup G]
    [t : TopologicalSpace G] [DiscreteTopology G] (S : Set (G →+ UnitAddCircle)) :
    origAddGroupTopology G ≤ uniformCharTopology S := by
  change t ≤ (uniformCharTopology S).toTopologicalSpace
  rw [eq_bot_of_singletons_open (t := t) fun x ↦ isOpen_discrete {x}]; exact bot_le

private def bohrInfUniformChar {H : Type*} [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] [T2Space H] [IsLocallyQuasiConvex H] {ι : Type*}
    (S : ι → Set (H →+ UnitAddCircle)) (hS : ∀ i, algPrepolar (S i) ∈ 𝓝 (0 : H)) :
    CompatibleQuasiConvexTopology H :=
  CompatibleQuasiConvexTopology.ofBetween (CompatibleQuasiConvexTopology.bohr H)
    (CompatibleQuasiConvexTopology.orig H)
    (bohrAddGroupTopology H ⊓ ⨅ i, uniformCharTopology (S i))
    (le_of_le_of_eq inf_le_left (CompatibleQuasiConvexTopology.bohr_toAddGroupTopology H).symm)
    (le_of_eq_of_le (CompatibleQuasiConvexTopology.orig_toAddGroupTopology H)
      (le_inf (origAddGroupTopology_le_bohrAddGroupTopology H) (le_iInf fun i ↦
        origAddGroupTopology_le_uniformCharTopology_of_algPrepolar_mem_nhds (hS i))))
    (isLocallyQuasiConvex_inf (isLocallyQuasiConvex_bohrAddGroupTopology H)
      (isLocallyQuasiConvex_iInf fun _ ↦ isLocallyQuasiConvex_uniformCharTopology _))

private lemma bohrInfUniformChar_toAddGroupTopology {H : Type*} [AddCommGroup H]
    [TopologicalSpace H] [IsTopologicalAddGroup H] [T2Space H] [IsLocallyQuasiConvex H]
    {ι : Type*} (S : ι → Set (H →+ UnitAddCircle))
    (hS : ∀ i, algPrepolar (S i) ∈ 𝓝 (0 : H)) :
    (bohrInfUniformChar S hS).toAddGroupTopology =
      bohrAddGroupTopology H ⊓ ⨅ i, uniformCharTopology (S i) :=
  CompatibleQuasiConvexTopology.ofBetween_toAddGroupTopology _ _ _ _ _ _

private lemma continuous_into_bohrInfUniformChar {A H : Type*} [AddCommGroup A]
    [TopologicalSpace A] [AddCommGroup H] [TopologicalSpace H]
    (ν : CompatibleQuasiConvexTopology A) (f : A →ₜ+ H) {ι : Type*}
    (S : ι → Set (H →+ UnitAddCircle))
    (hpre : ∀ i, f ⁻¹' algPrepolar (S i) ∈ @nhds A ν.toAddGroupTopology.toTopologicalSpace 0) :
    @Continuous A H ν.toAddGroupTopology.toTopologicalSpace
      (bohrAddGroupTopology H ⊓ ⨅ i, uniformCharTopology (S i)).toTopologicalSpace f := by
  refine continuous_of_nhds_zero_mem ν.toAddGroupTopology
    (bohrAddGroupTopology H ⊓ ⨅ i, uniformCharTopology (S i)) f.toAddMonoidHom
    fun _ hW ↦ ?_
  rcases (mem_nhds_zero_inf_iff _ _ _).mp hW with ⟨W₁, hW₁, W₂, hW₂, hWsub⟩
  have hf₁ : f ⁻¹' W₁ ∈ @nhds A ν.toAddGroupTopology.toTopologicalSpace 0 :=
    (@Continuous.tendsto A H ν.toAddGroupTopology.toTopologicalSpace
      (bohrAddGroupTopology H).toTopologicalSpace f ((@continuous_of_bohrAddGroupTopology_iff
        H _ _ A ν.toAddGroupTopology.toTopologicalSpace (f : A → H)).mpr fun χ ↦
        (ν.compatible_char (χ.comp f).toAddMonoidHom).mpr (χ.comp f).continuous) 0)
      (by simpa using hW₁)
  have hf₂ : f ⁻¹' W₂ ∈ @nhds A ν.toAddGroupTopology.toTopologicalSpace 0 := by
    rw [AddGroupTopology.toTopologicalSpace_iInf, nhds_iInf, Filter.mem_iInf] at hW₂
    rcases hW₂ with ⟨I, hI, t, ht, rfl⟩; have _ : Finite I := hI.to_subtype
    rw [Set.preimage_iInter]; refine Filter.iInter_mem.mpr fun i ↦ ?_
    rcases (mem_nhds_zero_uniformCharTopology_iff _ _).mp (ht i) with ⟨k, hk, hksub⟩
    refine Filter.mem_of_superset
      (biInter_nsmul_preimage_mem_nhds ν.toAddGroupTopology (hpre i.1) k) fun _ ha ↦
      hksub fun χ hχ ↦ (UnitAddCircle.forall_nsmul_mem_polarBall_iff hk).mp fun j hj ↦ ?_
    rw [← map_nsmul, ← map_nsmul]; exact Set.mem_iInter₂.mp ha j hj χ hχ
  exact Filter.mem_of_superset (Filter.inter_mem hf₁ hf₂) fun _ h ↦ hWsub h

end UniformCharTopology

/-! ### 2. Außenhofer–Dikranjan (2020, Thm. C) Discrete Reduction -/

section DiscreteReduction

private def orderIsoOfMonoReflectSurj {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (Φ : P → Q) (hmono : Monotone Φ) (hreflect : ∀ ⦃a b⦄, Φ a ≤ Φ b → a ≤ b)
    (hsurj : Function.Surjective Φ) : P ≃o Q where
  toFun := Φ; invFun := fun q ↦ Classical.choose (hsurj q)
  left_inv := fun a ↦ let heq := Classical.choose_spec (hsurj (Φ a))
    le_antisymm (hreflect heq.le) (hreflect heq.symm.le)
  right_inv := fun q ↦ Classical.choose_spec (hsurj q)
  map_rel_iff' := ⟨fun h ↦ hreflect h, fun h ↦ hmono h⟩

private def lcaProdQuotientMap (n : ℕ) {L : Type u} [AddCommGroup L] [TopologicalSpace L]
    (K : OpenAddSubgroup L) :
    ((Fin n → ℝ) × L) →ₜ+ ((Fin n → ℝ) × (L ⧸ K.toAddSubgroup)) :=
  { toFun := fun p ↦ (p.1, QuotientAddGroup.mk p.2), map_zero' := rfl
    map_add' := fun _ _ ↦ by ext <;> simp
    continuous_toFun :=
      continuous_fst.prodMk (QuotientAddGroup.continuous_mk.comp continuous_snd) }

private def lcaProdSubIncl (n : ℕ) {L : Type u} [AddCommGroup L] [TopologicalSpace L]
    (K : OpenAddSubgroup L) : K →ₜ+ ((Fin n → ℝ) × L) :=
  { toFun := fun k ↦ (0, k.1), map_zero' := rfl, map_add' := fun _ _ ↦ by ext <;> simp
    continuous_toFun := continuous_const.prodMk continuous_subtype_val }

private def lcaProdQuotientPhi (n : ℕ) {L : Type u} [AddCommGroup L] [TopologicalSpace L]
    [IsTopologicalAddGroup L] [LocallyCompactSpace L] [T2Space L] (K : OpenAddSubgroup L)
    (ν₂ : CompatibleQuasiConvexTopology ((Fin n → ℝ) × (L ⧸ K.toAddSubgroup))) :
    CompatibleQuasiConvexTopology ((Fin n → ℝ) × L) :=
  let G₁ := (Fin n → ℝ) × L; let G₂ := (Fin n → ℝ) × (L ⧸ K.toAddSubgroup)
  let q := lcaProdQuotientMap n K
  have _ : IsLocallyQuasiConvex G₁ := IsLocallyQuasiConvex.of_locallyCompactSpace G₁
  let _ : DiscreteTopology (L ⧸ K.toAddSubgroup) := QuotientAddGroup.discreteTopology K.isOpen
  have _ : IsMackeyGroup G₂ := IsMackeyGroup.of_locallyCompactSpace G₂
  let μ := bohrAddGroupTopology G₁ ⊓ inducedAddGroupTopology q.toAddMonoidHom ν₂.toAddGroupTopology
  CompatibleQuasiConvexTopology.ofBetween (CompatibleQuasiConvexTopology.bohr G₁)
    (CompatibleQuasiConvexTopology.orig G₁) μ
    (le_of_le_of_eq inf_le_left (CompatibleQuasiConvexTopology.bohr_toAddGroupTopology G₁).symm)
    (le_of_eq_of_le (CompatibleQuasiConvexTopology.orig_toAddGroupTopology G₁) <|
      le_inf (origAddGroupTopology_le_bohrAddGroupTopology G₁)
        (((le_inducedAddGroupTopology_iff q.toAddMonoidHom (origAddGroupTopology G₁)
            (origAddGroupTopology G₂)).mpr q.continuous).trans
          (inducedAddGroupTopology_mono q.toAddMonoidHom (IsMackeyGroup.le_orig ν₂))))
    (isLocallyQuasiConvex_inf (isLocallyQuasiConvex_bohrAddGroupTopology G₁)
      (isLocallyQuasiConvex_induced q.toAddMonoidHom ν₂.toAddGroupTopology
        ν₂.isLocallyQuasiConvex))

private lemma lcaProdQuotientPhi_toAddGroupTopology (n : ℕ) {L : Type u} [AddCommGroup L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [LocallyCompactSpace L] [T2Space L]
    (K : OpenAddSubgroup L)
    (ν₂ : CompatibleQuasiConvexTopology ((Fin n → ℝ) × (L ⧸ K.toAddSubgroup))) :
    (lcaProdQuotientPhi n K ν₂).toAddGroupTopology =
      bohrAddGroupTopology ((Fin n → ℝ) × L) ⊓ inducedAddGroupTopology
        (lcaProdQuotientMap n K).toAddMonoidHom ν₂.toAddGroupTopology := by
  dsimp only [lcaProdQuotientPhi]
  exact CompatibleQuasiConvexTopology.ofBetween_toAddGroupTopology _ _ _ _ _ _

private lemma lcaProdQuotientPhi_reflect (n : ℕ) {L : Type u} [AddCommGroup L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [LocallyCompactSpace L] [T2Space L]
    (K : OpenAddSubgroup L) [CompactSpace K]
    {ν₂ ν₂' : CompatibleQuasiConvexTopology ((Fin n → ℝ) × (L ⧸ K.toAddSubgroup))}
    (hle : lcaProdQuotientPhi n K ν₂ ≤ lcaProdQuotientPhi n K ν₂') : ν₂ ≤ ν₂' := by
  let G₁ := (Fin n → ℝ) × L; let G₂ := (Fin n → ℝ) × (L ⧸ K.toAddSubgroup)
  let q := lcaProdQuotientMap n K; let ιK := lcaProdSubIncl n K
  have hq_surj : Function.Surjective q := fun ⟨x, y⟩ ↦
    let ⟨l, hl⟩ := QuotientAddGroup.mk_surjective y; ⟨(x, l), Prod.ext rfl hl⟩
  have _ : DiscreteTopology (L ⧸ K.toAddSubgroup) := QuotientAddGroup.discreteTopology K.isOpen
  change ν₂'.toAddGroupTopology ≤ ν₂.toAddGroupTopology
  refine addGroupTopology_le_of_nhds_zero_le fun U₀ hU₀ ↦ ?_
  have hqU₀' : q ⁻¹' U₀ ∈
      @nhds G₁ (lcaProdQuotientPhi n K ν₂').toAddGroupTopology.toTopologicalSpace 0 :=
    @nhds_mono G₁ _ _ 0 (AddGroupTopology.toTopologicalSpace_le.mpr hle) _
      (@nhds_mono G₁ (lcaProdQuotientPhi n K ν₂).toAddGroupTopology.toTopologicalSpace _ 0
        (AddGroupTopology.toTopologicalSpace_le.mpr (by
          rw [lcaProdQuotientPhi_toAddGroupTopology]; exact inf_le_right)) _
        (preimage_mem_nhds_induced q.toAddMonoidHom le_rfl hU₀))
  rw [lcaProdQuotientPhi_toAddGroupTopology] at hqU₀'
  rcases (mem_nhds_zero_inf_iff _ _ _).mp hqU₀' with ⟨U₁, hU₁, U₂, hU₂, hUsub⟩
  rw [bohrAddGroupTopology_toTopologicalSpace, @nhds_induced] at hU₁
  rcases Filter.mem_comap.mp hU₁ with ⟨W₁, hW₁, hW₁_sub⟩
  rw [map_zero, nhds_pi, Filter.mem_pi] at hW₁; rcases hW₁ with ⟨I, hI, u, hu, huW₁⟩
  obtain ⟨B₀, hB₀B, hB₀_open, h0B₀⟩ :=
    mem_nhds_iff.mp ((Filter.biInter_mem hI).mpr fun χ _ ↦ hu χ)
  rw [inducedAddGroupTopology, @nhds_induced, map_zero] at hU₂
  rcases Filter.mem_comap.mp hU₂ with ⟨W, hW_nhds, hW_sub⟩
  have hcomb : (⋂ χ ∈ I, (fun x : G₁ ↦ χ x) ⁻¹' B₀) ∩ q ⁻¹' W ⊆ q ⁻¹' U₀ := fun _ ⟨hx₁, hx₂⟩ ↦
    hUsub ⟨hW₁_sub (huW₁ fun χ hχ ↦
      Set.mem_iInter₂.mp (hB₀B (Set.mem_iInter₂.mp hx₁ χ hχ)) χ hχ), hW_sub hx₂⟩
  let F := hI.toFinset
  let Ψ : G₁ →ₜ+ (F → UnitAddCircle) :=
    { toFun := fun x χ ↦ χ.1 x, map_zero' := by ext; simp, map_add' := fun _ _ ↦ by ext; simp
      continuous_toFun := continuous_pi fun χ ↦ χ.1.continuous }
  let M : AddSubgroup (F → UnitAddCircle) :=
    AddSubgroup.map (Ψ.toAddMonoidHom.comp ιK.toAddMonoidHom) ⊤
  have _ : IsClosed (M : Set (F → UnitAddCircle)) := by
    rw [show (M : Set (F → UnitAddCircle)) = Set.range (fun k : K ↦ Ψ (ιK k)) by ext; simp [M]]
    exact (isCompact_range (Ψ.continuous.comp ιK.continuous)).isClosed
  let QF := (F → UnitAddCircle) ⧸ M; have _ : T1Space QF := QuotientAddGroup.instT1Space
  let g₂ : (L ⧸ K.toAddSubgroup) →+ QF := QuotientAddGroup.lift K.toAddSubgroup
    ((QuotientAddGroup.mk' M).comp (Ψ.toAddMonoidHom.comp (AddMonoidHom.inr (Fin n → ℝ) L)))
    fun l hl ↦ (QuotientAddGroup.eq_zero_iff _).mpr ⟨⟨l, hl⟩, trivial, rfl⟩
  let g : G₂ →+ QF :=
    { toFun := fun p ↦ (QuotientAddGroup.mk (Ψ (p.1, 0)) : QF) + g₂ p.2
      map_zero' := by simp [g₂, show ((0 : Fin n → ℝ), (0 : L)) = 0 from rfl]
      map_add' := fun a b ↦ by
        rw [Prod.fst_add, show ((a.1 + b.1, (0 : L)) : G₁) = (a.1, 0) + (b.1, 0) by simp,
          map_add, QuotientAddGroup.mk_add, Prod.snd_add, map_add]; abel }
  have hg_orig : Continuous g := (QuotientAddGroup.continuous_mk.comp
    (Ψ.continuous.comp (continuous_fst.prodMk continuous_const))).add
    (continuous_of_discreteTopology.comp continuous_snd)
  have hg_comp : ∀ x : G₁, g (q x) = QuotientAddGroup.mk (Ψ x) := fun ⟨x, l⟩ ↦ by
    change (QuotientAddGroup.mk (Ψ (x, 0)) : QF) + QuotientAddGroup.mk (Ψ (0, l)) =
      QuotientAddGroup.mk (Ψ (x, l))
    rw [← QuotientAddGroup.mk_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hg_ν₂' : @Continuous G₂ QF ν₂'.toAddGroupTopology.toTopologicalSpace _ g := by
    let ev := (PointwiseContinuousMap.isInducing_coeFn.comp IsInducing.subtypeVal).comp
      (isEmbedding_evalAddCharacterHom_of_isPrecompact QF).isInducing
    rw [@Topology.IsInducing.continuous_iff G₂ QF _ g _ _
      ν₂'.toAddGroupTopology.toTopologicalSpace _ ev]
    refine @continuous_pi _ _ _ ν₂'.toAddGroupTopology.toTopologicalSpace _ _ fun η ↦ ?_
    let gHom : G₂ →+ UnitAddCircle :=
      { toFun := fun y ↦ η.1 (g y)
        map_zero' := by rw [map_zero, η.2.1]
        map_add' := fun a b ↦ by rw [map_add, η.2.2] }
    exact (ν₂'.compatible_char gHom).mpr (η.1.continuous.comp hg_orig)
  let VQ : Set QF := QuotientAddGroup.mk '' (Set.pi Set.univ fun _ ↦ B₀)
  have hgVQ : g ⁻¹' VQ ∈ @nhds G₂ ν₂'.toAddGroupTopology.toTopologicalSpace 0 :=
    (@Continuous.tendsto G₂ QF ν₂'.toAddGroupTopology.toTopologicalSpace _ g hg_ν₂' 0)
      ((QuotientAddGroup.isOpenMap_coe _
        (isOpen_set_pi Set.finite_univ fun _ _ ↦ hB₀_open)).mem_nhds
        ⟨0, fun _ _ ↦ h0B₀, (map_zero (QuotientAddGroup.mk' M)).trans (map_zero g).symm⟩)
  refine Filter.mem_of_superset (Filter.inter_mem hgVQ hW_nhds) fun y ⟨hy1, hy2⟩ ↦ ?_
  obtain ⟨x, rfl⟩ := hq_surj y; rw [Set.mem_preimage, hg_comp x] at hy1
  rcases hy1 with ⟨b, hb, hmk_eq⟩
  rcases (by rw [sub_eq_neg_add]; exact QuotientAddGroup.eq.mp hmk_eq : Ψ x - b ∈ M) with
    ⟨k, _, hk_eq⟩
  let x' := x - ιK k
  have hx'q : q x' = q x := by
    rw [show x' = x - ιK k from rfl, map_sub,
      show q (ιK k) = 0 from Prod.ext rfl ((QuotientAddGroup.eq_zero_iff k.1).mpr k.2), sub_zero]
  rw [← hx'q]; refine hcomb ⟨Set.mem_iInter₂.mpr fun χ hχ ↦ ?_, by simpa [hx'q] using hy2⟩
  have hΨx' : Ψ x' = b := by rw [map_sub, show Ψ (ιK k) = Ψ x - b from hk_eq]; abel
  change Ψ x' ⟨χ, hI.mem_toFinset.mpr hχ⟩ ∈ B₀; rw [hΨx']; exact hb _ trivial

private lemma lcaProdQuotientPhi_surj (n : ℕ) {L : Type u} [AddCommGroup L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [LocallyCompactSpace L] [T2Space L]
    (K : OpenAddSubgroup L) [CompactSpace K]
    (ν₁ : CompatibleQuasiConvexTopology ((Fin n → ℝ) × L)) :
    ∃ ν₂, lcaProdQuotientPhi n K ν₂ = ν₁ := by
  let G₁ := (Fin n → ℝ) × L; let G₂ := (Fin n → ℝ) × (L ⧸ K.toAddSubgroup)
  let q := lcaProdQuotientMap n K; let ιK := lcaProdSubIncl n K
  have _ : DiscreteTopology (L ⧸ K.toAddSubgroup) := QuotientAddGroup.discreteTopology K.isOpen
  have _ : IsLocallyQuasiConvex G₁ := IsLocallyQuasiConvex.of_locallyCompactSpace G₁
  have _ : IsLocallyQuasiConvex G₂ := IsLocallyQuasiConvex.of_locallyCompactSpace G₂
  have _ : IsMackeyGroup G₁ := IsMackeyGroup.of_locallyCompactSpace G₁
  have hq_open : IsOpenMap q := IsOpenMap.prodMap IsOpenMap.id QuotientAddGroup.isOpenMap_coe
  let S_of : Set G₁ → Set (G₂ →+ UnitAddCircle) := fun V ↦
    {η : G₂ →+ UnitAddCircle | Continuous η ∧ ∀ y ∈ q '' V, η y ∈ UnitAddCircle.polarBall}
  let idx := {V : Set G₁ // V ∈ @nhds G₁ ν₁.toAddGroupTopology.toTopologicalSpace 0}
  have hS : ∀ V : idx, algPrepolar (S_of V.1) ∈ 𝓝 (0 : G₂) := fun V ↦ by
    obtain ⟨W, hWV, hW_open, h0W⟩ := mem_nhds_iff.mp (@nhds_mono G₁ _ _ 0
      (AddGroupTopology.toTopologicalSpace_le.mpr (IsMackeyGroup.le_orig ν₁)) _ V.2)
    exact Filter.mem_of_superset ((hq_open W hW_open).mem_nhds ⟨0, h0W, map_zero q⟩)
      fun y ⟨w, hwW, hwq⟩ η hη ↦ hη.2 y ⟨w, hWV hwW, hwq⟩
  let ν₂ := bohrInfUniformChar (H := G₂) (fun V : idx ↦ S_of V.1) hS
  refine ⟨ν₂, CompatibleQuasiConvexTopology.ext_toAddGroupTopology (le_antisymm ?_ ?_)⟩
  · rw [lcaProdQuotientPhi_toAddGroupTopology]
    refine addGroupTopology_le_of_nhds_zero_le fun U₀ hU₀ ↦ ?_
    obtain ⟨U, hU_nhds, hUU₀, hUqc⟩ := exists_quasiConvex_nhds_subset ν₁ hU₀
    let V : Set G₁ := ⋂ j ∈ Finset.Icc 1 4, (fun x : G₁ ↦ j • x) ⁻¹' U
    have hV_nhds := biInter_nsmul_preimage_mem_nhds ν₁.toAddGroupTopology hU_nhds 4
    let EU : Set (G₁ →ₜ+ UnitAddCircle) := {χ | ∀ u ∈ U, χ u ∈ UnitAddCircle.polarBall}
    let EK : Set (K →ₜ+ UnitAddCircle) := (fun χ : G₁ →ₜ+ UnitAddCircle ↦ χ.comp ιK) '' EU
    have hEK_fin : EK.Finite := finite_of_isCompact_pointwise_of_compactSpace EK
      (isCompact_precomp_pointwise (isCompact_homPolar_of_compatible ν₁ hU_nhds) ιK)
    classical
    let F_K := hEK_fin.toFinset
    choose lift_char hlift_mem hlift_eq using fun (ψ : F_K) ↦
      (hEK_fin.mem_toFinset.mp ψ.2 : ψ.1 ∈ EK)
    let B₁ : Set G₁ := ⋂ χ₀ ∈ Finset.univ.image lift_char,
      (fun x : G₁ ↦ χ₀ x) ⁻¹' {t : UnitAddCircle | ‖t‖ ≤ 1 / 8}
    have hB₁_nhds : B₁ ∈ @nhds G₁ (bohrAddGroupTopology G₁).toTopologicalSpace 0 :=
      (Filter.biInter_finset_mem _).mpr fun χ₀ _ ↦
        (@Continuous.tendsto G₁ UnitAddCircle (bohrAddGroupTopology G₁).toTopologicalSpace _ χ₀
          ((continuous_char_bohrAddGroupTopology_iff G₁ χ₀.toAddMonoidHom).mpr χ₀.continuous) 0)
          (by simpa using UnitAddCircle.nhds_zero_hasBasis_norm_le.mem_of_mem (by norm_num))
    have hB₂_nhds : q ⁻¹' (uniformCharBall (S_of V) 2) ∈ @nhds G₁
        (inducedAddGroupTopology q.toAddMonoidHom ν₂.toAddGroupTopology).toTopologicalSpace 0 :=
      preimage_mem_nhds_induced q.toAddMonoidHom (by
        rw [bohrInfUniformChar_toAddGroupTopology]
        exact inf_le_right.trans
          (iInf_le (fun W : idx ↦ uniformCharTopology (S_of W.1)) ⟨V, hV_nhds⟩))
        ((mem_nhds_zero_uniformCharTopology_iff _ _).mpr ⟨2, by omega, Subset.rfl⟩)
    refine Filter.mem_of_superset
      ((mem_nhds_zero_inf_iff _ _ _).mpr ⟨B₁, hB₁_nhds, _, hB₂_nhds, Subset.rfl⟩)
      fun x ⟨hx1, hx2⟩ ↦ hUU₀ ?_
    rw [← hUqc, @mem_prepolar_iff G₁ _ ν₁.toAddGroupTopology.toTopologicalSpace]; intro ψ hψ
    let χ : G₁ →ₜ+ UnitAddCircle :=
      mkChar inferInstance (charHom ψ) ((ν₁.compatible_char (charHom ψ)).mp (charCont ψ))
    have hcomp_mem : χ.comp ιK ∈ F_K := hEK_fin.mem_toFinset.mpr ⟨χ, hψ, rfl⟩
    let χ₀ := lift_char ⟨χ.comp ιK, hcomp_mem⟩
    let η₂ : (L ⧸ K.toAddSubgroup) →+ UnitAddCircle := QuotientAddGroup.lift K.toAddSubgroup
      ((χ.toAddMonoidHom - χ₀.toAddMonoidHom).comp (AddMonoidHom.inr (Fin n → ℝ) L))
      fun l hl ↦ by
        have heq : χ₀ (0, l) = χ (0, l) :=
          DFunLike.congr_fun (hlift_eq ⟨χ.comp ιK, hcomp_mem⟩) ⟨l, hl⟩
        change χ (0, l) - χ₀ (0, l) = 0; rw [heq, sub_self]
    let η : G₂ →+ UnitAddCircle :=
      { toFun := fun p ↦ (χ (p.1, 0) - χ₀ (p.1, 0)) + η₂ p.2
        map_zero' := by simp [η₂, show ((0 : Fin n → ℝ), (0 : L)) = 0 from rfl]
        map_add' := fun a b ↦ by
          rw [Prod.fst_add, Prod.snd_add, ← add_zero (0 : L), ← Prod.mk_add_mk, map_add, map_add,
            map_add]; abel_nf }
    have hη_q : ∀ z : G₁, η (q z) = χ z - χ₀ z := fun ⟨a, l⟩ ↦ by
      change (χ (a, 0) - χ₀ (a, 0)) + (χ (0, l) - χ₀ (0, l)) = χ (a, l) - χ₀ (a, l)
      rw [show (a, l) = (a, (0 : L)) + ((0 : Fin n → ℝ), l) by simp, map_add, map_add]; abel
    have hη_mem : η ∈ S_of V :=
      ⟨((χ.continuous.comp (continuous_fst.prodMk continuous_const)).sub
          (χ₀.continuous.comp (continuous_fst.prodMk continuous_const))).add
          (continuous_of_discreteTopology.comp continuous_snd),
        by
          rintro _ ⟨v, hv, rfl⟩; rw [hη_q v, UnitAddCircle.mem_polarBall_iff]
          have hbd : ∀ φ ∈ EU, ‖φ v‖ ≤ 1 / 16 := fun φ hφ ↦ by
            have h4 := (UnitAddCircle.forall_nsmul_mem_polarBall_iff (by norm_num : 1 ≤ 4)).mp
              fun j hj ↦ by
                rw [← φ.toAddMonoidHom.map_nsmul]; exact hφ (j • v) (Set.mem_iInter₂.mp hv j hj)
            norm_num at h4; exact h4
          exact (norm_sub_le _ _).trans ((add_le_add (hbd χ hψ) (hbd χ₀ (hlift_mem _))).trans
            (by norm_num))⟩
    have h1 : ‖χ₀ x‖ ≤ 1 / 8 :=
      Set.mem_iInter₂.mp hx1 χ₀ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have h2 : ‖χ x - χ₀ x‖ ≤ 1 / 8 := by
      have h := hx2 η hη_mem; rw [hη_q x] at h; norm_num at h; exact h
    change χ x ∈ UnitAddCircle.polarBall
    rw [UnitAddCircle.mem_polarBall_iff, ← add_sub_cancel (χ₀ x) (χ x)]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (by norm_num))
  · rw [lcaProdQuotientPhi_toAddGroupTopology]
    refine le_inf (CompatibleQuasiConvexTopology.le_iff_addGroupTopology_ge.mp
      (bot_le : CompatibleQuasiConvexTopology.bohr G₁ ≤ ν₁)) ?_
    rw [le_inducedAddGroupTopology_iff, bohrInfUniformChar_toAddGroupTopology]
    exact continuous_into_bohrInfUniformChar ν₁ q (fun V : idx ↦ S_of V.1)
      fun V ↦ Filter.mem_of_superset V.2 fun x hx η hη ↦ hη.2 (q x) ⟨x, hx, rfl⟩

/-- **Außenhofer–Dikranjan quotient reduction (Step 1)**: for a locally compact Hausdorff
abelian group `L` with a compact open subgroup `K`, the compatible locally quasi-convex
topologies on `(Fin n → ℝ) × L` are order-isomorphic to those on
`(Fin n → ℝ) × (L ⧸ K.toAddSubgroup)`. -/
def lcaProdQuotientOrderIso (n : ℕ) {L : Type u} [AddCommGroup L] [TopologicalSpace L]
    [IsTopologicalAddGroup L] [LocallyCompactSpace L] [T2Space L]
    (K : OpenAddSubgroup L) [CompactSpace K] :
    CompatibleQuasiConvexTopology ((Fin n → ℝ) × L) ≃o
      CompatibleQuasiConvexTopology ((Fin n → ℝ) × (L ⧸ K.toAddSubgroup)) :=
  (orderIsoOfMonoReflectSurj (lcaProdQuotientPhi n K)
    (fun _ _ hle ↦ by
      change (lcaProdQuotientPhi n K _).toAddGroupTopology ≤
        (lcaProdQuotientPhi n K _).toAddGroupTopology
      rw [lcaProdQuotientPhi_toAddGroupTopology, lcaProdQuotientPhi_toAddGroupTopology]
      exact inf_le_inf_left _ (inducedAddGroupTopology_mono _ hle))
    (fun _ _ hle ↦ lcaProdQuotientPhi_reflect n K hle)
    (lcaProdQuotientPhi_surj n K)).symm

private def realProdDiscreteExtChar (n : ℕ) {D₀ : Type u} [AddCommGroup D₀]
    [TopologicalSpace D₀] [DiscreteTopology D₀]
    (χ : ((Fin n → ℤ) × D₀) →+ UnitAddCircle) : ((Fin n → ℝ) × D₀) →ₜ+ UnitAddCircle :=
  let r : Fin n → ℝ := fun i ↦ (AddCircle.equivIco (1 : ℝ) (-1 / 2) (χ (Pi.single i 1, 0))).1
  { toFun := fun p ↦ ((∑ i : Fin n, r i * p.1 i : ℝ) : UnitAddCircle) + χ (0, p.2)
    map_zero' := by simp [show ((0 : Fin n → ℤ), (0 : D₀)) = 0 from rfl]
    map_add' := fun a b ↦ by
      have h1 : (∑ i : Fin n, r i * (a.1 + b.1) i) =
          (∑ i : Fin n, r i * a.1 i) + ∑ i : Fin n, r i * b.1 i := by
        simp [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      have h2 : ((0 : Fin n → ℤ), a.2 + b.2) =
          ((0 : Fin n → ℤ), a.2) + ((0 : Fin n → ℤ), b.2) := by simp
      rw [Prod.fst_add, Prod.snd_add, h1, AddCircle.coe_add, h2, map_add]; abel
    continuous_toFun := ((AddCircle.continuous_mk' (1 : ℝ)).comp
      (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul ((continuous_apply i).comp continuous_fst))).add
      ((continuous_of_discreteTopology (f := fun d : D₀ ↦ χ (0, d))).comp continuous_snd) }

private def realProdDiscreteIncl (n : ℕ) (D₀ : Type u) [AddCommGroup D₀]
    [TopologicalSpace D₀] [DiscreteTopology D₀] : ((Fin n → ℤ) × D₀) →ₜ+ ((Fin n → ℝ) × D₀) :=
  { toFun := fun p ↦ (fun i ↦ (p.1 i : ℝ), p.2), map_zero' := by ext <;> simp
    map_add' := fun _ _ ↦ by ext <;> simp, continuous_toFun := continuous_of_discreteTopology }

private lemma realProdDiscrete_ext_comp (n : ℕ) {D₀ : Type u} [AddCommGroup D₀]
    [TopologicalSpace D₀] [DiscreteTopology D₀]
    (χ : ((Fin n → ℤ) × D₀) →+ UnitAddCircle) (p : (Fin n → ℤ) × D₀) :
    realProdDiscreteExtChar n χ (realProdDiscreteIncl n D₀ p) = χ p := by
  rcases p with ⟨k, d⟩
  let r : Fin n → ℝ := fun i ↦ (AddCircle.equivIco (1 : ℝ) (-1 / 2) (χ (Pi.single i 1, 0))).1
  have hterm : ∀ i : Fin n, ((r i * (k i : ℝ) : ℝ) : UnitAddCircle) =
      χ (Pi.single i (k i), (0 : D₀)) := fun i ↦ by
    have hcoe : (r i : UnitAddCircle) = χ (Pi.single i 1, 0) :=
      AddCircle.coe_equivIco (p := (1 : ℝ)) (a := -1 / 2)
    rw [show ((r i * (k i : ℝ) : ℝ) : UnitAddCircle) = k i • (r i : UnitAddCircle) by
        rw [mul_comm, ← zsmul_eq_mul, AddCircle.coe_zsmul], hcoe, ← map_zsmul]
    congr 1; ext j <;> simp [Pi.single_apply]
  have hsum_k : (∑ i : Fin n, (Pi.single i (k i), (0 : D₀))) = (k, (0 : D₀)) := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  change ((∑ i : Fin n, r i * (k i : ℝ) : ℝ) : UnitAddCircle) + χ (0, d) = χ (k, d)
  rw [show ((∑ i : Fin n, r i * (k i : ℝ) : ℝ) : UnitAddCircle) =
      ∑ i : Fin n, ((r i * (k i : ℝ) : ℝ) : UnitAddCircle) from
    map_sum (QuotientAddGroup.mk' _) _ _]
  simp_rw [hterm]; rw [← map_sum, hsum_k, ← map_add]; congr 1; simp

private lemma realProdDiscrete_ext_bound (n : ℕ) {D₀ : Type u} [AddCommGroup D₀]
    [TopologicalSpace D₀] [DiscreteTopology D₀]
    (χ : ((Fin n → ℤ) × D₀) →+ UnitAddCircle) (x : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1 / (2 * ((n : ℝ) + 1))) :
    realProdDiscreteExtChar n χ (x, 0) ∈ UnitAddCircle.polarBall := by
  let r : Fin n → ℝ := fun i ↦ (AddCircle.equivIco (1 : ℝ) (-1 / 2) (χ (Pi.single i 1, 0))).1
  have hsum_abs : |∑ i : Fin n, r i * x i| ≤ 1 / 4 := by
    calc |∑ i : Fin n, r i * x i| ≤ ∑ i : Fin n, |r i * x i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |r i| * |x i| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ _i : Fin n, (1 / 2 : ℝ) * (1 / (2 * ((n : ℝ) + 1))) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul (by
            have hy := (AddCircle.equivIco (1 : ℝ) (-1 / 2) (χ (Pi.single i 1, 0))).2
            exact abs_le.mpr ⟨by linarith only [hy.1], by linarith only [hy.2]⟩)
            (hx i) (abs_nonneg _) (by positivity)
      _ = (n : ℝ) / (4 * ((n : ℝ) + 1)) := by simp; field_simp; ring
      _ ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  change ‖((∑ i : Fin n, r i * x i : ℝ) : UnitAddCircle) + χ (0, 0)‖ ≤ 1 / 4
  rw [show χ ((0 : Fin n → ℤ), (0 : D₀)) = 0 from map_zero χ, add_zero,
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
      (by simpa using hsum_abs.trans (by norm_num))]
  exact hsum_abs

private def realProdDiscretePsi (n : ℕ) (D₀ : Type u) [AddCommGroup D₀]
    [TopologicalSpace D₀] [DiscreteTopology D₀]
    (ν : CompatibleQuasiConvexTopology ((Fin n → ℝ) × D₀)) :
    CompatibleQuasiConvexTopology ((Fin n → ℤ) × D₀) :=
  let G : Type u := (Fin n → ℝ) × D₀; let D : Type u := (Fin n → ℤ) × D₀
  let ι := realProdDiscreteIncl n D₀
  let μ := inducedAddGroupTopology ι.toAddMonoidHom ν.toAddGroupTopology
  ⟨μ, t2Space_induced ι.toAddMonoidHom (fun ⟨_, _⟩ ⟨_, _⟩ h ↦
      Prod.ext (funext fun i ↦ Int.cast_injective (congrFun (Prod.mk.inj h).1 i))
        (Prod.mk.inj h).2) ν.toAddGroupTopology ν.t2Space,
    isLocallyQuasiConvex_induced ι.toAddMonoidHom ν.toAddGroupTopology ν.isLocallyQuasiConvex,
    fun χ ↦ ⟨fun _ ↦ continuous_of_discreteTopology, fun _ ↦ by
      rw [show (χ : D → UnitAddCircle) = (realProdDiscreteExtChar n χ) ∘ ι from
        funext fun p ↦ (realProdDiscrete_ext_comp n χ p).symm]
      exact @Continuous.comp D G UnitAddCircle μ.toTopologicalSpace
        ν.toAddGroupTopology.toTopologicalSpace _ ι (realProdDiscreteExtChar n χ)
        ((ν.compatible_char (realProdDiscreteExtChar n χ).toAddMonoidHom).mpr
          (realProdDiscreteExtChar n χ).continuous)
        (@continuous_induced_dom D G ι ν.toAddGroupTopology.toTopologicalSpace)⟩⟩

private lemma realProdDiscretePsi_reflect (n : ℕ) (D₀ : Type u) [AddCommGroup D₀]
    [TopologicalSpace D₀] [DiscreteTopology D₀]
    {ν ν' : CompatibleQuasiConvexTopology ((Fin n → ℝ) × D₀)}
    (hle : realProdDiscretePsi n D₀ ν ≤ realProdDiscretePsi n D₀ ν') : ν ≤ ν' := by
  let G : Type u := (Fin n → ℝ) × D₀; let D : Type u := (Fin n → ℤ) × D₀
  let ι := realProdDiscreteIncl n D₀
  have _ : LocallyCompactSpace D₀ := locallyCompactSpace_of_discrete
  have _ : IsMackeyGroup G := IsMackeyGroup.of_locallyCompactSpace G
  change ν'.toAddGroupTopology ≤ ν.toAddGroupTopology
  refine addGroupTopology_le_of_nhds_zero_le fun U hU ↦ ?_
  obtain ⟨U₁, hU₁_nhds, _, _, hU₁_add⟩ :=
    exists_nhds_zero_add_subset_addGroup ν.toAddGroupTopology hU
  have hιU₁' : ι ⁻¹' U₁ ∈
      @nhds D (realProdDiscretePsi n D₀ ν').toAddGroupTopology.toTopologicalSpace 0 :=
    @nhds_mono D _ _ 0 (AddGroupTopology.toTopologicalSpace_le.mpr hle) _
      (preimage_mem_nhds_induced ι.toAddMonoidHom le_rfl hU₁_nhds)
  rw [show (realProdDiscretePsi n D₀ ν').toAddGroupTopology =
      inducedAddGroupTopology ι.toAddMonoidHom ν'.toAddGroupTopology from rfl,
    inducedAddGroupTopology, @nhds_induced, map_zero] at hιU₁'
  rcases Filter.mem_comap.mp hιU₁' with ⟨W, hW_nhds, hW_sub⟩
  obtain ⟨W₁, hW₁_nhds, _, _, hW₁_add⟩ :=
    exists_nhds_zero_add_subset_addGroup ν'.toAddGroupTopology hW_nhds
  let j : (Fin n → ℝ) → G := fun x ↦ (x, 0)
  have hj_cont : Continuous j := continuous_id.prodMk continuous_const
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp <| Filter.inter_mem
    ((@Continuous.tendsto (Fin n → ℝ) G _ ν.toAddGroupTopology.toTopologicalSpace j
      (@Continuous.comp (Fin n → ℝ) G G _ _ ν.toAddGroupTopology.toTopologicalSpace j id
        ((IsMackeyGroup.le_orig_iff_continuous_id ν).mp (IsMackeyGroup.le_orig ν)) hj_cont) 0)
      (by change U₁ ∈ @nhds G ν.toAddGroupTopology.toTopologicalSpace 0; exact hU₁_nhds))
    ((@Continuous.tendsto (Fin n → ℝ) G _ ν'.toAddGroupTopology.toTopologicalSpace j
      (@Continuous.comp (Fin n → ℝ) G G _ _ ν'.toAddGroupTopology.toTopologicalSpace j id
        ((IsMackeyGroup.le_orig_iff_continuous_id ν').mp (IsMackeyGroup.le_orig ν')) hj_cont) 0)
      (by change W₁ ∈ @nhds G ν'.toAddGroupTopology.toTopologicalSpace 0; exact hW₁_nhds))
  let η : ℝ := min δ (1 / 4)
  let π : Fin n → (G →ₜ+ UnitAddCircle) := fun i ↦
    { toFun := fun p ↦ (p.1 i : UnitAddCircle), map_zero' := by simp
      map_add' := fun a b ↦ by rw [Prod.fst_add, Pi.add_apply, AddCircle.coe_add]
      continuous_toFun := (AddCircle.continuous_mk' (1 : ℝ)).comp
        ((continuous_apply i).comp continuous_fst) }
  have hBη_nhds : (⋂ i : Fin n, (fun p : G ↦ ‖π i p‖) ⁻¹' Set.Iic η) ∈
      @nhds G ν'.toAddGroupTopology.toTopologicalSpace 0 := Filter.iInter_mem.mpr fun i ↦
    (@Continuous.tendsto G ℝ ν'.toAddGroupTopology.toTopologicalSpace _ _
      (@Continuous.comp G UnitAddCircle ℝ ν'.toAddGroupTopology.toTopologicalSpace _ _ (π i) norm
        continuous_norm ((ν'.compatible_char (π i).toAddMonoidHom).mpr (π i).continuous)) 0)
      (by simpa [η] using Iic_mem_nhds (lt_min hδ_pos (by norm_num : (0 : ℝ) < 1 / 4)))
  refine Filter.mem_of_superset (Filter.inter_mem hW₁_nhds hBη_nhds) fun ⟨x, d⟩ ⟨hxdW₁, hxdB⟩ ↦ ?_
  let k : Fin n → ℤ := fun i ↦ round (x i); let r : Fin n → ℝ := fun i ↦ x i - (k i : ℝ)
  have hr_ball : r ∈ Metric.closedBall (0 : Fin n → ℝ) δ := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hδ_pos.le]; intro i
    have hi := Set.mem_iInter.mp hxdB i; change ‖(x i : UnitAddCircle)‖ ≤ η at hi
    rw [UnitAddCircle.norm_eq] at hi; exact hi.trans (min_le_left _ _)
  have hkd_W : ι (k, d) ∈ W := by
    rw [show ι (k, d) = (x, d) + (-r, (0 : D₀)) by
      change (fun i ↦ (k i : ℝ), d) = _; ext i <;> simp [r, k]]
    exact hW₁_add _ hxdW₁ _ (hδ_sub (by
      simpa [Metric.mem_closedBall, dist_zero_right, norm_neg] using hr_ball)).2
  rw [show (x, d) = ((fun i ↦ (k i : ℝ)), d) + (r, (0 : D₀)) by ext i <;> simp [r]]
  exact hU₁_add _ (hW_sub hkd_W) _ (hδ_sub hr_ball).1

private lemma realProdDiscretePsi_surj (n : ℕ) (D₀ : Type u) [AddCommGroup D₀]
    [TopologicalSpace D₀] [DiscreteTopology D₀]
    (μ : CompatibleQuasiConvexTopology ((Fin n → ℤ) × D₀)) :
    ∃ ν, realProdDiscretePsi n D₀ ν = μ := by
  let G : Type u := (Fin n → ℝ) × D₀; let D : Type u := (Fin n → ℤ) × D₀
  let ι := realProdDiscreteIncl n D₀
  have _ : LocallyCompactSpace D₀ := locallyCompactSpace_of_discrete
  have _ : IsLocallyQuasiConvex G := IsLocallyQuasiConvex.of_locallyCompactSpace G
  let S_of : Set D → Set (G →+ UnitAddCircle) := fun U ↦
    (fun χ : D →+ UnitAddCircle ↦ (realProdDiscreteExtChar n χ).toAddMonoidHom) ''
      {χ : D →+ UnitAddCircle | ∀ u ∈ U, χ u ∈ UnitAddCircle.polarBall}
  let idx := {U : Set D // U ∈ @nhds D μ.toAddGroupTopology.toTopologicalSpace 0}
  have hS : ∀ U : idx, algPrepolar (S_of U.1) ∈ 𝓝 (0 : G) := fun U ↦ by
    have hW₀ : Metric.closedBall (0 : Fin n → ℝ) (1 / (2 * ((n : ℝ) + 1))) ×ˢ {(0 : D₀)} ∈
        𝓝 (0 : G) := by
      rw [show (0 : G) = (0, 0) from rfl, nhds_prod_eq]
      exact Filter.prod_mem_prod (Metric.closedBall_mem_nhds 0 (by positivity))
        ((isOpen_discrete _).mem_nhds rfl)
    refine Filter.mem_of_superset hW₀ ?_; rintro ⟨x, d⟩ ⟨hx, rfl⟩ _ ⟨χ, _, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact realProdDiscrete_ext_bound n χ x fun i ↦ (norm_le_pi_norm x i).trans hx
  let ν := bohrInfUniformChar (H := G) (fun U : idx ↦ S_of U.1) hS
  refine ⟨ν, CompatibleQuasiConvexTopology.ext_toAddGroupTopology (le_antisymm ?_ ?_)⟩
  · rw [show (realProdDiscretePsi n D₀ ν).toAddGroupTopology =
        inducedAddGroupTopology ι.toAddMonoidHom ν.toAddGroupTopology from rfl]
    refine addGroupTopology_le_of_nhds_zero_le fun U₀ hU₀ ↦ ?_
    obtain ⟨U, hU_nhds, hUU₀, hUqc⟩ := exists_quasiConvex_nhds_subset μ hU₀
    have hpre_mem : ι ⁻¹' (uniformCharBall (S_of U) 1) ∈ @nhds D
        (inducedAddGroupTopology ι.toAddMonoidHom ν.toAddGroupTopology).toTopologicalSpace 0 :=
      preimage_mem_nhds_induced ι.toAddMonoidHom (by
        rw [bohrInfUniformChar_toAddGroupTopology]
        exact inf_le_right.trans
          (iInf_le (fun W : idx ↦ uniformCharTopology (S_of W.1)) ⟨U, hU_nhds⟩))
        ((mem_nhds_zero_uniformCharTopology_iff _ _).mpr ⟨1, le_rfl, Subset.rfl⟩)
    refine Filter.mem_of_superset hpre_mem fun p hp ↦ hUU₀ ?_
    rw [← hUqc, @mem_prepolar_iff D _ μ.toAddGroupTopology.toTopologicalSpace]; intro χ hχ
    have hmem := (mem_uniformCharBall_iff _ _ _).mp hp
      (realProdDiscreteExtChar n (charHom χ)).toAddMonoidHom ⟨charHom χ, hχ, rfl⟩
    change ‖realProdDiscreteExtChar n (charHom χ) (ι p)‖ ≤ 1 / (4 * (1 : ℕ)) at hmem
    dsimp only [ι] at hmem; rw [realProdDiscrete_ext_comp] at hmem
    change (charHom χ) p ∈ UnitAddCircle.polarBall
    simpa [UnitAddCircle.mem_polarBall_iff] using hmem
  · rw [show (realProdDiscretePsi n D₀ ν).toAddGroupTopology =
        inducedAddGroupTopology ι.toAddMonoidHom ν.toAddGroupTopology from rfl,
      le_inducedAddGroupTopology_iff, bohrInfUniformChar_toAddGroupTopology]
    refine continuous_into_bohrInfUniformChar μ ι (fun U : idx ↦ S_of U.1) fun U ↦
      Filter.mem_of_superset U.2 ?_
    rintro p hp _ ⟨χ, hχ, rfl⟩
    change realProdDiscreteExtChar n χ (ι p) ∈ UnitAddCircle.polarBall
    dsimp only [ι]; rw [realProdDiscrete_ext_comp]; exact hχ p hp

/-- **Außenhofer–Dikranjan real-to-integer reduction (Step 2)**: for every `n : ℕ` and discrete
abelian group `D₀`, restriction along `(Fin n → ℤ) × D₀ ↪ (Fin n → ℝ) × D₀` induces an order
isomorphism `CompatibleQuasiConvexTopology ((Fin n → ℝ) × D₀) ≃o
CompatibleQuasiConvexTopology ((Fin n → ℤ) × D₀)`. -/
def realProdDiscreteOrderIso (n : ℕ) (D₀ : Type u) [AddCommGroup D₀]
    [TopologicalSpace D₀] [DiscreteTopology D₀] :
    CompatibleQuasiConvexTopology ((Fin n → ℝ) × D₀) ≃o
      CompatibleQuasiConvexTopology ((Fin n → ℤ) × D₀) :=
  orderIsoOfMonoReflectSurj (realProdDiscretePsi n D₀)
    (fun _ _ hle ↦ inducedAddGroupTopology_mono _ hle)
    (fun _ _ hle ↦ realProdDiscretePsi_reflect n D₀ hle) (realProdDiscretePsi_surj n D₀)

/-- **Außenhofer–Dikranjan discrete reduction for product-split LCA groups**:
`CompatibleQuasiConvexTopology ((Fin n → ℝ) × L) ≃o
CompatibleQuasiConvexTopology ((Fin n → ℤ) × (L ⧸ K.toAddSubgroup))`. -/
def lcaCompatibleOrderIsoDiscreteProd (n : ℕ) {L : Type u} [AddCommGroup L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [LocallyCompactSpace L] [T2Space L]
    (K : OpenAddSubgroup L) [CompactSpace K] :
    CompatibleQuasiConvexTopology ((Fin n → ℝ) × L) ≃o
      CompatibleQuasiConvexTopology ((Fin n → ℤ) × (L ⧸ K.toAddSubgroup)) :=
  have _ : DiscreteTopology (L ⧸ K.toAddSubgroup) := QuotientAddGroup.discreteTopology K.isOpen
  (lcaProdQuotientOrderIso n K).trans (realProdDiscreteOrderIso n (L ⧸ K.toAddSubgroup))

/-- **Außenhofer–Dikranjan (2020, Thm. C) discrete reduction theorem**: for every locally compact
Hausdorff abelian topological group `G`, there exists a discrete abelian topological group `D`
such that `CompatibleQuasiConvexTopology G ≃o CompatibleQuasiConvexTopology D`. -/
theorem exists_orderIso_discrete_of_locallyCompactSpace (G : Type u) [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] :
    ∃ (D : Type u) (_ : AddCommGroup D) (_ : TopologicalSpace D) (_ : DiscreteTopology D)
      (_ : IsTopologicalAddGroup D),
      Nonempty (CompatibleQuasiConvexTopology G ≃o CompatibleQuasiConvexTopology D) := by
  obtain ⟨n, H, K, hH_closed, _, ⟨e⟩⟩ := TopologicalAddGroup.exists_vectorSplitting G
  have _ : LocallyCompactSpace H := hH_closed.locallyCompactSpace
  have _ : DiscreteTopology (H ⧸ K.toAddSubgroup) := QuotientAddGroup.discreteTopology K.isOpen
  exact ⟨(Fin n → ℤ) × (H ⧸ K.toAddSubgroup), inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨(CompatibleQuasiConvexTopology.congrOfContinuousAddEquiv e).trans
      (lcaCompatibleOrderIsoDiscreteProd n K)⟩⟩

end DiscreteReduction

end TopologicalAddGroup
end
