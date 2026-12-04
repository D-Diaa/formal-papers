module

public import PaperLib.Topology.Algebra.Group.LocallyQuasiConvex
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

import PaperLib.Topology.Algebra.Group.VectorSplitting
import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian
import PaperLib.Topology.Compactness.CorsonSigma
import PaperLib.Topology.Instances.AddCircle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Mackey Groups and Locally Compact Abelian Rigidity

This module develops Mackey topological abelian groups under standard Lean axioms:

1. **The Mackey property and order-top structure** (`TopologicalAddGroup.IsMackeyGroup`,
   `IsMackeyGroup.instOrderTop`): every compatible locally quasi-convex Hausdorff topology on
   an abelian topological group `G` is coarser than the original topology of `G`.
2. **Chasco–Martín-Peinador–Tarieladze (1999) Mackey theorem**: every pointwise-compact set of
   continuous characters on a completely metrizable abelian topological group is equicontinuous
   (`isEquicontinuous_of_isCompact_pointwise`), and consequently every completely metrizable
   locally quasi-convex abelian group is a Mackey group
   (`IsMackeyGroup.of_isCompletelyMetrizableSpace`).
3. **Varopoulos (1964) Mackey theorem for locally compact abelian groups**: every
   pointwise-compact set of continuous characters on a compact Hausdorff abelian group is finite
   (`finite_of_isCompact_pointwise_of_compactSpace`); via Pontryagin–van Kampen vector
   splitting, every locally compact Hausdorff abelian group is locally quasi-convex
   (`IsLocallyQuasiConvex.of_locallyCompactSpace`) and a Mackey group
   (`IsMackeyGroup.of_locallyCompactSpace`).
-/

public section
noncomputable section

open Filter Function Set Topology
open scoped Pointwise

universe u v

namespace TopologicalAddGroup

/-! ### 1. Mackey Abelian Groups and `OrderTop` API -/

/-- A topological abelian group `(G, τ)` is a **Mackey group** if every compatible locally
quasi-convex Hausdorff group topology `ν` on `G` is coarser than `τ` (i.e.
`origAddGroupTopology G ≤ ν.toAddGroupTopology`). -/
@[mk_iff]
class IsMackeyGroup (G : Type u) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] : Prop where
  /-- Every compatible locally quasi-convex Hausdorff topology is coarser than the original. -/
  le_orig : ∀ ν : CompatibleQuasiConvexTopology G,
    ν.toAddGroupTopology ≥ origAddGroupTopology G

section IsMackeyGroupOrderAPI

variable {G : Type u} [AddCommGroup G] [tG : TopologicalSpace G] [IsTopologicalAddGroup G]

/-- Characterization of the Mackey condition in terms of continuity of `id` into `ν`. -/
theorem IsMackeyGroup.le_orig_iff_continuous_id (ν : CompatibleQuasiConvexTopology G) :
    ν.toAddGroupTopology ≥ origAddGroupTopology G ↔
      @Continuous G G tG ν.toAddGroupTopology.toTopologicalSpace id := by
  change origAddGroupTopology G ≤ ν.toAddGroupTopology ↔ _
  rw [← AddGroupTopology.toTopologicalSpace_le, origAddGroupTopology_toTopologicalSpace,
    @continuous_id_iff_le G tG ν.toAddGroupTopology.toTopologicalSpace]

/-- In a Hausdorff locally quasi-convex Mackey group, every compatible topology lies below
`CompatibleQuasiConvexTopology.orig G`. -/
theorem IsMackeyGroup.le_orig_compatible (ν : CompatibleQuasiConvexTopology G)
    [T2Space G] [IsLocallyQuasiConvex G] [hM : IsMackeyGroup G] :
    ν ≤ CompatibleQuasiConvexTopology.orig G :=
  CompatibleQuasiConvexTopology.le_iff_addGroupTopology_ge.mpr (hM.le_orig ν)

/-- Constructor for `IsMackeyGroup G` from `∀ ν, ν ≤ CompatibleQuasiConvexTopology.orig G`. -/
theorem IsMackeyGroup.of_forall_le_orig [T2Space G] [IsLocallyQuasiConvex G]
    (h : ∀ ν : CompatibleQuasiConvexTopology G, ν ≤ CompatibleQuasiConvexTopology.orig G) :
    IsMackeyGroup G :=
  ⟨fun ν ↦ CompatibleQuasiConvexTopology.le_iff_addGroupTopology_ge.mp (h ν)⟩

/-- Characterization of `IsMackeyGroup G` on Hausdorff locally quasi-convex groups via
`CompatibleQuasiConvexTopology.orig G`. -/
theorem IsMackeyGroup.isMackeyGroup_iff_forall_le_orig [T2Space G] [IsLocallyQuasiConvex G] :
    IsMackeyGroup G ↔
      ∀ ν : CompatibleQuasiConvexTopology G, ν ≤ CompatibleQuasiConvexTopology.orig G :=
  ⟨fun _ ν ↦ IsMackeyGroup.le_orig_compatible ν, IsMackeyGroup.of_forall_le_orig⟩

end IsMackeyGroupOrderAPI

/-- On a Hausdorff locally quasi-convex Mackey group `G`, `CompatibleQuasiConvexTopology G` has
`orig G` as its top element. -/
instance IsMackeyGroup.instOrderTop (G : Type u) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [IsLocallyQuasiConvex G] [IsMackeyGroup G] :
    OrderTop (CompatibleQuasiConvexTopology G) where
  top := CompatibleQuasiConvexTopology.orig G
  le_top ν := IsMackeyGroup.le_orig_compatible ν

/-- Definitional equality `⊤ = CompatibleQuasiConvexTopology.orig G` for a Mackey group. -/
theorem IsMackeyGroup.top_eq_orig (G : Type u) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [IsLocallyQuasiConvex G] [IsMackeyGroup G] :
    (⊤ : CompatibleQuasiConvexTopology G) = CompatibleQuasiConvexTopology.orig G := rfl

private lemma pushAddGroupTopology_orig {G : Type u} {H : Type v} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] (e : G ≃ₜ+ H) :
    CompatibleQuasiConvexTopology.pushAddGroupTopology e.toAddEquiv
      (origAddGroupTopology G) = origAddGroupTopology H := by
  apply AddGroupTopology.toTopologicalSpace_injective
  rw [CompatibleQuasiConvexTopology.pushAddGroupTopology_toTopologicalSpace,
    origAddGroupTopology_toTopologicalSpace, origAddGroupTopology_toTopologicalSpace]
  exact e.symm.toHomeomorph.isInducing.eq_induced.symm

/-- `IsMackeyGroup` pulls back along a topological additive group isomorphism. -/
theorem IsMackeyGroup.of_continuousAddEquiv {G : Type u} {H : Type v} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] (e : G ≃ₜ+ H) [hH : IsMackeyGroup H] : IsMackeyGroup G := by
  refine ⟨fun ν ↦ ?_⟩
  have he : ∀ χ : H →+ UnitAddCircle,
      Continuous χ ↔ Continuous (χ.comp e.toAddEquiv.toAddMonoidHom) := fun χ ↦
    ⟨fun h ↦ h.comp e.continuous_toFun, fun h ↦ by
      have hfn : (χ : H → UnitAddCircle) = (χ.comp e.toAddEquiv.toAddMonoidHom) ∘ e.symm :=
        funext fun y ↦ congr_arg χ (e.apply_symm_apply y).symm
      rw [hfn]; exact h.comp e.continuous_invFun⟩
  have hle := hH.le_orig (CompatibleQuasiConvexTopology.congrOfCompatible e.toAddEquiv he ν)
  rw [CompatibleQuasiConvexTopology.congrOfCompatible_apply_toAddGroupTopology,
    ← pushAddGroupTopology_orig e] at hle
  exact (CompatibleQuasiConvexTopology.pushAddGroupTopology_le_iff e.toAddEquiv).mp hle

/-- Invariance of `IsMackeyGroup` under topological additive group isomorphisms. -/
theorem IsMackeyGroup.isMackeyGroup_iff_of_continuousAddEquiv {G : Type u} {H : Type v}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [AddCommGroup H]
    [TopologicalSpace H] [IsTopologicalAddGroup H] (e : G ≃ₜ+ H) :
    IsMackeyGroup G ↔ IsMackeyGroup H :=
  ⟨fun _ ↦ IsMackeyGroup.of_continuousAddEquiv e.symm,
   fun _ ↦ IsMackeyGroup.of_continuousAddEquiv e⟩

/-- Every discrete abelian group is a Mackey group. -/
theorem IsMackeyGroup.of_discreteTopology (G : Type u) [AddCommGroup G] [tG : TopologicalSpace G]
    [IsTopologicalAddGroup G] [DiscreteTopology G] : IsMackeyGroup G :=
  ⟨fun ν ↦ (IsMackeyGroup.le_orig_iff_continuous_id ν).mpr
    ((@continuous_id_iff_le G tG ν.toAddGroupTopology.toTopologicalSpace).mpr
      (le_of_eq_of_le (DiscreteTopology.eq_bot (α := G)) bot_le))⟩

/-! ### Shared Helpers for Compact Polars and Pointwise Limits -/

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

private lemma tendsto_eval_of_unique_clusterPt {Y : Type*} {K : Set (Y → UnitAddCircle)}
    (hK : IsCompact K) {f : ℕ → Y → UnitAddCircle} (hf : ∀ m, f m ∈ K)
    (f₀ : Y → UnitAddCircle) (y : Y)
    (huniq : ∀ g ∈ K, ClusterPt g (Filter.map f Filter.atTop) → g y = f₀ y) :
    Filter.Tendsto (fun m ↦ f m y) Filter.atTop (𝓝 (f₀ y)) := by
  by_contra hnot; rw [Filter.tendsto_def] at hnot; push Not at hnot
  obtain ⟨U, hU_nhds, hU_not⟩ := hnot; obtain ⟨V, hVU, hV_open, hyV⟩ := mem_nhds_iff.mp hU_nhds
  have hfreq : ∃ᶠ m in Filter.atTop, f m y ∉ V :=
    fun hev ↦ hU_not (hev.mono fun _ hm ↦ hVU (not_not.mp hm))
  let F : Filter ℕ := Filter.atTop ⊓ 𝓟 {m | f m y ∉ V}
  have _ : F.NeBot := Filter.inf_principal_neBot_iff.mpr fun _ hs ↦
    let ⟨m, hm1, hm2⟩ := (hfreq.and_eventually hs).exists; ⟨m, hm2, hm1⟩
  obtain ⟨g, hgK, hg_cp⟩ := hK.exists_clusterPt (f := Filter.map f F)
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hf)))
  obtain ⟨_, hp1, hp2⟩ := hg_cp.neBot.nonempty_of_mem (Filter.inter_mem
    (Filter.mem_inf_of_left ((hV_open.preimage (continuous_apply y)).mem_nhds (by
      rw [Set.mem_preimage, huniq g hgK (hg_cp.mono (Filter.map_mono inf_le_left))]; exact hyV)))
    (Filter.mem_inf_of_right (Filter.mem_map.mpr (Filter.mem_inf_of_right
      (show f ⁻¹' ((fun p : Y → UnitAddCircle ↦ p y) ⁻¹' V)ᶜ ∈ 𝓟 {m | f m y ∉ V} from
        Filter.mem_principal_self _)))))
  exact hp2 hp1

private lemma eq_of_clusterPt_eval_tendsto {Y : Type*} {f : ℕ → Y → UnitAddCircle}
    {g : Y → UnitAddCircle} (hg : ClusterPt g (Filter.map f Filter.atTop)) (y : Y)
    {z : UnitAddCircle} (hz : Filter.Tendsto (fun m ↦ f m y) Filter.atTop (𝓝 z)) : g y = z :=
  eq_of_nhds_neBot ((hg.map (continuous_apply y).continuousAt Filter.map_map.le).neBot.mono
    (inf_le_inf_left _ hz))

end SharedHelpers

/-! ### 2. Chasco–Martín-Peinador–Tarieladze (1999) for Complete Metrizable Groups -/

section CompletelyMetrizableMackey

private structure CmpStepState (G : Type u) [AddCommGroup G] [MetricSpace G] (k : ℕ) where
  W : Set G
  x : ℕ → G
  hW_nhds : W ∈ 𝓝 (0 : G)
  hW_zero : (0 : G) ∈ W
  hW_ball : W ⊆ Metric.ball (0 : G) ((1 / 2 : ℝ) ^ k)
  hW_dist : ∀ (b : Fin k → Bool) (z : G), z ∈ W →
    dist ((∑ j : Fin k, if b j then x j.1 else 0) + z)
      (∑ j : Fin k, if b j then x j.1 else 0) < (1 / 2 : ℝ) ^ k

private structure CmpStepOut (G : Type u) [AddCommGroup G] [MetricSpace G] (k : ℕ)
    (st : CmpStepState G k) (E : Set (G →ₜ+ UnitAddCircle)) where
  V : Set G
  xk : G
  χk : G →ₜ+ UnitAddCircle
  next : CmpStepState G (k + 1)
  hV : (0 : G) ∈ V ∧ V ⊆ st.W ∧ ∀ a ∈ V, ∀ b ∈ V, a + b ∈ st.W
  hxk : xk ∈ V ∧ χk ∈ E ∧ χk xk ∉ UnitAddCircle.polarBall
  hnext : next.W ⊆ V ∧ next.x = Function.update st.x k xk

private noncomputable def cmpStep {G : Type u} [AddCommGroup G] [MetricSpace G]
    [IsTopologicalAddGroup G] (E : Set (G →ₜ+ UnitAddCircle))
    (hnot : prepolar E ∉ 𝓝 (0 : G)) (k : ℕ) (st : CmpStepState G k) :
    CmpStepOut G k st E := by
  classical
  have hV_ex := exists_nhds_zero_add_subset_addGroup (origAddGroupTopology G) st.hW_nhds
  let V := Classical.choose hV_ex; have hV_spec := Classical.choose_spec hV_ex
  have hex_x : ∃ x ∈ V, ∃ χ ∈ E, χ x ∉ UnitAddCircle.polarBall := by
    by_contra hno; push Not at hno
    exact hnot (Filter.mem_of_superset hV_spec.1 fun x hx χ hχ ↦ hno x hx χ hχ)
  let xk := Classical.choose hex_x; have hxk_spec := Classical.choose_spec hex_x
  let χk := Classical.choose hxk_spec.2; have hχk_spec := Classical.choose_spec hxk_spec.2
  let x' := Function.update st.x k xk; let r : ℝ := (1 / 2 : ℝ) ^ (k + 1)
  have hr_pos : 0 < r := by positivity
  let Dset : (Fin (k + 1) → Bool) → Set G := fun b ↦
    {z : G | dist ((∑ j : Fin (k + 1), if b j then x' j.1 else 0) + z)
      (∑ j : Fin (k + 1), if b j then x' j.1 else 0) < r}
  exact
    { V := V, xk := xk, χk := χk
      next :=
        { W := V ∩ Metric.ball (0 : G) r ∩ ⋂ b : Fin (k + 1) → Bool, Dset b, x := x'
          hW_nhds := Filter.inter_mem
            (Filter.inter_mem hV_spec.1 (Metric.ball_mem_nhds 0 hr_pos))
            (Filter.iInter_mem.mpr fun b ↦ (isOpen_lt ((continuous_const.add continuous_id).dist
              continuous_const) continuous_const).mem_nhds (by simpa [Dset] using hr_pos))
          hW_zero := ⟨⟨hV_spec.2.1, Metric.mem_ball_self hr_pos⟩,
            Set.mem_iInter.mpr fun b ↦ by simpa [Dset] using hr_pos⟩
          hW_ball := Set.inter_subset_left.trans Set.inter_subset_right
          hW_dist := fun b z hz ↦ Set.mem_iInter.mp hz.2 b }
      hV := hV_spec.2, hxk := ⟨hxk_spec.1, hχk_spec⟩
      hnext := ⟨Set.inter_subset_left.trans Set.inter_subset_left, rfl⟩ }

/-- **Chasco–Martín-Peinador–Tarieladze pointwise-compact equicontinuity theorem**:
every pointwise-compact set `E` of continuous characters on a completely metrizable abelian
topological group `G` is equicontinuous at `0` (in fact `prepolar E ∈ 𝓝 0`). -/
theorem isEquicontinuous_of_isCompact_pointwise {G : Type u} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace.IsCompletelyMetrizableSpace G]
    (E : Set (G →ₜ+ UnitAddCircle))
    (hEcpt : IsCompact ((fun χ : G →ₜ+ UnitAddCircle ↦ (χ : G → UnitAddCircle)) '' E)) :
    prepolar E ∈ 𝓝 (0 : G) := by
  by_contra hnot
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable G
  let base : CmpStepState G 0 :=
    { W := Metric.ball (0 : G) 1, x := fun _ ↦ 0, hW_nhds := Metric.ball_mem_nhds 0 zero_lt_one
      hW_zero := Metric.mem_ball_self zero_lt_one, hW_ball := Subset.rfl
      hW_dist := fun _ z hz ↦ by simpa using hz }
  let chain : ∀ k : ℕ, CmpStepState G k := Nat.rec base fun k st ↦ (cmpStep E hnot k st).next
  let x : ℕ → G := fun k ↦ (cmpStep E hnot k (chain k)).xk
  let χ : ℕ → G →ₜ+ UnitAddCircle := fun k ↦ (cmpStep E hnot k (chain k)).χk
  have hchain_x : ∀ n j : ℕ, j < n → (chain n).x j = x j := fun n ↦ by
    induction n with
    | zero => intro _ hj; omega
    | succ n ih =>
      intro j hj; rw [(cmpStep E hnot n (chain n)).hnext.2]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · rw [Function.update_of_ne hlt.ne]; exact ih j hlt
      · simp [x]
  have htail_mem : ∀ (γ : ℕ → Bool) (d k : ℕ),
      (∑ j ∈ Finset.Ico k (k + d), if γ j then x j else 0) ∈ (chain k).W := fun γ d ↦ by
    induction d with
    | zero => intro k; simpa using (chain k).hW_zero
    | succ d ih =>
      intro k
      rw [show k + (d + 1) = k + 1 + d by omega,
        ← Finset.sum_Ico_consecutive _ (by omega : k ≤ k + 1) (by omega : k + 1 ≤ k + 1 + d),
        Finset.sum_Ico_succ_top (le_refl k), Finset.Ico_self, Finset.sum_empty, zero_add]
      exact (cmpStep E hnot k (chain k)).hV.2.2 _ (by split_ifs; exacts
        [(cmpStep E hnot k (chain k)).hxk.1, (cmpStep E hnot k (chain k)).hV.1]) _
        ((cmpStep E hnot k (chain k)).hnext.1 (ih (k + 1)))
  let S : ℕ → (ℕ → Bool) → G := fun M γ ↦ ∑ j ∈ Finset.range M, if γ j then x j else 0
  have hS_dist : ∀ (γ : ℕ → Bool) {M N : ℕ}, M ≤ N →
      dist (S N γ) (S M γ) < (1 / 2 : ℝ) ^ M := fun γ {M N} hMN ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMN
    have hSM : S M γ = ∑ j : Fin M, if γ j.1 then (chain M).x j.1 else 0 := by
      rw [show S M γ = ∑ j : Fin M, if γ j.1 then x j.1 else 0 from
        (Fin.sum_univ_eq_sum_range (fun j ↦ if γ j then x j else 0) M).symm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hchain_x M j.1 j.2]
    rw [show S (M + d) γ = S M γ + ∑ j ∈ Finset.Ico M (M + d), if γ j then x j else 0 by
      simp only [S, ← Nat.Ico_zero_eq_range]
      exact (Finset.sum_Ico_consecutive (fun j ↦ if γ j then x j else 0)
        (Nat.zero_le M) (Nat.le_add_right M d)).symm, hSM]
    exact (chain M).hW_dist (fun j ↦ γ j.1) _ (htail_mem γ d M)
  have hΦ_ex : ∀ γ : ℕ → Bool, ∃ g : G, Filter.Tendsto (fun M ↦ S M γ) Filter.atTop (𝓝 g) :=
    fun γ ↦ cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨M, fun m hm n hn ↦ (dist_triangle _ (S M γ) _).trans_lt ?_⟩
      rw [dist_comm (S M γ) (S n γ)]
      exact ((add_lt_add (hS_dist γ hm) (hS_dist γ hn)).trans (add_lt_add hM hM)).trans_eq
        (add_halves ε)
  let Φ : (ℕ → Bool) → G := fun γ ↦ Classical.choose (hΦ_ex γ)
  have hΦ_lim : ∀ γ : ℕ → Bool, Filter.Tendsto (fun M ↦ S M γ) Filter.atTop (𝓝 (Φ γ)) :=
    fun γ ↦ Classical.choose_spec (hΦ_ex γ)
  have hΦ_dist : ∀ (γ : ℕ → Bool) (M : ℕ), dist (Φ γ) (S M γ) ≤ (1 / 2 : ℝ) ^ M := fun γ M ↦
    le_of_tendsto ((hΦ_lim γ).dist tendsto_const_nhds) <| by
      filter_upwards [Filter.eventually_ge_atTop M] with N hMN; exact (hS_dist γ hMN).le
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun γ ↦ by
    rw [ContinuousAt, Metric.nhds_basis_ball.tendsto_right_iff]; intro ε hε
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    let U₀ : Set (ℕ → Bool) := ⋂ j : Fin M, (fun α : ℕ → Bool ↦ α j.1) ⁻¹' {γ j.1}
    have hU₀_open : IsOpen U₀ := isOpen_iInter_of_finite fun j ↦
      (isOpen_discrete _).preimage (continuous_apply j.1)
    refine Filter.mem_of_superset (hU₀_open.mem_nhds (Set.mem_iInter.mpr fun _ ↦ rfl))
      fun α hα ↦ ?_
    have hSeq : S M α = S M γ := Finset.sum_congr rfl fun j hj ↦ by
      rw [show α j = γ j from Set.mem_iInter.mp hα ⟨j, Finset.mem_range.mp hj⟩]
    change dist (Φ α) (Φ γ) < ε
    calc dist (Φ α) (Φ γ) ≤ dist (Φ α) (S M α) + dist (S M γ) (Φ γ) := by
          rw [← hSeq]; exact dist_triangle _ _ _
      _ ≤ (1 / 2 : ℝ) ^ M + (1 / 2 : ℝ) ^ M := by
          rw [dist_comm (S M γ) (Φ γ)]; exact add_le_add (hΦ_dist α M) (hΦ_dist γ M)
      _ < ε := (add_lt_add hM hM).trans_eq (add_halves ε)
  have hΦ_flip : ∀ (α : ℕ → Bool) (k : ℕ), α k = false →
      Φ (Function.update α k true) = Φ α + x k := fun α k hαk ↦ by
    have hev : ∀ᶠ M in Filter.atTop, S M (Function.update α k true) = S M α + x k := by
      filter_upwards [Filter.eventually_gt_atTop k] with M hM
      have hkM : k ∈ Finset.range M := Finset.mem_range.mpr hM; simp only [S]
      rw [← Finset.add_sum_erase (Finset.range M)
          (fun j ↦ if Function.update α k true j = true then x j else 0) hkM,
        ← Finset.add_sum_erase (Finset.range M) (fun j ↦ if α j = true then x j else 0) hkM]
      simp only [Function.update_self, ↓reduceIte, hαk, Bool.false_eq_true, zero_add]
      rw [add_comm (x k), add_left_inj]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    exact tendsto_nhds_unique (hΦ_lim (Function.update α k true))
      (((hΦ_lim α).add tendsto_const_nhds).congr' (hev.mono fun _ h ↦ h.symm))
  let emb : Finset ℕ → (ℕ → Bool) := fun s j ↦ decide (j ∈ s)
  have hemb_dense : Dense (Set.range emb) := dense_iff_inter_open.mpr fun U hU ⟨α, hα⟩ ↦ by
    rw [isOpen_pi_iff] at hU; obtain ⟨I, t, hIt, hIU⟩ := hU α hα
    let s : Finset ℕ := I.filter (fun j ↦ α j = true)
    refine ⟨emb s, hIU fun j hjI ↦ ?_, ⟨s, rfl⟩⟩
    rw [show emb s j = α j by cases h : α j <;> simp [emb, s, Finset.mem_coe.mp hjI, h]]
    exact (hIt j hjI).2
  have _ : SeqCompactSpace (Finset ℕ → UnitAddCircle) := seqCompactSpace_pi_countable
  obtain ⟨L, φ, hφ_mono, hφ_lim⟩ :=
    SeqCompactSpace.tendsto_subseq (fun n (s : Finset ℕ) ↦ χ n (Φ (emb s)))
  let Fφ := Filter.map (fun m ↦ (χ (φ m) : G → UnitAddCircle)) Filter.atTop
  obtain ⟨_, ⟨χstar, _, rfl⟩, hfstar_cp⟩ := hEcpt.exists_clusterPt (f := Fφ)
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall fun m ↦
      ⟨χ (φ m), (cmpStep E hnot (φ m) (chain (φ m))).hxk.2.1, rfl⟩)))
  have hpt_lim : ∀ γ : ℕ → Bool,
      Filter.Tendsto (fun m ↦ χ (φ m) (Φ γ)) Filter.atTop (𝓝 (χstar (Φ γ))) := fun γ ↦
    tendsto_eval_of_unique_clusterPt hEcpt
      (fun m ↦ ⟨χ (φ m), (cmpStep E hnot (φ m) (chain (φ m))).hxk.2.1, rfl⟩)
      (χstar : G → UnitAddCircle) (Φ γ) fun g ⟨χg, _, hg⟩ hg_cp ↦ by
        subst hg
        refine congrFun (Continuous.ext_on hemb_dense (χg.continuous.comp hΦ_cont)
          (χstar.continuous.comp hΦ_cont) ?_) γ
        rintro _ ⟨s, rfl⟩; have hLs := tendsto_pi_nhds.mp hφ_lim s
        exact (eq_of_clusterPt_eval_tendsto hg_cp (Φ (emb s)) hLs).trans
          (eq_of_clusterPt_eval_tendsto hfstar_cp (Φ (emb s)) hLs).symm
  let B : ℕ → Set (ℕ → Bool) := fun N ↦
    {γ | ∀ m : ℕ, N ≤ m → ‖χ (φ m) (Φ γ) - χstar (Φ γ)‖ ≤ 1 / 16}
  have hB_closed : ∀ N, IsClosed (B N) := fun N ↦ by
    rw [show B N = ⋂ m : ℕ, ⋂ (_ : N ≤ m),
        {γ : ℕ → Bool | ‖χ (φ m) (Φ γ) - χstar (Φ γ)‖ ≤ 1 / 16} by ext; simp [B]]
    exact isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦ isClosed_le
      (((χ (φ m)).continuous.comp hΦ_cont).sub
        (χstar.continuous.comp hΦ_cont)).norm continuous_const
  have hB_cov : (Set.univ : Set (ℕ → Bool)) ⊆ ⋃ N : ℕ, B N := fun γ _ ↦ by
    have hlim : Filter.Tendsto (fun m ↦ ‖χ (φ m) (Φ γ) - χstar (Φ γ)‖) Filter.atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using
        ((hpt_lim γ).sub (tendsto_const_nhds (x := χstar (Φ γ)))).norm
    exact Set.mem_iUnion.mpr (Filter.eventually_atTop.mp (hlim (Iic_mem_nhds (by norm_num))))
  obtain ⟨γ₀, hγ₀⟩ :=
    (IsGδ.dense_iUnion_interior_of_closed IsGδ.univ dense_univ hB_closed hB_cov).nonempty
  obtain ⟨N, hγ₀⟩ := Set.mem_iUnion.mp hγ₀
  rw [mem_interior_iff_mem_nhds, mem_nhds_iff] at hγ₀; obtain ⟨U, hUB, hU_open, hγ₀U⟩ := hγ₀
  rw [isOpen_pi_iff] at hU_open; obtain ⟨J, t, hJt, hJU⟩ := hU_open γ₀ hγ₀U
  have hx_tend : Filter.Tendsto x Filter.atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨M, fun k hk ↦ ((chain k).hW_ball
      ((cmpStep E hnot k (chain k)).hV.2.1 (cmpStep E hnot k (chain k)).hxk.1)).trans_le
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans hM.le)⟩
  have hχstar_lim : Filter.Tendsto (fun m ↦ ‖χstar (x (φ m))‖) Filter.atTop (𝓝 0) := by
    have h0 : ‖χstar (0 : G)‖ = 0 := by rw [map_zero, norm_zero]
    rw [← h0]
    exact (χstar.continuous_toFun.continuousAt.tendsto.comp
      (hx_tend.comp hφ_mono.tendsto_atTop)).norm
  obtain ⟨M₀, hM₀⟩ :=
    Filter.eventually_atTop.mp (hχstar_lim (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16)))
  let m : ℕ := max (max N M₀) (J.sup id + 1)
  have hmN : N ≤ m := (le_max_left N M₀).trans (le_max_left _ _)
  have hk_not_J : φ m ∉ J := fun hmem ↦ by
    have h1 : φ m ≤ J.sup id := Finset.le_sup (f := id) hmem
    have h2 : m ≤ φ m := hφ_mono.id_le m
    have h3 : J.sup id + 1 ≤ m := le_max_right _ _; omega
  have hγ_B : ∀ b : Bool, Function.update γ₀ (φ m) b ∈ B N := fun b ↦
    hUB (hJU fun j hj ↦ by
      rw [Function.update_of_ne (fun heq ↦ hk_not_J (by subst heq; exact Finset.mem_coe.mp hj))]
      exact (hJt j hj).2)
  let γ₁ := Function.update γ₀ (φ m) false; let γ₂ := Function.update γ₀ (φ m) true
  have hflip : Φ γ₂ = Φ γ₁ + x (φ m) := by
    rw [show γ₂ = Function.update γ₁ (φ m) true by
      ext j; by_cases hj : j = φ m <;> simp [γ₁, γ₂, hj]]
    exact hΦ_flip γ₁ (φ m) (Function.update_self (φ m) false γ₀)
  have hid : χ (φ m) (x (φ m)) =
      (χ (φ m) (Φ γ₂) - χstar (Φ γ₂)) - (χ (φ m) (Φ γ₁) - χstar (Φ γ₁)) +
        χstar (x (φ m)) := by rw [← (eq_sub_of_add_eq' hflip.symm).symm, map_sub, map_sub]; abel
  have hbound : ‖χ (φ m) (x (φ m))‖ ≤ 3 / 16 := by
    rw [hid]
    exact (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans
      (by linarith only [hγ_B true m hmN, hγ_B false m hmN,
        Set.mem_Iic.mp (hM₀ m ((le_max_right N M₀).trans (le_max_left _ _)))]))
  have hgt : 1 / 4 < ‖χ (φ m) (x (φ m))‖ := by
    simpa [UnitAddCircle.mem_polarBall_iff] using (cmpStep E hnot (φ m) (chain (φ m))).hxk.2.2
  linarith only [hbound, hgt]

/-- Norm-ball equicontinuity corollary on completely metrizable abelian topological groups:
if `E` is pointwise-compact, `{x | ∀ χ ∈ E, ‖χ x‖ ≤ 1 / (4 * k)} ∈ 𝓝 0` for all `k ≥ 1`. -/
theorem nhds_zero_charNorm_le_of_isCompact_pointwise {G : Type u} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace.IsCompletelyMetrizableSpace G]
    (E : Set (G →ₜ+ UnitAddCircle))
    (hEcpt : IsCompact ((fun χ : G →ₜ+ UnitAddCircle ↦ (χ : G → UnitAddCircle)) '' E))
    {k : ℕ} (hk : 1 ≤ k) :
    {x : G | ∀ χ ∈ E, ‖χ x‖ ≤ 1 / (4 * (k : ℝ))} ∈ 𝓝 (0 : G) := by
  let mkNsmul : ℕ → (G →ₜ+ UnitAddCircle) → (G →ₜ+ UnitAddCircle) := fun j χ ↦
    { toFun := fun x ↦ j • χ x, map_zero' := by simp, map_add' := fun a b ↦ by simp [map_add]
      continuous_toFun := (continuous_nsmul j).comp χ.continuous }
  let E' : Set (G →ₜ+ UnitAddCircle) := ⋃ j ∈ Finset.Icc 1 k, mkNsmul j '' E
  have hE'cpt : IsCompact ((fun χ : G →ₜ+ UnitAddCircle ↦ (χ : G → UnitAddCircle)) '' E') := by
    rw [show (fun χ : G →ₜ+ UnitAddCircle ↦ (χ : G → UnitAddCircle)) '' E' =
        ⋃ j ∈ Finset.Icc 1 k, (fun (f : G → UnitAddCircle) (x : G) ↦ j • f x) ''
          ((fun χ : G →ₜ+ UnitAddCircle ↦ (χ : G → UnitAddCircle)) '' E) by
      simp only [E', Set.image_iUnion, Set.image_image]; rfl]
    exact (Finset.Icc 1 k).finite_toSet.isCompact_biUnion fun j _ ↦
      hEcpt.image (continuous_pi fun x ↦ (continuous_nsmul j).comp (continuous_apply x))
  have heq : prepolar E' = {x : G | ∀ χ ∈ E, ‖χ x‖ ≤ 1 / (4 * (k : ℝ))} := by
    ext x; rw [mem_prepolar_iff]; refine ⟨fun h χ hχ ↦ ?_, fun h ψ hψ ↦ ?_⟩
    · exact (UnitAddCircle.forall_nsmul_mem_polarBall_iff hk).mp fun j hj ↦
        h (mkNsmul j χ) (Set.mem_biUnion hj ⟨χ, hχ, rfl⟩)
    · rcases Set.mem_iUnion₂.mp hψ with ⟨j, hj, χ, hχ, rfl⟩
      exact (UnitAddCircle.forall_nsmul_mem_polarBall_iff hk).mpr (h χ hχ) j hj
  exact heq ▸ isEquicontinuous_of_isCompact_pointwise E' hE'cpt

/-- **Chasco–Martín-Peinador–Tarieladze theorem (1999, Thm. 4.2)**: every completely metrizable
locally quasi-convex abelian topological group is a Mackey group. -/
theorem IsMackeyGroup.of_isCompletelyMetrizableSpace (G : Type u) [AddCommGroup G]
    [tG : TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace.IsCompletelyMetrizableSpace G] :
    IsMackeyGroup G := by
  refine ⟨fun ν ↦ addGroupTopology_le_of_nhds_zero_le fun U hU ↦ ?_⟩
  obtain ⟨W, hW_nhds, hWU, hWqc⟩ := exists_quasiConvex_nhds_subset ν hU
  let E : Set (G →ₜ+ UnitAddCircle) := {χ | ∀ w ∈ W, χ w ∈ UnitAddCircle.polarBall}
  have hpre_sub : prepolar E ⊆ W := fun x hx ↦ by
    rw [← hWqc, @mem_prepolar_iff G _ ν.toAddGroupTopology.toTopologicalSpace]; intro ψ hψ
    exact hx (mkChar tG (charHom ψ) ((ν.compatible_char (charHom ψ)).mp (charCont ψ)))
      fun w hw ↦ hψ w hw
  exact Filter.mem_of_superset
    (isEquicontinuous_of_isCompact_pointwise E (isCompact_homPolar_of_compatible ν hW_nhds))
    (hpre_sub.trans hWU)

end CompletelyMetrizableMackey

/-! ### 3. Varopoulos (1964) Mackey Theorem for Locally Compact Abelian Groups -/

section LocallyCompactMackey

/-- **Varopoulos finiteness lemma**: every pointwise-compact set `E` of continuous characters on
a compact Hausdorff abelian group `K` is finite. -/
theorem finite_of_isCompact_pointwise_of_compactSpace {K : Type u} [AddCommGroup K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
    (E : Set (K →ₜ+ UnitAddCircle))
    (hEcpt : IsCompact ((fun χ : K →ₜ+ UnitAddCircle ↦ (χ : K → UnitAddCircle)) '' E)) :
    E.Finite := by
  by_contra hinf
  have _ : Infinite E := Set.infinite_coe_iff.mpr hinf
  let ψ_emb := Infinite.natEmbedding E; let ψ : ℕ → K →ₜ+ UnitAddCircle := fun n ↦ (ψ_emb n).1
  have hψ_inj : Function.Injective ψ := fun _ _ h ↦ ψ_emb.injective (Subtype.ext h)
  let N : AddSubgroup K := ⨅ n : ℕ, (ψ n).toAddMonoidHom.ker
  have _ : IsClosed (N : Set K) := by
    rw [show (N : Set K) = ⋂ n : ℕ, (fun x : K ↦ ψ n x) ⁻¹' {(0 : UnitAddCircle)} by ext; simp [N]]
    exact isClosed_iInter fun n ↦ isClosed_singleton.preimage (ψ n).continuous
  let Q := K ⧸ N; have _ : T1Space Q := QuotientAddGroup.instT1Space
  let ι : Q → (ℕ → UnitAddCircle) := QuotientAddGroup.lift N
    (AddMonoidHom.pi fun n ↦ (ψ n).toAddMonoidHom) fun _ hx ↦
      funext fun n ↦ AddSubgroup.mem_iInf.mp hx n
  have hι_cont : Continuous ι := (QuotientAddGroup.isQuotientMap_mk N).continuous_iff.mpr
    (continuous_pi fun n ↦ (ψ n).continuous)
  have _ : SecondCountableTopology Q := (hι_cont.isClosedEmbedding fun q₁ q₂ hq ↦ by
    obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
    obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
    rw [QuotientAddGroup.eq, neg_add_eq_sub, AddSubgroup.mem_iInf]
    intro n; simpa [ι, map_sub, sub_eq_zero] using (congr_fun hq n).symm
    ).isInducing.secondCountableTopology
  have _ : TopologicalSpace.SeparableSpace Q :=
    TopologicalSpace.SecondCountableTopology.to_separableSpace
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense Q
  have _ : Countable D := hD_cnt.to_subtype
  let toQ (χ : K →ₜ+ UnitAddCircle) (hN : ∀ x ∈ N, χ x = 0) : Q →ₜ+ UnitAddCircle :=
    ⟨QuotientAddGroup.lift N χ.toAddMonoidHom hN,
      (QuotientAddGroup.isQuotientMap_mk N).continuous_iff.mpr χ.continuous⟩
  have _ : SeqCompactSpace (D → UnitAddCircle) := seqCompactSpace_pi_countable
  obtain ⟨L, φ, hφ_mono, hφ_lim⟩ := SeqCompactSpace.tendsto_subseq
    (fun n (d : D) ↦ toQ (ψ n) (fun _ hx ↦ AddSubgroup.mem_iInf.mp hx n) d.1)
  let Fφ := Filter.map (fun m ↦ (ψ (φ m) : K → UnitAddCircle)) Filter.atTop
  obtain ⟨_, ⟨χstar, hχstar_mem, rfl⟩, hfstar_cp⟩ := hEcpt.exists_clusterPt (f := Fφ)
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr
      (Filter.Eventually.of_forall fun m ↦ ⟨ψ (φ m), (ψ_emb (φ m)).2, rfl⟩)))
  have hN_zero : ∀ g ∈ (fun χ : K →ₜ+ UnitAddCircle ↦ (χ : K → UnitAddCircle)) '' E,
      ClusterPt g Fφ → ∀ x ∈ N, g x = 0 := fun _ _ hg_cp x hxN ↦
    eq_of_clusterPt_eval_tendsto hg_cp x <| by
      rw [show (fun m ↦ ψ (φ m) x) = fun _ ↦ 0 from
        funext fun m ↦ AddSubgroup.mem_iInf.mp hxN (φ m)]
      exact tendsto_const_nhds
  have hpt : ∀ x : K, Filter.Tendsto (fun m ↦ ψ (φ m) x) Filter.atTop (𝓝 (χstar x)) := fun x ↦
    tendsto_eval_of_unique_clusterPt hEcpt (fun m ↦ ⟨ψ (φ m), (ψ_emb (φ m)).2, rfl⟩)
      (χstar : K → UnitAddCircle) x fun g ⟨χg, hχg, hg⟩ hg_cp ↦ by
        subst hg
        refine congrFun (Continuous.ext_on hD_dense
          (toQ χg (hN_zero _ ⟨χg, hχg, rfl⟩ hg_cp)).continuous
          (toQ χstar (hN_zero _ ⟨χstar, hχstar_mem, rfl⟩ hfstar_cp)).continuous fun d hd ↦ ?_)
          (QuotientAddGroup.mk x)
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective d
        have hLy : Filter.Tendsto (fun m ↦ ψ (φ m) y) Filter.atTop
            (𝓝 (L ⟨QuotientAddGroup.mk y, hd⟩)) :=
          (tendsto_pi_nhds.mp hφ_lim ⟨QuotientAddGroup.mk y, hd⟩).congr'
            (Filter.Eventually.of_forall fun _ ↦ rfl)
        exact (eq_of_clusterPt_eval_tendsto hg_cp y hLy).trans
          (eq_of_clusterPt_eval_tendsto hfstar_cp y hLy).symm
  let toPD : (K →ₜ+ UnitAddCircle) → PontryaginDual (Multiplicative K) := fun χ ↦
    { toFun := fun x ↦
        Additive.toMul (unitAddCircleEquivAdditiveCircle (χ (Multiplicative.toAdd x)))
      map_one' := by rw [toAdd_one, map_zero, map_zero]; rfl
      map_mul' := fun _ _ ↦ by rw [toAdd_mul, map_add, map_add]; rfl
      continuous_toFun := continuous_toMul.comp
        (unitAddCircleEquivAdditiveCircle.continuous.comp (χ.continuous.comp continuous_toAdd)) }
  have htoPD_inj : Function.Injective (fun m ↦ toPD (ψ (φ m))) := fun _ _ hm ↦
    hφ_mono.injective <| hψ_inj <| DFunLike.ext _ _ fun k ↦
      unitAddCircleEquivAdditiveCircle.injective
        (Additive.toMul.injective (DFunLike.congr_fun hm (Multiplicative.ofAdd k)))
  have hne_ev : ∀ᶠ m in Filter.atTop, toPD χstar ≠ toPD (ψ (φ m)) := by
    by_cases hex : ∃ m₀, toPD (ψ (φ m₀)) = toPD χstar
    · obtain ⟨m₀, hm₀⟩ := hex
      exact Filter.eventually_atTop.mpr ⟨m₀ + 1, fun _ _ heq ↦ by
        have := htoPD_inj (hm₀.trans heq); omega⟩
    · push Not at hex; exact Filter.Eventually.of_forall fun m heq ↦ hex m heq.symm
  let _ : MeasurableSpace (Multiplicative K) := borel (Multiplicative K)
  have _ : BorelSpace (Multiplicative K) := ⟨rfl⟩
  let F : ℕ → Multiplicative K → ℂ := fun m g ↦
    star ((toPD χstar g : ℂ)) * (toPD (ψ (φ m)) g : ℂ)
  have hint_lim : Filter.Tendsto
      (fun m ↦ ∫ g : Multiplicative K, F m g ∂TauCeti.haarProb (Multiplicative K))
      Filter.atTop (𝓝 (1 : ℂ)) := by
    rw [← show ∫ _ : Multiplicative K, (1 : ℂ) ∂TauCeti.haarProb (Multiplicative K) = 1 by simp]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun m ↦ (((continuous_subtype_val.comp (toPD χstar).continuous).star).mul
        (continuous_subtype_val.comp (toPD (ψ (φ m))).continuous)).aestronglyMeasurable)
      (MeasureTheory.integrable_const (1 : ℝ))
      (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [F])
      (Filter.Eventually.of_forall fun g ↦ ?_)
    have h1 : star (toPD χstar g : ℂ) * (toPD χstar g : ℂ) = 1 := by
      change (starRingEnd ℂ) (toPD χstar g : ℂ) * (toPD χstar g : ℂ) = 1
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow,
        Complex.ofReal_one]
    exact h1 ▸ ((tendsto_const_nhds (x := star (toPD χstar g : ℂ))).mul <|
      (continuous_subtype_val.comp (continuous_toMul.comp
        unitAddCircleEquivAdditiveCircle.continuous)).continuousAt.tendsto.comp
        (hpt (Multiplicative.toAdd g)))
  have hint_zero : ∀ᶠ m in Filter.atTop,
      (∫ g : Multiplicative K, F m g ∂TauCeti.haarProb (Multiplicative K)) = 0 := by
    classical
    filter_upwards [hne_ev] with m hm; rw [PontryaginDual.integral_conj_mul_eq_ite]; simp [hm]
  exact zero_ne_one (tendsto_nhds_unique
    (tendsto_const_nhds.congr' (hint_zero.mono fun _ h ↦ h.symm)) hint_lim)

/-- Every topological abelian group possessing a locally quasi-convex open subgroup is locally
quasi-convex. -/
theorem IsLocallyQuasiConvex.of_openAddSubgroup {H : Type u} [AddCommGroup H]
    [TopologicalSpace H] [IsTopologicalAddGroup H] (K : OpenAddSubgroup H)
    [IsLocallyQuasiConvex K] : IsLocallyQuasiConvex H := by
  refine ⟨fun U hU ↦ ?_⟩
  obtain ⟨V₀, hV₀_nhds, hV₀U, hV₀qc⟩ := IsLocallyQuasiConvex.nhds_zero_basis_isQuasiConvex
    (K.toAddSubgroup.subtype ⁻¹' U)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (by simpa using hU))
  have hopen_im : ∀ {S : Set K}, S ∈ 𝓝 (0 : K) → Subtype.val '' S ∈ 𝓝 (0 : H) := fun hS ↦
    let ⟨W₀, hW₀S, hW₀o, h0W₀⟩ := mem_nhds_iff.mp hS
    mem_nhds_iff.mpr ⟨Subtype.val '' W₀, Set.image_mono hW₀S,
      K.isOpen.isOpenEmbedding_subtypeVal.isOpenMap W₀ hW₀o, ⟨0, h0W₀, rfl⟩⟩
  let V : Set H := Subtype.val '' V₀
  refine ⟨V, hopen_im hV₀_nhds, fun _ ⟨_, hk, hky⟩ ↦ hky ▸ hV₀U hk, ?_⟩
  rw [isQuasiConvex_iff_subset]; intro x hx
  have hxK : x ∈ K := by
    by_contra hxnot
    obtain ⟨η₀, hη₀⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_apply_ne_zero
      (mt (QuotientAddGroup.eq_zero_iff x).mp hxnot)
    obtain ⟨n, _, hn⟩ := UnitAddCircle.exists_nsmul_norm_ge_one_third hη₀
    let χ₀ : H →+ UnitAddCircle := (n • η₀).comp (QuotientAddGroup.mk' K.toAddSubgroup)
    have hχ₀_zero : ∀ k ∈ K, χ₀ k = 0 := fun k hk ↦ by
      rw [AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        (QuotientAddGroup.eq_zero_iff k).mpr hk, map_zero]
    have hball := hx ⟨χ₀, continuous_char_of_polarBall_mem_nhds χ₀
      (Filter.mem_of_superset (K.isOpen.mem_nhds K.zero_mem) fun k hk ↦ by
        rw [Set.mem_preimage, hχ₀_zero k hk]; exact UnitAddCircle.zero_mem_polarBall)⟩
      fun _ ⟨k, _, hkeq⟩ ↦ by
        subst hkeq; change χ₀ k.1 ∈ UnitAddCircle.polarBall
        rw [hχ₀_zero k.1 k.2]; exact UnitAddCircle.zero_mem_polarBall
    rw [UnitAddCircle.mem_polarBall_iff] at hball
    change ‖n • η₀ (QuotientAddGroup.mk x)‖ ≤ 1 / 4 at hball; linarith only [hn, hball]
  refine ⟨⟨x, hxK⟩, ?_, rfl⟩
  rw [← hV₀qc, mem_prepolar_iff]; intro ψ hψ
  obtain ⟨χ, hχ⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_comp_eq
    K.toAddSubgroup.subtype_injective ψ.toAddMonoidHom
  have hχ_cont : Continuous χ := continuous_char_of_polarBall_mem_nhds χ <| by
    refine Filter.mem_of_superset
      (hopen_im ((ψ.continuous.continuousAt (x := (0 : K))).preimage_mem_nhds
        (by simpa using UnitAddCircle.nhds_zero_polarBall))) ?_
    rintro _ ⟨y, hy, rfl⟩; change (χ.comp K.toAddSubgroup.subtype) y ∈ UnitAddCircle.polarBall
    rw [DFunLike.congr_fun hχ y]; exact hy
  have hχ_pol : ⟨χ, hχ_cont⟩ ∈ polar V := fun _ ⟨y, hy, hyeq⟩ ↦ by
    subst hyeq; change (χ.comp K.toAddSubgroup.subtype) y ∈ UnitAddCircle.polarBall
    rw [DFunLike.congr_fun hχ y]; exact hψ y hy
  exact (DFunLike.congr_fun hχ ⟨x, hxK⟩ : χ x = ψ ⟨x, hxK⟩) ▸ hx ⟨χ, hχ_cont⟩ hχ_pol

/-- Every locally compact Hausdorff abelian topological group is locally quasi-convex. -/
theorem IsLocallyQuasiConvex.of_locallyCompactSpace (G : Type u) [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] :
    IsLocallyQuasiConvex G := by
  obtain ⟨n, H, K, _, _, ⟨e⟩⟩ := TopologicalAddGroup.exists_vectorSplitting G
  have _ : IsLocallyQuasiConvex K := IsLocallyQuasiConvex.of_isPrecompact
  have _ : IsLocallyQuasiConvex H := IsLocallyQuasiConvex.of_openAddSubgroup K
  exact IsLocallyQuasiConvex.of_continuousAddEquiv e

/-- **Varopoulos theorem (1964)**: every locally compact Hausdorff abelian topological group is a
Mackey group. -/
theorem IsMackeyGroup.of_locallyCompactSpace (G : Type u) [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G] [T2Space G] :
    IsMackeyGroup G := by
  obtain ⟨n, H, K, _, _, ⟨e⟩⟩ := TopologicalAddGroup.exists_vectorSplitting G
  suffices hprod : IsMackeyGroup ((Fin n → ℝ) × H) from IsMackeyGroup.of_continuousAddEquiv e
  refine ⟨fun ν ↦ addGroupTopology_le_of_nhds_zero_le fun U hU ↦ ?_⟩
  obtain ⟨W₁, hW₁_nhds, _, _, hW₁_add⟩ :=
    exists_nhds_zero_add_subset_addGroup ν.toAddGroupTopology hU
  obtain ⟨W, hW_nhds, hWW₁, hWqc⟩ := exists_quasiConvex_nhds_subset ν hW₁_nhds
  let E : Set (((Fin n → ℝ) × H) →ₜ+ UnitAddCircle) :=
    {χ | ∀ w ∈ W, χ w ∈ UnitAddCircle.polarBall}
  have hEcpt := isCompact_homPolar_of_compatible ν hW_nhds
  let ι₁ : (Fin n → ℝ) →ₜ+ ((Fin n → ℝ) × H) :=
    { toFun := fun x ↦ (x, 0), map_zero' := rfl, map_add' := fun _ _ ↦ by simp
      continuous_toFun := continuous_id.prodMk continuous_const }
  let ιK : K →ₜ+ ((Fin n → ℝ) × H) :=
    { toFun := fun k ↦ (0, k.1), map_zero' := rfl, map_add' := fun _ _ ↦ by ext <;> simp
      continuous_toFun := continuous_const.prodMk continuous_subtype_val }
  let E₁ := (fun χ : ((Fin n → ℝ) × H) →ₜ+ UnitAddCircle ↦ χ.comp ι₁) '' E
  let EK := (fun χ : ((Fin n → ℝ) × H) →ₜ+ UnitAddCircle ↦ χ.comp ιK) '' E
  have hEK_nhds : prepolar EK ∈ 𝓝 (0 : K) := by
    rw [show prepolar EK = ⋂ ψ ∈ EK, (fun k : K ↦ ψ k) ⁻¹' UnitAddCircle.polarBall by ext; simp]
    exact (Filter.biInter_mem (finite_of_isCompact_pointwise_of_compactSpace EK
      (isCompact_precomp_pointwise hEcpt ιK))).mpr fun ψ _ ↦
        ψ.continuous.continuousAt.preimage_mem_nhds
          (by simpa using UnitAddCircle.nhds_zero_polarBall)
  have hH_nhds : {h : H | ∀ χ ∈ E, χ (0, h) ∈ UnitAddCircle.polarBall} ∈ 𝓝 (0 : H) := by
    obtain ⟨U₀, hU₀_sub, hU₀_open, h0U₀⟩ := mem_nhds_iff.mp hEK_nhds
    refine mem_nhds_iff.mpr ⟨Subtype.val '' U₀, fun _ ⟨k, hkU₀, hkeq⟩ χ hχ ↦ ?_,
      K.isOpen.isOpenEmbedding_subtypeVal.isOpenMap U₀ hU₀_open, ⟨0, h0U₀, rfl⟩⟩
    subst hkeq; exact hU₀_sub hkU₀ (χ.comp ιK) ⟨χ, hχ, rfl⟩
  refine Filter.mem_of_superset ((nhds_prod_eq (x := (0 : Fin n → ℝ)) (y := (0 : H))).symm ▸
      Filter.prod_mem_prod
        (isEquicontinuous_of_isCompact_pointwise E₁ (isCompact_precomp_pointwise hEcpt ι₁))
        hH_nhds) fun ⟨x, h⟩ ⟨hx, hh⟩ ↦ ?_
  have hmem : ∀ z : (Fin n → ℝ) × H, (∀ χ ∈ E, χ z ∈ UnitAddCircle.polarBall) → z ∈ W :=
    fun z hz ↦ by
      rw [← hWqc, @mem_prepolar_iff ((Fin n → ℝ) × H) _ ν.toAddGroupTopology.toTopologicalSpace]
      intro ψ hψ
      exact hz (mkChar inferInstance (charHom ψ)
        ((ν.compatible_char (charHom ψ)).mp (charCont ψ))) fun w hw ↦ hψ w hw
  rw [show (x, h) = (x, (0 : H)) + ((0 : Fin n → ℝ), h) by simp]
  exact hW₁_add _ (hWW₁ (hmem (x, 0) fun χ hχ ↦ hx (χ.comp ι₁) ⟨χ, hχ, rfl⟩)) _
    (hWW₁ (hmem (0, h) fun χ hχ ↦ hh χ hχ))

end LocallyCompactMackey

section Witnesses

/-- `ℝ` is a Mackey group. -/
theorem isMackeyGroup_real : IsMackeyGroup ℝ := IsMackeyGroup.of_locallyCompactSpace ℝ

/-- `ℕ → ℝ` is a completely metrizable, non-locally-compact Mackey group. -/
theorem isMackeyGroup_pi_nat_real : IsMackeyGroup (ℕ → ℝ) :=
  IsMackeyGroup.of_isCompletelyMetrizableSpace (ℕ → ℝ)

/-- `Bohr ℤ` is not a Mackey group: the discrete topology on `Bohr ℤ` is compatible and strictly
finer than the Bohr topology. -/
theorem not_isMackeyGroup_bohr_int : ¬ IsMackeyGroup (Bohr ℤ) := by
  intro hM; have _ : IsLocallyQuasiConvex ℤ := IsLocallyQuasiConvex.of_discreteTopology ℤ
  let e : ℤ ≃+ Bohr ℤ :=
    { toFun := Bohr.toBohr, invFun := Bohr.ofBohr, left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl, map_add' := fun a b ↦ map_add Bohr.toBohr a b }
  have he : ∀ χ : Bohr ℤ →+ UnitAddCircle,
      Continuous χ ↔ Continuous (χ.comp e.toAddMonoidHom) := fun χ ↦
    ⟨fun _ ↦ continuous_of_discreteTopology, fun _ ↦ by
      rw [show (χ : Bohr ℤ → UnitAddCircle) = fun x ↦ (χ.comp e.toAddMonoidHom) (Bohr.ofBohr x)
        from rfl]
      exact Bohr.continuous_character _⟩
  let νDisc := CompatibleQuasiConvexTopology.congrOfCompatible e he
    (CompatibleQuasiConvexTopology.orig ℤ)
  have h0_open : IsOpen ({0} : Set (Bohr ℤ)) := by
    have h_ind : @IsOpen (Bohr ℤ) νDisc.toAddGroupTopology.toTopologicalSpace {0} := by
      rw [CompatibleQuasiConvexTopology.congrOfCompatible_apply_toAddGroupTopology,
        CompatibleQuasiConvexTopology.pushAddGroupTopology_toTopologicalSpace,
        show ({0} : Set (Bohr ℤ)) = e.symm ⁻¹' ({0} : Set ℤ) from
          Set.ext fun _ ↦ e.symm.map_eq_zero_iff.symm]
      exact @IsOpen.preimage (Bohr ℤ) ℤ (TopologicalSpace.induced e.symm inferInstance) _
        e.symm (@continuous_induced_dom (Bohr ℤ) ℤ e.symm inferInstance) {0} (isOpen_discrete _)
    exact @IsOpen.preimage (Bohr ℤ) (Bohr ℤ) _ νDisc.toAddGroupTopology.toTopologicalSpace id
      ((IsMackeyGroup.le_orig_iff_continuous_id νDisc).mp (hM.le_orig νDisc)) {0} h_ind
  exact Bohr.not_discreteTopology_bohr_int (discreteTopology_iff_isOpen_singleton_zero.mpr h0_open)

end Witnesses

end TopologicalAddGroup
end
