module

public import PaperLib.GroupTheory.Geometric.ConjugationNorm.Basic

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# The Dichotomy Property, Norm-Completeness, and Finite-Index Descent

This module formalizes the dichotomy property (`PaperLib.Group.HasDichotomyProperty`) and
norm-completeness (`PaperLib.TopologicalGroup.IsNormComplete`) for conjugation-invariant group
norms, together with finite-index descent and ascent of non-discreteness and profinite
completions, and positive and negative benchmarks separating discrete norms, finite groups, and
the connected circle-rotation completion on `Multiplicative ℤ`, all proved under standard Lean
axioms.

## Main definitions

* `PaperLib.Group.HasDichotomyProperty`: the dichotomy property for abstract groups (every
  non-discrete conjugation-invariant norm has a compact, totally disconnected completion).
* `PaperLib.GroupNorm.ConjInvariant.completionComapEquiv`: canonical topological group
  isomorphism `(ν.comap e.toMonoidHom e.injective).Completion ≃ₜ* ν.Completion`.
* `PaperLib.TopologicalGroup.IsNormComplete`: norm-completeness for topological groups (every
  non-discrete conjugation-invariant norm induces the ambient topology).

## Main results

* `PaperLib.Group.hasDichotomyProperty_def`, `PaperLib.Group.hasDichotomyProperty_iff`,
  `PaperLib.Group.hasDichotomyProperty_of_mulEquiv`,
  `PaperLib.GroupNorm.ConjInvariant.coe_completionComapEquiv_toCompletion`,
  `PaperLib.GroupNorm.ConjInvariant.isDiscrete_or_profinite_completion`: characterizations and
  group-isomorphism invariance of the dichotomy property.
* `PaperLib.TopologicalGroup.isNormComplete_def`, `PaperLib.TopologicalGroup.isNormComplete_iff`,
  `PaperLib.TopologicalGroup.isNormComplete_of_continuousMulEquiv`,
  `PaperLib.TopologicalGroup.hasDichotomyProperty_of_isNormComplete_of_profinite`:
  characterizations of norm-completeness, invariance under topological group isomorphism, and
  implication to the dichotomy property for profinite groups.
* `PaperLib.GroupNorm.ConjInvariant.isDiscrete_restrict_iff`,
  `PaperLib.GroupNorm.ConjInvariant.profinite_completion_restrict_iff`,
  `PaperLib.Group.hasDichotomyProperty_of_finiteIndex`: finite-index descent and ascent of
  non-discreteness, profinite completions, and the dichotomy property.
* `PaperLib.GroupNorm.ConjInvariant.surjective_toCompletion_of_isDiscrete`,
  `PaperLib.GroupNorm.ConjInvariant.discreteNorm_topology_eq_bot`,
  `PaperLib.Group.hasDichotomyProperty_of_finite`,
  `PaperLib.TopologicalGroup.isNormComplete_of_finite`,
  `PaperLib.Group.not_hasDichotomyProperty_multiplicative_int`,
  `PaperLib.TopologicalGroup.not_isNormComplete_multiplicative_int`: discrete, finite, and
  connected circle-rotation benchmarks.

## References

* Dmitri Burago, Sergei Ivanov, and Leonid Polterovich, *Conjugation-invariant norms on groups of
  geometric origin*, Adv. Stud. Pure Math. **52** (2008), 221–250, `doi:10.2969/aspm/05210221`.
* Luis Ribes and Pavel Zalesskii, *Profinite Groups*, 2nd ed., Springer, 2010,
  `doi:10.1007/978-3-642-01642-4`.
* John S. Wilson, *Profinite Groups*, Oxford University Press, 1998,
  `doi:10.1093/oso/9780198500827.001.0001`.
-/

public section

open Filter Topology

namespace PaperLib

private theorem denseRange_comp_surjective {α β γ : Type*} [TopologicalSpace γ]
    {g : β → γ} (hg : DenseRange g) {f : α → β} (hf : Function.Surjective f) :
    DenseRange (g ∘ f) := by
  rw [DenseRange, Set.range_comp, hf.range_eq, Set.image_univ]
  exact hg

private theorem isometry_toCompletion_comp_ofNormSpace {G : Type*} [_root_.Group G]
    (ν : GroupNorm.ConjInvariant G) :
    Isometry (fun x : ν.NormSpace ↦ ν.toCompletion (ν.ofNormSpace x)) :=
  Isometry.of_dist_eq fun x y ↦ by rw [ν.dist_toCompletion, ν.normSpace_dist_eq]

private theorem isDenseInducing_toCompletion_comp_ofNormSpace {G : Type*} [_root_.Group G]
    (ν : GroupNorm.ConjInvariant G) :
    IsDenseInducing (fun x : ν.NormSpace ↦ ν.toCompletion (ν.ofNormSpace x)) :=
  (isometry_toCompletion_comp_ofNormSpace ν).isUniformInducing.isDenseInducing
    (denseRange_comp_surjective ν.denseRange_toCompletion (ν.ofNormSpace).surjective)

/-! ### 1. Dichotomy Property and Norm-Completeness -/

namespace Group

/-- An abstract group `G` satisfies the **dichotomy property** if every non-discrete
conjugation-invariant norm on `G` has a profinite (compact, totally disconnected) completion. -/
@[expose]
def HasDichotomyProperty (G : Type*) [_root_.Group G] : Prop :=
  ∀ ν : GroupNorm.ConjInvariant G, ¬ ν.IsDiscrete →
    CompactSpace ν.Completion ∧ TotallyDisconnectedSpace ν.Completion

/-- Definitional unfolding of `PaperLib.Group.HasDichotomyProperty`. -/
theorem hasDichotomyProperty_def (G : Type*) [_root_.Group G] :
    HasDichotomyProperty G =
      ∀ ν : GroupNorm.ConjInvariant G, ¬ ν.IsDiscrete →
        CompactSpace ν.Completion ∧ TotallyDisconnectedSpace ν.Completion :=
  rfl

/-- Characterization of `PaperLib.Group.HasDichotomyProperty`. -/
@[grind =]
theorem hasDichotomyProperty_iff (G : Type*) [_root_.Group G] :
    HasDichotomyProperty G ↔
      ∀ ν : GroupNorm.ConjInvariant G, ¬ ν.IsDiscrete →
        CompactSpace ν.Completion ∧ TotallyDisconnectedSpace ν.Completion :=
  Iff.rfl

end Group

namespace GroupNorm.ConjInvariant

private noncomputable def completionComapFun {G H : Type*} [_root_.Group G] [_root_.Group H]
    (ν : GroupNorm.ConjInvariant G) (e : H ≃* G) :
    (ν.comap (e : H →* G) e.injective).Completion → ν.Completion :=
  let νH := ν.comap (e : H →* G) e.injective
  (isDenseInducing_toCompletion_comp_ofNormSpace νH).extend
    (fun x ↦ ν.toCompletion (e (νH.ofNormSpace x)))

private theorem isometry_comap_toCompletion {G H : Type*} [_root_.Group G] [_root_.Group H]
    (ν : GroupNorm.ConjInvariant G) (e : H ≃* G) :
    Isometry (fun x : (ν.comap (e : H →* G) e.injective).NormSpace ↦
      ν.toCompletion (e ((ν.comap (e : H →* G) e.injective).ofNormSpace x))) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [ν.dist_toCompletion, ← map_inv, ← map_mul,
      (ν.comap (e : H →* G) e.injective).normSpace_dist_eq, ν.comap_apply]
    rfl

private theorem completionComapFun_toCompletion {G H : Type*} [_root_.Group G] [_root_.Group H]
    (ν : GroupNorm.ConjInvariant G) (e : H ≃* G) (h : H) :
    completionComapFun ν e ((ν.comap (e : H →* G) e.injective).toCompletion h) =
      ν.toCompletion (e h) := by
  let νH := ν.comap (e : H →* G) e.injective
  have h1 : νH.toCompletion (νH.ofNormSpace (νH.toNormSpace h)) = νH.toCompletion h := by
    rw [νH.ofNormSpace_toNormSpace]
  have h2 : ν.toCompletion (e (νH.ofNormSpace (νH.toNormSpace h))) = ν.toCompletion (e h) := by
    rw [νH.ofNormSpace_toNormSpace]
  rw [← h1, ← h2]
  exact (isDenseInducing_toCompletion_comp_ofNormSpace νH).extend_eq
    (isometry_comap_toCompletion ν e).continuous (νH.toNormSpace h)

/-- Canonical topological group isomorphism between the completion of the pullback norm
`ν.comap (e : H →* G) e.injective` along a group isomorphism `e : H ≃* G` and `ν.Completion`. -/
noncomputable def completionComapEquiv {G H : Type*} [_root_.Group G] [_root_.Group H]
    (ν : GroupNorm.ConjInvariant G) (e : H ≃* G) :
    (ν.comap (e : H →* G) e.injective).Completion ≃ₜ* ν.Completion := by
  let νH := ν.comap (e : H →* G) e.injective
  let ιH : νH.NormSpace → νH.Completion := fun x ↦ νH.toCompletion (νH.ofNormSpace x)
  let ιG : νH.NormSpace → ν.Completion := fun x ↦ ν.toCompletion (e (νH.ofNormSpace x))
  have hιH_iso : Isometry ιH := isometry_toCompletion_comp_ofNormSpace νH
  have hιG_iso : Isometry ιG := isometry_comap_toCompletion ν e
  have hιG_dense : DenseRange ιG :=
    denseRange_comp_surjective
      (denseRange_comp_surjective ν.denseRange_toCompletion e.surjective)
      (νH.ofNormSpace).surjective
  have hidH : IsDenseInducing ιH := isDenseInducing_toCompletion_comp_ofNormSpace νH
  let φFun : νH.Completion → ν.Completion := completionComapFun ν e
  have hφ_ui : IsUniformInducing φFun :=
    hidH.isUniformInducing_extend hιH_iso.isUniformInducing hιG_iso.isUniformInducing
  have hφ_cont : Continuous φFun := hφ_ui.uniformContinuous.continuous
  have hφ_eq : ∀ h : H, φFun (νH.toCompletion h) = ν.toCompletion (e h) :=
    completionComapFun_toCompletion ν e
  have hφ_mul : ∀ x y : νH.Completion, φFun (x * y) = φFun x * φFun y := by
    have hmul_dense : ∀ (x : νH.Completion) (b : H),
        φFun (x * νH.toCompletion b) = φFun x * φFun (νH.toCompletion b) := by
      intro x b
      have heq : (fun z ↦ φFun (z * νH.toCompletion b)) =
          (fun z ↦ φFun z * φFun (νH.toCompletion b)) :=
        νH.denseRange_toCompletion.equalizer
          (hφ_cont.comp (continuous_id.mul continuous_const))
          (hφ_cont.mul continuous_const)
          (funext fun a ↦ by
            dsimp
            rw [← map_mul νH.toCompletion, hφ_eq, hφ_eq, hφ_eq, map_mul, map_mul])
      exact congrFun heq x
    intro x y
    have heq : (fun z ↦ φFun (x * z)) = (fun z ↦ φFun x * φFun z) :=
      νH.denseRange_toCompletion.equalizer
        (hφ_cont.comp (continuous_const.mul continuous_id))
        (continuous_const.mul hφ_cont)
        (funext fun b ↦ hmul_dense x b)
    exact congrFun heq y
  have hφ_one : φFun 1 = 1 := by
    rw [← map_one νH.toCompletion, hφ_eq, map_one, map_one]
  let Φ : νH.Completion →* ν.Completion :=
    { toFun := φFun
      map_one' := hφ_one
      map_mul' := hφ_mul }
  have hφ_surj : Function.Surjective Φ := by
    have hclosed : IsClosed (Set.range φFun) := hφ_ui.isComplete_range.isClosed
    have hsub : Set.range ιG ⊆ Set.range φFun := by
      rintro _ ⟨x, rfl⟩
      exact ⟨ιH x, hidH.extend_eq hιG_iso.continuous x⟩
    have huniv : Set.range φFun = Set.univ := by
      rw [← Set.univ_subset_iff, ← hιG_dense.closure_range]
      exact closure_minimal hsub hclosed
    intro z
    have hz : z ∈ Set.range φFun := huniv ▸ Set.mem_univ z
    exact hz
  have hφ_emb : Topology.IsEmbedding Φ := hφ_ui.isUniformEmbedding.isEmbedding
  exact ContinuousMulEquiv.mk' (hφ_emb.toHomeomorphOfSurjective hφ_surj) (map_mul Φ)

/-- Evaluating `completionComapEquiv` on `(ν.comap (e : H →* G) e.injective).toCompletion h`
returns `ν.toCompletion (e h)`. -/
@[simp, grind =]
theorem coe_completionComapEquiv_toCompletion {G H : Type*} [_root_.Group G] [_root_.Group H]
    (ν : GroupNorm.ConjInvariant G) (e : H ≃* G) (h : H) :
    ν.completionComapEquiv e ((ν.comap (e : H →* G) e.injective).toCompletion h) =
      ν.toCompletion (e h) := by
  change completionComapFun ν e ((ν.comap (e : H →* G) e.injective).toCompletion h) =
    ν.toCompletion (e h)
  exact completionComapFun_toCompletion ν e h

/-- Under `PaperLib.Group.HasDichotomyProperty G`, every conjugation-invariant group norm on `G`
is either discrete or has a profinite completion. -/
theorem isDiscrete_or_profinite_completion {G : Type*} [_root_.Group G]
    (hG : Group.HasDichotomyProperty G) (ν : GroupNorm.ConjInvariant G) :
    ν.IsDiscrete ∨ (CompactSpace ν.Completion ∧ TotallyDisconnectedSpace ν.Completion) := by
  by_cases h : ν.IsDiscrete
  · exact Or.inl h
  · exact Or.inr (hG ν h)

end GroupNorm.ConjInvariant

namespace Group

/-- `PaperLib.Group.HasDichotomyProperty` transfers backward along a group isomorphism
`H ≃* G`. -/
theorem hasDichotomyProperty_of_mulEquiv {G H : Type*} [_root_.Group G] [_root_.Group H]
    (e : H ≃* G) (hG : HasDichotomyProperty G) : HasDichotomyProperty H := by
  intro ν hnd
  let ν' : GroupNorm.ConjInvariant G := ν.comap e.symm.toMonoidHom e.symm.injective
  have hnd' : ¬ ν'.IsDiscrete := by
    rwa [GroupNorm.ConjInvariant.isDiscrete_comap_equiv ν e.symm]
  obtain ⟨hcomp, htd⟩ := hG ν' hnd'
  have hν_eq : ν'.comap (e : H →* G) e.injective = ν := by
    ext h
    simp [ν']
  let Φ := (ν'.completionComapEquiv e).toHomeomorph
  have hcomp' : CompactSpace (ν'.comap (e : H →* G) e.injective).Completion :=
    Φ.symm.compactSpace
  have htd' : TotallyDisconnectedSpace (ν'.comap (e : H →* G) e.injective).Completion :=
    Φ.symm.totallyDisconnectedSpace
  rw [← hν_eq]
  exact ⟨hcomp', htd'⟩

end Group

namespace TopologicalGroup

/-- A topological group `(G, t)` is **norm-complete** if every non-discrete conjugation-invariant
group norm on `G` induces the given topology `t`. -/
@[expose]
def IsNormComplete (G : Type*) [_root_.Group G] [t : TopologicalSpace G] : Prop :=
  ∀ ν : GroupNorm.ConjInvariant G, ¬ ν.IsDiscrete → ν.topology = t

/-- Definitional unfolding of `PaperLib.TopologicalGroup.IsNormComplete`. -/
theorem isNormComplete_def (G : Type*) [_root_.Group G] [t : TopologicalSpace G] :
    IsNormComplete G = ∀ ν : GroupNorm.ConjInvariant G, ¬ ν.IsDiscrete → ν.topology = t :=
  rfl

/-- Characterization of `PaperLib.TopologicalGroup.IsNormComplete`. -/
@[grind =]
theorem isNormComplete_iff (G : Type*) [_root_.Group G] [t : TopologicalSpace G] :
    IsNormComplete G ↔ ∀ ν : GroupNorm.ConjInvariant G, ¬ ν.IsDiscrete → ν.topology = t :=
  Iff.rfl

/-- `PaperLib.TopologicalGroup.IsNormComplete` transfers backward along a topological group
isomorphism `H ≃ₜ* G`. -/
theorem isNormComplete_of_continuousMulEquiv {G H : Type*} [_root_.Group G]
    [tG : TopologicalSpace G] [_root_.Group H] [tH : TopologicalSpace H]
    (e : H ≃ₜ* G) (hG : IsNormComplete G) :
    IsNormComplete H := by
  intro ν hnd
  let ν' : GroupNorm.ConjInvariant G :=
    ν.comap e.toMulEquiv.symm.toMonoidHom e.toMulEquiv.symm.injective
  have hnd' : ¬ ν'.IsDiscrete := by
    rwa [GroupNorm.ConjInvariant.isDiscrete_comap_equiv ν e.toMulEquiv.symm]
  have htopG : ν'.topology = tG := hG ν' hnd'
  have _ : IsTopologicalGroup G := by
    rw [← htopG]
    exact ν'.isTopologicalGroup_topology
  have _ : IsTopologicalGroup H :=
    e.toHomeomorph.isInducing.isTopologicalGroup e.toMulEquiv.toMonoidHom
  rw [ν.topology_eq_iff]
  constructor
  · intro ε hε
    have hmemG : {g : G | ν' g < ε} ∈ @nhds G ν'.topology 1 :=
      (ν'.mem_nhds_one_topology_iff).mpr ⟨ε, hε, Set.Subset.rfl⟩
    rw [htopG] at hmemG
    have hpre : e ⁻¹' {g : G | ν' g < ε} ∈ nhds (1 : H) :=
      (e.continuous.tendsto' (1 : H) (1 : G) (map_one e)) hmemG
    refine mem_of_superset hpre fun h hh ↦ ?_
    simpa [ν'] using hh
  · intro U hU
    let S : Set G := e.symm ⁻¹' U
    have hmemG : S ∈ @nhds G tG 1 :=
      (e.symm.continuous.tendsto' (1 : G) (1 : H) (map_one e.symm)) hU
    rw [← htopG] at hmemG
    obtain ⟨ε, hε, hsub⟩ := (ν'.mem_nhds_one_topology_iff).mp hmemG
    refine ⟨ε, hε, fun h hh ↦ ?_⟩
    have hmem' : ν' (e h) < ε := by simpa [ν'] using hh
    have heh : e.symm (e h) ∈ U := hsub hmem'
    simpa using heh

/-- A profinite group that is norm-complete satisfies the dichotomy property. -/
theorem hasDichotomyProperty_of_isNormComplete_of_profinite {G : Type*} [_root_.Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsNormComplete G) : Group.HasDichotomyProperty G := by
  intro ν hnd
  have htop : ν.topology = ‹TopologicalSpace G› := hG ν hnd
  refine ν.profinite_completion_of_forall_pos_exists_finiteIndex fun ε hε ↦ ?_
  have hnhd : {g : G | ν g < ε} ∈ nhds (1 : G) := ((ν.topology_eq_iff.mp htop).1) ε hε
  have _ : T2Space G := IsTopologicalGroup.t2Space_iff_one_closed.mpr <| by
    rw [← connectedComponent_eq_singleton (1 : G)]; exact isClosed_connectedComponent
  obtain ⟨V, hV_sub, hV_open, h1V⟩ := mem_nhds_iff.mp hnhd
  obtain ⟨N, hNV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV_open h1V
  have _ : Finite (G ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  exact ⟨N.toSubgroup, Subgroup.finiteIndex_of_finite_quotient,
    fun u hu ↦ (hV_sub (hNV hu)).le⟩

end TopologicalGroup

/-! ### 2. Finite-Index Descent and Ascent -/

section FiniteIndex

/-- For a finite-index subgroup `N ≤ G`, the restriction `ν.restrict N` is discrete if and only
if `ν` is discrete on `G`. -/
theorem GroupNorm.ConjInvariant.isDiscrete_restrict_iff {G : Type*} [_root_.Group G]
    (ν : GroupNorm.ConjInvariant G) (N : Subgroup G) [N.FiniteIndex] :
    (ν.restrict N).IsDiscrete ↔ ν.IsDiscrete := by
  rw [← not_iff_not]
  constructor
  · intro hnd
    rw [ν.not_isDiscrete_iff]
    intro ε hε
    obtain ⟨x, hx1, hlt⟩ := (ν.restrict N).not_isDiscrete_iff.mp hnd ε hε
    exact ⟨x.1, fun h1 ↦ hx1 (Subtype.ext h1), by simpa using hlt⟩
  · intro hnd
    rw [(ν.restrict N).not_isDiscrete_iff]
    intro ε hε
    obtain ⟨g0, hg0_ne, hg0_lt⟩ := ν.not_isDiscrete_iff.mp hnd (ε / 2) (half_pos hε)
    have hstep : ∀ g : G, g ≠ 1 → ∃ g' : G, g' ≠ 1 ∧ ν g' < ν g := by
      intro g hg
      have hnonneg : 0 ≤ ν g := by
        have hnorm : ‖ν.toNormSpace g‖ = ν g := by
          rw [ν.normSpace_norm_eq, ν.ofNormSpace_toNormSpace]
        rw [← hnorm]
        exact norm_nonneg' (ν.toNormSpace g)
      have hpos : 0 < ν g := by
        refine lt_of_le_of_ne hnonneg ?_
        intro h0
        exact hg (eq_one_of_map_eq_zero ν h0.symm)
      exact ν.not_isDiscrete_iff.mp hnd (ν g) hpos
    let seq : ℕ → {g : G // g ≠ 1 ∧ ν g < ε / 2} := fun k ↦
      Nat.rec ⟨g0, hg0_ne, hg0_lt⟩ (fun _ prev ↦
        let h := hstep prev.1 prev.2.1
        ⟨Classical.choose h, (Classical.choose_spec h).1,
          (Classical.choose_spec h).2.trans prev.2.2⟩) k
    have hanti : StrictAnti (fun k : ℕ ↦ ν (seq k).1) := by
      refine strictAnti_nat_of_succ_lt fun k ↦ ?_
      change ν (Classical.choose (hstep (seq k).1 (seq k).2.1)) < ν (seq k).1
      exact (Classical.choose_spec (hstep (seq k).1 (seq k).2.1)).2
    have hinj : Function.Injective (fun k : ℕ ↦ (seq k).1) := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hanti hlt).ne' (congrArg ν hij)
      · exact (hanti hgt).ne (congrArg ν hij)
    have _ : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
    let _ : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
    have hcard : Fintype.card (G ⧸ N) < Fintype.card (Fin (N.index + 1)) := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
      exact Nat.lt_succ_self N.index
    obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (N.index + 1) ↦ (QuotientGroup.mk (seq i.1).1 : G ⧸ N)) hcard
    have hmemN : (seq i.1).1⁻¹ * (seq j.1).1 ∈ N := QuotientGroup.eq.mp hij_eq
    have hne1 : (seq i.1).1⁻¹ * (seq j.1).1 ≠ 1 := by
      intro h1
      have heq := inv_mul_eq_one.mp h1
      exact hij_ne (Fin.ext (hinj heq))
    refine ⟨⟨(seq i.1).1⁻¹ * (seq j.1).1, hmemN⟩, fun h1 ↦ hne1 (congrArg Subtype.val h1), ?_⟩
    calc
      (ν.restrict N) ⟨(seq i.1).1⁻¹ * (seq j.1).1, hmemN⟩ =
          ν ((seq i.1).1⁻¹ * (seq j.1).1) := ν.restrict_apply N _
      _ ≤ ν ((seq i.1).1⁻¹) + ν (seq j.1).1 := map_mul_le_add ν _ _
      _ = ν (seq i.1).1 + ν (seq j.1).1 := by rw [map_inv_eq_map]
      _ < ε / 2 + ε / 2 := add_lt_add (seq i.1).2.2 (seq j.1).2.2
      _ = ε := add_halves ε

/-- For a finite-index subgroup `N ≤ G`, `(ν.restrict N).Completion` is profinite if and only if
`ν.Completion` is profinite. -/
theorem GroupNorm.ConjInvariant.profinite_completion_restrict_iff {G : Type*} [_root_.Group G]
    (ν : GroupNorm.ConjInvariant G) (N : Subgroup G) [N.FiniteIndex] :
    (CompactSpace (ν.restrict N).Completion ∧
      TotallyDisconnectedSpace (ν.restrict N).Completion) ↔
      (CompactSpace ν.Completion ∧ TotallyDisconnectedSpace ν.Completion) := by
  let K : Subgroup ν.Completion := (N.map ν.toCompletion).topologicalClosure
  let e : (ν.restrict N).Completion ≃ₜ* K := ν.completionSubgroupEquiv N
  have hK_closed : IsClosed (K : Set ν.Completion) := Subgroup.isClosed_topologicalClosure _
  have hK_open : IsOpen (K : Set ν.Completion) :=
    ν.isOpen_topologicalClosure_map_toCompletion N
  have hK_fi : K.FiniteIndex := ν.finiteIndex_topologicalClosure_map_toCompletion N
  constructor
  · rintro ⟨hcomp, htd⟩
    have hK_comp : CompactSpace K := e.toHomeomorph.compactSpace
    have hK_td : TotallyDisconnectedSpace K := e.toHomeomorph.totallyDisconnectedSpace
    have _ : Finite (ν.Completion ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
    have huniv : (Set.univ : Set ν.Completion) =
        ⋃ c : ν.Completion ⧸ K, (fun x : K ↦ Quotient.out c * (x : ν.Completion)) '' Set.univ := by
      ext z
      refine ⟨fun _ ↦ Set.mem_iUnion.mpr ⟨QuotientGroup.mk z, ?_⟩, fun _ ↦ Set.mem_univ z⟩
      have hzK : (Quotient.out (QuotientGroup.mk z : ν.Completion ⧸ K))⁻¹ * z ∈ K := by
        rw [← QuotientGroup.leftRel_apply]
        exact Quotient.exact (Quotient.out_eq (QuotientGroup.mk z : ν.Completion ⧸ K))
      refine ⟨⟨_, hzK⟩, Set.mem_univ _, ?_⟩
      simp
    have hcomp_univ : IsCompact (Set.univ : Set ν.Completion) := by
      rw [huniv]
      refine isCompact_iUnion fun c ↦ isCompact_univ.image ?_
      exact continuous_const.mul continuous_subtype_val
    refine ⟨isCompact_univ_iff.mp hcomp_univ, ⟨fun s _ hs a ha b hb ↦ ?_⟩⟩
    let aK : Set ν.Completion := (fun z : ν.Completion ↦ a⁻¹ * z) ⁻¹' (K : Set ν.Completion)
    have haK_clopen : IsClopen aK :=
      ⟨hK_closed.preimage (continuous_const.mul continuous_id),
        hK_open.preimage (continuous_const.mul continuous_id)⟩
    have ha_mem : a ∈ aK := by
      change a⁻¹ * a ∈ K
      simp
    have hs_sub : s ⊆ aK := hs.subset_isClopen haK_clopen ⟨a, ha, ha_mem⟩
    let s' : Set ν.Completion := (fun z : ν.Completion ↦ a⁻¹ * z) '' s
    have hs'_pre : IsPreconnected s' :=
      hs.image _ (continuous_const.mul continuous_id).continuousOn
    have hs'_sub : s' ⊆ (K : Set ν.Completion) := by
      rintro _ ⟨z, hz, rfl⟩
      exact hs_sub hz
    have hK_itd : IsTotallyDisconnected (K : Set ν.Completion) :=
      totallyDisconnectedSpace_subtype_iff.mp hK_td
    have hsub : s'.Subsingleton := hK_itd s' hs'_sub hs'_pre
    have heq := hsub ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact mul_left_cancel heq
  · rintro ⟨hcomp, htd⟩
    have hK_comp : CompactSpace K := isCompact_iff_compactSpace.mp hK_closed.isCompact
    have hK_td : TotallyDisconnectedSpace K := inferInstance
    exact ⟨e.symm.toHomeomorph.compactSpace, e.symm.toHomeomorph.totallyDisconnectedSpace⟩

/-- **Finite-index ascent of the dichotomy property.** If a finite-index subgroup `N ≤ G`
satisfies the dichotomy property, then `G` also satisfies the dichotomy property. -/
theorem Group.hasDichotomyProperty_of_finiteIndex {G : Type*} [_root_.Group G] {N : Subgroup G}
    [N.FiniteIndex] (hN : Group.HasDichotomyProperty N) : Group.HasDichotomyProperty G := by
  intro ν hnd
  have hndN : ¬ (ν.restrict N).IsDiscrete :=
    mt (ν.isDiscrete_restrict_iff N).mp hnd
  exact (ν.profinite_completion_restrict_iff N).mp (hN (ν.restrict N) hndN)

end FiniteIndex

/-! ### 3. Discrete, Finite, and Connected Circle-Rotation Benchmarks -/

section Benchmarks

/-- For any discrete conjugation-invariant group norm `ν`, the canonical embedding
`ν.toCompletion : G →* ν.Completion` is surjective. -/
theorem GroupNorm.ConjInvariant.surjective_toCompletion_of_isDiscrete {G : Type*} [_root_.Group G]
    {ν : GroupNorm.ConjInvariant G} (hν : ν.IsDiscrete) :
    Function.Surjective ν.toCompletion := by
  obtain ⟨ε, hε, hle⟩ := (ν.isDiscrete_iff).mp hν
  intro z
  obtain ⟨_, ⟨g, rfl⟩, hdg⟩ :=
    Metric.mem_closure_iff.mp (ν.denseRange_toCompletion z) (ε / 2) (half_pos hε)
  refine ⟨g, ?_⟩
  by_contra hne
  have hr : 0 < min (ε / 2) (dist z (ν.toCompletion g)) :=
    lt_min (half_pos hε) (dist_pos.mpr (Ne.symm hne))
  obtain ⟨_, ⟨h, rfl⟩, hdh⟩ := Metric.mem_closure_iff.mp (ν.denseRange_toCompletion z) _ hr
  have hne_gh : g ≠ h := by
    intro hEq
    subst hEq
    exact (lt_min_iff.mp hdh).2.false
  have hlt : ν (g⁻¹ * h) < ε := by
    calc
      ν (g⁻¹ * h) = dist (ν.toCompletion g) (ν.toCompletion h) := (ν.dist_toCompletion g h).symm
      _ ≤ dist (ν.toCompletion g) z + dist z (ν.toCompletion h) := dist_triangle _ _ _
      _ = dist z (ν.toCompletion g) + dist z (ν.toCompletion h) := by rw [dist_comm]
      _ < ε / 2 + ε / 2 := add_lt_add hdg (lt_min_iff.mp hdh).1
      _ = ε := add_halves ε
  have hge := hle (g⁻¹ * h) (fun h1 ↦ hne_gh (inv_mul_eq_one.mp h1))
  linarith

/-- The discrete norm `PaperLib.GroupNorm.ConjInvariant.discreteNorm G` induces the discrete
topology `⊥` on `G`. -/
theorem GroupNorm.ConjInvariant.discreteNorm_topology_eq_bot (G : Type*) [_root_.Group G] :
    (GroupNorm.ConjInvariant.discreteNorm G).topology = ⊥ := by
  have hdisc := GroupNorm.ConjInvariant.isDiscrete_discreteNorm G
  rw [GroupNorm.ConjInvariant.isDiscrete_def] at hdisc
  exact @DiscreteTopology.eq_bot G (GroupNorm.ConjInvariant.discreteNorm G).topology hdisc

/-- Every finite group satisfies the dichotomy property vacuously. -/
theorem Group.hasDichotomyProperty_of_finite (G : Type*) [_root_.Group G] [Finite G] :
    Group.HasDichotomyProperty G :=
  fun ν hnd ↦ absurd ν.isDiscrete_of_finite hnd

/-- Every finite topological group is norm-complete vacuously. -/
theorem TopologicalGroup.isNormComplete_of_finite (G : Type*) [_root_.Group G] [Finite G]
    [TopologicalSpace G] : TopologicalGroup.IsNormComplete G :=
  fun ν hnd ↦ absurd ν.isDiscrete_of_finite hnd

private noncomputable def irrationalCircleNorm :
    GroupNorm.ConjInvariant (Multiplicative ℤ) where
  toFun x := ‖(((Multiplicative.toAdd x : ℤ) : ℝ) * Real.sqrt 2 : AddCircle (1 : ℝ))‖
  map_one' := by simp
  mul_le' x y := by
    have hadd : ((((Multiplicative.toAdd (x * y) : ℤ) : ℝ) * Real.sqrt 2 : AddCircle (1 : ℝ))) =
        (((Multiplicative.toAdd x : ℤ) : ℝ) * Real.sqrt 2 : AddCircle (1 : ℝ)) +
          (((Multiplicative.toAdd y : ℤ) : ℝ) * Real.sqrt 2 : AddCircle (1 : ℝ)) := by
      simp [toAdd_mul, Int.cast_add, add_mul, QuotientAddGroup.mk_add]
    rw [hadd]
    exact norm_add_le _ _
  inv' x := by
    have hneg : ((((Multiplicative.toAdd x⁻¹ : ℤ) : ℝ) * Real.sqrt 2 : AddCircle (1 : ℝ))) =
        -(((Multiplicative.toAdd x : ℤ) : ℝ) * Real.sqrt 2 : AddCircle (1 : ℝ)) := by
      simp [toAdd_inv, Int.cast_neg, neg_mul, QuotientAddGroup.mk_neg]
    rw [hneg, norm_neg]
  eq_one_of_map_eq_zero' x hx := by
    rw [norm_eq_zero] at hx
    change (((Multiplicative.toAdd x : ℤ) : ℝ) * Real.sqrt 2 : AddCircle (1 : ℝ)) = 0 at hx
    rw [QuotientAddGroup.eq_zero_iff] at hx
    obtain ⟨k, hk⟩ := hx
    change k • (1 : ℝ) = ((Multiplicative.toAdd x : ℤ) : ℝ) * Real.sqrt 2 at hk
    rw [zsmul_eq_mul, mul_one] at hk
    by_contra hx1
    have hn0 : Multiplicative.toAdd x ≠ 0 := fun h0 ↦ hx1 (by simpa using h0)
    have hn0R : ((Multiplicative.toAdd x : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn0
    have hrat : Real.sqrt 2 = (k : ℝ) / ((Multiplicative.toAdd x : ℤ) : ℝ) := by
      field_simp [hn0R]
      linarith
    exact irrational_sqrt_two.ne_rational k (Multiplicative.toAdd x) hrat
  isConjInvariant' := GroupSeminorm.isConjInvariant_of_commGroup _

private theorem irrationalCircleNorm_apply (x : Multiplicative ℤ) :
    irrationalCircleNorm x =
      ‖(((Multiplicative.toAdd x : ℤ) : ℝ) * Real.sqrt 2 : AddCircle (1 : ℝ))‖ :=
  rfl

private theorem denseRange_irrationalCircle :
    DenseRange (fun n : ℤ ↦ ((n : ℝ) * Real.sqrt 2 : AddCircle (1 : ℝ))) := by
  have hirr : Irrational (Real.sqrt 2 / (1 : ℝ)) := by simpa using irrational_sqrt_two
  have hdense := AddCircle.denseRange_zsmul_coe_iff.mpr hirr
  have hfun : (fun n : ℤ ↦ n • (Real.sqrt 2 : AddCircle (1 : ℝ))) =
      fun n : ℤ ↦ ((n : ℝ) * Real.sqrt 2 : AddCircle (1 : ℝ)) := by
    ext n
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  rwa [← hfun]

private theorem not_isDiscrete_irrationalCircleNorm :
    ¬ irrationalCircleNorm.IsDiscrete := by
  rw [irrationalCircleNorm.not_isDiscrete_iff]
  intro ε hε
  let x : ℝ := min (ε / 2) (1 / 4)
  have hx_pos : 0 < x := lt_min (half_pos hε) (by norm_num)
  have hx_abs : |x| = x := abs_of_pos hx_pos
  have hx_le_half : |x| ≤ |(1 : ℝ)| / 2 := by
    rw [hx_abs, abs_one]
    exact (min_le_right _ _).trans (by norm_num)
  have hnorm_x : ‖(x : AddCircle (1 : ℝ))‖ = x := by
    rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr hx_le_half, hx_abs]
  obtain ⟨n, hn⟩ :=
    Metric.denseRange_iff.mp denseRange_irrationalCircle (x : AddCircle (1 : ℝ)) x hx_pos
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, zero_mul, AddCircle.coe_zero, dist_zero_right, hnorm_x] at hn
    exact lt_irrefl x hn
  refine ⟨Multiplicative.ofAdd n, fun h1 ↦ hn0 (by simpa using congrArg Multiplicative.toAdd h1),
    ?_⟩
  rw [dist_comm] at hn
  have hdx : dist (x : AddCircle (1 : ℝ)) 0 = x := by
    simpa [dist_zero_right] using hnorm_x
  calc
    irrationalCircleNorm (Multiplicative.ofAdd n) =
        dist (((n : ℝ) * Real.sqrt 2 : AddCircle (1 : ℝ))) 0 := by
      simp [irrationalCircleNorm_apply, dist_zero_right]
    _ ≤ dist (((n : ℝ) * Real.sqrt 2 : AddCircle (1 : ℝ))) (x : AddCircle (1 : ℝ)) +
        dist (x : AddCircle (1 : ℝ)) 0 := dist_triangle _ _ _
    _ < x + x := add_lt_add_of_lt_of_le hn hdx.le
    _ ≤ ε / 2 + ε / 2 := add_le_add (min_le_left _ _) (min_le_left _ _)
    _ = ε := add_halves ε

private theorem not_profinite_completion_irrationalCircleNorm :
    ¬ (CompactSpace irrationalCircleNorm.Completion ∧
      TotallyDisconnectedSpace irrationalCircleNorm.Completion) := by
  let ν := irrationalCircleNorm
  let ι : ν.NormSpace → ν.Completion := fun x ↦ ν.toCompletion (ν.ofNormSpace x)
  let f : ν.NormSpace → AddCircle (1 : ℝ) :=
    fun x ↦ (((Multiplicative.toAdd (ν.ofNormSpace x) : ℤ) : ℝ) * Real.sqrt 2 : AddCircle (1 : ℝ))
  have hf_iso : Isometry f := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [dist_comm (f x) (f y), dist_eq_norm, ν.normSpace_dist_eq, irrationalCircleNorm_apply]
    have hsub :
        (((Multiplicative.toAdd ((ν.ofNormSpace x)⁻¹ * ν.ofNormSpace y) : ℤ) : ℝ) *
          Real.sqrt 2 : AddCircle (1 : ℝ)) = f y - f x := by
      simp [f, toAdd_mul, toAdd_inv, Int.cast_add, Int.cast_neg, add_mul, neg_mul,
        QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg, sub_eq_add_neg, add_comm]
    rw [hsub]
  have hf_dense : DenseRange f := by
    have hsurj :
        Function.Surjective (fun x : ν.NormSpace ↦ Multiplicative.toAdd (ν.ofNormSpace x)) :=
      fun n ↦ ⟨ν.toNormSpace (Multiplicative.ofAdd n), by simp⟩
    exact denseRange_comp_surjective denseRange_irrationalCircle hsurj
  have hid : IsDenseInducing ι := isDenseInducing_toCompletion_comp_ofNormSpace ν
  have _ : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let φ : ν.Completion → AddCircle (1 : ℝ) := hid.extend f
  have hφ_ui : IsUniformInducing φ :=
    hid.isUniformInducing_extend (isometry_toCompletion_comp_ofNormSpace ν).isUniformInducing
      hf_iso.isUniformInducing
  have hφ_closed : IsClosed (Set.range φ) := hφ_ui.isComplete_range.isClosed
  have hφ_sub : Set.range f ⊆ Set.range φ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨ι x, hid.extend_eq hf_iso.continuous x⟩
  have hφ_surj : Function.Surjective φ := by
    have huniv : Set.range φ = Set.univ := by
      rw [← Set.univ_subset_iff, ← hf_dense.closure_range]
      exact closure_minimal hφ_sub hφ_closed
    intro y
    have hy : y ∈ Set.range φ := huniv ▸ Set.mem_univ y
    exact hy
  let e : ν.Completion ≃ₜ AddCircle (1 : ℝ) :=
    hφ_ui.isUniformEmbedding.isEmbedding.toHomeomorphOfSurjective hφ_surj
  rintro ⟨_, htd⟩
  have _ : TotallyDisconnectedSpace (AddCircle (1 : ℝ)) := e.totallyDisconnectedSpace
  have hsub : (Set.univ : Set (AddCircle (1 : ℝ))).Subsingleton :=
    isTotallyDisconnected_of_totallyDisconnectedSpace (Set.univ : Set (AddCircle (1 : ℝ)))
      Set.univ Set.Subset.rfl isPreconnected_univ
  have hne : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
    intro h0
    have hn : ‖((1 / 2 : ℝ) : AddCircle (1 : ℝ))‖ = 0 := by rw [h0, norm_zero]
    rw [AddCircle.norm_half_period_eq, abs_one] at hn
    norm_num at hn
  exact hne (hsub (Set.mem_univ _) (Set.mem_univ _))

/-- `Multiplicative ℤ` fails the dichotomy property. -/
theorem Group.not_hasDichotomyProperty_multiplicative_int :
    ¬ Group.HasDichotomyProperty (Multiplicative ℤ) := by
  intro h
  exact not_profinite_completion_irrationalCircleNorm
    (h irrationalCircleNorm not_isDiscrete_irrationalCircleNorm)

/-- `Multiplicative ℤ` equipped with the discrete topology is not norm-complete. -/
theorem TopologicalGroup.not_isNormComplete_multiplicative_int :
    ¬ TopologicalGroup.IsNormComplete (Multiplicative ℤ) := by
  intro h
  have htop := h irrationalCircleNorm not_isDiscrete_irrationalCircleNorm
  have hdisc : @DiscreteTopology (Multiplicative ℤ) irrationalCircleNorm.topology := by
    rw [htop]
    infer_instance
  exact not_isDiscrete_irrationalCircleNorm ((irrationalCircleNorm.isDiscrete_def).mpr hdisc)

end Benchmarks

end PaperLib
