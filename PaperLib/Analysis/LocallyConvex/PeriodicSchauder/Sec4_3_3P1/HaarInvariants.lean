/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Bornological
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_4_4.PettisIntegral
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_3_3P1.QuasiComplete
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Equicontinuous Compact Group Actions, Haar Averaging, and Invariant Subspaces

This file studies continuous linear actions $\rho_G \colon G \to \mathrm{Aut}(E)$ of a compact
topological group $G$ on a quasi-complete Hausdorff locally convex space $E$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$:

- Equicontinuity, sequential equicontinuity, joint continuity on compact $G$, net convergence,
  and continuous seminorm / $\sup_{g \in G}$ characterizations.
- The Haar averaging operator $\Phi_G(u) = \int_G \rho_G(g) u\,\mathrm{d}\mu(g)$: existence,
  uniqueness, dual factorization through $\iota_E \colon E \to (E')^*$, and continuity under
  either equicontinuity or bornological sequential equicontinuity.
- Closed $G$-invariants $H^0(G, E)$, idempotence and topological complementarity of the normalized
  projector $\mu(G)^{-1} \Phi_G$, the topological linear isomorphism
  $N_G \colon E / \ker(\Phi_G) \xrightarrow{\sim} H^0(G, E)$, and identification of
  $\ker(\Phi_G)$ as the closure of $\mathrm{span}_{\mathbb{K}} \{u - \rho_G(g) u\}$.

## Main declarations

- `IsSeqEquicontinuous`, `Equicontinuous.isSeqEquicontinuous`,
  `equicontinuous_of_continuous_uncurry`, `continuous_uncurry_of_equicontinuous`,
  `continuous_uncurry_iff_continuous_orbit_and_equicontinuous`, `EquicontinuousAt.tendstoUniformly`,
  `equicontinuous_iff_net_tendsto`, `equicontinuous_linear_iff_forall_seminorm`,
  `isSeqEquicontinuous_linear_iff_tendsto_zero`, `bddAbove_seminorm_apply_of_continuous`,
  `isSeqEquicontinuous_iff_seminorm_tendsto_zero`, `isSeqEquicontinuous_iff_seminorm_sSup`:
  equicontinuity and sequential equicontinuity characterizations.
- `toContRepresentation`, `invariantSubmodule`, `invariantClosedSubmodule`, `differenceSpan`:
  closed $G$-invariant subspace and difference span of a continuous linear action.
- `measure_univ_pos_of_isHaarMeasure`, `haarAverageDualForm`, `haarAverageDualLinear`,
  `existsUnique_haarAverage_pt`, `haarAverageLinear`, `haarAverageOp`,
  `continuous_haarAverageLinear_of_equicontinuous`,
  `continuous_haarAverageLinear_of_bornological`:
  Haar averaging operator, dual factorization, and continuity criteria.
- `normalizedHaarAverageOp`, `isIdempotentElem_normalizedHaarAverageOp`,
  `isProj_normalizedHaarAverageOp`, `isTopCompl_invariantSubmodule_ker_haarAverageOp`,
  `closedComplemented_invariantSubmodule`, `closedComplemented_invariantSubmodule_of_compact`,
  `haarAverageOpOfContinuousUncurry`, `coinvariantNormEquiv`:
  idempotence, topological complementation, and the norm isomorphism $N_G$.
- `ker_haarAverageOp_eq_topologicalClosure`, `differenceSpan_closure_eq_ker`,
  `coinvariantNormEquivDifferenceSpan`:
  identification of $\ker(\Phi_G)$ with the closure of $\mathrm{span}\{u - \rho_G(g) u\}$.
-/

@[expose] public section

open Bornology Filter Function MeasureTheory PaperLib.MeasureTheory Set Topology
open scoped ComplexOrder Uniformity

section Equicontinuity

section General

private lemma exists_witness_of_not_equicontinuousAt {G F E : Type*} [TopologicalSpace F]
    {K : G → F → E} {u₀ : F} {U : SetRel E E}
    (hnot : ¬ ∀ᶠ x in 𝓝 u₀, ∀ g : G, (K g u₀, K g x) ∈ U)
    {V : Set F} (hV : V ∈ 𝓝 u₀) :
    ∃ x ∈ V, ∃ g : G, (K g u₀, K g x) ∉ U := by
  by_contra hall
  push Not at hall
  exact hnot (mem_of_superset hV fun x hx g ↦ hall x hx g)

variable {G F E : Type*} [TopologicalSpace F] [UniformSpace E]

/-- Sequential equicontinuity of a family $K \colon G \to F \to E$: for every $u_0 \in F$ and
every sequence $u_m \to u_0$, $K(g, u_m) \to K(g, u_0)$ uniformly for $g \in G$. -/
def IsSeqEquicontinuous (K : G → F → E) : Prop :=
  ∀ (u₀ : F) (u : ℕ → F),
    Tendsto u atTop (𝓝 u₀) → TendstoUniformly (fun m g ↦ K g (u m)) (fun g ↦ K g u₀) atTop

/-- Definitional unfolding of `IsSeqEquicontinuous`. -/
theorem isSeqEquicontinuous_def (K : G → F → E) :
    IsSeqEquicontinuous K =
      (∀ (u₀ : F) (u : ℕ → F),
        Tendsto u atTop (𝓝 u₀) →
          TendstoUniformly (fun m g ↦ K g (u m)) (fun g ↦ K g u₀) atTop) :=
  rfl

/-- Characterization of `IsSeqEquicontinuous`. -/
@[simp, grind =]
theorem isSeqEquicontinuous_iff {K : G → F → E} :
    IsSeqEquicontinuous K ↔
      ∀ (u₀ : F) (u : ℕ → F),
        Tendsto u atTop (𝓝 u₀) →
          TendstoUniformly (fun m g ↦ K g (u m)) (fun g ↦ K g u₀) atTop :=
  Iff.rfl

/-- Equicontinuity implies sequential equicontinuity. -/
theorem _root_.Equicontinuous.isSeqEquicontinuous {K : G → F → E} (hK : Equicontinuous K) :
    IsSeqEquicontinuous K :=
  fun u₀ _ hu U hU ↦ hu.eventually (hK u₀ U hU)

/-- Joint continuity on $G \times F$ with compact $G$ implies equicontinuity in the second
variable uniformly over $g \in G$. -/
theorem equicontinuous_of_continuous_uncurry [TopologicalSpace G] [CompactSpace G]
    {K : G → F → E} (hK : Continuous fun p : G × F ↦ K p.1 p.2) :
    Equicontinuous K := by
  intro u₀ U hU
  obtain ⟨V, hV, hV_symm, hVV⟩ := comp_symm_mem_uniformity_sets hU
  have hP : ∀ g₀ ∈ (univ : Set G), ∀ᶠ z : F × G in 𝓝 (u₀, g₀), (K z.2 u₀, K z.2 z.1) ∈ U := by
    intro g₀ _
    have h1 : Tendsto (fun z : F × G ↦ K z.2 u₀) (𝓝 (u₀, g₀)) (𝓝 (K g₀ u₀)) :=
      (hK.comp (continuous_id.prodMk continuous_const)).continuousAt.comp continuousAt_snd
    have h2 : Tendsto (fun z : F × G ↦ K z.2 z.1) (𝓝 (u₀, g₀)) (𝓝 (K g₀ u₀)) :=
      hK.continuousAt.comp (continuousAt_snd.prodMk continuousAt_fst)
    have hb : SetRel.ball V (K g₀ u₀) ∈ 𝓝 (K g₀ u₀) := SetRel.ball_mem_nhds (K g₀ u₀) hV
    filter_upwards [h1 hb, h2 hb] with z hz₁ hz₂
    have hz₁' : (K z.2 u₀, K g₀ u₀) ∈ V := hz₁
    have hz₂' : (K z.2 z.1, K g₀ u₀) ∈ V := hz₂
    exact hVV ⟨K g₀ u₀, hz₁', hV_symm.symm _ _ hz₂'⟩
  simpa using isCompact_univ.eventually_forall_of_forall_eventually hP

/-- Separate continuity in the first variable combined with equicontinuity in the second variable
implies joint continuity on $G \times F$. -/
theorem continuous_uncurry_of_equicontinuous [TopologicalSpace G] {K : G → F → E}
    (hK_left : ∀ u, Continuous fun g ↦ K g u) (hK_eq : Equicontinuous K) :
    Continuous fun p : G × F ↦ K p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨g₀, u₀⟩
  rw [ContinuousAt, (UniformSpace.hasBasis_nhds (K g₀ u₀)).tendsto_right_iff]
  rintro U ⟨hU, -⟩
  obtain ⟨V, hV, hV_symm, hVV⟩ := comp_symm_mem_uniformity_sets hU
  have h1 : ∀ᶠ g in 𝓝 g₀, (K g u₀, K g₀ u₀) ∈ V :=
    (hK_left u₀).continuousAt (SetRel.ball_mem_nhds (K g₀ u₀) hV)
  have h2 : ∀ᶠ u in 𝓝 u₀, ∀ g : G, (K g u₀, K g u) ∈ V := hK_eq u₀ V hV
  rw [nhds_prod_eq]
  filter_upwards [h1.prod_mk h2] with p ⟨hp₁, hp₂⟩
  exact hVV ⟨K p.1 u₀, hV_symm.symm _ _ (hp₂ p.1), hp₁⟩

/-- On a compact space $G$, joint continuity on $G \times F$ is equivalent to separate continuity
in $G$ together with equicontinuity in $F$. -/
theorem continuous_uncurry_iff_continuous_orbit_and_equicontinuous [TopologicalSpace G]
    [CompactSpace G] {K : G → F → E} :
    Continuous (fun p : G × F ↦ K p.1 p.2) ↔
      (∀ u, Continuous fun g ↦ K g u) ∧ Equicontinuous K :=
  ⟨fun h ↦ ⟨fun _ ↦ h.comp (continuous_id.prodMk continuous_const),
      equicontinuous_of_continuous_uncurry h⟩,
    fun ⟨h₁, h₂⟩ ↦ continuous_uncurry_of_equicontinuous h₁ h₂⟩

/-- An equicontinuous family turns filter convergence into uniform convergence. -/
theorem _root_.EquicontinuousAt.tendstoUniformly {ι : Type*} {K : G → F → E} {u₀ : F}
    (hK : EquicontinuousAt K u₀) {l : Filter ι} {u : ι → F} (hu : Tendsto u l (𝓝 u₀)) :
    TendstoUniformly (fun i g ↦ K g (u i)) (fun g ↦ K g u₀) l :=
  fun U hU ↦ hu.eventually (hK U hU)

end General

section UniverseNet

universe u

/-- **Net characterization of equicontinuity**: a family $K \colon G \to F \to E$ is
equicontinuous if and only if for every $u_0 \in F$ and every net $\{u_i\}_{i \in I}$ converging
to $u_0$, $K(g, u_i) \to K(g, u_0)$ uniformly over $g \in G$. -/
theorem equicontinuous_iff_net_tendsto {G : Type*} {F : Type u} {E : Type*}
    [TopologicalSpace F] [UniformSpace E] (K : G → F → E) :
    Equicontinuous K ↔
      ∀ {ι : Type u} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
        (u₀ : F) (u : ι → F),
        Tendsto u atTop (𝓝 u₀) →
          TendstoUniformly (fun i g ↦ K g (u i)) (fun g ↦ K g u₀) atTop := by
  refine ⟨fun hK _ _ _ _ u₀ u hu ↦ (hK u₀).tendstoUniformly hu, fun h ↦ ?_⟩
  by_contra hnot
  simp only [Equicontinuous, EquicontinuousAt, not_forall] at hnot
  obtain ⟨u₀, U, hU, h_ev⟩ := hnot
  let ι := OrderDual { V : Set F // V ∈ 𝓝 u₀ }
  have hdir : IsDirectedOrder ι := ⟨fun V₁ V₂ ↦
    ⟨OrderDual.toDual ⟨(OrderDual.ofDual V₁).1 ∩ (OrderDual.ofDual V₂).1,
        inter_mem (OrderDual.ofDual V₁).2 (OrderDual.ofDual V₂).2⟩,
      inter_subset_left, inter_subset_right⟩⟩
  have hne : Nonempty ι := ⟨OrderDual.toDual ⟨univ, univ_mem⟩⟩
  have hwit : ∀ V : ι, ∃ x ∈ (OrderDual.ofDual V).1, ∃ g : G, (K g u₀, K g x) ∉ U :=
    fun V ↦ exists_witness_of_not_equicontinuousAt h_ev (OrderDual.ofDual V).2
  choose u hu_mem g hg using hwit
  have hu_tend : Tendsto u atTop (𝓝 u₀) := fun W hW ↦
    mem_atTop_sets.mpr ⟨OrderDual.toDual ⟨W, hW⟩, fun _ hV ↦ hV (hu_mem _)⟩
  obtain ⟨V₀, hV₀⟩ := mem_atTop_sets.mp ((@h ι _ hdir hne u₀ u hu_tend) U hU)
  exact hg V₀ (hV₀ V₀ le_rfl (g V₀))

end UniverseNet

section LinearSeminorm

/-- When $G$ is compact and each orbit $g \mapsto T_g v$ is continuous, the real-valued function
$g \mapsto p(T_g v)$ is bounded above for every continuous seminorm $p$. -/
theorem bddAbove_seminorm_apply_of_continuous {𝕜 G F E : Type*} [RCLike 𝕜]
    [TopologicalSpace G] [CompactSpace G] [AddCommGroup F] [Module 𝕜 F]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {T : G → F →ₗ[𝕜] E} (hT : ∀ v, Continuous fun g ↦ T g v) {p : Seminorm 𝕜 E}
    (hp : Continuous p) (v : F) :
    BddAbove (range fun g ↦ p (T g v)) :=
  (isCompact_range (hp.comp (hT v))).bddAbove

variable {𝕜 G F E : Type*} [RCLike 𝕜] [AddCommGroup F] [Module 𝕜 F]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]

/-- A family of linear maps is sequentially equicontinuous if and only if it maps null sequences
to sequences converging uniformly to zero. -/
theorem isSeqEquicontinuous_linear_iff_tendsto_zero [TopologicalSpace F] [IsTopologicalAddGroup F]
    (T : G → F →ₗ[𝕜] E) :
    IsSeqEquicontinuous (fun g u ↦ T g u) ↔
      ∀ u : ℕ → F, Tendsto u atTop (𝓝 0) →
        TendstoUniformly (fun m g ↦ T g (u m)) 0 atTop := by
  refine ⟨fun h u hu ↦ ?_, fun h u₀ u hu U hU ↦ ?_⟩
  · simpa only [map_zero, ← Pi.zero_def] using h 0 u hu
  · have hsub : Tendsto (fun m ↦ u m - u₀) atTop (𝓝 0) := by
      simpa only [sub_self] using hu.sub (tendsto_const_nhds (x := u₀))
    obtain ⟨V, hV, hVU⟩ := (uniformity_eq_comap_nhds_zero E ▸ mem_comap).mp hU
    let W : SetRel E E := { p : E × E | p.2 - p.1 ∈ V }
    have hW : W ∈ 𝓤 E := by
      rw [uniformity_eq_comap_nhds_zero E]
      exact preimage_mem_comap hV
    filter_upwards [h (fun m ↦ u m - u₀) hsub W hW] with m hm g
    have hmem : T g (u m) - T g u₀ ∈ V := by
      simpa only [W, Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, map_sub] using hm g
    exact hVU hmem

variable [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]

/-- **Seminorm characterization of equicontinuity**: a family of continuous linear maps between
locally convex spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is equicontinuous if and
only if every continuous seminorm on the target composes with the family to be bounded by a single
continuous seminorm on the source. -/
theorem equicontinuous_linear_iff_forall_seminorm [UniformSpace F] [IsUniformAddGroup F]
    [ContinuousSMul 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [LocallyConvexSpace ℝ F]
    (T : G → F →L[𝕜] E) :
    Equicontinuous (fun g u ↦ T g u) ↔
      ∀ q : Seminorm 𝕜 E, Continuous q →
        ∃ p : Seminorm 𝕜 F, Continuous p ∧ ∀ g u, q (T g u) ≤ p u := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.of_real
  have : PolynormableSpace 𝕜 E := LocallyConvexSpace.toPolynormableSpace
  have : ContinuousSMul ℝ F := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 F := LocallyConvexSpace.of_real
  have hq : WithSeminorms (fun q : {q : Seminorm 𝕜 E // Continuous q} ↦ q.1) :=
    PolynormableSpace.withSeminorms 𝕜 E
  have htfae := (hq.equicontinuous_tfae (fun g ↦ (T g : F →ₗ[𝕜] E))).out 2 4
  refine htfae.trans ⟨fun h q hq_cont ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨p, hp_cont, hp_le⟩ := h ⟨q, hq_cont⟩
    exact ⟨p, hp_cont, fun g u ↦ hp_le g u⟩
  · obtain ⟨p, hp_cont, hp_le⟩ := h q.1 q.2
    exact ⟨p, hp_cont, fun g u ↦ hp_le g u⟩

/-- **Seminorm characterization of sequential equicontinuity**: $K(g, u) = T_g u$ is sequentially
equicontinuous if and only if for every continuous $\mathbb{K}$-seminorm $p$ on $E$ and every
convergent sequence $u_m \to u_0$, $p(T_g(u_m - u_0)) \to 0$ uniformly over $g \in G$. -/
theorem isSeqEquicontinuous_iff_seminorm_tendsto_zero [TopologicalSpace F] (T : G → F →ₗ[𝕜] E) :
    IsSeqEquicontinuous (fun g u ↦ T g u) ↔
      ∀ (p : Seminorm 𝕜 E), Continuous p → ∀ (u₀ : F) (u : ℕ → F),
        Tendsto u atTop (𝓝 u₀) → ∀ ε > 0, ∀ᶠ m in atTop, ∀ g, p (T g (u m - u₀)) < ε := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.of_real
  have : PolynormableSpace 𝕜 E := LocallyConvexSpace.toPolynormableSpace
  refine ⟨fun h p hp u₀ u hu ε hε ↦ ?_, fun h u₀ u hu U hU ↦ ?_⟩
  · let W : SetRel E E := { q : E × E | q.2 - q.1 ∈ p.ball 0 ε }
    have hW : W ∈ 𝓤 E := by
      rw [uniformity_eq_comap_nhds_zero E]
      exact preimage_mem_comap (Seminorm.ball_mem_nhds hp hε)
    filter_upwards [h u₀ u hu W hW] with m hm g
    simpa only [W, Set.mem_ofPred_eq, Seminorm.mem_ball_zero, map_sub] using hm g
  · obtain ⟨V, hV, hVU⟩ := (uniformity_eq_comap_nhds_zero E ▸ mem_comap).mp hU
    obtain ⟨p, hp, hpV⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).mem_iff.mp hV
    filter_upwards [h p hp u₀ u hu 1 one_pos] with m hm g
    exact hVU (hpV (by simpa only [Seminorm.mem_ball_zero, map_sub] using hm g))

/-- **Supremum seminorm criterion for sequential equicontinuity**: for a linear action on a
locally convex space over compact nonempty $G$ with continuous orbits, sequential equicontinuity
holds if and only if $\sup_{g \in G} p(T_g(u_m - u_0)) \to 0$ for every continuous seminorm $p$
and every sequence $u_m \to u_0$. -/
theorem isSeqEquicontinuous_iff_seminorm_sSup [TopologicalSpace G] [CompactSpace G] [Nonempty G]
    [TopologicalSpace F] {T : G → F →ₗ[𝕜] E} (hT : ∀ v, Continuous fun g ↦ T g v) :
    IsSeqEquicontinuous (fun g u ↦ T g u) ↔
      ∀ (p : Seminorm 𝕜 E), Continuous p → ∀ (u₀ : F) (u : ℕ → F),
        Tendsto u atTop (𝓝 u₀) →
          Tendsto (fun m ↦ ⨆ g : G, p (T g (u m - u₀))) atTop (𝓝 0) := by
  rw [isSeqEquicontinuous_iff_seminorm_tendsto_zero]
  refine ⟨fun h p hp u₀ u hu ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_,
      fun h p hp u₀ u hu ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (h p hp u₀ u hu (ε / 2) (half_pos hε))
    refine ⟨N, fun m hm ↦ ?_⟩
    have hle : ⨆ g : G, p (T g (u m - u₀)) ≤ ε / 2 :=
      ciSup_le fun g ↦ (hN m hm g).le
    have hnonneg : 0 ≤ ⨆ g : G, p (T g (u m - u₀)) :=
      Real.iSup_nonneg fun g ↦ apply_nonneg p _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    exact hle.trans_lt (half_lt_self hε)
  · filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp (h p hp u₀ u hu) ε hε)] with
        m hm g
    have hnonneg : 0 ≤ ⨆ g' : G, p (T g' (u m - u₀)) :=
      Real.iSup_nonneg fun g' ↦ apply_nonneg p _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hm
    exact (le_ciSup (bddAbove_seminorm_apply_of_continuous hT hp (u m - u₀)) g).trans_lt hm

end LinearSeminorm

end Equicontinuity

section InvariantSubspace

section Algebraic

variable {𝕜 G E : Type*} [Monoid G] [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- Convert a monoid homomorphism $\rho \colon G \to (E \simeq_L[\mathbb{K}] E)$ into Mathlib's
`ContRepresentation 𝕜 G E`. -/
def toContRepresentation (ρ : G →* (E ≃L[𝕜] E)) : ContRepresentation 𝕜 G E where
  toMonoidHom :=
    { toFun := fun g ↦ (ρ g).toContinuousLinearMap
      map_one' := by ext u; simp
      map_mul' := fun g h ↦ by ext u; simp }

/-- Evaluation of `toContRepresentation`. -/
@[simp, grind =]
theorem toContRepresentation_apply (ρ : G →* (E ≃L[𝕜] E)) (g : G) (u : E) :
    toContRepresentation ρ g u = ρ g u :=
  rfl

end Algebraic

section InvariantsAndDifferenceSpan

variable {𝕜 G E : Type*} [Group G] [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- The $\mathbb{K}$-submodule $H^0(G, E)$ of $G$-invariant vectors for $\rho \colon G \to
\mathrm{Aut}(E)$. -/
def invariantSubmodule (ρ : G →* (E ≃L[𝕜] E)) : Submodule 𝕜 E where
  carrier := { u | ∀ g, ρ g u = u }
  zero_mem' := fun g ↦ map_zero (ρ g)
  add_mem' := fun {u v} hu hv g ↦ by rw [map_add, hu g, hv g]
  smul_mem' := fun c {u} hu g ↦ by rw [map_smul, hu g]

/-- Membership characterization for `invariantSubmodule`. -/
@[simp, grind =]
theorem mem_invariantSubmodule {ρ : G →* (E ≃L[𝕜] E)} {u : E} :
    u ∈ invariantSubmodule ρ ↔ ∀ g, ρ g u = u :=
  Iff.rfl

/-- Compatibility between `invariantSubmodule` and Mathlib's `ContRepresentation.invariants`. -/
theorem invariantSubmodule_eq_invariants [IsTopologicalAddGroup E] (ρ : G →* (E ≃L[𝕜] E)) :
    invariantSubmodule ρ = (toContRepresentation ρ).invariants :=
  rfl

/-- In a Hausdorff space, the $G$-invariant submodule $H^0(G, E)$ is closed. -/
theorem isClosed_invariantSubmodule [T2Space E] (ρ : G →* (E ≃L[𝕜] E)) :
    IsClosed (invariantSubmodule ρ : Set E) := by
  have h_eq : (invariantSubmodule ρ : Set E) = ⋂ g : G, { u : E | ρ g u = u } := by
    ext u
    simp
  rw [h_eq]
  exact isClosed_iInter fun g ↦ isClosed_eq (ρ g).continuous continuous_id

/-- The closed $G$-invariant submodule $H^0(G, E)$ bundled as a `ClosedSubmodule 𝕜 E`. -/
def invariantClosedSubmodule [T2Space E] (ρ : G →* (E ≃L[𝕜] E)) : ClosedSubmodule 𝕜 E where
  toSubmodule := invariantSubmodule ρ
  isClosed' := isClosed_invariantSubmodule ρ

/-- Membership characterization for `invariantClosedSubmodule`. -/
@[simp, grind =]
theorem mem_invariantClosedSubmodule [T2Space E] {ρ : G →* (E ≃L[𝕜] E)} {u : E} :
    u ∈ invariantClosedSubmodule ρ ↔ ∀ g, ρ g u = u :=
  Iff.rfl

/-- The $\mathbb{K}$-linear subspace $V_E := \mathrm{span}_{\mathbb{K}} \{u - \rho(g) u : u \in E,
g \in G\}$ of coboundaries. -/
def differenceSpan (ρ : G →* (E ≃L[𝕜] E)) : Submodule 𝕜 E :=
  Submodule.span 𝕜 { v : E | ∃ u g, v = u - ρ g u }

/-- Definitional unfolding of `differenceSpan`. -/
theorem differenceSpan_def (ρ : G →* (E ≃L[𝕜] E)) :
    differenceSpan ρ = Submodule.span 𝕜 { v : E | ∃ u g, v = u - ρ g u } :=
  rfl

/-- Every coboundary difference $u - \rho(g) u$ lies in `differenceSpan ρ`. -/
theorem sub_map_mem_differenceSpan (ρ : G →* (E ≃L[𝕜] E)) (u : E) (g : G) :
    u - ρ g u ∈ differenceSpan ρ :=
  Submodule.subset_span ⟨u, g, rfl⟩

end InvariantsAndDifferenceSpan

end InvariantSubspace

section HaarAverage

section MeasureMass

/-- On a compact group, every Haar measure has strictly positive real total mass $\mu(G) > 0$. -/
theorem measure_univ_pos_of_isHaarMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [MeasurableSpace G] (μ : Measure G) [μ.IsHaarMeasure] :
    0 < μ.real univ := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top μ univ)

end MeasureMass

section DualForms

variable (𝕜 : Type*) {G E : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  (ρ : G →* (E ≃L[𝕜] E))

/-- The $\mathbb{K}$-linear functional on $E'$ defined at $u \in E$ by
$\varphi \mapsto \int_G \varphi(\rho_G(g) u)\,\mathrm{d}\mu(g)$. -/
noncomputable def haarAverageDualForm (hρ : ∀ u, Continuous fun g ↦ ρ g u) (u : E) :
    Module.Dual 𝕜 (StrongDual 𝕜 E) where
  toFun φ := ∫ g, φ (ρ g u) ∂μ
  map_add' φ₁ φ₂ := by
    have h₁ := integrable_continuous_dual_comp μ (hρ u) φ₁
    have h₂ := integrable_continuous_dual_comp μ (hρ u) φ₂
    simpa only [add_apply] using integral_add h₁ h₂
  map_smul' c φ := by
    simp only [smul_apply, smul_eq_mul, RingHom.id_apply]
    exact integral_smul c (fun g ↦ φ (ρ g u))

/-- Evaluation of `haarAverageDualForm`. -/
@[simp, grind =]
theorem haarAverageDualForm_apply (hρ : ∀ u, Continuous fun g ↦ ρ g u) (u : E)
    (φ : StrongDual 𝕜 E) :
    haarAverageDualForm 𝕜 μ ρ hρ u φ = ∫ g, φ (ρ g u) ∂μ :=
  rfl

/-- The $\mathbb{K}$-linear map $E \to (E')^*$ sending $u$ to `haarAverageDualForm 𝕜 μ ρ hρ u`. -/
noncomputable def haarAverageDualLinear (hρ : ∀ u, Continuous fun g ↦ ρ g u) :
    E →ₗ[𝕜] Module.Dual 𝕜 (StrongDual 𝕜 E) where
  toFun := haarAverageDualForm 𝕜 μ ρ hρ
  map_add' u v := by
    ext φ
    have hu := integrable_continuous_dual_comp μ (hρ u) φ
    have hv := integrable_continuous_dual_comp μ (hρ v) φ
    simpa only [haarAverageDualForm_apply, LinearMap.add_apply, map_add] using integral_add hu hv
  map_smul' c u := by
    ext φ
    simpa only [haarAverageDualForm_apply, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul,
      map_smul] using integral_smul c (fun g ↦ φ (ρ g u))

/-- Evaluation of `haarAverageDualLinear`. -/
@[simp, grind =]
theorem haarAverageDualLinear_apply (hρ : ∀ u, Continuous fun g ↦ ρ g u) (u : E)
    (φ : StrongDual 𝕜 E) :
    haarAverageDualLinear 𝕜 μ ρ hρ u φ = ∫ g, φ (ρ g u) ∂μ :=
  rfl

end DualForms

section LinearAndContinuousOp

variable (𝕜 : Type*) {G E : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [T2Space E] [QuasiCompleteSpace 𝕜 E]
  (ρ : G →* (E ≃L[𝕜] E))

/-- **Pointwise existence and uniqueness of the Haar average**: for every $u \in E$, there exists a
unique vector $v \in E$ satisfying $\varphi(v) = \int_G \varphi(\rho_G(g) u)\,\mathrm{d}\mu(g)$ for
all $\varphi \in E'$. -/
theorem existsUnique_haarAverage_pt (hρ : ∀ u, Continuous fun g ↦ ρ g u) (u : E) :
    ∃! v : E, ∀ φ : StrongDual 𝕜 E, φ v = ∫ g, φ (ρ g u) ∂μ := by
  obtain ⟨v, hv, hv_uniq⟩ := existsUnique_hasPettisIntegralAt_of_continuous (𝕜 := 𝕜) μ (hρ u)
  refine ⟨v, fun φ ↦ (hv.integral_dual φ).symm, fun w hw ↦ hv_uniq w fun φ ↦ ?_⟩
  exact ⟨integrable_continuous_dual_comp μ (hρ u) φ, (hw φ).symm⟩

/-- The Haar averaging linear operator $\Phi_G \colon E \to E$, defined pointwise by the Pettis
integral $\Phi_G(u) = \int_G \rho_G(g) u\,\mathrm{d}\mu(g)$. -/
noncomputable def haarAverageLinear (hρ : ∀ u, Continuous fun g ↦ ρ g u) : E →ₗ[𝕜] E where
  toFun u := pettisIntegral 𝕜 (fun g ↦ ρ g u) μ
  map_add' u v := by
    calc pettisIntegral 𝕜 (fun g ↦ ρ g (u + v)) μ
        = pettisIntegral 𝕜 ((fun g ↦ ρ g u) + fun g ↦ ρ g v) μ := by
            congr 1
            ext g
            exact (ρ g).map_add u v
      _ = (pettisIntegral 𝕜 (fun g ↦ ρ g u) μ) + pettisIntegral 𝕜 (fun g ↦ ρ g v) μ :=
            pettisIntegral_add_of_continuous μ (hρ u) (hρ v)
  map_smul' c u := by
    calc pettisIntegral 𝕜 (fun g ↦ ρ g (c • u)) μ
        = pettisIntegral 𝕜 (fun g ↦ c • ρ g u) μ := by
            congr 1
            ext g
            exact (ρ g).map_smul c u
      _ = c • pettisIntegral 𝕜 (fun g ↦ ρ g u) μ :=
            pettisIntegral_const_smul_of_continuous μ (hρ u) c

/-- Definitional identification of `haarAverageLinear` with the Pettis integral. -/
theorem haarAverageLinear_eq_pettisIntegral (hρ : ∀ u, Continuous fun g ↦ ρ g u) (u : E) :
    haarAverageLinear 𝕜 μ ρ hρ u = pettisIntegral 𝕜 (fun g ↦ ρ g u) μ :=
  rfl

/-- Evaluation of continuous linear functionals against `haarAverageLinear`. -/
@[simp, grind =]
theorem dual_haarAverageLinear (hρ : ∀ u, Continuous fun g ↦ ρ g u) (u : E)
    (φ : StrongDual 𝕜 E) :
    φ (haarAverageLinear 𝕜 μ ρ hρ u) = ∫ g, φ (ρ g u) ∂μ :=
  apply_pettisIntegral_of_continuous μ (hρ u) φ

/-- Factorization of `haarAverageDualLinear` through $\iota_E \colon E \to (E')^*$. -/
theorem evalDualLinear_comp_haarAverageLinear (hρ : ∀ u, Continuous fun g ↦ ρ g u) :
    (LinearMap.evalDualLinear 𝕜 E).comp (haarAverageLinear 𝕜 μ ρ hρ) =
      haarAverageDualLinear 𝕜 μ ρ hρ := by
  ext u φ
  exact dual_haarAverageLinear 𝕜 μ ρ hρ u φ

/-- For every $u \in E$, the dual form $\varphi \mapsto \int_G \varphi(\rho_G(g) u)\,\mathrm{d}\mu$
lies in the image of the canonical evaluation embedding $\iota_E \colon E \to (E')^*$. -/
theorem haarAverageDualForm_mem_range_evalDualLinear (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (u : E) :
    haarAverageDualForm 𝕜 μ ρ hρ u ∈ LinearMap.range (LinearMap.evalDualLinear 𝕜 E) := by
  refine ⟨haarAverageLinear 𝕜 μ ρ hρ u, ?_⟩
  ext φ
  exact dual_haarAverageLinear 𝕜 μ ρ hρ u φ

/-- The dual form `haarAverageDualForm 𝕜 μ ρ hρ u` is the image under `evalDualLinear` of a
unique element of $E$. -/
theorem existsUnique_evalDualLinear_eq_haarAverageDualForm
    (hρ : ∀ u, Continuous fun g ↦ ρ g u) (u : E) :
    ∃! v : E, LinearMap.evalDualLinear 𝕜 E v = haarAverageDualForm 𝕜 μ ρ hρ u := by
  have : SeparatingDual 𝕜 E := LocallyConvexSpace.separatingDual_rclike
  refine ⟨haarAverageLinear 𝕜 μ ρ hρ u, ?_, fun w hw ↦ ?_⟩
  · ext φ
    exact dual_haarAverageLinear 𝕜 μ ρ hρ u φ
  · exact LinearMap.evalDualLinear_injective 𝕜 E (hw.trans (by
      ext φ
      exact (dual_haarAverageLinear 𝕜 μ ρ hρ u φ).symm))

/-- Evaluation of the canonical weak\*-bidual embedding `canonicalDualMap` on
`haarAverageLinear`. -/
theorem canonicalDualMap_haarAverageLinear (hρ : ∀ u, Continuous fun g ↦ ρ g u) (u : E)
    (φ : StrongDual 𝕜 E) :
    ContinuousLinearMap.canonicalDualMap 𝕜 E (haarAverageLinear 𝕜 μ ρ hρ u) φ =
      ∫ g, φ (ρ g u) ∂μ :=
  dual_haarAverageLinear 𝕜 μ ρ hρ u φ

/-- Continuity of `haarAverageLinear` under uniform equicontinuity of $\rho_G$. -/
theorem continuous_haarAverageLinear_of_equicontinuous (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (h_eq : Equicontinuous fun g u ↦ ρ g u) :
    Continuous (haarAverageLinear 𝕜 μ ρ hρ) :=
  continuous_pettisIntegral_of_equicontinuous (𝕜 := 𝕜) μ hρ h_eq

/-- Continuity of `haarAverageLinear` when $E$ is bornological and $\rho_G$ is sequentially
equicontinuous. -/
theorem continuous_haarAverageLinear_of_bornological (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    [BornologicalSpace 𝕜 E] (h_seq : IsSeqEquicontinuous fun g u ↦ ρ g u) :
    Continuous (haarAverageLinear 𝕜 μ ρ hρ) :=
  continuous_pettisIntegral_of_bornological_seq (𝕜 := 𝕜) μ hρ
    (fun u v g ↦ (ρ g).map_add u v) (fun c u g ↦ (ρ g).map_smul c u)
    (by
      intro u hu
      simpa only [map_zero, ← Pi.zero_def] using h_seq 0 u hu)

/-- The **Haar averaging operator** $\Phi_G \colon E \to_L[\mathbb{K}] E$ as a continuous linear
endomorphism under either equicontinuity or bornological sequential equicontinuity. -/
noncomputable def haarAverageOp (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    E →L[𝕜] E where
  toLinearMap := haarAverageLinear 𝕜 μ ρ hρ
  cont := hcond.elim
    (continuous_haarAverageLinear_of_equicontinuous 𝕜 μ ρ hρ)
    fun ⟨_, hseq⟩ ↦ continuous_haarAverageLinear_of_bornological 𝕜 μ ρ hρ hseq

/-- The underlying linear map of `haarAverageOp` is `haarAverageLinear`. -/
theorem toLinearMap_haarAverageOp (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    (haarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E) = haarAverageLinear 𝕜 μ ρ hρ :=
  rfl

/-- Evaluation of `haarAverageOp` via the Pettis integral. -/
theorem haarAverageOp_eq_pettisIntegral (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) (u : E) :
    haarAverageOp 𝕜 μ ρ hρ hcond u = pettisIntegral 𝕜 (fun g ↦ ρ g u) μ :=
  rfl

/-- Application identity for `haarAverageOp`. -/
@[simp, grind =]
theorem haarAverageOp_apply (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) (u : E) :
    haarAverageOp 𝕜 μ ρ hρ hcond u = haarAverageLinear 𝕜 μ ρ hρ u :=
  rfl

/-- Scalar dual evaluation of `haarAverageOp`. -/
theorem dual_haarAverageOp (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u))
    (u : E) (φ : StrongDual 𝕜 E) :
    φ (haarAverageOp 𝕜 μ ρ hρ hcond u) = ∫ g, φ (ρ g u) ∂μ :=
  dual_haarAverageLinear 𝕜 μ ρ hρ u φ

/-- Algebraic bidual factorization for `haarAverageOp`. -/
theorem evalDualLinear_comp_haarAverageOp (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    (LinearMap.evalDualLinear 𝕜 E).comp (haarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E) =
      haarAverageDualLinear 𝕜 μ ρ hρ :=
  evalDualLinear_comp_haarAverageLinear 𝕜 μ ρ hρ

/-- Weak\*-bidual evaluation for `haarAverageOp`. -/
theorem canonicalDualMap_haarAverageOp (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u))
    (u : E) (φ : StrongDual 𝕜 E) :
    ContinuousLinearMap.canonicalDualMap 𝕜 E (haarAverageOp 𝕜 μ ρ hρ hcond u) φ =
      ∫ g, φ (ρ g u) ∂μ :=
  dual_haarAverageOp 𝕜 μ ρ hρ hcond u φ

/-- Convenience constructor for `haarAverageOp` when the action $(g, u) \mapsto \rho_G(g) u$ is
jointly continuous on $G \times E$. -/
noncomputable def haarAverageOpOfContinuousUncurry
    (hρ_joint : Continuous fun p : G × E ↦ ρ p.1 p.2) : E →L[𝕜] E :=
  haarAverageOp 𝕜 μ ρ
    (fun _ ↦ hρ_joint.comp (continuous_id.prodMk continuous_const))
    (Or.inl (equicontinuous_of_continuous_uncurry hρ_joint))

/-- Definitional unfolding of `haarAverageOpOfContinuousUncurry`. -/
theorem haarAverageOpOfContinuousUncurry_def
    (hρ_joint : Continuous fun p : G × E ↦ ρ p.1 p.2) :
    haarAverageOpOfContinuousUncurry 𝕜 μ ρ hρ_joint =
      haarAverageOp 𝕜 μ ρ
        (fun _ ↦ hρ_joint.comp (continuous_id.prodMk continuous_const))
        (Or.inl (equicontinuous_of_continuous_uncurry hρ_joint)) :=
  rfl

/-- Evaluation of `haarAverageOpOfContinuousUncurry`. -/
@[simp, grind =]
theorem haarAverageOpOfContinuousUncurry_apply
    (hρ_joint : Continuous fun p : G × E ↦ ρ p.1 p.2) (u : E) :
    haarAverageOpOfContinuousUncurry 𝕜 μ ρ hρ_joint u =
      haarAverageLinear 𝕜 μ ρ
        (fun _ ↦ hρ_joint.comp (continuous_id.prodMk continuous_const)) u :=
  rfl

end LinearAndContinuousOp

section NormalizedAndQuotientAPI

variable (𝕜 : Type*) {G E : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [T2Space E] [QuasiCompleteSpace 𝕜 E]
  (ρ : G →* (E ≃L[𝕜] E))

/-- On $H^0(G, E)$, `haarAverageLinear` acts as multiplication by $\mu(G)$. -/
theorem haarAverageLinear_eq_smul_of_mem_invariantSubmodule (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    {u : E} (hu : u ∈ invariantSubmodule ρ) :
    haarAverageLinear 𝕜 μ ρ hρ u = (μ.real univ) • u := by
  have : SeparatingDual 𝕜 E := LocallyConvexSpace.separatingDual_rclike
  have hconst : (fun g ↦ ρ g u) = fun _ : G ↦ u := funext fun g ↦ hu g
  rw [haarAverageLinear_eq_pettisIntegral, hconst, pettisIntegral_const,
    ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- On $H^0(G, E)$, `haarAverageOp` acts as multiplication by $\mu(G)$. -/
theorem haarAverageOp_eq_smul_of_mem_invariantSubmodule (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u))
    {u : E} (hu : u ∈ invariantSubmodule ρ) :
    haarAverageOp 𝕜 μ ρ hρ hcond u = (μ.real univ) • u :=
  haarAverageLinear_eq_smul_of_mem_invariantSubmodule 𝕜 μ ρ hρ hu

/-- The normalized Haar averaging operator $\mu(G)^{-1} \Phi_G \colon E \to_L[\mathbb{K}] E$. -/
noncomputable def normalizedHaarAverageOp (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    E →L[𝕜] E :=
  (((μ.real univ)⁻¹ : ℝ) : 𝕜) • haarAverageOp 𝕜 μ ρ hρ hcond

/-- Definitional unfolding of `normalizedHaarAverageOp`. -/
theorem normalizedHaarAverageOp_def (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    normalizedHaarAverageOp 𝕜 μ ρ hρ hcond =
      (((μ.real univ)⁻¹ : ℝ) : 𝕜) • haarAverageOp 𝕜 μ ρ hρ hcond :=
  rfl

/-- Pointwise evaluation of `normalizedHaarAverageOp`. -/
@[simp, grind =]
theorem normalizedHaarAverageOp_apply (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) (u : E) :
    normalizedHaarAverageOp 𝕜 μ ρ hρ hcond u =
      ((μ.real univ)⁻¹ : ℝ) • haarAverageOp 𝕜 μ ρ hρ hcond u := by
  change (((μ.real univ)⁻¹ : ℝ) : 𝕜) • haarAverageOp 𝕜 μ ρ hρ hcond u = _
  rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- For a Haar probability measure, `normalizedHaarAverageOp` agrees with `haarAverageOp`. -/
theorem normalizedHaarAverageOp_eq_of_isProbabilityMeasure [IsProbabilityMeasure μ]
    (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    normalizedHaarAverageOp 𝕜 μ ρ hρ hcond = haarAverageOp 𝕜 μ ρ hρ hcond := by
  simp [normalizedHaarAverageOp]

/-- The kernel of `normalizedHaarAverageOp` coincides with $\ker(\Phi_G)$. -/
theorem ker_normalizedHaarAverageOp (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    LinearMap.ker (normalizedHaarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E) =
      LinearMap.ker (haarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E) := by
  ext u
  have hne : μ.real univ ≠ 0 := (measure_univ_pos_of_isHaarMeasure μ).ne'
  simp [LinearMap.mem_ker, normalizedHaarAverageOp_apply, inv_ne_zero hne]

/-- $\ker(\Phi_G)$ is a closed submodule of $E$. -/
theorem isClosed_ker_haarAverageOp (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    IsClosed (LinearMap.ker (haarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E) : Set E) :=
  ContinuousLinearMap.isClosed_ker (haarAverageOp 𝕜 μ ρ hρ hcond)

/-- The co-invariant quotient $H_{0,\mathrm{cont}}(G, E) = E / \ker(\Phi_G)$ is Hausdorff. -/
theorem t2Space_coinvariantQuotient (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    T2Space (E ⧸ LinearMap.ker (haarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E)) := by
  have : IsClosed (LinearMap.ker (haarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E) : Set E) :=
    isClosed_ker_haarAverageOp 𝕜 μ ρ hρ hcond
  infer_instance

/-- The co-invariant quotient $H_{0,\mathrm{cont}}(G, E) = E / \ker(\Phi_G)$ is locally convex. -/
theorem locallyConvexSpace_coinvariantQuotient (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    LocallyConvexSpace ℝ (E ⧸ LinearMap.ker (haarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E)) :=
  Submodule.locallyConvexSpace_quotient _

/-- The normalized Haar projector fixes $H^0(G, E)$ pointwise. -/
theorem normalizedHaarAverageOp_apply_of_mem_invariantSubmodule
    (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u))
    {u : E} (hu : u ∈ invariantSubmodule ρ) :
    normalizedHaarAverageOp 𝕜 μ ρ hρ hcond u = u := by
  have hne : μ.real univ ≠ 0 := (measure_univ_pos_of_isHaarMeasure μ).ne'
  rw [normalizedHaarAverageOp_apply,
    haarAverageOp_eq_smul_of_mem_invariantSubmodule 𝕜 μ ρ hρ hcond hu,
    smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Surjectivity of $\Phi_G$ onto $H^0(G, E)$. -/
theorem surjective_haarAverageOp_invariant (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    ∀ y ∈ invariantSubmodule ρ, ∃ u : E, haarAverageOp 𝕜 μ ρ hρ hcond u = y := by
  intro y hy
  have hne : μ.real univ ≠ 0 := (measure_univ_pos_of_isHaarMeasure μ).ne'
  refine ⟨((μ.real univ)⁻¹ : ℝ) • y, ?_⟩
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul,
    haarAverageOp_eq_smul_of_mem_invariantSubmodule 𝕜 μ ρ hρ hcond hy,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, ← map_mul, inv_mul_cancel₀ hne,
    map_one, one_smul]

end NormalizedAndQuotientAPI

section InvariantsIdempotenceAndKernel

section LeftInvariance

variable (𝕜 : Type*) {G E : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
  (μ : Measure G) [μ.IsHaarMeasure]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [T2Space E] [QuasiCompleteSpace 𝕜 E]
  (ρ : G →* (E ≃L[𝕜] E))

/-- The output of `haarAverageLinear` is fixed by every $g \in G$. -/
theorem map_haarAverageLinear (hρ : ∀ u, Continuous fun g ↦ ρ g u) (g : G) (u : E) :
    ρ g (haarAverageLinear 𝕜 μ ρ hρ u) = haarAverageLinear 𝕜 μ ρ hρ u := by
  have hcomp :
      (ρ g).toContinuousLinearMap (pettisIntegral 𝕜 (fun h ↦ ρ h u) μ) =
        pettisIntegral 𝕜 (fun h ↦ (ρ g).toContinuousLinearMap (ρ h u)) μ :=
    map_pettisIntegral_of_continuous μ (ρ g).toContinuousLinearMap (hρ u)
  have hact : (fun h ↦ (ρ g).toContinuousLinearMap (ρ h u)) = fun h ↦ ρ (g * h) u := by
    ext h
    rw [map_mul]
    rfl
  have hmp : MeasurePreserving (g * ·) μ μ := measurePreserving_mul_left μ g
  calc ρ g (haarAverageLinear 𝕜 μ ρ hρ u)
      = (ρ g).toContinuousLinearMap (pettisIntegral 𝕜 (fun h ↦ ρ h u) μ) := rfl
    _ = pettisIntegral 𝕜 (fun h ↦ ρ (g * h) u) μ := by rw [hcomp, hact]
    _ = pettisIntegral 𝕜 ((fun h ↦ ρ h u) ∘ (g * ·)) μ := rfl
    _ = pettisIntegral 𝕜 (fun h ↦ ρ h u) μ :=
        pettisIntegral_comp_measurePreserving_of_continuous hmp (hρ u)
    _ = haarAverageLinear 𝕜 μ ρ hρ u := rfl

/-- `haarAverageLinear` takes values in the $G$-invariant subspace $H^0(G, E)$. -/
theorem haarAverageLinear_mem_invariantSubmodule (hρ : ∀ u, Continuous fun g ↦ ρ g u) (u : E) :
    haarAverageLinear 𝕜 μ ρ hρ u ∈ invariantSubmodule ρ :=
  fun g ↦ map_haarAverageLinear 𝕜 μ ρ hρ g u

/-- The image of `haarAverageOp` is $G$-invariant. -/
theorem map_haarAverageOp (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) (g : G) (u : E) :
    ρ g (haarAverageOp 𝕜 μ ρ hρ hcond u) = haarAverageOp 𝕜 μ ρ hρ hcond u :=
  map_haarAverageLinear 𝕜 μ ρ hρ g u

/-- Every value of `haarAverageOp` lies in `invariantSubmodule ρ`. -/
theorem haarAverageOp_mem_invariantSubmodule (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) (u : E) :
    haarAverageOp 𝕜 μ ρ hρ hcond u ∈ invariantSubmodule ρ :=
  haarAverageLinear_mem_invariantSubmodule 𝕜 μ ρ hρ u

/-- Every value of `normalizedHaarAverageOp` lies in $H^0(G, E)$. -/
theorem normalizedHaarAverageOp_mem_invariantSubmodule
    (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) (u : E) :
    normalizedHaarAverageOp 𝕜 μ ρ hρ hcond u ∈ invariantSubmodule ρ := by
  rw [normalizedHaarAverageOp_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact (invariantSubmodule ρ).smul_mem _
    (haarAverageOp_mem_invariantSubmodule 𝕜 μ ρ hρ hcond u)

/-- **Idempotence of the normalized Haar projector**:
$(\mu(G)^{-1} \Phi_G)^2 = \mu(G)^{-1} \Phi_G$. -/
theorem isIdempotentElem_normalizedHaarAverageOp (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    IsIdempotentElem (normalizedHaarAverageOp 𝕜 μ ρ hρ hcond) := by
  ext u
  change normalizedHaarAverageOp 𝕜 μ ρ hρ hcond (normalizedHaarAverageOp 𝕜 μ ρ hρ hcond u) =
    normalizedHaarAverageOp 𝕜 μ ρ hρ hcond u
  exact normalizedHaarAverageOp_apply_of_mem_invariantSubmodule 𝕜 μ ρ hρ hcond
    (normalizedHaarAverageOp_mem_invariantSubmodule 𝕜 μ ρ hρ hcond u)

/-- `normalizedHaarAverageOp` is a linear projection onto $H^0(G, E)$. -/
theorem isProj_normalizedHaarAverageOp (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    LinearMap.IsProj (invariantSubmodule ρ)
      (normalizedHaarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E) where
  map_mem u := normalizedHaarAverageOp_mem_invariantSubmodule 𝕜 μ ρ hρ hcond u
  map_id _ hu := normalizedHaarAverageOp_apply_of_mem_invariantSubmodule 𝕜 μ ρ hρ hcond hu

/-- The range of `normalizedHaarAverageOp` equals $H^0(G, E)$. -/
theorem range_normalizedHaarAverageOp (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    LinearMap.range (normalizedHaarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E) =
      invariantSubmodule ρ :=
  (isProj_normalizedHaarAverageOp 𝕜 μ ρ hρ hcond).range

/-- The range of `haarAverageOp` equals $H^0(G, E)$. -/
theorem range_haarAverageOp (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    LinearMap.range (haarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E) = invariantSubmodule ρ := by
  refine le_antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨u, rfl⟩
    exact haarAverageOp_mem_invariantSubmodule 𝕜 μ ρ hρ hcond u
  · exact surjective_haarAverageOp_invariant 𝕜 μ ρ hρ hcond y hy

/-- $H^0(G, E)$ and $\ker(\Phi_G)$ are topological complements in $E$. -/
theorem isTopCompl_invariantSubmodule_ker_haarAverageOp (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    Submodule.IsTopCompl (invariantSubmodule ρ)
      (LinearMap.ker (haarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E)) := by
  have hidem := isIdempotentElem_normalizedHaarAverageOp 𝕜 μ ρ hρ hcond
  have hcomp := ContinuousLinearMap.IsIdempotentElem.isTopCompl hidem
  rwa [range_normalizedHaarAverageOp, ker_normalizedHaarAverageOp] at hcomp

include μ in
/-- The closed invariant subspace $H^0(G, E)$ is topologically complemented in $E$. -/
theorem closedComplemented_invariantSubmodule
    (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    (invariantSubmodule ρ).ClosedComplemented :=
  (isTopCompl_invariantSubmodule_ker_haarAverageOp 𝕜 μ ρ hρ hcond).closedComplemented

/-- $\Phi_G$ viewed as a continuous linear map into the closed invariant subspace $H^0(G, E)$. -/
noncomputable def haarAverageToInvariant (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    E →L[𝕜] invariantSubmodule ρ :=
  (haarAverageOp 𝕜 μ ρ hρ hcond).codRestrict (invariantSubmodule ρ)
    (haarAverageOp_mem_invariantSubmodule 𝕜 μ ρ hρ hcond)

/-- Evaluation of `haarAverageToInvariant`. -/
@[simp, grind =]
theorem haarAverageToInvariant_apply (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) (u : E) :
    (haarAverageToInvariant 𝕜 μ ρ hρ hcond u : E) = haarAverageOp 𝕜 μ ρ hρ hcond u :=
  rfl

/-- **Norm isomorphism** $N_G \colon H_{0,\mathrm{cont}}(G, E) \xrightarrow{\sim} H^0(G, E)$
factoring $\Phi_G$ as a topological $\mathbb{K}$-linear isomorphism from $E / \ker(\Phi_G)$ onto
$H^0(G, E)$. -/
noncomputable def coinvariantNormEquiv (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    (E ⧸ LinearMap.ker (haarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E)) ≃L[𝕜]
      invariantSubmodule ρ := by
  let K := LinearMap.ker (haarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E)
  let f₁ : (E ⧸ K) →L[𝕜] invariantSubmodule ρ :=
    K.liftQL (haarAverageToInvariant 𝕜 μ ρ hρ hcond) fun u hu ↦ by
      rw [LinearMap.mem_ker] at hu ⊢
      ext
      exact hu
  let f₂ : invariantSubmodule ρ →L[𝕜] (E ⧸ K) :=
    K.mkQL.comp ((((μ.real univ)⁻¹ : ℝ) : 𝕜) • (invariantSubmodule ρ).subtypeL)
  refine ContinuousLinearEquiv.equivOfInverse f₁ f₂ ?_ ?_
  · intro q
    refine Submodule.Quotient.induction_on K q fun u ↦ ?_
    change f₂ (f₁ (K.mkQ u)) = K.mkQ u
    have hf₁ : f₁ (K.mkQ u) = haarAverageToInvariant 𝕜 μ ρ hρ hcond u := rfl
    rw [hf₁]
    change K.mkQ ((((μ.real univ)⁻¹ : ℝ) : 𝕜) • haarAverageOp 𝕜 μ ρ hρ hcond u) = K.mkQ u
    simp only [Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hne : μ.real univ ≠ 0 := (measure_univ_pos_of_isHaarMeasure μ).ne'
    have hmem := haarAverageOp_mem_invariantSubmodule 𝕜 μ ρ hρ hcond u
    change haarAverageOp 𝕜 μ ρ hρ hcond
      ((((μ.real univ)⁻¹ : ℝ) : 𝕜) • haarAverageOp 𝕜 μ ρ hρ hcond u - u) = 0
    rw [map_sub, map_smul,
      haarAverageOp_eq_smul_of_mem_invariantSubmodule 𝕜 μ ρ hρ hcond hmem,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, ← map_mul,
      inv_mul_cancel₀ hne, map_one, one_smul, sub_self]
  · intro y
    change f₁ (K.mkQ ((((μ.real univ)⁻¹ : ℝ) : 𝕜) • (y : E))) = y
    have hf₁ :
        f₁ (K.mkQ ((((μ.real univ)⁻¹ : ℝ) : 𝕜) • (y : E))) =
          haarAverageToInvariant 𝕜 μ ρ hρ hcond ((((μ.real univ)⁻¹ : ℝ) : 𝕜) • (y : E)) :=
      rfl
    rw [hf₁]
    ext
    have hne : μ.real univ ≠ 0 := (measure_univ_pos_of_isHaarMeasure μ).ne'
    rw [haarAverageToInvariant_apply, map_smul,
      haarAverageOp_eq_smul_of_mem_invariantSubmodule 𝕜 μ ρ hρ hcond y.2,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, ← map_mul, inv_mul_cancel₀ hne,
      map_one, one_smul]

/-- Action of `coinvariantNormEquiv` on cosets $[u] \in E / \ker(\Phi_G)$. -/
@[simp, grind =]
theorem coinvariantNormEquiv_apply_mk (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) (u : E) :
    coinvariantNormEquiv 𝕜 μ ρ hρ hcond (Submodule.Quotient.mk u) =
      haarAverageToInvariant 𝕜 μ ρ hρ hcond u :=
  rfl

/-- Inverse of `coinvariantNormEquiv` on $y \in H^0(G, E)$. -/
@[simp, grind =]
theorem coinvariantNormEquiv_symm_apply (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u))
    (y : invariantSubmodule ρ) :
    (coinvariantNormEquiv 𝕜 μ ρ hρ hcond).symm y =
      Submodule.Quotient.mk (((μ.real univ)⁻¹ : ℝ) • (y : E)) := by
  change (Submodule.mkQL _).comp
    ((((μ.real univ)⁻¹ : ℝ) : 𝕜) • (invariantSubmodule ρ).subtypeL) y = _
  simp [RCLike.real_smul_eq_coe_smul (K := 𝕜)]

/-- Factorization $\Phi_G = N_G \circ q$, where $q \colon E \to E / \ker(\Phi_G)$ is the
canonical quotient map. -/
theorem coinvariantNormEquiv_comp_mkQL (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    (coinvariantNormEquiv 𝕜 μ ρ hρ hcond : _ →L[𝕜] _).comp
        (Submodule.mkQL (LinearMap.ker (haarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E))) =
      haarAverageToInvariant 𝕜 μ ρ hρ hcond := by
  ext u
  rfl

end LeftInvariance

section RightInvarianceAndKernel

variable (𝕜 : Type*) {G E : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
  [LocallyConvexSpace ℝ E] [T2Space E] [QuasiCompleteSpace 𝕜 E]
  (ρ : G →* (E ≃L[𝕜] E))

/-- Right invariance of finite Haar measure yields $\Phi_G(\rho_G(g) u) = \Phi_G(u)$. -/
theorem haarAverageLinear_comp_rho (hρ : ∀ u, Continuous fun g ↦ ρ g u) (g : G) (u : E) :
    haarAverageLinear 𝕜 μ ρ hρ (ρ g u) = haarAverageLinear 𝕜 μ ρ hρ u := by
  have hright : μ.IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure μ
  have hmp : MeasurePreserving (· * g) μ μ := measurePreserving_mul_right μ g
  have hact : (fun h ↦ ρ h (ρ g u)) = (fun h ↦ ρ h u) ∘ (· * g) := by
    ext h
    change ρ h (ρ g u) = ρ (h * g) u
    rw [map_mul]
    rfl
  rw [haarAverageLinear_eq_pettisIntegral, haarAverageLinear_eq_pettisIntegral,
    hact, pettisIntegral_comp_measurePreserving_of_continuous hmp (hρ u)]

/-- `haarAverageOp` is invariant under right composition with $\rho_G(g)$. -/
theorem haarAverageOp_comp_rho (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) (g : G) (u : E) :
    haarAverageOp 𝕜 μ ρ hρ hcond (ρ g u) = haarAverageOp 𝕜 μ ρ hρ hcond u :=
  haarAverageLinear_comp_rho 𝕜 μ ρ hρ g u

/-- **Kernel of the Haar averaging operator**: $\ker(\Phi_G)$ equals the topological closure of
$\mathrm{span}_{\mathbb{K}} \{u - \rho_G(g) u : u \in E, g \in G\}$. -/
theorem ker_haarAverageOp_eq_topologicalClosure (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    LinearMap.ker (haarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E) =
      (differenceSpan ρ).topologicalClosure := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  apply le_antisymm
  · intro x hx
    by_contra hx_not
    let W : Submodule 𝕜 E := (differenceSpan ρ).topologicalClosure
    have hW_conv : Convex ℝ (W : Set E) := (convex_RCLike_iff_convex_real (K := 𝕜)).mp W.convex
    have hW_closed : IsClosed (W : Set E) := (differenceSpan ρ).isClosed_topologicalClosure
    obtain ⟨φ, u, hxu, huW⟩ :=
      RCLike.geometric_hahn_banach_point_closed (𝕜 := 𝕜) hW_conv hW_closed hx_not
    have h0W : (0 : E) ∈ W := W.zero_mem
    have hu0 : u < 0 := by simpa only [map_zero] using huW 0 h0W
    have hxφ : φ x ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hxu
      linarith
    have hφ_vanish : ∀ b ∈ W, φ b = 0 := by
      intro b hbW
      by_contra hb0
      let c : 𝕜 := ((u - 1 : ℝ) : 𝕜) * (φ b)⁻¹
      have hcb_mem : c • b ∈ W := W.smul_mem c hbW
      have hcb_val : RCLike.re (φ (c • b)) = u - 1 := by
        rw [map_smul, smul_eq_mul]
        dsimp only [c]
        rw [mul_assoc, inv_mul_cancel₀ hb0, mul_one, RCLike.ofReal_re]
      have hlt : u < u - 1 := hcb_val ▸ huW (c • b) hcb_mem
      linarith
    have hφ_inv : ∀ g : G, φ (ρ g x) = φ x := by
      intro g
      have hdiff : x - ρ g x ∈ W :=
        Submodule.le_topologicalClosure (differenceSpan ρ) (sub_map_mem_differenceSpan ρ x g)
      have hsub := hφ_vanish (x - ρ g x) hdiff
      rw [map_sub, sub_eq_zero] at hsub
      exact hsub.symm
    have hΦ : φ (haarAverageOp 𝕜 μ ρ hρ hcond x) = (μ.real univ : 𝕜) * φ x := by
      rw [dual_haarAverageOp]
      simp_rw [hφ_inv]
      simp [smul_eq_mul, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    have hμpos : (μ.real univ : 𝕜) ≠ 0 :=
      RCLike.ofReal_ne_zero.mpr ((measure_univ_pos_of_isHaarMeasure μ).ne')
    change haarAverageOp 𝕜 μ ρ hρ hcond x = 0 at hx
    rw [hx, map_zero] at hΦ
    exact mul_ne_zero hμpos hxφ hΦ.symm
  · have hsub : differenceSpan ρ ≤ LinearMap.ker (haarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E) := by
      rw [differenceSpan, Submodule.span_le]
      rintro _ ⟨u, g, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have hdiff : haarAverageOp 𝕜 μ ρ hρ hcond (u - ρ g u) = 0 := by
        rw [map_sub, haarAverageOp_comp_rho, sub_self]
      exact hdiff
    exact Submodule.topologicalClosure_minimal (differenceSpan ρ) hsub
      (isClosed_ker_haarAverageOp 𝕜 μ ρ hρ hcond)

/-- The closed submodule `(differenceSpan ρ).closure` equals the kernel of $\Phi_G$. -/
theorem differenceSpan_closure_eq_ker (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    (differenceSpan ρ).closure =
      ⟨LinearMap.ker (haarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E),
        isClosed_ker_haarAverageOp 𝕜 μ ρ hρ hcond⟩ := by
  apply ClosedSubmodule.toSubmodule_injective
  change (differenceSpan ρ).topologicalClosure =
    LinearMap.ker (haarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E)
  exact (ker_haarAverageOp_eq_topologicalClosure 𝕜 μ ρ hρ hcond).symm

/-- Norm isomorphism phrased directly on $E / \overline{\mathrm{span}\{u - \rho_G(g) u\}}$. -/
noncomputable def coinvariantNormEquivDifferenceSpan (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    (E ⧸ (differenceSpan ρ).topologicalClosure) ≃L[𝕜] invariantSubmodule ρ := by
  have hker := ker_haarAverageOp_eq_topologicalClosure 𝕜 μ ρ hρ hcond
  let e : (E ⧸ (differenceSpan ρ).topologicalClosure) ≃L[𝕜]
      (E ⧸ LinearMap.ker (haarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E)) :=
    ContinuousLinearEquiv.equivOfInverse
      ((differenceSpan ρ).topologicalClosure.liftQL (Submodule.mkQL _) (by
        intro u hu
        simpa [← hker] using hu))
      ((LinearMap.ker (haarAverageOp 𝕜 μ ρ hρ hcond : E →ₗ[𝕜] E)).liftQL (Submodule.mkQL _) (by
        intro u hu
        simpa [hker] using hu))
      (fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl)
      (fun q ↦ Submodule.Quotient.induction_on _ q fun _ ↦ rfl)
  exact e.trans (coinvariantNormEquiv 𝕜 μ ρ hρ hcond)

/-- Action of `coinvariantNormEquivDifferenceSpan` on cosets
$[u] \in E / \overline{\mathrm{span}\{u - \rho_G(g) u\}}$. -/
@[simp, grind =]
theorem coinvariantNormEquivDifferenceSpan_apply_mk (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) (u : E) :
    coinvariantNormEquivDifferenceSpan 𝕜 μ ρ hρ hcond (Submodule.Quotient.mk u) =
      haarAverageToInvariant 𝕜 μ ρ hρ hcond u :=
  rfl

/-- Inverse of `coinvariantNormEquivDifferenceSpan` on $y \in H^0(G, E)$. -/
@[simp, grind =]
theorem coinvariantNormEquivDifferenceSpan_symm_apply (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u))
    (y : invariantSubmodule ρ) :
    (coinvariantNormEquivDifferenceSpan 𝕜 μ ρ hρ hcond).symm y =
      Submodule.Quotient.mk (((μ.real univ)⁻¹ : ℝ) • (y : E)) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, coinvariantNormEquivDifferenceSpan_apply_mk]
  ext
  rw [haarAverageToInvariant_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul,
    haarAverageOp_eq_smul_of_mem_invariantSubmodule 𝕜 μ ρ hρ hcond y.2,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, ← map_mul,
    inv_mul_cancel₀ (measure_univ_pos_of_isHaarMeasure μ).ne', map_one, one_smul]

/-- Factorization $\Phi_G = N_G^{\mathrm{span}} \circ q$, where
$q \colon E \to E / \overline{\mathrm{span}\{u - \rho_G(g) u\}}$ is the canonical quotient map. -/
theorem coinvariantNormEquivDifferenceSpan_comp_mkQL (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    (coinvariantNormEquivDifferenceSpan 𝕜 μ ρ hρ hcond : _ →L[𝕜] _).comp
        (Submodule.mkQL (differenceSpan ρ).topologicalClosure) =
      haarAverageToInvariant 𝕜 μ ρ hρ hcond := by
  ext u
  rfl

end RightInvarianceAndKernel

section MeasureFreeComplementation

/-- For any compact topological group $G$, the closed invariant subspace $H^0(G, E)$ of a
continuous linear action on a quasi-complete Hausdorff locally convex space $E$ is topologically
complemented under either equicontinuity or bornological sequential equicontinuity. -/
theorem closedComplemented_invariantSubmodule_of_compact {𝕜 G E : Type*} [RCLike 𝕜] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace ℝ E] [T2Space E] [QuasiCompleteSpace 𝕜 E]
    (ρ : G →* (E ≃L[𝕜] E)) (hρ : ∀ u, Continuous fun g ↦ ρ g u)
    (hcond : Equicontinuous (fun g u ↦ ρ g u) ∨
      (BornologicalSpace 𝕜 E ∧ IsSeqEquicontinuous fun g u ↦ ρ g u)) :
    (invariantSubmodule ρ).ClosedComplemented := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  exact closedComplemented_invariantSubmodule 𝕜 (TauCeti.haarProb G) ρ hρ hcond

end MeasureFreeComplementation

end InvariantsIdempotenceAndKernel

end HaarAverage
