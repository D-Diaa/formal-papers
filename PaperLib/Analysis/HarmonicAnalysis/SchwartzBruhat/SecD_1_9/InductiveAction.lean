module

public import PaperLib.Analysis.LocallyConvex.InductiveSeminorms
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup

import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.UniformSpace.Equicontinuity

/-!
# Inductive Limit Inheritance of Continuous Group Actions

This module establishes barrelledness over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ for final
locally convex topologies, automatic joint continuity of locally compact linear group actions on
barrelled polynormable spaces via Banach--Steinhaus, and the locally convex inductive limit
continuity inheritance theorem (Lemma D.1.9.1) together with a concrete infinite-dimensional strict
inductive limit witness on `ℕ →₀ ℂ`.

## Main declarations

- `SchwartzBruhat.barrelledSpace_finalLocallyConvexTopology`: every final locally convex inductive
  limit of barrelled spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is barrelled over
  $\mathbb{K}$.
- `SchwartzBruhat.exists_nhds_zero_smul_subset_of_isCompact`,
  `SchwartzBruhat.exists_nhds_zero_distribSMul_subset_of_isCompact`: uniform continuity at $0$ over
  compact subsets of $H$ for a continuous action fixing $0$.
- `SchwartzBruhat.continuousSMul_iff_compact_equicontinuous_and_orbit`: equicontinuity on compact
  sets plus orbit continuity at $1$ characterizes joint continuity of a locally compact linear group
  action.
- `SchwartzBruhat.continuousSMul_of_barrelledSpace`: automatic joint continuity of a separately
  continuous linear action of a locally compact group on a barrelled polynormable space over
  $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$.
- `SchwartzBruhat.continuousSMul_of_finalLocallyConvexTopology`,
  `SchwartzBruhat.continuousSMul_of_eq_finalLocallyConvexTopology`: directed locally convex
  inductive-limit inheritance of continuous group actions along an open subgroup exhaustion.
- `SchwartzBruhat.IsStrictInductiveLimit`, `SchwartzBruhat.isStrictInductiveLimit_def`,
  `SchwartzBruhat.isStrictInductiveLimit_iff`,
  `SchwartzBruhat.IsStrictInductiveLimit.continuousSMul`,
  `SchwartzBruhat.continuousSMul_of_nat_inductiveLimit`: Lemma D.1.9.1 for countable strict and
  general countable inductive limits of barrelled spaces.
- `SchwartzBruhat.finsuppNat_isStrictInductiveLimit`,
  `SchwartzBruhat.finsuppNat_continuousSMul`: concrete infinite-dimensional non-vacuity witness on
  `ℕ →₀ ℂ` as the strict inductive limit of `Fin (n + 1) → ℂ` acted on by `Multiplicative ℤ`.

## Source correspondence

- Section D.1.9, Lemma D.1.9.1 (continuity inheritance for actions of a locally compact topological
  group through locally convex inductive limits of barrelled spaces).
-/

@[expose] public section

open Bornology Filter Function Set Topology
open scoped Pointwise

namespace SchwartzBruhat

/-- Every final locally convex inductive limit of barrelled spaces over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is barrelled over $\mathbb{K}$. -/
theorem barrelledSpace_finalLocallyConvexTopology {ι : Type*} {E : ι → Type*} {F : Type*}
    {𝕜 : Type*} [RCLike 𝕜]
    [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, IsScalarTower ℝ 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, IsTopologicalAddGroup (E i)] [∀ i, BarrelledSpace 𝕜 (E i)]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    (f : ∀ i, E i →ₗ[𝕜] F) :
    @BarrelledSpace 𝕜 F _ _ _
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  refine ⟨fun p hp ↦ (TauCeti.FinalLocallyConvexTopology.continuous_seminorm_iff f p).mpr
    fun i ↦ ?_⟩
  exact Seminorm.continuous_of_lowerSemicontinuous (p.comp (f i))
    (hp.comp (TauCeti.FinalLocallyConvexTopology.continuous (fun j ↦ (f j).restrictScalars ℝ) i))

section CompactEquicontinuity

/-- For a continuous action of $H$ on $E$ fixing $0$, every compact subset $K \subseteq H$ acts
uniformly continuously at $0$: for any $0$-neighborhood $U \subseteq E$ there is a $0$-neighborhood
$V \subseteq E$ such that $k \cdot v \in U$ for all $k \in K$ and $v \in V$. -/
theorem exists_nhds_zero_smul_subset_of_isCompact {H E : Type*} [TopologicalSpace H]
    [AddZeroClass E] [TopologicalSpace E] [SMul H E] [ContinuousSMul H E]
    (hzero : ∀ h : H, h • (0 : E) = 0) {K : Set H} (hK : IsCompact K) {U : Set E}
    (hU : U ∈ 𝓝 (0 : E)) :
    ∃ V ∈ 𝓝 (0 : E), ∀ k ∈ K, ∀ v ∈ V, k • v ∈ U := by
  obtain ⟨U₀, hU₀_sub, hU₀_open, h0U₀⟩ := mem_nhds_iff.mp hU
  have hopen : IsOpen {p : H × E | p.1 • p.2 ∈ U₀} := hU₀_open.preimage continuous_smul
  have hsub : K ×ˢ ({0} : Set E) ⊆ {p : H × E | p.1 • p.2 ∈ U₀} := by
    rintro ⟨k, x⟩ ⟨_, hx⟩
    have hx0 : x = 0 := mem_singleton_iff.mp hx
    subst hx0
    simpa [hzero k] using h0U₀
  obtain ⟨W, V, _, hV_open, hKW, h0V, hWV⟩ :=
    generalized_tube_lemma hK isCompact_singleton hopen hsub
  exact ⟨V, hV_open.mem_nhds (h0V rfl), fun k hk v hv ↦ hU₀_sub (hWV (mk_mem_prod (hKW hk) hv))⟩

/-- Distributive-action specialization of `exists_nhds_zero_smul_subset_of_isCompact`. -/
theorem exists_nhds_zero_distribSMul_subset_of_isCompact {H E : Type*} [Monoid H]
    [TopologicalSpace H] [AddMonoid E] [TopologicalSpace E] [DistribMulAction H E]
    [ContinuousSMul H E] {K : Set H} (hK : IsCompact K) {U : Set E} (hU : U ∈ 𝓝 (0 : E)) :
    ∃ V ∈ 𝓝 (0 : E), ∀ k ∈ K, ∀ v ∈ V, k • v ∈ U :=
  exists_nhds_zero_smul_subset_of_isCompact (fun h ↦ smul_zero h) hK hU

/-- For a group action of a locally compact topological group $H$ by continuous automorphisms on
a topological additive group $E$, joint continuity of the action is equivalent to:
1. equicontinuity at $0$ over every compact subset $K \subseteq H$, and
2. continuity at $1 \in H$ of every orbit map $h \mapsto h \cdot x$. -/
theorem continuousSMul_iff_compact_equicontinuous_and_orbit {H E : Type*}
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [DistribMulAction H E]
    (hlin : ∀ h : H, Continuous (fun x : E ↦ h • x)) :
    ContinuousSMul H E ↔
      (∀ K : Set H, IsCompact K → ∀ U ∈ 𝓝 (0 : E),
        ∃ V ∈ 𝓝 (0 : E), ∀ k ∈ K, ∀ v ∈ V, k • v ∈ U) ∧
      (∀ x : E, ∀ U ∈ 𝓝 (0 : E), ∃ Ω ∈ 𝓝 (1 : H), ∀ h ∈ Ω, h • x - x ∈ U) := by
  constructor
  · intro _
    refine ⟨fun K hK U hU ↦ exists_nhds_zero_distribSMul_subset_of_isCompact hK hU, fun x U hU ↦ ?_⟩
    have hcont : ContinuousAt (fun h : H ↦ h • x - x) 1 :=
      ((continuous_smul.comp (continuous_id.prodMk continuous_const)).sub
        continuous_const).continuousAt
    rw [ContinuousAt, one_smul, sub_self] at hcont
    exact ⟨(fun h : H ↦ h • x - x) ⁻¹' U, hcont hU, fun _ hh ↦ hh⟩
  · rintro ⟨hequi, horbit⟩
    refine ⟨continuous_iff_continuousAt.mpr fun ⟨h₀, x₀⟩ ↦ ?_⟩
    rw [ContinuousAt, nhds_prod_eq]
    intro W hW
    have hW0 : (fun y : E ↦ h₀ • x₀ + y) ⁻¹' W ∈ 𝓝 (0 : E) := by
      rw [← map_add_left_nhds_zero (h₀ • x₀)] at hW
      exact hW
    have hadd_nhds : (fun p : E × E ↦ p.1 + p.2) ⁻¹' ((fun y : E ↦ h₀ • x₀ + y) ⁻¹' W) ∈
        𝓝 ((0 : E), (0 : E)) :=
      (continuousAt_fst.add continuousAt_snd) (by simpa using hW0)
    rw [nhds_prod_eq, Filter.mem_prod_self_iff] at hadd_nhds
    obtain ⟨U₁, hU₁, hU₁_add⟩ := hadd_nhds
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds h₀
    obtain ⟨V, hV, hKV⟩ := hequi K hK_comp U₁ hU₁
    have hU₁' : (fun y : E ↦ h₀ • y) ⁻¹' U₁ ∈ 𝓝 (0 : E) := by
      have h0 : ContinuousAt (fun y : E ↦ h₀ • y) 0 := (hlin h₀).continuousAt
      rw [ContinuousAt, smul_zero] at h0
      exact h0 hU₁
    obtain ⟨Ω, hΩ, hΩx₀⟩ := horbit x₀ _ hU₁'
    have hΩ_h₀ : (fun h : H ↦ h₀⁻¹ * h) ⁻¹' Ω ∈ 𝓝 h₀ := by
      have hmul : ContinuousAt (fun h : H ↦ h₀⁻¹ * h) h₀ :=
        (continuous_const.mul continuous_id).continuousAt
      rw [ContinuousAt, inv_mul_cancel] at hmul
      exact hmul hΩ
    have hH_mem : K ∩ (fun h : H ↦ h₀⁻¹ * h) ⁻¹' Ω ∈ 𝓝 h₀ := inter_mem hK_nhds hΩ_h₀
    have hE_mem : (fun x : E ↦ x - x₀) ⁻¹' V ∈ 𝓝 x₀ := by
      have hsub : ContinuousAt (fun x : E ↦ x - x₀) x₀ :=
        (continuous_id.sub continuous_const).continuousAt
      rw [ContinuousAt, sub_self] at hsub
      exact hsub hV
    rw [Filter.mem_map]
    refine Filter.mem_of_superset (prod_mem_prod hH_mem hE_mem) ?_
    rintro ⟨h, x⟩ ⟨⟨hhK, hhΩ⟩, hxV⟩
    have h1 : h • (x - x₀) ∈ U₁ := hKV h hhK (x - x₀) hxV
    have h2 : h • x₀ - h₀ • x₀ ∈ U₁ := by
      have hstep : h₀ • ((h₀⁻¹ * h) • x₀ - x₀) ∈ U₁ := hΩx₀ (h₀⁻¹ * h) hhΩ
      simpa [smul_sub, mul_smul, smul_inv_smul] using hstep
    have hsum : h • (x - x₀) + (h • x₀ - h₀ • x₀) ∈ (fun y : E ↦ h₀ • x₀ + y) ⁻¹' W :=
      hU₁_add (mk_mem_prod h1 h2)
    have heq : h₀ • x₀ + (h • (x - x₀) + (h • x₀ - h₀ • x₀)) = h • x := by
      rw [smul_sub]; abel
    simpa [heq] using hsum

/-- **Automatic joint continuity on barrelled polynormable spaces**: if a locally compact
topological group $H$ acts $\mathbb{K}$-linearly on a barrelled polynormable space $E$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ such that every group element acts continuously on
$E$ and every orbit map $h \mapsto h \cdot x$ is continuous at $1 \in H$, then the action is
jointly continuous. -/
theorem continuousSMul_of_barrelledSpace {𝕜 H E : Type*} [RCLike 𝕜]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [BarrelledSpace 𝕜 E] [PolynormableSpace 𝕜 E]
    [DistribMulAction H E] [SMulCommClass H 𝕜 E]
    (hmap : ∀ h : H, Continuous (fun x : E ↦ h • x))
    (horbit : ∀ x : E, ContinuousAt (fun h : H ↦ h • x) 1) :
    ContinuousSMul H E := by
  have horbit_cont : ∀ x : E, Continuous (fun h : H ↦ h • x) := by
    intro x
    refine continuous_iff_continuousAt.mpr fun h₀ ↦ ?_
    have hcomp : ContinuousAt (fun h : H ↦ h₀ • ((h₀⁻¹ * h) • x)) h₀ := by
      have h1 : Tendsto (fun h : H ↦ h₀⁻¹ * h) (𝓝 h₀) (𝓝 (1 : H)) := by
        have hc : ContinuousAt (fun h : H ↦ h₀⁻¹ * h) h₀ :=
          (continuous_const.mul continuous_id).continuousAt
        rw [ContinuousAt, inv_mul_cancel] at hc
        exact hc
      have h2 : ContinuousAt (fun h : H ↦ (h₀⁻¹ * h) • x) h₀ := by
        change Tendsto ((fun g : H ↦ g • x) ∘ fun h : H ↦ h₀⁻¹ * h) (𝓝 h₀) (𝓝 ((h₀⁻¹ * h₀) • x))
        rw [inv_mul_cancel]
        exact (horbit x).tendsto.comp h1
      exact (hmap h₀).continuousAt.comp h2
    refine hcomp.congr (Filter.Eventually.of_forall fun h ↦ ?_)
    simp [mul_smul]
  rw [continuousSMul_iff_compact_equicontinuous_and_orbit hmap]
  refine ⟨fun K hK U hU ↦ ?_, fun x U hU ↦ ?_⟩
  · let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace E
    have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
    let 𝓕 : K → E →L[𝕜] E := fun k ↦ ⟨DistribSMul.toLinearMap 𝕜 E (k : H), hmap k⟩
    have h𝓕_apply : ∀ (k : K) (v : E), 𝓕 k v = (k : H) • v := fun _ _ ↦ rfl
    have hbdd : ∀ x : E, IsVonNBounded 𝕜 (range fun k : K ↦ 𝓕 k x) := by
      intro x
      have hrange : (range fun k : K ↦ 𝓕 k x) = (fun h : H ↦ h • x) '' K := by
        ext y
        simp only [mem_range, mem_image, Subtype.exists, h𝓕_apply, exists_prop]
      rw [hrange]
      exact (hK.image (horbit_cont x)).isVonNBounded 𝕜
    have hequi := (PolynormableSpace.banach_steinhaus (𝓕 := 𝓕) hbdd).equicontinuous 0
    have hent : {p : E × E | p.2 - p.1 ∈ U} ∈ uniformity E := by
      rw [uniformity_eq_comap_nhds_zero E]
      exact Filter.preimage_mem_comap hU
    obtain ⟨V, hV, hVU⟩ := equicontinuousAt_iff_pair.mp hequi _ hent
    refine ⟨V, hV, fun k hk v hv ↦ ?_⟩
    have hmem := hVU 0 (mem_of_mem_nhds hV) v hv ⟨k, hk⟩
    simpa [h𝓕_apply, smul_zero] using hmem
  · have hsub : ContinuousAt (fun h : H ↦ h • x - x) 1 := (horbit x).sub continuousAt_const
    rw [ContinuousAt, one_smul, sub_self] at hsub
    exact ⟨(fun h : H ↦ h • x - x) ⁻¹' U, hsub hU, fun _ hh ↦ hh⟩

end CompactEquicontinuity

section InductiveLimitAction

/-- **Directed locally convex inductive-limit continuity theorem**: let $H$ be a locally compact
topological group covered by a directed increasing family of open subgroups $H_i$, and let $E$ carry
the final locally convex topology generated by $\mathbb{K}$-linear maps $f_i \colon E_i \to E$
($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$) from barrelled spaces $E_i$ with compatible
continuous transition maps $j_{i_1 i_2} \colon E_{i_1} \to E_{i_2}$ whose images exhaust $E$. If
each $H_i$ acts continuously and $\mathbb{K}$-linearly on $E_i$ compatibly with an ambient
$\mathbb{K}$-linear action of $H$ on $E$, then the $H$-action on $E$ is jointly continuous. -/
theorem continuousSMul_of_finalLocallyConvexTopology {𝕜 : Type*} [RCLike 𝕜]
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)]
    (H_sys : ι → OpenSubgroup H) (hH_mono : Monotone H_sys) (hH_cov : ∀ h : H, ∃ i, h ∈ H_sys i)
    {E_sys : ι → Type*}
    [∀ i, AddCommGroup (E_sys i)] [∀ i, Module 𝕜 (E_sys i)] [∀ i, Module ℝ (E_sys i)]
    [∀ i, IsScalarTower ℝ 𝕜 (E_sys i)] [∀ i, TopologicalSpace (E_sys i)]
    [∀ i, IsTopologicalAddGroup (E_sys i)] [∀ i, ContinuousSMul 𝕜 (E_sys i)]
    [∀ i, BarrelledSpace 𝕜 (E_sys i)]
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (f : ∀ i, E_sys i →ₗ[𝕜] E)
    (j : ∀ {i₁ i₂}, i₁ ≤ i₂ → E_sys i₁ →L[𝕜] E_sys i₂)
    (hcomp : ∀ {i₁ i₂} (hij : i₁ ≤ i₂), (f i₂).comp (j hij).toLinearMap = f i₁)
    (hexh : ∀ x : E, ∃ i y, f i y = x)
    [DistribMulAction H E] [SMulCommClass H 𝕜 E]
    [∀ i, DistribMulAction (H_sys i) (E_sys i)]
    (hact_cont : ∀ i, ContinuousSMul (H_sys i) (E_sys i))
    (hcompat : ∀ i (h : H_sys i) (y : E_sys i), f i (h • y) = (h : H) • f i y) :
    @ContinuousSMul H E _ _
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) := by
  let _ : TopologicalSpace E := TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  let _ : ContinuousSMul 𝕜 E := TauCeti.FinalLocallyConvexTopology.continuousSMul f
  let _ : BarrelledSpace 𝕜 E := barrelledSpace_finalLocallyConvexTopology f
  let _ : PolynormableSpace 𝕜 E := TauCeti.FinalLocallyConvexTopology.polynormableSpace f
  have hfi_cont : ∀ i, Continuous (f i) :=
    fun i ↦ TauCeti.FinalLocallyConvexTopology.continuous (fun k ↦ (f k).restrictScalars ℝ) i
  have hmap : ∀ h : H, Continuous (fun x : E ↦ h • x) := by
    intro h
    obtain ⟨i₀, hi₀⟩ := hH_cov h
    let lh : E →ₗ[𝕜] E := DistribSMul.toLinearMap 𝕜 E h
    change Continuous lh
    rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun i ↦ (f i).restrictScalars ℝ) lh]
    intro i
    obtain ⟨k, hik, hi₀k⟩ := exists_ge_ge i i₀
    have hhk : h ∈ H_sys k := hH_mono hi₀k hi₀
    have hstep : Continuous (fun y : E_sys i ↦ (⟨h, hhk⟩ : H_sys k) • j hik y) :=
      ((hact_cont k).continuous_smul.comp (continuous_const.prodMk (j hik).continuous))
    have heq : (lh ∘ fun x : E_sys i ↦ (f i).restrictScalars ℝ x) =
        fun y : E_sys i ↦ f k ((⟨h, hhk⟩ : H_sys k) • j hik y) := by
      ext y
      have hfj : f k (j hik y) = f i y := DFunLike.congr_fun (hcomp hik) y
      simpa [lh, hfj] using (hcompat k ⟨h, hhk⟩ (j hik y)).symm
    rw [heq]
    exact (hfi_cont k).comp hstep
  have horbit : ∀ x : E, ContinuousAt (fun h : H ↦ h • x) 1 := by
    intro x
    obtain ⟨i, y, rfl⟩ := hexh x
    have hopen : IsOpen ((H_sys i : Set H)) := (H_sys i).isOpen
    have hsub : ContinuousOn (fun h : H ↦ h • f i y) (H_sys i : Set H) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have heq : (H_sys i : Set H).domRestrict (fun h : H ↦ h • f i y) =
          fun h : H_sys i ↦ f i (h • y) := by
        ext h
        exact (hcompat i h y).symm
      rw [heq]
      exact (hfi_cont i).comp ((hact_cont i).continuous_smul.comp
        (continuous_id.prodMk continuous_const))
    exact hsub.continuousAt (hopen.mem_nhds (H_sys i).one_mem)
  exact continuousSMul_of_barrelledSpace (𝕜 := 𝕜) hmap horbit

/-- Convenience specialization of `continuousSMul_of_finalLocallyConvexTopology` when `E` already
carries a `TopologicalSpace` equal to the final locally convex topology. -/
theorem continuousSMul_of_eq_finalLocallyConvexTopology {𝕜 : Type*} [RCLike 𝕜]
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    {ι : Type*} [Preorder ι] [IsDirected ι (· ≤ ·)]
    (H_sys : ι → OpenSubgroup H) (hH_mono : Monotone H_sys) (hH_cov : ∀ h : H, ∃ i, h ∈ H_sys i)
    {E_sys : ι → Type*}
    [∀ i, AddCommGroup (E_sys i)] [∀ i, Module 𝕜 (E_sys i)] [∀ i, Module ℝ (E_sys i)]
    [∀ i, IsScalarTower ℝ 𝕜 (E_sys i)] [∀ i, TopologicalSpace (E_sys i)]
    [∀ i, IsTopologicalAddGroup (E_sys i)] [∀ i, ContinuousSMul 𝕜 (E_sys i)]
    [∀ i, BarrelledSpace 𝕜 (E_sys i)]
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [tE : TopologicalSpace E]
    (f : ∀ i, E_sys i →ₗ[𝕜] E)
    (htE : tE = TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ)
    (j : ∀ {i₁ i₂}, i₁ ≤ i₂ → E_sys i₁ →L[𝕜] E_sys i₂)
    (hcomp : ∀ {i₁ i₂} (hij : i₁ ≤ i₂), (f i₂).comp (j hij).toLinearMap = f i₁)
    (hexh : ∀ x : E, ∃ i y, f i y = x)
    [DistribMulAction H E] [SMulCommClass H 𝕜 E]
    [∀ i, DistribMulAction (H_sys i) (E_sys i)]
    (hact_cont : ∀ i, ContinuousSMul (H_sys i) (E_sys i))
    (hcompat : ∀ i (h : H_sys i) (y : E_sys i), f i (h • y) = (h : H) • f i y) :
    ContinuousSMul H E := by
  subst htE
  exact continuousSMul_of_finalLocallyConvexTopology H_sys hH_mono hH_cov f j hcomp hexh
    hact_cont hcompat

/-- Countable inductive-limit specialization of `continuousSMul_of_eq_finalLocallyConvexTopology`,
without requiring the transition maps to be topological embeddings. -/
theorem continuousSMul_of_nat_inductiveLimit {𝕜 : Type*} [RCLike 𝕜]
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    (H_seq : ℕ → OpenSubgroup H) (hH_mono : Monotone H_seq) (hH_cov : ∀ h : H, ∃ n, h ∈ H_seq n)
    {E_seq : ℕ → Type*}
    [∀ n, AddCommGroup (E_seq n)] [∀ n, Module 𝕜 (E_seq n)] [∀ n, Module ℝ (E_seq n)]
    [∀ n, IsScalarTower ℝ 𝕜 (E_seq n)] [∀ n, TopologicalSpace (E_seq n)]
    [∀ n, IsTopologicalAddGroup (E_seq n)] [∀ n, ContinuousSMul 𝕜 (E_seq n)]
    [∀ n, BarrelledSpace 𝕜 (E_seq n)]
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [tE : TopologicalSpace E]
    (f : ∀ n, E_seq n →ₗ[𝕜] E)
    (htE : tE = TauCeti.finalLocallyConvexTopology fun n ↦ (f n).restrictScalars ℝ)
    (j : ∀ {m n : ℕ}, m ≤ n → E_seq m →L[𝕜] E_seq n)
    (hcomp : ∀ {m n : ℕ} (hmn : m ≤ n), (f n).comp (j hmn).toLinearMap = f m)
    (hexh : ∀ x : E, ∃ n y, f n y = x)
    [DistribMulAction H E] [SMulCommClass H 𝕜 E]
    [∀ n, DistribMulAction (H_seq n) (E_seq n)]
    (hact_cont : ∀ n, ContinuousSMul (H_seq n) (E_seq n))
    (hcompat : ∀ n (h : H_seq n) (y : E_seq n), f n (h • y) = (h : H) • f n y) :
    ContinuousSMul H E :=
  continuousSMul_of_eq_finalLocallyConvexTopology H_seq hH_mono hH_cov f htE j hcomp hexh
    hact_cont hcompat

/-- A countable locally convex space `E` is the *strict inductive limit* of `(E_seq n)` via
generating linear maps `f n : E_seq n →ₗ[𝕜] E` and transition maps `j hmn : E_seq m →L[𝕜] E_seq n`
if the transitions commute with `f`, every transition map `j hmn` is a topological embedding, every
stage map `f n` is injective (enforcing `E ≃ₗ[𝕜] colim E_n` and functoriality of `j`), the images
`f n` exhaust `E`, and the topology of `E` is the final locally convex topology generated by
`(f n)`. -/
def IsStrictInductiveLimit {𝕜 : Type*} [RCLike 𝕜] {E_seq : ℕ → Type*}
    [∀ n, AddCommGroup (E_seq n)] [∀ n, Module 𝕜 (E_seq n)] [∀ n, Module ℝ (E_seq n)]
    [∀ n, IsScalarTower ℝ 𝕜 (E_seq n)] [∀ n, TopologicalSpace (E_seq n)]
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [tE : TopologicalSpace E]
    (f : ∀ n : ℕ, E_seq n →ₗ[𝕜] E)
    (j : ∀ {m n : ℕ}, m ≤ n → E_seq m →L[𝕜] E_seq n) : Prop :=
  (∀ {m n : ℕ} (hmn : m ≤ n), (f n).comp (j hmn).toLinearMap = f m) ∧
  (∀ {m n : ℕ} (hmn : m ≤ n), Topology.IsEmbedding (j hmn)) ∧
  (∀ n : ℕ, Function.Injective (f n)) ∧
  (∀ x : E, ∃ n y, f n y = x) ∧
  tE = TauCeti.finalLocallyConvexTopology fun n ↦ (f n).restrictScalars ℝ

/-- Definitional unfolding of `IsStrictInductiveLimit`. -/
theorem isStrictInductiveLimit_def {𝕜 : Type*} [RCLike 𝕜] {E_seq : ℕ → Type*}
    [∀ n, AddCommGroup (E_seq n)] [∀ n, Module 𝕜 (E_seq n)] [∀ n, Module ℝ (E_seq n)]
    [∀ n, IsScalarTower ℝ 𝕜 (E_seq n)] [∀ n, TopologicalSpace (E_seq n)]
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [tE : TopologicalSpace E]
    (f : ∀ n : ℕ, E_seq n →ₗ[𝕜] E)
    (j : ∀ {m n : ℕ}, m ≤ n → E_seq m →L[𝕜] E_seq n) :
    IsStrictInductiveLimit f j =
      ((∀ {m n : ℕ} (hmn : m ≤ n), (f n).comp (j hmn).toLinearMap = f m) ∧
        (∀ {m n : ℕ} (hmn : m ≤ n), Topology.IsEmbedding (j hmn)) ∧
        (∀ n : ℕ, Function.Injective (f n)) ∧
        (∀ x : E, ∃ n y, f n y = x) ∧
        tE = TauCeti.finalLocallyConvexTopology fun n ↦ (f n).restrictScalars ℝ) := rfl

/-- Characterization of `IsStrictInductiveLimit`. -/
@[simp, grind =]
theorem isStrictInductiveLimit_iff {𝕜 : Type*} [RCLike 𝕜] {E_seq : ℕ → Type*}
    [∀ n, AddCommGroup (E_seq n)] [∀ n, Module 𝕜 (E_seq n)] [∀ n, Module ℝ (E_seq n)]
    [∀ n, IsScalarTower ℝ 𝕜 (E_seq n)] [∀ n, TopologicalSpace (E_seq n)]
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [tE : TopologicalSpace E]
    (f : ∀ n : ℕ, E_seq n →ₗ[𝕜] E)
    (j : ∀ {m n : ℕ}, m ≤ n → E_seq m →L[𝕜] E_seq n) :
    IsStrictInductiveLimit f j ↔
      (∀ {m n : ℕ} (hmn : m ≤ n), (f n).comp (j hmn).toLinearMap = f m) ∧
      (∀ {m n : ℕ} (hmn : m ≤ n), Topology.IsEmbedding (j hmn)) ∧
      (∀ n : ℕ, Function.Injective (f n)) ∧
      (∀ x : E, ∃ n y, f n y = x) ∧
      tE = TauCeti.finalLocallyConvexTopology fun n ↦ (f n).restrictScalars ℝ := Iff.rfl

/-- **Strict inductive limit continuity inheritance**: if a locally compact topological group $H$
is the union of an increasing sequence of open subgroups $(H_n)_{n \in \mathbb{N}}$, $E$ is the
strict inductive limit of barrelled spaces $(E_n)_{n \in \mathbb{N}}$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, and each $H_n$ acts continuously and
$\mathbb{K}$-linearly on $E_n$ compatibly with the ambient $H$-action on $E$, then $H$ acts
continuously on $E$. -/
theorem IsStrictInductiveLimit.continuousSMul {𝕜 : Type*} [RCLike 𝕜]
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    (H_seq : ℕ → OpenSubgroup H) (hH_mono : Monotone H_seq) (hH_cov : ∀ h : H, ∃ n, h ∈ H_seq n)
    {E_seq : ℕ → Type*}
    [∀ n, AddCommGroup (E_seq n)] [∀ n, Module 𝕜 (E_seq n)] [∀ n, Module ℝ (E_seq n)]
    [∀ n, IsScalarTower ℝ 𝕜 (E_seq n)] [∀ n, TopologicalSpace (E_seq n)]
    [∀ n, IsTopologicalAddGroup (E_seq n)] [∀ n, ContinuousSMul 𝕜 (E_seq n)]
    [∀ n, BarrelledSpace 𝕜 (E_seq n)]
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E]
    {f : ∀ n : ℕ, E_seq n →ₗ[𝕜] E}
    {j : ∀ {m n : ℕ}, m ≤ n → E_seq m →L[𝕜] E_seq n}
    (hlim : IsStrictInductiveLimit f j)
    [DistribMulAction H E] [SMulCommClass H 𝕜 E]
    [∀ n, DistribMulAction (H_seq n) (E_seq n)]
    (hact_cont : ∀ n, ContinuousSMul (H_seq n) (E_seq n))
    (hcompat : ∀ n (h : H_seq n) (y : E_seq n), f n (h • y) = (h : H) • f n y) :
    ContinuousSMul H E :=
  continuousSMul_of_nat_inductiveLimit H_seq hH_mono hH_cov f hlim.2.2.2.2 j hlim.1 hlim.2.2.2.1
    hact_cont hcompat

end InductiveLimitAction

section ConcreteWitness

/-- Extension-by-zero inclusion of `Fin (n + 1) → ℂ` into the infinite-dimensional space
`ℕ →₀ ℂ` of finitely supported complex sequences. -/
noncomputable def finsuppNatIncl (n : ℕ) : (Fin (n + 1) → ℂ) →ₗ[ℂ] (ℕ →₀ ℂ) :=
  { toFun v := ∑ i : Fin (n + 1), Finsupp.single (i : ℕ) (v i)
    map_add' u v := by
      simp [Finsupp.single_add, Finset.sum_add_distrib]
    map_smul' c v := by
      simp [Finsupp.smul_single, Finset.smul_sum] }

/-- Definitional unfolding of `finsuppNatIncl`. -/
theorem finsuppNatIncl_def (n : ℕ) (v : Fin (n + 1) → ℂ) :
    finsuppNatIncl n v = ∑ i : Fin (n + 1), Finsupp.single (i : ℕ) (v i) := rfl

@[simp, grind =]
theorem finsuppNatIncl_apply (n : ℕ) (v : Fin (n + 1) → ℂ) (k : ℕ) :
    finsuppNatIncl n v k = if hk : k < n + 1 then v ⟨k, hk⟩ else 0 := by
  rw [finsuppNatIncl_def]
  change Finsupp.applyAddHom k (∑ i : Fin (n + 1), Finsupp.single (i : ℕ) (v i)) = _
  rw [map_sum]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      have hne : (b : ℕ) ≠ k := fun h ↦ hb (Fin.ext h)
      exact Finsupp.single_eq_of_ne hne.symm
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : (b : ℕ) ≠ k := fun h ↦ hk (h ▸ b.isLt)
    exact Finsupp.single_eq_of_ne hne.symm

/-- Extension-by-zero transition map from `Fin (m + 1) → ℂ` to `Fin (n + 1) → ℂ` for `m ≤ n`. -/
noncomputable def finsuppNatTrans (m n : ℕ) :
    (Fin (m + 1) → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun v k := if hk : (k : ℕ) < m + 1 then v ⟨k, hk⟩ else 0
      map_add' u v := by
        ext k
        by_cases hk : (k : ℕ) < m + 1
        · simp only [Pi.add_apply, dite_eq_left hk]
        · simp only [Pi.add_apply, dite_eq_right hk, add_zero]
      map_smul' c v := by
        ext k
        by_cases hk : (k : ℕ) < m + 1
        · simp only [Pi.smul_apply, RingHom.id_apply, dite_eq_left hk]
        · simp only [Pi.smul_apply, RingHom.id_apply, dite_eq_right hk, smul_zero] }

/-- Definitional unfolding of `finsuppNatTrans`. -/
theorem finsuppNatTrans_def (m n : ℕ) (v : Fin (m + 1) → ℂ) (k : Fin (n + 1)) :
    finsuppNatTrans m n v k = if hk : (k : ℕ) < m + 1 then v ⟨k, hk⟩ else 0 := rfl

@[simp, grind =]
theorem finsuppNatTrans_apply (m n : ℕ) (v : Fin (m + 1) → ℂ) (k : Fin (n + 1)) :
    finsuppNatTrans m n v k = if hk : (k : ℕ) < m + 1 then v ⟨k, hk⟩ else 0 := rfl

/-- The coordinate-truncation left inverse to `finsuppNatTrans m n` when `m ≤ n`. -/
private noncomputable def finsuppNatTrunc {m n : ℕ} (hmn : m ≤ n) :
    (Fin (n + 1) → ℂ) →L[ℂ] (Fin (m + 1) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun w k := w ⟨k, Nat.lt_of_lt_of_le k.isLt (Nat.add_le_add_right hmn 1)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-- Concrete strict inductive limit witness: `ℕ →₀ ℂ` equipped with the final locally convex
topology generated by `finsuppNatIncl` is the strict inductive limit of the finite-dimensional
spaces `Fin (n + 1) → ℂ`. -/
theorem finsuppNat_isStrictInductiveLimit :
    @IsStrictInductiveLimit ℂ _ (fun n ↦ Fin (n + 1) → ℂ) _ _ _ _ _ (ℕ →₀ ℂ) _ _ _ _
      (TauCeti.finalLocallyConvexTopology fun n ↦ (finsuppNatIncl n).restrictScalars ℝ)
      finsuppNatIncl (fun {m n} _ ↦ finsuppNatTrans m n) := by
  let _ : TopologicalSpace (ℕ →₀ ℂ) :=
    TauCeti.finalLocallyConvexTopology fun n ↦ (finsuppNatIncl n).restrictScalars ℝ
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · intro m n hmn
    ext v k
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, finsuppNatIncl_apply,
      finsuppNatTrans_apply]
    by_cases hkm : k < m + 1
    · have hkn : k < n + 1 := Nat.lt_of_lt_of_le hkm (Nat.add_le_add_right hmn 1)
      simp [hkm, hkn]
    · by_cases hkn : k < n + 1 <;> simp [hkm, hkn]
  · intro m n hmn
    have hleft : LeftInverse (finsuppNatTrunc hmn) (finsuppNatTrans m n) := by
      intro v
      ext k
      simp [finsuppNatTrunc, finsuppNatTrans_apply, k.isLt]
    exact hleft.isEmbedding (finsuppNatTrunc hmn).continuous (finsuppNatTrans m n).continuous
  · intro n u v huv
    ext k
    have hk := DFunLike.congr_fun huv (k : ℕ)
    simpa [finsuppNatIncl_apply, k.isLt] using hk
  · intro x
    let N : ℕ := x.support.sup id
    refine ⟨N, fun k ↦ x k, ?_⟩
    ext k
    simp only [finsuppNatIncl_apply]
    split_ifs with hk
    · rfl
    · by_contra hne
      have hmem : k ∈ x.support := Finsupp.mem_support_iff.mpr (Ne.symm hne)
      have hle : k ≤ N := Finset.le_sup (f := id) hmem
      omega

/-- Concrete non-vacuity witness for `IsStrictInductiveLimit.continuousSMul`: the sign-character
action of the locally compact discrete group `Multiplicative ℤ` on the infinite-dimensional strict
inductive limit `ℕ →₀ ℂ` is jointly continuous. -/
theorem finsuppNat_continuousSMul :
    let _ : TopologicalSpace (ℕ →₀ ℂ) :=
      TauCeti.finalLocallyConvexTopology fun n ↦ (finsuppNatIncl n).restrictScalars ℝ
    let _ : DistribMulAction (Multiplicative ℤ) (ℕ →₀ ℂ) :=
      { smul g u := ((-1 : ℂ) ^ g.toAdd) • u
        one_smul u := by
          change ((-1 : ℂ) ^ (0 : ℤ)) • u = u
          simp
        mul_smul g₁ g₂ u := by
          change ((-1 : ℂ) ^ (g₁.toAdd + g₂.toAdd)) • u =
            ((-1 : ℂ) ^ g₁.toAdd) • (((-1 : ℂ) ^ g₂.toAdd) • u)
          rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), mul_smul]
        smul_zero g := smul_zero (M := ℂ) _
        smul_add g u v := smul_add (M := ℂ) _ u v }
    ContinuousSMul (Multiplicative ℤ) (ℕ →₀ ℂ) := by
  let _ : TopologicalSpace (ℕ →₀ ℂ) :=
    TauCeti.finalLocallyConvexTopology fun n ↦ (finsuppNatIncl n).restrictScalars ℝ
  let _ : DistribMulAction (Multiplicative ℤ) (ℕ →₀ ℂ) :=
    { smul g u := ((-1 : ℂ) ^ g.toAdd) • u
      one_smul u := by
        change ((-1 : ℂ) ^ (0 : ℤ)) • u = u
        simp
      mul_smul g₁ g₂ u := by
        change ((-1 : ℂ) ^ (g₁.toAdd + g₂.toAdd)) • u =
          ((-1 : ℂ) ^ g₁.toAdd) • (((-1 : ℂ) ^ g₂.toAdd) • u)
        rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), mul_smul]
      smul_zero g := smul_zero (M := ℂ) _
      smul_add g u v := smul_add (M := ℂ) _ u v }
  have : SMulCommClass (Multiplicative ℤ) ℂ (ℕ →₀ ℂ) :=
    ⟨fun g c u ↦ by
      change ((-1 : ℂ) ^ g.toAdd) • (c • u) = c • (((-1 : ℂ) ^ g.toAdd) • u)
      rw [smul_comm]⟩
  let H_seq : ℕ → OpenSubgroup (Multiplicative ℤ) := fun _ ↦ ⊤
  let _ : ∀ n, DistribMulAction (H_seq n) (Fin (n + 1) → ℂ) := fun n ↦
    { smul g v := ((-1 : ℂ) ^ (g : Multiplicative ℤ).toAdd) • v
      one_smul v := by
        change ((-1 : ℂ) ^ (0 : ℤ)) • v = v
        simp
      mul_smul g₁ g₂ v := by
        change ((-1 : ℂ) ^ ((g₁ : Multiplicative ℤ).toAdd + (g₂ : Multiplicative ℤ).toAdd)) • v =
          ((-1 : ℂ) ^ (g₁ : Multiplicative ℤ).toAdd) •
            (((-1 : ℂ) ^ (g₂ : Multiplicative ℤ).toAdd) • v)
        rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), mul_smul]
      smul_zero g := smul_zero (M := ℂ) _
      smul_add g u v := smul_add (M := ℂ) _ u v }
  have : ∀ n, SMulCommClass (H_seq n) ℂ (Fin (n + 1) → ℂ) := fun n ↦
    ⟨fun g c v ↦ by
      change ((-1 : ℂ) ^ (g : Multiplicative ℤ).toAdd) • (c • v) =
        c • (((-1 : ℂ) ^ (g : Multiplicative ℤ).toAdd) • v)
      rw [smul_comm]⟩
  have hact : ∀ n, ContinuousSMul (H_seq n) (Fin (n + 1) → ℂ) := fun n ↦
    ⟨by
      change Continuous (fun p : H_seq n × (Fin (n + 1) → ℂ) ↦
        ((-1 : ℂ) ^ (p.1 : Multiplicative ℤ).toAdd) • p.2)
      have hchar : Continuous (fun g : H_seq n ↦ (-1 : ℂ) ^ (g : Multiplicative ℤ).toAdd) :=
        continuous_of_discreteTopology
      exact (hchar.comp continuous_fst).smul continuous_snd⟩
  exact finsuppNat_isStrictInductiveLimit.continuousSMul H_seq monotone_const (fun _ ↦ ⟨0, trivial⟩)
    hact (fun n g v ↦ (finsuppNatIncl n).map_smul _ v)

end ConcreteWitness

end SchwartzBruhat
