module

public import PaperLib.Topology.TopologicalGroup.PolishIsometryGroup.Basic

import Mathlib.Data.Nat.Pairing
import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe
import PaperLib.Topology.TopologicalGroup.PolishIsometryGroup.CompactBallDecomposition
import PaperLib.Topology.TopologicalGroup.PolishIsometryGroup.LieTower

/-!
# Necessity Direction of the Kwiatkowska–Solecki Characterization

This module proves unconditionally (under standard Lean axioms) the Gao–Kechris /
Kwiatkowska–Solecki necessity theorem: for every locally compact separable metric space $M$,
the Polish pointwise isometry group `PaperLib.Metric.PointwiseIsometryGroup M` satisfies
Kwiatkowska–Solecki Property $(*)$ (`PaperLib.TopologicalGroup.HasKwiatkowskaSoleckiProperty`).

## Proof strategy

Given a locally compact separable metric space $M$ and an identity neighborhood $U$ in
$G := \mathrm{Iso}(M)$:
1. Shrink $U$ to a basic pointwise neighborhood
   $\{g \mid \forall x \in F,\, d(g(x), x) < \varepsilon\}$ for a finite subset $F \subseteq M$
   and $\varepsilon > 0$.
2. Let $S_F := \bigcup_{x \in F} C(x)$ be the finite union of compact-ball chain equivalence classes
   from `PaperLib.Topology.TopologicalGroup.PolishIsometryGroup.CompactBallDecomposition`. By
   `locallyCompactSpace_pointwiseIsometryGroup_of_finset_classes`, $\mathrm{Iso}(S_F)$ is locally
   compact Hausdorff.
3. Apply the unconditional Gleason–Yamabe / Montgomery–Zippin theorem
   (`TopologicalGroup.exists_open_almostConnected_admitsLieApproximation`) to obtain an open
   almost-connected subgroup $V_0 \le \mathrm{Iso}(S_F)$ admitting projective Lie approximation,
   and pick a compact normal Lie-quotient kernel $K_0 \trianglelefteq V_0$ inside the
   $(F, \varepsilon)$-neighborhood of $1$. Pulling $V_0$ back to $G$ gives an open subgroup
   $O_0 \le G$, a continuous homomorphism $\varphi_0 : O_0 \to V_0 / K_0$, and a closed normal
   subgroup $H := \ker(\varphi_0) \le O_0$ with $H \subseteq U$ and $N_G(H) \supseteq O_0$ open.
4. Enumerate the countably many chain classes $\{C_i\}_{i \in \mathbb{N}}$ of $M$. On each locally
   compact Polish group $\mathrm{Iso}(C_i)$, apply Gleason–Yamabe to obtain an open subgroup
   $V_i \le \mathrm{Iso}(C_i)$ and a countable family of compact normal Lie-quotient kernels
   $(K_{i,m})_{m \in \mathbb{N}}$ with $\bigcap_m K_{i,m} = \{1\}$.
5. Interleave the pairs $(i, m)$ via `Nat.unpair` to form a Lie tower $(O_n, L_n, \varphi_n)$
   above $(O_0, V_0 / K_0, \varphi_0)$, verify point separation and sequential tower completeness
   by compact-kernel compactness on each $V_i$, and invoke
   `PaperLib.TopologicalGroup.locallyCompactSpace_quotient_ker_of_lieTower` to conclude that
   $O_0 / \ker(\varphi_0)$—and hence $N_G(H) / H$—is locally compact.

## Main declaration

- `PaperLib.Metric.hasKwiatkowskaSoleckiProperty_pointwiseIsometryGroup_direct`: unconditional
  standard-Lean-axioms proof that `PaperLib.Metric.PointwiseIsometryGroup M` satisfies
  `PaperLib.TopologicalGroup.HasKwiatkowskaSoleckiProperty` for every locally compact separable
  metric space $M$.

## References

- A. Kwiatkowska and S. Solecki, *Spatial models of Boolean actions and groups of isometries*,
  *Ergodic Theory Dynam. Systems* **31** (2011), no. 2, 405–421, Theorem 1.2,
  DOI `10.1017/S0143385709001138`.
- S. Gao and A. S. Kechris, *On the classification of Polish metric spaces up to isometry*,
  *Mem. Amer. Math. Soc.* **161** (2003), no. 766, Theorem 5.4,
  DOI `10.1090/memo/0766`.
- D. Montgomery and L. Zippin, *Topological Transformation Groups*, Interscience Publishers,
  New York, 1955.
-/

open Filter Set TopologicalSpace Topology
open scoped ContDiff Manifold Pointwise Topology

namespace PaperLib.Metric

section Helpers

/-! ### Section 1: Compact-kernel convergence and normalizer-quotient local compactness -/

/-- In a locally compact Hausdorff topological group `V`, if `K : ℕ → Subgroup V` is a sequence of
compact normal subgroups with trivial intersection `⋂ m, K m = {1}`, and `u : ℕ → V` has convergent
images in every quotient `V ⧸ K m`, then `u` converges in `V`. -/
private lemma exists_tendsto_of_quotient_compact_kernels
    {V : Type*} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
    [LocallyCompactSpace V] [T2Space V]
    (K : ℕ → Subgroup V) [∀ m, (K m).Normal]
    (hK_comp : ∀ m, IsCompact (K m : Set V))
    (hK_sep : ∀ v : V, (∀ m, v ∈ K m) → v = 1)
    (u : ℕ → V) (z : ∀ m, V ⧸ K m)
    (hz : ∀ m, Tendsto (fun k ↦ (QuotientGroup.mk (u k) : V ⧸ K m)) atTop (𝓝 (z m))) :
    ∃ v₀ : V, Tendsto u atTop (𝓝 v₀) := by
  have hT2_quot : ∀ m, T2Space (V ⧸ K m) := fun m ↦ by
    have _ : IsClosed (K m : Set V) := (hK_comp m).isClosed
    infer_instance
  obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (z 0)
  obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds (1 : V)
  let W : Set V := (w * ·) '' C
  have hW_comp : IsCompact W := hC_comp.image (continuous_const.mul continuous_id)
  have hW_nhds : W ∈ 𝓝 w := by
    have hmem := (Homeomorph.mulLeft w).isOpenMap.image_mem_nhds hC_nhds
    simpa [W] using hmem
  have hQ_nhds : (QuotientGroup.mk : V → V ⧸ K 0) '' W ∈ 𝓝 (z 0) := by
    rw [← hw]
    exact (QuotientGroup.isOpenMap_coe (N := K 0)).image_mem_nhds hW_nhds
  let S : Set V := W * (K 0 : Set V)
  have hS_comp : IsCompact S := hW_comp.mul (hK_comp 0)
  have hu_mem_S : ∀ᶠ k in atTop, u k ∈ S := by
    filter_upwards [(hz 0).eventually hQ_nhds] with k hk
    obtain ⟨w', hw'W, hmk⟩ := hk
    have hrel : w'⁻¹ * u k ∈ K 0 := QuotientGroup.leftRel_apply.mp (Quotient.exact' hmk)
    exact ⟨w', hw'W, w'⁻¹ * u k, hrel, mul_inv_cancel_left w' (u k)⟩
  have hle_S : Filter.map u atTop ≤ 𝓟 S := le_principal_iff.mpr hu_mem_S
  obtain ⟨v₀, _, hv₀_cl⟩ := hS_comp.exists_clusterPt hle_S
  refine ⟨v₀, ?_⟩
  by_contra hnot
  rw [tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨O, hO_open, hv₀O, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ k in atTop, u k ∈ Oᶜ := by
    rw [Filter.frequently_iff]
    intro s hs
    by_contra hall
    push Not at hall
    exact hfreq (Filter.mem_of_superset hs fun k hk ↦ by simpa using hall k hk)
  have hne : Filter.NeBot (Filter.map u atTop ⊓ 𝓟 Oᶜ) := by
    rw [Filter.inf_principal_neBot_iff]
    intro A hA
    obtain ⟨k, hkO, hkA⟩ := (hfreq'.and_eventually (Filter.mem_map.mp hA)).exists
    exact ⟨u k, hkA, hkO⟩
  have hSO_comp : IsCompact (S ∩ Oᶜ) := hS_comp.inter_right hO_open.isClosed_compl
  have hle_SO : Filter.map u atTop ⊓ 𝓟 Oᶜ ≤ 𝓟 (S ∩ Oᶜ) := by
    rw [← Filter.inf_principal]
    exact inf_le_inf_right _ hle_S
  obtain ⟨v₁, hv₁SO, hv₁_cl⟩ := hSO_comp.exists_clusterPt hle_SO
  have hv₁_cl_u : ClusterPt v₁ (Filter.map u atTop) := hv₁_cl.mono inf_le_left
  have hv₁_ne : v₁ ≠ v₀ := fun heq ↦ hv₁SO.2 (heq ▸ hv₀O)
  have hmk_eq : ∀ m, (QuotientGroup.mk v₀ : V ⧸ K m) = QuotientGroup.mk v₁ := fun m ↦ by
    have _ : T2Space (V ⧸ K m) := hT2_quot m
    have hcl0 : ClusterPt (QuotientGroup.mk v₀ : V ⧸ K m) (𝓝 (z m)) :=
      (hv₀_cl.map QuotientGroup.continuous_mk.continuousAt tendsto_map).mono (by
        rw [Filter.map_map]; exact hz m)
    have hcl1 : ClusterPt (QuotientGroup.mk v₁ : V ⧸ K m) (𝓝 (z m)) :=
      (hv₁_cl_u.map QuotientGroup.continuous_mk.continuousAt tendsto_map).mono (by
        rw [Filter.map_map]; exact hz m)
    have h0 : (QuotientGroup.mk v₀ : V ⧸ K m) = z m := eq_of_nhds_neBot hcl0
    have h1 : (QuotientGroup.mk v₁ : V ⧸ K m) = z m := eq_of_nhds_neBot hcl1
    rw [h0, h1]
  have hdiff : v₀⁻¹ * v₁ = 1 := hK_sep (v₀⁻¹ * v₁) fun m ↦
    QuotientGroup.leftRel_apply.mp (Quotient.exact' (hmk_eq m))
  exact hv₁_ne (inv_mul_eq_one.mp hdiff).symm

/-- If `O` is an open subgroup of a topological group `G`, `K` is a closed normal subgroup of `O`
such that `O ⧸ K` is locally compact, then `H := K.map O.subtype` is a Kwiatkowska–Solecki
subgroup of `G`. -/
private lemma isKwiatkowskaSoleckiSubgroup_of_open_subgroup_quotient
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (O : Subgroup G) (hO_open : IsOpen (O : Set G))
    (K : Subgroup O) [hK_norm : K.Normal] (hK_closed : IsClosed (K : Set O))
    (hLC : LocallyCompactSpace (O ⧸ K)) :
    PaperLib.TopologicalGroup.IsKwiatkowskaSoleckiSubgroup (K.map O.subtype) := by
  let H : Subgroup G := K.map O.subtype
  have hO_closed : IsClosed (O : Set G) := O.isClosed_of_isOpen hO_open
  have hH_closed : IsClosed (H : Set G) := by
    change IsClosed ((Subtype.val : O → G) '' (K : Set O))
    exact hO_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hK_closed
  have hO_le_norm : O ≤ Subgroup.normalizer (H : Set G) := by
    intro g hg x
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨g, hg⟩ * k * ⟨g, hg⟩⁻¹, hK_norm.conj_mem k hk ⟨g, hg⟩, by simp⟩
    · intro hgx
      have h1 : g⁻¹ * (g * x * g⁻¹) * g = x := by group
      rw [← h1]
      obtain ⟨k, hk, hk_eq⟩ := hgx
      change (k : G) = g * x * g⁻¹ at hk_eq
      refine ⟨⟨g, hg⟩⁻¹ * k * ⟨g, hg⟩, ?_, by simp [hk_eq]⟩
      simpa using hK_norm.conj_mem k hk ⟨g, hg⟩⁻¹
  have hNH_open : IsOpen (Subgroup.normalizer (H : Set G) : Set G) :=
    Subgroup.isOpen_of_mem_nhds (Subgroup.normalizer (H : Set G))
      (Filter.mem_of_superset (hO_open.mem_nhds O.one_mem) hO_le_norm)
  -- Construct the open embedding `e : O ⧸ K → G ⧸ H`.
  let e : O ⧸ K → G ⧸ H := fun q ↦
    Quotient.liftOn' q (fun x : O ↦ (x.1 : G ⧸ H)) fun a b hab ↦ by
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      exact ⟨a⁻¹ * b, hab, rfl⟩
  have he_cont : Continuous e := by
    rw [(QuotientGroup.isQuotientMap_mk K).continuous_iff]
    exact continuous_quotient_mk'.comp continuous_subtype_val
  have he_inj : Function.Injective e := fun q₁ q₂ hq ↦
    Quotient.inductionOn₂' q₁ q₂ (fun a b h ↦ by
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      have hrel : a.1⁻¹ * b.1 ∈ H := QuotientGroup.leftRel_apply.mp (Quotient.exact' h)
      obtain ⟨k, hk, hkeq⟩ := hrel
      have hkeq' : k = a⁻¹ * b := Subtype.ext hkeq
      exact hkeq' ▸ hk) hq
  have he_open : IsOpenMap e := fun U hU ↦ by
    have h1 : IsOpen ((Subtype.val : O → G) '' ((QuotientGroup.mk : O → O ⧸ K) ⁻¹' U)) :=
      hO_open.isOpenMap_subtype_val _ (hU.preimage continuous_quotient_mk')
    have himg : e '' U =
        (QuotientGroup.mk : G → G ⧸ H) ''
          ((Subtype.val : O → G) '' ((QuotientGroup.mk : O → O ⧸ K) ⁻¹' U)) := by
      ext y
      constructor
      · rintro ⟨q, hqU, rfl⟩
        exact Quotient.inductionOn' q (fun x hxU ↦ ⟨x.1, ⟨x, hxU, rfl⟩, rfl⟩) hqU
      · rintro ⟨g, ⟨x, hxU, rfl⟩, rfl⟩
        exact ⟨QuotientGroup.mk x, hxU, rfl⟩
    rw [himg]
    exact QuotientGroup.isOpenMap_coe _ h1
  have he_emb : IsOpenEmbedding e :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap he_cont he_inj he_open
  have hLC_GH : LocallyCompactSpace (G ⧸ H) := ⟨fun x n hn ↦ by
    obtain ⟨g, rfl⟩ : ∃ g : G, (g : G ⧸ H) = x := Quotient.inductionOn' x fun g ↦ ⟨g, rfl⟩
    let Φ : O ⧸ K → G ⧸ H := fun q ↦ g • e q
    have hΦ_emb : IsOpenEmbedding Φ := (Homeomorph.smul g).isOpenEmbedding.comp he_emb
    have hΦ_one : Φ 1 = (g : G ⧸ H) := by
      change ((g * 1 : G) : G ⧸ H) = (g : G ⧸ H)
      rw [mul_one]
    obtain ⟨C, hC_nhds, hC_sub, hC_comp⟩ :=
      hLC.local_compact_nhds (1 : O ⧸ K) (Φ ⁻¹' n)
        (hΦ_emb.continuous.continuousAt (hΦ_one.symm ▸ hn))
    refine ⟨Φ '' C, ?_, image_subset_iff.mpr hC_sub, hC_comp.image hΦ_emb.continuous⟩
    rw [← hΦ_one]
    exact hΦ_emb.isOpenMap.image_mem_nhds hC_nhds⟩
  have hLC_NH : LocallyCompactSpace (PaperLib.Subgroup.NormalizerQuotient H) :=
    (PaperLib.Subgroup.NormalizerQuotient.locallyCompactSpace_iff hNH_open).mpr hLC_GH
  exact ⟨hH_closed, hNH_open, hLC_NH⟩

/-- From `AdmitsLieApproximation V` and `FirstCountableTopology V`, extract a countable sequence of
compact normal Lie-quotient kernels with trivial intersection. -/
private lemma exists_countable_isLieQuotientKernel_sep
    {V : Type*} [Group V] [TopologicalSpace V] [FirstCountableTopology V]
    (hApprox : TopologicalGroup.AdmitsLieApproximation V) :
    ∃ K : ℕ → Subgroup V, (∀ m, (K m).IsLieQuotientKernel) ∧
      (∀ v : V, (∀ m, v ∈ K m) → v = 1) := by
  have _ : T2Space V := TopologicalGroup.t2Space_of_admitsLieApproximation hApprox
  obtain ⟨B, hB⟩ := Filter.exists_antitone_basis (𝓝 (1 : V))
  obtain ⟨J, _, _, _, N, hN⟩ := hApprox
  have hpick : ∀ m : ℕ, ∃ j : J, (N j : Set V) ⊆ B m := fun m ↦
    hN.exists_subset_nhds (hB.mem m)
  choose j hj using hpick
  refine ⟨fun m ↦ N (j m), fun m ↦ hN.isLieQuotientKernel (j m), fun v hv ↦ ?_⟩
  by_contra hv1
  have hcompl : ({v}ᶜ : Set V) ∈ 𝓝 (1 : V) :=
    isClosed_singleton.isOpen_compl.mem_nhds (fun h ↦ hv1 (Set.mem_singleton_iff.mp h).symm)
  obtain ⟨m, _, hm⟩ := hB.toHasBasis.mem_iff.mp hcompl
  exact hm (hj m (hv m)) rfl

/-! ### Section 2: Chain-class stabilizers and restriction homomorphisms -/

/-- The open subgroup of `PointwiseIsometryGroup M` stabilizing `compactChainClass x`. -/
private def chainClassStab {M : Type*} [MetricSpace M] (x : M) :
    Subgroup (PointwiseIsometryGroup M) where
  carrier := {g | g x ∈ compactChainClass x}
  one_mem' := self_mem_compactChainClass x
  mul_mem' {a b} ha hb := by
    have h1 : compactChainRel x (a x) := mem_compactChainClass.mp ha
    have h2 : compactChainRel (a x) (a (b x)) :=
      (compactChainRel_map a.toIsometryEquiv).mpr (mem_compactChainClass.mp hb)
    exact mem_compactChainClass.mpr (compactChainRel_equivalence.trans h1 h2)
  inv_mem' {a} ha := by
    have h1 : compactChainRel (a⁻¹ x) (a⁻¹ (a x)) :=
      (compactChainRel_map a⁻¹.toIsometryEquiv).mpr (mem_compactChainClass.mp ha)
    rw [a.inv_apply_self] at h1
    exact mem_compactChainClass.mpr (compactChainRel_equivalence.symm h1)

private lemma isOpen_chainClassStab {M : Type*} [MetricSpace M] [LocallyCompactSpace M] (x : M) :
    IsOpen (chainClassStab x : Set (PointwiseIsometryGroup M)) := by
  have hcont : Continuous (fun g : PointwiseIsometryGroup M ↦ g x) :=
    (continuous_apply x).comp PointwiseIsometryGroup.isInducing_coeFn.continuous
  exact (isOpen_compactChainClass x).preimage hcont

private lemma mem_compactChainClass_iff_of_mem_chainClassStab
    {M : Type*} [MetricSpace M] {x : M}
    {g : PointwiseIsometryGroup M} (hg : g ∈ chainClassStab x) (y : M) :
    g y ∈ compactChainClass x ↔ y ∈ compactChainClass x := by
  have hgx : compactChainRel x (g x) := mem_compactChainClass.mp hg
  constructor
  · intro hgy
    have h1 : compactChainRel (g x) (g y) :=
      compactChainRel_equivalence.trans (compactChainRel_equivalence.symm hgx)
        (mem_compactChainClass.mp hgy)
    exact mem_compactChainClass.mpr ((compactChainRel_map g.toIsometryEquiv).mp h1)
  · intro hy
    have h1 : compactChainRel (g x) (g y) :=
      (compactChainRel_map g.toIsometryEquiv).mpr (mem_compactChainClass.mp hy)
    exact mem_compactChainClass.mpr (compactChainRel_equivalence.trans hgx h1)

/-- Restriction of a subgroup `O ≤ PointwiseIsometryGroup M` preserving a subset `S ⊆ M`
to a continuous group homomorphism `O →* PointwiseIsometryGroup S`. -/
private def restrictToSet {M : Type*} [MetricSpace M] (S : Set M)
    (O : Subgroup (PointwiseIsometryGroup M))
    (hO : ∀ g ∈ O, ∀ y : M, g y ∈ S ↔ y ∈ S) :
    O →* PointwiseIsometryGroup S where
  toFun g := PointwiseIsometryGroup.ofIsometryEquiv
    { toFun := fun y ↦ ⟨g.1 y.1, (hO g.1 g.2 y.1).mpr y.2⟩
      invFun := fun y ↦ ⟨g.1⁻¹ y.1, (hO g.1⁻¹ (O.inv_mem g.2) y.1).mpr y.2⟩
      left_inv := fun y ↦ Subtype.ext (g.1.inv_apply_self y.1)
      right_inv := fun y ↦ Subtype.ext (g.1.apply_inv_self y.1)
      isometry_toFun := Isometry.of_dist_eq fun a b ↦ g.1.dist_eq a.1 b.1 }
  map_one' := by
    ext y
    rfl
  map_mul' a b := by
    ext y
    rfl

private lemma continuous_restrictToSet {M : Type*} [MetricSpace M] (S : Set M)
    (O : Subgroup (PointwiseIsometryGroup M))
    (hO : ∀ g ∈ O, ∀ y : M, g y ∈ S ↔ y ∈ S) :
    Continuous (restrictToSet S O hO) := by
  rw [PointwiseIsometryGroup.isInducing_coeFn.continuous_iff]
  refine continuous_pi fun y : S ↦ Continuous.subtype_mk ?_ _
  exact ((continuous_apply y.1).comp
    (PointwiseIsometryGroup.isInducing_coeFn.continuous.comp continuous_subtype_val))

/-- Every `PointwiseIsometryGroup X` of a metric space is Hausdorff. -/
private lemma t2Space_pointwiseIsometryGroup {X : Type*} [MetricSpace X] :
    T2Space (PointwiseIsometryGroup X) := by
  have hemb : IsEmbedding (fun g : PointwiseIsometryGroup X ↦ (g : X → X)) :=
    ⟨PointwiseIsometryGroup.isInducing_coeFn, fun a b hab ↦ by
      ext x; exact congrFun hab x⟩
  exact hemb.t2Space

/-- Antitone prefix intersection of a base subgroup `O₀` with `W (Nat.unpair k).1`. -/
private def prefixInfSubgroup {G : Type*} [Group G] (O₀ : Subgroup G) (W : ℕ → Subgroup G) :
    ℕ → Subgroup G
  | 0 => O₀
  | n + 1 => prefixInfSubgroup O₀ W n ⊓ W (Nat.unpair n).1

end Helpers

/-! ### Section 3: Proof of the necessity direction -/

public section

/-- **Gao–Kechris / Kwiatkowska–Solecki necessity (unconditional under standard Lean axioms)**:
for every locally compact separable metric space $M$, the Polish group
`PaperLib.Metric.PointwiseIsometryGroup M` satisfies Kwiatkowska–Solecki Property $(*)$. -/
theorem hasKwiatkowskaSoleckiProperty_pointwiseIsometryGroup_direct.{u}
    {M : Type u} [MetricSpace M] [LocallyCompactSpace M] [SeparableSpace M] :
    PaperLib.TopologicalGroup.HasKwiatkowskaSoleckiProperty (PointwiseIsometryGroup M) := by
  classical
  -- Degenerate case: `M` is empty, so `PointwiseIsometryGroup M` is subsingleton and discrete.
  by_cases hne : Nonempty M
  swap
  · have hE : IsEmpty M := not_nonempty_iff.mp hne
    have _ : Subsingleton (PointwiseIsometryGroup M) :=
      ⟨fun a b ↦ by ext x; exact hE.elim x⟩
    intro U hU
    refine ⟨⊥, fun x hx ↦ (Subgroup.mem_bot.mp hx).symm ▸ mem_of_mem_nhds hU, ?_⟩
    have hbot_open : IsOpen ((⊥ : Subgroup (PointwiseIsometryGroup M)) :
        Set (PointwiseIsometryGroup M)) := by
      have heq : ((⊥ : Subgroup (PointwiseIsometryGroup M)) :
          Set (PointwiseIsometryGroup M)) = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ Subsingleton.elim x 1
      rw [heq]
      exact isOpen_univ
    exact PaperLib.TopologicalGroup.isKwiatkowskaSoleckiSubgroup_of_isOpen hbot_open
  -- Main case: `Nonempty M`.
  let G := PointwiseIsometryGroup M
  have _ : FirstCountableTopology G := inferInstance
  intro U hU
  -- Step 1: Shrink `U` to a basic pointwise neighborhood determined by `F : Finset M`, `ε > 0`.
  rw [PointwiseIsometryGroup.isInducing_coeFn.nhds_eq_comap] at hU
  obtain ⟨Vpi, hVpi_nhds, hVpi_sub⟩ := Filter.mem_comap.mp hU
  rw [nhds_pi] at hVpi_nhds
  obtain ⟨I, hI_fin, t, ht_nhds, ht_sub⟩ := Filter.mem_pi.mp hVpi_nhds
  let F : Finset M := hI_fin.toFinset
  have hball_x : ∀ x : M, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ t x := fun x ↦
    Metric.mem_nhds_iff.mp (by simpa using ht_nhds x)
  choose r hr_pos hr_sub using hball_x
  let ε : ℝ := if hF : F.Nonempty then F.inf' hF r else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with hF
    · exact (Finset.lt_inf'_iff hF).mpr fun x _ ↦ hr_pos x
    · positivity
  have hFε_sub : {g : G | ∀ x ∈ F, dist (g x) x < ε} ⊆ U := fun g hg ↦ by
    refine hVpi_sub (ht_sub fun x hxI ↦ ?_)
    have hxF : x ∈ F := hI_fin.mem_toFinset.mpr hxI
    have hFne : F.Nonempty := ⟨x, hxF⟩
    have hle : ε ≤ r x := by
      simp only [ε, hFne, ↓reduceDIte]
      exact Finset.inf'_le r hxF
    exact hr_sub x (Metric.mem_ball.mpr (lt_of_lt_of_le (hg x hxF) hle))
  -- Step 2: Base level `0` on `S_F := ⋃ x ∈ F, compactChainClass x`.
  let SF : Set M := ⋃ x ∈ F, compactChainClass x
  have _ : LocallyCompactSpace (PointwiseIsometryGroup SF) :=
    locallyCompactSpace_pointwiseIsometryGroup_of_finset_classes F
  have _ : T2Space (PointwiseIsometryGroup SF) := t2Space_pointwiseIsometryGroup
  let OF : Subgroup G := ⨅ x ∈ F, chainClassStab x
  have hOF_open : IsOpen (OF : Set G) := by
    have heq : (OF : Set G) = ⋂ x ∈ F, (chainClassStab x : Set G) := by
      ext g
      simp [OF]
    rw [heq]
    exact isOpen_biInter_finset fun x _ ↦ isOpen_chainClassStab x
  have hOF_pres : ∀ g ∈ OF, ∀ y : M, g y ∈ SF ↔ y ∈ SF := fun g hg y ↦ by
    have hg' : ∀ x ∈ F, g ∈ chainClassStab x := by
      intro x hx
      have h1 := Subgroup.mem_iInf.mp hg x
      exact Subgroup.mem_iInf.mp h1 hx
    simp only [SF, Set.mem_iUnion]
    exact exists_congr fun x ↦ exists_congr fun hx ↦
      mem_compactChainClass_iff_of_mem_chainClassStab (hg' x hx) y
  let rF : OF →* PointwiseIsometryGroup SF := restrictToSet SF OF hOF_pres
  have hrF_cont : Continuous rF := continuous_restrictToSet SF OF hOF_pres
  -- Apply Gleason–Yamabe to `PointwiseIsometryGroup SF`.
  obtain ⟨V₀, _, _, _, hV₀_approx⟩ :=
    TopologicalGroup.exists_open_almostConnected_admitsLieApproximation
      (⊥ : Subgroup (PointwiseIsometryGroup SF)) inferInstance
  -- Pick a compact normal Lie-quotient kernel `K₀ ◁ V₀` inside the `(F, ε)`-ball.
  let W₀_set : Set V₀ :=
    {v : V₀ | ∀ x (hx : x ∈ F),
      dist ((v.1 ⟨x, Set.mem_biUnion hx (self_mem_compactChainClass x)⟩).1) x < ε}
  have hW₀_nhds : W₀_set ∈ 𝓝 (1 : V₀) := by
    have hopen : IsOpen W₀_set := by
      have heq : W₀_set = ⋂ x ∈ F.attach,
          {v : V₀ | dist ((v.1 ⟨x.1, Set.mem_biUnion x.2 (self_mem_compactChainClass x.1)⟩).1)
            x.1 < ε} := by
        ext v
        simp [W₀_set]
      rw [heq]
      refine isOpen_biInter_finset fun x _ ↦ ?_
      have hcont_x : Continuous (fun v : V₀ ↦
          (v.1 ⟨x.1, Set.mem_biUnion x.2 (self_mem_compactChainClass x.1)⟩).1) :=
        continuous_subtype_val.comp
          ((continuous_apply _).comp
            (PointwiseIsometryGroup.isInducing_coeFn.continuous.comp continuous_subtype_val))
      exact isOpen_lt (hcont_x.dist continuous_const) continuous_const
    refine hopen.mem_nhds fun x hx ↦ ?_
    simpa [dist_self] using hε_pos
  obtain ⟨J₀, _, _, _, N₀_fam, hN₀_fam⟩ := hV₀_approx
  obtain ⟨j₀, hj₀_sub⟩ := hN₀_fam.exists_subset_nhds hW₀_nhds
  let K₀ : Subgroup V₀ := N₀_fam j₀
  have hK₀_kern : K₀.IsLieQuotientKernel := hN₀_fam.isLieQuotientKernel j₀
  let _ : K₀.Normal := hK₀_kern.normal
  have hL₀_lie : TopologicalGroup.IsFiniteDimRealLieGroup (V₀ ⧸ K₀) :=
    hK₀_kern.isFiniteDimRealLieGroup
  -- Pull `V₀` back along `rF` to get the open base subgroup `O₀ ≤ G`.
  let O₀_sub : Subgroup OF := V₀.toSubgroup.comap rF
  have hO₀_sub_open : IsOpen (O₀_sub : Set OF) := V₀.isOpen.preimage hrF_cont
  let O₀ : Subgroup G := O₀_sub.map OF.subtype
  have hO₀_open : IsOpen (O₀ : Set G) := by
    change IsOpen ((Subtype.val : OF → G) '' (O₀_sub : Set OF))
    exact hOF_open.isOpenMap_subtype_val _ hO₀_sub_open
  have hO₀_le_OF : O₀ ≤ OF := by
    rintro g ⟨x, _, rfl⟩
    exact x.2
  have hO₀_mem_V₀ : ∀ g : O₀, rF ⟨g.1, hO₀_le_OF g.2⟩ ∈ V₀.toSubgroup := fun g ↦ by
    obtain ⟨x, hx, hxg⟩ := g.2
    have hxeq : x = ⟨g.1, hO₀_le_OF g.2⟩ := Subtype.ext hxg
    exact hxeq ▸ hx
  let rF₀ : O₀ →* V₀ :=
    { toFun := fun g ↦ ⟨rF ⟨g.1, hO₀_le_OF g.2⟩, hO₀_mem_V₀ g⟩
      map_one' := Subtype.ext (map_one rF)
      map_mul' := fun a b ↦ Subtype.ext (map_mul rF ⟨a.1, hO₀_le_OF a.2⟩ ⟨b.1, hO₀_le_OF b.2⟩) }
  have hrF₀_cont : Continuous rF₀ :=
    Continuous.subtype_mk (hrF_cont.comp (continuous_subtype_val.subtype_mk _)) _
  let φ₀ : O₀ →* (V₀ ⧸ K₀) := (QuotientGroup.mk' K₀).comp rF₀
  have hφ₀_cont : Continuous φ₀ := QuotientGroup.continuous_mk.comp hrF₀_cont
  have hker₀_sub_U : ((φ₀.ker.map O₀.subtype : Subgroup G) : Set G) ⊆ U := by
    rintro _ ⟨g, hg, rfl⟩
    refine hFε_sub fun x hxF ↦ ?_
    have hgK₀ : rF₀ g ∈ K₀ := (QuotientGroup.eq_one_iff (rF₀ g)).mp hg
    exact hj₀_sub hgK₀ x hxF
  -- Step 3: Enumerate all chain classes `C i` and build local Lie approximations on `Iso(C i)`.
  have hQ_count : Countable (Quotient (compactChainSetoid M)) :=
    countable_quotient_compactChainSetoid
  have hQ_ne : Nonempty (Quotient (compactChainSetoid M)) :=
    ⟨Quotient.mk (compactChainSetoid M) (Classical.arbitrary M)⟩
  obtain ⟨q, hq_surj⟩ := exists_surjective_nat (Quotient (compactChainSetoid M))
  let rep : ℕ → M := fun i ↦ Quotient.out (q i)
  let C : ℕ → Set M := fun i ↦ compactChainClass (rep i)
  have hC_cover : ∀ x : M, ∃ i : ℕ, x ∈ C i := fun x ↦ by
    obtain ⟨i, hi⟩ := hq_surj (Quotient.mk (compactChainSetoid M) x)
    refine ⟨i, mem_compactChainClass.mpr ?_⟩
    have heq : Quotient.mk (compactChainSetoid M) (rep i) =
        Quotient.mk (compactChainSetoid M) x := by
      dsimp only [rep]
      rw [Quotient.out_eq, hi]
    exact compactChainSetoid_r.mp (Quotient.exact heq)
  -- For each `i`, get open `V i ≤ Iso(C i)` and countable separating Lie-quotient kernels `K i m`.
  have hCi_data : ∀ i : ℕ, ∃ (V : OpenSubgroup (PointwiseIsometryGroup (C i)))
      (K : ℕ → Subgroup V),
      (∀ m, (K m).IsLieQuotientKernel) ∧ (∀ v : V, (∀ m, v ∈ K m) → v = 1) := fun i ↦ by
    have _ : LocallyCompactSpace (PointwiseIsometryGroup (C i)) :=
      locallyCompactSpace_pointwiseIsometryGroup_compactChainClass (rep i)
    have _ : T2Space (PointwiseIsometryGroup (C i)) := t2Space_pointwiseIsometryGroup
    have hCi_closed : IsClosed (C i) := isClosed_compactChainClass (rep i)
    have _ : LocallyCompactSpace (C i) :=
      hCi_closed.isClosedEmbedding_subtypeVal.locallyCompactSpace
    have _ : SecondCountableTopology (C i) :=
      IsInducing.subtypeVal.secondCountableTopology
    have _ : SeparableSpace (C i) := TopologicalSpace.SecondCountableTopology.to_separableSpace
    have _ : PolishSpace (PointwiseIsometryGroup (C i)) := inferInstance
    obtain ⟨V, _, _, _, hV_approx⟩ :=
      TopologicalGroup.exists_open_almostConnected_admitsLieApproximation
        (⊥ : Subgroup (PointwiseIsometryGroup (C i))) inferInstance
    have _ : SecondCountableTopology V := IsInducing.subtypeVal.secondCountableTopology
    have _ : FirstCountableTopology V := inferInstance
    obtain ⟨K, hK_kern, hK_sep⟩ := exists_countable_isLieQuotientKernel_sep hV_approx
    exact ⟨V, K, hK_kern, hK_sep⟩
  choose V K hK_kern hK_sep using hCi_data
  -- Restriction maps `res i : chainClassStab (rep i) →* PointwiseIsometryGroup (C i)`
  -- and open pullback subgroups `W i ≤ G` mapping into `V i`.
  let res : ∀ i : ℕ, chainClassStab (rep i) →* PointwiseIsometryGroup (C i) := fun i ↦
    restrictToSet (C i) (chainClassStab (rep i))
      (fun g hg y ↦ mem_compactChainClass_iff_of_mem_chainClassStab hg y)
  have hres_cont : ∀ i : ℕ, Continuous (res i) := fun i ↦
    continuous_restrictToSet (C i) (chainClassStab (rep i)) _
  let W_sub : ∀ i : ℕ, Subgroup (chainClassStab (rep i)) := fun i ↦
    (V i).toSubgroup.comap (res i)
  let W : ℕ → Subgroup G := fun i ↦ (W_sub i).map (chainClassStab (rep i)).subtype
  have hW_open : ∀ i : ℕ, IsOpen (W i : Set G) := fun i ↦
    (isOpen_chainClassStab (rep i)).isOpenMap_subtype_val _ ((V i).isOpen.preimage (hres_cont i))
  have hW_le_stab : ∀ i : ℕ, W i ≤ chainClassStab (rep i) := by
    rintro i g ⟨x, _, rfl⟩
    exact x.2
  have hW_mem_V : ∀ (i : ℕ) (g : W i), res i ⟨g.1, hW_le_stab i g.2⟩ ∈ (V i).toSubgroup := by
    intro i g
    obtain ⟨x, hx, hxg⟩ := g.2
    have hxeq : x = ⟨g.1, hW_le_stab i g.2⟩ := Subtype.ext hxg
    exact hxeq ▸ hx
  let resV : ∀ i : ℕ, W i →* V i := fun i ↦
    { toFun := fun g ↦ ⟨res i ⟨g.1, hW_le_stab i g.2⟩, hW_mem_V i g⟩
      map_one' := Subtype.ext (map_one (res i))
      map_mul' := fun a b ↦
        Subtype.ext (map_mul (res i) ⟨a.1, hW_le_stab i a.2⟩ ⟨b.1, hW_le_stab i b.2⟩) }
  have hresV_cont : ∀ i : ℕ, Continuous (resV i) := fun i ↦
    Continuous.subtype_mk ((hres_cont i).comp (continuous_subtype_val.subtype_mk _)) _
  -- Step 4: Assemble the Lie tower `(O, d, L, φ)` indexed by `ℕ` using `Nat.unpair`.
  let O : ℕ → Subgroup G := prefixInfSubgroup O₀ W
  have hO_open : ∀ n, IsOpen (O n : Set G) := fun n ↦ by
    induction n with
    | zero => exact hO₀_open
    | succ n ih => exact ih.inter (hW_open (Nat.unpair n).1)
  have hO_anti : Antitone O := antitone_nat_of_succ_le fun _ ↦ inf_le_left
  have hO_le_W : ∀ n, O (n + 1) ≤ W (Nat.unpair n).1 := fun _ ↦ inf_le_right
  -- Extract Lie group data for `K₀` and each `K i m`.
  have hL₀_T2 : T2Space (V₀ ⧸ K₀) := hL₀_lie.1
  let d₀ : ℕ := hL₀_lie.2.choose
  let cs₀ : ChartedSpace (EuclideanSpace ℝ (Fin d₀)) (V₀ ⧸ K₀) := hL₀_lie.2.choose_spec.choose
  have hLie₀ : (let _ := cs₀; LieGroup (𝓡 d₀) ∞ (V₀ ⧸ K₀)) := hL₀_lie.2.choose_spec.choose_spec
  let normK : ∀ i m, (K i m).Normal := fun i m ↦ (hK_kern i m).normal
  have hL_im_lie : ∀ i m,
      (let _ := normK i m; TopologicalGroup.IsFiniteDimRealLieGroup (V i ⧸ K i m)) :=
    fun i m ↦ (hK_kern i m).isFiniteDimRealLieGroup
  let d_im : ℕ → ℕ → ℕ := fun i m ↦ (hL_im_lie i m).2.choose
  let cs_im : ∀ i m, ChartedSpace (EuclideanSpace ℝ (Fin (d_im i m))) (V i ⧸ K i m) :=
    fun i m ↦ (hL_im_lie i m).2.choose_spec.choose
  have hLie_im : ∀ i m,
      (let _ := normK i m; let _ := cs_im i m; LieGroup (𝓡 (d_im i m)) ∞ (V i ⧸ K i m)) :=
    fun i m ↦ (hL_im_lie i m).2.choose_spec.choose_spec
  have hT2_im : ∀ i m, T2Space (V i ⧸ K i m) := fun i m ↦ (hL_im_lie i m).1
  let L : ℕ → Type u := fun n ↦
    match n with
    | 0 => V₀ ⧸ K₀
    | n + 1 => V (Nat.unpair n).1 ⧸ K (Nat.unpair n).1 (Nat.unpair n).2
  let d : ℕ → ℕ := fun n ↦
    match n with
    | 0 => d₀
    | n + 1 => d_im (Nat.unpair n).1 (Nat.unpair n).2
  let instGrpL : ∀ n, Group (L n) := fun n ↦
    match n with
    | 0 => inferInstance
    | n + 1 =>
      let _ := normK (Nat.unpair n).1 (Nat.unpair n).2
      inferInstance
  let instTopL : ∀ n, TopologicalSpace (L n) := fun n ↦
    match n with
    | 0 => inferInstance
    | n + 1 => inferInstance
  let instT2L : ∀ n, T2Space (L n) := fun n ↦
    match n with
    | 0 => hL₀_T2
    | n + 1 => hT2_im (Nat.unpair n).1 (Nat.unpair n).2
  let instChartL : ∀ n, ChartedSpace (EuclideanSpace ℝ (Fin (d n))) (L n) := fun n ↦
    match n with
    | 0 => cs₀
    | n + 1 => cs_im (Nat.unpair n).1 (Nat.unpair n).2
  have instLieL : ∀ n, LieGroup (𝓡 (d n)) ∞ (L n) := fun n ↦
    match n with
    | 0 => hLie₀
    | n + 1 => hLie_im (Nat.unpair n).1 (Nat.unpair n).2
  let φ : ∀ n, O n →* L n := fun n ↦
    match n with
    | 0 => φ₀
    | n + 1 =>
      let _ := normK (Nat.unpair n).1 (Nat.unpair n).2
      (QuotientGroup.mk' (K (Nat.unpair n).1 (Nat.unpair n).2)).comp
        ((resV (Nat.unpair n).1).comp (Subgroup.inclusion (hO_le_W n)))
  have hφ_cont : ∀ n, Continuous (φ n) := fun n ↦
    match n with
    | 0 => hφ₀_cont
    | n + 1 =>
      QuotientGroup.continuous_mk.comp
        ((hresV_cont (Nat.unpair n).1).comp (continuous_subtype_val.subtype_mk _))
  -- Step 5: Verify point separation on `⋂ n, O n`.
  have hsep : ∀ g : G, (∀ n, g ∈ O n) → (∀ n (h : g ∈ O n), φ n ⟨g, h⟩ = 1) → g = 1 := by
    intro g hgO hgφ
    ext x
    obtain ⟨i, hxC⟩ := hC_cover x
    have hgW : g ∈ W i := by
      have h := hO_le_W (Nat.pair i 0) (hgO (Nat.pair i 0 + 1))
      simpa [Nat.unpair_pair] using h
    have hv_eq_one : resV i ⟨g, hgW⟩ = 1 := by
      refine hK_sep i (resV i ⟨g, hgW⟩) fun m ↦ ?_
      let n := Nat.pair i m
      have hunp : Nat.unpair n = (i, m) := Nat.unpair_pair i m
      have hφ1 := hgφ (n + 1) (hgO (n + 1))
      let _ := normK i m
      have hmk : (QuotientGroup.mk (resV i ⟨g, hgW⟩) : V i ⧸ K i m) = 1 := by
        have h1 : ∀ (p : ℕ × ℕ) (hp : Nat.unpair n = p)
            (hW' : g ∈ W p.1) (hO' : g ∈ O (n + 1)),
            (let _ := normK p.1 p.2
             (QuotientGroup.mk (resV p.1 ⟨g, hW'⟩) : V p.1 ⧸ K p.1 p.2) = 1) := by
          rintro p rfl hW' hO'
          exact hφ1
        exact h1 (i, m) hunp hgW (hgO (n + 1))
      exact (QuotientGroup.eq_one_iff (resV i ⟨g, hgW⟩)).mp hmk
    have hres_eq : res i ⟨g, hW_le_stab i hgW⟩ = 1 := congrArg Subtype.val hv_eq_one
    have hx_eq := congrArg (fun f : PointwiseIsometryGroup (C i) ↦ (f ⟨x, hxC⟩).1) hres_eq
    simpa [res, restrictToSet] using hx_eq
  -- Step 6: Verify sequential completeness along the tower.
  have hcomp : ∀ (g : ℕ → G) (y : ∀ n, L n) (hg : ∀ n, g n ∈ O n),
      (∀ n, Tendsto (fun k ↦ φ n ⟨g (n + k), hO_anti (Nat.le_add_right n k) (hg (n + k))⟩)
        atTop (𝓝 (y n))) →
      ∃ g₀ : G, (∀ n, g₀ ∈ O n) ∧ Tendsto g atTop (𝓝 g₀) ∧
        ∀ n (h : g₀ ∈ O n), φ n ⟨g₀, h⟩ = y n := by
    intro g y hg hytend
    -- On each chain class `C i`, extract a limit `v_i ∈ V i` via compact-kernel convergence.
    have hCi_lim : ∀ i : ℕ, ∃ v₀ : V i,
        ∀ (x : M) (hx : x ∈ C i),
          Tendsto (fun k ↦ g k x) atTop (𝓝 ((v₀.1 ⟨x, hx⟩).1)) ∧
          Tendsto (fun k ↦ (g k)⁻¹ x) atTop (𝓝 ((v₀.1⁻¹ ⟨x, hx⟩).1)) := fun i ↦ by
      have _ : LocallyCompactSpace (PointwiseIsometryGroup (C i)) :=
        locallyCompactSpace_pointwiseIsometryGroup_compactChainClass (rep i)
      have _ : T2Space (PointwiseIsometryGroup (C i)) := t2Space_pointwiseIsometryGroup
      have _ : LocallyCompactSpace (V i) := (V i).isOpen.locallyCompactSpace
      let _ : ∀ m, (K i m).Normal := normK i
      have hK_comp : ∀ m, IsCompact (K i m : Set (V i)) := fun m ↦
        isCompact_iff_compactSpace.mpr (hK_kern i m).compactSpace
      let N_i : ℕ := Nat.pair i 0 + 1
      have hg_W : ∀ k, g (N_i + k) ∈ W i := fun k ↦ by
        have h1 : g (N_i + k) ∈ O (Nat.pair i 0 + 1) :=
          hO_anti (Nat.le_add_right N_i k) (hg (N_i + k))
        have h2 := hO_le_W (Nat.pair i 0) h1
        simpa [Nat.unpair_pair] using h2
      let u : ℕ → V i := fun k ↦ resV i ⟨g (N_i + k), hg_W k⟩
      -- Transport `y (Nat.pair i m + 1)` across `Nat.unpair_pair i m` to `V i ⧸ K i m`.
      have hz_ex : ∀ m : ℕ, ∃ z : V i ⧸ K i m,
          Tendsto (fun k ↦ (QuotientGroup.mk (u k) : V i ⧸ K i m)) atTop (𝓝 z) := fun m ↦ by
        let n := Nat.pair i m
        have hunp : Nat.unpair n = (i, m) := Nat.unpair_pair i m
        have htend_n := hytend (n + 1)
        -- Transport along `hunp : Nat.unpair n = (i, m)`.
        have htrans : ∀ (p : ℕ × ℕ) (hp : Nat.unpair n = p)
            (hW_shift : ∀ k, g (N_i + k) ∈ W p.1),
            ∃ z : V p.1 ⧸ K p.1 p.2,
              Tendsto (fun k ↦ (QuotientGroup.mk (resV p.1 ⟨g (N_i + k), hW_shift k⟩) :
                V p.1 ⧸ K p.1 p.2)) atTop (𝓝 z) := by
          rintro p rfl hW_shift
          refine ⟨y (n + 1), ?_⟩
          have hshift_tend : Tendsto
              (fun k ↦ φ (n + 1) ⟨g ((n + 1) + (N_i + k - (n + 1))),
                hO_anti (Nat.le_add_right (n + 1) _) (hg _)⟩)
              atTop (𝓝 (y (n + 1))) :=
            htend_n.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨n + 1 + b, fun k hk ↦ by omega⟩)
          refine hshift_tend.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (n + 1)] with k hk
          have heq_idx : (n + 1) + (N_i + k - (n + 1)) = N_i + k := by omega
          have hsub_eq : (⟨g ((n + 1) + (N_i + k - (n + 1))),
              hO_le_W n (hO_anti (Nat.le_add_right (n + 1) _) (hg _))⟩ : W (Nat.unpair n).1) =
              ⟨g (N_i + k), hW_shift k⟩ := by
            apply Subtype.ext
            simp [heq_idx]
          exact congrArg (fun x ↦ (QuotientGroup.mk (resV (Nat.unpair n).1 x) :
            V (Nat.unpair n).1 ⧸ K (Nat.unpair n).1 (Nat.unpair n).2)) hsub_eq
        exact htrans (i, m) hunp hg_W
      choose z hz using hz_ex
      obtain ⟨v₀, hv₀_tend⟩ :=
        exists_tendsto_of_quotient_compact_kernels (K i) hK_comp (hK_sep i) u z hz
      refine ⟨v₀, fun x hx ↦ ⟨?_, ?_⟩⟩
      · have heval : Tendsto (fun k ↦ ((u k).1 ⟨x, hx⟩).1) atTop (𝓝 ((v₀.1 ⟨x, hx⟩).1)) := by
          have hcont : Continuous (fun v : V i ↦ (v.1 ⟨x, hx⟩).1) :=
            continuous_subtype_val.comp
              ((continuous_apply (⟨x, hx⟩ : C i)).comp
                (PointwiseIsometryGroup.isInducing_coeFn.continuous.comp continuous_subtype_val))
          exact (hcont.tendsto v₀).comp hv₀_tend
        have heval' : Tendsto (fun k ↦ g (N_i + k) x) atTop (𝓝 ((v₀.1 ⟨x, hx⟩).1)) := heval
        have hcomm : (fun k ↦ g (k + N_i) x) = (fun k ↦ g (N_i + k) x) := by
          funext k; rw [add_comm]
        exact (Filter.tendsto_add_atTop_iff_nat N_i).mp (hcomm ▸ heval')
      · have heval : Tendsto (fun k ↦ (((u k).1)⁻¹ ⟨x, hx⟩).1)
            atTop (𝓝 ((v₀.1⁻¹ ⟨x, hx⟩).1)) := by
          have hcont : Continuous (fun v : V i ↦ (v.1⁻¹ ⟨x, hx⟩).1) :=
            continuous_subtype_val.comp
              ((continuous_apply (⟨x, hx⟩ : C i)).comp
                (PointwiseIsometryGroup.isInducing_coeFn.continuous.comp
                  (continuous_inv.comp continuous_subtype_val)))
          exact (hcont.tendsto v₀).comp hv₀_tend
        have hinv_eq : (fun k ↦ (((u k).1)⁻¹ ⟨x, hx⟩).1) = fun k ↦ (g (N_i + k))⁻¹ x := by
          funext k
          change ((res i ⟨g (N_i + k), hW_le_stab i (hg_W k)⟩)⁻¹ ⟨x, hx⟩).1 = _
          rw [← map_inv (res i)]
          rfl
        have heval' : Tendsto (fun k ↦ (g (N_i + k))⁻¹ x) atTop (𝓝 ((v₀.1⁻¹ ⟨x, hx⟩).1)) :=
          hinv_eq ▸ heval
        have hcomm : (fun k ↦ (g (k + N_i))⁻¹ x) = (fun k ↦ (g (N_i + k))⁻¹ x) := by
          funext k; rw [add_comm]
        exact (Filter.tendsto_add_atTop_iff_nat N_i).mp (hcomm ▸ heval')
    choose vlim hvlim using hCi_lim
    choose idx hidx using hC_cover
    let f : M → M := fun x ↦ ((vlim (idx x)).1 ⟨x, hidx x⟩).1
    let f_inv : M → M := fun x ↦ ((vlim (idx x)).1⁻¹ ⟨x, hidx x⟩).1
    have hf_tend : ∀ x : M, Tendsto (fun k ↦ g k x) atTop (𝓝 (f x)) := fun x ↦
      (hvlim (idx x) x (hidx x)).1
    have hfinv_tend : ∀ x : M, Tendsto (fun k ↦ (g k)⁻¹ x) atTop (𝓝 (f_inv x)) := fun x ↦
      (hvlim (idx x) x (hidx x)).2
    have hf_iso : ∀ x y : M, dist (f x) (f y) = dist x y := fun x y ↦ by
      have h1 : Tendsto (fun k ↦ dist (g k x) (g k y)) atTop (𝓝 (dist (f x) (f y))) :=
        (hf_tend x).dist (hf_tend y)
      have h2 : (fun k ↦ dist (g k x) (g k y)) = fun _ ↦ dist x y := by
        funext k; exact (g k).dist_eq x y
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hleft_inv : Function.LeftInverse f_inv f := fun x ↦ by
      have hdist : Tendsto (fun k ↦ dist ((g k)⁻¹ (f x)) x) atTop (𝓝 0) := by
        have heq : (fun k ↦ dist ((g k)⁻¹ (f x)) x) = fun k ↦ dist (f x) (g k x) := by
          funext k
          rw [← (g k)⁻¹.dist_eq (f x) (g k x), (g k).inv_apply_self]
        rw [heq]
        simpa [dist_self] using (tendsto_const_nhds (x := f x)).dist (hf_tend x)
      have hto_x : Tendsto (fun k ↦ (g k)⁻¹ (f x)) atTop (𝓝 x) :=
        tendsto_iff_dist_tendsto_zero.mpr hdist
      exact tendsto_nhds_unique (hfinv_tend (f x)) hto_x
    have hright_inv : Function.RightInverse f_inv f := fun x ↦ by
      have hdist : Tendsto (fun k ↦ dist (g k (f_inv x)) x) atTop (𝓝 0) := by
        have heq : (fun k ↦ dist (g k (f_inv x)) x) = fun k ↦ dist (f_inv x) ((g k)⁻¹ x) := by
          funext k
          rw [← (g k).dist_eq (f_inv x) ((g k)⁻¹ x), (g k).apply_inv_self]
        rw [heq]
        simpa [dist_self] using (tendsto_const_nhds (x := f_inv x)).dist (hfinv_tend x)
      have hto_x : Tendsto (fun k ↦ g k (f_inv x)) atTop (𝓝 x) :=
        tendsto_iff_dist_tendsto_zero.mpr hdist
      exact tendsto_nhds_unique (hf_tend (f_inv x)) hto_x
    let g₀ : G := PointwiseIsometryGroup.ofIsometryEquiv
      { toFun := f
        invFun := f_inv
        left_inv := hleft_inv
        right_inv := hright_inv
        isometry_toFun := Isometry.of_dist_eq hf_iso }
    have hg₀_tend : Tendsto g atTop (𝓝 g₀) := by
      rw [PointwiseIsometryGroup.isInducing_coeFn.tendsto_nhds_iff]
      exact tendsto_pi_nhds.mpr hf_tend
    have hg₀_O : ∀ n, g₀ ∈ O n := fun n ↦ by
      have hcl : IsClosed (O n : Set G) := (O n).isClosed_of_isOpen (hO_open n)
      refine hcl.mem_of_tendsto hg₀_tend ?_
      filter_upwards [Filter.eventually_ge_atTop n] with k hk
      exact hO_anti hk (hg k)
    refine ⟨g₀, hg₀_O, hg₀_tend, fun n hn ↦ ?_⟩
    have _ : T2Space (L n) := instT2L n
    have ht_sub : Tendsto
        (fun k ↦ (⟨g (n + k), hO_anti (Nat.le_add_right n k) (hg (n + k))⟩ : O n))
        atTop (𝓝 (⟨g₀, hn⟩ : O n)) := by
      refine tendsto_subtype_rng.mpr ?_
      exact hg₀_tend.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
    have ht_φ : Tendsto
        (fun k ↦ φ n ⟨g (n + k), hO_anti (Nat.le_add_right n k) (hg (n + k))⟩)
        atTop (𝓝 (φ n ⟨g₀, hn⟩)) :=
      ((hφ_cont n).tendsto ⟨g₀, hn⟩).comp ht_sub
    exact tendsto_nhds_unique ht_φ (hytend n)
  -- Step 7: Apply the Lie-tower local compactness theorem and transfer to `NormalizerQuotient H`.
  have hLC_O₀ : LocallyCompactSpace (O 0 ⧸ (φ 0).ker) :=
    @PaperLib.TopologicalGroup.locallyCompactSpace_quotient_ker_of_lieTower
      G _ _ _ _ O hO_open hO_anti d L instGrpL instTopL instT2L instChartL instLieL
      φ hφ_cont hsep hcomp
  have hker₀_closed : IsClosed ((φ₀.ker : Subgroup O₀) : Set O₀) := by
    have _ : T2Space (V₀ ⧸ K₀) := hL₀_T2
    exact isClosed_singleton.preimage hφ₀_cont
  have hKS : PaperLib.TopologicalGroup.IsKwiatkowskaSoleckiSubgroup (φ₀.ker.map O₀.subtype) :=
    isKwiatkowskaSoleckiSubgroup_of_open_subgroup_quotient O₀ hO₀_open φ₀.ker hker₀_closed hLC_O₀
  exact ⟨φ₀.ker.map O₀.subtype, hker₀_sub_U, hKS⟩

end

end PaperLib.Metric
