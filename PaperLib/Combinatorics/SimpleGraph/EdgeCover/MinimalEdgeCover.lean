module

public import PaperLib.Combinatorics.SimpleGraph.EdgeCover.Basic
public import PaperLib.Combinatorics.SimpleGraph.EdgeCover.Number
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Minimal and Minimum Edge Covers of Simple Graphs

Reusable theory of inclusion-minimal edge covers (`PaperLib.SimpleGraph.IsMinimalEdgeCover`),
minimum edge cover size and counts (`PaperLib.SimpleGraph.minEdgeCoverSize`,
`PaperLib.SimpleGraph.minEdgeCoverCount`), unified with `PaperLib.SimpleGraph.edgeCoverNum`, and
the exact structural and enumerative theory for complete bipartite graphs `K_{m,n}`.

## Main definitions

- `PaperLib.SimpleGraph.IsMinimalEdgeCover`: inclusion-minimal edge covers of a simple graph.
- `PaperLib.SimpleGraph.minimalEdgeCoverFinsets`: finset of all minimal edge covers of a finite
  simple graph.
- `PaperLib.SimpleGraph.minEdgeCoverSize`: minimum edge cover cardinality `ρ(G)`, defined as
  `(PaperLib.SimpleGraph.edgeCoverNum G).toNat` (taking default `0` when no edge cover exists).
- `PaperLib.SimpleGraph.minEdgeCoverFinsets`: finset of all minimum-cardinality edge covers.
- `PaperLib.SimpleGraph.minEdgeCoverCount`: number `μ(G)` of minimum edge covers.

## Main results

- **Star-forest structure**: `PaperLib.SimpleGraph.exists_isMinimalEdgeCover_subset_of_finite`,
  `PaperLib.SimpleGraph.isMinimalEdgeCover_iff_forall_exists_unique_mem`,
  `PaperLib.SimpleGraph.IsMinimalEdgeCover.isAcyclic_fromEdgeSet`,
  `PaperLib.SimpleGraph.IsMinimalEdgeCover.ncard_add_card_connectedComponent_eq`,
  `PaperLib.SimpleGraph.IsMinimalEdgeCover.card_degree_two_le_one_per_component`.
- **Extremal invariants and isomorphism invariance**:
  `PaperLib.SimpleGraph.minEdgeCoverSize_eq_sInf`,
  `PaperLib.SimpleGraph.IsEdgeCover.minEdgeCoverSize_le`,
  `PaperLib.SimpleGraph.exists_mem_edgeCoversOfCard_minEdgeCoverSize`,
  `PaperLib.SimpleGraph.le_minEdgeCoverSize_of_forall`,
  `PaperLib.SimpleGraph.minEdgeCoverSize_eq_zero_of_isolated`,
  `PaperLib.SimpleGraph.minEdgeCoverFinsets_subset_minimalEdgeCoverFinsets`,
  `PaperLib.SimpleGraph.Iso.isMinimalEdgeCover_image_iff`,
  `PaperLib.SimpleGraph.Iso.minEdgeCoverSize_eq`,
  `PaperLib.SimpleGraph.Iso.minEdgeCoverCount_eq`.
- **Complete bipartite graphs `K_{m,n}`**:
  `PaperLib.SimpleGraph.IsMinimalEdgeCover.completeBipartite_component_bounds`,
  `PaperLib.SimpleGraph.isMinimalEdgeCover_completeBipartite_of_one_eq`,
  `PaperLib.SimpleGraph.two_le_completeBipartite_component_of_two_le`,
  `PaperLib.SimpleGraph.exists_isMinimalEdgeCover_completeBipartite_card_add_sub_two`,
  `PaperLib.SimpleGraph.card_surjective_fin`,
  `PaperLib.SimpleGraph.edgeCoverNum_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.minEdgeCoverSize_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.minEdgeCoverCount_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.minimalEdgeCoverFinsets_completeBipartite_card_sum`,
  `PaperLib.SimpleGraph.card_minimalEdgeCoverFinsets_completeBipartite_add_sub_two`,
  `PaperLib.SimpleGraph.minEdgeCoverCount_completeBipartiteGraph_two_three`,
  `PaperLib.SimpleGraph.card_minimalEdgeCoverFinsets_completeBipartiteGraph_three_three`.

## References

* L. Lovász and M. D. Plummer, *Matching Theory*, AMS Chelsea Publishing, 2009,
  `doi:10.1090/chel/367`.
* B. Bollobás, *Modern Graph Theory*, Springer, 1998, `doi:10.1007/978-1-4612-0619-4`.
* A. L. Dulmage and N. S. Mendelsohn, *Coverings of Bipartite Graphs*, Canadian Journal of
  Mathematics 10 (1958), 517–534, `doi:10.4153/cjm-1958-052-0`.
* S. Akbari and M. R. Oboudi, *On the edge cover polynomial of a graph*, European Journal of
  Combinatorics 34 (2013), no. 2, 297–321, `doi:10.1016/j.ejc.2012.05.005`.
* A. Gyárfás and J. Lehel, *Hypergraph families with bounded edge cover or transversal number*,
  Combinatorica 3 (1983), 351–358, `doi:10.1007/bf02579191`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Minimal Edge Covers and Star-Forest Structure -/

section MinimalEdgeCover

variable {V W : Type*}

/-- A set of unordered vertex pairs `F : Set (Sym2 V)` is a **minimal edge cover** of `G` if
`F` is an edge cover of `G` and no proper subset of `F` is an edge cover of `G`. -/
def IsMinimalEdgeCover (G : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  Minimal (IsEdgeCover G) F

/-- Definitional expansion of `PaperLib.SimpleGraph.IsMinimalEdgeCover`. -/
lemma isMinimalEdgeCover_def (G : SimpleGraph V) (F : Set (Sym2 V)) :
    IsMinimalEdgeCover G F = Minimal (IsEdgeCover G) F := by
  unfold IsMinimalEdgeCover; rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsMinimalEdgeCover`: `F` is an edge cover
of `G` containing no proper edge-covering subset. -/
@[grind =]
lemma isMinimalEdgeCover_iff (G : SimpleGraph V) (F : Set (Sym2 V)) :
    IsMinimalEdgeCover G F ↔
      IsEdgeCover G F ∧ ∀ ⦃F' : Set (Sym2 V)⦄, IsEdgeCover G F' → F' ⊆ F → F' = F := by
  rw [isMinimalEdgeCover_def, minimal_subset_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h F' hF' hsub ↦ (h hF' hsub).symm, fun h F' hF' hsub ↦ (h hF' hsub).symm⟩

/-- Every minimal edge cover of `G` is an edge cover of `G`. -/
lemma IsMinimalEdgeCover.isEdgeCover {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : IsMinimalEdgeCover G F) : IsEdgeCover G F :=
  ((isMinimalEdgeCover_iff G F).mp hF).1

/-- Any edge cover contained in a minimal edge cover `F` equals `F`. -/
lemma IsMinimalEdgeCover.eq_of_subset {G : SimpleGraph V} {F F' : Set (Sym2 V)}
    (hF : IsMinimalEdgeCover G F) (hF' : IsEdgeCover G F') (hsub : F' ⊆ F) : F' = F :=
  ((isMinimalEdgeCover_iff G F).mp hF).2 hF' hsub

/-- No proper subset of a minimal edge cover is an edge cover. -/
lemma IsMinimalEdgeCover.not_ssubset {G : SimpleGraph V} {F F' : Set (Sym2 V)}
    (hF : IsMinimalEdgeCover G F) (hF' : IsEdgeCover G F') : ¬ F' ⊂ F :=
  fun hss ↦ hss.ne (hF.eq_of_subset hF' hss.subset)

private lemma isMinimalEdgeCover_image_imp {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {F : Set (Sym2 V)} (hF : IsMinimalEdgeCover G F) :
    IsMinimalEdgeCover H (Sym2.map e '' F) := by
  rw [isMinimalEdgeCover_iff]
  refine ⟨(Iso.isEdgeCover_image_iff e F).mpr hF.isEdgeCover, fun F' hF' hsub ↦ ?_⟩
  let K : Set (Sym2 V) := Sym2.map e.symm '' F'
  have hKF' : Sym2.map e '' K = F' := by
    rw [Set.image_image]
    ext x
    simp [Sym2.map_map, e.apply_symm_apply]
  have hKsub : K ⊆ F := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hsub hx
    simpa [Sym2.map_map, e.symm_apply_apply] using hz
  have hKcov : IsEdgeCover G K := (Iso.isEdgeCover_image_iff e K).mp (hKF'.symm ▸ hF')
  rw [← hKF', hF.eq_of_subset hKcov hKsub]

/-- Graph isomorphisms preserve and reflect minimal edge covers. -/
lemma Iso.isMinimalEdgeCover_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (F : Set (Sym2 V)) :
    IsMinimalEdgeCover H (Sym2.map e '' F) ↔ IsMinimalEdgeCover G F := by
  refine ⟨fun h ↦ ?_, isMinimalEdgeCover_image_imp e⟩
  have heq : Sym2.map e.symm '' (Sym2.map e '' F) = F := by
    rw [Set.image_image]
    ext x
    simp [Sym2.map_map, e.symm_apply_apply]
  simpa [heq] using isMinimalEdgeCover_image_imp e.symm h

/-- On a finite vertex set, every edge cover contains a minimal edge cover. -/
theorem exists_isMinimalEdgeCover_subset_of_finite [Finite V] {G : SimpleGraph V}
    {F : Set (Sym2 V)} (hF : IsEdgeCover G F) :
    ∃ F' ⊆ F, IsMinimalEdgeCover G F' := by
  classical
  let S : Finset (Sym2 V) := F.toFinite.toFinset
  let cands : Finset (Finset (Sym2 V)) :=
    S.powerset.filter fun T ↦ IsEdgeCover G (T : Set (Sym2 V))
  have hSne : cands.Nonempty := ⟨S, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Set.Subset.rfl, by simpa [S] using hF⟩⟩
  obtain ⟨T₀, hT₀, hmin⟩ := cands.exists_min_image Finset.card hSne
  obtain ⟨hT₀sub, hT₀cov⟩ := Finset.mem_filter.mp hT₀
  refine ⟨(T₀ : Set (Sym2 V)), ?_, ?_⟩
  · simpa [S] using Finset.mem_powerset.mp hT₀sub
  · rw [isMinimalEdgeCover_iff]
    refine ⟨hT₀cov, fun F' hF' hF'sub ↦ ?_⟩
    let T' : Finset (Sym2 V) := F'.toFinite.toFinset
    have hT'sub : T' ⊆ T₀ := fun x hx ↦ by
      simpa [T'] using hF'sub (by simpa [T'] using hx)
    have hT'mem : T' ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hT'sub.trans (Finset.mem_powerset.mp hT₀sub)),
        by simpa [T'] using hF'⟩
    have hcard : T' = T₀ := Finset.eq_of_subset_of_card_le hT'sub (hmin T' hT'mem)
    simpa [T'] using congrArg (fun t : Finset (Sym2 V) ↦ (t : Set (Sym2 V))) hcard

/-- An edge cover `F` of `G` is minimal if and only if every edge `e ∈ F` has at least one
endpoint incident to no other edge in `F`. -/
theorem isMinimalEdgeCover_iff_forall_exists_unique_mem (G : SimpleGraph V) (F : Set (Sym2 V)) :
    IsMinimalEdgeCover G F ↔
      IsEdgeCover G F ∧ ∀ e ∈ F, ∃ v ∈ e, ∀ e' ∈ F, e' ≠ e → v ∉ e' := by
  rw [isMinimalEdgeCover_iff]
  refine ⟨fun ⟨hcov, hmin⟩ ↦ ⟨hcov, fun e he ↦ ?_⟩, fun ⟨hcov, huniq⟩ ↦ ⟨hcov, ?_⟩⟩
  · by_contra hno
    push Not at hno
    have hsub : IsEdgeCover G (F \ {e}) := by
      refine ⟨Set.sdiff_subset.trans hcov.1, fun v ↦ ?_⟩
      obtain ⟨e₀, he₀, hv₀⟩ := hcov.2 v
      by_cases heq : e₀ = e
      · subst heq
        obtain ⟨e', he', hne, hve'⟩ := hno v hv₀
        exact ⟨e', ⟨he', hne⟩, hve'⟩
      · exact ⟨e₀, ⟨he₀, heq⟩, hv₀⟩
    have heq : F \ {e} = F := hmin hsub Set.sdiff_subset
    have : e ∈ F \ {e} := heq.symm ▸ he
    exact this.2 rfl
  · intro F' hF' hsub
    refine Set.Subset.antisymm hsub fun e he ↦ ?_
    obtain ⟨v, hve, hvuniq⟩ := huniq e he
    obtain ⟨e', he', hve'⟩ := hF'.2 v
    by_cases heq : e' = e
    · exact heq ▸ he'
    · exact absurd hve' (hvuniq e' (hsub he') heq)

/-- The edge set of `fromEdgeSet F` equals `F` whenever `F` is a minimal edge cover of `G`. -/
theorem IsMinimalEdgeCover.edgeSet_fromEdgeSet {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : IsMinimalEdgeCover G F) : (fromEdgeSet F).edgeSet = F := by
  rw [_root_.SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_sdiff]
  exact ⟨fun h ↦ h.1, fun he ↦
    ⟨he, fun hdiag ↦ G.not_isDiag_of_mem_edgeSet (hF.isEdgeCover.1 he) hdiag⟩⟩

private lemma IsMinimalEdgeCover.not_both_endpoints_branch {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : IsMinimalEdgeCover G F) {u v a b : V} (hadj : (fromEdgeSet F).Adj u v)
    (ha : (fromEdgeSet F).Adj u a) (hav : a ≠ v) (hb : (fromEdgeSet F).Adj v b)
    (hbu : b ≠ u) : False := by
  have he : s(u, v) ∈ F := ((fromEdgeSet_adj F).mp hadj).1
  have hea : s(u, a) ∈ F := ((fromEdgeSet_adj F).mp ha).1
  have heb : s(v, b) ∈ F := ((fromEdgeSet_adj F).mp hb).1
  have hnea : s(u, a) ≠ s(u, v) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hav h2
    · exact hadj.ne h1
  have hneb : s(v, b) ≠ s(u, v) := by
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hadj.ne h1.symm
    · exact hbu h2
  obtain ⟨x, hxe, hxuniq⟩ :=
    ((isMinimalEdgeCover_iff_forall_exists_unique_mem G F).mp hF).2 s(u, v) he
  rw [Sym2.mem_iff] at hxe
  rcases hxe with rfl | rfl
  · exact hxuniq _ hea hnea (by simp)
  · exact hxuniq _ heb hneb (by simp)

/-- The subgraph formed by a minimal edge cover is acyclic (a forest). -/
theorem IsMinimalEdgeCover.isAcyclic_fromEdgeSet {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : IsMinimalEdgeCover G F) : (fromEdgeSet F).IsAcyclic := by
  intro v c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hadj01 : (fromEdgeSet F).Adj v c.snd := c.adj_snd hc.not_nil
  have hget1 : c.getVert 1 = c.snd := by cases c <;> rfl
  have hadj12 : (fromEdgeSet F).Adj c.snd (c.getVert 2) := by
    simpa [hget1] using c.adj_getVert_succ (by omega : 1 < c.length)
  have hadjpen : (fromEdgeSet F).Adj v c.penultimate := (c.adj_penultimate hc.not_nil).symm
  have hne20 : c.getVert 2 ≠ v := by
    have h := hc.getVert_sub_one_ne_getVert_add_one (i := 1) (by omega)
    simpa using h.symm
  exact hF.not_both_endpoints_branch hadj01 hadjpen hc.snd_ne_penultimate.symm hadj12 hne20

/-- For a minimal edge cover `F` on a finite vertex set, the number of edges plus the number of
connected components of `fromEdgeSet F` equals `|V|`. -/
theorem IsMinimalEdgeCover.ncard_add_card_connectedComponent_eq [Finite V]
    {G : SimpleGraph V} {F : Set (Sym2 V)} (hF : IsMinimalEdgeCover G F) :
    F.ncard + Nat.card (fromEdgeSet F).ConnectedComponent = Nat.card V := by
  have h := hF.isAcyclic_fromEdgeSet.ncard_edgeSet_add_card_connectedComponent
  rwa [hF.edgeSet_fromEdgeSet] at h

/-- Every connected component of `fromEdgeSet F` for a minimal edge cover `F` is a star: it has a
center vertex `v₀` such that every other vertex in the component has `v₀` as its sole neighbor. -/
theorem IsMinimalEdgeCover.card_degree_two_le_one_per_component {G : SimpleGraph V}
    {F : Set (Sym2 V)} (hF : IsMinimalEdgeCover G F) (c : (fromEdgeSet F).ConnectedComponent) :
    ∃ v₀ ∈ c.supp, ∀ u ∈ c.supp, u ≠ v₀ → ∀ v ∈ c.supp, (fromEdgeSet F).Adj u v → v = v₀ := by
  obtain ⟨x, hx⟩ := c.nonempty_supp
  obtain ⟨e, heF, hxe⟩ := hF.isEdgeCover.2 x
  have hedge : e ∈ G.edgeSet := hF.isEdgeCover.1 heF
  induction e with | h a b =>
  have hab_ne : a ≠ b := G.ne_of_adj hedge
  have hadj_ab : (fromEdgeSet F).Adj a b := (fromEdgeSet_adj F).mpr ⟨heF, hab_ne⟩
  have ha_supp : a ∈ c.supp := by
    rw [Sym2.mem_iff] at hxe
    rcases hxe with rfl | rfl
    · exact hx
    · exact c.mem_supp_of_adj_mem_supp hx hadj_ab.symm
  have hb_supp : b ∈ c.supp := c.mem_supp_of_adj_mem_supp ha_supp hadj_ab
  obtain ⟨z, hze, hzuniq⟩ :=
    ((isMinimalEdgeCover_iff_forall_exists_unique_mem G F).mp hF).2 s(a, b) heF
  have hleaf : ∃ v₀ ∈ c.supp, ∃ b₀ ∈ c.supp, (fromEdgeSet F).Adj v₀ b₀ ∧
      ∀ w : V, (fromEdgeSet F).Adj b₀ w → w = v₀ := by
    rw [Sym2.mem_iff] at hze
    rcases hze with rfl | rfl
    · refine ⟨b, hb_supp, z, ha_supp, hadj_ab.symm, fun w hzw ↦ ?_⟩
      by_contra hw
      have hne : s(z, w) ≠ s(z, b) := by
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hw h2
        · exact hzw.ne h2.symm
      exact hzuniq _ ((fromEdgeSet_adj F).mp hzw).1 hne (by simp)
    · refine ⟨a, ha_supp, z, hb_supp, hadj_ab, fun w hzw ↦ ?_⟩
      by_contra hw
      have hne : s(z, w) ≠ s(a, z) := by
        intro h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact hzw.ne h2.symm
        · exact hw h2
      exact hzuniq _ ((fromEdgeSet_adj F).mp hzw).1 hne (by simp)
  obtain ⟨v₀, hv₀, b₀, _, hadj_vb, hb₀_leaf⟩ := hleaf
  refine ⟨v₀, hv₀, fun u hu huv v hv huv_adj ↦ ?_⟩
  by_contra hvv₀
  have not_step : ∀ {x₁ x₂ : V},
      (fromEdgeSet F).Adj v₀ x₁ → (fromEdgeSet F).Adj x₁ x₂ → x₂ ≠ v₀ → False := by
    intro x₁ x₂ hx₁ hx₂ hx₂_ne
    have hx₁_ne_b₀ : x₁ ≠ b₀ := by
      rintro rfl
      exact hx₂_ne (hb₀_leaf x₂ hx₂)
    exact hF.not_both_endpoints_branch hx₁ hadj_vb hx₁_ne_b₀.symm hx₂ hx₂_ne
  obtain ⟨p, hp⟩ := (c.reachable_of_mem_supp hv₀ hu).exists_isPath
  cases p with
  | nil => exact huv rfl
  | @cons _ x₁ _ h₁ p₁ =>
    cases p₁ with
    | nil => exact not_step h₁ huv_adj hvv₀
    | @cons _ x₂ _ h₂ p₂ =>
      have hx₂_ne : x₂ ≠ v₀ := fun heq ↦ by
        have hmem : v₀ ∈ (Walk.cons h₂ p₂).support := by
          rw [← heq]
          exact List.mem_cons_of_mem x₁ (Walk.start_mem_support p₂)
        have hnodup : (Walk.cons h₁ (Walk.cons h₂ p₂)).support.Nodup := hp.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.1 hmem
      exact not_step h₁ h₂ hx₂_ne

end MinimalEdgeCover

/-! ### 2. Minimal and Minimum Edge Cover Finsets and Invariants -/

section MinimalAndMinEdgeCovers

variable {V W : Type*}

/-- The finset of all inclusion-minimal edge covers of a finite simple graph `G`. -/
noncomputable def minimalEdgeCoverFinsets [Fintype V] (G : SimpleGraph V) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact (edgeCoverFinsets G).filter fun F ↦ IsMinimalEdgeCover G (F : Set (Sym2 V))

/-- Definitional expansion of `PaperLib.SimpleGraph.minimalEdgeCoverFinsets`. -/
lemma minimalEdgeCoverFinsets_def [Fintype V] (G : SimpleGraph V) :
    minimalEdgeCoverFinsets G =
      @Finset.filter (Finset (Sym2 V))
        (fun F ↦ IsMinimalEdgeCover G (F : Set (Sym2 V)))
        (Classical.decPred _) (edgeCoverFinsets G) := by
  classical unfold minimalEdgeCoverFinsets; rfl

/-- Membership in `minimalEdgeCoverFinsets G` characterizes finite minimal edge covers of `G`. -/
@[simp, grind =]
lemma mem_minimalEdgeCoverFinsets_iff [Fintype V] (G : SimpleGraph V) (F : Finset (Sym2 V)) :
    F ∈ minimalEdgeCoverFinsets G ↔ IsMinimalEdgeCover G (F : Set (Sym2 V)) := by
  classical
  simp only [minimalEdgeCoverFinsets, Finset.mem_filter, mem_edgeCoverFinsets,
    and_iff_right_iff_imp]
  exact IsMinimalEdgeCover.isEdgeCover

/-- Every minimal edge cover finset is an edge cover finset. -/
lemma minimalEdgeCoverFinsets_subset_edgeCoverFinsets [Fintype V] (G : SimpleGraph V) :
    minimalEdgeCoverFinsets G ⊆ edgeCoverFinsets G := by
  intro F hF
  exact (mem_edgeCoverFinsets G F).mpr ((mem_minimalEdgeCoverFinsets_iff G F).mp hF).isEdgeCover

/-- The minimum cardinality of an edge cover of a simple graph `G` (taking the default
value `0` when `G` has no finite edge cover, e.g., when `G` has an isolated vertex), defined as
`(edgeCoverNum G).toNat`. -/
noncomputable def minEdgeCoverSize (G : SimpleGraph V) : ℕ :=
  (edgeCoverNum G).toNat

/-- Definitional expansion of `PaperLib.SimpleGraph.minEdgeCoverSize`. -/
lemma minEdgeCoverSize_def (G : SimpleGraph V) :
    minEdgeCoverSize G = (edgeCoverNum G).toNat := by
  unfold minEdgeCoverSize; rfl

private lemma isIsolateFree_of_exists_isEdgeCover [Finite V] {G : SimpleGraph V}
    (hcov : ∃ F : Set (Sym2 V), IsEdgeCover G F) : G.IsIsolateFree := by
  by_contra hnot
  obtain ⟨F, hF⟩ := hcov
  have hle := hF.edgeCoverNum_le
  rw [edgeCoverNum_eq_top_of_not_isIsolateFree hnot, top_le_iff, Set.encard_eq_top_iff] at hle
  exact hle F.toFinite

/-- Every edge cover of `G` has cardinality at least `minEdgeCoverSize G`. -/
theorem IsEdgeCover.minEdgeCoverSize_le [Finite V] {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : IsEdgeCover G F) : minEdgeCoverSize G ≤ F.ncard := by
  rw [minEdgeCoverSize_def]
  exact ENat.toNat_le_of_le_natCast (by simpa [F.toFinite.cast_ncard_eq] using hF.edgeCoverNum_le)

/-- Whenever `G` admits an edge cover, there exists an edge cover of cardinality
`minEdgeCoverSize G`. -/
theorem exists_mem_edgeCoversOfCard_minEdgeCoverSize [Fintype V] {G : SimpleGraph V}
    (hcov : ∃ F : Set (Sym2 V), IsEdgeCover G F) :
    ∃ F : Finset (Sym2 V), F ∈ edgeCoversOfCard G (minEdgeCoverSize G) := by
  obtain ⟨F, hFcov, hFcard⟩ :=
    IsIsolateFree.exists_finset_isEdgeCover_card_eq (isIsolateFree_of_exists_isEdgeCover hcov)
  refine ⟨F, (mem_edgeCoversOfCard G (minEdgeCoverSize G) F).mpr ⟨hFcov, ?_⟩⟩
  rw [minEdgeCoverSize_def, ← hFcard, ENat.toNat_natCast]

/-- Lower bound criterion for `minEdgeCoverSize G` when `G` admits at least one edge cover. -/
theorem le_minEdgeCoverSize_of_forall [Finite V] {G : SimpleGraph V}
    (hcov : ∃ F : Set (Sym2 V), IsEdgeCover G F) {n : ℕ}
    (hle : ∀ F : Set (Sym2 V), IsEdgeCover G F → n ≤ F.ncard) : n ≤ minEdgeCoverSize G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨F, hF⟩ := exists_mem_edgeCoversOfCard_minEdgeCoverSize hcov
  obtain ⟨hFcov, hFcard⟩ := (mem_edgeCoversOfCard G (minEdgeCoverSize G) F).mp hF
  have := hle (F : Set (Sym2 V)) hFcov
  rwa [Set.ncard_coe_finset, hFcard] at this

/-- If `G` has an isolated vertex, then `minEdgeCoverSize G = 0`. -/
lemma minEdgeCoverSize_eq_zero_of_isolated (G : SimpleGraph V)
    (hiso : ∃ v : V, ∀ w : V, ¬ G.Adj v w) : minEdgeCoverSize G = 0 := by
  have hnot : ¬ G.IsIsolateFree := fun h ↦
    let ⟨v, hv⟩ := hiso
    let ⟨w, hw⟩ := (G.isIsolateFree_iff.mp h) v
    hv w hw
  rw [minEdgeCoverSize_def, edgeCoverNum_eq_top_of_not_isIsolateFree hnot, ENat.toNat_top]

/-- Characterization of `minEdgeCoverSize G` as the infimum of cardinalities `k` admitting an edge
cover of `G`. -/
theorem minEdgeCoverSize_eq_sInf [Fintype V] (G : SimpleGraph V) :
    minEdgeCoverSize G = sInf {k : ℕ | 0 < edgeCoverCount G k} := by
  by_cases hcov : ∃ F : Set (Sym2 V), IsEdgeCover G F
  · have hmem : minEdgeCoverSize G ∈ {k : ℕ | 0 < edgeCoverCount G k} := by
      obtain ⟨F, hF⟩ := exists_mem_edgeCoversOfCard_minEdgeCoverSize hcov
      change 0 < edgeCoverCount G (minEdgeCoverSize G)
      rw [edgeCoverCount_def]
      exact Finset.card_pos.mpr ⟨F, hF⟩
    refine le_antisymm ?_ (Nat.sInf_le hmem)
    have hinf : sInf {k : ℕ | 0 < edgeCoverCount G k} ∈ {k : ℕ | 0 < edgeCoverCount G k} :=
      Nat.sInf_mem ⟨minEdgeCoverSize G, hmem⟩
    change 0 < edgeCoverCount G (sInf {k : ℕ | 0 < edgeCoverCount G k}) at hinf
    rw [edgeCoverCount_def] at hinf
    obtain ⟨F, hF⟩ := Finset.card_pos.mp hinf
    obtain ⟨hFcov, hFcard⟩ := (mem_edgeCoversOfCard G _ F).mp hF
    simpa [Set.ncard_coe_finset, hFcard] using hFcov.minEdgeCoverSize_le
  · have hnot : ¬ G.IsIsolateFree := fun hiso ↦
      hcov ⟨G.edgeSet, (isEdgeCover_edgeSet_iff G).mpr (G.isIsolateFree_iff.mp hiso)⟩
    have hempty : {k : ℕ | 0 < edgeCoverCount G k} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
        Nat.le_zero, edgeCoverCount_def, Finset.card_eq_zero,
        Finset.eq_empty_iff_forall_notMem]
      intro F hF
      exact hcov ⟨(F : Set (Sym2 V)), ((mem_edgeCoversOfCard G k F).mp hF).1⟩
    rw [minEdgeCoverSize_def, edgeCoverNum_eq_top_of_not_isIsolateFree hnot, ENat.toNat_top,
      hempty, Nat.sInf_empty]

/-- The finset of all minimum edge covers (edge covers of cardinality `minEdgeCoverSize G`). -/
noncomputable def minEdgeCoverFinsets [Fintype V] (G : SimpleGraph V) :
    Finset (Finset (Sym2 V)) :=
  edgeCoversOfCard G (minEdgeCoverSize G)

/-- Definitional expansion of `PaperLib.SimpleGraph.minEdgeCoverFinsets`. -/
lemma minEdgeCoverFinsets_def [Fintype V] (G : SimpleGraph V) :
    minEdgeCoverFinsets G = edgeCoversOfCard G (minEdgeCoverSize G) := by
  unfold minEdgeCoverFinsets; rfl

/-- Membership in `minEdgeCoverFinsets G` characterizes edge covers of minimum cardinality. -/
@[simp, grind =]
lemma mem_minEdgeCoverFinsets_iff [Fintype V] (G : SimpleGraph V) (F : Finset (Sym2 V)) :
    F ∈ minEdgeCoverFinsets G ↔
      IsEdgeCover G (F : Set (Sym2 V)) ∧ F.card = minEdgeCoverSize G := by
  rw [minEdgeCoverFinsets_def, mem_edgeCoversOfCard]

/-- Every minimum edge cover is inclusion-minimal. -/
theorem minEdgeCoverFinsets_subset_minimalEdgeCoverFinsets [Fintype V] (G : SimpleGraph V) :
    minEdgeCoverFinsets G ⊆ minimalEdgeCoverFinsets G := by
  classical
  intro F hF
  obtain ⟨hcov, hcard⟩ := (mem_minEdgeCoverFinsets_iff G F).mp hF
  rw [mem_minimalEdgeCoverFinsets_iff, isMinimalEdgeCover_iff]
  refine ⟨hcov, fun F' hF' hsub ↦ ?_⟩
  let T : Finset (Sym2 V) := F'.toFinite.toFinset
  have hTcoe : (T : Set (Sym2 V)) = F' := by ext x; simp [T]
  have hTF : T ⊆ F := fun x hx ↦ by
    simpa [T] using hsub (by simpa [T] using hx)
  have hle : minEdgeCoverSize G ≤ F'.ncard := hF'.minEdgeCoverSize_le
  rw [← hTcoe, Set.ncard_coe_finset, ← hcard] at hle
  have hTeq : T = F := Finset.eq_of_subset_of_card_le hTF hle
  rw [← hTcoe, hTeq]

/-- Filtering minimal edge covers by minimum cardinality recovers `minEdgeCoverFinsets G`. -/
lemma minimalEdgeCoverFinsets_filter_card_minEdgeCoverSize [Fintype V] (G : SimpleGraph V) :
    ((minimalEdgeCoverFinsets G).filter fun F ↦ F.card = minEdgeCoverSize G) =
      minEdgeCoverFinsets G := by
  ext F
  simp only [Finset.mem_filter, mem_minimalEdgeCoverFinsets_iff, mem_minEdgeCoverFinsets_iff]
  refine ⟨fun ⟨hmin, hcard⟩ ↦ ⟨hmin.isEdgeCover, hcard⟩, fun ⟨hcov, hcard⟩ ↦ ⟨?_, hcard⟩⟩
  have hmem : F ∈ minEdgeCoverFinsets G := (mem_minEdgeCoverFinsets_iff G F).mpr ⟨hcov, hcard⟩
  exact (mem_minimalEdgeCoverFinsets_iff G F).mp
    (minEdgeCoverFinsets_subset_minimalEdgeCoverFinsets G hmem)

/-- The number of minimum edge covers of a finite simple graph `G`. -/
noncomputable def minEdgeCoverCount [Fintype V] (G : SimpleGraph V) : ℕ :=
  (minEdgeCoverFinsets G).card

/-- Definitional expansion of `PaperLib.SimpleGraph.minEdgeCoverCount`. -/
lemma minEdgeCoverCount_def [Fintype V] (G : SimpleGraph V) :
    minEdgeCoverCount G = (minEdgeCoverFinsets G).card := by
  unfold minEdgeCoverCount; rfl

/-- `minEdgeCoverCount G` equals `edgeCoverCount G (minEdgeCoverSize G)`. -/
lemma minEdgeCoverCount_eq_edgeCoverCount [Fintype V] (G : SimpleGraph V) :
    minEdgeCoverCount G = edgeCoverCount G (minEdgeCoverSize G) := by
  rw [minEdgeCoverCount_def, minEdgeCoverFinsets_def, edgeCoverCount_def]

/-- Graph isomorphism preserves `minEdgeCoverSize`. -/
lemma Iso.minEdgeCoverSize_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : minEdgeCoverSize G = minEdgeCoverSize H := by
  rw [minEdgeCoverSize_def, minEdgeCoverSize_def, Iso.edgeCoverNum_eq e]

/-- Graph isomorphism preserves `minEdgeCoverCount`. -/
lemma Iso.minEdgeCoverCount_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : minEdgeCoverCount G = minEdgeCoverCount H := by
  rw [minEdgeCoverCount_eq_edgeCoverCount, minEdgeCoverCount_eq_edgeCoverCount,
    Iso.minEdgeCoverSize_eq e, Iso.edgeCoverCount_eq e]

end MinimalAndMinEdgeCovers

/-! ### 3. Complete Bipartite Minimal and Minimum Edge Cover Theory -/

section CompleteBipartiteMinimal

private lemma mem_edgeSet_completeBipartiteGraph_iff {α β : Type*}
    (e : Sym2 (α ⊕ β)) :
    e ∈ (completeBipartiteGraph α β).edgeSet ↔
      ∃ (a : α) (b : β), e = s(Sum.inl a, Sum.inr b) := by
  induction e with | h u v =>
  cases u with
  | inl a =>
    cases v with
    | inl _ => simp
    | inr b =>
      refine ⟨fun _ ↦ ⟨a, b, rfl⟩, fun _ ↦ by simp⟩
  | inr b =>
    cases v with
    | inl a =>
      refine ⟨fun _ ↦ ⟨a, b, Sym2.eq_swap⟩, fun _ ↦ by simp⟩
    | inr _ => simp

private lemma component_meets_both_parts {m n : ℕ}
    {F : Set (Sym2 (Fin m ⊕ Fin n))}
    (hF : IsEdgeCover (completeBipartiteGraph (Fin m) (Fin n)) F)
    (c : (fromEdgeSet F).ConnectedComponent) :
    (∃ a : Fin m, Sum.inl a ∈ c.supp) ∧ ∃ b : Fin n, Sum.inr b ∈ c.supp := by
  obtain ⟨v, hv⟩ := c.nonempty_supp
  obtain ⟨e, heF, hve⟩ := hF.2 v
  obtain ⟨a, b, rfl⟩ := (mem_edgeSet_completeBipartiteGraph_iff e).mp (hF.1 heF)
  have hadj : (fromEdgeSet F).Adj (Sum.inl a) (Sum.inr b) :=
    (fromEdgeSet_adj F).mpr ⟨heF, by simp⟩
  rw [Sym2.mem_iff] at hve
  rcases hve with rfl | rfl
  · exact ⟨⟨a, hv⟩, ⟨b, c.mem_supp_of_adj_mem_supp hv hadj⟩⟩
  · exact ⟨⟨a, c.mem_supp_of_adj_mem_supp hv hadj.symm⟩, ⟨b, hv⟩⟩

/-- Component and cardinality bounds for minimal edge covers of a complete bipartite graph
`K_{m,n}` with `0 < m` and `0 < n`. -/
theorem IsMinimalEdgeCover.completeBipartite_component_bounds {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {F : Set (Sym2 (Fin m ⊕ Fin n))}
    (hF : IsMinimalEdgeCover (completeBipartiteGraph (Fin m) (Fin n)) F) :
    let κ := Nat.card (fromEdgeSet F).ConnectedComponent
    1 ≤ κ ∧ κ ≤ min m n ∧ F.ncard = m + n - κ ∧ max m n ≤ F.ncard ∧ F.ncard ≤ m + n - 1 := by
  intro κ
  have : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl ⟨0, hm⟩⟩
  have h1 : 1 ≤ κ := Nat.card_pos
  have hle_m : κ ≤ m := by
    have hinj : Function.Injective fun c : (fromEdgeSet F).ConnectedComponent ↦
        (component_meets_both_parts hF.isEdgeCover c).1.choose := by
      intro c₁ c₂ heq
      dsimp only at heq
      have h₁ := (component_meets_both_parts hF.isEdgeCover c₁).1.choose_spec
      have h₂ := (component_meets_both_parts hF.isEdgeCover c₂).1.choose_spec
      exact ConnectedComponent.eq_of_common_vertex h₁ (by rw [heq]; exact h₂)
    simpa [κ] using Nat.card_le_card_of_injective _ hinj
  have hle_n : κ ≤ n := by
    have hinj : Function.Injective fun c : (fromEdgeSet F).ConnectedComponent ↦
        (component_meets_both_parts hF.isEdgeCover c).2.choose := by
      intro c₁ c₂ heq
      dsimp only at heq
      have h₁ := (component_meets_both_parts hF.isEdgeCover c₁).2.choose_spec
      have h₂ := (component_meets_both_parts hF.isEdgeCover c₂).2.choose_spec
      exact ConnectedComponent.eq_of_common_vertex h₁ (by rw [heq]; exact h₂)
    simpa [κ] using Nat.card_le_card_of_injective _ hinj
  have hsum := hF.ncard_add_card_connectedComponent_eq
  rw [Nat.card_eq_fintype_card (α := Fin m ⊕ Fin n), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at hsum
  have hmin : κ ≤ min m n := le_min hle_m hle_n
  have hcard : F.ncard = m + n - κ := by omega
  have hmax : max m n ≤ F.ncard := by omega
  have hup : F.ncard ≤ m + n - 1 := by omega
  exact ⟨h1, hmin, hcard, hmax, hup⟩

/-- When `m = 1` or `n = 1` (with `0 < m, 0 < n`), the full edge set is the unique minimal edge
cover of `K_{m,n}`. -/
theorem isMinimalEdgeCover_completeBipartite_of_one_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hone : m = 1 ∨ n = 1) (F : Set (Sym2 (Fin m ⊕ Fin n))) :
    IsMinimalEdgeCover (completeBipartiteGraph (Fin m) (Fin n)) F ↔
      F = (completeBipartiteGraph (Fin m) (Fin n)).edgeSet := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  have hfull : IsEdgeCover G G.edgeSet := by
    refine (isEdgeCover_edgeSet_iff G).mpr fun v ↦ ?_
    cases v with
    | inl a => exact ⟨Sum.inr ⟨0, hn⟩, by simp [G]⟩
    | inr b => exact ⟨Sum.inl ⟨0, hm⟩, by simp [G]⟩
  have huniq : ∀ ⦃F' : Set (Sym2 (Fin m ⊕ Fin n))⦄, IsEdgeCover G F' → G.edgeSet ⊆ F' := by
    intro F' hF' e he
    obtain ⟨a, b, rfl⟩ := (mem_edgeSet_completeBipartiteGraph_iff e).mp he
    rcases hone with rfl | rfl
    · obtain ⟨e', he', hb⟩ := hF'.2 (Sum.inr b)
      obtain ⟨a', b', rfl⟩ := (mem_edgeSet_completeBipartiteGraph_iff e').mp (hF'.1 he')
      simp only [Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or] at hb
      have ha' : a' = a := Subsingleton.elim a' a
      simpa [hb, ha'] using he'
    · obtain ⟨e', he', ha⟩ := hF'.2 (Sum.inl a)
      obtain ⟨a', b', rfl⟩ := (mem_edgeSet_completeBipartiteGraph_iff e').mp (hF'.1 he')
      simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at ha
      have hb' : b' = b := Subsingleton.elim b' b
      simpa [ha, hb'] using he'
  rw [isMinimalEdgeCover_def]
  exact minimal_iff_eq hfull fun F' hF' ↦ huniq hF'

/-- For `m ≥ 2` and `n ≥ 2`, any minimal edge cover of `K_{m,n}` has at least `2` connected
components and at most `m + n - 2` edges. -/
theorem two_le_completeBipartite_component_of_two_le {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {F : Set (Sym2 (Fin m ⊕ Fin n))}
    (hF : IsMinimalEdgeCover (completeBipartiteGraph (Fin m) (Fin n)) F) :
    2 ≤ Nat.card (fromEdgeSet F).ConnectedComponent ∧ F.ncard ≤ m + n - 2 := by
  have hb := hF.completeBipartite_component_bounds (by omega) (by omega)
  dsimp only at hb
  have hne1 : Nat.card (fromEdgeSet F).ConnectedComponent ≠ 1 := by
    intro h1
    have hsub : Subsingleton (fromEdgeSet F).ConnectedComponent :=
      Finite.card_le_one_iff_subsingleton.mp (by rw [h1])
    let c₀ : (fromEdgeSet F).ConnectedComponent :=
      (fromEdgeSet F).connectedComponentMk (Sum.inl ⟨0, by omega⟩)
    obtain ⟨v₀, _, hv₀⟩ := hF.card_degree_two_le_one_per_component c₀
    have hsupp : ∀ v : Fin m ⊕ Fin n, v ∈ c₀.supp := fun v ↦
      (ConnectedComponent.mem_supp_iff c₀ v).mpr (Subsingleton.elim _ _)
    cases v₀ with
    | inl a₀ =>
      let a₁ : Fin m := ⟨if a₀.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
      have ha₁_ne : Sum.inl a₁ ≠ (Sum.inl a₀ : Fin m ⊕ Fin n) := by
        intro h
        have hval := congrArg Fin.val (Sum.inl.inj h)
        dsimp [a₁] at hval
        split_ifs at hval <;> omega
      obtain ⟨e, heF, ha₁e⟩ := hF.isEdgeCover.2 (Sum.inl a₁)
      obtain ⟨a', b', rfl⟩ := (mem_edgeSet_completeBipartiteGraph_iff e).mp (hF.isEdgeCover.1 heF)
      simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at ha₁e
      have heF' : s(Sum.inl a₁, Sum.inr b') ∈ F := by rw [ha₁e]; exact heF
      have hadj : (fromEdgeSet F).Adj (Sum.inl a₁) (Sum.inr b') :=
        (fromEdgeSet_adj F).mpr ⟨heF', by simp⟩
      exact absurd (hv₀ (Sum.inl a₁) (hsupp _) ha₁_ne (Sum.inr b') (hsupp _) hadj) (by simp)
    | inr b₀ =>
      let b₁ : Fin n := ⟨if b₀.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
      have hb₁_ne : Sum.inr b₁ ≠ (Sum.inr b₀ : Fin m ⊕ Fin n) := by
        intro h
        have hval := congrArg Fin.val (Sum.inr.inj h)
        dsimp [b₁] at hval
        split_ifs at hval <;> omega
      obtain ⟨e, heF, hb₁e⟩ := hF.isEdgeCover.2 (Sum.inr b₁)
      obtain ⟨a', b', rfl⟩ := (mem_edgeSet_completeBipartiteGraph_iff e).mp (hF.isEdgeCover.1 heF)
      simp only [Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or] at hb₁e
      have heF' : s(Sum.inl a', Sum.inr b₁) ∈ F := by rw [hb₁e]; exact heF
      have hadj : (fromEdgeSet F).Adj (Sum.inr b₁) (Sum.inl a') :=
        (fromEdgeSet_adj F).mpr ⟨by simpa [Sym2.eq_swap] using heF', by simp⟩
      exact absurd (hv₀ (Sum.inr b₁) (hsupp _) hb₁_ne (Sum.inl a') (hsupp _) hadj) (by simp)
  omega

private def twoStarFinset {m n : ℕ} (a : Fin m) (b : Fin n) :
    Finset (Sym2 (Fin m ⊕ Fin n)) :=
  ((Finset.univ.erase b).image fun b' ↦ s(Sum.inl a, Sum.inr b')) ∪
    ((Finset.univ.erase a).image fun a' ↦ s(Sum.inl a', Sum.inr b))

private lemma mem_twoStarFinset_iff {m n : ℕ} (a : Fin m) (b : Fin n)
    (e : Sym2 (Fin m ⊕ Fin n)) :
    e ∈ twoStarFinset a b ↔
      (∃ b' : Fin n, b' ≠ b ∧ e = s(Sum.inl a, Sum.inr b')) ∨
      (∃ a' : Fin m, a' ≠ a ∧ e = s(Sum.inl a', Sum.inr b)) := by
  simp [twoStarFinset, Finset.mem_union, Finset.mem_image, Finset.mem_erase, and_comm, eq_comm]

private lemma twoStarFinset_mem_cases {m n : ℕ} {a i : Fin m} {b j : Fin n}
    (h : s(Sum.inl i, Sum.inr j) ∈ twoStarFinset a b) : i = a ∨ j = b := by
  rw [mem_twoStarFinset_iff] at h
  rcases h with ⟨b', _, heq⟩ | ⟨a', _, heq⟩ <;> rw [Sym2.eq_iff] at heq
  · rcases heq with ⟨hL, _⟩ | ⟨hL, _⟩
    · exact Or.inl (Sum.inl.inj hL)
    · cases hL
  · rcases heq with ⟨_, hR⟩ | ⟨hL, _⟩
    · exact Or.inr (Sum.inr.inj hR)
    · cases hL

private lemma card_twoStarFinset {m n : ℕ} (a : Fin m) (b : Fin n) :
    (twoStarFinset a b).card = m + n - 2 := by
  have hdisj : Disjoint
      ((Finset.univ.erase b).image fun b' ↦ s(Sum.inl a, Sum.inr b'))
      ((Finset.univ.erase a).image fun a' ↦ s(Sum.inl a', Sum.inr b)) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_image] at he₁ he₂
    obtain ⟨b', _, rfl⟩ := he₁
    obtain ⟨a', ha', heq⟩ := he₂
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (Finset.mem_erase.mp ha').1 (Sum.inl.inj h1)
    · cases h1
  have hinj1 : Function.Injective fun b' : Fin n ↦ s(Sum.inl a, Sum.inr b') := by
    intro b₁ b₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Sum.inr.inj h2
    · cases h1
  have hinj2 : Function.Injective fun a' : Fin m ↦ s(Sum.inl a', Sum.inr b) := by
    intro a₁ a₂ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Sum.inl.inj h1
    · cases h1
  rw [twoStarFinset, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
    Finset.card_erase_of_mem (Finset.mem_univ b),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]
  have hm1 : 1 ≤ m := a.pos
  have hn1 : 1 ≤ n := b.pos
  omega

private lemma isMinimalEdgeCover_twoStarFinset {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (a : Fin m) (b : Fin n) :
    IsMinimalEdgeCover (completeBipartiteGraph (Fin m) (Fin n))
      ((twoStarFinset a b : Finset (Sym2 (Fin m ⊕ Fin n))) : Set (Sym2 (Fin m ⊕ Fin n))) := by
  rw [isMinimalEdgeCover_iff_forall_exists_unique_mem]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro e he
    rw [Finset.mem_coe, mem_twoStarFinset_iff] at he
    rcases he with ⟨b', _, rfl⟩ | ⟨a', _, rfl⟩ <;> simp
  · intro v
    cases v with
    | inl i =>
      by_cases hi : i = a
      · have hb'_ne : (⟨if b.1 = 0 then 1 else 0, by split_ifs <;> omega⟩ : Fin n) ≠ b := by
          intro h
          have hv := congrArg Fin.val h
          dsimp at hv
          split_ifs at hv <;> omega
        refine ⟨s(Sum.inl a, Sum.inr ⟨if b.1 = 0 then 1 else 0, by split_ifs <;> omega⟩),
          Finset.mem_coe.mpr ((mem_twoStarFinset_iff a b _).mpr (Or.inl ⟨_, hb'_ne, rfl⟩)), ?_⟩
        simp [hi]
      · exact ⟨s(Sum.inl i, Sum.inr b),
          Finset.mem_coe.mpr ((mem_twoStarFinset_iff a b _).mpr (Or.inr ⟨i, hi, rfl⟩)), by simp⟩
    | inr j =>
      by_cases hj : j = b
      · have ha'_ne : (⟨if a.1 = 0 then 1 else 0, by split_ifs <;> omega⟩ : Fin m) ≠ a := by
          intro h
          have hv := congrArg Fin.val h
          dsimp at hv
          split_ifs at hv <;> omega
        refine ⟨s(Sum.inl ⟨if a.1 = 0 then 1 else 0, by split_ifs <;> omega⟩, Sum.inr b),
          Finset.mem_coe.mpr ((mem_twoStarFinset_iff a b _).mpr (Or.inr ⟨_, ha'_ne, rfl⟩)), ?_⟩
        simp [hj]
      · exact ⟨s(Sum.inl a, Sum.inr j),
          Finset.mem_coe.mpr ((mem_twoStarFinset_iff a b _).mpr (Or.inl ⟨j, hj, rfl⟩)), by simp⟩
  · intro e he
    rw [Finset.mem_coe, mem_twoStarFinset_iff] at he
    rcases he with ⟨b', hb', rfl⟩ | ⟨a', ha', rfl⟩
    · refine ⟨Sum.inr b', by simp, fun e' he' hne hmem ↦ ?_⟩
      rw [Finset.mem_coe, mem_twoStarFinset_iff] at he'
      rcases he' with ⟨b'', _, rfl⟩ | ⟨a'', _, rfl⟩
      · simp only [Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or] at hmem
        exact hne (by rw [hmem])
      · simp only [Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or] at hmem
        exact hb' hmem
    · refine ⟨Sum.inl a', by simp, fun e' he' hne hmem ↦ ?_⟩
      rw [Finset.mem_coe, mem_twoStarFinset_iff] at he'
      rcases he' with ⟨b'', _, rfl⟩ | ⟨a'', _, rfl⟩
      · simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hmem
        exact ha' hmem
      · simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hmem
        exact hne (by rw [hmem])

/-- Sharpness witness for `two_le_completeBipartite_component_of_two_le`: when `m ≥ 2` and `n ≥ 2`,
`K_{m,n}` admits a minimal edge cover of size `m + n - 2`. -/
theorem exists_isMinimalEdgeCover_completeBipartite_card_add_sub_two {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ F : Set (Sym2 (Fin m ⊕ Fin n)),
      IsMinimalEdgeCover (completeBipartiteGraph (Fin m) (Fin n)) F ∧ F.ncard = m + n - 2 := by
  let a₀ : Fin m := ⟨0, by omega⟩
  let b₀ : Fin n := ⟨0, by omega⟩
  refine ⟨(twoStarFinset a₀ b₀ : Finset _), isMinimalEdgeCover_twoStarFinset hm hn a₀ b₀, ?_⟩
  rw [Set.ncard_coe_finset, card_twoStarFinset]

/-- The number of surjective functions `Fin q → Fin p` equals `p! * S(q, p)`. -/
theorem card_surjective_fin (q p : ℕ) :
    (Finset.univ.filter fun f : Fin q → Fin p ↦ Function.Surjective f).card =
      p.factorial * Nat.stirlingSecond q p := by
  classical
  induction q generalizing p with
  | zero =>
    cases p with
    | zero =>
      have heq : (Finset.univ.filter fun f : Fin 0 → Fin 0 ↦ Function.Surjective f) =
          Finset.univ := by
        ext f
        simp [Function.Surjective]
      rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      simp
    | succ p =>
      have hempty : (Finset.univ.filter fun f : Fin 0 → Fin (p + 1) ↦
          Function.Surjective f) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro f hf
        obtain ⟨x, _⟩ := (Finset.mem_filter.mp hf).2 0
        exact Fin.elim0 x
      rw [hempty, Finset.card_empty, Nat.stirlingSecond_zero_succ, mul_zero]
  | succ q ih =>
    cases p with
    | zero =>
      have hempty : (Finset.univ.filter fun f : Fin (q + 1) → Fin 0 ↦
          Function.Surjective f) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro f _
        exact Fin.elim0 (f 0)
      rw [hempty, Finset.card_empty, Nat.stirlingSecond_succ_zero, mul_zero]
    | succ p =>
      let S := Finset.univ.filter fun f : Fin (q + 1) → Fin (p + 1) ↦ Function.Surjective f
      let A := S.filter fun f ↦ ∃ i : Fin q, f i.castSucc = f (Fin.last q)
      let B := S.filter fun f ↦ ¬ ∃ i : Fin q, f i.castSucc = f (Fin.last q)
      have hpart : S = A ∪ B := by
        ext f
        simp only [A, B, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases h : ∃ i : Fin q, f i.castSucc = f (Fin.last q) <;> tauto
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun f hA hB ↦
        (Finset.mem_filter.mp hB).2 (Finset.mem_filter.mp hA).2
      have hA : A.card = (p + 1) *
          (Finset.univ.filter fun g : Fin q → Fin (p + 1) ↦ Function.Surjective g).card := by
        let e : (Fin q → Fin (p + 1)) × Fin (p + 1) ≃ (Fin (q + 1) → Fin (p + 1)) :=
          { toFun := fun x ↦ Fin.snoc x.1 x.2
            invFun := fun f ↦ (fun i ↦ f i.castSucc, f (Fin.last q))
            left_inv := fun ⟨g, y⟩ ↦ by
              ext i <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
            right_inv := fun f ↦ by
              ext i
              refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simp [Fin.snoc_last]
              · simp [Fin.snoc_castSucc] }
        let T := (Finset.univ.filter fun g : Fin q → Fin (p + 1) ↦ Function.Surjective g) ×ˢ
          (Finset.univ : Finset (Fin (p + 1)))
        have hAT : A = T.map e.toEmbedding := by
          ext f
          simp only [A, S, T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_product, Equiv.coe_toEmbedding]
          refine ⟨fun ⟨hsurj, i₀, hi₀⟩ ↦ ?_, fun ⟨⟨g, y⟩, ⟨hg, _⟩, hfg⟩ ↦ ?_⟩
          · refine ⟨(fun i ↦ f i.castSucc, f (Fin.last q)), ⟨fun y ↦ ?_, trivial⟩,
              e.apply_symm_apply f⟩
            obtain ⟨x, hx⟩ := hsurj y
            rcases Fin.eq_castSucc_or_eq_last x with ⟨j, rfl⟩ | rfl
            · exact ⟨j, hx⟩
            · exact ⟨i₀, hi₀.trans hx⟩
          · rw [← hfg]
            refine ⟨fun y ↦ ?_, ?_⟩
            · obtain ⟨i, hi⟩ := hg y
              exact ⟨i.castSucc, by simpa [e] using hi⟩
            · obtain ⟨i, hi⟩ := hg (e (g, y) (Fin.last q))
              exact ⟨i, by simpa [e] using hi⟩
        rw [hAT, Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          mul_comm]
      have hB : B.card = (p + 1) *
          (Finset.univ.filter fun g : Fin q → Fin p ↦ Function.Surjective g).card := by
        let F_y (y : Fin (p + 1)) : Finset (Fin (q + 1) → Fin (p + 1)) :=
          (Finset.univ.filter fun g : Fin q → Fin p ↦ Function.Surjective g).image
            fun g ↦ Fin.snoc (y.succAbove ∘ g) y
        have hBU : B = Finset.univ.biUnion F_y := by
          ext f
          simp only [B, S, F_y, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_image, not_exists]
          refine ⟨fun ⟨hsurj, hne⟩ ↦ ?_, ?_⟩
          · let y : Fin (p + 1) := f (Fin.last q)
            have hex : ∀ i : Fin q, ∃ k : Fin p, y.succAbove k = f i.castSucc :=
              fun i ↦ Fin.exists_succAbove_eq (hne i)
            choose g hg using hex
            refine ⟨y, g, fun k ↦ ?_, ?_⟩
            · obtain ⟨x, hx⟩ := hsurj (y.succAbove k)
              rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
              · exact ⟨i, y.succAbove_right_inj.mp ((hg i).trans hx)⟩
              · exact absurd hx.symm (Fin.succAbove_ne y k)
            · ext i
              refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simp [Fin.snoc_last, y]
              · simp [Fin.snoc_castSucc, hg j]
          · rintro ⟨y, g, hgsurj, rfl⟩
            refine ⟨fun z ↦ ?_, fun i ↦ ?_⟩
            · by_cases hzy : z = y
              · subst hzy
                exact ⟨Fin.last q, Fin.snoc_last _ _⟩
              · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hzy
                obtain ⟨i, hi⟩ := hgsurj k
                exact ⟨i.castSucc, by simp [Fin.snoc_castSucc, hi, hk]⟩
            · simp only [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply]
              exact Fin.succAbove_ne y (g i)
        have hBdisj : ((Finset.univ : Finset (Fin (p + 1))) : Set (Fin (p + 1))).PairwiseDisjoint
            F_y := by
          intro y₁ _ y₂ _ hy
          rw [Function.onFun, Finset.disjoint_left]
          intro f hf₁ hf₂
          simp only [F_y, Finset.mem_image] at hf₁ hf₂
          obtain ⟨g₁, _, rfl⟩ := hf₁
          obtain ⟨g₂, _, heq⟩ := hf₂
          have := congrFun heq (Fin.last q)
          simp only [Fin.snoc_last] at this
          exact hy this.symm
        have hF_y : ∀ y : Fin (p + 1), (F_y y).card =
            (Finset.univ.filter fun g : Fin q → Fin p ↦ Function.Surjective g).card := by
          intro y
          refine Finset.card_image_of_injective _ fun g₁ g₂ heq ↦ ?_
          funext i
          have h := congrFun heq i.castSucc
          simp only [Fin.snoc_castSucc, Function.comp_apply] at h
          exact y.succAbove_right_inj.mp h
        rw [hBU, Finset.card_biUnion hBdisj]
        simp_rw [hF_y, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [show (Finset.univ.filter fun f : Fin (q + 1) → Fin (p + 1) ↦ Function.Surjective f) = S
        from rfl, hpart, Finset.card_union_of_disjoint hdisj, hA, hB, ih (p + 1), ih p,
        Nat.factorial_succ, Nat.stirlingSecond_succ_succ]
      simp only [Nat.mul_add, Nat.mul_assoc]
      ac_rfl

private lemma max_le_ncard_of_isEdgeCover_completeBipartite {m n : ℕ}
    {F : Set (Sym2 (Fin m ⊕ Fin n))}
    (hF : IsEdgeCover (completeBipartiteGraph (Fin m) (Fin n)) F) :
    max m n ≤ F.ncard := by
  have : Finite (Sym2 (Fin m ⊕ Fin n)) := inferInstance
  have hm_le : m ≤ F.ncard := by
    have hex : ∀ a : Fin m, ∃ e ∈ F, Sum.inl a ∈ e := fun a ↦ hF.2 (Sum.inl a)
    choose f hf_mem hf_inc using hex
    have hinj : Function.Injective f := by
      intro a₁ a₂ heq
      obtain ⟨a', b', hfa⟩ := (mem_edgeSet_completeBipartiteGraph_iff (f a₁)).mp (hF.1 (hf_mem a₁))
      have h1 : Sum.inl a₁ ∈ s(Sum.inl a', Sum.inr b') := hfa ▸ hf_inc a₁
      have h2 : Sum.inl a₂ ∈ s(Sum.inl a', Sum.inr b') := (hfa ▸ heq) ▸ hf_inc a₂
      simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at h1 h2
      exact h1.trans h2.symm
    have hcard : Fintype.card (Fin m) ≤ F.ncard := by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ (α := Fin m)]
      exact Set.ncard_le_ncard_of_injOn f (fun a _ ↦ hf_mem a) (fun a _ b _ h ↦ hinj h)
        F.toFinite
    simpa using hcard
  have hn_le : n ≤ F.ncard := by
    have hex : ∀ b : Fin n, ∃ e ∈ F, Sum.inr b ∈ e := fun b ↦ hF.2 (Sum.inr b)
    choose g hg_mem hg_inc using hex
    have hinj : Function.Injective g := by
      intro b₁ b₂ heq
      obtain ⟨a', b', hgb⟩ := (mem_edgeSet_completeBipartiteGraph_iff (g b₁)).mp (hF.1 (hg_mem b₁))
      have h1 : Sum.inr b₁ ∈ s(Sum.inl a', Sum.inr b') := hgb ▸ hg_inc b₁
      have h2 : Sum.inr b₂ ∈ s(Sum.inl a', Sum.inr b') := (hgb ▸ heq) ▸ hg_inc b₂
      simp only [Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or] at h1 h2
      exact h1.trans h2.symm
    have hcard : Fintype.card (Fin n) ≤ F.ncard := by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ (α := Fin n)]
      exact Set.ncard_le_ncard_of_injOn g (fun b _ ↦ hg_mem b) (fun b _ c _ h ↦ hinj h)
        F.toFinite
    simpa using hcard
  exact max_le hm_le hn_le

private lemma exists_edgeCover_completeBipartite_of_le {m n : ℕ}
    (hn : 0 < n) (hnm : n ≤ m) :
    ∃ F : Set (Sym2 (Fin m ⊕ Fin n)),
      IsEdgeCover (completeBipartiteGraph (Fin m) (Fin n)) F ∧ F.ncard = m := by
  let f : Fin m → Fin n := fun i ↦ ⟨min i.1 (n - 1), by omega⟩
  have hf_surj : Function.Surjective f := fun j ↦
    ⟨⟨j.1, lt_of_lt_of_le j.isLt hnm⟩, Fin.ext (by dsimp [f]; omega)⟩
  let S : Finset (Fin m × Fin n) := Finset.univ.image fun i : Fin m ↦ (i, f i)
  have hS_row : ∀ a : Fin m, ∃ b : Fin n, (a, b) ∈ S := fun a ↦
    ⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
  have hS_col : ∀ b : Fin n, ∃ a : Fin m, (a, b) ∈ S := fun b ↦
    let ⟨a, ha⟩ := hf_surj b
    ⟨a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by simp [ha]⟩⟩
  let E := completeBipartiteEdgeCoverEquiv (Fin m) (Fin n) ⟨S, hS_row, hS_col⟩
  refine ⟨(E.1 : Set (Sym2 (Fin m ⊕ Fin n))),
    (mem_edgeCoverFinsets (completeBipartiteGraph (Fin m) (Fin n)) E.1).mp E.2, ?_⟩
  rw [Set.ncard_coe_finset, completeBipartiteEdgeCoverEquiv_card]
  have hinj : Function.Injective fun i : Fin m ↦ (i, f i) := fun _ _ h ↦ (Prod.mk.inj h).1
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- The edge cover number of the complete bipartite graph `K_{m,n}` (for `m, n ≥ 1`) is
`(max m n : ℕ)` in `ℕ∞`. -/
theorem edgeCoverNum_completeBipartiteGraph {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    edgeCoverNum (completeBipartiteGraph (Fin m) (Fin n)) = (max m n : ℕ) := by
  wlog hnm : n ≤ m generalizing m n
  · have hiso := Iso.edgeCoverNum_eq (completeBipartiteSwapIso (Fin m) (Fin n))
    rw [hiso, this hn hm (le_of_not_ge hnm), max_comm]
  obtain ⟨F₀, hF₀cov, hF₀card⟩ := exists_edgeCover_completeBipartite_of_le hn hnm
  rw [max_eq_left hnm]
  apply le_antisymm
  · have hle := hF₀cov.edgeCoverNum_le
    rwa [← F₀.toFinite.cast_ncard_eq, hF₀card] at hle
  · rw [edgeCoverNum_def]
    refine le_iInf fun F ↦ le_iInf fun hF ↦ ?_
    have hmax := max_le_ncard_of_isEdgeCover_completeBipartite hF
    rw [max_eq_left hnm] at hmax
    calc
      (m : ℕ∞) ≤ (F.ncard : ℕ∞) := Nat.cast_le.mpr hmax
      _ = F.encard := F.toFinite.cast_ncard_eq

/-- The minimum edge cover size of the complete bipartite graph `K_{m,n}` (for `m, n ≥ 1`) is
`max m n`. -/
theorem minEdgeCoverSize_completeBipartiteGraph {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    minEdgeCoverSize (completeBipartiteGraph (Fin m) (Fin n)) = max m n := by
  rw [minEdgeCoverSize_def, edgeCoverNum_completeBipartiteGraph hm hn, ENat.toNat_natCast]

private lemma edgeCoversOfCard_completeBipartite_eq_surjective (m n : ℕ) :
    edgeCoversOfCard (completeBipartiteGraph (Fin m) (Fin n)) m =
      (Finset.univ.filter fun f : Fin m → Fin n ↦ Function.Surjective f).image
        (fun f ↦ (Finset.univ.image fun i : Fin m ↦ (i, f i)).map
          (completeBipartiteEdgeMap (Fin m) (Fin n))) := by
  classical
  ext F
  simp only [mem_edgeCoversOfCard, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hcov, hcard⟩
    let S_pair := (completeBipartiteEdgeCoverEquiv (Fin m) (Fin n)).symm
      ⟨F, (mem_edgeCoverFinsets (completeBipartiteGraph (Fin m) (Fin n)) F).mpr hcov⟩
    have hSval : S_pair.1.map (completeBipartiteEdgeMap (Fin m) (Fin n)) = F := by
      rw [← completeBipartiteEdgeCoverEquiv_apply_val]
      exact congrArg Subtype.val
        ((completeBipartiteEdgeCoverEquiv (Fin m) (Fin n)).apply_symm_apply
          ⟨F, (mem_edgeCoverFinsets (completeBipartiteGraph (Fin m) (Fin n)) F).mpr hcov⟩)
    have hScard : S_pair.1.card = m := by
      simpa [← hSval, Finset.card_map] using hcard
    have hrow : ∀ i : Fin m, ∃ j : Fin n, (i, j) ∈ S_pair.1 := S_pair.2.1
    have hcol : ∀ j : Fin n, ∃ i : Fin m, (i, j) ∈ S_pair.1 := S_pair.2.2
    have hfiber : ∀ i : Fin m, (S_pair.1.filter fun p ↦ p.1 = i).card = 1 := by
      have hsum : ∑ i : Fin m, (S_pair.1.filter fun p ↦ p.1 = i).card = S_pair.1.card := by
        symm
        exact Finset.card_eq_sum_card_fiberwise (fun p _ ↦ Finset.mem_univ p.1)
      have hpos : ∀ i : Fin m, 1 ≤ (S_pair.1.filter fun p ↦ p.1 = i).card := fun i ↦ by
        obtain ⟨j, hj⟩ := hrow i
        exact Finset.card_pos.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
      have hsum1 : ∑ _i : Fin m, 1 = S_pair.1.card := by
        simp [hScard]
      intro i
      by_contra hne1
      have hgt : 1 < (S_pair.1.filter fun p ↦ p.1 = i).card :=
        lt_of_le_of_ne (hpos i) (Ne.symm hne1)
      have hlt : ∑ i' : Fin m, 1 < ∑ i' : Fin m, (S_pair.1.filter fun p ↦ p.1 = i').card :=
        Finset.sum_lt_sum (fun i' _ ↦ hpos i') ⟨i, Finset.mem_univ i, hgt⟩
      omega
    have hex_u : ∀ i : Fin m, ∃! j : Fin n, (i, j) ∈ S_pair.1 := fun i ↦ by
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (hfiber i)
      have hpmem : p ∈ S_pair.1.filter fun p ↦ p.1 = i := by
        rw [hp]; exact Finset.mem_singleton_self p
      obtain ⟨hpS, hpi⟩ := Finset.mem_filter.mp hpmem
      refine ⟨p.2, by simpa [← hpi] using hpS, fun j hj ↦ ?_⟩
      have hmem : (i, j) ∈ S_pair.1.filter fun p ↦ p.1 = i := Finset.mem_filter.mpr ⟨hj, rfl⟩
      rw [hp, Finset.mem_singleton] at hmem
      exact congrArg Prod.snd hmem
    choose f hfmem hfuniq using hex_u
    refine ⟨f, fun j ↦ ?_, ?_⟩
    · obtain ⟨i, hij⟩ := hcol j
      exact ⟨i, (hfuniq i j hij).symm⟩
    · rw [← hSval]
      congr 1
      ext ⟨i, j⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i', hi'⟩ ↦ by cases hi'; exact hfmem i,
        fun hij ↦ ⟨i, Prod.ext rfl (hfuniq i j hij).symm⟩⟩
  · rintro ⟨f, hsurj, rfl⟩
    have hrow : ∀ a : Fin m, ∃ b : Fin n, (a, b) ∈ Finset.univ.image fun i : Fin m ↦ (i, f i) :=
      fun a ↦ ⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
    have hcol : ∀ b : Fin n, ∃ a : Fin m, (a, b) ∈ Finset.univ.image fun i : Fin m ↦ (i, f i) :=
      fun b ↦ let ⟨a, ha⟩ := hsurj b; ⟨a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by simp [ha]⟩⟩
    refine ⟨(isEdgeCover_completeBipartiteEdgeMap_iff _).mpr ⟨hrow, hcol⟩, ?_⟩
    rw [Finset.card_map, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1,
      Finset.card_univ, Fintype.card_fin]

/-- The number of minimum edge covers of `K_{m,n}` (for `m, n ≥ 1`) equals
`(min m n)! * S(max m n, min m n)`. -/
theorem minEdgeCoverCount_completeBipartiteGraph {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    minEdgeCoverCount (completeBipartiteGraph (Fin m) (Fin n)) =
      (min m n).factorial * Nat.stirlingSecond (max m n) (min m n) := by
  wlog hnm : n ≤ m generalizing m n
  · have hiso := Iso.minEdgeCoverCount_eq (completeBipartiteSwapIso (Fin m) (Fin n))
    rw [hiso, this hn hm (le_of_not_ge hnm), min_comm, max_comm]
  rw [minEdgeCoverCount_eq_edgeCoverCount, edgeCoverCount_def,
    minEdgeCoverSize_completeBipartiteGraph hm hn, max_eq_left hnm, min_eq_right hnm,
    edgeCoversOfCard_completeBipartite_eq_surjective m n,
    Finset.card_image_of_injective]
  · exact card_surjective_fin m n
  · intro f₁ f₂ heq
    have hS : (Finset.univ.image fun i : Fin m ↦ (i, f₁ i)) =
        Finset.univ.image fun i : Fin m ↦ (i, f₂ i) := by
      have hinj := (completeBipartiteEdgeFinsetEquiv (Fin m) (Fin n)).injective
      apply hinj
      exact Subtype.ext (by simpa [completeBipartiteEdgeFinsetEquiv_apply_val] using heq)
    ext i
    have hmem : (i, f₁ i) ∈ Finset.univ.image fun i : Fin m ↦ (i, f₂ i) := by
      rw [← hS]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    obtain ⟨rfl, hval⟩ := Prod.mk.inj hj
    exact congrArg Fin.val hval.symm

/-- Decomposition of the number of minimal edge covers of `K_{m,n}` (`m, n ≥ 2`) by cardinality
over `[max m n, m + n - 2]`. -/
theorem minimalEdgeCoverFinsets_completeBipartite_card_sum {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (minimalEdgeCoverFinsets (completeBipartiteGraph (Fin m) (Fin n))).card =
      ∑ k ∈ Finset.Icc (max m n) (m + n - 2),
        ((minimalEdgeCoverFinsets (completeBipartiteGraph (Fin m) (Fin n))).filter
          fun F ↦ F.card = k).card := by
  symm
  rw [← Finset.card_biUnion]
  · congr 1
    ext F
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter,
      mem_minimalEdgeCoverFinsets_iff]
    refine ⟨fun ⟨_, _, hmin, _⟩ ↦ hmin, fun hmin ↦ ⟨F.card, ?_, hmin, rfl⟩⟩
    have hb := hmin.completeBipartite_component_bounds (by omega) (by omega)
    have h2 := two_le_completeBipartite_component_of_two_le hm hn hmin
    dsimp only at hb
    rw [Set.ncard_coe_finset] at hb h2
    exact ⟨hb.2.2.2.1, h2.2⟩
  · intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro F h₁ h₂
    rw [Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)

private lemma twoStarFinset_inj {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    Function.Injective (fun p : Fin m × Fin n ↦ twoStarFinset p.1 p.2) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
  dsimp only at heq
  have ha : a₁ = a₂ := by
    by_contra hne
    have hcard : 2 ≤ (Finset.univ.erase b₁).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b₁), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨b', hb', b'', hb'', hbne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase b₁).card)
    have h1 : s(Sum.inl a₁, Sum.inr b') ∈ twoStarFinset a₂ b₂ := by
      rw [← heq, mem_twoStarFinset_iff]
      exact Or.inl ⟨b', (Finset.mem_erase.mp hb').1, rfl⟩
    have h2 : s(Sum.inl a₁, Sum.inr b'') ∈ twoStarFinset a₂ b₂ := by
      rw [← heq, mem_twoStarFinset_iff]
      exact Or.inl ⟨b'', (Finset.mem_erase.mp hb'').1, rfl⟩
    have hb'eq : b' = b₂ := (twoStarFinset_mem_cases h1).resolve_left hne
    have hb''eq : b'' = b₂ := (twoStarFinset_mem_cases h2).resolve_left hne
    exact hbne (hb'eq.trans hb''eq.symm)
  have hb : b₁ = b₂ := by
    by_contra hne
    have hcard : 2 ≤ (Finset.univ.erase a₁).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a₁), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨a', ha', a'', ha'', hane⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase a₁).card)
    have h1 : s(Sum.inl a', Sum.inr b₁) ∈ twoStarFinset a₂ b₂ := by
      rw [← heq, mem_twoStarFinset_iff]
      exact Or.inr ⟨a', (Finset.mem_erase.mp ha').1, rfl⟩
    have h2 : s(Sum.inl a'', Sum.inr b₁) ∈ twoStarFinset a₂ b₂ := by
      rw [← heq, mem_twoStarFinset_iff]
      exact Or.inr ⟨a'', (Finset.mem_erase.mp ha'').1, rfl⟩
    have ha'eq : a' = a₂ := (twoStarFinset_mem_cases h1).resolve_right hne
    have ha''eq : a'' = a₂ := (twoStarFinset_mem_cases h2).resolve_right hne
    exact hane (ha'eq.trans ha''eq.symm)
  exact Prod.ext ha hb

private lemma eq_twoStarFinset_of_card_add_sub_two {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {F : Finset (Sym2 (Fin m ⊕ Fin n))}
    (hmin : IsMinimalEdgeCover (completeBipartiteGraph (Fin m) (Fin n))
      (F : Set (Sym2 (Fin m ⊕ Fin n))))
    (hcard : F.card = m + n - 2) :
    ∃ (a : Fin m) (b : Fin n), F = twoStarFinset a b := by
  classical
  have hsum := hmin.ncard_add_card_connectedComponent_eq
  rw [Set.ncard_coe_finset, hcard, Nat.card_eq_fintype_card (α := Fin m ⊕ Fin n),
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hsum
  have hκ : Nat.card (fromEdgeSet (F : Set (Sym2 (Fin m ⊕ Fin n)))).ConnectedComponent = 2 := by
    omega
  have : Finite (fromEdgeSet (F : Set (Sym2 (Fin m ⊕ Fin n)))).ConnectedComponent :=
    Finite.of_injective (fun c ↦ c.nonempty_supp.some) (fun c₁ c₂ h ↦ by
      dsimp only at h
      exact ConnectedComponent.eq_of_common_vertex c₁.nonempty_supp.some_mem
        (by rw [h]; exact c₂.nonempty_supp.some_mem))
  have := Fintype.ofFinite (fromEdgeSet (F : Set (Sym2 (Fin m ⊕ Fin n)))).ConnectedComponent
  rw [Nat.card_eq_fintype_card] at hκ
  obtain ⟨c₁, c₂, hcne, hcov_c⟩ : ∃ c₁ c₂ :
      (fromEdgeSet (F : Set (Sym2 (Fin m ⊕ Fin n)))).ConnectedComponent,
      c₁ ≠ c₂ ∧ ∀ c, c = c₁ ∨ c = c₂ := by
    have heq : 1 < Fintype.card
        (fromEdgeSet (F : Set (Sym2 (Fin m ⊕ Fin n)))).ConnectedComponent := by omega
    obtain ⟨c₁, -, c₂, -, hcne⟩ := Finset.one_lt_card.mp
      (by simpa using heq : 1 < (Finset.univ : Finset _).card)
    refine ⟨c₁, c₂, hcne, fun c ↦ ?_⟩
    by_contra hneither
    push Not at hneither
    have hsub : ({c₁, c₂, c} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
    have hc3 : ({c₁, c₂, c} : Finset _).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hneither.2.symm]
      simp [hneither.1.symm, hcne]
    have hle := Finset.card_le_card hsub
    rw [hc3, Finset.card_univ, hκ] at hle
    omega
  obtain ⟨v₁, hv₁, hstar₁⟩ := hmin.card_degree_two_le_one_per_component c₁
  obtain ⟨v₂, hv₂, hstar₂⟩ := hmin.card_degree_two_le_one_per_component c₂
  have hnot_both_inl : ∀ a₁ a₂ : Fin m, v₁ = Sum.inl a₁ → v₂ = Sum.inl a₂ → False := by
    rintro a₁ a₂ rfl rfl
    have hsub_m : (Finset.univ : Finset (Fin m)) ⊆ {a₁, a₂} := by
      intro a _
      obtain ⟨e, heF, hae⟩ := hmin.isEdgeCover.2 (Sum.inl a)
      obtain ⟨a', b', rfl⟩ :=
        (mem_edgeSet_completeBipartiteGraph_iff e).mp (hmin.isEdgeCover.1 heF)
      simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hae
      have heF' : s(Sum.inl a, Sum.inr b') ∈ (F : Set (Sym2 (Fin m ⊕ Fin n))) := by
        rw [hae]; exact heF
      have hadj : (fromEdgeSet (F : Set (Sym2 (Fin m ⊕ Fin n)))).Adj
          (Sum.inl a) (Sum.inr b') :=
        (fromEdgeSet_adj (F : Set (Sym2 (Fin m ⊕ Fin n)))).mpr ⟨heF', by simp⟩
      rcases hcov_c ((fromEdgeSet (F : Set (Sym2 (Fin m ⊕ Fin n)))).connectedComponentMk
          (Sum.inl a)) with hc | hc
      · have hmem₁ : Sum.inl a ∈ c₁.supp := by
          rw [← hc]; exact ConnectedComponent.connectedComponentMk_mem
        have hmem₂ : Sum.inr b' ∈ c₁.supp := c₁.mem_supp_of_adj_mem_supp hmem₁ hadj
        by_cases haeq : Sum.inl a = (Sum.inl a₁ : Fin m ⊕ Fin n)
        · exact Finset.mem_insert.mpr (Or.inl (Sum.inl.inj haeq))
        · exact absurd (hstar₁ (Sum.inl a) hmem₁ haeq (Sum.inr b') hmem₂ hadj) (by simp)
      · have hmem₁ : Sum.inl a ∈ c₂.supp := by
          rw [← hc]; exact ConnectedComponent.connectedComponentMk_mem
        have hmem₂ : Sum.inr b' ∈ c₂.supp := c₂.mem_supp_of_adj_mem_supp hmem₁ hadj
        by_cases haeq : Sum.inl a = (Sum.inl a₂ : Fin m ⊕ Fin n)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Sum.inl.inj haeq)))
        · exact absurd (hstar₂ (Sum.inl a) hmem₁ haeq (Sum.inr b') hmem₂ hadj) (by simp)
    have hle := (Finset.card_le_card hsub_m).trans Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hnot_both_inr : ∀ b₁ b₂ : Fin n, v₁ = Sum.inr b₁ → v₂ = Sum.inr b₂ → False := by
    rintro b₁ b₂ rfl rfl
    have hsub_n : (Finset.univ : Finset (Fin n)) ⊆ {b₁, b₂} := by
      intro b _
      obtain ⟨e, heF, hbe⟩ := hmin.isEdgeCover.2 (Sum.inr b)
      obtain ⟨a', b', rfl⟩ :=
        (mem_edgeSet_completeBipartiteGraph_iff e).mp (hmin.isEdgeCover.1 heF)
      simp only [Sym2.mem_iff, reduceCtorEq, Sum.inr.injEq, false_or] at hbe
      have heF' : s(Sum.inl a', Sum.inr b) ∈ (F : Set (Sym2 (Fin m ⊕ Fin n))) := by
        rw [hbe]; exact heF
      have hadj : (fromEdgeSet (F : Set (Sym2 (Fin m ⊕ Fin n)))).Adj
          (Sum.inr b) (Sum.inl a') :=
        (fromEdgeSet_adj (F : Set (Sym2 (Fin m ⊕ Fin n)))).mpr
          ⟨by simpa [Sym2.eq_swap] using heF', by simp⟩
      rcases hcov_c ((fromEdgeSet (F : Set (Sym2 (Fin m ⊕ Fin n)))).connectedComponentMk
          (Sum.inr b)) with hc | hc
      · have hmem₁ : Sum.inr b ∈ c₁.supp := by
          rw [← hc]; exact ConnectedComponent.connectedComponentMk_mem
        have hmem₂ : Sum.inl a' ∈ c₁.supp := c₁.mem_supp_of_adj_mem_supp hmem₁ hadj
        by_cases hbeq : Sum.inr b = (Sum.inr b₁ : Fin m ⊕ Fin n)
        · exact Finset.mem_insert.mpr (Or.inl (Sum.inr.inj hbeq))
        · exact absurd (hstar₁ (Sum.inr b) hmem₁ hbeq (Sum.inl a') hmem₂ hadj) (by simp)
      · have hmem₁ : Sum.inr b ∈ c₂.supp := by
          rw [← hc]; exact ConnectedComponent.connectedComponentMk_mem
        have hmem₂ : Sum.inl a' ∈ c₂.supp := c₂.mem_supp_of_adj_mem_supp hmem₁ hadj
        by_cases hbeq : Sum.inr b = (Sum.inr b₂ : Fin m ⊕ Fin n)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Sum.inr.inj hbeq)))
        · exact absurd (hstar₂ (Sum.inr b) hmem₁ hbeq (Sum.inl a') hmem₂ hadj) (by simp)
    have hle := (Finset.card_le_card hsub_n).trans Finset.card_le_two
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hsplit : ∃ (cL cR : (fromEdgeSet (F : Set (Sym2 (Fin m ⊕ Fin n)))).ConnectedComponent)
      (a : Fin m) (b : Fin n), cL ≠ cR ∧ (∀ c, c = cL ∨ c = cR) ∧
        (Sum.inl a ∈ cL.supp ∧ ∀ u ∈ cL.supp, u ≠ Sum.inl a →
          ∀ v ∈ cL.supp, (fromEdgeSet (F : Set (Sym2 (Fin m ⊕ Fin n)))).Adj u v →
            v = Sum.inl a) ∧
        (Sum.inr b ∈ cR.supp ∧ ∀ u ∈ cR.supp, u ≠ Sum.inr b →
          ∀ v ∈ cR.supp, (fromEdgeSet (F : Set (Sym2 (Fin m ⊕ Fin n)))).Adj u v →
            v = Sum.inr b) := by
    cases h₁ : v₁ with
    | inl a =>
      cases h₂ : v₂ with
      | inl a₂ => exact absurd h₂ (hnot_both_inl a a₂ h₁)
      | inr b =>
        exact ⟨c₁, c₂, a, b, hcne, hcov_c,
          ⟨h₁ ▸ hv₁, h₁ ▸ hstar₁⟩, ⟨h₂ ▸ hv₂, h₂ ▸ hstar₂⟩⟩
    | inr b =>
      cases h₂ : v₂ with
      | inl a =>
        exact ⟨c₂, c₁, a, b, hcne.symm, fun c ↦ (hcov_c c).symm,
          ⟨h₂ ▸ hv₂, h₂ ▸ hstar₂⟩, ⟨h₁ ▸ hv₁, h₁ ▸ hstar₁⟩⟩
      | inr b₂ => exact absurd h₂ (hnot_both_inr b b₂ h₁)
  obtain ⟨cL, cR, a, b, hcLR, hcovLR, ⟨haL, hstarL⟩, ⟨hbR, hstarR⟩⟩ := hsplit
  refine ⟨a, b, ?_⟩
  have hFsub : F ⊆ twoStarFinset a b := by
    intro e heF
    obtain ⟨i, j, rfl⟩ :=
      (mem_edgeSet_completeBipartiteGraph_iff e).mp (hmin.isEdgeCover.1 (Finset.mem_coe.mpr heF))
    have hadj : (fromEdgeSet (F : Set (Sym2 (Fin m ⊕ Fin n)))).Adj (Sum.inl i) (Sum.inr j) :=
      (fromEdgeSet_adj (F : Set (Sym2 (Fin m ⊕ Fin n)))).mpr ⟨Finset.mem_coe.mpr heF, by simp⟩
    have hdisj : Disjoint cL.supp cR.supp :=
      pairwise_disjoint_supp_connectedComponent
        (fromEdgeSet (F : Set (Sym2 (Fin m ⊕ Fin n)))) hcLR
    rw [mem_twoStarFinset_iff]
    rcases hcovLR ((fromEdgeSet (F : Set (Sym2 (Fin m ⊕ Fin n)))).connectedComponentMk
        (Sum.inl i)) with hc | hc
    · have hiL : Sum.inl i ∈ cL.supp := by
        rw [← hc]; exact ConnectedComponent.connectedComponentMk_mem
      have hjL : Sum.inr j ∈ cL.supp := cL.mem_supp_of_adj_mem_supp hiL hadj
      have hia : i = a := by
        by_contra hne
        exact absurd (hstarL (Sum.inl i) hiL (fun h ↦ hne (Sum.inl.inj h))
          (Sum.inr j) hjL hadj) (by simp)
      have hjb : j ≠ b := by
        rintro rfl
        exact Set.disjoint_left.mp hdisj hjL hbR
      exact Or.inl ⟨j, hjb, by rw [hia]⟩
    · have hiR : Sum.inl i ∈ cR.supp := by
        rw [← hc]; exact ConnectedComponent.connectedComponentMk_mem
      have hjR : Sum.inr j ∈ cR.supp := cR.mem_supp_of_adj_mem_supp hiR hadj
      have hjb : j = b := by
        by_contra hne
        exact absurd (hstarR (Sum.inr j) hjR (fun h ↦ hne (Sum.inr.inj h))
          (Sum.inl i) hiR hadj.symm) (by simp)
      have hia : i ≠ a := by
        rintro rfl
        exact Set.disjoint_left.mp hdisj haL hiR
      exact Or.inr ⟨i, hia, by rw [hjb]⟩
  exact Finset.eq_of_subset_of_card_le hFsub (by rw [card_twoStarFinset, hcard])

/-- For `m ≥ 3` and `n ≥ 3`, the number of minimal edge covers of `K_{m,n}` of maximum cardinality
`m + n - 2` equals `m * n`. -/
theorem card_minimalEdgeCoverFinsets_completeBipartite_add_sub_two {m n : ℕ}
    (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ((minimalEdgeCoverFinsets (completeBipartiteGraph (Fin m) (Fin n))).filter
      fun F ↦ F.card = m + n - 2).card = m * n := by
  have heq : ((minimalEdgeCoverFinsets (completeBipartiteGraph (Fin m) (Fin n))).filter
      fun F ↦ F.card = m + n - 2) =
      (Finset.univ : Finset (Fin m × Fin n)).image fun p ↦ twoStarFinset p.1 p.2 := by
    ext F
    simp only [Finset.mem_filter, mem_minimalEdgeCoverFinsets_iff, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨hmin, hcard⟩ ↦ ?_, ?_⟩
    · obtain ⟨a, b, rfl⟩ := eq_twoStarFinset_of_card_add_sub_two hm hn hmin hcard
      exact ⟨(a, b), rfl⟩
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨isMinimalEdgeCover_twoStarFinset (by omega) (by omega) a b, card_twoStarFinset a b⟩
  rw [heq, Finset.card_image_of_injective _ (twoStarFinset_inj hm hn), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

end CompleteBipartiteMinimal

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Witness for `minEdgeCoverCount_completeBipartiteGraph`: `K_{2,3}` has `2! * S(3, 2) = 6`
minimum edge covers (strictly fewer than the naive double-counting upper bound `2 * 3! = 12`). -/
theorem minEdgeCoverCount_completeBipartiteGraph_two_three :
    minEdgeCoverCount (completeBipartiteGraph (Fin 2) (Fin 3)) = 6 := by
  rw [minEdgeCoverCount_completeBipartiteGraph (by omega) (by omega)]
  decide

/-- Witness for minimal edge cover enumeration: `K_{3,3}` has exactly `15` minimal edge covers
(`6` of size `3` and `9` of size `4`). -/
theorem card_minimalEdgeCoverFinsets_completeBipartiteGraph_three_three :
    (minimalEdgeCoverFinsets (completeBipartiteGraph (Fin 3) (Fin 3))).card = 15 := by
  rw [minimalEdgeCoverFinsets_completeBipartite_card_sum (by omega) (by omega)]
  have hIcc : Finset.Icc (max 3 3) (3 + 3 - 2) = {3, 4} := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have h3 : ((minimalEdgeCoverFinsets (completeBipartiteGraph (Fin 3) (Fin 3))).filter
      fun F ↦ F.card = 3).card = 6 := by
    have hsz : minEdgeCoverSize (completeBipartiteGraph (Fin 3) (Fin 3)) = 3 := by
      rw [minEdgeCoverSize_completeBipartiteGraph (by omega) (by omega)]
      decide
    have hfilt :=
      minimalEdgeCoverFinsets_filter_card_minEdgeCoverSize (completeBipartiteGraph (Fin 3) (Fin 3))
    rw [hsz] at hfilt
    rw [hfilt, ← minEdgeCoverCount_def,
      minEdgeCoverCount_completeBipartiteGraph (by omega) (by omega)]
    decide
  have h4 : ((minimalEdgeCoverFinsets (completeBipartiteGraph (Fin 3) (Fin 3))).filter
      fun F ↦ F.card = 4).card = 9 := by
    simpa using card_minimalEdgeCoverFinsets_completeBipartite_add_sub_two (m := 3) (n := 3)
      (by omega) (by omega)
  rw [h3, h4]

end Witnesses

end PaperLib.SimpleGraph
