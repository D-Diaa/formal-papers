/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.InformationTheory.Coding.NetworkCoding.RegionDecomposition
public import PaperLib.InformationTheory.Coding.NetworkCoding.SuperRegion

/-!
# Realization of Basic Region Graphs, Super-Region Paths, and Zero Elimination

This module completes the `PaperLib.InformationTheory.Coding.NetworkCoding` foundation:

1. **Super-region path characterizations and no-indegree-one intersections** (on
   `_root_.Digraph`): ancestor reachability
   (`PaperLib.Digraph.exists_mem_reflTransGen_of_mem_superRegion`), ancestor-closed stability
   (`PaperLib.Digraph.inNeighborSet_subset_superRegion_of_ancestorClosed`,
   `PaperLib.Digraph.not_reflTransGen_of_isSource_notMem_mem_superRegion`), acyclic walk hitting
   characterization (`PaperLib.Digraph.mem_superRegion_iff_forall_arrowWalk_isSource`), singleton
   invariance (`PaperLib.Digraph.superRegion_singleton_eq_of_inDegree_ne_one`), source-pair
   intersection and interior disjointness
   (`PaperLib.Digraph.superRegion_inter_eq_inter_of_isSource`,
   `PaperLib.Digraph.disjoint_superRegionInterior_of_isSource`), and terminal non-containment for
   $k \ge 3$ (`PaperLib.Digraph.notMem_superRegion_pair_of_isLinearSolution`).
2. **Acyclic zero elimination on linear codes**:
   `PaperLib.Digraph.exists_nonzero_linearCode_of_isAcyclic`, eliminating zero coding vectors from
   an acyclic linear code while preserving all nonzero coding vectors and hence enlarging every
   subset span.
3. **Local coding, reachability necessity, and witness networks**
   (`PaperLib.InformationTheory.SumNetwork`): local coding coefficient characterization
   (`PaperLib.InformationTheory.SumNetwork.isLinearCode_iff_exists_localCoeff`), zero-extension code
   (`PaperLib.InformationTheory.SumNetwork.exists_isLinearCode`), link-message computation
   (`PaperLib.InformationTheory.SumNetwork.evalMessage`), source-to-terminal reachability necessity
   (`PaperLib.InformationTheory.SumNetwork.IsAcyclic.reflTransGen_linkDigraph_of_isSolvableOver`),
   and single-hub witness (`PaperLib.InformationTheory.singleHubNetwork`,
   `PaperLib.InformationTheory.singleHubNetwork_isSolvableOver`).
4. **Digraph realization as basic region graphs**: forward properties of `N.regionGraph D`
   (`PaperLib.InformationTheory.SumNetwork.IsBasicRegionDecomp.isSource_iff_mem_range_srcRegion`)
   and the converse realization theorem constructing an acyclic sum network with
   `HasNonemptyInLinks` whose unique basic region graph is isomorphic to any finite acyclic digraph
   having no vertex of in-degree `1` (`PaperLib.InformationTheory.Digraph.realizeSumNetwork`,
   `PaperLib.InformationTheory.Digraph.exists_sumNetwork_basicRegionGraph_iso`).

## Main declarations

- `PaperLib.Digraph.exists_mem_reflTransGen_of_mem_superRegion`,
  `PaperLib.Digraph.inNeighborSet_subset_superRegion_of_ancestorClosed`,
  `PaperLib.Digraph.mem_superRegion_iff_forall_arrowWalk_isSource`,
  `PaperLib.Digraph.superRegion_singleton_eq_of_not_eq_singleton`,
  `PaperLib.Digraph.superRegion_singleton_eq_of_inDegree_ne_one`,
  `PaperLib.Digraph.superRegion_inter_eq_inter_of_isSource`,
  `PaperLib.Digraph.disjoint_superRegionInterior_of_isSource`,
  `PaperLib.Digraph.notMem_superRegion_pair_of_isLinearSolution`
- `PaperLib.Digraph.exists_nonzero_linearCode_of_isAcyclic`
- `PaperLib.InformationTheory.SumNetwork.isLinearCode_iff_exists_localCoeff`,
  `PaperLib.InformationTheory.SumNetwork.exists_isLinearCode`,
  `PaperLib.InformationTheory.SumNetwork.evalMessage`,
  `PaperLib.InformationTheory.SumNetwork.IsAcyclic.reflTransGen_linkDigraph_of_isSolvableOver`,
  `PaperLib.InformationTheory.singleHubNetwork`
- `PaperLib.InformationTheory.SumNetwork.IsBasicRegionDecomp.isSource_iff_mem_range_srcRegion`,
  `PaperLib.InformationTheory.Digraph.realizeSumNetwork`,
  `PaperLib.InformationTheory.Digraph.exists_sumNetwork_basicRegionGraph_iso`
-/

public section

open Finset Function Relation

namespace PaperLib.Digraph

open _root_.Digraph
open PaperLib.InformationTheory

section SuperRegionPaths

variable {R : Type*}

/-- Absorption property of `PaperLib.Digraph.superRegion`: adding any subset of `superRegion D Θ`
to the seed set does not change the generated super region. -/
theorem superRegion_union_of_subset (D : _root_.Digraph R) {Θ Θ' : Set R}
    (h : Θ' ⊆ superRegion D Θ) : superRegion D (Θ ∪ Θ') = superRegion D Θ := by
  refine Set.Subset.antisymm ?_ (superRegion_mono Set.subset_union_left)
  calc
    superRegion D (Θ ∪ Θ') ⊆ superRegion D (superRegion D Θ) :=
      superRegion_mono (Set.union_subset (subset_superRegion D Θ) h)
    _ = superRegion D Θ := superRegion_superRegion D Θ

/-- Every vertex in `superRegion D Θ` is reachable from some seed vertex in `Θ`. -/
theorem exists_mem_reflTransGen_of_mem_superRegion {D : _root_.Digraph R} {Θ : Set R} {r : R}
    (hr : r ∈ superRegion D Θ) : ∃ q ∈ Θ, ReflTransGen D.Adj q r := by
  induction hr using superRegion_induction with
  | hmem _ hrΘ => exact ⟨_, hrΘ, .refl⟩
  | hstep r hne _ ih =>
    obtain ⟨u, hu⟩ := hne
    obtain ⟨q, hqΘ, hqu⟩ := ih u hu
    exact ⟨q, hqΘ, hqu.tail (mem_inNeighborSet_iff.mp hu)⟩

/-- If `Θ` is ancestor-closed in `D`, then `superRegion D Θ` is also ancestor-closed. -/
theorem inNeighborSet_subset_superRegion_of_ancestorClosed {D : _root_.Digraph R} {Θ : Set R}
    (hanc : ∀ v ∈ Θ, D.inNeighborSet v ⊆ Θ) {r : R} (hr : r ∈ superRegion D Θ) :
    D.inNeighborSet r ⊆ superRegion D Θ := by
  by_cases hrΘ : r ∈ Θ
  · exact (hanc r hrΘ).trans (subset_superRegion D Θ)
  · exact inNeighborSet_subset_superRegion_of_notMem hr hrΘ

/-- If `Θ` is ancestor-closed in `D`, then `superRegion D Θ` is downward closed under
`ReflTransGen D.Adj`. -/
theorem mem_superRegion_of_reflTransGen_of_ancestorClosed {D : _root_.Digraph R} {Θ : Set R}
    (hanc : ∀ v ∈ Θ, D.inNeighborSet v ⊆ Θ) {u v : R} (huv : ReflTransGen D.Adj u v)
    (hv : v ∈ superRegion D Θ) : u ∈ superRegion D Θ := by
  induction huv with
  | refl => exact hv
  | tail _ hxy ih =>
    exact ih
      (inNeighborSet_subset_superRegion_of_ancestorClosed hanc hv (mem_inNeighborSet_iff.mpr hxy))

/-- When every seed vertex in `Θ` is a source of `D`, no source outside `Θ` can reach any vertex
of `superRegion D Θ`. -/
theorem not_reflTransGen_of_isSource_notMem_mem_superRegion {D : _root_.Digraph R} {Θ : Set R}
    (hsrc : ∀ s ∈ Θ, D.IsSource s) {s : R} (hs : D.IsSource s) (hsΘ : s ∉ Θ) {r : R}
    (hr : r ∈ superRegion D Θ) : ¬ ReflTransGen D.Adj s r := by
  intro hsr
  have hanc : ∀ v ∈ Θ, D.inNeighborSet v ⊆ Θ := fun v hv ↦ by
    rw [isSource_iff_inNeighborSet_eq_empty.mp (hsrc v hv)]
    exact Set.empty_subset _
  have hs_mem := mem_superRegion_of_reflTransGen_of_ancestorClosed hanc hsr hr
  exact notMem_superRegion_of_isSource hs hsΘ hs_mem

/-- In a finite acyclic digraph `D`, `r ∈ superRegion D Θ` if and only if every directed walk from a
source vertex to `r` meets `Θ`. -/
theorem mem_superRegion_iff_forall_arrowWalk_isSource [Finite R] {D : _root_.Digraph R}
    (hacyc : D.IsAcyclic) {Θ : Set R} {r : R} :
    r ∈ superRegion D Θ ↔
      ∀ (s : R), D.IsSource s → ∀ (p : TauCeti.ArrowWalk D.AdjHom s r),
        ∃ v ∈ p.vertices, v ∈ Θ := by
  constructor
  · intro hr
    induction hr using superRegion_induction with
    | hmem r hrΘ =>
      intro s _ p
      exact ⟨r, @Quiver.Path.end_mem_vertices R ⟨D.AdjHom⟩ s r p, hrΘ⟩
    | hstep r hne _ ih =>
      intro s hs p
      cases p with
      | nil =>
        obtain ⟨u, hu⟩ := hne
        exact (hs u (mem_inNeighborSet_iff.mp hu)).elim
      | cons q e =>
        obtain ⟨v, hv, hvΘ⟩ := ih _ (mem_inNeighborSet_iff.mpr e.down) s hs q
        refine ⟨v, ?_, hvΘ⟩
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
        exact .inl hv
  · intro hwalks
    have : IsTrans R (TransGen D.Adj) := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
    have : Std.Irrefl (TransGen D.Adj) := ⟨hacyc⟩
    have hwf : WellFounded (TransGen D.Adj) :=
      Finite.wellFounded_of_trans_of_irrefl (TransGen D.Adj)
    induction r using hwf.induction with
    | h x ih =>
      by_cases hxΘ : x ∈ Θ
      · exact mem_superRegion_of_mem hxΘ
      · have hne : (D.inNeighborSet x).Nonempty := by
          by_contra hnone
          rw [Set.not_nonempty_iff_eq_empty, ← isSource_iff_inNeighborSet_eq_empty] at hnone
          obtain ⟨v, hv, hvΘ⟩ := hwalks x hnone (.nil x)
          rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hv
          exact hxΘ (hv ▸ hvΘ)
        refine mem_superRegion_of_inNeighborSet hne fun u hu ↦ ?_
        have hadj : D.Adj u x := mem_inNeighborSet_iff.mp hu
        refine ih u (.single hadj) fun s hs q ↦ ?_
        obtain ⟨v, hv, hvΘ⟩ := hwalks s hs (q.cons ⟨hadj⟩)
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at hv
        rcases hv with hvq | rfl
        · exact ⟨v, hvq, hvΘ⟩
        · exact (hxΘ hvΘ).elim

/-- If no vertex of `D` has an in-neighborhood equal to a singleton `{a}`, then every singleton
super region `superRegion D {v}` is just `{v}`. -/
theorem superRegion_singleton_eq_of_not_eq_singleton {D : _root_.Digraph R}
    (hno1 : ∀ u a : R, D.inNeighborSet u ≠ {a}) (v : R) :
    superRegion D {v} = {v} := by
  rw [superRegion_eq_self_iff]
  intro r hne hsub
  obtain ⟨u, hu⟩ := hne
  have huv : u = v := Set.mem_singleton_iff.mp (hsub hu)
  exfalso
  apply hno1 r v
  ext w
  exact ⟨fun hw ↦ hsub hw, fun hw ↦ (Set.mem_singleton_iff.mp hw) ▸ huv ▸ hu⟩

/-- If no vertex of a finite digraph `D` has `inDegree = 1`, then `superRegion D {v} = {v}`. -/
theorem superRegion_singleton_eq_of_inDegree_ne_one [Fintype R] {D : _root_.Digraph R}
    (hno1 : ∀ u : R, D.inDegree u ≠ 1) (v : R) :
    superRegion D {v} = {v} := by
  refine superRegion_singleton_eq_of_not_eq_singleton (fun u a heq ↦ hno1 u ?_) v
  rw [inDegree_def, heq, Set.ncard_singleton]

/-- If no vertex of a finite digraph `D` has `inDegree = 1`, then every singleton super-region
interior is empty. -/
@[simp] theorem superRegionInterior_singleton_of_inDegree_ne_one [Fintype R] {D : _root_.Digraph R}
    (hno1 : ∀ u : R, D.inDegree u ≠ 1) (v : R) :
    superRegionInterior D {v} = ∅ := by
  rw [superRegionInterior_def, superRegion_singleton_eq_of_inDegree_ne_one hno1 v, Set.sdiff_self]

/-- **Super-region intersection on source subsets without in-degree `1`**: if `A` and `B` consist
of source vertices, `A ∩ B` is a subsingleton, and no vertex has singleton in-neighborhood, then
`superRegion D A ∩ superRegion D B = A ∩ B`. -/
theorem superRegion_inter_eq_inter_of_isSource {D : _root_.Digraph R}
    (hno1 : ∀ u a : R, D.inNeighborSet u ≠ {a}) {A B : Set R}
    (hA : ∀ s ∈ A, D.IsSource s) (hB : ∀ s ∈ B, D.IsSource s) (hsub : (A ∩ B).Subsingleton) :
    superRegion D A ∩ superRegion D B = A ∩ B := by
  rw [superRegion_inter_superRegion_of_isSource hA hB]
  rcases hsub.eq_empty_or_singleton with hempty | ⟨v, hv⟩
  · rw [hempty, superRegion_empty]
  · rw [hv, superRegion_singleton_eq_of_not_eq_singleton hno1 v]

/-- Under the hypotheses of `superRegion_inter_eq_inter_of_isSource`, the corresponding super-region
interiors are disjoint. -/
theorem disjoint_superRegionInterior_of_isSource {D : _root_.Digraph R}
    (hno1 : ∀ u a : R, D.inNeighborSet u ≠ {a}) {A B : Set R}
    (hA : ∀ s ∈ A, D.IsSource s) (hB : ∀ s ∈ B, D.IsSource s) (hsub : (A ∩ B).Subsingleton) :
    Disjoint (superRegionInterior D A) (superRegionInterior D B) := by
  rw [Set.disjoint_left]
  intro r hrA hrB
  rw [mem_superRegionInterior_iff] at hrA hrB
  have hinter : r ∈ superRegion D A ∩ superRegion D B := ⟨hrA.1, hrB.1⟩
  rw [superRegion_inter_eq_inter_of_isSource hno1 hA hB hsub] at hinter
  exact hrA.2 hinter.1

/-- For `k ≥ 3`, in any linear solution of `(D, src, term)` where each `src i` is a source of `D`
over a nontrivial semiring `F`, no terminal `term j` lies in `superRegion D {src i₁, src i₂}`. -/
theorem notMem_superRegion_pair_of_isLinearSolution {D : _root_.Digraph R} {k n : ℕ} (hk : 3 ≤ k)
    {src : Fin k → R} (hsrc : ∀ i : Fin k, D.IsSource (src i)) {term : Fin n → R}
    {F : Type*} [Semiring F] [Nontrivial F] {c : R → Fin k → F}
    (hc : IsLinearSolution D src term F c) (i₁ i₂ : Fin k) (j : Fin n) :
    term j ∉ superRegion D {src i₁, src i₂} := by
  intro hmem
  have hcode : ∀ r : R, (D.inNeighborSet r).Nonempty →
      c r ∈ Submodule.span F (c '' D.inNeighborSet r) := by
    intro r hne
    refine hc.isLinearCode.mem_span fun hr ↦ ?_
    obtain ⟨i, rfl⟩ := hr
    obtain ⟨u, hu⟩ := hne
    exact hsrc i u (mem_inNeighborSet_iff.mp hu)
  have hspan : c (term j) ∈ Submodule.span F (c '' ({src i₁, src i₂} : Set R)) :=
    span_subset_of_mem_superRegion hcode hmem
  have himg : c '' ({src i₁, src i₂} : Set R) = basisVec F '' ({i₁, i₂} : Set (Fin k)) := by
    ext v
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, rfl | rfl, rfl⟩
      · exact ⟨i₁, .inl rfl, (hc.isLinearCode.src_eq i₁).symm⟩
      · exact ⟨i₂, .inr rfl, (hc.isLinearCode.src_eq i₂).symm⟩
    · rintro ⟨i, hi | hi, rfl⟩
      · subst hi; exact ⟨src i, .inl rfl, hc.isLinearCode.src_eq i⟩
      · subst hi; exact ⟨src i, .inr rfl, hc.isLinearCode.src_eq i⟩
  rw [hc.term_eq j, himg] at hspan
  classical
  have hcard_lt : ({i₁, i₂} : Finset (Fin k)).card < Fintype.card (Fin k) := by
    have hle : ({i₁, i₂} : Finset (Fin k)).card ≤ 2 := Finset.card_le_two
    rw [Fintype.card_fin]
    omega
  have hex : ∃ i₀ : Fin k, i₀ ∉ ({i₁, i₂} : Finset (Fin k)) := by
    by_contra hall
    push Not at hall
    have huniv : ({i₁, i₂} : Finset (Fin k)) = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [huniv, Finset.card_univ] at hcard_lt
    exact lt_irrefl _ hcard_lt
  obtain ⟨i₀, hi₀⟩ := hex
  exact allOnesVec_notMem_span_image F (by simpa using hi₀) hspan

end SuperRegionPaths

section ZeroElimination

variable {R : Type*}

/-- **Acyclic zero elimination**: in a finite acyclic digraph `D` where every vertex outside
`Set.range src` has at least one incoming arc, any linear code `c` over a nontrivial semiring `F`
can be modified into a nowhere-zero linear code `c'` preserving all nonzero vectors of `c`. -/
theorem exists_nonzero_linearCode_of_isAcyclic [Finite R] {D : _root_.Digraph R}
    (hacyc : D.IsAcyclic) {k : ℕ} {src : Fin k → R}
    (hne : ∀ r : R, r ∉ Set.range src → (D.inNeighborSet r).Nonempty)
    {F : Type*} [Semiring F] [Nontrivial F] {c : R → Fin k → F}
    (hc : IsLinearCode D src F c) :
    ∃ c' : R → Fin k → F,
      IsLinearCode D src F c' ∧ (∀ r : R, c' r ≠ 0) ∧ (∀ r : R, c r ≠ 0 → c' r = c r) := by
  classical
  have : IsTrans R (TransGen D.Adj) := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  have : Std.Irrefl (TransGen D.Adj) := ⟨hacyc⟩
  have hwf : WellFounded (TransGen D.Adj) := Finite.wellFounded_of_trans_of_irrefl (TransGen D.Adj)
  have hnsrc : ∀ {r : R}, ¬ c r ≠ 0 → r ∉ Set.range src := fun hcr ⟨i, hi⟩ ↦ by
    apply hcr
    rw [← hi, hc.src_eq i]
    intro h0
    have h1 : basisVec F i i = 0 := congrFun h0 i
    rw [basisVec_self] at h1
    exact one_ne_zero h1
  let c' : R → Fin k → F := hwf.fix fun r rec ↦
    if hr : c r ≠ 0 then c r
    else
      rec (hne r (hnsrc hr)).some (.single (mem_inNeighborSet_iff.mp (hne r (hnsrc hr)).some_mem))
  have hc'_eq : ∀ r : R, c' r =
      if hr : c r ≠ 0 then c r else c' (hne r (hnsrc hr)).some := fun r ↦ by
    dsimp only [c']
    rw [WellFounded.fix_eq]
  have hpres : ∀ r : R, c r ≠ 0 → c' r = c r := fun r hr ↦ by
    rw [hc'_eq r]; split_ifs; rfl
  have hnz : ∀ r : R, c' r ≠ 0 := fun r ↦ by
    induction r using hwf.induction with
    | h x ih =>
      by_cases hx : c x ≠ 0
      · rw [hpres x hx]; exact hx
      · rw [hc'_eq x]; split_ifs
        exact ih _ (.single (mem_inNeighborSet_iff.mp (hne x (hnsrc hx)).some_mem))
  refine ⟨c', ⟨fun i ↦ ?_, fun r hr ↦ ?_⟩, hnz, hpres⟩
  · have hsrc_nz : c (src i) ≠ 0 := fun h0 ↦ hnsrc (not_not.mpr h0) ⟨i, rfl⟩
    rw [hpres (src i) hsrc_nz, hc.src_eq i]
  · by_cases hx : c r ≠ 0
    · rw [hpres r hx]
      refine Submodule.span_le.mpr ?_ (hc.mem_span hr)
      rintro _ ⟨u, hu, rfl⟩
      by_cases hu0 : c u = 0
      · rw [hu0]; exact SetLike.mem_coe.mpr (Submodule.zero_mem _)
      · rw [← hpres u hu0]; exact Submodule.subset_span ⟨u, hu, rfl⟩
    · rw [hc'_eq r]; split_ifs
      exact Submodule.subset_span ⟨_, (hne r (hnsrc hx)).some_mem, rfl⟩

private theorem reflTransGen_total_of_functional {α : Type*} {P : α → Prop} {f : α → α}
    {x u v : α} (hu : ReflTransGen (fun a b ↦ P a ∧ b = f a) x u)
    (hv : ReflTransGen (fun a b ↦ P a ∧ b = f a) x v) :
    ReflTransGen (fun a b ↦ P a ∧ b = f a) u v ∨
      ReflTransGen (fun a b ↦ P a ∧ b = f a) v u := by
  let step : α → α → Prop := fun a b ↦ P a ∧ b = f a
  have hto_nat : ∀ {y : α}, ReflTransGen step x y →
      ∃ n : ℕ, (∀ i < n, P (f^[i] x)) ∧ f^[n] x = y := by
    intro y hy
    induction hy with
    | refl => exact ⟨0, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, hP, rfl⟩ := ih
      refine ⟨n + 1, fun i hi ↦ ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact hP i hlt
        · exact hbc.1
      · rw [Function.iterate_succ_apply', hbc.2]
  have hof_nat : ∀ (a : α) (d : ℕ), (∀ i < d, P (f^[i] a)) → ReflTransGen step a (f^[d] a) := by
    intro a d
    induction d with
    | zero => intro _; exact .refl
    | succ d ih =>
      intro hP
      have h1 : ReflTransGen step a (f^[d] a) := ih fun i hi ↦ hP i (Nat.lt_succ_of_lt hi)
      rw [Function.iterate_succ_apply']
      exact h1.tail ⟨hP d (Nat.lt_succ_self d), rfl⟩
  obtain ⟨n, hPn, rfl⟩ := hto_nat hu
  obtain ⟨m, hPm, rfl⟩ := hto_nat hv
  rcases le_total n m with hnm | hmn
  · left
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [add_comm, Function.iterate_add_apply]
    refine hof_nat (f^[n] x) d fun i hi ↦ ?_
    rw [← Function.iterate_add_apply]
    exact hPm (i + n) (by omega)
  · right
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [add_comm, Function.iterate_add_apply]
    refine hof_nat (f^[m] x) d fun i hi ↦ ?_
    rw [← Function.iterate_add_apply]
    exact hPn (i + m) (by omega)

private theorem exists_linearCode_single_target [Finite R] {D : _root_.Digraph R}
    (hacyc : D.IsAcyclic) {k : ℕ} {F : Type*} [Semiring F]
    {W B : Set R} {t : R} {c₀ : R → Fin k → F}
    (htW : t ∈ W) (hWstep : ∀ w ∈ W, w ≠ t → ∃ u ∈ W, D.Adj w u)
    (hBstep : ∀ b ∈ B, ∃ w ∈ W, D.Adj b w)
    (hBspan : allOnesVec F k ∈ Submodule.span F (c₀ '' B)) :
    ∃ cW : R → Fin k → F, cW t = allOnesVec F k ∧ (∀ r ∉ W, cW r = 0) ∧
      ∀ r ∈ W, ∃ (S_B : Finset R) (a_B : R → F), (∀ b ∈ S_B, b ∈ B ∧ D.Adj b r) ∧
        (∃ (S_W : Finset R), (∀ u ∈ S_W, u ∈ W ∧ D.Adj u r) ∧
          cW r = (∑ b ∈ S_B, a_B b • c₀ b) + ∑ u ∈ S_W, cW u) := by
  classical
  have hwf_rev : WellFounded (TransGen D.reverse.Adj) := by
    have : IsTrans R (TransGen D.reverse.Adj) := ⟨fun _ _ _ h₁ h₂ ↦ h₁.trans h₂⟩
    have : Std.Irrefl (TransGen D.reverse.Adj) := ⟨hacyc.reverse⟩
    exact Finite.wellFounded_of_trans_of_irrefl (TransGen D.reverse.Adj)
  let stepFn : R → R := fun w ↦
    if hw : w ∈ W ∧ w ≠ t then (hWstep w hw.1 hw.2).choose else w
  let stepRel : R → R → Prop := fun a b ↦ (a ∈ W ∧ a ≠ t) ∧ b = stepFn a
  have hstep_mem : ∀ {w : R}, w ∈ W → w ≠ t → stepFn w ∈ W ∧ D.Adj w (stepFn w) := by
    intro w hw hne
    dsimp only [stepFn]
    split_ifs with h1
    · exact (hWstep w hw hne).choose_spec
    · exact (h1 ⟨hw, hne⟩).elim
  have hstep_adj : ∀ {a b : R}, stepRel a b → D.Adj a b := by
    rintro a b ⟨h, rfl⟩
    exact (hstep_mem h.1 h.2).2
  have hreach_t : ∀ w ∈ W, ReflTransGen stepRel w t := by
    intro w hw
    induction w using hwf_rev.induction with
    | h x ih =>
      by_cases hxt : x = t
      · subst hxt; exact .refl
      · have hs := hstep_mem hw hxt
        have hstep_rel : stepRel x (stepFn x) := ⟨⟨hw, hxt⟩, rfl⟩
        exact .head hstep_rel (ih (stepFn x) (.single hs.2) hs.1)
  have hstep_reflTrans : ∀ {x y : R}, ReflTransGen stepRel x y → ReflTransGen D.Adj x y := by
    intro x y h; induction h with
    | refl => exact .refl
    | tail _ hxy ih => exact ih.tail (hstep_adj hxy)
  obtain ⟨a, Bfin, hBsub, _, ha_sum⟩ :=
    (Submodule.mem_span_iff_exists_finset_subset (R := F) (s := c₀ '' B)).mp hBspan
  have hBmap : ∀ x ∈ Bfin, ∃ b ∈ B, c₀ b = x := fun x hx ↦ hBsub hx
  let initVec : Bfin → R := fun x ↦ (hBmap x.1 x.2).choose
  have hinit_mem : ∀ x : Bfin, initVec x ∈ B := fun x ↦ (hBmap x.1 x.2).choose_spec.1
  have hinit_val : ∀ x : Bfin, c₀ (initVec x) = x.1 := fun x ↦ (hBmap x.1 x.2).choose_spec.2
  let initW : Bfin → R := fun x ↦ (hBstep (initVec x) (hinit_mem x)).choose
  have hinitW_mem : ∀ x : Bfin, initW x ∈ W :=
    fun x ↦ (hBstep (initVec x) (hinit_mem x)).choose_spec.1
  have hinitW_adj : ∀ x : Bfin, D.Adj (initVec x) (initW x) :=
    fun x ↦ (hBstep (initVec x) (hinit_mem x)).choose_spec.2
  let cW : R → Fin k → F := fun r ↦
    if r ∈ W then ∑ x : Bfin with ReflTransGen stepRel (initW x) r, a x.1 • x.1 else 0
  refine ⟨cW, ?_, fun r hr ↦ by dsimp only [cW]; simp [hr], fun r hr ↦ ?_⟩
  · dsimp only [cW]; split_ifs
    calc
      ∑ x : Bfin with ReflTransGen stepRel (initW x) t, a x.1 • x.1
        = ∑ x : Bfin, a x.1 • x.1 := by
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext x; simp [hreach_t (initW x) (hinitW_mem x)]
      _ = ∑ x ∈ Bfin, a x • x := Finset.sum_attach Bfin (fun x ↦ a x • x)
      _ = allOnesVec F k := ha_sum
  · let SB_x : Finset Bfin := Finset.univ.filter fun x ↦ initW x = r
    let SB_elts : Set R := Set.range (fun x : SB_x ↦ initVec x.1)
    have hSB_fin : SB_elts.Finite := Set.finite_range _
    let SB := hSB_fin.toFinset
    let aB : R → F := fun b ↦ ∑ x ∈ SB_x with initVec x = b, a x.1
    have hW_fin : (W ∩ {u | u ≠ t ∧ stepFn u = r}).Finite := Set.toFinite _
    let SW := hW_fin.toFinset
    refine ⟨SB, aB, fun b hb ↦ ?_, SW, fun u hu ↦ ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset] at hb
      obtain ⟨x, rfl⟩ := hb
      have hx : initW x.1 = r := (Finset.mem_filter.mp x.2).2
      exact ⟨hinit_mem x.1, hx ▸ hinitW_adj x.1⟩
    · rw [Set.Finite.mem_toFinset] at hu
      exact ⟨hu.1, hu.2.2 ▸ (hstep_mem hu.1 hu.2.1).2⟩
    · have hsum_B : ∑ b ∈ SB, aB b • c₀ b = ∑ x ∈ SB_x, a x.1 • x.1 := by
        simp only [aB, Finset.sum_smul, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.sum_eq_single (initVec x)]
        · simp [hinit_val x]
        · intro b _ hne; simp [hne.symm]
        · intro hmem
          exfalso; apply hmem
          rw [Set.Finite.mem_toFinset]
          exact ⟨⟨x, hx⟩, rfl⟩
      have hsum_W : ∑ u ∈ SW, cW u =
          ∑ x : Bfin, ∑ u ∈ SW with ReflTransGen stepRel (initW x) u, a x.1 • x.1 := by
        have h1 : ∑ u ∈ SW, cW u =
            ∑ u ∈ SW, ∑ x : Bfin, if ReflTransGen stepRel (initW x) u then a x.1 • x.1 else 0 := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have huW : u ∈ W := (hW_fin.mem_toFinset.mp hu).1
          have hcWu : cW u = ∑ x : Bfin with ReflTransGen stepRel (initW x) u, a x.1 • x.1 := by
            dsimp only [cW]; split_ifs; rfl
          rw [hcWu, Finset.sum_filter]
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_filter]
      have hcW_r : cW r = ∑ x : Bfin with ReflTransGen stepRel (initW x) r, a x.1 • x.1 := by
        dsimp only [cW]; split_ifs; rfl
      have hsplit_rhs :
          (∑ x : Bfin, ∑ u ∈ SW with ReflTransGen stepRel (initW x) u, a x.1 • x.1) =
            (∑ x : Bfin with initW x = r,
              ∑ u ∈ SW with ReflTransGen stepRel (initW x) u, a x.1 • x.1) +
            (∑ x : Bfin with ¬ initW x = r,
              ∑ u ∈ SW with ReflTransGen stepRel (initW x) u, a x.1 • x.1) :=
        (Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset Bfin) (fun x ↦ initW x = r) _).symm
      rw [hcW_r, hsum_B, hsum_W, hsplit_rhs]
      have hsplit1 :
          (Finset.univ.filter fun x : Bfin ↦ ReflTransGen stepRel (initW x) r) =
            SB_x ∪ (Finset.univ.filter fun x : Bfin ↦
              initW x ≠ r ∧ ReflTransGen stepRel (initW x) r) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, SB_x]
        constructor
        · intro hrx; by_cases hEq : initW x = r <;> [exact .inl hEq; exact .inr ⟨hEq, hrx⟩]
        · rintro (rfl | ⟨_, hrx⟩)
          · exact .refl
          · exact hrx
      have hdisj : Disjoint SB_x (Finset.univ.filter fun x : Bfin ↦
          initW x ≠ r ∧ ReflTransGen stepRel (initW x) r) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        exact (Finset.mem_filter.mp hx₂).2.1 (Finset.mem_filter.mp hx₁).2
      rw [hsplit1, Finset.sum_union hdisj]
      have hSB_sub :
          (∑ x ∈ SB_x, ∑ u ∈ SW with ReflTransGen stepRel (initW x) u, a x.1 • x.1) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hxr : initW x = r := (Finset.mem_filter.mp hx).2
        have hempty : (SW.filter fun u ↦ ReflTransGen stepRel (initW x) u) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro u huSW hxu
          obtain ⟨huW, hut, hur⟩ := hW_fin.mem_toFinset.mp huSW
          have hu_step : stepRel u r := ⟨⟨huW, hut⟩, hur.symm⟩
          rw [hxr] at hxu
          exact hacyc r (TransGen.tail' (hstep_reflTrans hxu) (hstep_adj hu_step))
        rw [hempty, Finset.sum_empty]
      rw [hSB_sub, zero_add, Finset.sum_filter]
      congr 1
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr (M := Fin k → F) rfl fun x _ ↦ ?_
      have hSW_card :
          (SW.filter fun u ↦ ReflTransGen stepRel (initW x) u).card =
            if initW x ≠ r ∧ ReflTransGen stepRel (initW x) r then 1 else 0 := by
        split_ifs with hx
        · rw [Finset.card_eq_one]
          rcases hx with ⟨hne, hrx⟩
          obtain ⟨u, hxu, hur⟩ :=
            (ReflTransGen.cases_tail hrx).elim (fun h ↦ (hne h.symm).elim) id
          have hne_u : u ∈ SW := by
            rw [Set.Finite.mem_toFinset]
            exact ⟨hur.1.1, hur.1.2, hur.2.symm⟩
          refine ⟨u, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_filter.mpr ⟨hne_u, hxu⟩,
            fun v hv ↦ ?_⟩⟩
          obtain ⟨hvSW, hxv⟩ := Finset.mem_filter.mp hv
          obtain ⟨hvW, hvt, hvr⟩ := hW_fin.mem_toFinset.mp hvSW
          have hv_step : stepRel v r := ⟨⟨hvW, hvt⟩, hvr.symm⟩
          rcases reflTransGen_total_of_functional hxu hxv with huv | hvu
          · rcases reflTransGen_iff_eq_or_transGen.mp huv with rfl | huv'
            · rfl
            · obtain ⟨z, huz, hzv⟩ := TransGen.head'_iff.mp huv'
              obtain ⟨_, rfl⟩ := huz
              rw [← hur.2] at hzv
              exact (hacyc r (TransGen.tail' (hstep_reflTrans hzv) (hstep_adj hv_step))).elim
          · rcases reflTransGen_iff_eq_or_transGen.mp hvu with rfl | hvu'
            · rfl
            · obtain ⟨z, hvz, hzu⟩ := TransGen.head'_iff.mp hvu'
              obtain ⟨_, rfl⟩ := hvz
              rw [hvr] at hzu
              exact (hacyc r (TransGen.tail' (hstep_reflTrans hzu) (hstep_adj hur))).elim
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro u huSW hxu
          obtain ⟨huW, hut, hur⟩ := hW_fin.mem_toFinset.mp huSW
          have hu_step : stepRel u r := ⟨⟨huW, hut⟩, hur.symm⟩
          have hrx : ReflTransGen stepRel (initW x) r := hxu.tail hu_step
          apply hx
          refine ⟨fun heq ↦ ?_, hrx⟩
          rw [heq] at hxu
          exact hacyc r (TransGen.tail' (hstep_reflTrans hxu) (hstep_adj hu_step))
      rw [Finset.sum_const, nsmul_eq_mul, hSW_card]
      by_cases hne' : initW x ≠ r <;> simp [hne']

/-- **Target linear extension**: in a finite acyclic digraph `D`, a partial linear code `c₀` on
an ancestor-closed subset `U` containing `Set.range src` extends to a linear solution for
`term : Fin n → R` whenever pairwise-disjoint downstream regions `W j` reach `term j` from
boundary sets `B j ⊆ U` spanning `allOnesVec F k`. -/
theorem exists_linearCode_extend_targets [Finite R] {D : _root_.Digraph R} (hacyc : D.IsAcyclic)
    {k n : ℕ} {src : Fin k → R} {term : Fin n → R} {F : Type*} [Semiring F]
    {U : Set R} (hsrcU : Set.range src ⊆ U)
    (hanc : ∀ r ∈ U, D.inNeighborSet r ⊆ U)
    {c₀ : R → Fin k → F}
    (hc₀_src : ∀ i : Fin k, c₀ (src i) = basisVec F i)
    (hc₀_span : ∀ r ∈ U, r ∉ Set.range src → c₀ r ∈ Submodule.span F (c₀ '' D.inNeighborSet r))
    {W B : Fin n → Set R}
    (hBU : ∀ j : Fin n, B j ⊆ U)
    (hWU : ∀ j : Fin n, Disjoint (W j) U)
    (hWdisj : Pairwise fun j₁ j₂ ↦ Disjoint (W j₁) (W j₂))
    (htermW : ∀ j : Fin n, term j ∈ W j)
    (hWstep : ∀ j : Fin n, ∀ w ∈ W j, w ≠ term j → ∃ u ∈ W j, D.Adj w u)
    (hBstep : ∀ j : Fin n, ∀ b ∈ B j, ∃ w ∈ W j, D.Adj b w)
    (hBspan : ∀ j : Fin n, allOnesVec F k ∈ Submodule.span F (c₀ '' B j)) :
    ∃ c : R → Fin k → F, IsLinearSolution D src term F c ∧ ∀ r ∈ U, c r = c₀ r := by
  classical
  have hcomp : ∀ j : Fin n, ∃ cW : R → Fin k → F, cW (term j) = allOnesVec F k ∧
      (∀ r ∉ W j, cW r = 0) ∧
      ∀ r ∈ W j, ∃ (S_B : Finset R) (a_B : R → F), (∀ b ∈ S_B, b ∈ B j ∧ D.Adj b r) ∧
        (∃ (S_W : Finset R), (∀ u ∈ S_W, u ∈ W j ∧ D.Adj u r) ∧
          cW r = (∑ b ∈ S_B, a_B b • c₀ b) + ∑ u ∈ S_W, cW u) :=
    fun j ↦ exists_linearCode_single_target hacyc (htermW j) (hWstep j) (hBstep j) (hBspan j)
  let cW : Fin n → R → Fin k → F := fun j ↦ (hcomp j).choose
  let c : R → Fin k → F := fun r ↦
    if hrU : r ∈ U then c₀ r else if hW : ∃ j : Fin n, r ∈ W j then cW hW.choose r else 0
  have hc_U : ∀ {r}, r ∈ U → c r = c₀ r := by
    intro r hrU; dsimp only [c]; split_ifs; rfl
  have hc_W : ∀ {j : Fin n} {r}, r ∈ W j → c r = cW j r := by
    intro j r hrW
    have hrU : r ∉ U := (Set.disjoint_left.mp (hWU j)) hrW
    dsimp only [c]
    split_ifs with h1
    · congr 1
      by_contra hne
      exact (Set.disjoint_left.mp (hWdisj hne)) (a := r) h1.choose_spec hrW
    · exact (h1 ⟨j, hrW⟩).elim
  refine ⟨c, ⟨⟨fun i ↦ ?_, fun r hr_non ↦ ?_⟩, fun j ↦ ?_⟩, fun _ hrU ↦ hc_U hrU⟩
  · rw [hc_U (hsrcU ⟨i, rfl⟩), hc₀_src i]
  · by_cases hrU : r ∈ U
    · rw [hc_U hrU]
      have himg : c₀ '' D.inNeighborSet r = c '' D.inNeighborSet r := by
        refine Set.image_congr fun u hu ↦ (hc_U (hanc r hrU hu)).symm
      rw [← himg]
      exact hc₀_span r hrU hr_non
    · by_cases hrW : ∃ j : Fin n, r ∈ W j
      · obtain ⟨j, hj⟩ := hrW
        rw [hc_W hj]
        obtain ⟨SB, aB, hSB, SW, hSW, hsum⟩ := (hcomp j).choose_spec.2.2 r hj
        change cW j r = (∑ b ∈ SB, aB b • c₀ b) + ∑ u ∈ SW, cW j u at hsum
        rw [hsum]
        refine Submodule.add_mem _ (Submodule.sum_mem _ fun b hb ↦ ?_)
          (Submodule.sum_mem _ fun u hu ↦ ?_)
        · obtain ⟨hbB, hbadj⟩ := hSB b hb
          have hc_b : c b = c₀ b := hc_U (hBU j hbB)
          rw [← hc_b]
          exact Submodule.smul_mem _ (aB b) (Submodule.subset_span ⟨b, hbadj, rfl⟩)
        · obtain ⟨huW, huadj⟩ := hSW u hu
          have hc_u : c u = cW j u := hc_W huW
          rw [← hc_u]
          exact Submodule.subset_span ⟨u, huadj, rfl⟩
      · have hzero : c r = 0 := by dsimp only [c]; split_ifs; rfl
        rw [hzero]
        exact Submodule.zero_mem _
  · rw [hc_W (htermW j)]
    exact (hcomp j).choose_spec.1

/-- **Single-terminal bottleneck feasibility**: in a finite acyclic digraph `D` where every
`src i` is a source vertex (`Injective src`) and reaches `q`, `(D, src, fun _ : Fin 1 ↦ q)` is
feasible over every semiring `F`. -/
theorem isFeasibleOver_singleton_of_forall_reflTransGen [Finite R] {D : _root_.Digraph R}
    (hacyc : D.IsAcyclic) {k : ℕ} {src : Fin k → R} (hinj : Injective src)
    (hsrc : ∀ i : Fin k, D.IsSource (src i)) (q : R)
    (hq : ∀ i : Fin k, ReflTransGen D.Adj (src i) q) (F : Type*) [Semiring F] :
    IsFeasibleOver D src (fun _ : Fin 1 ↦ q) F := by
  classical
  rcases eq_or_ne k 0 with rfl | hk
  · refine ⟨fun _ ↦ 0, ⟨fun i ↦ Fin.elim0 i, fun _ _ ↦ Submodule.zero_mem _⟩, fun _ ↦ ?_⟩
    ext i; exact Fin.elim0 i
  · by_cases hq_src : q ∈ Set.range src
    · obtain ⟨i₀, hi₀⟩ := hq_src
      have hk1 : k = 1 := by
        by_contra hk_ne
        have hk2 : 2 ≤ k := by omega
        let j : Fin k := if i₀.1 = 0 then ⟨1, hk2⟩ else ⟨0, Nat.pos_of_ne_zero hk⟩
        have hj_ne : j ≠ i₀ := by
          intro h
          by_cases h0 : i₀.1 = 0
          · have h1 : (1 : ℕ) = i₀.1 := by simpa [j, h0] using congrArg Fin.val h
            omega
          · have h1 : (0 : ℕ) = i₀.1 := by simpa [j, h0] using congrArg Fin.val h
            exact h0 h1.symm
        have heq := (hsrc i₀).eq_of_reflTransGen (hi₀.symm ▸ hq j)
        exact hj_ne (hinj heq)
      subst hk1
      let c : R → Fin 1 → F := fun r ↦
        if hr : ∃ i : Fin 1, r = src i then basisVec F hr.choose else 0
      refine ⟨c, ⟨fun i ↦ ?_, fun r hr ↦ ?_⟩, fun _ ↦ ?_⟩
      · dsimp only [c]
        split_ifs with hex
        · rw [hinj hex.choose_spec.symm]
        · exact (hex ⟨i, rfl⟩).elim
      · dsimp only [c]
        split_ifs with hex
        · obtain ⟨i, rfl⟩ := hex
          exact (hr ⟨i, rfl⟩).elim
        · exact Submodule.zero_mem _
      · dsimp only [c]
        split_ifs with hex
        · fin_cases i₀
          have h0 : hex.choose = 0 := Subsingleton.elim _ _
          rw [h0]; ext x; fin_cases x; simp
        · exact (hex ⟨i₀, hi₀.symm⟩).elim
    · let U : Set R := Set.range src
      let W : Fin 1 → Set R := fun _ ↦ {r | r ∉ U ∧ ReflTransGen D.Adj r q}
      let B : Fin 1 → Set R := fun _ ↦ Set.range src
      let c₀ : R → Fin k → F := fun r ↦
        if hr : ∃ i : Fin k, r = src i then basisVec F hr.choose else 0
      have hc₀_src : ∀ i : Fin k, c₀ (src i) = basisVec F i := by
        intro i; dsimp only [c₀]
        split_ifs with hex
        · rw [hinj hex.choose_spec.symm]
        · exact (hex ⟨i, rfl⟩).elim
      have hanc : ∀ r ∈ U, D.inNeighborSet r ⊆ U := by
        rintro _ ⟨i, rfl⟩ u hu
        exact ((hsrc i).not_adj u (mem_inNeighborSet_iff.mp hu)).elim
      have hWstep : ∀ j : Fin 1, ∀ w ∈ W j, w ≠ q → ∃ u ∈ W j, D.Adj w u := by
        rintro _ w ⟨hwU, hwq⟩ hne
        obtain ⟨u, hwu, huq⟩ := ReflTransGen.cases_head hwq |>.elim (fun heq ↦ (hne heq).elim) id
        refine ⟨u, ⟨?_, huq⟩, hwu⟩
        rintro ⟨i, rfl⟩
        exact (hsrc i).not_adj w hwu
      have hBstep : ∀ j : Fin 1, ∀ b ∈ B j, ∃ w ∈ W j, D.Adj b w := by
        rintro _ _ ⟨i, rfl⟩
        have hne : src i ≠ q := fun heq ↦ hq_src ⟨i, heq⟩
        obtain ⟨w, hsw, hwq⟩ :=
          ReflTransGen.cases_head (hq i) |>.elim (fun heq ↦ (hne heq).elim) id
        refine ⟨w, ⟨?_, hwq⟩, hsw⟩
        rintro ⟨i', rfl⟩
        exact (hsrc i').not_adj (src i) hsw
      have hBspan : ∀ j : Fin 1, allOnesVec F k ∈ Submodule.span F (c₀ '' B j) := by
        intro _
        rw [allOnesVec_eq_sum_basisVec]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        exact Submodule.subset_span ⟨src i, ⟨i, rfl⟩, hc₀_src i⟩
      obtain ⟨c, hc, _⟩ := exists_linearCode_extend_targets hacyc (term := fun _ : Fin 1 ↦ q)
        (U := U) (W := W) (B := B) (fun _ hx ↦ hx) hanc hc₀_src (fun _ hr hrn ↦ (hrn hr).elim)
        (fun _ _ hx ↦ hx) (fun _ ↦ Set.disjoint_left.mpr fun _ h ↦ h.1)
        (fun j₁ j₂ h ↦ (h (Subsingleton.elim j₁ j₂)).elim)
        (fun _ ↦ ⟨hq_src, .refl⟩) hWstep hBstep hBspan
      exact ⟨c, hc⟩

/-- **Downstream all-ones extension**: if `c` is a linear code on an acyclic digraph `D` where
every `src i` is a source vertex and `c q = allOnesVec F k`, overwriting every vertex reachable
from `q` with `allOnesVec F k` yields a linear code on `D` that equals `allOnesVec F k` on all
vertices reachable from `q`. -/
theorem IsLinearCode.downstreamExtend_allOnes {D : _root_.Digraph R} (hacyc : D.IsAcyclic)
    {k : ℕ} {src : Fin k → R} (hsrc : ∀ i : Fin k, D.IsSource (src i))
    {F : Type*} [Semiring F] {c : R → Fin k → F} (hc : IsLinearCode D src F c)
    {q : R} (hq : c q = allOnesVec F k) :
    ∃ c' : R → Fin k → F, IsLinearCode D src F c' ∧
      ∀ r : R, ReflTransGen D.Adj q r → c' r = allOnesVec F k := by
  classical
  let c' : R → Fin k → F := fun r ↦ if ReflTransGen D.Adj q r then allOnesVec F k else c r
  refine ⟨c', ⟨fun i ↦ ?_, fun r hr ↦ ?_⟩, fun r hr ↦ by dsimp only [c']; split_ifs; rfl⟩
  · dsimp only [c']
    split_ifs with hqi
    · obtain rfl : q = src i := (hsrc i).eq_of_reflTransGen hqi
      rw [← hq, hc.src_eq i]
    · exact hc.src_eq i
  · by_cases hqr : ReflTransGen D.Adj q r
    · rcases reflTransGen_iff_eq_or_transGen.mp hqr with hqr_eq | hqr_pos
      · cases hqr_eq
        have himg : c '' D.inNeighborSet q = c' '' D.inNeighborSet q := by
          refine Set.image_congr fun u hu ↦ ?_
          have hnot : ¬ ReflTransGen D.Adj q u := fun hqu ↦
            hacyc q (TransGen.tail' hqu (mem_inNeighborSet_iff.mp hu))
          dsimp only [c']; split_ifs; rfl
        have hc'q : c' q = allOnesVec F k := by dsimp only [c']; split_ifs; rfl
        rw [hc'q, ← hq, ← himg]
        exact hc.mem_span hr
      · obtain ⟨u, hqu, hur⟩ := TransGen.tail'_iff.mp hqr_pos
        have hc'r : c' r = c' u := by
          dsimp only [c']
          split_ifs
          rfl
        rw [hc'r]
        exact Submodule.subset_span ⟨u, mem_inNeighborSet_iff.mpr hur, rfl⟩
    · have hc'r : c' r = c r := by dsimp only [c']; split_ifs; rfl
      have himg : c '' D.inNeighborSet r = c' '' D.inNeighborSet r := by
        refine Set.image_congr fun u hu ↦ ?_
        have hnot : ¬ ReflTransGen D.Adj q u :=
          fun hqu ↦ hqr (hqu.tail (mem_inNeighborSet_iff.mp hu))
        dsimp only [c']; split_ifs; rfl
      rw [hc'r, ← himg]
      exact hc.mem_span hr

end ZeroElimination

end PaperLib.Digraph

/-! ### 3. Local Coding, Reachability Necessity, and Witness Sum Networks -/

namespace PaperLib.InformationTheory

open Finset Function Relation

section SumNetworkCoding

variable {V : Type*} {E : Type*} {k n : ℕ}

/-- **Local coding characterization**: over a finite link set, a family `c` is a linear code on `N`
if and only if source links carry standard basis vectors and every non-source link is a finite
linear combination of its incoming links. -/
theorem SumNetwork.isLinearCode_iff_exists_localCoeff [Fintype E] [DecidableEq V]
    {N : SumNetwork V E k n} {F : Type*} [Semiring F] {c : SumLink E k n → Fin k → F} :
    N.IsLinearCode F c ↔ (∀ i : Fin k, c (.source i) = basisVec F i) ∧
      ∀ l : SumLink E k n, ¬ l.IsSource →
        ∃ β : SumLink E k n → F, c l = ∑ l' ∈ N.inLinks l, β l' • c l' := by
  classical
  rw [SumNetwork.isLinearCode_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun l _ ↦ ?_
  rw [← N.coe_inLinks l]
  have himg : c '' (N.inLinks l : Set (SumLink E k n)) =
      ((N.inLinks l).image c : Finset (Fin k → F)) := Finset.coe_image.symm
  rw [himg, Submodule.mem_span_finset]
  constructor
  · rintro ⟨f, _, hf⟩
    have hex : ∀ v ∈ (N.inLinks l).image c, ∃ l' ∈ N.inLinks l, c l' = v := fun v hv ↦
      Finset.mem_image.mp hv
    let rep : (Fin k → F) → SumLink E k n := fun v ↦
      if hv : v ∈ (N.inLinks l).image c then (hex v hv).choose else l
    have hrep_mem : ∀ {v}, v ∈ (N.inLinks l).image c → rep v ∈ N.inLinks l := by
      intro v hv; dsimp only [rep]; split_ifs; exact (hex v hv).choose_spec.1
    have hrep_val : ∀ {v}, v ∈ (N.inLinks l).image c → c (rep v) = v := by
      intro v hv; dsimp only [rep]; split_ifs; exact (hex v hv).choose_spec.2
    refine ⟨fun l' ↦ if l' = rep (c l') then f (c l') else 0, ?_⟩
    rw [← hf]
    have hsum_fib : ∑ l' ∈ N.inLinks l, (if l' = rep (c l') then f (c l') else 0) • c l' =
        ∑ v ∈ (N.inLinks l).image c,
          ∑ l' ∈ (N.inLinks l).filter (fun u ↦ c u = v),
            (if l' = rep (c l') then f (c l') else 0) • c l' := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext u; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun hu ↦ ⟨c u, ⟨u, hu, rfl⟩, hu, rfl⟩, fun ⟨_, _, hu, _⟩ ↦ hu⟩
      · intro v₁ _ v₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u hu₁ hu₂
        exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
    rw [hsum_fib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.sum_eq_single (rep v)]
    · have hcv : c (rep v) = v := hrep_val hv
      simp [hcv]
    · intro l' hl' hne
      have hif : l' ≠ rep (c l') := by
        intro heq; apply hne
        have hcl : c l' = v := (Finset.mem_filter.mp hl').2
        rw [heq, hcl]
      simp [hif]
    · intro hnot
      exfalso; apply hnot
      exact Finset.mem_filter.mpr ⟨hrep_mem hv, hrep_val hv⟩
  · rintro ⟨β, hβ⟩
    let f : (Fin k → F) → F := fun v ↦ ∑ l' ∈ (N.inLinks l).filter (fun u ↦ c u = v), β l'
    refine ⟨f, ?_, ?_⟩
    · intro v hv
      rw [Finset.mem_coe, Finset.mem_image]
      by_contra hnone
      have hf0 : f v = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        exfalso; apply hnone
        exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
      exact (Function.mem_support.mp hv) hf0
    · rw [hβ]
      simp only [f, Finset.sum_smul]
      have hrewrite :
          ∑ x ∈ (N.inLinks l).image c, ∑ i ∈ (N.inLinks l).filter (fun u ↦ c u = x), β i • x =
          ∑ x ∈ (N.inLinks l).image c, ∑ i ∈ (N.inLinks l).filter (fun u ↦ c u = x), β i • c i := by
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2]
      rw [hrewrite, ← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext u; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hu, _⟩ ↦ hu, fun hu ↦ ⟨c u, ⟨u, hu, rfl⟩, hu, rfl⟩⟩
      · intro v₁ _ v₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u hu₁ hu₂
        exact hne ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)

/-- Every sum network admits a linear code over any semiring `F` by assigning `basisVec F i` to
source links and `0` to all non-source links. -/
theorem SumNetwork.exists_isLinearCode (N : SumNetwork V E k n) (F : Type*) [Semiring F] :
    ∃ c : SumLink E k n → Fin k → F, N.IsLinearCode F c := by
  refine ⟨fun l ↦ match l with | .source i => basisVec F i | _ => 0, ⟨fun _ ↦ rfl, fun l hl ↦ ?_⟩⟩
  cases l with
  | source i => exact (hl trivial).elim
  | real _ => exact Submodule.zero_mem _
  | terminal _ => exact Submodule.zero_mem _

/-- Message symbol transmitted along link `l` under global encoding vector family `c` and source
message tuple `X : Fin k → F`. -/
@[expose] def SumNetwork.evalMessage {F : Type*} [Semiring F] (c : SumLink E k n → Fin k → F)
    (X : Fin k → F) (l : SumLink E k n) : F :=
  ∑ i : Fin k, c l i * X i

lemma SumNetwork.evalMessage_def {F : Type*} [Semiring F] (c : SumLink E k n → Fin k → F)
    (X : Fin k → F) (l : SumLink E k n) :
    SumNetwork.evalMessage c X l = ∑ i : Fin k, c l i * X i := rfl

theorem SumNetwork.evalMessage_source {N : SumNetwork V E k n} {F : Type*} [Semiring F]
    {c : SumLink E k n → Fin k → F} (hc : N.IsLinearCode F c) (X : Fin k → F) (i : Fin k) :
    SumNetwork.evalMessage c X (.source i) = X i := by
  simp [SumNetwork.evalMessage_def, hc.source_eq i, basisVec_apply]

theorem SumNetwork.evalMessage_terminal {N : SumNetwork V E k n} {F : Type*} [Semiring F]
    {c : SumLink E k n → Fin k → F} (hc : N.IsLinearSolution F c) (X : Fin k → F) (j : Fin n) :
    SumNetwork.evalMessage c X (.terminal j) = ∑ i : Fin k, X i := by
  simp [SumNetwork.evalMessage_def, hc.terminal_eq j]

theorem SumNetwork.evalMessage_eq_sum_localCoeff {N : SumNetwork V E k n} [Fintype E]
    [DecidableEq V] {F : Type*} [Semiring F] {c : SumLink E k n → Fin k → F} (X : Fin k → F)
    {l : SumLink E k n} {β : SumLink E k n → F}
    (hβ : c l = ∑ l' ∈ N.inLinks l, β l' • c l') :
    SumNetwork.evalMessage c X l =
      ∑ l' ∈ N.inLinks l, β l' * SumNetwork.evalMessage c X l' := by
  simp only [SumNetwork.evalMessage_def, hβ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, mul_assoc, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Source-to-terminal reachability necessity**: in a finite acyclic sum network solvable over a
nontrivial semiring `F`, every source link reaches every terminal link in `N.linkDigraph`. -/
theorem SumNetwork.IsAcyclic.reflTransGen_linkDigraph_of_isSolvableOver [Finite E]
    {N : SumNetwork V E k n} (hacyc : N.IsAcyclic) {F : Type*} [Semiring F] [Nontrivial F]
    (hsol : N.IsSolvableOver F) (i : Fin k) (j : Fin n) :
    ReflTransGen N.linkDigraph.Adj (.source i) (.terminal j) := by
  classical
  obtain ⟨c, hc⟩ := hsol
  have hwf := hacyc.wellFounded_transGen_linkDigraph
  have hzero : ∀ l : SumLink E k n, ¬ ReflTransGen N.linkDigraph.Adj (.source i) l → c l i = 0 := by
    intro l
    induction l using hwf.induction with
    | h u ih =>
      intro hnot
      cases u with
      | source i' =>
        have hne : i' ≠ i := fun h ↦ hnot (h ▸ .refl)
        rw [hc.isLinearCode.source_eq i', basisVec_apply]
        split_ifs with h
        · exact (hne h.symm).elim
        · rfl
      | real e =>
        have hmem : c (.real e) ∈ Submodule.span F (c '' N.inLinkSet (.real e)) :=
          hc.isLinearCode.mem_span (l := .real e) (by simp)
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
          (fun a _ _ ha ↦ by simp [ha]) hmem
        rintro _ ⟨u', hu', rfl⟩
        refine ih u' (.single ((N.mem_inLinkSet_iff).mp hu')) fun hreach ↦ ?_
        exact hnot (hreach.tail ((N.mem_inLinkSet_iff).mp hu'))
      | terminal j' =>
        have hmem : c (.terminal j') ∈ Submodule.span F (c '' N.inLinkSet (.terminal j')) :=
          hc.isLinearCode.mem_span (l := .terminal j') (by simp)
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
          (fun a _ _ ha ↦ by simp [ha]) hmem
        rintro _ ⟨u', hu', rfl⟩
        refine ih u' (.single ((N.mem_inLinkSet_iff).mp hu')) fun hreach ↦ ?_
        exact hnot (hreach.tail ((N.mem_inLinkSet_iff).mp hu'))
  by_contra hnot
  have h1 := congrFun (hc.terminal_eq j) i
  rw [hzero (.terminal j) hnot] at h1
  simp at h1

/-- Single-hub `k`-source, `n`-terminal acyclic sum network on `1` vertex with no internal links. -/
def singleHubNetwork (k n : ℕ) : SumNetwork Unit Empty k n where
  tail e := Empty.elim e
  head e := Empty.elim e
  src _ := ()
  term _ := ()

theorem singleHubNetwork_isAcyclic (k n : ℕ) : (singleHubNetwork k n).IsAcyclic := by
  intro u hu
  induction hu with
  | single h => obtain ⟨e, _⟩ := h; exact Empty.elim e
  | tail _ h _ => obtain ⟨e, _⟩ := h; exact Empty.elim e

theorem singleHubNetwork_isSolvableOver (k n : ℕ) (F : Type*) [Semiring F] :
    (singleHubNetwork k n).IsSolvableOver F := by
  let c : SumLink Empty k n → Fin k → F
    | .source i => basisVec F i
    | .real e => Empty.elim e
    | .terminal _ => allOnesVec F k
  refine ⟨c, ⟨fun _ ↦ rfl, fun l hl ↦ ?_⟩, fun _ ↦ rfl⟩
  cases l with
  | source i => exact (hl trivial).elim
  | real e => exact Empty.elim e
  | terminal j =>
    change allOnesVec F k ∈ Submodule.span F (c '' (singleHubNetwork k n).inLinkSet (.terminal j))
    rw [allOnesVec_eq_sum_basisVec]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    exact Submodule.subset_span ⟨.source i, by simp [singleHubNetwork], rfl⟩

end SumNetworkCoding

/-! ### 4. Basic Region Graph Properties and Realization of Acyclic Digraphs -/

namespace SumNetwork

variable {V : Type*} {E : Type*} {k n : ℕ}

/-- In a basic region decomposition `D`, a region `R : ↥D` is a source region if and only if it has
in-degree `0` in `N.regionGraph D`. -/
theorem IsBasicRegionDecomp.isSource_iff_mem_range_srcRegion
    {N : SumNetwork V E k n} {D : Set (Set (SumLink E k n))} (hB : N.IsBasicRegionDecomp D)
    (R : ↥D) : (N.regionGraph D).IsSource R ↔ R ∈ Set.range (N.srcRegion hB.isRegionDecomp) := by
  constructor
  · intro hsrc
    by_contra hnon
    obtain ⟨R₁, _, _, hadj₁, _⟩ := hB.exists_two_parents hnon
    exact hsrc R₁ hadj₁
  · rintro ⟨i, rfl⟩
    exact N.isSource_regionGraph_srcRegion hB.isRegionDecomp i

end SumNetwork

namespace Digraph

section Realization

universe u

variable {W : Type u}

/-- Realized sum network for an acyclic digraph `H` with no vertex of in-degree `1`,
constructed on vertex type `Bool × W` with source tuple `src : Fin k → W` enumerating
`{w | H.IsSource w}` and terminal tuple `term : Fin n → W`. -/
def realizeSumNetwork (H : _root_.Digraph W) {k n : ℕ}
    (src : Fin k → W) (term : Fin n → W) :
    SumNetwork (Bool × W) ({w : W // ¬ H.IsSource w} ⊕ {p : W × W // H.Adj p.1 p.2}) k n where
  tail
    | .inl w => (false, w.1)
    | .inr p => (true, p.1.1)
  head
    | .inl w => (true, w.1)
    | .inr p => (false, p.1.2)
  src i := (true, src i)
  term j := (true, term j)

theorem realizeSumNetwork_isAcyclic [Finite W] {H : _root_.Digraph W} (hacyc : H.IsAcyclic)
    {k n : ℕ} (src : Fin k → W) (term : Fin n → W) :
    (realizeSumNetwork H src term).IsAcyclic := by
  classical
  have : Fintype W := Fintype.ofFinite W
  obtain ⟨π, hπ⟩ := _root_.Digraph.isAcyclic_iff_exists_equiv_fin.mp hacyc
  rw [SumNetwork.isAcyclic_iff, _root_.Digraph.isAcyclic_iff_exists_linearOrder]
  let rank : Bool × W → ℕ := fun x ↦ 2 * (π x.2).1 + if x.1 then 1 else 0
  refine ⟨LinearOrder.lift' rank ?_, fun u v huv ↦ ?_⟩
  · intro a b hab
    rcases a with ⟨ba, wa⟩; rcases b with ⟨bb, wb⟩
    dsimp only [rank] at hab
    have hwa_wb : (π wa).1 = (π wb).1 := by
      cases ba <;> cases bb <;> simp at hab <;> omega
    have hw : wa = wb := π.injective (Fin.ext hwa_wb)
    subst hw
    cases ba <;> cases bb <;> simp at hab ⊢
  · obtain ⟨e, rfl, rfl⟩ := huv
    cases e with
    | inl w =>
      change rank (false, w.1) < rank (true, w.1)
      simp only [rank, ↓reduceIte, Bool.false_eq_true]
      omega
    | inr p =>
      have hlt : (π p.1.1).1 < (π p.1.2).1 := hπ p.2
      change rank (true, p.1.1) < rank (false, p.1.2)
      simp only [rank, ↓reduceIte, Bool.false_eq_true]
      omega

theorem realizeSumNetwork_hasNonemptyInLinks {H : _root_.Digraph W}
    {k n : ℕ} {src : Fin k → W} (hsrc_surj : ∀ w : W, H.IsSource w → ∃ i : Fin k, src i = w)
    (term : Fin n → W) :
    (realizeSumNetwork H src term).HasNonemptyInLinks := by
  intro l hl
  cases l with
  | source i => exact (hl trivial).elim
  | real e =>
    cases e with
    | inl w =>
      have hw := w.2
      rw [_root_.Digraph.isSource_def] at hw
      push Not at hw
      obtain ⟨u, hu⟩ := hw
      exact ⟨.real (.inr ⟨(u, w.1), hu⟩), by simp [realizeSumNetwork]⟩
    | inr p =>
      by_cases hp : H.IsSource p.1.1
      · obtain ⟨i, hi⟩ := hsrc_surj p.1.1 hp
        exact ⟨.source i, by simp [realizeSumNetwork, hi]⟩
      · exact ⟨.real (.inl ⟨p.1.1, hp⟩), by simp [realizeSumNetwork]⟩
  | terminal j =>
    by_cases ht : H.IsSource (term j)
    · obtain ⟨i, hi⟩ := hsrc_surj (term j) ht
      exact ⟨.source i, by simp [realizeSumNetwork, hi]⟩
    · exact ⟨.real (.inl ⟨term j, ht⟩), by simp [realizeSumNetwork]⟩

/-- **Realization theorem**: every finite acyclic digraph `H` with no vertex of in-degree `1` is
isomorphic to the unique basic region graph of an acyclic sum network with `HasNonemptyInLinks`,
matching any enumeration `src` of its sources and any terminal placement `term`. -/
theorem exists_sumNetwork_basicRegionGraph_iso [Fintype W] {H : _root_.Digraph W}
    (hacyc : H.IsAcyclic) (hno1 : ∀ w : W, H.inDegree w ≠ 1) {k n : ℕ} {src : Fin k → W}
    (hsrc : ∀ i : Fin k, H.IsSource (src i))
    (hsrc_bij : Bijective (fun i : Fin k ↦ (⟨src i, hsrc i⟩ : {w : W // H.IsSource w})))
    (term : Fin n → W) :
    ∃ (V : Type u) (E : Type u) (_ : Fintype E) (N : SumNetwork V E k n)
      (hacycN : N.IsAcyclic) (hneN : N.HasNonemptyInLinks),
      let D := N.basicRegionDecomp hacycN
      let hD := (N.isBasicRegionDecomp_basicRegionDecomp hacycN hneN).isRegionDecomp
      ∃ φ : H.Iso (N.regionGraph D),
        (∀ i : Fin k, φ (src i) = N.srcRegion hD i) ∧
        (∀ j : Fin n, (.terminal j) ∈ (φ (term j)).1) := by
  classical
  let N := realizeSumNetwork H src term
  have hacycN : N.IsAcyclic := realizeSumNetwork_isAcyclic hacyc src term
  have hsrc_surj : ∀ w : W, H.IsSource w → ∃ i : Fin k, src i = w := fun w hw ↦
    let ⟨i, hi⟩ := hsrc_bij.2 ⟨w, hw⟩; ⟨i, congrArg Subtype.val hi⟩
  have hneN : N.HasNonemptyInLinks := realizeSumNetwork_hasNonemptyInLinks hsrc_surj term
  let D := N.basicRegionDecomp hacycN
  have hB : N.IsBasicRegionDecomp D := N.isBasicRegionDecomp_basicRegionDecomp hacycN hneN
  let hD := hB.isRegionDecomp
  let leadOf : W →
      SumLink ({w : W // ¬ H.IsSource w} ⊕ {p : W × W // H.Adj p.1 p.2}) k n := fun w ↦
    if hw : H.IsSource w then .source (hsrc_bij.2 ⟨w, hw⟩).choose else .real (.inl ⟨w, hw⟩)
  have hlead_src : ∀ i : Fin k, leadOf (src i) = .source i := by
    intro i; dsimp only [leadOf]
    split_ifs with hw
    · congr 1
      apply hsrc_bij.1
      exact (hsrc_bij.2 ⟨src i, hw⟩).choose_spec
    · exact (hw (hsrc i)).elim
  have hlead_nsrc : ∀ {w : W} (hnw : ¬ H.IsSource w), leadOf w = .real (.inl ⟨w, hnw⟩) := by
    intro w hnw; dsimp only [leadOf]
    exact dite_eq_right (fun hw ↦ (hnw hw).elim)
  have hlead_head : ∀ w : W, N.linkHead? (leadOf w) = some (true, w) := by
    intro w
    by_cases hw : H.IsSource w
    · obtain ⟨i, rfl⟩ := hsrc_surj w hw
      rw [hlead_src i]; rfl
    · rw [hlead_nsrc hw]; rfl
  have hhead_true_eq : ∀ l, ∀ w : W, N.linkHead? l = some (true, w) → l = leadOf w := by
    intro l w hl
    cases l with
    | source i =>
      rw [N.linkHead?_def] at hl
      simp only [N, realizeSumNetwork, Option.some.injEq, Prod.mk.injEq, true_and] at hl
      rw [← hl, hlead_src i]
    | real e =>
      cases e with
      | inl u =>
        rw [N.linkHead?_def] at hl
        simp only [N, realizeSumNetwork, Option.some.injEq, Prod.mk.injEq, true_and] at hl
        subst hl
        exact (hlead_nsrc u.2).symm
      | inr p =>
        rw [N.linkHead?_def] at hl
        simp [N, realizeSumNetwork] at hl
    | terminal j =>
      rw [N.linkHead?_def] at hl
      simp at hl
  let block : W → Set (SumLink ({w : W // ¬ H.IsSource w} ⊕ {p : W × W // H.Adj p.1 p.2}) k n) :=
    fun w ↦ {leadOf w} ∪ {l | ∃ p : {p : W × W // H.Adj p.1 p.2}, p.1.1 = w ∧ l = .real (.inr p)} ∪
      {l | ∃ j : Fin n, term j = w ∧ l = .terminal j}
  have hblock_lead : ∀ w : W, leadOf w ∈ block w := fun w ↦ .inl (.inl rfl)
  have hblock_in : ∀ {w : W} {l}, l ∈ block w → l ≠ leadOf w → N.inLinkSet l = {leadOf w} := by
    intro w l hl hne
    rcases hl with (hl1 | ⟨p, rfl, rfl⟩) | ⟨j, rfl, rfl⟩
    · exact (hne hl1).elim
    · ext u
      rw [N.mem_inLinkSet_iff, N.linkAdj_def, N.linkTail?_def]
      simp only [N, realizeSumNetwork, Set.mem_singleton_iff]
      constructor
      · rintro ⟨v, hv, htail⟩
        cases htail
        exact hhead_true_eq u p.1.1 hv
      · rintro rfl
        exact ⟨(true, p.1.1), hlead_head p.1.1, rfl⟩
    · ext u
      rw [N.mem_inLinkSet_iff, N.linkAdj_def, N.linkTail?_def]
      simp only [N, realizeSumNetwork, Set.mem_singleton_iff]
      constructor
      · rintro ⟨v, hv, htail⟩
        cases htail
        exact hhead_true_eq u (term j) hv
      · rintro rfl
        exact ⟨(true, term j), hlead_head (term j), rfl⟩
  have hblock_isReg : ∀ w : W, N.IsRegion (block w) := by
    intro w
    refine ⟨leadOf w, hblock_lead w, fun l hl hne ↦ ?_⟩
    rw [hblock_in hl hne]
    exact ⟨leadOf w, hblock_lead w, rfl⟩
  have hblock_cover : ∀ l, ∃ w : W, l ∈ block w := by
    intro l
    cases l with
    | source i => exact ⟨src i, by rw [← hlead_src i]; exact hblock_lead (src i)⟩
    | real e =>
      cases e with
      | inl w => exact ⟨w.1, by rw [← hlead_nsrc w.2]; exact hblock_lead w.1⟩
      | inr p => exact ⟨p.1.1, .inl (.inr ⟨p, rfl, rfl⟩)⟩
    | terminal j => exact ⟨term j, .inr ⟨j, rfl, rfl⟩⟩
  have hblock_disj : Pairwise fun w₁ w₂ ↦ Disjoint (block w₁) (block w₂) := by
    intro w₁ w₂ hne
    rw [Set.disjoint_left]
    intro l hl₁ hl₂
    have h1 : ∀ {w}, l ∈ block w → w = match l with
        | .source i => src i
        | .real (.inl u) => u.1
        | .real (.inr p) => p.1.1
        | .terminal j => term j := by
      intro w hlw
      rcases hlw with (hl1 | ⟨p, hp, rfl⟩) | ⟨j, hj, rfl⟩
      · by_cases hw : H.IsSource w
        · obtain ⟨i, rfl⟩ := hsrc_surj w hw
          rw [hlead_src i] at hl1; subst hl1; rfl
        · rw [hlead_nsrc hw] at hl1; subst hl1; rfl
      · exact hp.symm
      · exact hj.symm
    exact hne ((h1 hl₁).trans (h1 hl₂).symm)
  let D₀ : Set (Set (SumLink ({w : W // ¬ H.IsSource w} ⊕ {p : W × W // H.Adj p.1 p.2}) k n)) :=
    Set.range block
  have hD₀_decomp : N.IsRegionDecomp D₀ := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨w, rfl⟩; exact hblock_isReg w
    · rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ hne
      exact hblock_disj fun h ↦ hne (congrArg block h)
    · rw [Set.eq_univ_iff_forall]
      intro l
      obtain ⟨w, hw⟩ := hblock_cover l
      exact Set.mem_sUnion.mpr ⟨block w, ⟨w, rfl⟩, hw⟩
  have hD₀_basic : N.IsBasicRegionDecomp D₀ := by
    refine ⟨hD₀_decomp, ?_, ?_⟩
    · rintro _ ⟨w, rfl⟩ l hl hne_lead
      have hlead_eq : N.regionLeader (hD₀_decomp.isRegion ⟨w, rfl⟩) = leadOf w :=
        ((hD₀_decomp.isRegion ⟨w, rfl⟩).isLeader_iff_eq_regionLeader hacycN
          (Set.toFinite (block w))).mp ⟨hblock_lead w, fun l' hl' hne' ↦ by
            rw [hblock_in hl' hne']; exact ⟨leadOf w, hblock_lead w, rfl⟩⟩ |>.symm
      rw [hlead_eq] at hne_lead
      rw [hblock_in hl hne_lead]
      exact Set.singleton_subset_iff.mpr (hblock_lead w)
    · intro R hnon
      obtain ⟨w, hwR⟩ := R.2
      have hlead_eq : N.regionLeader (hD₀_decomp.isRegion R.2) = leadOf w := by
        have hR : R = ⟨block w, ⟨w, rfl⟩⟩ := Subtype.ext hwR.symm
        subst hR
        exact ((hD₀_decomp.isRegion ⟨w, rfl⟩).isLeader_iff_eq_regionLeader hacycN
          (Set.toFinite (block w))).mp ⟨hblock_lead w, fun l' hl' hne' ↦ by
            rw [hblock_in hl' hne']; exact ⟨leadOf w, hblock_lead w, rfl⟩⟩ |>.symm
      have hnw : ¬ H.IsSource w := by
        intro hw
        obtain ⟨i, rfl⟩ := hsrc_surj w hw
        apply hnon
        refine (N.mem_range_srcRegion_iff hD₀_decomp).mpr ⟨i, ?_⟩
        rw [← hwR, ← hlead_src i]
        exact hblock_lead (src i)
      have hdeg : H.inDegree w = (Finset.univ.filter fun u : W ↦ H.Adj u w).card := by
        rw [H.inDegree_def, ← Set.ncard_coe_finset]
        congr 1; ext u; simp
      have hfin_ge2 : 1 < (Finset.univ.filter fun u : W ↦ H.Adj u w).card := by
        have hne0 : (Finset.univ.filter fun u : W ↦ H.Adj u w).card ≠ 0 := by
          intro h0
          obtain ⟨u, hu⟩ := not_forall.mp hnw
          rw [not_not] at hu
          have hmem : u ∈ Finset.univ.filter (fun u : W ↦ H.Adj u w) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
          rw [Finset.card_eq_zero.mp h0] at hmem
          exact Finset.notMem_empty u hmem
        have hne1 := hno1 w
        omega
      obtain ⟨u₁, hu₁, u₂, hu₂, hu12⟩ := Finset.one_lt_card.mp hfin_ge2
      have hadj₁ : H.Adj u₁ w := (Finset.mem_filter.mp hu₁).2
      have hadj₂ : H.Adj u₂ w := (Finset.mem_filter.mp hu₂).2
      let p₁ : {p : W × W // H.Adj p.1 p.2} := ⟨(u₁, w), hadj₁⟩
      let p₂ : {p : W × W // H.Adj p.1 p.2} := ⟨(u₂, w), hadj₂⟩
      have hp₁_in : (.real (.inr p₁)) ∈ N.inLinkSet (leadOf w) := by
        rw [hlead_nsrc hnw]
        simp [N, realizeSumNetwork, p₁]
      have hp₂_in : (.real (.inr p₂)) ∈ N.inLinkSet (leadOf w) := by
        rw [hlead_nsrc hnw]
        simp [N, realizeSumNetwork, p₂]
      refine ⟨⟨block u₁, ⟨u₁, rfl⟩⟩, ⟨block u₂, ⟨u₂, rfl⟩⟩, ?_, ?_, ?_⟩
      · intro heq
        have hblk : block u₁ = block u₂ := congrArg Subtype.val heq
        have hdis : Disjoint (block u₁) (block u₂) := hblock_disj hu12
        rw [hblk] at hdis
        exact (Set.disjoint_left.mp hdis (hblock_lead u₂) (hblock_lead u₂)).elim
      · rw [N.regionGraph_adj_iff D₀ (hD₀_decomp.isRegion R.2), hlead_eq]
        exact ⟨.real (.inr p₁), .inl (.inr ⟨p₁, rfl, rfl⟩), hp₁_in⟩
      · rw [N.regionGraph_adj_iff D₀ (hD₀_decomp.isRegion R.2), hlead_eq]
        exact ⟨.real (.inr p₂), .inl (.inr ⟨p₂, rfl, rfl⟩), hp₂_in⟩
  have hD_eq : D = D₀ :=
    (N.eq_basicRegionDecomp_of_isBasicRegionDecomp hacycN hneN hD₀_basic).symm
  let φ₀ : W ≃ ↥D₀ :=
    { toFun := fun w ↦ ⟨block w, ⟨w, rfl⟩⟩
      invFun := fun R ↦ R.2.choose
      left_inv := fun w ↦ by
        by_contra hne
        have hdis : Disjoint (block (⟨block w, ⟨w, rfl⟩⟩ : ↥D₀).2.choose) (block w) :=
          hblock_disj hne
        have heq : block (⟨block w, ⟨w, rfl⟩⟩ : ↥D₀).2.choose = block w :=
          (⟨block w, ⟨w, rfl⟩⟩ : ↥D₀).2.choose_spec
        rw [heq] at hdis
        exact (Set.disjoint_left.mp hdis (hblock_lead w) (hblock_lead w)).elim
      right_inv := fun R ↦ Subtype.ext R.2.choose_spec }
  let φ_iso₀ : H.Iso (N.regionGraph D₀) :=
    { toEquiv := φ₀
      map_rel_iff' := by
        intro u v
        rw [N.regionGraph_adj_iff D₀ (hD₀_decomp.isRegion ⟨v, rfl⟩)]
        have hlead_v : N.regionLeader (hD₀_decomp.isRegion ⟨v, rfl⟩) = leadOf v :=
          ((hD₀_decomp.isRegion ⟨v, rfl⟩).isLeader_iff_eq_regionLeader hacycN
            (Set.toFinite (block v))).mp ⟨hblock_lead v, fun l' hl' hne' ↦ by
              rw [hblock_in hl' hne']; exact ⟨leadOf v, hblock_lead v, rfl⟩⟩ |>.symm
        rw [hlead_v]
        constructor
        · rintro ⟨l, hlu, hlv⟩
          by_cases hv : H.IsSource v
          · obtain ⟨i, rfl⟩ := hsrc_surj v hv
            rw [hlead_src i] at hlv
            simp at hlv
          · rw [hlead_nsrc hv] at hlv
            cases l with
            | source i => simp [N, realizeSumNetwork] at hlv
            | real e =>
              cases e with
              | inl w => simp [N, realizeSumNetwork] at hlv
              | inr p =>
                rw [N.mem_inLinkSet_iff, N.linkAdj_def, N.linkTail?_def, N.linkHead?_def] at hlv
                simp only [N, realizeSumNetwork, Option.some.injEq] at hlv
                rcases hlv with ⟨_, h1, h2⟩
                cases h1; cases h2
                rcases hlu with (h1 | ⟨q, hq, h2⟩) | ⟨j, _, h3⟩
                · by_cases hu : H.IsSource u
                  · obtain ⟨i, rfl⟩ := hsrc_surj u hu
                    rw [hlead_src i] at h1; cases h1
                  · rw [hlead_nsrc hu] at h1; cases h1
                · cases h2; rw [← hq]; exact p.2
                · cases h3
            | terminal j => simp [N, realizeSumNetwork] at hlv
        · intro huv
          have hnv : ¬ H.IsSource v := fun hv ↦ hv u huv
          let p : {p : W × W // H.Adj p.1 p.2} := ⟨(u, v), huv⟩
          refine ⟨.real (.inr p), .inl (.inr ⟨p, rfl, rfl⟩), ?_⟩
          rw [hlead_nsrc hnv]
          simp [N, realizeSumNetwork, p] }
  let eD : ↥D₀ ≃ ↥D :=
    { toFun := fun R ↦ ⟨R.1, Eq.mp (congrArg (fun S ↦ R.1 ∈ S) hD_eq.symm) R.2⟩
      invFun := fun R ↦ ⟨R.1, Eq.mp (congrArg (fun S ↦ R.1 ∈ S) hD_eq) R.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let φ_iso : H.Iso (N.regionGraph D) :=
    { toEquiv := φ₀.trans eD
      map_rel_iff' := by
        intro u v
        change (N.regionGraph D).Adj (eD (φ₀ u)) (eD (φ₀ v)) ↔ H.Adj u v
        have h1 : (N.regionGraph D).Adj (eD (φ₀ u)) (eD (φ₀ v)) ↔
            (N.regionGraph D₀).Adj (φ₀ u) (φ₀ v) := Iff.rfl
        rw [h1, φ_iso₀.map_rel_iff'] }
  refine ⟨Bool × W, {w : W // ¬ H.IsSource w} ⊕ {p : W × W // H.Adj p.1 p.2},
    inferInstance, N, hacycN, hneN, φ_iso, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    rw [N.srcRegion_def]
    have hmem : (.source i) ∈ block (src i) := by
      rw [← hlead_src i]; exact hblock_lead (src i)
    have hmemD : block (src i) ∈ D :=
      Eq.mp (congrArg (fun S ↦ block (src i) ∈ S) hD_eq.symm) ⟨src i, rfl⟩
    change (⟨block (src i), hmemD⟩ : ↥D).1 = (N.linkRegion hD (.source i)).1
    exact congrArg Subtype.val (N.eq_linkRegion_of_mem hD (R := ⟨block (src i), hmemD⟩) hmem)
  · intro j
    change (.terminal j) ∈ block (term j)
    exact .inr ⟨j, rfl, rfl⟩

end Realization

end Digraph

end PaperLib.InformationTheory
