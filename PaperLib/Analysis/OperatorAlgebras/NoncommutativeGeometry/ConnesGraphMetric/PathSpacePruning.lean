module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.ConnesGraphMetric.GeodesicMonotonicity

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Path-Space Pruning for Connes Spectral Distance

This module proves that the Connes spectral distance `D.connesDist x y` of a compatible Dirac
matrix `D` on a finite simple graph `G` depends only on the union `G.pathSpaceVerts x y` of the
vertex supports of all simple paths in `G` between `x` and `y`: every complementary connected
component of `G` outside `G.pathSpaceVerts x y` attaches to `G.pathSpaceVerts x y` at most one
vertex, allowing any admissible diagonal on the path space to be extended constantly across
hanging components without increasing the commutator norm.

## Main declarations

* `SimpleGraph.pathSpaceVerts`, `SimpleGraph.pathSpaceGraph`: the vertex set of all vertices lying
  on at least one simple path in `G` from `x` to `y`, and the corresponding induced subgraph.
* `SimpleGraph.IsCompatibleDirac.connesDist_restrictVerts_pathSpaceVerts`: for `x ≠ y`, zeroing
  rows and columns outside `G.pathSpaceVerts x y` preserves `connesDist x y`.
* `SimpleGraph.IsCompatibleDirac.connesDist_induceVerts_pathSpaceVerts`: when `G.Reachable x y`,
  compressing `D` to `D.induceVerts (G.pathSpaceVerts x y)` preserves `connesDist x y`.

## Source correspondence

Corresponds to `ConnesGraphMetric/PathSpacePruning.tex`
(`\label{sec:cgm-path-space-pruning}`):
* `\label{def:cgm-path-space}`: `SimpleGraph.pathSpaceVerts`, `SimpleGraph.pathSpaceGraph`,
  `SimpleGraph.left_mem_pathSpaceVerts_of_reachable`,
  `SimpleGraph.right_mem_pathSpaceVerts_of_reachable`, `SimpleGraph.pathSpaceVerts_symm`.
* `\label{thm:cgm-pruning}`:
  `SimpleGraph.IsCompatibleDirac.connesDist_restrictVerts_pathSpaceVerts`,
  `SimpleGraph.IsCompatibleDirac.connesDist_induceVerts_pathSpaceVerts`.
-/

public section

open scoped Matrix

namespace SimpleGraph

section PathSpacePruning

section PathSpaceDefs
variable {V : Type*}

/-- The vertex set `G.pathSpaceVerts x y` of the path space between `x` and `y`, consisting of all
vertices belonging to at least one simple path in `G` from `x` to `y`. -/
def pathSpaceVerts (G : SimpleGraph V) (x y : V) : Set V :=
  {v : V | ∃ p : G.Walk x y, p.IsPath ∧ v ∈ p.support}

/-- Definitional unfolding of `SimpleGraph.pathSpaceVerts`. -/
theorem pathSpaceVerts_def (G : SimpleGraph V) (x y : V) :
    G.pathSpaceVerts x y = {v : V | ∃ p : G.Walk x y, p.IsPath ∧ v ∈ p.support} := by rfl

@[simp, grind =] theorem mem_pathSpaceVerts_iff {G : SimpleGraph V} {x y v : V} :
    v ∈ G.pathSpaceVerts x y ↔ ∃ p : G.Walk x y, p.IsPath ∧ v ∈ p.support := Iff.rfl

/-- When `G.Reachable x y`, the start vertex `x` lies in `G.pathSpaceVerts x y`. -/
theorem left_mem_pathSpaceVerts_of_reachable {G : SimpleGraph V} {x y : V}
    (hr : G.Reachable x y) : x ∈ G.pathSpaceVerts x y := by
  classical obtain ⟨p⟩ := hr; exact ⟨p.bypass, p.bypass_isPath, Walk.start_mem_support _⟩

/-- When `G.Reachable x y`, the end vertex `y` lies in `G.pathSpaceVerts x y`. -/
theorem right_mem_pathSpaceVerts_of_reachable {G : SimpleGraph V} {x y : V}
    (hr : G.Reachable x y) : y ∈ G.pathSpaceVerts x y := by
  classical obtain ⟨p⟩ := hr; exact ⟨p.bypass, p.bypass_isPath, Walk.end_mem_support _⟩

/-- Symmetry of `SimpleGraph.pathSpaceVerts`: `G.pathSpaceVerts x y = G.pathSpaceVerts y x`. -/
theorem pathSpaceVerts_symm (G : SimpleGraph V) (x y : V) :
    G.pathSpaceVerts x y = G.pathSpaceVerts y x := by
  ext v; simp only [mem_pathSpaceVerts_iff]
  exact ⟨fun ⟨p, hp, hv⟩ ↦ ⟨p.reverse, hp.reverse, by simpa using hv⟩,
    fun ⟨p, hp, hv⟩ ↦ ⟨p.reverse, hp.reverse, by simpa using hv⟩⟩

/-- The induced subgraph on `G.pathSpaceVerts x y`. -/
abbrev pathSpaceGraph (G : SimpleGraph V) (x y : V) : SimpleGraph (G.pathSpaceVerts x y) :=
  G.induce (G.pathSpaceVerts x y)

end PathSpaceDefs

section PathSpaceHelpers
variable {V : Type*}

private lemma isPath_append_of_inter {G : SimpleGraph V} {a b c : V}
    {p : G.Walk a b} {q : G.Walk b c} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ z, z ∈ p.support → z ∈ q.support → z = b) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  have hq_nodup := hq.support_nodup
  cases hq_eq : q.support with
  | nil => exact absurd hq_eq (Walk.support_ne_nil q)
  | cons hd tl =>
    have hhd : hd = b := by simpa [hq_eq] using Walk.head_support q
    subst hhd
    rw [hq_eq, List.nodup_cons] at hq_nodup
    simp only [List.tail_cons]
    refine List.nodup_append.mpr ⟨hp.support_nodup, hq_nodup.2, fun z hzp w hwtl hzw ↦ ?_⟩
    subst hzw
    exact hq_nodup.1 (hinter z hzp (by simp [hq_eq, hwtl]) ▸ hwtl)

private lemma isPath_takeUntil_append_left [DecidableEq V] {G : SimpleGraph V} :
    ∀ {a b c : V} (p : G.Walk a b) (q : G.Walk b c) (_ : (p.append q).IsPath)
      (hb : b ∈ (p.append q).support), (p.append q).takeUntil b hb = p
  | _, _, _, .nil, _, _, _ => by simp
  | u₀, w₀, _, .cons hadj r, q, hpq, hb => by
    simp only [Walk.cons_append] at hpq hb ⊢
    rw [Walk.cons_isPath_iff] at hpq
    have hb_mem : w₀ ∈ (r.append q).support :=
      Walk.support_subset_support_append_left r q (Walk.end_mem_support r)
    have hba : u₀ ≠ w₀ := fun h ↦ hpq.2 (h ▸ hb_mem)
    rw [Walk.takeUntil_cons hb_mem hba]
    exact congrArg (Walk.cons hadj) (isPath_takeUntil_append_left r q hpq.1 hb_mem)

private lemma mem_takeUntil_or_mem_dropUntil [DecidableEq V] {G : SimpleGraph V} {a b u z : V}
    {p : G.Walk a b} (hu : u ∈ p.support) (hz : z ∈ p.support) :
    z ∈ (p.takeUntil u hu).support ∨ z ∈ (p.dropUntil u hu).support := by
  have happ := congrArg Walk.support (p.take_spec hu).symm
  have hz' : z ∈ ((p.takeUntil u hu).append (p.dropUntil u hu)).support := by rwa [← happ]
  exact (Walk.mem_support_append_iff _ _).mp hz'

private lemma inter_takeUntil_dropUntil_eq [DecidableEq V] {G : SimpleGraph V} {a b u z : V}
    {p : G.Walk a b} (hp : p.IsPath) (hu : u ∈ p.support)
    (h1 : z ∈ (p.takeUntil u hu).support) (h2 : z ∈ (p.dropUntil u hu).support) : z = u := by
  have hnodup : ((p.takeUntil u hu).append (p.dropUntil u hu)).support.Nodup := by
    rw [p.take_spec hu]; exact hp.support_nodup
  rw [Walk.support_append] at hnodup
  cases hq_eq : (p.dropUntil u hu).support with
  | nil => exact absurd hq_eq (Walk.support_ne_nil _)
  | cons hd tl =>
    have hhd : hd = u := by simpa [hq_eq] using Walk.head_support (p.dropUntil u hu)
    subst hhd
    rw [hq_eq, List.tail_cons] at hnodup
    rw [hq_eq, List.mem_cons] at h2
    exact h2.resolve_right fun hztl ↦ (List.nodup_append.mp hnodup).2.2 z h1 z hztl rfl

private lemma disjoint_takeUntil_dropUntil_after [DecidableEq V] {G : SimpleGraph V}
    {a b u v z : V} {p : G.Walk a b} (hp : p.IsPath) (hu : u ∈ p.support)
    (hv : v ∈ (p.dropUntil u hu).support) (huv : u ≠ v) (hz1 : z ∈ (p.takeUntil u hu).support)
    (hz2 : z ∈ ((p.dropUntil u hu).dropUntil v hv).support) : False := by
  have hz_drop_u : z ∈ (p.dropUntil u hu).support :=
    Walk.support_dropUntil_subset_support (p.dropUntil u hu) hv hz2
  have hzu : z = u := inter_takeUntil_dropUntil_eq hp hu hz1 hz_drop_u
  subst hzu
  have hstart : z ∈ ((p.dropUntil z hu).takeUntil v hv).support := Walk.start_mem_support _
  exact huv (inter_takeUntil_dropUntil_eq (hp.dropUntil hu) hv hstart hz2)

private lemma exists_bridge_path_outside {G : SimpleGraph V} {S : Set V} {s₁ s₂ : V}
    (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S) (hne : s₁ ≠ s₂) {k₁ k₂ : (Sᶜ : Set V)}
    (hadj₁ : G.Adj s₁ k₁.1) (hadj₂ : G.Adj k₂.1 s₂)
    (hreach : (G.induce Sᶜ).Reachable k₁ k₂) :
    ∃ R : G.Walk s₁ s₂, R.IsPath ∧ k₁.1 ∈ R.support ∧
      ∀ z ∈ R.support, z ∈ S → z = s₁ ∨ z = s₂ := by
  classical
  obtain ⟨Q₀⟩ := hreach
  let Q := Q₀.bypass
  have hQ : Q.IsPath := Q₀.bypass_isPath
  let Q' : G.Walk k₁.1 k₂.1 := Q.map (Embedding.induce Sᶜ).toHom
  have hQ'_supp : Q'.support = Q.support.map Subtype.val := Walk.support_map _ Q
  have hQ'_path : Q'.IsPath := by
    rw [Walk.isPath_def, hQ'_supp]; exact hQ.support_nodup.map Subtype.val_injective
  have hQ'_out : ∀ z ∈ Q'.support, z ∉ S := by
    intro z hz; rw [hQ'_supp, List.mem_map] at hz; rcases hz with ⟨w, _, rfl⟩; exact w.2
  have hstep1 : (Q'.concat hadj₂).IsPath := by
    rw [Walk.concat_eq_append]
    have hedge_path : (Walk.cons hadj₂ Walk.nil).IsPath := by
      rw [Walk.cons_isPath_iff]; exact ⟨Walk.IsPath.nil, by simp [hadj₂.ne]⟩
    refine isPath_append_of_inter hQ'_path hedge_path ?_
    intro z hzQ hzedge
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      at hzedge
    rcases hzedge with h1 | h2
    · exact h1
    · exact (hQ'_out s₂ (h2 ▸ hzQ) hs₂).elim
  let R : G.Walk s₁ s₂ := Walk.cons hadj₁ (Q'.concat hadj₂)
  have hR_path : R.IsPath := by
    rw [Walk.cons_isPath_iff]
    refine ⟨hstep1, fun hs₁_mem ↦ ?_⟩
    rw [Walk.concat_eq_append, Walk.mem_support_append_iff] at hs₁_mem
    rcases hs₁_mem with h1 | h2
    · exact hQ'_out s₁ h1 hs₁
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
        at h2
      rcases h2 with rfl | h12
      · exact k₂.2 hs₁
      · exact hne h12
  refine ⟨R, hR_path, ?_, fun z hz hzS ↦ ?_⟩
  · simp only [R, Walk.support_cons, List.mem_cons]; right
    rw [Walk.concat_eq_append]
    exact Walk.support_subset_support_append_left _ _ (Walk.start_mem_support _)
  · simp only [R, Walk.support_cons, Walk.concat_eq_append, List.mem_cons,
      Walk.mem_support_append_iff] at hz
    rcases hz with rfl | hzQ | hz2
    · exact Or.inl rfl
    · exact (hQ'_out z hzQ hzS).elim
    · simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz2
      rcases hz2 with rfl | rfl
      · exact (k₂.2 hzS).elim
      · exact Or.inr rfl

private lemma splice_ordered_mem [DecidableEq V] {G : SimpleGraph V} {S : Set V} {x y a b k : V}
    {P₁ : G.Walk x y} (hP₁ : P₁.IsPath) (hP₁S : ∀ z ∈ P₁.support, z ∈ S)
    (ha : a ∈ P₁.support) (hb : b ∈ (P₁.dropUntil a ha).support) (hab : a ≠ b)
    {R : G.Walk a b} (hR : R.IsPath) (hk : k ∈ R.support)
    (hRS : ∀ z ∈ R.support, z ∈ S → z = a ∨ z = b) :
    ∃ P : G.Walk x y, P.IsPath ∧ k ∈ P.support := by
  let Ppre := P₁.takeUntil a ha
  let Psuf := (P₁.dropUntil a ha).dropUntil b hb
  have hPpre : Ppre.IsPath := hP₁.takeUntil ha
  have hPsuf : Psuf.IsPath := (hP₁.dropUntil ha).dropUntil hb
  have hPsuf_sub : ∀ z ∈ Psuf.support, z ∈ P₁.support := fun z hz ↦
    Walk.support_dropUntil_subset_support P₁ ha
      (Walk.support_dropUntil_subset_support _ hb hz)
  have hPpre_sub : ∀ z ∈ Ppre.support, z ∈ P₁.support := fun z hz ↦
    Walk.support_takeUntil_subset_support P₁ ha hz
  have h1 : (R.append Psuf).IsPath := by
    refine isPath_append_of_inter hR hPsuf fun z hzR hzSuf ↦ ?_
    rcases hRS z hzR (hP₁S z (hPsuf_sub z hzSuf)) with rfl | rfl
    · exact (disjoint_takeUntil_dropUntil_after hP₁ ha hb hab (Walk.end_mem_support _) hzSuf).elim
    · rfl
  have h2 : (Ppre.append (R.append Psuf)).IsPath := by
    refine isPath_append_of_inter hPpre h1 fun z hzPre hzRSuf ↦ ?_
    rw [Walk.mem_support_append_iff] at hzRSuf
    rcases hzRSuf with hzR | hzSuf
    · rcases hRS z hzR (hP₁S z (hPpre_sub z hzPre)) with rfl | rfl
      · rfl
      · exact (disjoint_takeUntil_dropUntil_after hP₁ ha hb hab hzPre
          (Walk.start_mem_support _)).elim
    · exact (disjoint_takeUntil_dropUntil_after hP₁ ha hb hab hzPre hzSuf).elim
  exact ⟨Ppre.append (R.append Psuf), h2,
    Walk.support_subset_support_append_right _ _
      (Walk.support_subset_support_append_left _ _ hk)⟩

private lemma splice_chord_before [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    {x y v s₁ s₂ k : V} {P₁ : G.Walk x y} (hP₁ : P₁.IsPath) (hP₁S : ∀ z ∈ P₁.support, z ∈ S)
    (hv : v ∈ P₁.support) (hs₁ : s₁ ∈ P₁.support)
    (hs₁_tv : s₁ ∈ (P₁.takeUntil v hv).support) (hs₁v : s₁ ≠ v) (hs₂_not : s₂ ∉ P₁.support)
    {T₂ : G.Walk s₂ v} (hT₂ : T₂.IsPath) (hT₂S : ∀ z ∈ T₂.support, z ∈ S)
    (hT₂_inter : ∀ z ∈ P₁.support, z ∈ T₂.support → z = v)
    {R : G.Walk s₁ s₂} (hR : R.IsPath) (hk : k ∈ R.support)
    (hRS : ∀ z ∈ R.support, z ∈ S → z = s₁ ∨ z = s₂) :
    ∃ P : G.Walk x y, P.IsPath ∧ k ∈ P.support := by
  let p1 := P₁.takeUntil s₁ hs₁
  let p4 := P₁.dropUntil v hv
  have hp1_sub_tv : ∀ z ∈ p1.support, z ∈ (P₁.takeUntil v hv).support ∧ z ≠ v := by
    intro z hz
    dsimp only [p1] at hz
    have htv : P₁.takeUntil s₁ hs₁ = (P₁.takeUntil v hv).takeUntil s₁ hs₁_tv :=
      (Walk.takeUntil_takeUntil P₁ hv hs₁_tv).symm
    rw [htv] at hz
    refine ⟨Walk.support_takeUntil_subset_support _ hs₁_tv hz, fun hzv ↦ ?_⟩
    rw [hzv] at hz
    exact Walk.endpoint_notMem_support_takeUntil (hP₁.takeUntil hv) hs₁_tv hs₁v.symm hz
  have h34 : (T₂.append p4).IsPath :=
    isPath_append_of_inter hT₂ (hP₁.dropUntil hv) fun z hzT hz4 ↦
      hT₂_inter z (Walk.support_dropUntil_subset_support P₁ hv hz4) hzT
  have h234 : (R.append (T₂.append p4)).IsPath := by
    refine isPath_append_of_inter hR h34 fun z hzR hz34 ↦ ?_
    rw [Walk.mem_support_append_iff] at hz34
    rcases hz34 with hzT | hz4
    · rcases hRS z hzR (hT₂S z hzT) with rfl | rfl
      · exact (hs₁v (hT₂_inter z hs₁ hzT)).elim
      · rfl
    · rcases hRS z hzR (hP₁S z (Walk.support_dropUntil_subset_support P₁ hv hz4)) with rfl | rfl
      · exact (hs₁v (inter_takeUntil_dropUntil_eq hP₁ hv hs₁_tv hz4)).elim
      · exact (hs₂_not (Walk.support_dropUntil_subset_support P₁ hv hz4)).elim
  have h1234 : (p1.append (R.append (T₂.append p4))).IsPath := by
    refine isPath_append_of_inter (hP₁.takeUntil hs₁) h234 fun z hz1 hz234 ↦ ?_
    have ⟨hztv, hznev⟩ := hp1_sub_tv z hz1
    have hzP₁ : z ∈ P₁.support := Walk.support_takeUntil_subset_support P₁ hs₁ hz1
    rw [Walk.mem_support_append_iff] at hz234
    rcases hz234 with hzR | hz34
    · rcases hRS z hzR (hP₁S z hzP₁) with rfl | rfl
      · rfl
      · exact (hs₂_not hzP₁).elim
    · rw [Walk.mem_support_append_iff] at hz34
      rcases hz34 with hzT | hz4
      · exact (hznev (hT₂_inter z hzP₁ hzT)).elim
      · exact (hznev (inter_takeUntil_dropUntil_eq hP₁ hv hztv hz4)).elim
  exact ⟨p1.append (R.append (T₂.append p4)), h1234,
    Walk.support_subset_support_append_right _ _
      (Walk.support_subset_support_append_left _ _ hk)⟩

private lemma splice_chord_ordered [DecidableEq V] {G : SimpleGraph V} {S : Set V}
    {x y u v s₁ s₂ k : V} {P₁ : G.Walk x y} (hP₁ : P₁.IsPath) (hP₁S : ∀ z ∈ P₁.support, z ∈ S)
    (hu : u ∈ P₁.support) (hv : v ∈ P₁.support)
    (hu_tv : u ∈ (P₁.takeUntil v hv).support) (huv : u ≠ v)
    (hs₁ : s₁ ∈ P₁.support) (hs₂_not : s₂ ∉ P₁.support)
    {T₁ : G.Walk s₂ u} (hT₁ : T₁.IsPath) (hT₁S : ∀ z ∈ T₁.support, z ∈ S)
    (hT₁_inter : ∀ z ∈ P₁.support, z ∈ T₁.support → z = u)
    {T₂ : G.Walk s₂ v} (hT₂ : T₂.IsPath) (hT₂S : ∀ z ∈ T₂.support, z ∈ S)
    (hT₂_inter : ∀ z ∈ P₁.support, z ∈ T₂.support → z = v)
    {R : G.Walk s₁ s₂} (hR : R.IsPath) (hk : k ∈ R.support)
    (hRS : ∀ z ∈ R.support, z ∈ S → z = s₁ ∨ z = s₂) :
    ∃ P : G.Walk x y, P.IsPath ∧ k ∈ P.support := by
  by_cases hs₁_before : s₁ ∈ (P₁.takeUntil v hv).support ∧ s₁ ≠ v
  · exact splice_chord_before hP₁ hP₁S hv hs₁ hs₁_before.1 hs₁_before.2 hs₂_not
      hT₂ hT₂S hT₂_inter hR hk hRS
  · have htu_eq : P₁.takeUntil u hu = (P₁.takeUntil v hv).takeUntil u hu_tv :=
      (Walk.takeUntil_takeUntil P₁ hv hu_tv).symm
    have hs₁_not_tu : s₁ ∉ (P₁.takeUntil u hu).support := by
      intro hs₁_tu
      rw [htu_eq] at hs₁_tu
      refine hs₁_before ⟨Walk.support_takeUntil_subset_support _ hu_tv hs₁_tu, fun hs₁v ↦ ?_⟩
      rw [hs₁v] at hs₁_tu
      exact Walk.endpoint_notMem_support_takeUntil (hP₁.takeUntil hv) hu_tv huv.symm hs₁_tu
    have hs₁_du : s₁ ∈ (P₁.dropUntil u hu).support :=
      (mem_takeUntil_or_mem_dropUntil hu hs₁).resolve_left hs₁_not_tu
    have hs₁_ne_u : s₁ ≠ u := fun h ↦ by
      rw [h] at hs₁_not_tu
      exact hs₁_not_tu (Walk.end_mem_support _)
    have hu_rev : u ∈ P₁.reverse.support := by simpa using hu
    have hs₁_rev : s₁ ∈ P₁.reverse.support := by simpa using hs₁
    have hrev_eq : P₁.reverse.takeUntil u hu_rev = (P₁.dropUntil u hu).reverse := by
      have happ : P₁.reverse = (P₁.dropUntil u hu).reverse.append (P₁.takeUntil u hu).reverse := by
        conv_lhs => rw [← P₁.take_spec hu, Walk.reverse_append]
      have hpath_app : ((P₁.dropUntil u hu).reverse.append (P₁.takeUntil u hu).reverse).IsPath :=
        happ ▸ hP₁.reverse
      have hu_app : u ∈ ((P₁.dropUntil u hu).reverse.append
          (P₁.takeUntil u hu).reverse).support := happ ▸ hu_rev
      have htake := isPath_takeUntil_append_left (P₁.dropUntil u hu).reverse
        (P₁.takeUntil u hu).reverse hpath_app hu_app
      simpa [← happ] using htake
    have hs₁_tv_rev : s₁ ∈ (P₁.reverse.takeUntil u hu_rev).support := by
      rw [hrev_eq]; simpa using hs₁_du
    obtain ⟨P', hP', hk'⟩ := splice_chord_before hP₁.reverse
      (fun z hz ↦ hP₁S z (by simpa using hz)) hu_rev hs₁_rev hs₁_tv_rev hs₁_ne_u
      (fun h ↦ hs₂_not (by simpa using h)) hT₁ hT₁S
      (fun z hz hzT ↦ hT₁_inter z (by simpa using hz) hzT) hR hk hRS
    exact ⟨P'.reverse, hP'.reverse, by simpa using hk'⟩

private lemma pathSpaceVerts_unique_attachment {G : SimpleGraph V} {x y s₁ s₂ : V}
    (hs₁ : s₁ ∈ G.pathSpaceVerts x y) (hs₂ : s₂ ∈ G.pathSpaceVerts x y)
    {k₁ k₂ : ((G.pathSpaceVerts x y)ᶜ : Set V)}
    (hadj₁ : G.Adj s₁ k₁.1) (hadj₂ : G.Adj s₂ k₂.1)
    (hreach : (G.induce (G.pathSpaceVerts x y)ᶜ).Reachable k₁ k₂) : s₁ = s₂ := by
  classical
  by_contra hne
  change s₁ ≠ s₂ at hne
  let S := G.pathSpaceVerts x y
  obtain ⟨R, hR, hk₁R, hRS⟩ :=
    exists_bridge_path_outside hs₁ hs₂ hne hadj₁ hadj₂.symm hreach
  obtain ⟨P₁, hP₁, hs₁P₁⟩ := hs₁
  have hP₁S : ∀ z ∈ P₁.support, z ∈ S := fun z hz ↦ ⟨P₁, hP₁, hz⟩
  have hex : ∃ P : G.Walk x y, P.IsPath ∧ k₁.1 ∈ P.support := by
    by_cases hs₂P₁ : s₂ ∈ P₁.support
    · rcases mem_takeUntil_or_mem_dropUntil hs₁P₁ hs₂P₁ with hs₂_tu | hs₂_du
      · have hs₁_du : s₁ ∈ (P₁.dropUntil s₂ hs₂P₁).support := by
          rcases mem_takeUntil_or_mem_dropUntil hs₂P₁ hs₁P₁ with hs₁_tu | h
          · exfalso
            have ht_eq : P₁.takeUntil s₁ hs₁P₁ = (P₁.takeUntil s₂ hs₂P₁).takeUntil s₁ hs₁_tu :=
              (Walk.takeUntil_takeUntil P₁ hs₂P₁ hs₁_tu).symm
            have hs₂_mem : s₂ ∈ (P₁.takeUntil s₁ hs₁P₁).support :=
              Walk.support_takeUntil_subset_support _ hs₂_tu (Walk.end_mem_support _)
            rw [ht_eq] at hs₂_mem
            exact Walk.endpoint_notMem_support_takeUntil (hP₁.takeUntil hs₂P₁) hs₁_tu hne.symm
              hs₂_mem
          · exact h
        exact splice_ordered_mem hP₁ hP₁S hs₂P₁ hs₁_du hne.symm hR.reverse
          (by simpa using hk₁R) fun z hz hzS ↦
            (hRS z (by simpa using hz) hzS).symm
      · exact splice_ordered_mem hP₁ hP₁S hs₁P₁ hs₂_du hne hR hk₁R hRS
    · obtain ⟨P₂, hP₂, hs₂P₂⟩ := hs₂
      have hP₂S : ∀ z ∈ P₂.support, z ∈ S := fun z hz ↦ ⟨P₂, hP₂, hz⟩
      let F : Finset V := P₁.support.toFinset
      let pre : G.Walk s₂ x := (P₂.takeUntil s₂ hs₂P₂).reverse
      let suf : G.Walk s₂ y := P₂.dropUntil s₂ hs₂P₂
      have hpre_ne : {z ∈ F | z ∈ pre.support}.Nonempty :=
        ⟨x, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (Walk.start_mem_support P₁),
          Walk.end_mem_support pre⟩⟩
      have hsuf_ne : {z ∈ F | z ∈ suf.support}.Nonempty :=
        ⟨y, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (Walk.end_mem_support P₁),
          Walk.end_mem_support suf⟩⟩
      obtain ⟨u, huF, hu_pre, hu_min⟩ :=
        pre.exists_mem_support_forall_mem_support_imp_eq F hpre_ne
      obtain ⟨v, hvF, hv_suf, hv_min⟩ :=
        suf.exists_mem_support_forall_mem_support_imp_eq F hsuf_ne
      have huP₁ : u ∈ P₁.support := List.mem_toFinset.mp huF
      have hvP₁ : v ∈ P₁.support := List.mem_toFinset.mp hvF
      let T₁ : G.Walk s₂ u := pre.takeUntil u hu_pre
      let T₂ : G.Walk s₂ v := suf.takeUntil v hv_suf
      have hT₁ : T₁.IsPath := (hP₂.takeUntil hs₂P₂).reverse.takeUntil hu_pre
      have hT₂ : T₂.IsPath := (hP₂.dropUntil hs₂P₂).takeUntil hv_suf
      have hT₁S : ∀ z ∈ T₁.support, z ∈ S := fun z hz ↦ hP₂S z
        (Walk.support_takeUntil_subset_support P₂ hs₂P₂
          (by simpa [pre] using Walk.support_takeUntil_subset_support pre hu_pre hz))
      have hT₂S : ∀ z ∈ T₂.support, z ∈ S := fun z hz ↦ hP₂S z
        (Walk.support_dropUntil_subset_support P₂ hs₂P₂
          (Walk.support_takeUntil_subset_support suf hv_suf hz))
      have hT₁_inter : ∀ z ∈ P₁.support, z ∈ T₁.support → z = u :=
        fun z hz hzT ↦ hu_min z (List.mem_toFinset.mpr hz) hzT
      have hT₂_inter : ∀ z ∈ P₁.support, z ∈ T₂.support → z = v :=
        fun z hz hzT ↦ hv_min z (List.mem_toFinset.mpr hz) hzT
      have huv : u ≠ v := fun huv_eq ↦ by
        subst huv_eq
        have hu1 : u ∈ (P₂.takeUntil s₂ hs₂P₂).support := by simpa [pre] using hu_pre
        exact hs₂P₁ (inter_takeUntil_dropUntil_eq hP₂ hs₂P₂ hu1 hv_suf ▸ huP₁)
      rcases mem_takeUntil_or_mem_dropUntil hvP₁ huP₁ with hu_tv | hu_dv
      · exact splice_chord_ordered hP₁ hP₁S huP₁ hvP₁ hu_tv huv hs₁P₁ hs₂P₁
          hT₁ hT₁S hT₁_inter hT₂ hT₂S hT₂_inter hR hk₁R hRS
      · have hv_tu : v ∈ (P₁.takeUntil u huP₁).support := by
          have happ : P₁ = (P₁.takeUntil v hvP₁).append
              (((P₁.dropUntil v hvP₁).takeUntil u hu_dv).append
                ((P₁.dropUntil v hvP₁).dropUntil u hu_dv)) := by
            rw [Walk.take_spec, Walk.take_spec]
          rw [Walk.append_assoc] at happ
          have hpath_app : (((P₁.takeUntil v hvP₁).append
              ((P₁.dropUntil v hvP₁).takeUntil u hu_dv)).append
                ((P₁.dropUntil v hvP₁).dropUntil u hu_dv)).IsPath := happ ▸ hP₁
          have hu_app : u ∈ (((P₁.takeUntil v hvP₁).append
              ((P₁.dropUntil v hvP₁).takeUntil u hu_dv)).append
                ((P₁.dropUntil v hvP₁).dropUntil u hu_dv)).support := happ ▸ huP₁
          have htake := isPath_takeUntil_append_left _ _ hpath_app hu_app
          have htake' : P₁.takeUntil u huP₁ =
              (P₁.takeUntil v hvP₁).append ((P₁.dropUntil v hvP₁).takeUntil u hu_dv) := by
            simpa [← happ] using htake
          rw [htake']
          exact Walk.support_subset_support_append_left _ _ (Walk.end_mem_support _)
        exact splice_chord_ordered hP₁ hP₁S hvP₁ huP₁ hv_tu huv.symm hs₁P₁ hs₂P₁
          hT₂ hT₂S hT₂_inter hT₁ hT₁S hT₁_inter hR hk₁R hRS
  exact k₁.2 hex

end PathSpaceHelpers

section PathSpaceMain
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Path-space pruning (zero-extended form)**: for `x ≠ y` and any compatible Dirac matrix `D`
on `G`, restricting `D` to `G.pathSpaceVerts x y` leaves `connesDist x y` unchanged. -/
theorem IsCompatibleDirac.connesDist_restrictVerts_pathSpaceVerts {G : SimpleGraph V}
    {D : Matrix V V ℝ} (hD : G.IsCompatibleDirac D) {x y : V} (hxy : x ≠ y) :
    (D.restrictVerts (G.pathSpaceVerts x y)).connesDist x y = D.connesDist x y := by
  let S := G.pathSpaceVerts x y
  refine le_antisymm ?_ (Matrix.connesDist_le_restrictVerts D S x y)
  by_cases hr : G.Reachable x y
  · have hxS : x ∈ S := left_mem_pathSpaceVerts_of_reachable hr
    have hyS : y ∈ S := right_mem_pathSpaceVerts_of_reachable hr
    rw [Matrix.connesDist_le_iff_real]; intro b hb; classical
    let attach (u : V) (hu : u ∉ S) : Prop :=
      ∃ s ∈ S, ∃ k : (Sᶜ : Set V), (G.induce Sᶜ).Reachable ⟨u, hu⟩ k ∧ G.Adj s k.1
    let a : V → ℝ := fun u ↦
      if hu : u ∈ S then b u else if h : attach u hu then b h.choose else 0
    have hcomm : ⁅Matrix.diagonal a, D⁆ = ⁅Matrix.diagonal b, D.restrictVerts S⁆ := by
      ext i j
      simp only [Matrix.commutator_diagonal_apply, Matrix.restrictVerts_apply]
      by_cases hij : i = j
      · subst hij; simp
      · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
        · simp [a, hi, hj]
        · simp only [hi, hj, and_false, ↓reduceIte, mul_zero]
          by_cases hadj : G.Adj i j
          · have h_att : attach j hj := ⟨i, hi, ⟨j, hj⟩, Reachable.rfl, hadj⟩
            have ⟨hs_mem, k, hreach, hadj_k⟩ := h_att.choose_spec
            have heq : h_att.choose = i :=
              pathSpaceVerts_unique_attachment hs_mem hi hadj_k hadj hreach.symm
            have hai : a i = b i := by simp [a, hi]
            have haj : a j = b i := by
              dsimp only [a]; rw [dite_eq_right_of_eq_false (eq_false hj),
                dite_eq_left_of_eq_true (eq_true h_att), heq]
            rw [hai, haj, sub_self, zero_mul]
          · rw [hD.eq_zero_of_not_adj hij hadj, mul_zero]
        · simp only [hi, hj, false_and, ↓reduceIte, mul_zero]
          by_cases hadj : G.Adj i j
          · have h_att : attach i hi := ⟨j, hj, ⟨i, hi⟩, Reachable.rfl, hadj.symm⟩
            have ⟨hs_mem, k, hreach, hadj_k⟩ := h_att.choose_spec
            have heq : h_att.choose = j :=
              pathSpaceVerts_unique_attachment hs_mem hj hadj_k hadj.symm hreach.symm
            have hai : a i = b j := by
              dsimp only [a]; rw [dite_eq_right_of_eq_false (eq_false hi),
                dite_eq_left_of_eq_true (eq_true h_att), heq]
            have haj : a j = b j := by simp [a, hj]
            rw [hai, haj, sub_self, zero_mul]
          · rw [hD.eq_zero_of_not_adj hij hadj, mul_zero]
        · simp only [hi, hj, false_and, ↓reduceIte, mul_zero]
          by_cases hadj : G.Adj i j
          · have hij_ind : (G.induce Sᶜ).Adj ⟨i, hi⟩ ⟨j, hj⟩ := hadj
            by_cases h_att_i : attach i hi
            · have ⟨s_i, hs_i, k_i, hr_i, hadj_ki⟩ := h_att_i
              have h_att_j : attach j hj :=
                ⟨s_i, hs_i, k_i, hij_ind.symm.reachable.trans hr_i, hadj_ki⟩
              have ⟨hs_i', k_i', hr_i', hadj_ki'⟩ := h_att_i.choose_spec
              have ⟨hs_j', k_j', hr_j', hadj_kj'⟩ := h_att_j.choose_spec
              have heq : h_att_i.choose = h_att_j.choose :=
                pathSpaceVerts_unique_attachment hs_i' hs_j' hadj_ki' hadj_kj'
                  (hr_i'.symm.trans (hij_ind.reachable.trans hr_j'))
              have hai : a i = b h_att_i.choose := by
                dsimp only [a]; rw [dite_eq_right_of_eq_false (eq_false hi),
                  dite_eq_left_of_eq_true (eq_true h_att_i)]
              have haj : a j = b h_att_i.choose := by
                dsimp only [a]; rw [dite_eq_right_of_eq_false (eq_false hj),
                  dite_eq_left_of_eq_true (eq_true h_att_j), ← heq]
              rw [hai, haj, sub_self, zero_mul]
            · have h_att_j : ¬ attach j hj := fun ⟨s_j, hs_j, k_j, hr_j, hadj_kj⟩ ↦
                h_att_i ⟨s_j, hs_j, k_j, hij_ind.reachable.trans hr_j, hadj_kj⟩
              have hai : a i = 0 := by
                dsimp only [a]; rw [dite_eq_right_of_eq_false (eq_false hi),
                  dite_eq_right_of_eq_false (eq_false h_att_i)]
              have haj : a j = 0 := by
                dsimp only [a]; rw [dite_eq_right_of_eq_false (eq_false hj),
                  dite_eq_right_of_eq_false (eq_false h_att_j)]
              rw [hai, haj, sub_self, zero_mul]
          · rw [hD.eq_zero_of_not_adj hij hadj, mul_zero]
    have ha : D.IsAdmissibleDiag a := by
      rw [Matrix.isAdmissibleDiag_real_iff, hcomm]
      exact Matrix.isAdmissibleDiag_real_iff.mp hb
    simpa [a, hxS, hyS] using Matrix.le_connesDist_of_isAdmissibleDiag_real ha x y
  · have hbot : (⊥ : SimpleGraph V).IsCompatibleDirac (D.restrictVerts S) := by
      rw [isCompatibleDirac_iff]
      refine ⟨hD.isSymm.restrictVerts S, fun i j ↦ ?_, fun i j _ _ ↦ ?_⟩
      · classical simp only [Matrix.restrictVerts_apply]
        split_ifs <;> [exact hD.nonneg i j; exact le_rfl]
      · have hiS : i ∉ S := fun ⟨p, _, _⟩ ↦ hr ⟨p⟩
        exact Matrix.restrictVerts_apply_of_not_mem_left D hiS j
    have hnot_bot : ¬ (⊥ : SimpleGraph V).Reachable x y := by simp [hxy]
    rw [hbot.connesDist_eq_top_of_not_reachable hnot_bot,
      hD.connesDist_eq_top_of_not_reachable hr]

/-- **Path-space pruning (induced-subgraph form)**: when `G.Reachable x y`, the Connes spectral
distance on the path-space induced matrix `D.induceVerts (G.pathSpaceVerts x y)` equals
`D.connesDist x y`. -/
theorem IsCompatibleDirac.connesDist_induceVerts_pathSpaceVerts {G : SimpleGraph V}
    {D : Matrix V V ℝ} (hD : G.IsCompatibleDirac D) {x y : V} (hr : G.Reachable x y)
    [Fintype (G.pathSpaceVerts x y)] [DecidableEq (G.pathSpaceVerts x y)] :
    (D.induceVerts (G.pathSpaceVerts x y)).connesDist
        ⟨x, left_mem_pathSpaceVerts_of_reachable hr⟩
        ⟨y, right_mem_pathSpaceVerts_of_reachable hr⟩ =
      D.connesDist x y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [Matrix.connesDist_induceVerts_eq_restrictVerts]
    exact hD.connesDist_restrictVerts_pathSpaceVerts hxy

end PathSpaceMain

end PathSpacePruning

end SimpleGraph
