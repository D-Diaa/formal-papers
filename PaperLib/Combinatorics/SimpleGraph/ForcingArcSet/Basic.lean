/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing

/-!
# Forcing Arc Sets, Chain Arc Sets, and Chain Twists

Under standard Lean axioms, this module develops reusable foundations for arc sets, chain arc
sets, arc sources, arc-isolated vertices, forcing arc sets, zero-forcing duality,
non-backtracking closed walks, and chain-twist paths and cycles on simple graphs (`SimpleGraph V`).

## Main definitions

- `PaperLib.SimpleGraph.IsArcSet`: directed edge subsets containing no opposite orientation.
- `PaperLib.SimpleGraph.IsChainArcSet`: arc sets of in-degree and out-degree at most `1`.
- `PaperLib.SimpleGraph.arcSources`: vertices with no incoming arc.
- `PaperLib.SimpleGraph.IsArcIsolated`: vertices with neither incoming nor outgoing arcs.
- `PaperLib.SimpleGraph.IsForcingArcSet`: arc sets realized by full sequential forcing chains.
- `PaperLib.SimpleGraph.Walk.IsChainTwistPath`: walks with no two consecutive non-arcs.
- `PaperLib.SimpleGraph.Walk.IsChainTwistWalk`: nonempty closed walks with no two cyclically
  consecutive non-arcs.
- `PaperLib.SimpleGraph.Walk.IsNonBacktracking`: closed walks of length at least `3` with no
  cyclically consecutive reverse darts.
- `PaperLib.SimpleGraph.Walk.IsChainTwist`: simple cycles that are closed chain-twist walks.

## Main results

- **Arc sets & chain arc sets**: `_def` and `_iff` characterizations, `PaperLib.SimpleGraph.Iso`
  invariance lemmas (`PaperLib.SimpleGraph.Iso.isArcSet_image_iff`,
  `PaperLib.SimpleGraph.Iso.isChainArcSet_image_iff`, `PaperLib.SimpleGraph.Iso.image_arcSources`,
  `PaperLib.SimpleGraph.Iso.isArcIsolated_image_iff`), and concrete witnesses on `pathGraph 3`
  and `starGraph (0 : Fin 4)`.
- **Forcing arc sets & zero forcing**: `PaperLib.SimpleGraph.IsForcingArcSet.isChainArcSet`,
  `PaperLib.SimpleGraph.IsForcingArcSet.arcSources_eq`,
  `PaperLib.SimpleGraph.IsForcingArcSet.isZeroForcingSet_arcSources`,
  `PaperLib.SimpleGraph.IsForcingArcSet.ncard_arcSources_add_ncard`,
  `PaperLib.SimpleGraph.IsForcingArcSet.zeroForcingNumber_le_natCard_sub_ncard`,
  `PaperLib.SimpleGraph.IsForcingArcSet.zeroForcingNumber_add_ncard_le_natCard`,
  `PaperLib.SimpleGraph.exists_isForcingArcSet_of_isZeroForcingSet`,
  `PaperLib.SimpleGraph.exists_isForcingArcSet_ncard_eq_zGrundyDominationNumber`,
  `PaperLib.SimpleGraph.Iso.isForcingArcSet_image_iff`, and concrete witnesses on `pathGraph 3`
  and `starGraph (0 : Fin 4)`.
- **Chain twists & non-backtracking walks**: subwalk, rotation, and isomorphism invariance,
  `PaperLib.SimpleGraph.Walk.IsCircuit.isNonBacktracking`,
  `PaperLib.SimpleGraph.Walk.IsCycle.isNonBacktracking`, isolation avoidance lemmas
  (`PaperLib.SimpleGraph.Walk.IsChainTwistPath.not_isArcIsolated`,
  `PaperLib.SimpleGraph.Walk.IsChainTwistWalk.not_isArcIsolated`,
  `PaperLib.SimpleGraph.Walk.IsChainTwist.not_isArcIsolated`), and concrete witnesses on
  `pathGraph 3`, `starGraph (0 : Fin 4)`, and `⊤ : SimpleGraph (Fin 3)`.

## References

- L. Hogben, J. C.-H. Lin, and B. L. Shader, *Inverse Problems and Zero Forcing for Graphs*,
  Mathematical Surveys and Monographs, Vol. 270, American Mathematical Society, Providence, RI,
  2022. DOI: `10.1090/surv/270`.
- R. Diestel, *Graph Theory*, Springer-Verlag, Berlin, 2017. DOI: `10.1007/978-3-662-53622-3`.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, London, 2007.
  DOI: `10.1007/978-1-84628-970-5`.
- F. Barioli, W. Barrett, S. Butler, S. M. Cioabă, D. Cvetković, S. M. Fallat, C. Godsil,
  W. Haemers, L. Hogben, R. Mikkelson, S. Narayan, O. Pryporova, I. Sciriha, W. So,
  D. Stevanović, H. van der Holst, K. Vander Meulen, and A. Wangsness, *Zero forcing sets and
  the minimum rank of graphs*, Linear Algebra and its Applications (2007).
  DOI: `10.1016/j.laa.2007.10.009`.
- C. J. Edholm, L. Hogben, M. Huynh, J. LaGrange, and D. D. Row, *Vertex and edge spread of zero
  forcing number, maximum nullity, and minimum rank of a graph*, Linear Algebra and its
  Applications (2010). DOI: `10.1016/j.laa.2010.10.015`.
- F. Barioli, W. Barrett, S. M. Fallat, H. T. Hall, L. Hogben, B. Shader, P. van den Driessche,
  and H. van der Holst, *Parameters Related to Tree-Width, Zero Forcing, and Maximum Nullity of
  a Graph*, Journal of Graph Theory (2012). DOI: `10.1002/jgt.21637`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Arc Sets, Chain Arc Sets, and Arc Sources -/

section ArcSets

variable {V W : Type*}

/-- An **arc set** in a simple graph `G` is a set `F` of ordered vertex pairs such that every
pair `(u, v) ∈ F` is an edge of `G` and its opposite orientation `(v, u)` does not belong to `F`.
-/
def IsArcSet (G : SimpleGraph V) (F : Set (V × V)) : Prop :=
  ∀ ⦃u v : V⦄, (u, v) ∈ F → G.Adj u v ∧ (v, u) ∉ F

lemma isArcSet_def (G : SimpleGraph V) (F : Set (V × V)) :
    IsArcSet G F = ∀ ⦃u v : V⦄, (u, v) ∈ F → G.Adj u v ∧ (v, u) ∉ F := by rfl

@[grind =]
lemma isArcSet_iff (G : SimpleGraph V) (F : Set (V × V)) :
    IsArcSet G F ↔ ∀ ⦃u v : V⦄, (u, v) ∈ F → G.Adj u v ∧ (v, u) ∉ F := Iff.rfl

lemma isArcSet_empty (G : SimpleGraph V) : IsArcSet G ∅ := by simp [isArcSet_iff]

lemma IsArcSet.adj_of_mem {G : SimpleGraph V} {F : Set (V × V)} (hF : IsArcSet G F) {u v : V}
    (huv : (u, v) ∈ F) : G.Adj u v :=
  (hF huv).1

lemma IsArcSet.symm_notMem {G : SimpleGraph V} {F : Set (V × V)} (hF : IsArcSet G F) {u v : V}
    (huv : (u, v) ∈ F) : (v, u) ∉ F :=
  (hF huv).2

lemma IsArcSet.ne_of_mem {G : SimpleGraph V} {F : Set (V × V)} (hF : IsArcSet G F) {u v : V}
    (huv : (u, v) ∈ F) : u ≠ v :=
  G.ne_of_adj (hF.adj_of_mem huv)

lemma IsArcSet.mono {G : SimpleGraph V} {F₁ F₂ : Set (V × V)} (hF₂ : IsArcSet G F₂)
    (hsub : F₁ ⊆ F₂) : IsArcSet G F₁ := fun _ _ h ↦
  ⟨(hF₂ (hsub h)).1, fun hsymm ↦ (hF₂ (hsub h)).2 (hsub hsymm)⟩

lemma IsArcSet.image {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {F : Set (V × V)}
    (hF : IsArcSet G F) : IsArcSet H (Prod.map e e '' F) := by
  intro x y hxy
  obtain ⟨⟨u, v⟩, huv, hp⟩ := hxy
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hp
  have hadj := (hF huv).1
  have hsymm := (hF huv).2
  refine ⟨e.map_adj_iff.mpr hadj, fun hrev ↦ hsymm ?_⟩
  exact (e.injective.prodMap e.injective).mem_set_image.mp hrev

lemma Iso.isArcSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (F : Set (V × V)) : IsArcSet H (Prod.map e e '' F) ↔ IsArcSet G F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image e⟩
  have hback := h.image e.symm
  rwa [← Set.image_comp, show Prod.map (⇑e.symm) (⇑e.symm) ∘ Prod.map (⇑e) (⇑e) = id by
    ext ⟨u, v⟩ <;> simp, Set.image_id] at hback

/-- A **chain arc set** in `G` is an arc set in which every vertex has out-degree at most `1` and
in-degree at most `1` with respect to `F`. -/
def IsChainArcSet (G : SimpleGraph V) (F : Set (V × V)) : Prop :=
  IsArcSet G F ∧
    (∀ ⦃u v₁ v₂ : V⦄, (u, v₁) ∈ F → (u, v₂) ∈ F → v₁ = v₂) ∧
    (∀ ⦃u₁ u₂ v : V⦄, (u₁, v) ∈ F → (u₂, v) ∈ F → u₁ = u₂)

lemma isChainArcSet_def (G : SimpleGraph V) (F : Set (V × V)) :
    IsChainArcSet G F =
      (IsArcSet G F ∧
        (∀ ⦃u v₁ v₂ : V⦄, (u, v₁) ∈ F → (u, v₂) ∈ F → v₁ = v₂) ∧
        (∀ ⦃u₁ u₂ v : V⦄, (u₁, v) ∈ F → (u₂, v) ∈ F → u₁ = u₂)) := by rfl

@[grind =]
lemma isChainArcSet_iff (G : SimpleGraph V) (F : Set (V × V)) :
    IsChainArcSet G F ↔
      (∀ ⦃u v : V⦄, (u, v) ∈ F → G.Adj u v ∧ (v, u) ∉ F) ∧
        (∀ ⦃u v₁ v₂ : V⦄, (u, v₁) ∈ F → (u, v₂) ∈ F → v₁ = v₂) ∧
        (∀ ⦃u₁ u₂ v : V⦄, (u₁, v) ∈ F → (u₂, v) ∈ F → u₁ = u₂) := Iff.rfl

lemma isChainArcSet_empty (G : SimpleGraph V) : IsChainArcSet G ∅ := by simp [isChainArcSet_iff]

lemma IsChainArcSet.isArcSet {G : SimpleGraph V} {F : Set (V × V)} (hF : IsChainArcSet G F) :
    IsArcSet G F := hF.1

lemma IsChainArcSet.eq_of_fst_eq {G : SimpleGraph V} {F : Set (V × V)} (hF : IsChainArcSet G F)
    {u v₁ v₂ : V} (h₁ : (u, v₁) ∈ F) (h₂ : (u, v₂) ∈ F) : v₁ = v₂ :=
  hF.2.1 h₁ h₂

lemma IsChainArcSet.eq_of_snd_eq {G : SimpleGraph V} {F : Set (V × V)} (hF : IsChainArcSet G F)
    {u₁ u₂ v : V} (h₁ : (u₁, v) ∈ F) (h₂ : (u₂, v) ∈ F) : u₁ = u₂ :=
  hF.2.2 h₁ h₂

lemma IsChainArcSet.mono {G : SimpleGraph V} {F₁ F₂ : Set (V × V)} (hF₂ : IsChainArcSet G F₂)
    (hsub : F₁ ⊆ F₂) : IsChainArcSet G F₁ :=
  ⟨hF₂.isArcSet.mono hsub,
    fun _ _ _ h₁ h₂ ↦ hF₂.eq_of_fst_eq (hsub h₁) (hsub h₂),
    fun _ _ _ h₁ h₂ ↦ hF₂.eq_of_snd_eq (hsub h₁) (hsub h₂)⟩

lemma IsChainArcSet.image {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {F : Set (V × V)}
    (hF : IsChainArcSet G F) : IsChainArcSet H (Prod.map e e '' F) := by
  refine ⟨(Iso.isArcSet_image_iff e F).mpr hF.isArcSet, ?_, ?_⟩
  · intro x y₁ y₂ h₁ h₂
    obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v₁, rfl⟩ := e.surjective y₁
    obtain ⟨v₂, rfl⟩ := e.surjective y₂
    have hv₁ : (u, v₁) ∈ F := (e.injective.prodMap e.injective).mem_set_image.mp h₁
    have hv₂ : (u, v₂) ∈ F := (e.injective.prodMap e.injective).mem_set_image.mp h₂
    exact congrArg e (hF.eq_of_fst_eq hv₁ hv₂)
  · intro x₁ x₂ y h₁ h₂
    obtain ⟨u₁, rfl⟩ := e.surjective x₁
    obtain ⟨u₂, rfl⟩ := e.surjective x₂
    obtain ⟨v, rfl⟩ := e.surjective y
    have hu₁ : (u₁, v) ∈ F := (e.injective.prodMap e.injective).mem_set_image.mp h₁
    have hu₂ : (u₂, v) ∈ F := (e.injective.prodMap e.injective).mem_set_image.mp h₂
    exact congrArg e (hF.eq_of_snd_eq hu₁ hu₂)

lemma Iso.isChainArcSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (F : Set (V × V)) : IsChainArcSet H (Prod.map e e '' F) ↔ IsChainArcSet G F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image e⟩
  have hback := h.image e.symm
  rwa [← Set.image_comp, show Prod.map (⇑e.symm) (⇑e.symm) ∘ Prod.map (⇑e) (⇑e) = id by
    ext ⟨u, v⟩ <;> simp, Set.image_id] at hback

/-- The set of **arc sources** of `F`: vertices with no incoming arc in `F`. -/
def arcSources (F : Set (V × V)) : Set V :=
  {v : V | ∀ u : V, (u, v) ∉ F}

lemma arcSources_def (F : Set (V × V)) :
    arcSources F = {v : V | ∀ u : V, (u, v) ∉ F} := by rfl

@[simp, grind =]
lemma mem_arcSources (F : Set (V × V)) (v : V) :
    v ∈ arcSources F ↔ ∀ u : V, (u, v) ∉ F := Iff.rfl

@[simp]
lemma arcSources_empty : arcSources (∅ : Set (V × V)) = Set.univ := by ext v; simp

lemma arcSources_anti {F₁ F₂ : Set (V × V)} (hsub : F₁ ⊆ F₂) : arcSources F₂ ⊆ arcSources F₁ :=
  fun _ hv u hu ↦ hv u (hsub hu)

lemma arcSources_image_equiv (e : V ≃ W) (F : Set (V × V)) :
    e '' arcSources F = arcSources (Prod.map e e '' F) := by
  ext w
  obtain ⟨v, rfl⟩ := e.surjective w
  simp only [e.injective.mem_set_image, mem_arcSources]
  refine ⟨fun hv x hx ↦ ?_, fun hw u hu ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := e.surjective x
    exact hv u ((e.injective.prodMap e.injective).mem_set_image.mp hx)
  · exact hw (e u) ((e.injective.prodMap e.injective).mem_set_image.mpr hu)

lemma Iso.image_arcSources {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (F : Set (V × V)) : e '' arcSources F = arcSources (Prod.map e e '' F) :=
  arcSources_image_equiv e.toEquiv F

/-- A vertex `v` is **arc-isolated** with respect to `F` if it has neither incoming nor outgoing
arcs in `F`. -/
def IsArcIsolated (F : Set (V × V)) (v : V) : Prop :=
  (∀ u, (u, v) ∉ F) ∧ (∀ w, (v, w) ∉ F)

lemma isArcIsolated_def (F : Set (V × V)) (v : V) :
    IsArcIsolated F v = ((∀ u, (u, v) ∉ F) ∧ (∀ w, (v, w) ∉ F)) := by rfl

@[grind =]
lemma isArcIsolated_iff (F : Set (V × V)) (v : V) :
    IsArcIsolated F v ↔ (∀ u, (u, v) ∉ F) ∧ (∀ w, (v, w) ∉ F) := Iff.rfl

lemma isArcIsolated_iff_mem_arcSources_and (F : Set (V × V)) (v : V) :
    IsArcIsolated F v ↔ v ∈ arcSources F ∧ ∀ w, (v, w) ∉ F := Iff.rfl

lemma IsArcIsolated.mem_arcSources {F : Set (V × V)} {v : V} (hv : IsArcIsolated F v) :
    v ∈ arcSources F := hv.1

lemma IsArcIsolated.in_notMem {F : Set (V × V)} {v : V} (hv : IsArcIsolated F v) (u : V) :
    (u, v) ∉ F := hv.1 u

lemma IsArcIsolated.out_notMem {F : Set (V × V)} {v : V} (hv : IsArcIsolated F v) (w : V) :
    (v, w) ∉ F := hv.2 w

lemma isArcIsolated_empty (v : V) : IsArcIsolated (∅ : Set (V × V)) v := by simp [isArcIsolated_iff]

lemma isArcIsolated_image_equiv (e : V ≃ W) (F : Set (V × V)) (v : V) :
    IsArcIsolated (Prod.map e e '' F) (e v) ↔ IsArcIsolated F v := by
  simp only [isArcIsolated_iff]
  refine and_congr ⟨fun h u hu ↦ h (e u) ((e.injective.prodMap e.injective).mem_set_image.mpr hu),
      fun h x hx ↦ ?_⟩
    ⟨fun h w hw ↦ h (e w) ((e.injective.prodMap e.injective).mem_set_image.mpr hw),
      fun h y hy ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := e.surjective x
    exact h u ((e.injective.prodMap e.injective).mem_set_image.mp hx)
  · obtain ⟨w, rfl⟩ := e.surjective y
    exact h w ((e.injective.prodMap e.injective).mem_set_image.mp hy)

lemma Iso.isArcIsolated_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (F : Set (V × V)) (v : V) :
    IsArcIsolated (Prod.map e e '' F) (e v) ↔ IsArcIsolated F v :=
  isArcIsolated_image_equiv e.toEquiv F v

/-! ### Witnesses for Arc Sets, Chain Arc Sets, and Arc Sources -/

/-- Positive witness for `IsArcSet` on `pathGraph 3`. -/
theorem isArcSet_pathGraph_three :
    IsArcSet (pathGraph 3) ({(0, 1), (1, 2)} : Set (Fin 3 × Fin 3)) := by
  intro u v huv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at huv ⊢
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [pathGraph_adj]

/-- Negative witness for `IsArcSet` on `pathGraph 3`: symmetric arcs are forbidden. -/
theorem not_isArcSet_pathGraph_three_symm :
    ¬ IsArcSet (pathGraph 3) ({(0, 1), (1, 0)} : Set (Fin 3 × Fin 3)) := by
  intro h
  have h0 := h (u := 0) (v := 1) (by simp)
  exact h0.2 (by simp)

/-- Negative witness for `IsArcSet` on `pathGraph 3`: non-adjacent pairs are forbidden. -/
theorem not_isArcSet_pathGraph_three_nonadj :
    ¬ IsArcSet (pathGraph 3) ({(0, 2)} : Set (Fin 3 × Fin 3)) := by
  intro h
  have hadj : (pathGraph 3).Adj 0 2 := (h (by simp)).1
  simp [pathGraph_adj] at hadj

/-- Positive witness for `IsChainArcSet` on `pathGraph 3`. -/
theorem isChainArcSet_pathGraph_three :
    IsChainArcSet (pathGraph 3) ({(0, 1), (1, 2)} : Set (Fin 3 × Fin 3)) := by
  refine ⟨isArcSet_pathGraph_three, ?_, ?_⟩
  · intro u v₁ v₂ h₁ h₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h2, rfl⟩ | ⟨h2, rfl⟩ <;>
      simp_all
  · intro u₁ u₂ v h₁ h₂
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
      simp_all

/-- Negative witness for `IsChainArcSet` on `pathGraph 3`: an arc set with out-degree `2`. -/
theorem not_isChainArcSet_pathGraph_three_out :
    ¬ IsChainArcSet (pathGraph 3) ({(1, 0), (1, 2)} : Set (Fin 3 × Fin 3)) := by
  intro h
  have heq : (0 : Fin 3) = 2 := h.eq_of_fst_eq (u := 1) (by simp) (by simp)
  omega

/-- Negative witness for `IsChainArcSet` on `pathGraph 3`: an arc set with in-degree `2`. -/
theorem not_isChainArcSet_pathGraph_three_in :
    ¬ IsChainArcSet (pathGraph 3) ({(0, 1), (2, 1)} : Set (Fin 3 × Fin 3)) := by
  intro h
  have heq : (0 : Fin 3) = 2 := h.eq_of_snd_eq (v := 1) (by simp) (by simp)
  omega

/-- The arc sources of `{(0, 1), (1, 2)}` in `Fin 3` are `{0}`. -/
theorem arcSources_pathGraph_three :
    arcSources ({(0, 1), (1, 2)} : Set (Fin 3 × Fin 3)) = {0} := by
  ext v
  fin_cases v <;> simp

/-- Positive witness for `IsArcIsolated`: vertex `2` has no incident arcs in `{(0, 1)}`. -/
theorem isArcIsolated_pathGraph_three :
    IsArcIsolated ({(0, 1)} : Set (Fin 3 × Fin 3)) 2 := by
  simp [isArcIsolated_iff]

/-- Negative witness for `IsArcIsolated`: vertex `0` is not arc-isolated in `{(0, 1), (1, 2)}`. -/
theorem not_isArcIsolated_pathGraph_three :
    ¬ IsArcIsolated ({(0, 1), (1, 2)} : Set (Fin 3 × Fin 3)) 0 := by
  intro h
  exact h.out_notMem 1 (by simp)

end ArcSets

/-! ### 2. Forcing Arc Sets and Zero Forcing Duality -/

section ForcingArcSets

variable {V W : Type*}

/-- A **forcing arc set** in `G` is a set `F` of directed edges realized as the set of forcing
steps `(u, v)` of a sequential forcing chain `L` starting from some vertex set `B` that
together with the forced targets covers all vertices of `G`. -/
def IsForcingArcSet (G : SimpleGraph V) (F : Set (V × V)) : Prop :=
  ∃ (B : Set V) (L : List (V × V)),
    G.IsForcingSeq B L ∧ B ∪ {v | v ∈ L.map Prod.snd} = Set.univ ∧ ∀ p, p ∈ F ↔ p ∈ L

lemma isForcingArcSet_def (G : SimpleGraph V) (F : Set (V × V)) :
    IsForcingArcSet G F =
      ∃ (B : Set V) (L : List (V × V)),
        G.IsForcingSeq B L ∧ B ∪ {v | v ∈ L.map Prod.snd} = Set.univ ∧ ∀ p, p ∈ F ↔ p ∈ L :=
  by rfl

@[grind =]
lemma isForcingArcSet_iff (G : SimpleGraph V) (F : Set (V × V)) :
    IsForcingArcSet G F ↔
      ∃ (B : Set V) (L : List (V × V)),
        G.IsForcingSeq B L ∧ B ∪ {v | v ∈ L.map Prod.snd} = Set.univ ∧ ∀ p, p ∈ F ↔ p ∈ L :=
  Iff.rfl

lemma isForcingArcSet_empty (G : SimpleGraph V) : IsForcingArcSet G ∅ := by
  refine ⟨Set.univ, [], G.isForcingSeq_nil Set.univ, by simp, fun p ↦ by simp⟩

lemma IsForcingArcSet.finite {G : SimpleGraph V} {F : Set (V × V)} (hF : IsForcingArcSet G F) :
    F.Finite := by
  obtain ⟨_, L, _, _, hmem⟩ := hF
  exact (List.finite_toSet L).subset fun _ hp ↦ (hmem _).mp hp

private lemma Iso.forcingPrefix_map {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (B : Set V) (L : List (V × V)) (k : ℕ) :
    forcingPrefix (e '' B) (L.map (Prod.map e e)) k = e '' forcingPrefix B L k := by
  ext w
  obtain ⟨v, rfl⟩ := e.surjective w
  simp only [mem_forcingPrefix, e.injective.mem_set_image, ← List.map_take, List.map_map,
    List.mem_map]
  refine or_congr_right ⟨fun ⟨p, hp, hpeq⟩ ↦ ?_, fun ⟨p, hp, hpeq⟩ ↦ ?_⟩
  · exact ⟨p, hp, e.injective hpeq⟩
  · exact ⟨p, hp, congrArg e hpeq⟩

lemma Iso.isForcingSeq_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (B : Set V) (L : List (V × V)) :
    H.IsForcingSeq (e '' B) (L.map (Prod.map e e)) ↔ G.IsForcingSeq B L := by
  simp only [isForcingSeq_iff]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · have hi : i.1 < (L.map (Prod.map e e)).length := by simp
    have hstep := h ⟨i.1, hi⟩
    simp only [Fin.getElem_fin, List.getElem_map, Prod.map_fst, Prod.map_snd,
      Iso.forcingPrefix_map e] at hstep
    exact (e.zeroForces_iff _ _ _).mp hstep
  · have hi : i.1 < L.length := by simpa using i.2
    have hstep := (e.zeroForces_iff (forcingPrefix B L i.1) L[i.1].1 L[i.1].2).mpr (h ⟨i.1, hi⟩)
    simpa [Fin.getElem_fin, List.getElem_map, Iso.forcingPrefix_map e] using hstep

lemma IsForcingArcSet.image {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {F : Set (V × V)} (hF : IsForcingArcSet G F) :
    IsForcingArcSet H (Prod.map e e '' F) := by
  obtain ⟨B, L, hL, huniv, hmem⟩ := hF
  refine ⟨e '' B, L.map (Prod.map e e), (Iso.isForcingSeq_map_iff e B L).mpr hL, ?_, fun q ↦ ?_⟩
  · have himg : {w : W | w ∈ (L.map (Prod.map e e)).map Prod.snd} =
        e '' {v : V | v ∈ L.map Prod.snd} := by
      ext w
      obtain ⟨v, rfl⟩ := e.surjective w
      simp only [Set.mem_ofPred_eq, List.map_map, List.mem_map, e.injective.mem_set_image]
      refine ⟨fun ⟨p, hp, hpv⟩ ↦ ⟨p, hp, e.injective hpv⟩,
        fun ⟨p, hp, hpv⟩ ↦ ⟨p, hp, congrArg e hpv⟩⟩
    rw [himg, ← Set.image_union, huniv, Set.image_univ, e.surjective.range_eq]
  · obtain ⟨p, rfl⟩ := (e.surjective.prodMap e.surjective) q
    rw [(e.injective.prodMap e.injective).mem_set_image, hmem p]
    exact ⟨fun hp ↦ List.mem_map_of_mem hp, fun hp ↦ by
      obtain ⟨p', hp', hpeq⟩ := List.mem_map.mp hp
      exact (e.injective.prodMap e.injective) hpeq ▸ hp'⟩

lemma Iso.isForcingArcSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (F : Set (V × V)) : IsForcingArcSet H (Prod.map e e '' F) ↔ IsForcingArcSet G F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.image e⟩
  have hback := h.image e.symm
  rwa [← Set.image_comp, show Prod.map (⇑e.symm) (⇑e.symm) ∘ Prod.map (⇑e) (⇑e) = id by
    ext ⟨u, v⟩ <;> simp, Set.image_id] at hback

/-- Every forcing arc set in `G` is a chain arc set in `G`. -/
theorem IsForcingArcSet.isChainArcSet {G : SimpleGraph V} {F : Set (V × V)}
    (hF : IsForcingArcSet G F) : IsChainArcSet G F := by
  obtain ⟨B, L, hL, _, hmem⟩ := hF
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ((hmem (u, v)).mp huv)
    have hzi := hL ⟨i, hi⟩
    simp only [Fin.getElem_fin, heq] at hzi
    refine ⟨hzi.2.2.1, fun hvu ↦ ?_⟩
    obtain ⟨j, hj, heq'⟩ := List.getElem_of_mem ((hmem (v, u)).mp hvu)
    have hzj := hL ⟨j, hj⟩
    simp only [Fin.getElem_fin, heq'] at hzj
    rcases le_total i j with hij | hji
    · exact hzj.2.1 (forcingPrefix_mono B L hij hzi.1)
    · exact hzi.2.1 (forcingPrefix_mono B L hji hzj.1)
  · intro u v₁ v₂ h₁ h₂
    obtain ⟨i, hi, heq₁⟩ := List.getElem_of_mem ((hmem (u, v₁)).mp h₁)
    obtain ⟨j, hj, heq₂⟩ := List.getElem_of_mem ((hmem (u, v₂)).mp h₂)
    have aux : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length) {a b : V},
        L[i] = (u, a) → L[j] = (u, b) → i ≤ j → a = b := by
      intro i j hi hj a b ha hb hij
      have hzi := hL ⟨i, hi⟩
      have hzj := hL ⟨j, hj⟩
      simp only [Fin.getElem_fin, ha, hb] at hzi hzj
      have hbnot : b ∉ forcingPrefix B L i :=
        fun hmem' ↦ hzj.2.1 (forcingPrefix_mono B L hij hmem')
      exact (hzi.2.2.2 b hzj.2.2.1 hbnot).symm
    rcases le_total i j with hij | hji
    · exact aux hi hj heq₁ heq₂ hij
    · exact (aux hj hi heq₂ heq₁ hji).symm
  · intro u₁ u₂ v h₁ h₂
    obtain ⟨i, hi, heq₁⟩ := List.getElem_of_mem ((hmem (u₁, v)).mp h₁)
    obtain ⟨j, hj, heq₂⟩ := List.getElem_of_mem ((hmem (u₂, v)).mp h₂)
    have hinj := List.nodup_iff_injective_getElem.mp hL.nodup_map_snd
    have hsnd : (L.map Prod.snd)[i]'(by simpa using hi) =
        (L.map Prod.snd)[j]'(by simpa using hj) := by
      simp [heq₁, heq₂]
    have hij : i = j := Fin.val_eq_of_eq (hinj (a₁ := ⟨i, by simpa using hi⟩)
      (a₂ := ⟨j, by simpa using hj⟩) hsnd)
    subst hij
    exact Prod.ext_iff.mp (heq₁.symm.trans heq₂) |>.1

lemma IsForcingArcSet.isArcSet {G : SimpleGraph V} {F : Set (V × V)} (hF : IsForcingArcSet G F) :
    IsArcSet G F :=
  hF.isChainArcSet.isArcSet

/-- For any forcing sequence `L` from `B` covering all of `V` and realizing `F`, the arc sources
of `F` coincide with the initial set `B`. -/
theorem IsForcingArcSet.arcSources_eq {G : SimpleGraph V} {B : Set V} {L : List (V × V)}
    {F : Set (V × V)} (hL : G.IsForcingSeq B L) (huniv : B ∪ {v | v ∈ L.map Prod.snd} = Set.univ)
    (hmem : ∀ p, p ∈ F ↔ p ∈ L) : arcSources F = B := by
  ext v
  simp only [mem_arcSources]
  refine ⟨fun hv ↦ ?_, fun hvB u hu ↦ ?_⟩
  · have hv' : v ∈ B ∪ {w | w ∈ L.map Prod.snd} := huniv ▸ Set.mem_univ v
    refine hv'.resolve_right fun hLmem ↦ ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hLmem
    exact hv p.1 ((hmem (p.1, p.2)).mpr hp)
  · have hvL : v ∈ {w | w ∈ L.map Prod.snd} :=
      List.mem_map.mpr ⟨(u, v), (hmem (u, v)).mp hu, rfl⟩
    exact Set.disjoint_left.mp hL.disjoint_targets hvB hvL

/-- The arc sources of any forcing arc set form a zero forcing set of `G`. -/
theorem IsForcingArcSet.isZeroForcingSet_arcSources {G : SimpleGraph V} {F : Set (V × V)}
    (hF : IsForcingArcSet G F) : G.IsZeroForcingSet (arcSources F) := by
  obtain ⟨B, L, hL, huniv, hmem⟩ := hF
  rw [IsForcingArcSet.arcSources_eq hL huniv hmem]
  exact isZeroForcingSet_of_isForcingSeq hL huniv

/-- On a finite graph, the arc sources and the arcs of any forcing arc set satisfy
`|(arcSources F)| + |F| = |V|`. -/
theorem IsForcingArcSet.ncard_arcSources_add_ncard [Finite V] {G : SimpleGraph V}
    {F : Set (V × V)} (hF : IsForcingArcSet G F) :
    (arcSources F).ncard + F.ncard = Nat.card V := by
  classical
  obtain ⟨B, L, hL, huniv, hmem⟩ := hF
  have hLnodup : L.Nodup := List.Nodup.of_map Prod.snd hL.nodup_map_snd
  have hFcard : F.ncard = L.length := by
    rw [show F = (L.toFinset : Set (V × V)) by ext p; simp [hmem],
      Set.ncard_coe_finset, List.toFinset_card_of_nodup hLnodup]
  have hTcard : ({v : V | v ∈ L.map Prod.snd} : Set V).ncard = L.length := by
    rw [show ({v : V | v ∈ L.map Prod.snd} : Set V) = ((L.map Prod.snd).toFinset : Set V) by
        ext v; simp,
      Set.ncard_coe_finset, List.toFinset_card_of_nodup hL.nodup_map_snd, List.length_map]
  rw [IsForcingArcSet.arcSources_eq hL huniv hmem, hFcard, ← hTcard,
    ← Set.ncard_union_eq hL.disjoint_targets (Set.toFinite _) (Set.toFinite _), huniv,
    Set.ncard_univ]

/-- Any forcing arc set `F` on a finite graph satisfies `G.zeroForcingNumber + F.ncard ≤ |V|`. -/
theorem IsForcingArcSet.zeroForcingNumber_add_ncard_le_natCard [Finite V] {G : SimpleGraph V}
    {F : Set (V × V)} (hF : IsForcingArcSet G F) :
    G.zeroForcingNumber + F.ncard ≤ Nat.card V := by
  have hle := G.zeroForcingNumber_le_of_isZeroForcingSet hF.isZeroForcingSet_arcSources
  have hsum := hF.ncard_arcSources_add_ncard
  omega

/-- Any forcing arc set `F` on a finite graph satisfies `G.zeroForcingNumber ≤ |V| - F.ncard`. -/
theorem IsForcingArcSet.zeroForcingNumber_le_natCard_sub_ncard [Finite V] {G : SimpleGraph V}
    {F : Set (V × V)} (hF : IsForcingArcSet G F) :
    G.zeroForcingNumber ≤ Nat.card V - F.ncard := by
  have h := hF.zeroForcingNumber_add_ncard_le_natCard
  omega

/-- Every zero forcing set `B` in a finite graph is the arc-source set of a forcing arc set `F`
satisfying `B.ncard + F.ncard = Nat.card V`. -/
theorem exists_isForcingArcSet_of_isZeroForcingSet [Finite V] {G : SimpleGraph V} {B : Set V}
    (hB : G.IsZeroForcingSet B) :
    ∃ F : Set (V × V), IsForcingArcSet G F ∧ arcSources F = B ∧ B.ncard + F.ncard = Nat.card V := by
  obtain ⟨L, hL, _, _, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hB
  let F : Set (V × V) := {p | p ∈ L}
  have hF : IsForcingArcSet G F := ⟨B, L, hL, huniv, fun _ ↦ Iff.rfl⟩
  have hsrc : arcSources F = B := IsForcingArcSet.arcSources_eq hL huniv fun _ ↦ Iff.rfl
  have hcard := hF.ncard_arcSources_add_ncard
  rw [hsrc] at hcard
  exact ⟨F, hF, hsrc, hcard⟩

/-- Every finite graph admits a forcing arc set of cardinality `G.zGrundyDominationNumber`. -/
theorem exists_isForcingArcSet_ncard_eq_zGrundyDominationNumber [Finite V] (G : SimpleGraph V) :
    ∃ F : Set (V × V), IsForcingArcSet G F ∧ F.ncard = G.zGrundyDominationNumber := by
  obtain ⟨B, hB, hBcard⟩ := G.exists_isZeroForcingSet_ncard_eq
  obtain ⟨F, hF, _, hsum⟩ := exists_isForcingArcSet_of_isZeroForcingSet hB
  have hdual := G.zGrundyDominationNumber_add_zeroForcingNumber_eq_natCard
  exact ⟨F, hF, by omega⟩

/-! ### Witnesses for Forcing Arc Sets -/

/-- Positive witness for `IsForcingArcSet` on `pathGraph 3`: `{(0, 1), (1, 2)}` is forced from
`{0}`. -/
theorem isForcingArcSet_pathGraph_three :
    IsForcingArcSet (pathGraph 3) ({(0, 1), (1, 2)} : Set (Fin 3 × Fin 3)) := by
  refine ⟨{0}, [(0, 1), (1, 2)], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨by simp, by simp, by simp [pathGraph_adj], fun w hw hwP ↦ ?_⟩
      fin_cases w <;> simp_all [pathGraph_adj]
    · refine ⟨by simp, by simp, by simp [pathGraph_adj], fun w hw hwP ↦ ?_⟩
      fin_cases w <;> simp_all [pathGraph_adj]
  · ext v
    fin_cases v <;> simp
  · intro p
    simp

/-- Negative witness for `IsForcingArcSet` on `pathGraph 3`: `{(1, 0), (1, 2)}` is an arc set
that is neither a chain arc set nor a forcing arc set. -/
theorem not_isForcingArcSet_pathGraph_three_out :
    ¬ IsForcingArcSet (pathGraph 3) ({(1, 0), (1, 2)} : Set (Fin 3 × Fin 3)) :=
  fun h ↦ not_isChainArcSet_pathGraph_three_out h.isChainArcSet

/-- Positive witness for `IsForcingArcSet` on `starGraph (0 : Fin 4)`: `{(1, 0), (0, 2)}` is a
forcing arc set of size `2` starting from `{1, 3}`. -/
theorem isForcingArcSet_starGraph_four :
    IsForcingArcSet (starGraph (0 : Fin 4)) ({(1, 0), (0, 2)} : Set (Fin 4 × Fin 4)) := by
  refine ⟨{1, 3}, [(1, 0), (0, 2)], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨by simp, by simp, by simp [starGraph_adj], fun w hw hwP ↦ ?_⟩
      fin_cases w <;> simp_all [starGraph_adj]
    · refine ⟨by simp, by simp, by simp [starGraph_adj], fun w hw hwP ↦ ?_⟩
      fin_cases w <;> simp_all [starGraph_adj]
  · ext v
    fin_cases v <;> simp
  · intro p
    simp

/-- Positive witness on `starGraph (0 : Fin 4)`: `{(0, 1), (0, 2), (0, 3)}` is an arc set. -/
theorem isArcSet_starGraph_four_three :
    IsArcSet (starGraph (0 : Fin 4)) ({(0, 1), (0, 2), (0, 3)} : Set (Fin 4 × Fin 4)) := by
  intro u v huv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at huv ⊢
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [starGraph_adj]

/-- Cardinality witness on `starGraph (0 : Fin 4)`: `{(0, 1), (0, 2), (0, 3)}` has size `3`. -/
theorem ncard_starGraph_four_three :
    ({(0, 1), (0, 2), (0, 3)} : Set (Fin 4 × Fin 4)).ncard = 3 := by
  have h1 : (0, (1 : Fin 4)) ∉ ({(0, 2), (0, 3)} : Set (Fin 4 × Fin 4)) := by simp
  have h2 : (0, (2 : Fin 4)) ∉ ({(0, 3)} : Set (Fin 4 × Fin 4)) := by simp
  rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2, Set.ncard_singleton]

/-- Negative witness on `starGraph (0 : Fin 4)`: `{(0, 1), (0, 2), (0, 3)}` is not a chain arc
set. -/
theorem not_isChainArcSet_starGraph_four_three :
    ¬ IsChainArcSet (starGraph (0 : Fin 4)) ({(0, 1), (0, 2), (0, 3)} : Set (Fin 4 × Fin 4)) := by
  intro h
  have heq : (1 : Fin 4) = 2 := h.eq_of_fst_eq (u := 0) (by simp) (by simp)
  omega

/-- Negative witness on `starGraph (0 : Fin 4)`: the size-`3` arc set `{(0, 1), (0, 2), (0, 3)}`
is not a forcing arc set. -/
theorem not_isForcingArcSet_starGraph_four_three :
    ¬ IsForcingArcSet (starGraph (0 : Fin 4))
      ({(0, 1), (0, 2), (0, 3)} : Set (Fin 4 × Fin 4)) :=
  fun h ↦ not_isChainArcSet_starGraph_four_three h.isChainArcSet

end ForcingArcSets

/-! ### 3. Chain-Twist Paths, Closed Walks, Non-Backtracking Walks, and Chain Twists -/

namespace Walk

open _root_.SimpleGraph.Walk

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma isRotated_forall_consecutive {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (hrot : l₁ ~r l₂)
    (h : ∀ i : Fin l₂.length, R l₂[i] (l₂[(i.1 + 1) % l₂.length]'(Nat.mod_lt _ i.pos))) :
    ∀ i : Fin l₁.length, R l₁[i] (l₁[(i.1 + 1) % l₁.length]'(Nat.mod_lt _ i.pos)) := by
  obtain ⟨n, rfl⟩ := hrot.symm
  intro i
  have hlen : (l₂.rotate n).length = l₂.length := List.length_rotate _ _
  have hpos : 0 < l₂.length := hlen ▸ i.pos
  have hmod1 : (i.1 + n) % l₂.length < l₂.length := Nat.mod_lt _ hpos
  let j : Fin l₂.length := ⟨(i.1 + n) % l₂.length, hmod1⟩
  have hmod2 : (j.1 + 1) % l₂.length =
      ((i.1 + 1) % (l₂.rotate n).length + n) % l₂.length := by
    simp only [j, hlen]
    rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_right_comm]
  have hj := h j
  simp only [Fin.getElem_fin, List.getElem_rotate]
  simpa [j, hmod2] using hj

/-- A walk `p` is a **chain-twist path** with respect to `F` if it contains no two consecutive
darts whose underlying ordered pairs lie outside `F`. -/
def IsChainTwistPath (F : Set (V × V)) {u v : V} (p : G.Walk u v) : Prop :=
  ∀ i : ℕ, (hi : i + 1 < p.darts.length) →
    p.darts[i].toProd ∉ F → p.darts[i + 1].toProd ∈ F

lemma isChainTwistPath_def (F : Set (V × V)) {u v : V} (p : G.Walk u v) :
    IsChainTwistPath F p =
      (∀ i : ℕ, (hi : i + 1 < p.darts.length) →
        p.darts[i].toProd ∉ F → p.darts[i + 1].toProd ∈ F) := by rfl

lemma isChainTwistPath_iff (F : Set (V × V)) {u v : V} (p : G.Walk u v) :
    IsChainTwistPath F p ↔
      ∀ i : ℕ, (hi : i + 1 < p.darts.length) →
        p.darts[i].toProd ∉ F → p.darts[i + 1].toProd ∈ F := Iff.rfl

@[simp]
lemma isChainTwistPath_copy (F : Set (V × V)) {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') :
    IsChainTwistPath F (p.copy hu hv) ↔ IsChainTwistPath F p := by
  subst_vars; rfl

@[simp]
lemma isChainTwistPath_nil (F : Set (V × V)) (u : V) :
    IsChainTwistPath F (nil : G.Walk u u) := by
  intro i hi; simp at hi

@[simp]
lemma isChainTwistPath_toWalk (F : Set (V × V)) {u v : V} (h : G.Adj u v) :
    IsChainTwistPath F h.toWalk := by
  intro i hi; simp at hi

lemma isChainTwistPath_cons_iff (F : Set (V × V)) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    IsChainTwistPath F (cons h p) ↔
      IsChainTwistPath F p ∧ (∀ hp : 0 < p.darts.length, (u, v) ∉ F → p.darts[0].toProd ∈ F) := by
  refine ⟨fun hc ↦ ⟨fun i hi hmem ↦ ?_, fun hp hmem ↦ ?_⟩, fun ⟨hp, h0⟩ i hi hmem ↦ ?_⟩
  · simpa using hc (i + 1) (by simpa using Nat.succ_lt_succ hi) (by simpa using hmem)
  · simpa using hc 0 (by simpa using hp) (by simpa using hmem)
  · cases i with
    | zero => exact h0 (by simpa using hi) (by simpa using hmem)
    | succ j => exact hp j (by simpa using hi) (by simpa using hmem)

lemma IsChainTwistPath.cons {F : Set (V × V)} {u v w : V} {p : G.Walk v w}
    (hp : IsChainTwistPath F p) (h : G.Adj u v)
    (h0 : ∀ hpos : 0 < p.darts.length, (u, v) ∉ F → p.darts[0].toProd ∈ F) :
    IsChainTwistPath F (_root_.SimpleGraph.Walk.cons h p) :=
  (isChainTwistPath_cons_iff F h p).mpr ⟨hp, h0⟩

lemma IsChainTwistPath.cons_of_mem {F : Set (V × V)} {u v w : V} {p : G.Walk v w}
    (hp : IsChainTwistPath F p) (h : G.Adj u v) (huv : (u, v) ∈ F) :
    IsChainTwistPath F (_root_.SimpleGraph.Walk.cons h p) :=
  hp.cons h fun _ hnot ↦ absurd huv hnot

lemma IsChainTwistPath.of_cons {F : Set (V × V)} {u v w : V} {h : G.Adj u v} {p : G.Walk v w}
    (hc : IsChainTwistPath F (_root_.SimpleGraph.Walk.cons h p)) : IsChainTwistPath F p :=
  ((isChainTwistPath_cons_iff F h p).mp hc).1

lemma isChainTwistPath_cons_cons_iff (F : Set (V × V)) {u v x w : V}
    (h₁ : G.Adj u v) (h₂ : G.Adj v x) (p : G.Walk x w) :
    IsChainTwistPath F (cons h₁ (cons h₂ p)) ↔
      ((u, v) ∉ F → (v, x) ∈ F) ∧ IsChainTwistPath F (cons h₂ p) := by
  rw [isChainTwistPath_cons_iff, and_comm]
  simp

lemma isChainTwistPath_append_iff (F : Set (V × V)) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    IsChainTwistPath F (p.append q) ↔
      IsChainTwistPath F p ∧ IsChainTwistPath F q ∧
        (∀ (hp : 0 < p.darts.length) (hq : 0 < q.darts.length),
          p.darts[p.darts.length - 1].toProd ∉ F → q.darts[0].toProd ∈ F) := by
  refine ⟨fun h ↦ ⟨fun i hi hmem ↦ ?_, fun i hi hmem ↦ ?_, fun hp hq hmem ↦ ?_⟩,
      fun ⟨hp, hq, hmid⟩ i hi hmem ↦ ?_⟩
  · have hi' : i + 1 < (p.append q).darts.length := by
      rw [darts_append, List.length_append]; omega
    have hmem' : (p.append q).darts[i].toProd ∉ F := by
      simp only [darts_append, List.getElem_append_left (Nat.lt_of_succ_lt hi)]
      exact hmem
    have res := h i hi' hmem'
    simp only [darts_append, List.getElem_append_left hi] at res
    exact res
  · have hi' : p.darts.length + i + 1 < (p.append q).darts.length := by
      rw [darts_append, List.length_append]; omega
    have hge1 : p.darts.length ≤ p.darts.length + i := Nat.le_add_right _ _
    have hmem' : (p.append q).darts[p.darts.length + i].toProd ∉ F := by
      simp only [darts_append, List.getElem_append_right hge1, Nat.add_sub_cancel_left]
      exact hmem
    have res := h (p.darts.length + i) hi' hmem'
    have hge2 : p.darts.length ≤ p.darts.length + i + 1 := by omega
    have hsub : p.darts.length + i + 1 - p.darts.length = i + 1 := by omega
    simp only [darts_append, List.getElem_append_right hge2, hsub] at res
    exact res
  · have hi' : (p.darts.length - 1) + 1 < (p.append q).darts.length := by
      rw [darts_append, List.length_append]; omega
    have hlt : p.darts.length - 1 < p.darts.length := Nat.sub_lt hp Nat.one_pos
    have hle : p.darts.length ≤ (p.darts.length - 1) + 1 := by omega
    have hmem' : (p.append q).darts[p.darts.length - 1].toProd ∉ F := by
      simp only [darts_append, List.getElem_append_left hlt]
      exact hmem
    have res := h (p.darts.length - 1) hi' hmem'
    have hsub : (p.darts.length - 1) + 1 - p.darts.length = 0 := by omega
    simp only [darts_append, List.getElem_append_right hle, hsub] at res
    exact res
  · have hlen : i + 1 < p.darts.length + q.darts.length := by
      rwa [darts_append, List.length_append] at hi
    by_cases hi1 : i + 1 < p.darts.length
    · have hmem' : p.darts[i].toProd ∉ F := by
        simp only [darts_append, List.getElem_append_left (Nat.lt_of_succ_lt hi1)] at hmem
        exact hmem
      simp only [darts_append, List.getElem_append_left hi1]
      exact hp i hi1 hmem'
    · by_cases hi2 : i + 1 = p.darts.length
      · have hposP : 0 < p.darts.length := by omega
        have hposQ : 0 < q.darts.length := by omega
        have hisub : i = p.darts.length - 1 := by omega
        have hmem' : p.darts[p.darts.length - 1].toProd ∉ F := by
          simp only [darts_append] at hmem
          rw [List.getElem_append_left (by omega)] at hmem
          simpa [hisub] using hmem
        have hsub : i + 1 - p.darts.length = 0 := by omega
        simp only [darts_append, List.getElem_append_right (le_of_eq hi2.symm), hsub]
        exact hmid hposP hposQ hmem'
      · have hge : p.darts.length ≤ i := by omega
        have hj : (i - p.darts.length) + 1 < q.darts.length := by omega
        have hmem' : q.darts[i - p.darts.length].toProd ∉ F := by
          simp only [darts_append, List.getElem_append_right hge] at hmem
          exact hmem
        have hge2 : p.darts.length ≤ i + 1 := by omega
        have hadd : i + 1 - p.darts.length = (i - p.darts.length) + 1 := by omega
        simp only [darts_append, List.getElem_append_right hge2, hadd]
        exact hq (i - p.darts.length) hj hmem'

lemma IsChainTwistPath.append {F : Set (V × V)} {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : IsChainTwistPath F p) (hq : IsChainTwistPath F q)
    (hmid : ∀ (hp' : 0 < p.darts.length) (hq' : 0 < q.darts.length),
      p.darts[p.darts.length - 1].toProd ∉ F → q.darts[0].toProd ∈ F) :
    IsChainTwistPath F (p.append q) :=
  (isChainTwistPath_append_iff F p q).mpr ⟨hp, hq, hmid⟩

lemma IsChainTwistPath.of_append_left {F : Set (V × V)} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hpq : IsChainTwistPath F (p.append q)) :
    IsChainTwistPath F p :=
  ((isChainTwistPath_append_iff F p q).mp hpq).1

lemma IsChainTwistPath.of_append_right {F : Set (V × V)} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w} (hpq : IsChainTwistPath F (p.append q)) :
    IsChainTwistPath F q :=
  ((isChainTwistPath_append_iff F p q).mp hpq).2.1

lemma IsChainTwistPath.of_isSubwalk {F : Set (V × V)} {u₁ v₁ u₂ v₂ : V}
    {p₂ : G.Walk u₂ v₂} (h₂ : IsChainTwistPath F p₂) {p₁ : G.Walk u₁ v₁}
    (hsub : p₁.IsSubwalk p₂) : IsChainTwistPath F p₁ := by
  obtain ⟨ru, rv, rfl⟩ := hsub
  exact h₂.of_append_left.of_append_right

lemma IsChainTwistPath.take {F : Set (V × V)} {u v : V} {p : G.Walk u v}
    (hp : IsChainTwistPath F p) (n : ℕ) : IsChainTwistPath F (p.take n) :=
  hp.of_isSubwalk (p.isSubwalk_take n)

lemma IsChainTwistPath.drop {F : Set (V × V)} {u v : V} {p : G.Walk u v}
    (hp : IsChainTwistPath F p) (n : ℕ) : IsChainTwistPath F (p.drop n) :=
  hp.of_isSubwalk (p.isSubwalk_drop n)

lemma IsChainTwistPath.tail {F : Set (V × V)} {u v : V} {p : G.Walk u v}
    (hp : IsChainTwistPath F p) : IsChainTwistPath F p.tail :=
  hp.drop 1

lemma IsChainTwistPath.dropLast {F : Set (V × V)} {u v : V} {p : G.Walk u v}
    (hp : IsChainTwistPath F p) : IsChainTwistPath F p.dropLast :=
  hp.take (p.length - 1)

lemma IsChainTwistPath.takeUntil [DecidableEq V] {F : Set (V × V)} {u v w : V}
    {p : G.Walk u v} (hp : IsChainTwistPath F p) (hw : w ∈ p.support) :
    IsChainTwistPath F (p.takeUntil w hw) :=
  hp.of_isSubwalk (p.isSubwalk_takeUntil hw)

lemma IsChainTwistPath.dropUntil [DecidableEq V] {F : Set (V × V)} {u v w : V}
    {p : G.Walk u v} (hp : IsChainTwistPath F p) (hw : w ∈ p.support) :
    IsChainTwistPath F (p.dropUntil w hw) :=
  hp.of_isSubwalk (p.isSubwalk_dropUntil hw)

/-- No interior vertex of a chain-twist path is arc-isolated. -/
theorem IsChainTwistPath.not_isArcIsolated {F : Set (V × V)} {u v : V} {p : G.Walk u v}
    (hp : IsChainTwistPath F p) {i : ℕ} (hi0 : 0 < i) (hi : i < p.length) :
    ¬ IsArcIsolated F (p.getVert i) := by
  have hi1 : (i - 1) + 1 < p.darts.length := by rw [length_darts]; omega
  have hd0 : p.darts[i - 1].snd = p.getVert i := by
    rw [darts_getElem_eq_getVert (i - 1) (by omega)]
    simp [Nat.sub_add_cancel hi0]
  have hd1 : p.darts[(i - 1) + 1].fst = p.getVert i := by
    rw [darts_getElem_eq_getVert ((i - 1) + 1) hi1]
    simp [Nat.sub_add_cancel hi0]
  intro hiso
  by_cases hmem : p.darts[i - 1].toProd ∈ F
  · have hp0 : (p.darts[i - 1].fst, p.getVert i) = p.darts[i - 1].toProd :=
      Prod.ext rfl hd0.symm
    exact hiso.in_notMem p.darts[i - 1].fst (hp0 ▸ hmem)
  · have hp1 : (p.getVert i, p.darts[(i - 1) + 1].snd) = p.darts[(i - 1) + 1].toProd :=
      Prod.ext hd1.symm rfl
    exact hiso.out_notMem p.darts[(i - 1) + 1].snd (hp1 ▸ hp (i - 1) hi1 hmem)

/-- No interior support entry `p.support[i]` (`1 ≤ i` and `i + 1 < p.support.length`) of a
chain-twist path is arc-isolated. -/
theorem IsChainTwistPath.not_isArcIsolated_support {F : Set (V × V)} {u v : V} {p : G.Walk u v}
    (hp : IsChainTwistPath F p) {i : ℕ} (hi0 : 1 ≤ i) (hi : i + 1 < p.support.length) :
    ¬ IsArcIsolated F p.support[i] := by
  rw [p.support_getElem_eq_getVert]
  exact hp.not_isArcIsolated hi0 (by simp only [length_support] at hi; omega)

lemma isChainTwistPath_map_iff_of_injective {f : G →g H} (hinj : Function.Injective f)
    (F : Set (V × V)) {u v : V} (p : G.Walk u v) :
    IsChainTwistPath (Prod.map f f '' F) (p.map f) ↔ IsChainTwistPath F p := by
  simp only [isChainTwistPath_iff, darts_map, List.length_map]
  refine ⟨fun h i hi hmem ↦ ?_, fun h i hi hmem ↦ ?_⟩
  · have hi' : i < p.darts.length := Nat.lt_of_succ_lt hi
    have hmem' : ((p.darts.map f.mapDart)[i]'(by simpa using hi')).toProd ∉
        Prod.map f f '' F := by
      rw [List.getElem_map]
      exact fun hm ↦ hmem ((hinj.prodMap hinj).mem_set_image.mp hm)
    have res := h i hi hmem'
    rw [List.getElem_map] at res
    exact (hinj.prodMap hinj).mem_set_image.mp res
  · have hi' : i < p.darts.length := Nat.lt_of_succ_lt hi
    have hmem' : p.darts[i].toProd ∉ F := by
      intro hm
      apply hmem
      rw [List.getElem_map]
      exact (hinj.prodMap hinj).mem_set_image.mpr hm
    rw [List.getElem_map]
    exact (hinj.prodMap hinj).mem_set_image.mpr (h i hi hmem')

/-- A closed walk `w` is a **chain-twist walk** with respect to `F` if it is nonempty and
contains no two cyclically consecutive darts whose ordered pairs lie outside `F`. -/
def IsChainTwistWalk (F : Set (V × V)) {u : V} (w : G.Walk u u) : Prop :=
  0 < w.darts.length ∧
    ∀ i : Fin w.darts.length,
      w.darts[i].toProd ∉ F →
        (w.darts[(i.1 + 1) % w.darts.length]'(Nat.mod_lt _ i.pos)).toProd ∈ F

lemma isChainTwistWalk_def (F : Set (V × V)) {u : V} (w : G.Walk u u) :
    IsChainTwistWalk F w =
      (0 < w.darts.length ∧
        ∀ i : Fin w.darts.length,
          w.darts[i].toProd ∉ F →
            (w.darts[(i.1 + 1) % w.darts.length]'(Nat.mod_lt _ i.pos)).toProd ∈ F) := by rfl

lemma isChainTwistWalk_iff (F : Set (V × V)) {u : V} (w : G.Walk u u) :
    IsChainTwistWalk F w ↔
      0 < w.darts.length ∧
        ∀ i : Fin w.darts.length,
          w.darts[i].toProd ∉ F →
            (w.darts[(i.1 + 1) % w.darts.length]'(Nat.mod_lt _ i.pos)).toProd ∈ F := Iff.rfl

@[simp]
lemma isChainTwistWalk_copy (F : Set (V × V)) {u u' : V} (w : G.Walk u u) (hu : u = u') :
    IsChainTwistWalk F (w.copy hu hu) ↔ IsChainTwistWalk F w := by
  subst_vars; rfl

lemma IsChainTwistWalk.length_pos {F : Set (V × V)} {u : V} {w : G.Walk u u}
    (hw : IsChainTwistWalk F w) : 0 < w.length := by
  simpa [length_darts] using hw.1

lemma IsChainTwistWalk.ne_nil {F : Set (V × V)} {u : V} {w : G.Walk u u}
    (hw : IsChainTwistWalk F w) : w ≠ nil := by
  intro h; subst h; simp [isChainTwistWalk_iff] at hw

lemma IsChainTwistWalk.isChainTwistPath {F : Set (V × V)} {u : V} {w : G.Walk u u}
    (hw : IsChainTwistWalk F w) : IsChainTwistPath F w := by
  intro i hi hmem
  have hlt : i < w.darts.length := Nat.lt_of_succ_lt hi
  have hmod : (i + 1) % w.darts.length = i + 1 := Nat.mod_eq_of_lt hi
  have hres := hw.2 ⟨i, hlt⟩ hmem
  simp only [hmod] at hres
  exact hres

lemma IsChainTwistWalk.rotate [DecidableEq V] {F : Set (V × V)} {u x : V} {w : G.Walk u u}
    (hw : IsChainTwistWalk F w) (hx : x ∈ w.support) :
    IsChainTwistWalk F (w.rotate x hx) := by
  have hlen : (w.rotate x hx).darts.length = w.darts.length := (w.rotate_darts x hx).perm.length_eq
  refine ⟨hlen ▸ hw.1, ?_⟩
  exact isRotated_forall_consecutive (R := fun d₁ d₂ ↦ d₁.toProd ∉ F → d₂.toProd ∈ F)
    (w.rotate_darts x hx) hw.2

lemma IsChainTwistWalk.of_rotate [DecidableEq V] {F : Set (V × V)} {u x : V} {w : G.Walk u u}
    {hx : x ∈ w.support} (hw : IsChainTwistWalk F (w.rotate x hx)) :
    IsChainTwistWalk F w := by
  have hlen : w.darts.length = (w.rotate x hx).darts.length :=
    (w.rotate_darts x hx).symm.perm.length_eq
  refine ⟨hlen ▸ hw.1, ?_⟩
  exact isRotated_forall_consecutive (R := fun d₁ d₂ ↦ d₁.toProd ∉ F → d₂.toProd ∈ F)
    (w.rotate_darts x hx).symm hw.2

@[simp]
lemma isChainTwistWalk_rotate [DecidableEq V] (F : Set (V × V)) {u x : V} (w : G.Walk u u)
    (hx : x ∈ w.support) :
    IsChainTwistWalk F (w.rotate x hx) ↔ IsChainTwistWalk F w :=
  ⟨fun h ↦ h.of_rotate, fun h ↦ h.rotate hx⟩

lemma IsChainTwistWalk.not_isArcIsolated_start {F : Set (V × V)} {u : V} {w : G.Walk u u}
    (hw : IsChainTwistWalk F w) : ¬ IsArcIsolated F u := by
  have hpos : 0 < w.darts.length := hw.1
  have hwpos : 0 < w.length := hw.length_pos
  let last : Fin w.darts.length := ⟨w.darts.length - 1, Nat.sub_lt hpos Nat.one_pos⟩
  have hmod : (last.1 + 1) % w.darts.length = 0 := by
    dsimp [last]; rw [Nat.sub_add_cancel hpos, Nat.mod_self]
  have hlast_snd : w.darts[last.1].snd = u := by
    rw [darts_getElem_eq_getVert _ last.2]
    dsimp [last]
    rw [length_darts, Nat.sub_add_cancel hwpos, getVert_length]
  have hzero_fst : w.darts[0].fst = u := by
    rw [darts_getElem_eq_getVert 0 hpos]
    simp
  intro hiso
  by_cases hmem : w.darts[last].toProd ∈ F
  · have hp0 : (w.darts[last].fst, u) = w.darts[last].toProd := Prod.ext rfl hlast_snd.symm
    exact hiso.in_notMem w.darts[last].fst (hp0 ▸ hmem)
  · have hnext := hw.2 last hmem
    simp only [hmod] at hnext
    have hp1 : (u, w.darts[0].snd) = w.darts[0].toProd := Prod.ext hzero_fst.symm rfl
    exact hiso.out_notMem w.darts[0].snd (hp1 ▸ hnext)

/-- No vertex in the support of a chain-twist walk is arc-isolated. -/
theorem IsChainTwistWalk.not_isArcIsolated {F : Set (V × V)} {u : V} {w : G.Walk u u}
    (hw : IsChainTwistWalk F w) {v : V} (hv : v ∈ w.support) : ¬ IsArcIsolated F v := by
  obtain ⟨k, hk_eq, hk_le⟩ := mem_support_iff_exists_getVert.mp hv
  subst v
  by_cases hmid : 0 < k ∧ k < w.length
  · exact hw.isChainTwistPath.not_isArcIsolated hmid.1 hmid.2
  · have hku : w.getVert k = u := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · rw [Nat.le_antisymm hk_le (by omega), w.getVert_length]
    rw [hku]
    exact hw.not_isArcIsolated_start

private lemma Hom.mapDart_toProd (f : G →g H) (d : G.Dart) :
    (f.mapDart d).toProd = Prod.map f f d.toProd := rfl

lemma isChainTwistWalk_map_iff_of_injective {f : G →g H} (hinj : Function.Injective f)
    (F : Set (V × V)) {u : V} (w : G.Walk u u) :
    IsChainTwistWalk (Prod.map f f '' F) (w.map f) ↔ IsChainTwistWalk F w := by
  rw [isChainTwistWalk_iff, isChainTwistWalk_iff]
  have hlen : (w.map f).darts.length = w.darts.length := by simp
  refine and_congr (by rw [hlen]) ⟨fun h i hmem ↦ ?_, fun h i hmem ↦ ?_⟩
  · have hmem' : ((w.map f).darts[i.1]'(by omega)).toProd ∉ Prod.map f f '' F := by
      simp only [darts_map, List.getElem_map, Hom.mapDart_toProd]
      exact fun hm ↦ hmem ((hinj.prodMap hinj).mem_set_image.mp hm)
    have res := h ⟨i.1, by omega⟩ hmem'
    simp only [darts_map, List.length_map, List.getElem_map, Hom.mapDart_toProd] at res
    exact (hinj.prodMap hinj).mem_set_image.mp res
  · have hmem' : (w.darts[i.1]'(by omega)).toProd ∉ F := by
      intro hm
      apply hmem
      simp only [Fin.getElem_fin, darts_map, List.getElem_map, Hom.mapDart_toProd]
      exact (hinj.prodMap hinj).mem_set_image.mpr hm
    have res := h ⟨i.1, by omega⟩ hmem'
    simp only [darts_map, List.length_map, List.getElem_map, Hom.mapDart_toProd]
    exact (hinj.prodMap hinj).mem_set_image.mpr res

/-- A closed walk `w` is **non-backtracking** if it has length at least `3` and no dart is
immediately followed (cyclically) by its reverse dart. -/
def IsNonBacktracking {u : V} (w : G.Walk u u) : Prop :=
  3 ≤ w.darts.length ∧
    ∀ i : Fin w.darts.length,
      w.darts[(i.1 + 1) % w.darts.length]'(Nat.mod_lt _ i.pos) ≠ w.darts[i].symm

lemma isNonBacktracking_def {u : V} (w : G.Walk u u) :
    IsNonBacktracking w =
      (3 ≤ w.darts.length ∧
        ∀ i : Fin w.darts.length,
          w.darts[(i.1 + 1) % w.darts.length]'(Nat.mod_lt _ i.pos) ≠ w.darts[i].symm) := by rfl

lemma isNonBacktracking_iff {u : V} (w : G.Walk u u) :
    IsNonBacktracking w ↔
      3 ≤ w.darts.length ∧
        ∀ i : Fin w.darts.length,
          w.darts[(i.1 + 1) % w.darts.length]'(Nat.mod_lt _ i.pos) ≠ w.darts[i].symm := Iff.rfl

@[simp]
lemma isNonBacktracking_copy {u u' : V} (w : G.Walk u u) (hu : u = u') :
    IsNonBacktracking (w.copy hu hu) ↔ IsNonBacktracking w := by
  subst_vars; rfl

lemma IsNonBacktracking.three_le_length {u : V} {w : G.Walk u u} (hw : IsNonBacktracking w) :
    3 ≤ w.length := by
  simpa [length_darts] using hw.1

/-- Every circuit in a simple graph is non-backtracking. -/
theorem IsCircuit.isNonBacktracking {u : V} {w : G.Walk u u} (hw : w.IsCircuit) :
    IsNonBacktracking w := by
  have h3 : 3 ≤ w.darts.length := by simpa [length_darts] using hw.three_le_length
  refine ⟨h3, fun i heq ↦ ?_⟩
  simp only [Fin.getElem_fin] at heq
  have hnodup : w.edges.Nodup := hw.isTrail.edges_nodup
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
  have hedge : w.edges[(i.1 + 1) % w.darts.length]'(by simpa [edges] using Nat.mod_lt _ i.pos) =
      w.edges[i.1]'(by simpa [edges] using i.2) := by
    rw [getElem_edges_eq_edge_getElem_darts, getElem_edges_eq_edge_getElem_darts, heq,
      Dart.edge_symm]
  have hidx := Fin.val_eq_of_eq (hinj (a₁ := ⟨(i.1 + 1) % w.darts.length,
      by simpa [edges] using Nat.mod_lt _ i.pos⟩)
    (a₂ := ⟨i.1, by simpa [edges] using i.2⟩) hedge)
  dsimp at hidx
  have : i.1 + 1 < w.darts.length ∨ i.1 + 1 = w.darts.length := by omega
  rcases this with hlt | heq'
  · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
  · rw [heq', Nat.mod_self] at hidx; omega

/-- Every cycle in a simple graph is non-backtracking. -/
theorem IsCycle.isNonBacktracking {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    IsNonBacktracking c :=
  IsCircuit.isNonBacktracking hc.isCircuit

lemma IsNonBacktracking.rotate [DecidableEq V] {u x : V} {w : G.Walk u u}
    (hw : IsNonBacktracking w) (hx : x ∈ w.support) : IsNonBacktracking (w.rotate x hx) := by
  have hlen : (w.rotate x hx).darts.length = w.darts.length := (w.rotate_darts x hx).perm.length_eq
  refine ⟨hlen ▸ hw.1, ?_⟩
  exact isRotated_forall_consecutive (R := fun d₁ d₂ ↦ d₂ ≠ d₁.symm) (w.rotate_darts x hx) hw.2

lemma IsNonBacktracking.of_rotate [DecidableEq V] {u x : V} {w : G.Walk u u}
    {hx : x ∈ w.support} (hw : IsNonBacktracking (w.rotate x hx)) : IsNonBacktracking w := by
  have hlen : w.darts.length = (w.rotate x hx).darts.length :=
    (w.rotate_darts x hx).symm.perm.length_eq
  refine ⟨hlen ▸ hw.1, ?_⟩
  exact isRotated_forall_consecutive (R := fun d₁ d₂ ↦ d₂ ≠ d₁.symm)
    (w.rotate_darts x hx).symm hw.2

@[simp]
lemma isNonBacktracking_rotate [DecidableEq V] {u x : V} (w : G.Walk u u) (hx : x ∈ w.support) :
    IsNonBacktracking (w.rotate x hx) ↔ IsNonBacktracking w :=
  ⟨fun h ↦ h.of_rotate, fun h ↦ h.rotate hx⟩

private lemma Hom.mapDart_injective {f : G →g H} (hinj : Function.Injective f) :
    Function.Injective f.mapDart := by
  intro d₁ d₂ h
  apply Dart.ext
  exact (hinj.prodMap hinj) (congrArg Dart.toProd h)

private lemma Hom.mapDart_symm (f : G →g H) (d : G.Dart) :
    (f.mapDart d).symm = f.mapDart d.symm := rfl

lemma isNonBacktracking_map_iff_of_injective {f : G →g H} (hinj : Function.Injective f)
    {u : V} (w : G.Walk u u) :
    IsNonBacktracking (w.map f) ↔ IsNonBacktracking w := by
  rw [isNonBacktracking_iff, isNonBacktracking_iff]
  have hlen : (w.map f).darts.length = w.darts.length := by simp
  refine and_congr (by rw [hlen]) ⟨fun h i hne ↦ ?_, fun h i hne ↦ ?_⟩
  · have hi := i.2
    have hcontra :
        (w.map f).darts[(i.1 + 1) % (w.map f).darts.length]'(Nat.mod_lt _ (by omega)) =
          ((w.map f).darts[i.1]'(by omega)).symm := by
      simp only [darts_map, List.length_map, List.getElem_map, Hom.mapDart_symm]
      exact congrArg f.mapDart (by simpa [Fin.getElem_fin] using hne)
    exact h ⟨i.1, by omega⟩ hcontra
  · have hi := i.2
    have hres := h ⟨i.1, by omega⟩
    simp only [Fin.getElem_fin, darts_map, List.length_map, List.getElem_map,
      Hom.mapDart_symm] at hne
    exact hres ((Hom.mapDart_injective hinj) hne)

/-- A **chain twist** in `G` with respect to `F` is a cycle whose cyclic dart sequence contains
no two consecutive non-arcs of `F`. -/
def IsChainTwist (F : Set (V × V)) {u : V} (c : G.Walk u u) : Prop :=
  c.IsCycle ∧ IsChainTwistWalk F c

lemma isChainTwist_def (F : Set (V × V)) {u : V} (c : G.Walk u u) :
    IsChainTwist F c = (c.IsCycle ∧ IsChainTwistWalk F c) := by rfl

lemma isChainTwist_iff (F : Set (V × V)) {u : V} (c : G.Walk u u) :
    IsChainTwist F c ↔ c.IsCycle ∧ IsChainTwistWalk F c := Iff.rfl

@[simp]
lemma isChainTwist_copy (F : Set (V × V)) {u u' : V} (c : G.Walk u u) (hu : u = u') :
    IsChainTwist F (c.copy hu hu) ↔ IsChainTwist F c := by
  subst_vars; rfl

lemma IsChainTwist.isCycle {F : Set (V × V)} {u : V} {c : G.Walk u u} (hc : IsChainTwist F c) :
    c.IsCycle := hc.1

lemma IsChainTwist.isChainTwistWalk {F : Set (V × V)} {u : V} {c : G.Walk u u}
    (hc : IsChainTwist F c) : IsChainTwistWalk F c := hc.2

lemma IsChainTwist.isNonBacktracking {F : Set (V × V)} {u : V} {c : G.Walk u u}
    (hc : IsChainTwist F c) : IsNonBacktracking c :=
  IsCycle.isNonBacktracking hc.isCycle

lemma IsChainTwist.isChainTwistPath {F : Set (V × V)} {u : V} {c : G.Walk u u}
    (hc : IsChainTwist F c) : IsChainTwistPath F c :=
  hc.isChainTwistWalk.isChainTwistPath

/-- No vertex of a chain twist is arc-isolated. -/
theorem IsChainTwist.not_isArcIsolated {F : Set (V × V)} {u : V} {c : G.Walk u u}
    (hc : IsChainTwist F c) {v : V} (hv : v ∈ c.support) : ¬ IsArcIsolated F v :=
  hc.isChainTwistWalk.not_isArcIsolated hv

lemma IsChainTwist.rotate [DecidableEq V] {F : Set (V × V)} {u x : V} {c : G.Walk u u}
    (hc : IsChainTwist F c) (hx : x ∈ c.support) : IsChainTwist F (c.rotate x hx) :=
  ⟨hc.isCycle.rotate hx, hc.isChainTwistWalk.rotate hx⟩

lemma IsChainTwist.of_rotate [DecidableEq V] {F : Set (V × V)} {u x : V} {c : G.Walk u u}
    {hx : x ∈ c.support} (hc : IsChainTwist F (c.rotate x hx)) : IsChainTwist F c :=
  ⟨hc.isCycle.of_rotate, hc.isChainTwistWalk.of_rotate⟩

@[simp]
lemma isChainTwist_rotate [DecidableEq V] (F : Set (V × V)) {u x : V} (c : G.Walk u u)
    (hx : x ∈ c.support) :
    IsChainTwist F (c.rotate x hx) ↔ IsChainTwist F c :=
  ⟨fun h ↦ h.of_rotate, fun h ↦ h.rotate hx⟩

lemma isChainTwist_map_iff_of_injective {f : G →g H} (hinj : Function.Injective f)
    (F : Set (V × V)) {u : V} (c : G.Walk u u) :
    IsChainTwist (Prod.map f f '' F) (c.map f) ↔ IsChainTwist F c := by
  rw [isChainTwist_iff, isChainTwist_iff, isCycle_map_iff_of_injective hinj,
    isChainTwistWalk_map_iff_of_injective hinj]

end Walk

section WalkIso

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

lemma Iso.isChainTwistPath_map_iff (e : G ≃g H) (F : Set (V × V)) {u v : V} (p : G.Walk u v) :
    Walk.IsChainTwistPath (Prod.map e e '' F) (p.map e.toHom) ↔ Walk.IsChainTwistPath F p :=
  Walk.isChainTwistPath_map_iff_of_injective e.injective F p

lemma Iso.isChainTwistWalk_map_iff (e : G ≃g H) (F : Set (V × V)) {u : V} (w : G.Walk u u) :
    Walk.IsChainTwistWalk (Prod.map e e '' F) (w.map e.toHom) ↔ Walk.IsChainTwistWalk F w :=
  Walk.isChainTwistWalk_map_iff_of_injective e.injective F w

lemma Iso.isNonBacktracking_map_iff (e : G ≃g H) {u : V} (w : G.Walk u u) :
    Walk.IsNonBacktracking (w.map e.toHom) ↔ Walk.IsNonBacktracking w :=
  Walk.isNonBacktracking_map_iff_of_injective e.injective w

lemma Iso.isChainTwist_map_iff (e : G ≃g H) (F : Set (V × V)) {u : V} (c : G.Walk u u) :
    Walk.IsChainTwist (Prod.map e e '' F) (c.map e.toHom) ↔ Walk.IsChainTwist F c :=
  Walk.isChainTwist_map_iff_of_injective e.injective F c

end WalkIso

/-! ### Witnesses for Chain-Twist Walks, Non-Backtracking Walks, and Chain Twists -/

section WalkWitnesses

open _root_.SimpleGraph.Walk (cons nil cons_isCycle_iff isPath_def)

/-- Witness path `0 → 1 → 2` in `pathGraph 3`. -/
def pathWalk012 : (pathGraph 3).Walk 0 2 :=
  cons (v := 1) (by simp [pathGraph_adj])
    (cons (v := 2) (by simp [pathGraph_adj]) nil)

/-- Witness backtracking closed walk `0 → 1 → 2 → 1 → 0` in `pathGraph 3`. -/
def pathBacktrack01210 : (pathGraph 3).Walk 0 0 :=
  cons (v := 1) (by simp [pathGraph_adj])
    (cons (v := 2) (by simp [pathGraph_adj])
      (cons (v := 1) (by simp [pathGraph_adj])
        (cons (v := 0) (by simp [pathGraph_adj]) nil)))

/-- Witness path `1 → 0 → 2` in `starGraph (0 : Fin 4)`. -/
def starWalk102 : (starGraph (0 : Fin 4)).Walk 1 2 :=
  cons (v := 0) (by simp [starGraph_adj])
    (cons (v := 2) (by simp [starGraph_adj]) nil)

/-- Witness triangle cycle `0 → 1 → 2 → 0` in `⊤ : SimpleGraph (Fin 3)`. -/
def triangleCycle012 : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
  cons (v := 1) (by decide)
    (cons (v := 2) (by decide)
      (cons (v := 0) (by decide) nil))

/-- Positive witness for `Walk.IsChainTwistPath` on `pathGraph 3` with alternating arc/non-arc:
`0 → 1 → 2` relative to `{(1, 2)}`. -/
theorem isChainTwistPath_pathGraph_three :
    Walk.IsChainTwistPath ({(1, 2)} : Set (Fin 3 × Fin 3)) pathWalk012 := by
  intro i hi hmem
  rcases i with _ | i
  · simp [pathWalk012]
  · simp [pathWalk012] at hi

/-- Positive witness for `Walk.IsChainTwistPath` on `starGraph (0 : Fin 4)` with a single arc
`(0, 2)` on the path `1 → 0 → 2`. -/
theorem isChainTwistPath_starGraph_four :
    Walk.IsChainTwistPath ({(0, 2)} : Set (Fin 4 × Fin 4)) starWalk102 := by
  intro i hi hmem
  rcases i with _ | i
  · simp [starWalk102]
  · simp [starWalk102] at hi

/-- Negative witness for `Walk.IsChainTwistPath` on `starGraph (0 : Fin 4)`: `1 → 0 → 2` has two
consecutive non-arcs with respect to `{(0, 3)}`. -/
theorem not_isChainTwistPath_starGraph_four :
    ¬ Walk.IsChainTwistPath ({(0, 3)} : Set (Fin 4 × Fin 4)) starWalk102 := by
  intro h
  have hmem := h 0 (by simp [starWalk102]) (by simp [starWalk102])
  simp [starWalk102] at hmem

/-- Negative witness for `Walk.IsNonBacktracking` on `pathGraph 3`: the closed walk
`0 → 1 → 2 → 1 → 0` has length `4 ≥ 3` yet backtracks at vertex `2`. -/
theorem not_isNonBacktracking_pathGraph_three :
    ¬ Walk.IsNonBacktracking pathBacktrack01210 := by
  intro h
  have hne := h.2 ⟨1, by simp [pathBacktrack01210]⟩
  apply hne
  ext <;> simp [pathBacktrack01210]

/-- Positive witness for `Walk.IsNonBacktracking` on `⊤ : SimpleGraph (Fin 3)`. -/
theorem isNonBacktracking_top_three : Walk.IsNonBacktracking triangleCycle012 := by
  have hcyc : triangleCycle012.IsCycle := by
    rw [triangleCycle012, cons_isCycle_iff]
    refine ⟨?_, by simp⟩
    rw [isPath_def]
    simp
  exact Walk.IsCycle.isNonBacktracking hcyc

/-- Positive witness for `Walk.IsChainTwistWalk` and `Walk.IsChainTwist` on
`⊤ : SimpleGraph (Fin 3)` with `{(0, 1), (1, 2)}`. -/
theorem isChainTwist_top_three :
    Walk.IsChainTwist ({(0, 1), (1, 2)} : Set (Fin 3 × Fin 3)) triangleCycle012 := by
  refine ⟨?_, ?_⟩
  · rw [triangleCycle012, cons_isCycle_iff]
    refine ⟨?_, by simp⟩
    rw [isPath_def]
    simp
  · refine ⟨by simp [triangleCycle012], fun i hmem ↦ ?_⟩
    fin_cases i <;> simp [triangleCycle012] at hmem ⊢

/-- Negative witness for `Walk.IsChainTwistWalk` and `Walk.IsChainTwist` on
`⊤ : SimpleGraph (Fin 3)`: `{(0, 1)}` leaves two consecutive non-arcs `(1, 2)` and `(2, 0)`. -/
theorem not_isChainTwist_top_three :
    ¬ Walk.IsChainTwist ({(0, 1)} : Set (Fin 3 × Fin 3)) triangleCycle012 := by
  intro h
  have hmem := h.isChainTwistWalk.2 ⟨1, by simp [triangleCycle012]⟩ (by simp [triangleCycle012])
  simp [triangleCycle012] at hmem

end WalkWitnesses

end PaperLib.SimpleGraph
