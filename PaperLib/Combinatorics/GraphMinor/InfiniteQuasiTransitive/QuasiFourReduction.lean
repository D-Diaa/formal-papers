module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.CubicTriangle
public import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Subcubic

/-!
# Quasi-4-Connected Minor Reduction

This module reduces any locally finite, vertex-transitive, one-ended, non-Wagner-planar simple
graph $G$ to a locally finite, vertex-transitive, one-ended, non-Wagner-planar **quasi-4-connected**
minor $H$ of $G$ by iterating triangle contractions:

1. **Cubic non-Wagner-planar graphs contain $TK_{3,3}$**
   (`SimpleGraph.isTopologicalMinor_k33_of_deg_three_not_isWagnerPlanar`).
2. **Diamond-free triangle partition** (`SimpleGraph.no_diamond_of_deg_three`,
   `SimpleGraph.triangleRel_equivalence`): in a connected infinite vertex-transitive $3$-regular
   graph, triangles are pairwise vertex-disjoint; in the one-ended case, the three external edges
   of each triangle go to three pairwise distinct triangles (via
   `SimpleGraph.not_two_neighbor_blocks`).
3. **Strict $TK_{3,3}$-length drop under triangle contraction** and strong induction
   (`SimpleGraph.exists_quasiFourConnected_minor`).

## Main declarations

* `SimpleGraph.exists_quasiFourConnected_minor`
-/

@[expose] public section

namespace SimpleGraph

universe u

section QuasiFourReduction

private abbrev K33 : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)

private lemma k33_adj_inl_inr (i j : Fin 3) : K33.Adj (Sum.inl i) (Sum.inr j) :=
  Or.inl ⟨rfl, rfl⟩

private lemma k33_no_triangle {a b c : Fin 3 ⊕ Fin 3}
    (hab : K33.Adj a b) (hbc : K33.Adj b c) (hca : K33.Adj c a) : False := by
  cases a <;> cases b <;> cases c <;> simp [K33] at hab hbc hca

private lemma k33_degree (w : Fin 3 ⊕ Fin 3) [Fintype (K33.neighborSet w)] :
    K33.degree w = 3 := by
  rw [← card_neighborFinset_eq_degree]
  rcases w with i | j
  · have heq : K33.neighborFinset (Sum.inl i) = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x; cases x <;> simp [K33]
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · have heq : K33.neighborFinset (Sum.inr j) = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext x; cases x <;> simp [K33]
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Every locally finite $3$-regular non-Wagner-planar graph contains $K_{3,3}$ as a topological
minor. -/
theorem isTopologicalMinor_k33_of_deg_three_not_isWagnerPlanar {V : Type u}
    {G : SimpleGraph V} [G.LocallyFinite] (hreg : ∀ v, G.degree v = 3)
    (hnp : ¬ G.IsWagnerPlanar) : IsTopologicalMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  classical
  have hk33_minor : IsMinor K33 G := by
    rw [isWagnerPlanar_iff] at hnp
    push Not at hnp
    by_cases hk5 : IsMinor (completeGraph (Fin 5)) G
    · rcases isTopologicalMinor_completeGraph_fin5_or_isMinor_completeBipartiteGraph_fin3 hk5 with
        htop5 | hk33
      · obtain ⟨f, hf⟩ := (isTopologicalMinor_iff _ _).mp htop5
        have hle := hf.degree_le (0 : Fin 5)
        have hdeg4 : (completeGraph (Fin 5)).degree (0 : Fin 5) = 4 := by
          rw [← card_neighborFinset_eq_degree]
          have heq : (completeGraph (Fin 5)).neighborFinset 0 = Finset.univ.erase 0 := by
            ext x; simp
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rw [hdeg4, hreg (f 0)] at hle
        omega
      · exact hk33
    · exact hnp hk5
  refine (isMinor_iff_isTopologicalMinor_of_forall_degree_le_three (H := K33) ?_).mp hk33_minor
  intro w
  rw [k33_degree]

/-- In a connected infinite locally finite vertex-transitive $3$-regular graph, no two distinct
triangles share an edge (i.e., $G$ is diamond-free). -/
lemma no_diamond_of_deg_three {V : Type u} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) [Infinite V]
    (hreg : ∀ v, G.degree v = 3) {x y z₁ z₂ : V}
    (hxy : G.Adj x y) (hxz₁ : G.Adj x z₁) (hyz₁ : G.Adj y z₁)
    (hxz₂ : G.Adj x z₂) (hyz₂ : G.Adj y z₂) : z₁ = z₂ := by
  classical
  by_contra hne
  have hN_card : ∀ u : V, (G.neighborSet u).ncard = 3 := fun u ↦ by
    rw [← coe_neighborFinset, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree, hreg u]
  have hN_fin : ∀ u : V, (G.neighborSet u).Finite := fun u ↦ by
    rw [← coe_neighborFinset]; exact (G.neighborFinset u).finite_toSet
  have htriple : ∀ {u a b c : V}, a ≠ b → a ≠ c → b ≠ c →
      G.Adj u a → G.Adj u b → G.Adj u c → G.neighborSet u = {a, b, c} := by
    intro u a b c hab hac hbc hua hub huc
    have hsub : ({a, b, c} : Set V) ⊆ G.neighborSet u := by
      rintro w (rfl | rfl | rfl) <;> assumption
    have hc3 : ({a, b, c} : Set V).ncard = 3 := Set.ncard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hc3, hN_card u]) (hN_fin u)).symm
  have hNx : G.neighborSet x = {y, z₁, z₂} :=
    htriple hyz₁.ne hyz₂.ne hne hxy hxz₁ hxz₂
  have hNy : G.neighborSet y = {x, z₁, z₂} :=
    htriple hxz₁.ne hxz₂.ne hne hxy.symm hyz₁ hyz₂
  -- `z₁` and `z₂` cannot be adjacent, else `{x, y, z₁, z₂}` is a closed finite `K₄`.
  have hnz₁z₂ : ¬ G.Adj z₁ z₂ := by
    intro hz₁z₂
    have hNz₁ : G.neighborSet z₁ = {x, y, z₂} :=
      htriple hxy.ne hxz₂.ne hyz₂.ne hxz₁.symm hyz₁.symm hz₁z₂
    have hNz₂ : G.neighborSet z₂ = {x, y, z₁} :=
      htriple hxy.ne hxz₁.ne hyz₁.ne hxz₂.symm hyz₂.symm hz₁z₂.symm
    let K : Set V := {x, y, z₁, z₂}
    have hK_cl : ∀ u ∈ K, ∀ v, G.Adj u v → v ∈ K := by
      rintro u (rfl | rfl | rfl | rfl) v huv
      · rcases (hNx ▸ huv : v ∈ ({y, z₁, z₂} : Set V)) with rfl | rfl | rfl <;> simp [K]
      · rcases (hNy ▸ huv : v ∈ ({x, z₁, z₂} : Set V)) with rfl | rfl | rfl <;> simp [K]
      · rcases (hNz₁ ▸ huv : v ∈ ({x, y, z₂} : Set V)) with rfl | rfl | rfl <;> simp [K]
      · rcases (hNz₂ ▸ huv : v ∈ ({x, y, z₁} : Set V)) with rfl | rfl | rfl <;> simp [K]
    have hK_univ : K = Set.univ := by
      ext w
      simp only [Set.mem_univ, iff_true]
      obtain ⟨p⟩ := hconn.preconnected x w
      suffices ∀ {a b : V} (q : G.Walk a b), a ∈ K → b ∈ K from this p (by simp [K])
      intro a b q
      induction q with
      | nil => exact id
      | cons h _ ih => intro ha; exact ih (hK_cl _ ha _ h)
    have hK_fin : K.Finite := (((Set.finite_singleton z₂).insert z₁).insert y).insert x
    exact Set.infinite_univ (hK_univ ▸ hK_fin)
  -- Vertex `x` has a neighbor adjacent to both of `x`'s other neighbors; transport to `z₁`!
  obtain ⟨e, he⟩ := hvt x z₁
  let a := e y; let b := e z₁; let c := e z₂
  have hbc : b ≠ c := fun h ↦ hne (e.injective h)
  have hz₁a : G.Adj z₁ a := he ▸ e.map_rel_iff.mpr hxy
  have hz₁b : G.Adj z₁ b := he ▸ e.map_rel_iff.mpr hxz₁
  have hz₁c : G.Adj z₁ c := he ▸ e.map_rel_iff.mpr hxz₂
  have hab : G.Adj a b := e.map_rel_iff.mpr hyz₁
  have hac : G.Adj a c := e.map_rel_iff.mpr hyz₂
  have hNz₁ : G.neighborSet z₁ = {a, b, c} :=
    htriple hab.ne hac.ne hbc hz₁a hz₁b hz₁c
  have hx_mem : x ∈ ({a, b, c} : Set V) := hNz₁ ▸ hxz₁.symm
  have hy_mem : y ∈ ({a, b, c} : Set V) := hNz₁ ▸ hyz₁.symm
  -- Check which of `a, b, c` equal `x, y`: every branch forces `G.Adj z₁ z₂`!
  by_cases hax : a = x
  · have hy_bc : y = b ∨ y = c := by
      rcases hy_mem with h | h | h
      · exact (hxy.ne (hax.symm.trans h.symm)).elim
      · exact .inl h
      · exact .inr h
    rcases hy_bc with hyb | hyc
    · have hxc : G.Adj x c := hax ▸ hac
      rcases (hNx ▸ hxc : c ∈ ({y, z₁, z₂} : Set V)) with hcy | hcz₁ | hcz₂
      · exact hbc (hyb.symm.trans hcy.symm)
      · exact G.loopless.irrefl z₁ (hcz₁ ▸ hz₁c)
      · exact hnz₁z₂ (hcz₂ ▸ hz₁c)
    · have hxb : G.Adj x b := hax ▸ hab
      rcases (hNx ▸ hxb : b ∈ ({y, z₁, z₂} : Set V)) with hby | hbz₁ | hbz₂
      · exact hbc (hby.trans hyc)
      · exact G.loopless.irrefl z₁ (hbz₁ ▸ hz₁b)
      · exact hnz₁z₂ (hbz₂ ▸ hz₁b)
  · by_cases hay : a = y
    · have hx_bc : x = b ∨ x = c := by
        rcases hx_mem with h | h | h
        · exact (hxy.ne (h.trans hay)).elim
        · exact .inl h
        · exact .inr h
      rcases hx_bc with hxb | hxc
      · have hyc : G.Adj y c := hay ▸ hac
        rcases (hNy ▸ hyc : c ∈ ({x, z₁, z₂} : Set V)) with hcx | hcz₁ | hcz₂
        · exact hbc (hxb.symm.trans hcx.symm)
        · exact G.loopless.irrefl z₁ (hcz₁ ▸ hz₁c)
        · exact hnz₁z₂ (hcz₂ ▸ hz₁c)
      · have hyb : G.Adj y b := hay ▸ hab
        rcases (hNy ▸ hyb : b ∈ ({x, z₁, z₂} : Set V)) with hbx | hbz₁ | hbz₂
        · exact hbc (hbx.trans hxc)
        · exact G.loopless.irrefl z₁ (hbz₁ ▸ hz₁b)
        · exact hnz₁z₂ (hbz₂ ▸ hz₁b)
    · have hxa : G.Adj x a := by
        rcases hx_mem with h | h | h
        · exact (hax h.symm).elim
        · exact h.symm ▸ hab.symm
        · exact h.symm ▸ hac.symm
      rcases (hNx ▸ hxa : a ∈ ({y, z₁, z₂} : Set V)) with hay' | haz₁ | haz₂
      · exact hay hay'
      · exact G.loopless.irrefl z₁ (haz₁ ▸ hz₁a)
      · exact hnz₁z₂ (haz₂ ▸ hz₁a)

/-- Two vertices are triangle-equivalent if they are equal or share an edge inside a triangle. -/
def triangleRel {V : Type u} (G : SimpleGraph V) (x y : V) : Prop :=
  x = y ∨ (G.Adj x y ∧ ∃ z : V, G.Adj x z ∧ G.Adj y z)

/-- In a connected infinite locally finite vertex-transitive $3$-regular graph, `triangleRel G` is
an equivalence relation. -/
lemma triangleRel_equivalence {V : Type u} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (hvt : G.IsVertexTransitive) [Infinite V]
    (hreg : ∀ v, G.degree v = 3) : Equivalence (triangleRel G) := by
  classical
  refine ⟨fun _ ↦ .inl rfl, ?_, ?_⟩
  · rintro x y (rfl | ⟨hxy, z, hxz, hyz⟩)
    · exact .inl rfl
    · exact .inr ⟨hxy.symm, z, hyz, hxz⟩
  · rintro x y z (rfl | ⟨hxy, w₁, hxw₁, hyw₁⟩) (rfl | ⟨hyz, w₂, hyw₂, hzw₂⟩)
    · exact .inl rfl
    · exact .inr ⟨hyz, w₂, hyw₂, hzw₂⟩
    · exact .inr ⟨hxy, w₁, hxw₁, hyw₁⟩
    · by_cases hxz : x = z
      · exact .inl hxz
      · right
        -- `{x, w₁}` and `{z, w₂}` are 2-subsets of the 3-element set `N(y)`, so they intersect!
        have hN_fin : (G.neighborSet y).Finite := by
          rw [← coe_neighborFinset]; exact (G.neighborFinset y).finite_toSet
        have hN_card : (G.neighborSet y).ncard = 3 := by
          rw [← coe_neighborFinset, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree, hreg y]
        have hsub : ({x, w₁} : Set V) ∪ {z, w₂} ⊆ G.neighborSet y := by
          rintro u ((rfl | rfl) | (rfl | rfl))
          · exact hxy.symm
          · exact hyw₁
          · exact hyz
          · exact hyw₂
        have hinter : (({x, w₁} : Set V) ∩ {z, w₂}).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hdisj : Disjoint ({x, w₁} : Set V) {z, w₂} :=
            Set.disjoint_iff_inter_eq_empty.mpr hemp
          have hle := Set.ncard_le_ncard hsub hN_fin
          rw [Set.ncard_union_eq hdisj ((Set.finite_singleton w₁).insert x)
            ((Set.finite_singleton w₂).insert z),
            Set.ncard_pair hxw₁.ne, Set.ncard_pair hzw₂.ne, hN_card] at hle
          omega
        obtain ⟨u, (rfl | rfl), (hu1 | hu2)⟩ := hinter
        · exact (hxz hu1).elim
        · exact ⟨(hu2 ▸ hzw₂).symm, y, hxy, hyz.symm⟩
        · exact ⟨hu1 ▸ hxw₁, y, hxy, hyz.symm⟩
        · have heq := no_diamond_of_deg_three hconn hvt hreg hyw₁ hxy.symm hxw₁.symm hyz
            (hu2 ▸ hzw₂.symm)
          exact (hxz heq).elim

/-- An internal vertex of a simple path has two distinct neighbors in the path's support. -/
private lemma exists_two_adj_of_internal_mem_support {V : Type u} {G : SimpleGraph V}
    {a b z : V} (p : G.Walk a b) (hp : p.IsPath) (hz : z ∈ p.support)
    (hza : z ≠ a) (hzb : z ≠ b) :
    ∃ x y : V, x ≠ y ∧ x ∈ p.support ∧ y ∈ p.support ∧ G.Adj z x ∧ G.Adj z y := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact (hza hz).elim
  | @cons a w b haw tail ih =>
    simp only [Walk.support_cons, List.mem_cons] at hz
    have hztail : z ∈ tail.support := hz.resolve_left hza
    have ha_not : a ∉ tail.support := (List.nodup_cons.mp hp.support_nodup).1
    have htail_path : tail.IsPath := hp.of_cons
    by_cases hzw : z = w
    · subst hzw
      cases tail with
      | nil => exact (hzb rfl).elim
      | @cons _ t _ hwt tail2 =>
        have ht_mem : t ∈ (Walk.cons hwt tail2).support := by simp
        refine ⟨a, t, fun h ↦ ha_not (h ▸ ht_mem), by simp, by simp, haw.symm, hwt⟩
    · obtain ⟨x, y, hxy, hx, hy, hzx, hzy⟩ := ih htail_path hztail hzw hzb
      exact ⟨x, y, hxy, by simp [hx], by simp [hy], hzx, hzy⟩

/-- Compress a walk in `G` along a quotient map `q : V → W` into `H`, contracting edges inside
fibers of `q`. -/
private def compressWalk {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (q : V → W) (hq : ∀ ⦃u v : V⦄, q u ≠ q v → G.Adj u v → H.Adj (q u) (q v))
    [DecidableEq W] : ∀ {u v : V}, G.Walk u v → H.Walk (q u) (q v)
  | _, _, .nil => .nil
  | u, _, .cons (v := x) hux tail =>
    if h : q u = q x then h ▸ compressWalk q hq tail
    else .cons (hq h hux) (compressWalk q hq tail)

private lemma cast_walk_length {W : Type u} {H : SimpleGraph W} {a b c : W}
    (h : a = b) (w : H.Walk b c) : (h ▸ w).length = w.length := by
  cases h; rfl

private lemma cast_walk_support {W : Type u} {H : SimpleGraph W} {a b c : W}
    (h : a = b) (w : H.Walk b c) : (h ▸ w).support = w.support := by
  cases h; rfl

private lemma compressWalk_length_le {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (q : V → W) (hq : ∀ ⦃u v : V⦄, q u ≠ q v → G.Adj u v → H.Adj (q u) (q v))
    [DecidableEq W] {u v : V} (p : G.Walk u v) : (compressWalk q hq p).length ≤ p.length := by
  induction p with
  | nil => simp [compressWalk]
  | @cons u x v hux tail ih =>
    dsimp only [compressWalk]
    split_ifs with h
    · rw [cast_walk_length h]; simp only [Walk.length_cons]; omega
    · simp only [Walk.length_cons]; omega

private lemma compressWalk_length_lt_of_fst_eq {V W : Type u} {G : SimpleGraph V}
    {H : SimpleGraph W} (q : V → W)
    (hq : ∀ ⦃u v : V⦄, q u ≠ q v → G.Adj u v → H.Adj (q u) (q v))
    [DecidableEq W] {u v : V} (p : G.Walk u v) (hnn : ¬ p.Nil) (hfst : q u = q p.snd) :
    (compressWalk q hq p).length < p.length := by
  cases p with
  | nil => exact (hnn Walk.Nil.nil).elim
  | @cons _ x _ hux tail =>
    rw [Walk.snd_cons] at hfst
    dsimp only [compressWalk]
    rw [dite_eq_left hfst, cast_walk_length hfst]
    have hle := compressWalk_length_le q hq tail
    simp only [Walk.length_cons]
    omega

private lemma compressWalk_append_length {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (q : V → W) (hq : ∀ ⦃u v : V⦄, q u ≠ q v → G.Adj u v → H.Adj (q u) (q v))
    [DecidableEq W] {u v w : V} (p₁ : G.Walk u v) (p₂ : G.Walk v w) :
    (compressWalk q hq (p₁.append p₂)).length =
      (compressWalk q hq p₁).length + (compressWalk q hq p₂).length := by
  induction p₁ with
  | nil => simp [compressWalk]
  | @cons u x v hux tail ih =>
    dsimp only [Walk.cons_append, compressWalk]
    split_ifs with h
    · rw [cast_walk_length h, cast_walk_length h, ih]
    · simp only [Walk.length_cons, ih]; omega

private lemma compressWalk_reverse_length {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (q : V → W) (hq : ∀ ⦃u v : V⦄, q u ≠ q v → G.Adj u v → H.Adj (q u) (q v))
    [DecidableEq W] {u v : V} (p : G.Walk u v) :
    (compressWalk q hq p.reverse).length = (compressWalk q hq p).length := by
  induction p with
  | nil => simp [compressWalk]
  | @cons u x v hux tail ih =>
    rw [Walk.reverse_cons, compressWalk_append_length, ih]
    dsimp only [compressWalk]
    by_cases h : q u = q x
    · rw [dite_eq_left h, dite_eq_left h.symm, cast_walk_length h, cast_walk_length h.symm,
        Walk.length_nil, add_zero]
    · rw [dite_eq_right h, dite_eq_right (Ne.symm h), Walk.length_cons, Walk.length_cons,
        Walk.length_nil]

private lemma mem_support_compressWalk {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (q : V → W) (hq : ∀ ⦃u v : V⦄, q u ≠ q v → G.Adj u v → H.Adj (q u) (q v))
    [DecidableEq W] {u v : V} (p : G.Walk u v) {c : W}
    (hc : c ∈ (compressWalk q hq p).support) : ∃ z ∈ p.support, q z = c := by
  induction p with
  | nil =>
    simp only [compressWalk, Walk.support_nil, List.mem_singleton] at hc
    exact ⟨_, by simp, hc.symm⟩
  | @cons u x v hux tail ih =>
    dsimp only [compressWalk] at hc
    split_ifs at hc with h
    · rw [cast_walk_support h] at hc
      obtain ⟨z, hz, rfl⟩ := ih hc
      exact ⟨z, by simp [hz], rfl⟩
    · simp only [Walk.support_cons, List.mem_cons] at hc
      rcases hc with rfl | hc'
      · exact ⟨u, by simp, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := ih hc'
        exact ⟨z, by simp [hz], rfl⟩

/-- One triangle-contraction step: if $G$ is locally finite, vertex-transitive, one-ended,
$3$-regular, contains a triangle, and carries a $K_{3,3}$-topological minor model `(f, P)`, then
its triangle quotient `H` is a locally finite, vertex-transitive, one-ended minor of `G` carrying
a $K_{3,3}$-topological minor model of strictly smaller total path length. -/
private lemma triangleQuotient_step {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (h1 : G.IsOneEnded)
    (hreg : ∀ v, G.degree v = 3) (htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (f : Fin 3 ⊕ Fin 3 → V) (P : ∀ ⦃u v⦄, K33.Adj u v → G.Walk (f u) (f v))
    (hf_inj : Function.Injective f)
    (hP_symm : ∀ ⦃u v⦄ (h : K33.Adj u v), P h.symm = (P h).reverse)
    (hP_path : ∀ ⦃u v⦄ (h : K33.Adj u v), (P h).IsPath)
    (hP_avoid : ∀ ⦃u v⦄ (h : K33.Adj u v) (w : Fin 3 ⊕ Fin 3),
      f w ∈ (P h).support → w = u ∨ w = v)
    (hP_disj : ∀ ⦃u₁ v₁ u₂ v₂⦄ (h₁ : K33.Adj u₁ v₁) (h₂ : K33.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z, z ∈ (P h₁).support → z ∈ (P h₂).support →
        (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) :
    ∃ (W : Type u) (H : SimpleGraph W) (_ : H.LocallyFinite),
      IsMinor H G ∧ H.IsVertexTransitive ∧ H.IsOneEnded ∧
      ∃ (f' : Fin 3 ⊕ Fin 3 → W) (Q : ∀ ⦃u v⦄, K33.Adj u v → H.Walk (f' u) (f' v)),
        Function.Injective f' ∧
        (∀ ⦃u v⦄ (h : K33.Adj u v), Q h.symm = (Q h).reverse) ∧
        (∀ ⦃u v⦄ (h : K33.Adj u v), (Q h).IsPath) ∧
        (∀ ⦃u v⦄ (h : K33.Adj u v) (w : Fin 3 ⊕ Fin 3),
          f' w ∈ (Q h).support → w = u ∨ w = v) ∧
        (∀ ⦃u₁ v₁ u₂ v₂⦄ (h₁ : K33.Adj u₁ v₁) (h₂ : K33.Adj u₂ v₂),
          s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z, z ∈ (Q h₁).support → z ∈ (Q h₂).support →
            (z = f' u₁ ∨ z = f' v₁) ∧ (z = f' u₂ ∨ z = f' v₂)) ∧
        (∑ i : Fin 3, ∑ j : Fin 3, (Q (k33_adj_inl_inr i j)).length) <
          (∑ i : Fin 3, ∑ j : Fin 3, (P (k33_adj_inl_inr i j)).length) := by
  classical
  have hconn : G.Connected := hvt.connected_of_isOneEnded h1
  let _ : Infinite V := infinite_of_isOneEnded h1
  let s : Setoid V := ⟨triangleRel G, triangleRel_equivalence hconn hvt hreg⟩
  let W : Type u := Quotient s
  let q : V → W := Quotient.mk s
  have hq_eq : ∀ {x y : V}, q x = q y ↔ triangleRel G x y := fun {x y} ↦ Quotient.eq (r := s)
  -- Every vertex lies in a triangle `{x, a, b}` which equals its fiber `{y | q y = q x}`.
  have htri_at : ∀ x : V, ∃ a b : V, G.Adj x a ∧ G.Adj x b ∧ G.Adj a b := fun x ↦ by
    obtain ⟨u, v, w, huv, hvw, hwu⟩ := htri
    obtain ⟨e, rfl⟩ := hvt u x
    exact ⟨e v, e w, e.map_rel_iff.mpr huv, e.map_rel_iff.mpr hwu.symm, e.map_rel_iff.mpr hvw⟩
  have hfiber_eq : ∀ x : V, ∃ a b : V, a ≠ b ∧ G.Adj x a ∧ G.Adj x b ∧ G.Adj a b ∧
      {y : V | q y = q x} = {x, a, b} := fun x ↦ by
    obtain ⟨a, b, hxa, hxb, hab⟩ := htri_at x
    refine ⟨a, b, hab.ne, hxa, hxb, hab, ?_⟩
    ext y
    change q y = q x ↔ y ∈ ({x, a, b} : Set V)
    simp only [hq_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | ⟨hyx, z, hyz, hxz⟩)
      · exact .inl rfl
      · -- `y` is in a triangle with `x`, so `y ∈ {a, b}` by `triangleRel` uniqueness!
        have hN_fin : (G.neighborSet x).Finite := by
          rw [← coe_neighborFinset]; exact (G.neighborFinset x).finite_toSet
        have hN_card : (G.neighborSet x).ncard = 3 := by
          rw [← coe_neighborFinset, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree, hreg x]
        by_contra hnot
        push Not at hnot
        have hya : y ≠ a := hnot.2.1
        have hyb : y ≠ b := hnot.2.2
        -- `{a, b, y}` are 3 distinct neighbors of `x`, so `N(x) = {a, b, y}`!
        have hsub : ({a, b, y} : Set V) ⊆ G.neighborSet x := by
          rintro u (rfl | rfl | rfl)
          · exact hxa
          · exact hxb
          · exact hyx.symm
        have hc3 : ({a, b, y} : Set V).ncard = 3 :=
          Set.ncard_eq_three.mpr ⟨a, b, y, hab.ne, hya.symm, hyb.symm, rfl⟩
        have hNx : G.neighborSet x = {a, b, y} :=
          (Set.eq_of_subset_of_ncard_le hsub (by rw [hc3, hN_card]) hN_fin).symm
        rcases (hNx ▸ hxz : z ∈ ({a, b, y} : Set V)) with rfl | rfl | rfl
        · exact hyb (no_diamond_of_deg_three hconn hvt hreg hxa hyx.symm hyz.symm hxb hab)
        · exact hya (no_diamond_of_deg_three hconn hvt hreg hxb hyx.symm hyz.symm hxa hab.symm)
        · exact G.loopless.irrefl z hyz
    · rintro (rfl | rfl | rfl)
      · exact .inl rfl
      · exact .inr ⟨hxa.symm, b, hab, hxb⟩
      · exact .inr ⟨hxb.symm, a, hab.symm, hxa⟩
  -- Every vertex `x` has a unique external neighbor (with `q y ≠ q x`), and `q x = q y` for
  -- distinct `x, y` implies `G.Adj x y`.
  have hadj_of_q_eq : ∀ {x y : V}, x ≠ y → q x = q y → G.Adj x y := fun hne hq ↦ by
    rcases hq_eq.mp hq with rfl | ⟨hxy, _⟩
    · exact (hne rfl).elim
    · exact hxy
  have hfiber_fin : ∀ c : W, {x : V | q x = c}.Finite := fun c ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    obtain ⟨a, b, -, -, -, -, hfib⟩ := hfiber_eq x
    rw [hfib]; exact ((Set.finite_singleton b).insert a).insert x
  have hfiber_card : ∀ c : W, {x : V | q x = c}.ncard = 3 := fun c ↦ by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    obtain ⟨a, b, hab, hxa, hxb, -, hfib⟩ := hfiber_eq x
    rw [hfib]; exact Set.ncard_eq_three.mpr ⟨x, a, b, hxa.ne, hxb.ne, hab, rfl⟩
  have huniq_ext : ∀ x : V, ∃! y : V, G.Adj x y ∧ q y ≠ q x := fun x ↦ by
    obtain ⟨a, b, hab, hxa, hxb, -, hfib⟩ := hfiber_eq x
    have hN_fin : (G.neighborSet x).Finite := by
      rw [← coe_neighborFinset]; exact (G.neighborFinset x).finite_toSet
    have hN_card : (G.neighborSet x).ncard = 3 := by
      rw [← coe_neighborFinset, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree, hreg x]
    have hsub : ({a, b} : Set V) ⊆ G.neighborSet x := by
      rintro w (rfl | rfl)
      · exact hxa
      · exact hxb
    have hdiff_card : (G.neighborSet x \ {a, b}).ncard = 1 := by
      have hun := Set.sdiff_union_of_subset hsub
      have h1' := Set.ncard_union_eq disjoint_sdiff_self_left hN_fin.sdiff
        ((Set.finite_singleton b).insert a)
      rw [hun, hN_card, Set.ncard_pair hab] at h1'
      omega
    obtain ⟨y, hy_eq⟩ := Set.ncard_eq_one.mp hdiff_card
    have hy_mem : y ∈ G.neighborSet x \ {a, b} := hy_eq ▸ Set.mem_singleton y
    have hqyx : q y ≠ q x := by
      intro hqy
      have : y ∈ ({x, a, b} : Set V) := hfib ▸ hqy
      rcases this with rfl | rfl | rfl
      · exact G.loopless.irrefl y hy_mem.1
      · exact hy_mem.2 (.inl rfl)
      · exact hy_mem.2 (.inr rfl)
    refine ⟨y, ⟨hy_mem.1, hqyx⟩, fun z ⟨hxz, hqzx⟩ ↦ ?_⟩
    have hz_mem : z ∈ G.neighborSet x \ {a, b} := by
      refine ⟨hxz, ?_⟩
      rintro (rfl | rfl)
      · exact hqzx (show z ∈ {w : V | q w = q x} by rw [hfib]; simp)
      · exact hqzx (show z ∈ {w : V | q w = q x} by rw [hfib]; simp)
    exact Set.mem_singleton_iff.mp (hy_eq ▸ hz_mem)
  -- Define the triangle quotient graph `H` on `W`.
  let H : SimpleGraph W :=
    { Adj := fun c₁ c₂ ↦ c₁ ≠ c₂ ∧ ∃ x y : V, q x = c₁ ∧ q y = c₂ ∧ G.Adj x y
      symm := ⟨fun _ _ ⟨hne, x, y, hx, hy, hxy⟩ ↦ ⟨hne.symm, y, x, hy, hx, hxy.symm⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  have hq_adj : ∀ ⦃u v : V⦄, q u ≠ q v → G.Adj u v → H.Adj (q u) (q v) :=
    fun _ _ hne huv ↦ ⟨hne, _, _, rfl, rfl, huv⟩
  -- Every automorphism `e` of `G` preserves `triangleRel`, inducing an automorphism of `H`.
  have he_rel : ∀ (e : G ≃g G) {x y : V}, triangleRel G x y ↔ triangleRel G (e x) (e y) := by
    intro e x y
    constructor
    · rintro (rfl | ⟨hxy, z, hxz, hyz⟩)
      · exact .inl rfl
      · exact .inr ⟨e.map_rel_iff.mpr hxy, e z, e.map_rel_iff.mpr hxz, e.map_rel_iff.mpr hyz⟩
    · rintro (heq | ⟨hxy, z, hxz, hyz⟩)
      · exact .inl (e.injective heq)
      · exact .inr ⟨e.map_rel_iff.mp hxy, e.symm z,
          by simpa using e.symm.map_rel_iff.mpr hxz,
          by simpa using e.symm.map_rel_iff.mpr hyz⟩
  let actH (e : G ≃g G) : H ≃g H :=
    { toFun := Quotient.map' e (fun _ _ h ↦ (he_rel e).mp h)
      invFun := Quotient.map' e.symm (fun _ _ h ↦ (he_rel e.symm).mp h)
      left_inv := fun c ↦ Quotient.inductionOn' c fun x ↦ congrArg q (e.symm_apply_apply x)
      right_inv := fun c ↦ Quotient.inductionOn' c fun x ↦ congrArg q (e.apply_symm_apply x)
      map_rel_iff' := fun {c₁ c₂} ↦ by
        refine Quotient.inductionOn₂' c₁ c₂ fun u v ↦ ?_
        constructor
        · rintro ⟨hne, x, y, hx, hy, hxy⟩
          refine ⟨fun h ↦ hne (hq_eq.mpr ((he_rel e).mp (hq_eq.mp h))), e.symm x, e.symm y,
            hq_eq.mpr ((he_rel e).mpr (by simpa using hq_eq.mp hx)),
            hq_eq.mpr ((he_rel e).mpr (by simpa using hq_eq.mp hy)),
            e.symm.map_rel_iff.mpr hxy⟩
        · rintro ⟨hne, x, y, hx, hy, hxy⟩
          refine ⟨fun h ↦ hne (hq_eq.mpr ((he_rel e).mpr (hq_eq.mp h))), e x, e y,
            hq_eq.mpr ((he_rel e).mp (hq_eq.mp hx)),
            hq_eq.mpr ((he_rel e).mp (hq_eq.mp hy)),
            e.map_rel_iff.mpr hxy⟩ }
  have hH_vt : H.IsVertexTransitive := by
    intro c₁ c₂
    obtain ⟨x₁, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨x₂, rfl⟩ := Quotient.exists_rep c₂
    obtain ⟨e, he⟩ := hvt x₁ x₂
    exact ⟨actH e, congrArg q he⟩
  -- `H` is locally finite (each fiber `{x, a, b}` has only 3 external neighbors!).
  have hH_lf : H.LocallyFinite := fun c ↦
    let x := (Quotient.exists_rep c).choose
    let a := (hfiber_eq x).choose
    let b := (hfiber_eq x).choose_spec.choose
    let y₁ := (huniq_ext x).choose
    let y₂ := (huniq_ext a).choose
    let y₃ := (huniq_ext b).choose
    Fintype.ofFinset {q y₁, q y₂, q y₃} fun d ↦ by
      have hxc : q x = c := (Quotient.exists_rep c).choose_spec
      have hfib : {u : V | q u = q x} = {x, a, b} :=
        (hfiber_eq x).choose_spec.choose_spec.2.2.2.2
      simp only [Finset.mem_insert, Finset.mem_singleton, mem_neighborSet]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨fun h ↦ (huniq_ext x).choose_spec.1.2 (hxc.trans h).symm,
            x, y₁, hxc, rfl, (huniq_ext x).choose_spec.1.1⟩
        · have ha_q : q a = c := by
            have : q a = q x := show a ∈ {u : V | q u = q x} by rw [hfib]; simp
            exact this.trans hxc
          exact ⟨fun h ↦ (huniq_ext a).choose_spec.1.2 (ha_q.trans h).symm,
            a, y₂, ha_q, rfl, (huniq_ext a).choose_spec.1.1⟩
        · have hb_q : q b = c := by
            have : q b = q x := show b ∈ {u : V | q u = q x} by rw [hfib]; simp
            exact this.trans hxc
          exact ⟨fun h ↦ (huniq_ext b).choose_spec.1.2 (hb_q.trans h).symm,
            b, y₃, hb_q, rfl, (huniq_ext b).choose_spec.1.1⟩
      · rintro ⟨hne, u, v, hu, rfl, huv⟩
        have hu_mem : u ∈ ({x, a, b} : Set V) := hfib ▸ (hu.trans hxc.symm)
        have hqvu : q v ≠ q u := fun h ↦ hne (hu.symm.trans h.symm)
        rcases hu_mem with rfl | rfl | rfl
        · exact .inl (congrArg q ((huniq_ext x).choose_spec.2 v ⟨huv, hqvu⟩))
        · exact .inr (.inl (congrArg q ((huniq_ext a).choose_spec.2 v ⟨huv, hqvu⟩)))
        · exact .inr (.inr (congrArg q ((huniq_ext b).choose_spec.2 v ⟨huv, hqvu⟩)))
  let _ : H.LocallyFinite := hH_lf
  -- `H` is a minor of `G` via its triangle fibers!
  have hH_minor : IsMinor H G := by
    refine ⟨fun c ↦ {x : V | q x = c}, fun c ↦ ?_, fun c ↦ ?_, fun c₁ c₂ hne ↦ ?_,
      fun _ _ ⟨_, x, y, hx, hy, hxy⟩ ↦ ⟨x, hx, y, hy, hxy⟩⟩
    · obtain ⟨x, rfl⟩ := Quotient.exists_rep c; exact ⟨x, rfl⟩
    · obtain ⟨x, rfl⟩ := Quotient.exists_rep c
      refine (connected_iff _).mpr ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, ⟨⟨x, rfl⟩⟩⟩
      by_cases huv : u = v
      · subst huv; rfl
      · exact Adj.reachable (hadj_of_q_eq huv (hu.trans hv.symm))
    · change Disjoint {x : V | q x = c₁} {x : V | q x = c₂}
      rw [Set.disjoint_left]; intro x h1' h2'; exact hne (h1'.symm.trans h2')
  -- `H` is connected, infinite, and one-ended!
  have hH_conn : H.Connected := by
    obtain ⟨v₀⟩ := hconn.nonempty
    refine (connected_iff H).mpr ⟨fun c₁ c₂ ↦ ?_, ⟨q v₀⟩⟩
    obtain ⟨x₁, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨x₂, rfl⟩ := Quotient.exists_rep c₂
    obtain ⟨p⟩ := hconn.preconnected x₁ x₂
    exact ⟨compressWalk q hq_adj p⟩
  have hH_inf : Infinite W := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have huniv : (Set.univ : Set V) = ⋃ c : W, {x : V | q x = c} := by
      ext x; simp only [Set.mem_univ, Set.mem_iUnion, true_iff]; exact ⟨q x, rfl⟩
    exact Set.infinite_univ (huniv ▸ Set.finite_iUnion hfiber_fin)
  let _ : Infinite W := hH_inf
  have hH_one : H.IsOneEnded := by
    rw [isOneEnded_iff_nonempty_and_subsingleton]
    constructor
    · obtain ⟨w₀⟩ := hH_conn.nonempty
      obtain ⟨r, -⟩ := exists_ray_of_inf_conn hH_conn w₀
      exact ⟨r.toEnd⟩
    · refine ⟨fun ω₁ ω₂ ↦ ?_⟩
      induction ω₁ using GraphEnd.ind with
      | h r₁ =>
        induction ω₂ using GraphEnd.ind with
        | h r₂ =>
          rw [Ray.toEnd_eq_iff]
          intro K hK
          let K' : Set V := q ⁻¹' K
          have hK'_fin : K'.Finite := by
            have heq : K' = ⋃ c ∈ K, {x : V | q x = c} := by
              ext x; simp [K']
            rw [heq]; exact hK.biUnion fun c _ ↦ hfiber_fin c
          -- Each ray `r` eventually avoids `K`, lifting to an infinite connected set in `G - K'`.
          have hray_lift : ∀ r : H.Ray, ∃ n₀ : ℕ, (∀ n ≥ n₀, r.1 n ∉ K) ∧
              let S := {x : V | ∃ n ≥ n₀, q x = r.1 n}
              S ⊆ uniqueInfiniteComp G h1 K' hK'_fin := fun r ↦ by
            have hpre_fin : (r.1 ⁻¹' K).Finite := hK.preimage r.injective.injOn
            obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, ∀ n ≥ n₀, r.1 n ∉ K := by
              by_cases hemp : (r.1 ⁻¹' K).Nonempty
              · let M := hpre_fin.toFinset.max' (hpre_fin.toFinset_nonempty.mpr hemp)
                refine ⟨M + 1, fun n hn hrK ↦ ?_⟩
                have hle := Finset.le_max' hpre_fin.toFinset n (hpre_fin.mem_toFinset.mpr hrK)
                omega
              · rw [Set.not_nonempty_iff_eq_empty] at hemp
                exact ⟨0, fun n _ hrK ↦ by
                  have : n ∈ r.1 ⁻¹' K := hrK
                  rw [hemp] at this; exact this⟩
            refine ⟨n₀, hn₀, ?_⟩
            intro S
            have hS_disj : Disjoint S K' := by
              rw [Set.disjoint_left]; rintro x ⟨n, hn, hqx⟩ hqK
              exact hn₀ n hn (hqx ▸ hqK)
            have hS_inf : S.Infinite := by
              intro hS_fin
              let g : ℕ → V := fun k ↦ (Quotient.exists_rep (r.1 (n₀ + k))).choose
              have hg_q : ∀ k, q (g k) = r.1 (n₀ + k) :=
                fun k ↦ (Quotient.exists_rep (r.1 (n₀ + k))).choose_spec
              have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
                have := r.injective ((hg_q k₁).symm.trans (congrArg q h |>.trans (hg_q k₂)))
                omega
              have hg_sub : Set.range g ⊆ S := by
                rintro _ ⟨k, rfl⟩; exact ⟨n₀ + k, by omega, hg_q k⟩
              have hfin_rng := hS_fin.subset hg_sub
              let _ : Finite ℕ := @Finite.of_injective _ _ hfin_rng.to_subtype
                (fun k ↦ ⟨g k, Set.mem_range_self k⟩)
                (fun _ _ h ↦ hg_inj (congrArg Subtype.val h))
              exact not_finite ℕ
            have hS_conn : (G.induce S).Connected := by
              obtain ⟨x₀, hx₀⟩ := Quotient.exists_rep (r.1 n₀)
              refine (connected_iff _).mpr ⟨fun ⟨u, n₁, hn₁, hu⟩ ⟨v, n₂, hn₂, hv⟩ ↦ ?_,
                ⟨⟨x₀, n₀, le_rfl, hx₀⟩⟩⟩
              have hstep : ∀ (m : ℕ) (hm : n₀ ≤ m) {a b : V} (ha : q a = r.1 m)
                  (hb : q b = r.1 (m + 1)),
                  (G.induce S).Reachable ⟨a, m, hm, ha⟩ ⟨b, m + 1, by omega, hb⟩ := by
                intro m hm a b ha hb
                obtain ⟨-, x, y, hx, hy, hxy⟩ := r.adj m
                have hax : (G.induce S).Reachable ⟨a, m, hm, ha⟩ ⟨x, m, hm, hx⟩ := by
                  by_cases heq : a = x
                  · subst heq; rfl
                  · exact Adj.reachable (hadj_of_q_eq heq (ha.trans hx.symm))
                have hxy' : (G.induce S).Reachable ⟨x, m, hm, hx⟩ ⟨y, m + 1, by omega, hy⟩ :=
                  Adj.reachable hxy
                have hyb : (G.induce S).Reachable ⟨y, m + 1, by omega, hy⟩
                    ⟨b, m + 1, by omega, hb⟩ := by
                  by_cases heq : y = b
                  · subst heq; rfl
                  · exact Adj.reachable (hadj_of_q_eq heq (hy.trans hb.symm))
                exact (hax.trans hxy').trans hyb
              have hle_reach : ∀ {a b : V} {m₁ m₂ : ℕ} (hm₁ : n₀ ≤ m₁) (hm₂ : m₁ ≤ m₂)
                  (ha : q a = r.1 m₁) (hb : q b = r.1 m₂),
                  (G.induce S).Reachable ⟨a, m₁, hm₁, ha⟩ ⟨b, m₂, by omega, hb⟩ := by
                intro a b m₁ m₂ hm₁ hm₂ ha hb
                obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm₂
                induction d generalizing b with
                | zero =>
                  by_cases heq : a = b
                  · subst heq; rfl
                  · exact Adj.reachable (hadj_of_q_eq heq (ha.trans hb.symm))
                | succ d ih =>
                  obtain ⟨w, hw⟩ := Quotient.exists_rep (r.1 (m₁ + d))
                  exact (ih (Nat.le_add_right m₁ d) hw).trans (hstep (m₁ + d) (by omega) hw hb)
              rcases le_total n₁ n₂ with hle | hle
              · exact hle_reach hn₁ hle hu hv
              · exact (hle_reach hn₂ hle hv hu).symm
            exact subset_uniqueInfiniteComp_of_infinite_connected h1 hK'_fin hS_disj hS_conn hS_inf
          obtain ⟨n₁, hn₁, hS₁⟩ := hray_lift r₁
          obtain ⟨n₂, hn₂, hS₂⟩ := hray_lift r₂
          obtain ⟨N₁, hN₁⟩ := r₁.eventually_mem_endComponent hK
          obtain ⟨N₂, hN₂⟩ := r₂.eventually_mem_endComponent hK
          let m₁ := max n₁ N₁; let m₂ := max n₂ N₂
          obtain ⟨x₁, hx₁⟩ := Quotient.exists_rep (r₁.1 m₁)
          obtain ⟨x₂, hx₂⟩ := Quotient.exists_rep (r₂.1 m₂)
          have hx₁U : x₁ ∈ uniqueInfiniteComp G h1 K' hK'_fin := hS₁ ⟨m₁, le_max_left _ _, hx₁⟩
          have hx₂U : x₂ ∈ uniqueInfiniteComp G h1 K' hK'_fin := hS₂ ⟨m₂, le_max_left _ _, hx₂⟩
          obtain ⟨p⟩ := (uniqueInfiniteComp_connected h1 hK'_fin).preconnected
            ⟨x₁, hx₁U⟩ ⟨x₂, hx₂U⟩
          -- Project `p` in `G - K'` to a walk in `H - K`!
          have hproj : ∀ {a b : uniqueInfiniteComp G h1 K' hK'_fin}
              (w : (G.induce (uniqueInfiniteComp G h1 K' hK'_fin)).Walk a b),
              (H.induce Kᶜ).Reachable
                ⟨q a.1, fun h ↦ Set.disjoint_right.mp (uniqueInfiniteComp_disjoint h1 hK'_fin)
                  a.2 h⟩
                ⟨q b.1, fun h ↦ Set.disjoint_right.mp (uniqueInfiniteComp_disjoint h1 hK'_fin)
                  b.2 h⟩ := by
            intro a b w
            induction w with
            | nil => rfl
            | @cons a z b haz tail ih =>
              by_cases hqz : q a.1 = q z.1
              · convert ih using 1; exact Subtype.ext hqz
              · have hadj' : (H.induce Kᶜ).Adj
                    ⟨q a.1, fun h ↦ Set.disjoint_right.mp
                      (uniqueInfiniteComp_disjoint h1 hK'_fin) a.2 h⟩
                    ⟨q z.1, fun h ↦ Set.disjoint_right.mp
                      (uniqueInfiniteComp_disjoint h1 hK'_fin) z.2 h⟩ :=
                  hq_adj hqz haz
                exact hadj'.reachable.trans ih
          have hreach_m : (H.induce Kᶜ).Reachable
              ⟨r₁.1 m₁, hn₁ m₁ (le_max_left _ _)⟩ ⟨r₂.1 m₂, hn₂ m₂ (le_max_left _ _)⟩ := by
            have hp' := hproj p
            convert hp' using 1
            · exact Subtype.ext hx₁.symm
            · exact Subtype.ext hx₂.symm
          have hm₁_mem : r₁.1 m₁ ∈ (r₁.endComponent hK : Set W) := hN₁ m₁ (le_max_right _ _)
          have hm₂_mem : r₂.1 m₂ ∈ (r₂.endComponent hK : Set W) := hN₂ m₂ (le_max_right _ _)
          have hcomp_eq : H.componentComplMk (hn₁ m₁ (le_max_left _ _)) =
              H.componentComplMk (hn₂ m₂ (le_max_left _ _)) := ConnectedComponent.sound hreach_m
          have heq₁ : H.componentComplMk (hn₁ m₁ (le_max_left _ _)) = r₁.endComponent hK :=
            hm₁_mem.2
          have heq₂ : H.componentComplMk (hn₂ m₂ (le_max_left _ _)) = r₂.endComponent hK :=
            hm₂_mem.2
          exact heq₁.symm.trans (hcomp_eq.trans heq₂)
  -- Now construct the compressed `K_{3,3}`-topological minor model `(f', Q)` in `H`!
  have hmod : IsTopologicalMinorModel K33 G f :=
    ⟨hf_inj, P, hP_symm, hP_path, hP_avoid, hP_disj⟩
  -- Key property at each branch vertex `f u`: its 3 neighbors in `G` are precisely `(P h).snd`!
  have hbranch_nbr : ∀ (u : Fin 3 ⊕ Fin 3) (z : V), G.Adj (f u) z →
      ∃ (v : Fin 3 ⊕ Fin 3) (h : K33.Adj u v), (P h).snd = z := by
    intro u z huz
    -- Use bijectivity of `v ↦ (P h).snd` from `K33.neighborFinset u` (card 3) to
    -- `G.neighborFinset (f u)` (card 3).
    let emb : K33.neighborSet u ↪ G.neighborSet (f u) :=
      ⟨fun v ↦ ⟨(P v.2).snd, Walk.adj_snd fun hnil ↦
          hf_inj.ne (show K33.Adj u v.1 from v.2).ne hnil.eq⟩,
        fun v₁ v₂ heq ↦ by
          apply Subtype.ext
          by_contra hne
          have hval : (P v₁.2).snd = (P v₂.2).snd := congrArg Subtype.val heq
          have hnn₁ : ¬ (P v₁.2).Nil := fun hnil ↦
            hf_inj.ne (show K33.Adj u v₁.1 from v₁.2).ne hnil.eq
          have hne_fu : (P v₁.2).snd ≠ f u := (Walk.adj_snd hnn₁).ne.symm
          have hmem₁ : (P v₁.2).snd ∈ (P v₁.2).support := (P v₁.2).getVert_mem_support 1
          have hmem₂ : (P v₁.2).snd ∈ (P v₂.2).support :=
            hval ▸ (P v₂.2).getVert_mem_support 1
          have hedge_ne : s(u, v₁.1) ≠ s(u, v₂.1) := by
            intro hs; rw [Sym2.eq_iff] at hs
            rcases hs with ⟨_, h⟩ | ⟨h, _⟩
            · exact hne h
            · exact (show K33.Adj u v₂.1 from v₂.2).ne h
          obtain ⟨h1', h2'⟩ := hP_disj v₁.2 v₂.2 hedge_ne _ hmem₁ hmem₂
          exact hne (hf_inj ((h1'.resolve_left hne_fu).symm.trans (h2'.resolve_left hne_fu)))⟩
    have hcard_eq : Fintype.card (K33.neighborSet u) = Fintype.card (G.neighborSet (f u)) := by
      rw [card_neighborSet_eq_degree, card_neighborSet_eq_degree, hreg (f u), k33_degree u]
    have hbij : Function.Bijective emb :=
      (Fintype.bijective_iff_injective_and_card emb).mpr ⟨emb.injective, hcard_eq⟩
    obtain ⟨⟨v, huv⟩, hv_eq⟩ := hbij.2 ⟨z, huz⟩
    exact ⟨v, huv, congrArg Subtype.val hv_eq⟩
  let f' : Fin 3 ⊕ Fin 3 → W := q ∘ f
  -- Claim 1: `f' = q ∘ f` is injective (no triangle contains 2 branch vertices).
  have hwalk_eq_single : ∀ {a b : V} (p : G.Walk a b) (hab : G.Adj a b),
      p.IsPath → p.snd = b → p = Walk.cons hab .nil := by
    intro a b p hab hp hsnd
    cases p with
    | nil => exact (hab.ne rfl).elim
    | @cons _ x _ hax tail =>
      rw [Walk.snd_cons] at hsnd
      subst hsnd
      cases tail with
      | nil => rfl
      | @cons _ y _ hxy tail2 =>
        have hnd := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact (hnd.2.1 (by simp)).elim
  have hf'_inj : Function.Injective f' := by
    intro u v hq_uv
    by_contra huv
    have hadj_uv : G.Adj (f u) (f v) := hadj_of_q_eq (hf_inj.ne huv) hq_uv
    obtain ⟨w₁, hw₁, hsnd₁⟩ := hbranch_nbr u (f v) hadj_uv
    have hfv_mem : f v ∈ (P hw₁).support := hsnd₁ ▸ (P hw₁).getVert_mem_support 1
    have hv_eq_w₁ : v = w₁ := (hP_avoid hw₁ v hfv_mem).resolve_left (Ne.symm huv)
    have hK_uv : K33.Adj u v := hv_eq_w₁ ▸ hw₁
    -- Pick the third vertex `z` of the triangle containing `f u` and `f v`.
    obtain ⟨a, b, hab, hua, hub, hab_adj, hfib⟩ := hfiber_eq (f u)
    have hfv_in : f v ∈ ({f u, a, b} : Set V) := hfib ▸ hq_uv.symm
    have ⟨z, huz, hvz⟩ : ∃ z : V, G.Adj (f u) z ∧ G.Adj (f v) z := by
      rcases hfv_in with h1' | rfl | rfl
      · exact (hf_inj.ne huv h1'.symm).elim
      · exact ⟨b, hub, hab_adj⟩
      · exact ⟨a, hua, hab_adj.symm⟩
    obtain ⟨w₂, hw₂, hsnd₂⟩ := hbranch_nbr u z huz
    obtain ⟨w₃, hw₃, hsnd₃⟩ := hbranch_nbr v z hvz
    have hw₂_ne : w₂ ≠ v := by
      rintro rfl
      cases hv_eq_w₁
      exact hvz.ne (hsnd₂.symm.trans hsnd₁).symm
    have hw₃_ne : w₃ ≠ u := by
      rintro rfl
      have h1' : (P hw₃).snd = f w₃ := by
        have hsym : P hw₃ = (P hK_uv).reverse := hP_symm hK_uv
        have hsnd : (P hK_uv).snd = f v := by cases hv_eq_w₁; exact hsnd₁
        have h1_path : P hK_uv = Walk.cons hadj_uv .nil :=
          hwalk_eq_single (P hK_uv) hadj_uv (hP_path hK_uv) hsnd
        rw [hsym, h1_path]; rfl
      exact huz.ne (hsnd₃.symm.trans h1').symm
    have hedge_ne : s(u, w₂) ≠ s(v, w₃) := by
      intro hs; rw [Sym2.eq_iff] at hs
      rcases hs with ⟨h1', _⟩ | ⟨_, h2'⟩
      · exact huv h1'
      · exact hw₂_ne h2'
    have hz_mem₂ : z ∈ (P hw₂).support := hsnd₂ ▸ (P hw₂).getVert_mem_support 1
    have hz_mem₃ : z ∈ (P hw₃).support := hsnd₃ ▸ (P hw₃).getVert_mem_support 1
    obtain ⟨hend₂, hend₃⟩ := hP_disj hw₂ hw₃ hedge_ne z hz_mem₂ hz_mem₃
    have hz_w₂ : z = f w₂ := hend₂.resolve_left huz.ne.symm
    have hz_w₃ : z = f w₃ := hend₃.resolve_left hvz.ne.symm
    have hw₂₃ : w₂ = w₃ := hf_inj (hz_w₂.symm.trans hz_w₃)
    exact k33_no_triangle hK_uv (hw₂₃ ▸ hw₃) hw₂.symm
  -- Claim 2: `compressWalk (P h)` avoids `f' w` for `w ∉ {u, v}`.
  have hcomp_avoid : ∀ ⦃u v : Fin 3 ⊕ Fin 3⦄ (h : K33.Adj u v) (w : Fin 3 ⊕ Fin 3),
      f' w ∈ (compressWalk q hq_adj (P h)).support → w = u ∨ w = v := by
    intro u v h w hw
    by_contra hnot
    push Not at hnot
    obtain ⟨z, hzP, hqz⟩ := mem_support_compressWalk q hq_adj (P h) hw
    have hzf : z ≠ f w := fun heq ↦ by
      rcases hP_avoid h w (heq ▸ hzP) with rfl | rfl <;> [exact hnot.1 rfl; exact hnot.2 rfl]
    have hadj_wz : G.Adj (f w) z := hadj_of_q_eq hzf.symm hqz.symm
    obtain ⟨w', hw', hsnd'⟩ := hbranch_nbr w z hadj_wz
    have hedge_ne : s(u, v) ≠ s(w, w') := by
      intro hs; rw [Sym2.eq_iff] at hs
      rcases hs with ⟨h1', _⟩ | ⟨_, h2'⟩
      · exact hnot.1 h1'.symm
      · exact hnot.2 h2'.symm
    have hz_mem' : z ∈ (P hw').support := hsnd' ▸ (P hw').getVert_mem_support 1
    obtain ⟨hend₁, _⟩ := hP_disj h hw' hedge_ne z hzP hz_mem'
    rcases hend₁ with rfl | rfl
    · exact hnot.1 (hf'_inj hqz.symm)
    · exact hnot.2 (hf'_inj hqz.symm)
  -- Claim 3: `compressWalk (P h₁)` and `compressWalk (P h₂)` are internally disjoint!
  have hcomp_disj : ∀ ⦃u₁ v₁ u₂ v₂ : Fin 3 ⊕ Fin 3⦄ (h₁ : K33.Adj u₁ v₁) (h₂ : K33.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → ∀ c : W,
        c ∈ (compressWalk q hq_adj (P h₁)).support →
        c ∈ (compressWalk q hq_adj (P h₂)).support →
          (c = f' u₁ ∨ c = f' v₁) ∧ (c = f' u₂ ∨ c = f' v₂) := by
    intro u₁ v₁ u₂ v₂ h₁ h₂ hedge_ne c hc₁ hc₂
    by_cases hbr : ∃ w : Fin 3 ⊕ Fin 3, c = f' w
    · obtain ⟨w, rfl⟩ := hbr
      exact ⟨(hcomp_avoid h₁ w hc₁).imp (congrArg f') (congrArg f'),
        (hcomp_avoid h₂ w hc₂).imp (congrArg f') (congrArg f')⟩
    · push Not at hbr
      exfalso
      obtain ⟨z₁, hz₁P, hqz₁⟩ := mem_support_compressWalk q hq_adj (P h₁) hc₁
      obtain ⟨z₂, hz₂P, hqz₂⟩ := mem_support_compressWalk q hq_adj (P h₂) hc₂
      let T : Set V := {x : V | q x = c}
      have hT_fin : T.Finite := hfiber_fin c
      have hT_card : T.ncard = 3 := hfiber_card c
      let A₁ : Set V := T ∩ {x : V | x ∈ (P h₁).support}
      let A₂ : Set V := T ∩ {x : V | x ∈ (P h₂).support}
      have hA_disj : Disjoint A₁ A₂ := by
        rw [Set.disjoint_left]
        intro x ⟨hxT, hx₁⟩ ⟨_, hx₂⟩
        obtain ⟨hend₁, _⟩ := hP_disj h₁ h₂ hedge_ne x hx₁ hx₂
        rcases hend₁ with rfl | rfl
        · exact hbr u₁ hxT.symm
        · exact hbr v₁ hxT.symm
      -- Each `z_i` is internal to `P h_i`, so has 2 neighbors in `P h_i`, at least 1 inside `T`!
      have hcard_ge2 : ∀ {u v : Fin 3 ⊕ Fin 3} (h : K33.Adj u v) {z : V},
          q z = c → z ∈ (P h).support → 2 ≤ (T ∩ {x : V | x ∈ (P h).support}).ncard := by
        intro u v h z hqz hzP
        have hzu : z ≠ f u := fun heq ↦ hbr u (hqz.symm.trans (congrArg q heq))
        have hzv : z ≠ f v := fun heq ↦ hbr v (hqz.symm.trans (congrArg q heq))
        obtain ⟨x, y, hxy, hxP, hyP, hzx, hzy⟩ :=
          exists_two_adj_of_internal_mem_support (P h) (hP_path h) hzP hzu hzv
        have hxy_in_T : q x = c ∨ q y = c := by
          by_contra hnot
          push Not at hnot
          obtain ⟨w, -, hw_uniq⟩ := huniq_ext z
          have h1' := hw_uniq x ⟨hzx, hqz.symm ▸ hnot.1⟩
          have h2' := hw_uniq y ⟨hzy, hqz.symm ▸ hnot.2⟩
          exact hxy (h1'.trans h2'.symm)
        rcases hxy_in_T with hqx | hqy
        · have hsub : ({z, x} : Set V) ⊆ T ∩ {w : V | w ∈ (P h).support} := by
            rintro w (rfl | rfl)
            · exact ⟨hqz, hzP⟩
            · exact ⟨hqx, hxP⟩
          have hle := Set.ncard_le_ncard hsub (hT_fin.subset Set.inter_subset_left)
          rw [Set.ncard_pair hzx.ne] at hle; exact hle
        · have hsub : ({z, y} : Set V) ⊆ T ∩ {w : V | w ∈ (P h).support} := by
            rintro w (rfl | rfl)
            · exact ⟨hqz, hzP⟩
            · exact ⟨hqy, hyP⟩
          have hle := Set.ncard_le_ncard hsub (hT_fin.subset Set.inter_subset_left)
          rw [Set.ncard_pair hzy.ne] at hle; exact hle
      have h1_ge2 := hcard_ge2 h₁ hqz₁ hz₁P
      have h2_ge2 := hcard_ge2 h₂ hqz₂ hz₂P
      have hun_sub : A₁ ∪ A₂ ⊆ T := Set.union_subset Set.inter_subset_left Set.inter_subset_left
      have hle := Set.ncard_le_ncard hun_sub hT_fin
      rw [Set.ncard_union_eq hA_disj (hT_fin.subset Set.inter_subset_left)
        (hT_fin.subset Set.inter_subset_left), hT_card] at hle
      dsimp only [A₁, A₂] at hle
      omega
  -- Symmetrize `P_dir h := (compressWalk q hq_adj (P h)).bypass` cleanly while tracking lengths.
  let P_dir : ∀ ⦃u v : Fin 3 ⊕ Fin 3⦄, K33.Adj u v → H.Walk (f' u) (f' v) :=
    fun _ _ h ↦ (compressWalk q hq_adj (P h)).bypass
  let Q : ∀ ⦃u v : Fin 3 ⊕ Fin 3⦄, K33.Adj u v → H.Walk (f' u) (f' v) := fun u v h ↦
    if (Quot.out s(u, v)).1 = u then P_dir h else (P_dir h.symm).reverse
  have hQ_or : ∀ ⦃u v⦄ (h : K33.Adj u v), Q h = P_dir h ∨ Q h = (P_dir h.symm).reverse := by
    intro u v h; dsimp [Q]; split_ifs <;> simp
  have hQ_len_le : ∀ ⦃u v⦄ (h : K33.Adj u v),
      (Q h).length ≤ (compressWalk q hq_adj (P h)).length := by
    intro u v h
    rcases hQ_or h with hQ | hQ <;> rw [hQ]
    · exact Walk.length_bypass_le_length _
    · rw [Walk.length_reverse]
      calc (P_dir h.symm).length ≤ (compressWalk q hq_adj (P h.symm)).length :=
            Walk.length_bypass_le_length _
      _ = (compressWalk q hq_adj (P h).reverse).length := by rw [hP_symm h]
      _ = (compressWalk q hq_adj (P h)).length := compressWalk_reverse_length q hq_adj (P h)
  -- Find an edge `(inl 0, inr j₀)` whose first step stays inside the triangle of `f (inl 0)`.
  obtain ⟨a₀, _, _, hua₀, -, -, hfib₀⟩ := hfiber_eq (f (Sum.inl 0))
  obtain ⟨v₀, hv₀, hsnd₀⟩ := hbranch_nbr (Sum.inl 0) a₀ hua₀
  obtain ⟨j₀, rfl⟩ : ∃ j₀ : Fin 3, v₀ = Sum.inr j₀ := by
    cases v₀ with
    | inl i => simp [K33] at hv₀
    | inr j => exact ⟨j, rfl⟩
  have hqa₀ : q (f (Sum.inl 0)) = q a₀ :=
    (show a₀ ∈ {x : V | q x = q (f (Sum.inl 0))} by rw [hfib₀]; simp).symm
  have hlt₀ : (Q (k33_adj_inl_inr 0 j₀)).length < (P (k33_adj_inl_inr 0 j₀)).length := by
    have hnn : ¬ (P (k33_adj_inl_inr 0 j₀)).Nil := fun hnil ↦
      hf_inj.ne (k33_adj_inl_inr 0 j₀).ne hnil.eq
    calc (Q (k33_adj_inl_inr 0 j₀)).length
        ≤ (compressWalk q hq_adj (P (k33_adj_inl_inr 0 j₀))).length := hQ_len_le _
    _ < (P (k33_adj_inl_inr 0 j₀)).length :=
      compressWalk_length_lt_of_fst_eq q hq_adj _ hnn (hsnd₀ ▸ hqa₀)
  have hsum_lt : (∑ i : Fin 3, ∑ j : Fin 3, (Q (k33_adj_inl_inr i j)).length) <
      (∑ i : Fin 3, ∑ j : Fin 3, (P (k33_adj_inl_inr i j)).length) := by
    refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      (hQ_len_le _).trans (compressWalk_length_le q hq_adj _)) ?_
    refine ⟨(0 : Fin 3), Finset.mem_univ _, Finset.sum_lt_sum
      (fun j _ ↦ (hQ_len_le _).trans (compressWalk_length_le q hq_adj _))
      ⟨j₀, Finset.mem_univ _, hlt₀⟩⟩
  -- Assemble all properties of `(W, H, f', Q)`.
  refine ⟨W, H, hH_lf, hH_minor, hH_vt, hH_one, f', Q, hf'_inj, ?_, ?_, ?_, ?_, hsum_lt⟩
  · intro u v h
    have hmem : (Quot.out s(u, v)).1 ∈ s(u, v) := Sym2.out_fst_mem s(u, v)
    rw [Sym2.mem_iff] at hmem
    have hcomm : s(v, u) = s(u, v) := Sym2.eq_swap
    dsimp [Q]
    rw [hcomm]
    rcases hmem with h1' | h2'
    · rw [ite_eq_left h1', ite_eq_right (h1'.trans_ne h.ne)]
    · rw [ite_eq_left h2', ite_eq_right (h2'.trans_ne h.ne.symm), Walk.reverse_reverse]
  · intro u v h
    rcases hQ_or h with hQ | hQ <;> rw [hQ]
    · exact Walk.bypass_isPath _
    · exact (Walk.bypass_isPath _).reverse
  · intro u v h w hw
    rcases hQ_or h with hQ | hQ <;> rw [hQ] at hw
    · exact hcomp_avoid h w (Walk.support_bypass_subset_support _ hw)
    · rw [Walk.support_reverse, List.mem_reverse] at hw
      exact (hcomp_avoid h.symm w (Walk.support_bypass_subset_support _ hw)).symm
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hedge_ne c hc₁ hc₂
    have hsub : ∀ {u v} (h : K33.Adj u v), c ∈ (Q h).support →
        c ∈ (compressWalk q hq_adj (P h)).support ∨
          c ∈ (compressWalk q hq_adj (P h.symm)).support := fun h hc ↦ by
      rcases hQ_or h with hQ | hQ <;> rw [hQ] at hc
      · exact .inl (Walk.support_bypass_subset_support _ hc)
      · rw [Walk.support_reverse, List.mem_reverse] at hc
        exact .inr (Walk.support_bypass_subset_support _ hc)
    rcases hsub h₁ hc₁ with hc₁' | hc₁' <;> rcases hsub h₂ hc₂ with hc₂' | hc₂'
    · exact hcomp_disj h₁ h₂ hedge_ne c hc₁' hc₂'
    · have hd := hcomp_disj h₁ h₂.symm (by rwa [Sym2.eq_swap (a := v₂)]) c hc₁' hc₂'
      exact ⟨hd.1, hd.2.symm⟩
    · have hd := hcomp_disj h₁.symm h₂ (by rwa [Sym2.eq_swap (a := v₁)]) c hc₁' hc₂'
      exact ⟨hd.1.symm, hd.2⟩
    · have hd := hcomp_disj h₁.symm h₂.symm
        (by rwa [Sym2.eq_swap (a := v₁), Sym2.eq_swap (a := v₂)]) c hc₁' hc₂'
      exact ⟨hd.1.symm, hd.2.symm⟩

/-- **Quasi-4-Connected Minor Reduction**: every locally finite, vertex-transitive, one-ended,
non-Wagner-planar simple graph $G$ admits a minor $H$ that is locally finite, vertex-transitive,
one-ended, non-Wagner-planar, and quasi-$4$-connected. -/
theorem exists_quasiFourConnected_minor {V : Type u} (G : SimpleGraph V) [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (h1 : G.IsOneEnded) (hnp : ¬ G.IsWagnerPlanar) :
    ∃ (W : Type u) (H : SimpleGraph W) (_ : H.LocallyFinite),
      IsMinor H G ∧ H.IsVertexTransitive ∧ H.IsOneEnded ∧
        ¬ H.IsWagnerPlanar ∧ H.IsQuasiFourConnected := by
  by_cases hq4 : G.IsQuasiFourConnected
  · exact ⟨V, G, inferInstance, IsMinor.refl G, hvt, h1, hnp, hq4⟩
  obtain ⟨hreg, -⟩ := exists_regular_three_and_triangle_of_not_isQuasiFourConnected G hvt h1 hq4
  obtain ⟨f₀, hf₀_inj, P₀, hP₀_symm, hP₀_path, hP₀_avoid, hP₀_disj⟩ :=
    (isTopologicalMinor_iff K33 G).mp
      (isTopologicalMinor_k33_of_deg_three_not_isWagnerPlanar hreg hnp)
  suffices hstrong : ∀ n : ℕ, ∀ {U : Type u} (H : SimpleGraph U) [H.LocallyFinite],
      H.IsVertexTransitive → H.IsOneEnded →
      ∀ (f : Fin 3 ⊕ Fin 3 → U) (P : ∀ ⦃u v⦄, K33.Adj u v → H.Walk (f u) (f v)),
        Function.Injective f →
        (∀ ⦃u v⦄ (h : K33.Adj u v), P h.symm = (P h).reverse) →
        (∀ ⦃u v⦄ (h : K33.Adj u v), (P h).IsPath) →
        (∀ ⦃u v⦄ (h : K33.Adj u v) (w : Fin 3 ⊕ Fin 3),
          f w ∈ (P h).support → w = u ∨ w = v) →
        (∀ ⦃u₁ v₁ u₂ v₂⦄ (h₁ : K33.Adj u₁ v₁) (h₂ : K33.Adj u₂ v₂),
          s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z, z ∈ (P h₁).support → z ∈ (P h₂).support →
            (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)) →
        (∑ i : Fin 3, ∑ j : Fin 3, (P (k33_adj_inl_inr i j)).length) = n →
        ∃ (W : Type u) (H' : SimpleGraph W) (_ : H'.LocallyFinite),
          IsMinor H' H ∧ H'.IsVertexTransitive ∧ H'.IsOneEnded ∧
            ¬ H'.IsWagnerPlanar ∧ H'.IsQuasiFourConnected from
    hstrong _ G hvt h1 f₀ P₀ hf₀_inj hP₀_symm hP₀_path hP₀_avoid hP₀_disj rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U H _ hHvt hH1 f P hf_inj hP_symm hP_path hP_avoid hP_disj hlen
    by_cases hHq4 : H.IsQuasiFourConnected
    · have hHnp : ¬ H.IsWagnerPlanar := fun hwp ↦
        hwp.not_isMinor_completeBipartiteGraph_fin3
          (IsTopologicalMinorModel.isMinor ⟨hf_inj, P, hP_symm, hP_path, hP_avoid, hP_disj⟩)
      exact ⟨U, H, inferInstance, IsMinor.refl H, hHvt, hH1, hHnp, hHq4⟩
    · obtain ⟨hHreg, hHtri⟩ :=
        exists_regular_three_and_triangle_of_not_isQuasiFourConnected H hHvt hH1 hHq4
      obtain ⟨W₁, H₁, hH₁lf, hH₁m, hH₁vt, hH₁1, f₁, P₁, hf₁, hP₁s, hP₁p, hP₁a, hP₁d, hlt⟩ :=
        triangleQuotient_step H hHvt hH1 hHreg hHtri f P hf_inj hP_symm hP_path hP_avoid hP_disj
      let _ : H₁.LocallyFinite := hH₁lf
      obtain ⟨W₂, H₂, hH₂lf, hH₂m, hH₂vt, hH₂1, hH₂np, hH₂q4⟩ :=
        ih _ (hlen ▸ hlt) H₁ hH₁vt hH₁1 f₁ P₁ hf₁ hP₁s hP₁p hP₁a hP₁d rfl
      exact ⟨W₂, H₂, hH₂lf, hH₂m.trans hH₁m, hH₂vt, hH₂1, hH₂np, hH₂q4⟩

end QuasiFourReduction

end SimpleGraph
