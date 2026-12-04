module

public import PaperLib.Geometry.Metric.LpCompression.Defs
public import PaperLib.Geometry.Metric.LpCompression.SimplicialTree
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TreeRealization
public import PaperLib.Combinatorics.SimpleGraph.RootedTree

import Mathlib.Topology.Metrizable.Basic

/-!
# $\ell^p$ Embeddings of Separable Metric Trees and Countable Tree-Product Subsets

This module extends the simplicial-tree $\ell^p$ embeddings of
`PaperLib.Geometry.Metric.LpCompression.SimplicialTree` to arbitrary separable metric trees
($\mathbb{R}$-trees) and countable metric spaces admitting finite metric-tree-product embeddings:

1. **Discretization of separable metric trees
   (`Metric.IsRealTree.exists_roughIsometry_countable_tree`)**: every nonempty separable metric
   tree $T$ is $(1, 6)$-quasi-isometric (in fact, $(1, 5/2)$-roughly isometric via a surjective map)
   to a countable simplicial tree `(V, G)`, built from the level-$k$ equivalence classes on the
   annuli $\{x \in T \mid k \le \mathrm{dist}(o, x) < k + 1\}$ under the ultrametric Gromov-product
   relation $k - 1/4 \le (x \mid y)_o$.
2. **Separable geodesic hull of countable images
   (`Metric.IsRealTree.exists_separable_subtree_of_countable`)**: for any metric tree $T$ and any
   map $g : X \to T$ from a countable type $X$, the geodesic hull
   $H = \{z \in T \mid \exists\, a, b \in X,\; \mathrm{dist}(g(a), z) + \mathrm{dist}(z, g(b))
   = \mathrm{dist}(g(a), g(b))\}$ is a separable metric tree containing $\mathrm{range}(g)$
   isometrically.
3. **$\ell^1$ quasi-isometric embeddings, concave $\ell^q$ compression, and $\ell^q$ compression
   exponent $1$ for countable tree-product spaces**: for every countable pseudometric space $X$
   satisfying `Metric.AdmitsTreeProductEmbedding m X`, we deduce
   `Metric.AdmitsTreeProductEmbedding.admitsLpEmbedding_one`,
   `Metric.AdmitsTreeProductEmbedding.hasConcaveLpCompression`, and
   `Metric.AdmitsTreeProductEmbedding.lpCompressionExponent_eq_one` for all real $q \ge 1$.
4. **Concrete witnesses**: nontrivial positive witnesses on the bi-infinite integer line
   `SimpleGraph.hasse ℤ` and the planar integer grid $\mathbb{Z} \times \mathbb{Z}$.

## Main declarations

- `Metric.IsRealTree.exists_roughIsometry_countable_tree`
- `Metric.IsRealTree.exists_separable_subtree_of_countable`
- `Metric.AdmitsTreeProductEmbedding.admitsLpEmbedding_one`
- `Metric.AdmitsTreeProductEmbedding.hasConcaveLpCompression`
- `Metric.AdmitsTreeProductEmbedding.lpCompressionExponent_eq_one`
- `SimpleGraph.admitsLpEmbedding_one_hasse_int`,
  `SimpleGraph.lpCompressionExponent_hasse_int`,
  `Metric.admitsLpEmbedding_one_int_prod`,
  `Metric.lpCompressionExponent_int_prod`
-/

@[expose] public section

open scoped ENNReal

namespace Metric

/-! ### Leveled Parent-Tree Helper -/

section LeveledTree

/-- The undirected graph determined by a rooted level function `lvl : V → ℕ` and parent map
`par : V → V` with `lvl r₀ = 0`, `lvl v = 0 → v = r₀`, `par r₀ = r₀`, and
`lvl (par v) + 1 = lvl v` for `v ≠ r₀`. -/
private def leveledGraph {V : Type*} (r₀ : V) (lvl : V → ℕ) (par : V → V)
    (hlvl_par : ∀ v, v ≠ r₀ → lvl (par v) + 1 = lvl v) : SimpleGraph V where
  Adj u v := (u ≠ r₀ ∧ par u = v) ∨ (v ≠ r₀ ∧ par v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun v h ↦ by
    rcases h with ⟨hne, heq⟩ | ⟨hne, heq⟩ <;>
    · have := hlvl_par v hne; rw [heq] at this; omega⟩

private lemma leveledGraph_isTree {V : Type*} (r₀ : V) (lvl : V → ℕ) (par : V → V)
    (hlvl_r₀ : lvl r₀ = 0) (hpar_r₀ : par r₀ = r₀) (hlvl_zero : ∀ v, lvl v = 0 → v = r₀)
    (hlvl_par : ∀ v, v ≠ r₀ → lvl (par v) + 1 = lvl v) :
    (leveledGraph r₀ lvl par hlvl_par).IsTree := by
  let G := leveledGraph r₀ lvl par hlvl_par
  have hpar_le : ∀ v : V, lvl (par v) ≤ lvl v := fun v ↦ by
    by_cases hv : v = r₀
    · subst hv; rw [hpar_r₀]
    · have := hlvl_par v hv; omega
  have hpar_iter_le : ∀ (k : ℕ) (v : V), lvl (par^[k] v) ≤ lvl v := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ le_rfl
    | succ k ih => exact fun v ↦ by rw [Function.iterate_succ_apply]; exact (ih _).trans (hpar_le v)
  have hreach_root : ∀ n : ℕ, ∀ v : V, lvl v = n → G.Reachable v r₀ := fun n ↦ by
    induction n with
    | zero => intro v hv; rw [hlvl_zero v hv]
    | succ k ih =>
      intro v hv
      have hv_ne : v ≠ r₀ := fun h ↦ by rw [h, hlvl_r₀] at hv; exact Nat.zero_ne_add_one k hv
      exact (SimpleGraph.Adj.reachable (Or.inl ⟨hv_ne, rfl⟩)).trans
        (ih (par v) (by have := hlvl_par v hv_ne; omega))
  have hconn : G.Connected := @SimpleGraph.Connected.mk V G
    (fun u v ↦ (hreach_root (lvl u) u rfl).trans (hreach_root (lvl v) v rfl).symm) ⟨r₀⟩
  have hbridge_par : ∀ u : V, u ≠ r₀ → G.IsBridge s(u, par u) := fun u hu ↦ by
    rw [SimpleGraph.isBridge_iff]
    let S : Set V := {x : V | ∃ k : ℕ, par^[k] x = u}
    have hstep : ∀ {a b : V}, (G.deleteEdges {s(u, par u)}).Adj a b → (a ∈ S ↔ b ∈ S) := by
      intro a b hab
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hab
      have hdir : ∀ x y : V, x ≠ r₀ → par x = y → s(x, y) ≠ s(u, par u) → (x ∈ S ↔ y ∈ S) :=
        fun x y _ hxy hne ↦ ⟨fun ⟨k, hk⟩ ↦ by
          cases k with
          | zero => exact absurd (by rw [← hxy, show x = u from hk]) hne
          | succ m => rw [Function.iterate_succ_apply, hxy] at hk; exact ⟨m, hk⟩,
          fun ⟨k, hk⟩ ↦ ⟨k + 1, by rw [Function.iterate_succ_apply, hxy]; exact hk⟩⟩
      rcases hab.1 with ⟨ha, hpa⟩ | ⟨hb, hpb⟩
      · exact hdir a b ha hpa hab.2
      · exact (hdir b a hb hpb (fun h ↦ hab.2 (Sym2.eq_swap.trans h))).symm
    have hwalk : ∀ {a b : V}, (G.deleteEdges {s(u, par u)}).Walk a b → (a ∈ S ↔ b ∈ S) := by
      intro a b p; induction p with
      | nil => exact Iff.rfl
      | cons h _ ih => exact (hstep h).trans ih
    rintro ⟨p⟩
    obtain ⟨k, hk⟩ := (hwalk p).mp ⟨0, rfl⟩
    have h1 := hpar_iter_le k (par u); rw [hk] at h1; have h2 := hlvl_par u hu; omega
  refine ⟨hconn, SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_⟩
  rcases hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
  · exact hbridge_par a ha
  · rw [Sym2.eq_swap]; exact hbridge_par b hb

private lemma leveledGraph_iter_lvl {V : Type*} (r₀ : V) (lvl : V → ℕ) (par : V → V)
    (hlvl_r₀ : lvl r₀ = 0) (hlvl_par : ∀ v, v ≠ r₀ → lvl (par v) + 1 = lvl v) :
    ∀ (k : ℕ) (v : V), k ≤ lvl v → lvl (par^[k] v) = lvl v - k := fun k ↦ by
  induction k with
  | zero => intro v _; simp
  | succ k ih =>
    intro v hk
    have hv_ne : v ≠ r₀ := fun h ↦ by rw [h, hlvl_r₀] at hk; omega
    have hpar_lvl := hlvl_par v hv_ne
    rw [Function.iterate_succ_apply, ih (par v) (by omega)]; omega

private lemma leveledGraph_dist_root {V : Type*} (r₀ : V) (lvl : V → ℕ) (par : V → V)
    (hlvl_r₀ : lvl r₀ = 0) (hpar_r₀ : par r₀ = r₀) (hlvl_zero : ∀ v, lvl v = 0 → v = r₀)
    (hlvl_par : ∀ v, v ≠ r₀ → lvl (par v) + 1 = lvl v) :
    ∀ v : V, (leveledGraph r₀ lvl par hlvl_par).dist r₀ v = lvl v := by
  let G := leveledGraph r₀ lvl par hlvl_par
  have hT := leveledGraph_isTree r₀ lvl par hlvl_r₀ hpar_r₀ hlvl_zero hlvl_par
  have hwalk_le : ∀ (u w : V) (p : G.Walk u w), lvl w ≤ lvl u + p.length := by
    intro u w p
    induction p with
    | nil => simp
    | @cons a b c hab _ ih =>
      rw [SimpleGraph.Walk.length_cons]
      have hdiff : lvl b ≤ lvl a + 1 := by
        rcases hab with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
        · have := hlvl_par a ha; omega
        · have := hlvl_par b hb; omega
      omega
  have hdist_up : ∀ n : ℕ, ∀ v : V, lvl v = n → G.dist r₀ v ≤ n := by
    intro n
    induction n with
    | zero => intro v hv; rw [hlvl_zero v hv, SimpleGraph.dist_self]
    | succ k ih =>
      intro v hv
      have hv_ne : v ≠ r₀ := fun h ↦ by rw [h, hlvl_r₀] at hv; omega
      have hpar_lvl : lvl (par v) = k := by have := hlvl_par v hv_ne; omega
      have hadj : G.Adj (par v) v := Or.inr ⟨hv_ne, rfl⟩
      have htri : G.dist r₀ v ≤ G.dist r₀ (par v) + G.dist (par v) v := hT.connected.dist_triangle
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at htri
      have := ih (par v) hpar_lvl
      omega
  intro v
  refine le_antisymm (hdist_up (lvl v) v rfl) ?_
  have h := hwalk_le r₀ v (hT.uniquePath r₀ v)
  rw [hlvl_r₀, zero_add, hT.uniquePath_length_eq_dist] at h
  exact h

private lemma leveledGraph_isAncestor_iter {V : Type*} (r₀ : V) (lvl : V → ℕ) (par : V → V)
    (hlvl_r₀ : lvl r₀ = 0) (hpar_r₀ : par r₀ = r₀) (hlvl_zero : ∀ v, lvl v = 0 → v = r₀)
    (hlvl_par : ∀ v, v ≠ r₀ → lvl (par v) + 1 = lvl v) (k : ℕ) (v : V) (hk : k ≤ lvl v) :
    (leveledGraph_isTree r₀ lvl par hlvl_r₀ hpar_r₀ hlvl_zero hlvl_par).IsAncestor
      r₀ (par^[k] v) v := by
  let G := leveledGraph r₀ lvl par hlvl_par
  have hT := leveledGraph_isTree r₀ lvl par hlvl_r₀ hpar_r₀ hlvl_zero hlvl_par
  have hdist_r := leveledGraph_dist_root r₀ lvl par hlvl_r₀ hpar_r₀ hlvl_zero hlvl_par
  have hstep : ∀ (u : V), u ≠ r₀ → hT.IsAncestor r₀ (par u) u := fun u hu ↦ by
    have hadj : G.Adj (par u) u := Or.inr ⟨hu, rfl⟩
    rw [hT.isAncestor_iff_dist_add_dist_eq, hdist_r (par u), hdist_r u,
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
    exact hlvl_par u hu
  induction k generalizing v with
  | zero => exact hT.isAncestor_refl r₀ v
  | succ k ih =>
    have hv_ne : v ≠ r₀ := fun h ↦ by rw [h, hlvl_r₀] at hk; omega
    have hpar_lvl : lvl (par v) + 1 = lvl v := hlvl_par v hv_ne
    rw [Function.iterate_succ_apply]
    exact hT.isAncestor_trans (ih (par v) (by omega)) (hstep v hv_ne)

private lemma leveledGraph_ancestor_eq_iter {V : Type*} (r₀ : V) (lvl : V → ℕ) (par : V → V)
    (hlvl_r₀ : lvl r₀ = 0) (hpar_r₀ : par r₀ = r₀) (hlvl_zero : ∀ v, lvl v = 0 → v = r₀)
    (hlvl_par : ∀ v, v ≠ r₀ → lvl (par v) + 1 = lvl v) {a v : V}
    (hav : (leveledGraph_isTree r₀ lvl par hlvl_r₀ hpar_r₀ hlvl_zero hlvl_par).IsAncestor r₀ a v) :
    a = par^[lvl v - lvl a] v := by
  let G := leveledGraph r₀ lvl par hlvl_par
  have hT := leveledGraph_isTree r₀ lvl par hlvl_r₀ hpar_r₀ hlvl_zero hlvl_par
  have hdist_r := leveledGraph_dist_root r₀ lvl par hlvl_r₀ hpar_r₀ hlvl_zero hlvl_par
  have hiter_anc := leveledGraph_isAncestor_iter r₀ lvl par hlvl_r₀ hpar_r₀ hlvl_zero hlvl_par
  have hiter_lvl := leveledGraph_iter_lvl r₀ lvl par hlvl_r₀ hlvl_par
  have hda : lvl a ≤ lvl v := by
    have := hT.isAncestor_iff_dist_add_dist_eq.mp hav
    rw [hdist_r a, hdist_r v] at this; omega
  set b := par^[lvl v - lvl a] v
  have hbv : hT.IsAncestor r₀ b v := hiter_anc (lvl v - lvl a) v (Nat.sub_le _ _)
  have hdb : lvl b = lvl a := by
    dsimp only [b]; rw [hiter_lvl (lvl v - lvl a) v (Nat.sub_le _ _)]; omega
  have ha_mem : a ∈ (hT.uniquePath r₀ v).support := hav
  have hb_mem : b ∈ (hT.uniquePath r₀ v).support := hbv
  have hpos : ∀ w : V, w ∈ (hT.uniquePath r₀ v).support →
      (hT.uniquePath r₀ v).support[G.dist r₀ w]? = some w := fun w hw ↦ by
    have hsplit := hT.uniquePath_append_of_mem_support hw
    have hlen : (hT.uniquePath r₀ w).length = G.dist r₀ w := hT.uniquePath_length_eq_dist r₀ w
    rw [← hsplit, SimpleGraph.Walk.support_append, ← hlen]
    have hsupp_len : (hT.uniquePath r₀ w).length < (hT.uniquePath r₀ w).support.length := by
      rw [SimpleGraph.Walk.length_support]; omega
    have hget := SimpleGraph.Walk.getVert_eq_support_getElem (hT.uniquePath r₀ w)
      (n := (hT.uniquePath r₀ w).length) le_rfl
    rw [List.getElem?_append_left hsupp_len, List.getElem?_eq_getElem hsupp_len, ← hget,
      SimpleGraph.Walk.getVert_length]
  have h1 := hpos a ha_mem
  have h2 := hpos b hb_mem
  rw [hdist_r a] at h1
  rw [hdist_r b, hdb] at h2
  exact Option.some.inj (h1.symm.trans h2)

end LeveledTree

/-! ### Geodesic Convexity and Separable Geodesic Hulls in Metric Trees -/

section RealTreeGeodesics

variable {T : Type*} [MetricSpace T]

/-- In any metric space, $(a \mid b)_z = 0$ if and only if
$\mathrm{dist}(a, z) + \mathrm{dist}(z, b) = \mathrm{dist}(a, b)$. -/
private lemma gromovProduct_eq_zero_iff (a z b : T) :
    gromovProduct z a b = 0 ↔ dist a z + dist z b = dist a b := by
  rw [gromovProduct_eq, dist_comm z a]
  constructor <;> intro h <;> linarith

/-- Subsegment property: if $x \in [p, q]$ and $z \in [p, x]$, then $z \in [p, q]$. -/
private lemma between_of_between_left {p q x z : T}
    (hx : dist p x + dist x q = dist p q) (hz : dist p z + dist z x = dist p x) :
    dist p z + dist z q = dist p q :=
  le_antisymm (by linarith [dist_triangle z x q]) (dist_triangle p z q)

variable [IsRealTree T]

/-- In a metric tree, a point $z$ on $[a, b]$ is uniquely determined by $\mathrm{dist}(a, z)$. -/
private lemma eq_of_between_of_dist_eq {a b z z' : T}
    (hz : dist a z + dist z b = dist a b) (hz' : dist a z' + dist z' b = dist a b)
    (hd : dist a z = dist a z') : z = z' := by
  have h4 := (IsRealTree.isGromovHyperbolicWith_zero (T := T)).dist_add_dist_le a b z z'
  have hle : dist z z' ≤ 0 := by
    rcases max_choice (dist a z + dist b z') (dist a z' + dist b z) with h | h
    · rw [h, dist_comm b z'] at h4; linarith
    · rw [h, dist_comm b z] at h4; linarith
  exact dist_le_zero.mp hle

/-- In a metric tree, every geodesic segment $[a, b]$ equals the set of betweenness points
$\{z \mid \mathrm{dist}(a, z) + \mathrm{dist}(z, b) = \mathrm{dist}(a, b)\}$. -/
private lemma geodesicSegment_image_eq_between {a b : T} {γ : ℝ → T}
    (hγ : TauCeti.IsGeodesicSegment γ a b) :
    γ '' Set.Icc (0 : ℝ) 1 = {z : T | dist a z + dist z b = dist a b} := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    change dist a (γ t) + dist (γ t) b = dist a b
    rw [hγ.dist_source_apply ht, hγ.dist_apply_target ht]
    ring
  · intro hz
    change dist a z + dist z b = dist a b at hz
    by_cases hab : dist a b = 0
    · have haz : dist a z = 0 := by
        linarith [dist_nonneg (x := a) (y := z), dist_nonneg (x := z) (y := b)]
      have : z = a := (dist_eq_zero.mp haz).symm
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hγ.source, this]⟩
    · have hab_pos : 0 < dist a b := lt_of_le_of_ne dist_nonneg (Ne.symm hab)
      let t : ℝ := dist a z / dist a b
      have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg dist_nonneg hab_pos.le,
        (div_le_one hab_pos).mpr (by linarith [dist_nonneg (x := z) (y := b)])⟩
      refine ⟨t, ht, eq_of_between_of_dist_eq ?_ hz ?_⟩
      · rw [hγ.dist_source_apply ht, hγ.dist_apply_target ht]; ring
      · rw [hγ.dist_source_apply ht]; exact div_mul_cancel₀ _ hab

/-- In a metric tree, $[p, r] \subseteq [p, q] \cup [q, r]$ for all $p, q, r \in T$. -/
private lemma between_subset_union (p q r z : T) (hz : dist p z + dist z r = dist p r) :
    dist p z + dist z q = dist p q ∨ dist q z + dist z r = dist q r := by
  have h0 : gromovProduct z p r = 0 := (gromovProduct_eq_zero_iff p z r).mpr hz
  have hmin := IsRealTree.min_le_gromovProduct z p q r
  rw [h0] at hmin
  rcases min_le_iff.mp hmin with h1 | h2
  · exact Or.inl
      ((gromovProduct_eq_zero_iff p z q).mp (le_antisymm h1 (gromovProduct_nonneg z p q)))
  · exact Or.inr
      ((gromovProduct_eq_zero_iff q z r).mp (le_antisymm h2 (gromovProduct_nonneg z q r)))

/-- Point at distance $r \in [0, \mathrm{dist}(o, x)]$ along the unique geodesic $[o, x]$. -/
private lemma exists_point_on_geodesic (o x : T) {r : ℝ} (hr0 : 0 ≤ r) (hrx : r ≤ dist o x) :
    ∃ y : T, dist o y = r ∧ dist o y + dist y x = dist o x := by
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment o x
  by_cases hox : dist o x = 0
  · refine ⟨o, ?_, by rw [dist_self, zero_add]⟩
    rw [dist_self]; linarith
  · have hox_pos : 0 < dist o x := lt_of_le_of_ne dist_nonneg (Ne.symm hox)
    let t : ℝ := r / dist o x
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hr0 hox_pos.le, (div_le_one hox_pos).mpr hrx⟩
    refine ⟨γ t, ?_, ?_⟩
    · rw [hγ.dist_source_apply ht]; exact div_mul_cancel₀ r hox
    · rw [hγ.dist_source_apply ht, hγ.dist_apply_target ht]; ring

/-- Gromov product of geodesic truncations at radius $r$: if $x' \in [o, x]$ and $y' \in [o, y]$
both lie at distance $r$ from $o$, then $(x' \mid y')_o = \min(r, (x \mid y)_o)$. -/
private lemma gromovProduct_geodesic_truncation {o x y x' y' : T} {r : ℝ}
    (hx' : dist o x' = r) (hx'b : dist o x' + dist x' x = dist o x)
    (hy' : dist o y' = r) (hy'b : dist o y' + dist y' y = dist o y) :
    gromovProduct o x' y' = min r (gromovProduct o x y) := by
  have hxx' : gromovProduct o x' x = r := by rw [gromovProduct_eq]; linarith
  have hyy' : gromovProduct o y y' = r := by rw [gromovProduct_eq, dist_comm y y']; linarith
  have hge : min r (gromovProduct o x y) ≤ gromovProduct o x' y' := by
    have h1 := IsRealTree.min_le_gromovProduct o x' x y'
    have h2 := IsRealTree.min_le_gromovProduct o x y y'
    rw [hxx'] at h1; rw [hyy'] at h2
    exact le_trans
      (le_min (min_le_left _ _) (le_trans (le_min (min_le_right _ _) (min_le_left _ _)) h2)) h1
  have hle_r : gromovProduct o x' y' ≤ r := by
    rw [← hx']; exact gromovProduct_le_dist_left o x' y'
  refine le_antisymm ?_ hge
  by_cases hcmp : r ≤ gromovProduct o x y
  · rwa [min_eq_left hcmp]
  · push Not at hcmp
    rw [min_eq_right hcmp.le]
    have h1 := IsRealTree.min_le_gromovProduct o x x' y
    have h2 := IsRealTree.min_le_gromovProduct o x' y' y
    rw [gromovProduct_comm o x x', hxx'] at h1
    rw [gromovProduct_comm o y' y, hyy'] at h2
    rcases min_le_iff.mp h1 with hr | hmid
    · linarith
    · rcases min_le_iff.mp h2 with hxy' | hr
      · exact hxy'.trans hmid
      · linarith

/-- **Separable geodesic hull of a countable image in a metric tree**: given any metric tree $T$
and a map $g : X \to T$ from a countable type $X$, the geodesic hull
$H = \{z \in T \mid \exists\, a, b \in X,\; \mathrm{dist}(g(a), z) + \mathrm{dist}(z, g(b))
= \mathrm{dist}(g(a), g(b))\}$ is a separable metric tree (`SeparableSpace H`, `IsRealTree H`)
containing `Set.range g` isometrically. -/
theorem IsRealTree.exists_separable_subtree_of_countable {X : Type*} [Countable X] (g : X → T) :
    ∃ (H : Set T) (_ : TopologicalSpace.SeparableSpace H) (_ : IsRealTree H) (g' : X → H),
      (∀ x, (g' x : T) = g x) ∧ ∀ x y : X, dist (g' x) (g' y) = dist (g x) (g y) := by
  let H : Set T := {z : T | ∃ a b : X, dist (g a) z + dist z (g b) = dist (g a) (g b)}
  have hmem_g : ∀ x : X, g x ∈ H := fun x ↦ ⟨x, x, by simp⟩
  have hH_convex : ∀ {x y z : T}, x ∈ H → y ∈ H → dist x z + dist z y = dist x y → z ∈ H := by
    rintro x y z ⟨a₁, b₁, hx⟩ ⟨a₂, b₂, hy⟩ hz
    rcases between_subset_union x (g a₁) y z hz with h1 | h2
    · refine ⟨a₁, b₁, ?_⟩
      rw [dist_comm x z, dist_comm z (g a₁), add_comm, dist_comm x (g a₁)] at h1
      exact between_of_between_left hx h1
    · rcases between_subset_union (g a₁) (g a₂) y z h2 with h3 | h4
      · exact ⟨a₁, a₂, h3⟩
      · exact ⟨a₂, b₂, between_of_between_left hy h4⟩
  have hH_geod : TauCeti.IsGeodesicSpace H := ⟨fun x y ↦ by
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x.1 y.1
    let γ' : ℝ → H := fun t ↦
      if ht : t ∈ Set.Icc (0 : ℝ) 1 then
        ⟨γ t, hH_convex x.2 y.2 (by rw [hγ.dist_source_apply ht, hγ.dist_apply_target ht]; ring)⟩
      else x
    refine ⟨γ', ?_, ?_, fun s hs t ht ↦ ?_⟩
    · apply Subtype.ext; simp [γ', hγ.source]
    · apply Subtype.ext; simp [γ', hγ.target]
    · simp only [γ', hs, ht, ↓reduceDIte, Subtype.dist_eq]
      exact hγ.dist_eq s hs t ht⟩
  have hH_tree : IsRealTree H :=
    { toIsGeodesicSpace := hH_geod
      isGromovHyperbolicWith_zero :=
        (IsRealTree.isGromovHyperbolicWith_zero (T := T)).subtype (· ∈ H) }
  have hH_sep_set : TopologicalSpace.IsSeparable H := by
    have hH_eq :
        H = ⋃ p : X × X, {z : T | dist (g p.1) z + dist z (g p.2) = dist (g p.1) (g p.2)} := by
      ext z; simp [H]
    rw [hH_eq]
    refine TopologicalSpace.isSeparable_iUnion.mpr fun ⟨a, b⟩ ↦ ?_
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (g a) (g b)
    rw [← geodesicSegment_image_eq_between hγ]
    let f : Set.Icc (0 : ℝ) 1 → T := fun t ↦ γ t.1
    have hf_cont : Continuous f :=
      hγ.continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2
    have hrange : Set.range f = γ '' Set.Icc (0 : ℝ) 1 := by
      ext z; simp [f]
    rw [← hrange]
    exact TopologicalSpace.isSeparable_range hf_cont
  have hH_sep : TopologicalSpace.SeparableSpace H := hH_sep_set.separableSpace
  exact ⟨H, hH_sep, hH_tree, fun x ↦ ⟨g x, hmem_g x⟩, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

end RealTreeGeodesics

/-! ### Discretization of Separable Metric Trees -/

section Discretization

universe u

/-- **Discretization of separable metric trees**: every nonempty separable metric tree $T$ is
$(1, 6)$-quasi-isometric (via a surjective $(1, 5/2)$-rough isometry) to a countable simplicial
tree `(V, G)`. -/
theorem IsRealTree.exists_roughIsometry_countable_tree {T : Type u} [MetricSpace T]
    [IsRealTree T] [TopologicalSpace.SeparableSpace T] [Nonempty T] :
    ∃ (V : Type u) (_ : Countable V) (G : SimpleGraph V) (hG : G.IsTree) (f : T → V),
      @IsQuasiIsometry T V _ hG.connected.metricSpace.toPseudoMetricSpace 1 6 f := by
  classical
  let o : T := Classical.arbitrary T
  let Ann : ℕ → Set T := fun k ↦ {x : T | (k : ℝ) ≤ dist o x ∧ dist o x < (k : ℝ) + 1}
  let rel : (k : ℕ) → Ann k → Ann k → Prop := fun k x y ↦
    if k = 0 then True else (k : ℝ) - 1 / 4 ≤ gromovProduct o x.1 y.1
  let st : (k : ℕ) → Setoid (Ann k) := fun k ↦
    { r := rel k
      iseqv :=
        ⟨fun x ↦ by
            dsimp only [rel]
            by_cases hk : k = 0
            · simp [hk]
            · simp only [hk, ↓reduceIte, gromovProduct_self]; linarith [x.2.1],
         fun {x y} h ↦ by
            dsimp only [rel] at h ⊢
            by_cases hk : k = 0
            · simp [hk]
            · simp only [hk, ↓reduceIte] at h ⊢; rwa [gromovProduct_comm],
         fun {x y z} hxy hyz ↦ by
            dsimp only [rel] at hxy hyz ⊢
            by_cases hk : k = 0
            · simp [hk]
            · simp only [hk, ↓reduceIte] at hxy hyz ⊢
              exact (le_min hxy hyz).trans (IsRealTree.min_le_gromovProduct o x.1 y.1 z.1)⟩ }
  let V : Type u := Σ k : ℕ, Quotient (st k)
  -- Step 1: Countability of `V` via a countable dense subset `D ⊆ T`.
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense T
  have _ : Countable D := hD_count.to_subtype
  have hV_count : Countable V := by
    have hq_count : ∀ k : ℕ, Countable (Quotient (st k)) := fun k ↦ by
      by_cases hk0 : k = 0
      · subst hk0
        have _ : Subsingleton (Quotient (st 0)) := ⟨fun a b ↦
          Quotient.inductionOn₂ a b fun x y ↦ Quotient.sound (by simp [st, rel])⟩
        infer_instance
      · have hchoose : ∀ c : Quotient (st k), ∃ d : D, dist (Quotient.out c).1 d.1 < 1 / 4 := by
          intro c
          obtain ⟨d, hdb, hdD⟩ :=
            Metric.dense_iff.mp hD_dense (Quotient.out c).1 (1 / 4) (by norm_num)
          exact ⟨⟨d, hdD⟩, by rwa [Metric.mem_ball, dist_comm] at hdb⟩
        choose ι hι using hchoose
        refine Function.Injective.countable (f := ι) fun c₁ c₂ hEq ↦ ?_
        have h1 := hι c₁; have h2 := hι c₂; rw [hEq] at h1
        have hdist : dist (Quotient.out c₁).1 (Quotient.out c₂).1 < 1 / 2 := by
          have htri := dist_triangle (Quotient.out c₁).1 (ι c₂).1 (Quotient.out c₂).1
          rw [dist_comm (ι c₂).1 (Quotient.out c₂).1] at htri
          linarith
        have hgp : (k : ℝ) - 1 / 4 ≤ gromovProduct o (Quotient.out c₁).1 (Quotient.out c₂).1 := by
          rw [gromovProduct_eq]
          linarith [(Quotient.out c₁).2.1, (Quotient.out c₂).2.1]
        have hrel : (st k).r (Quotient.out c₁) (Quotient.out c₂) := by
          change rel k _ _; simp only [rel, hk0, ↓reduceIte]; exact hgp
        rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
        exact Quotient.sound hrel
    infer_instance
  -- Step 2: Geodesic truncation `trunc j x` at integer distance `j ≤ dist o x`.
  have htrunc_ex : ∀ (j : ℕ) (x : T), (j : ℝ) ≤ dist o x →
      ∃ y : T, dist o y = (j : ℝ) ∧ dist o y + dist y x = dist o x :=
    fun j x hj ↦ exists_point_on_geodesic o x (Nat.cast_nonneg j) hj
  let trunc (j : ℕ) (x : T) (hx : (j : ℝ) ≤ dist o x) : Ann j :=
    ⟨Classical.choose (htrunc_ex j x hx), by
      have hs := Classical.choose_spec (htrunc_ex j x hx)
      exact ⟨hs.1.ge, by linarith⟩⟩
  have htrunc_dist : ∀ (j : ℕ) (x : T) (hx : (j : ℝ) ≤ dist o x),
      dist o (trunc j x hx).1 = (j : ℝ) :=
    fun j x hx ↦ (Classical.choose_spec (htrunc_ex j x hx)).1
  have htrunc_bet : ∀ (j : ℕ) (x : T) (hx : (j : ℝ) ≤ dist o x),
      dist o (trunc j x hx).1 + dist (trunc j x hx).1 x = dist o x :=
    fun j x hx ↦ (Classical.choose_spec (htrunc_ex j x hx)).2
  -- Step 3: Canonical projection `Φ : T → V`, root `r₀`, level `lvl`, and parent map `par`.
  let Φ : T → V := fun x ↦
    ⟨⌊dist o x⌋₊, Quotient.mk (st ⌊dist o x⌋₊)
      ⟨x, Nat.floor_le dist_nonneg, Nat.lt_floor_add_one (dist o x)⟩⟩
  let r₀ : V := ⟨0, Quotient.mk (st 0) ⟨o, by simp [Ann]⟩⟩
  have hr₀_eq : r₀.1 = 0 := rfl
  have hzero_sub : ∀ v : V, v.1 = 0 → v = r₀ := by
    rintro ⟨k, c⟩ hk; dsimp only at hk; subst hk
    refine Sigma.ext rfl (heq_of_eq ?_)
    refine Quotient.inductionOn c fun x ↦ ?_
    exact Quotient.sound (by simp [st, rel])
  let par : V → V := fun v ↦
    match v with
    | ⟨0, _⟩ => r₀
    | ⟨k + 1, c⟩ =>
      ⟨k, Quotient.mk (st k) (trunc k (Quotient.out c).1 (by
        have := (Quotient.out c).2.1; push_cast at this; linarith))⟩
  have hpar_r₀ : par r₀ = r₀ := rfl
  have hlvl_par : ∀ v : V, v ≠ r₀ → (par v).1 + 1 = v.1 := by
    rintro ⟨k, c⟩ hv
    cases k with
    | zero => exact absurd (hzero_sub ⟨0, c⟩ rfl) hv
    | succ k => rfl
  -- Compatibility: for ANY `x ∈ Ann (k + 1)`, `par ⟨k + 1, ⟦x⟧⟩ = ⟨k, ⟦trunc k x⟧⟩`!
  have hpar_mk : ∀ (k : ℕ) (x : Ann (k + 1)),
      par ⟨k + 1, Quotient.mk (st (k + 1)) x⟩ =
        ⟨k, Quotient.mk (st k) (trunc k x.1 (by have := x.2.1; push_cast at this; linarith))⟩ := by
    intro k x
    dsimp only [par]
    refine Sigma.ext rfl (heq_of_eq (Quotient.sound ?_))
    cases k with
    | zero => simp [st, rel]
    | succ m =>
      change rel (m + 1) _ _
      simp only [rel, Nat.succ_ne_zero, ↓reduceIte]
      set c := Quotient.mk (st (m + 2)) x
      have hout : (st (m + 2)).r (Quotient.out c) x := Quotient.exact (Quotient.out_eq c)
      have hout_gp : (m + 2 : ℝ) - 1 / 4 ≤ gromovProduct o (Quotient.out c).1 x.1 := by
        change rel (m + 2) _ _ at hout
        simpa only [rel, Nat.succ_ne_zero, ↓reduceIte, Nat.cast_add, Nat.cast_ofNat] using hout
      have hc_le : ((m + 1 : ℕ) : ℝ) ≤ dist o (Quotient.out c).1 := by
        have := (Quotient.out c).2.1; push_cast at this ⊢; linarith
      have hx_le : ((m + 1 : ℕ) : ℝ) ≤ dist o x.1 := by
        have := x.2.1; push_cast at this ⊢; linarith
      have hgp := gromovProduct_geodesic_truncation
        (htrunc_dist (m + 1) (Quotient.out c).1 hc_le)
        (htrunc_bet (m + 1) (Quotient.out c).1 hc_le)
        (htrunc_dist (m + 1) x.1 hx_le) (htrunc_bet (m + 1) x.1 hx_le)
      rw [hgp]
      exact le_min (by push_cast; linarith) (by push_cast at hout_gp ⊢; linarith)
  -- Helper: `⟨n, ⟦trunc n x⟧⟩` depends only on `n` and `x` via `trunc`.
  have hmk_trunc_congr : ∀ (x : T) {n₁ n₂ : ℕ} (hn : n₁ = n₂)
      (h₁ : (n₁ : ℝ) ≤ dist o x) (h₂ : (n₂ : ℝ) ≤ dist o x),
      (⟨n₁, Quotient.mk (st n₁) (trunc n₁ x h₁)⟩ : V) =
        ⟨n₂, Quotient.mk (st n₂) (trunc n₂ x h₂)⟩ := by
    intro x n₁ n₂ hn h₁ h₂
    subst hn
    rfl
  -- Iterated parent on `Φ x` matches `trunc`!
  have hpar_iter_Φ : ∀ (x : T) (j : ℕ) (hj : j ≤ ⌊dist o x⌋₊),
      par^[⌊dist o x⌋₊ - j] (Φ x) =
        ⟨j, Quotient.mk (st j)
          (trunc j x ((Nat.cast_le.mpr hj).trans (Nat.floor_le dist_nonneg)))⟩ := by
    intro x
    have hstep_rec : ∀ (d : ℕ) (j : ℕ) (hj : j + d ≤ ⌊dist o x⌋₊),
        par^[d] ⟨j + d, Quotient.mk (st (j + d))
          (trunc (j + d) x ((Nat.cast_le.mpr hj).trans (Nat.floor_le dist_nonneg)))⟩ =
          ⟨j, Quotient.mk (st j)
            (trunc j x ((Nat.cast_le.mpr (by omega)).trans (Nat.floor_le dist_nonneg)))⟩ := by
      intro d
      induction d with
      | zero => intro j _; simp
      | succ d ih =>
        intro j hj
        rw [Function.iterate_succ_apply]
        have hcast_eq : (⟨j + (d + 1), Quotient.mk (st (j + (d + 1)))
            (trunc (j + (d + 1)) x ((Nat.cast_le.mpr hj).trans (Nat.floor_le dist_nonneg)))⟩ : V) =
            ⟨j + d + 1, Quotient.mk (st (j + d + 1))
              (trunc (j + d + 1) x
                ((Nat.cast_le.mpr (by omega)).trans (Nat.floor_le dist_nonneg)))⟩ :=
          hmk_trunc_congr x (by omega)
            ((Nat.cast_le.mpr hj).trans (Nat.floor_le dist_nonneg))
            ((Nat.cast_le.mpr (by omega)).trans (Nat.floor_le dist_nonneg))
        rw [hcast_eq, hpar_mk]
        have hjd1 : ((j + d + 1 : ℕ) : ℝ) ≤ dist o x :=
          (Nat.cast_le.mpr (by omega : j + d + 1 ≤ ⌊dist o x⌋₊)).trans (Nat.floor_le dist_nonneg)
        have hjd_le : ((j + d : ℕ) : ℝ) ≤ dist o (trunc (j + d + 1) x hjd1).1 := by
          rw [htrunc_dist (j + d + 1) x hjd1]; exact_mod_cast Nat.le_succ (j + d)
        have hjd_x : ((j + d : ℕ) : ℝ) ≤ dist o x :=
          (Nat.cast_le.mpr (by omega : j + d ≤ ⌊dist o x⌋₊)).trans (Nat.floor_le dist_nonneg)
        have htr_eq :
            trunc (j + d) (trunc (j + d + 1) x hjd1).1 hjd_le = trunc (j + d) x hjd_x := by
          apply Subtype.ext
          have hbig_bet := htrunc_bet (j + d + 1) x hjd1
          have hsmall_bet := htrunc_bet (j + d) (trunc (j + d + 1) x hjd1).1 hjd_le
          have hmid_bet : dist o (trunc (j + d) (trunc (j + d + 1) x hjd1).1 hjd_le).1 +
              dist (trunc (j + d) (trunc (j + d + 1) x hjd1).1 hjd_le).1 x = dist o x :=
            between_of_between_left hbig_bet hsmall_bet
          exact eq_of_between_of_dist_eq hmid_bet (htrunc_bet (j + d) x hjd_x)
            (by rw [htrunc_dist (j + d) _ hjd_le, htrunc_dist (j + d) x hjd_x])
        rw [htr_eq]
        exact ih j (by omega)
    intro j hj
    have hΦ_eq : Φ x = ⟨⌊dist o x⌋₊, Quotient.mk (st ⌊dist o x⌋₊)
        (trunc ⌊dist o x⌋₊ x (Nat.floor_le dist_nonneg))⟩ := by
      dsimp only [Φ]
      refine Sigma.ext rfl (heq_of_eq (Quotient.sound ?_))
      change rel ⌊dist o x⌋₊ _ _
      by_cases hfl0 : ⌊dist o x⌋₊ = 0
      · simp [rel, hfl0]
      · simp only [rel, hfl0, ↓reduceIte]
        have hbt := htrunc_bet ⌊dist o x⌋₊ x (Nat.floor_le dist_nonneg)
        have hdt := htrunc_dist ⌊dist o x⌋₊ x (Nat.floor_le dist_nonneg)
        have hgp : gromovProduct o x (trunc ⌊dist o x⌋₊ x (Nat.floor_le dist_nonneg)).1 =
            (⌊dist o x⌋₊ : ℝ) := by
          rw [gromovProduct_eq, dist_comm x]; linarith
        rw [hgp]; linarith
    rw [hΦ_eq, hmk_trunc_congr x (Nat.add_sub_of_le hj).symm (Nat.floor_le dist_nonneg)
      ((Nat.cast_le.mpr (by omega : j + (⌊dist o x⌋₊ - j) ≤ ⌊dist o x⌋₊)).trans
        (Nat.floor_le dist_nonneg))]
    exact hstep_rec (⌊dist o x⌋₊ - j) j (by omega)
  -- Step 4: Construct the tree `G` and verify `IsQuasiIsometry 1 6 Φ`.
  let G : SimpleGraph V := leveledGraph r₀ (fun v ↦ v.1) par hlvl_par
  have hG : G.IsTree := leveledGraph_isTree r₀ (fun v ↦ v.1) par hr₀_eq hpar_r₀ hzero_sub hlvl_par
  have hdist_r : ∀ v : V, G.dist r₀ v = v.1 :=
    leveledGraph_dist_root r₀ (fun v ↦ v.1) par hr₀_eq hpar_r₀ hzero_sub hlvl_par
  have hanc_eq : ∀ {a v : V}, hG.IsAncestor r₀ a v → a = par^[v.1 - a.1] v :=
    fun hav ↦ leveledGraph_ancestor_eq_iter r₀ (fun v ↦ v.1) par hr₀_eq hpar_r₀ hzero_sub hlvl_par
      hav
  have hiter_anc : ∀ (k : ℕ) (v : V), k ≤ v.1 → hG.IsAncestor r₀ (par^[k] v) v :=
    fun k v hk ↦ leveledGraph_isAncestor_iter r₀ (fun v ↦ v.1) par hr₀_eq hpar_r₀ hzero_sub hlvl_par
      k v hk
  refine ⟨V, hV_count, G, hG, Φ, ⟨le_rfl, by norm_num, fun x y ↦ ?_⟩, fun v ↦ ?_⟩
  · -- Prove `dist x y - 6 ≤ G.dist (Φ x) (Φ y) ≤ dist x y + 6`.
    let _ : MetricSpace V := hG.connected.metricSpace
    change 1⁻¹ * dist x y - 6 ≤ (G.dist (Φ x) (Φ y) : ℝ) ∧
      (G.dist (Φ x) (Φ y) : ℝ) ≤ 1 * dist x y + 6
    rw [inv_one, one_mul]
    let kx : ℕ := ⌊dist o x⌋₊
    let ky : ℕ := ⌊dist o y⌋₊
    -- Choose the deepest common ancestor `z` of `Φ x` and `Φ y` in `(G, r₀)`.
    let I : Finset V := hG.ancestorFinset r₀ (Φ x) ∩ hG.ancestorFinset r₀ (Φ y)
    have hI_ne : I.Nonempty := ⟨r₀, Finset.mem_inter.mpr
      ⟨hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_root r₀ (Φ x)),
       hG.mem_ancestorFinset_iff.mpr (hG.isAncestor_root r₀ (Φ y))⟩⟩
    obtain ⟨z, hzI, hz_max⟩ := I.exists_max_image (fun v ↦ v.1) hI_ne
    have hzx : hG.IsAncestor r₀ z (Φ x) := hG.mem_ancestorFinset_iff.mp (Finset.mem_inter.mp hzI).1
    have hzy : hG.IsAncestor r₀ z (Φ y) := hG.mem_ancestorFinset_iff.mp (Finset.mem_inter.mp hzI).2
    let J : ℕ := z.1
    have hJ_le_x : J ≤ kx := by
      have := hG.isAncestor_iff_dist_add_dist_eq.mp hzx
      rw [hdist_r z, hdist_r (Φ x)] at this; change J + G.dist z (Φ x) = kx at this; omega
    have hJ_le_y : J ≤ ky := by
      have := hG.isAncestor_iff_dist_add_dist_eq.mp hzy
      rw [hdist_r z, hdist_r (Φ y)] at this; change J + G.dist z (Φ y) = ky at this; omega
    -- Compute `G.dist (Φ x) (Φ y) = kx + ky - 2 * J`.
    have hG_dist : G.dist (Φ x) (Φ y) = kx + ky - 2 * J := by
      have hdx := hG.isAncestor_iff_dist_add_dist_eq.mp hzx
      have hdy := hG.isAncestor_iff_dist_add_dist_eq.mp hzy
      rw [hdist_r z, hdist_r (Φ x)] at hdx
      rw [hdist_r z, hdist_r (Φ y)] at hdy
      have hsupp_cons : ∀ {u w : V} (p : G.Walk u w), p.support = u :: p.support.tail := by
        intro u w p; cases p <;> rfl
      have hz_on : z ∈ (hG.uniquePath (Φ x) (Φ y)).support := by
        have hnodup : ((hG.uniquePath z (Φ x)).reverse.append (hG.uniquePath z (Φ y))).IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append,
            SimpleGraph.Walk.support_reverse]
          refine List.nodup_append.mpr
            ⟨List.nodup_reverse.mpr (hG.uniquePath_isPath z (Φ x)).support_nodup,
             (hG.uniquePath_isPath z (Φ y)).support_nodup.tail, fun a ha₁ b hb₂ hab ↦ ?_⟩
          subst hab
          rw [List.mem_reverse] at ha₁
          have ha_ne_z : a ≠ z := by
            have hnd := (hG.uniquePath_isPath z (Φ y)).support_nodup
            rw [hsupp_cons (hG.uniquePath z (Φ y)), List.nodup_cons] at hnd
            rintro rfl; exact hnd.1 hb₂
          have ha_anc_x : hG.IsAncestor r₀ a (Φ x) := by
            have hsp := hG.uniquePath_append_of_mem_support hzx
            rw [hG.isAncestor_def, ← hsp, SimpleGraph.Walk.support_append]
            exact List.mem_append_right _ (by
              rw [hsupp_cons (hG.uniquePath z (Φ x)), List.mem_cons] at ha₁
              exact ha₁.resolve_left ha_ne_z)
          have ha_anc_y : hG.IsAncestor r₀ a (Φ y) := by
            have hsp := hG.uniquePath_append_of_mem_support hzy
            rw [hG.isAncestor_def, ← hsp, SimpleGraph.Walk.support_append]
            exact List.mem_append_right _ hb₂
          have ha_in_I : a ∈ I := Finset.mem_inter.mpr
            ⟨hG.mem_ancestorFinset_iff.mpr ha_anc_x, hG.mem_ancestorFinset_iff.mpr ha_anc_y⟩
          have ha_le : a.1 ≤ z.1 := hz_max a ha_in_I
          have hza_x : G.dist r₀ z + G.dist z a = G.dist r₀ a := by
            have h1 := hG.dist_add_dist_eq_of_mem_uniquePath_support ha₁
            have h2 := hG.isAncestor_iff_dist_add_dist_eq.mp ha_anc_x
            have h3 := hG.isAncestor_iff_dist_add_dist_eq.mp hzx
            omega
          rw [hdist_r z, hdist_r a] at hza_x
          have : G.dist z a = 0 := by omega
          exact ha_ne_z (hG.connected.dist_eq_zero_iff.mp this).symm
        have heq := hG.uniquePath_eq_of_isPath hnodup
        rw [← heq, SimpleGraph.Walk.support_append]
        exact List.mem_append_left _ (by
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
          exact SimpleGraph.Walk.start_mem_support _)
      have hge := hG.dist_add_dist_eq_of_mem_uniquePath_support hz_on
      rw [SimpleGraph.dist_comm (u := Φ x) (v := z)] at hge
      change J + G.dist z (Φ x) = kx at hdx
      change J + G.dist z (Φ y) = ky at hdy
      omega
    -- Compare `J` with `g := gromovProduct o x y`: prove `g - 1 < J ≤ g + 1/4`.
    let g : ℝ := gromovProduct o x y
    have hg_nn : 0 ≤ g := gromovProduct_nonneg o x y
    have hg_le_x : g ≤ dist o x := gromovProduct_le_dist_left o x y
    have hg_le_y : g ≤ dist o y := gromovProduct_le_dist_right o x y
    have hdist_xy : dist x y = dist o x + dist o y - 2 * g := by
      dsimp only [g]; rw [gromovProduct_eq]; ring
    have hkx_lo : (kx : ℝ) ≤ dist o x := Nat.floor_le dist_nonneg
    have hkx_hi : dist o x < (kx : ℝ) + 1 := Nat.lt_floor_add_one (dist o x)
    have hky_lo : (ky : ℝ) ≤ dist o y := Nat.floor_le dist_nonneg
    have hky_hi : dist o y < (ky : ℝ) + 1 := Nat.lt_floor_add_one (dist o y)
    -- Upper bound `J ≤ g + 1/4`.
    have hJ_hi : (J : ℝ) ≤ g + 1 / 4 := by
      by_cases hJ0 : J = 0
      · rw [hJ0, Nat.cast_zero]; linarith
      · have hzx_eq := hanc_eq hzx
        have hzy_eq := hanc_eq hzy
        have hJ_rx : (J : ℝ) ≤ dist o x := (Nat.cast_le.mpr hJ_le_x).trans hkx_lo
        have hJ_ry : (J : ℝ) ≤ dist o y := (Nat.cast_le.mpr hJ_le_y).trans hky_lo
        have heq_xy : par^[kx - J] (Φ x) = par^[ky - J] (Φ y) := hzx_eq.symm.trans hzy_eq
        rw [hpar_iter_Φ x J hJ_le_x, hpar_iter_Φ y J hJ_le_y] at heq_xy
        have hq_eq : Quotient.mk (st J) (trunc J x hJ_rx) =
            Quotient.mk (st J) (trunc J y hJ_ry) :=
          eq_of_heq (Sigma.mk.inj_iff.mp heq_xy).2
        have hrel := Quotient.exact hq_eq
        have hgp_le : (J : ℝ) - 1 / 4 ≤
            gromovProduct o (trunc J x hJ_rx).1 (trunc J y hJ_ry).1 := by
          change rel J _ _ at hrel
          simpa only [rel, hJ0, ↓reduceIte] using hrel
        rw [gromovProduct_geodesic_truncation
          (htrunc_dist J x hJ_rx) (htrunc_bet J x hJ_rx)
          (htrunc_dist J y hJ_ry) (htrunc_bet J y hJ_ry)] at hgp_le
        linarith [min_le_right (J : ℝ) g]
    -- Lower bound `g - 1 < J`.
    have hJ_lo : g - 1 < (J : ℝ) := by
      let j₀ : ℕ := ⌊g⌋₊
      have hj₀_le_g : (j₀ : ℝ) ≤ g := Nat.floor_le hg_nn
      have hg_lt_j₀ : g < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one g
      have hj₀_le_x : j₀ ≤ kx := Nat.floor_mono hg_le_x
      have hj₀_le_y : j₀ ≤ ky := Nat.floor_mono hg_le_y
      have hj₀_rx : (j₀ : ℝ) ≤ dist o x := (Nat.cast_le.mpr hj₀_le_x).trans hkx_lo
      have hj₀_ry : (j₀ : ℝ) ≤ dist o y := (Nat.cast_le.mpr hj₀_le_y).trans hky_lo
      have hcomm : par^[kx - j₀] (Φ x) = par^[ky - j₀] (Φ y) := by
        rw [hpar_iter_Φ x j₀ hj₀_le_x, hpar_iter_Φ y j₀ hj₀_le_y]
        refine Sigma.ext rfl (heq_of_eq (Quotient.sound ?_))
        change rel j₀ _ _
        by_cases hj₀0 : j₀ = 0
        · simp [rel, hj₀0]
        · simp only [rel, hj₀0, ↓reduceIte]
          rw [gromovProduct_geodesic_truncation
            (htrunc_dist j₀ x hj₀_rx) (htrunc_bet j₀ x hj₀_rx)
            (htrunc_dist j₀ y hj₀_ry) (htrunc_bet j₀ y hj₀_ry)]
          exact le_min (by linarith) (by linarith)
      let w := par^[kx - j₀] (Φ x)
      have hwx : hG.IsAncestor r₀ w (Φ x) := hiter_anc (kx - j₀) (Φ x) (Nat.sub_le _ _)
      have hwy : hG.IsAncestor r₀ w (Φ y) := by
        dsimp only [w]; rw [hcomm]; exact hiter_anc (ky - j₀) (Φ y) (Nat.sub_le _ _)
      have hw_lvl : w.1 = j₀ := by
        dsimp only [w]; rw [hpar_iter_Φ x j₀ hj₀_le_x]
      have hw_le_J : j₀ ≤ J := by
        rw [← hw_lvl]
        exact hz_max w (Finset.mem_inter.mpr
          ⟨hG.mem_ancestorFinset_iff.mpr hwx, hG.mem_ancestorFinset_iff.mpr hwy⟩)
      have : (j₀ : ℝ) ≤ (J : ℝ) := Nat.cast_le.mpr hw_le_J
      linarith
    have hG_cast : (G.dist (Φ x) (Φ y) : ℝ) = (kx : ℝ) + (ky : ℝ) - 2 * (J : ℝ) := by
      have : 2 * J ≤ kx + ky := by omega
      rw [hG_dist, Nat.cast_sub this, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hG_cast, hdist_xy]
    exact ⟨by linarith, by linarith⟩
  · -- Surjectivity of `Φ` gives `0`-quasi-density (`≤ 6`).
    let _ : MetricSpace V := hG.connected.metricSpace
    rcases v with ⟨k, c⟩
    let rep := Quotient.out c
    have hfl : ⌊dist o rep.1⌋₊ = k := (Nat.floor_eq_iff dist_nonneg).mpr rep.2
    refine ⟨rep.1, ?_⟩
    have hΦ_rep : Φ rep.1 = ⟨k, c⟩ := by
      have hsub : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (a : Ann n₁) (b : Ann n₂),
          a.1 = b.1 → (⟨n₁, Quotient.mk (st n₁) a⟩ : V) = ⟨n₂, Quotient.mk (st n₂) b⟩ := by
        rintro n₁ n₂ rfl a b hab
        have : a = b := Subtype.ext hab
        rw [this]
      rw [← Quotient.out_eq c]
      exact hsub hfl ⟨rep.1, Nat.floor_le dist_nonneg, Nat.lt_floor_add_one (dist o rep.1)⟩ rep rfl
    rw [hΦ_rep, dist_self]
    norm_num

end Discretization

/-! ### $\ell^1$ Embeddings and $\ell^q$ Compression for Countable Tree-Product Spaces -/

section TreeProductCorollaries

universe u

/-- Every nonempty countable pseudometric space admitting a rank-$m$ metric-tree-product embedding
quasi-isometrically embeds into a finite $\ell^\infty$ product of countable simplicial trees. -/
theorem AdmitsTreeProductEmbedding.exists_qi_pi_simplicialTree {m : ℕ} {X : Type u}
    [PseudoMetricSpace X] [Countable X] [Nonempty X] (h : AdmitsTreeProductEmbedding.{u} m X) :
    ∃ (V : Fin m → Type u) (_ : ∀ j, Countable (V j))
      (G : ∀ j, SimpleGraph (V j)) (hG : ∀ j, (G j).IsTree)
      (L C : ℝ) (ψ : X → ∀ j : Fin m, V j),
      @IsQuasiIsometricEmbedding X (∀ j : Fin m, V j) _
        (@pseudoMetricSpacePi (Fin m) V _ fun j ↦ (hG j).connected.metricSpace.toPseudoMetricSpace)
        L C ψ := by
  classical
  obtain ⟨L, C, T, instT, _, htree, f, hf⟩ := h
  let _ := instT
  have hsub : ∀ j : Fin m, ∃ (H : Set (T j)) (_ : TopologicalSpace.SeparableSpace H)
      (_ : @IsRealTree H (Subtype.metricSpace)) (g' : X → H),
      (∀ x, (g' x : T j) = f x j) ∧ ∀ x y : X, dist (g' x) (g' y) = dist (f x j) (f y j) :=
    fun j ↦ @IsRealTree.exists_separable_subtree_of_countable (T j) (instT j) (htree j) X _
      (fun x ↦ f x j)
  choose H hH_sep hH_tree g' hg'_coe hg'_dist using hsub
  have hH_ne : ∀ j : Fin m, Nonempty (H j) := fun j ↦ ⟨g' j (Classical.arbitrary X)⟩
  have hdisc : ∀ j : Fin m, ∃ (V : Type u) (_ : Countable V) (G : SimpleGraph V) (hG : G.IsTree)
      (φ : H j → V),
      @IsQuasiIsometry (H j) V _ hG.connected.metricSpace.toPseudoMetricSpace 1 6 φ :=
    fun j ↦
      @IsRealTree.exists_roughIsometry_countable_tree (H j) _ (hH_tree j) (hH_sep j) (hH_ne j)
  choose V hV_count G hG φ hφ using hdisc
  let _ : ∀ j : Fin m, MetricSpace (V j) := fun j ↦ (hG j).connected.metricSpace
  let ψ : X → ∀ j : Fin m, V j := fun x j ↦ φ j (g' j x)
  refine ⟨V, hV_count, G, hG, L, C + 6, ψ, hf.one_le, by linarith [hf.nonneg], fun x y ↦ ?_⟩
  have hpi_diff : ∀ j : Fin m,
      dist (f x j) (f y j) - 6 ≤ dist (ψ x j) (ψ y j) ∧
      dist (ψ x j) (ψ y j) ≤ dist (f x j) (f y j) + 6 := fun j ↦ by
    have h1 := (hφ j).isQuasiIsometricEmbedding.le_dist (g' j x) (g' j y)
    have h2 := (hφ j).isQuasiIsometricEmbedding.dist_le (g' j x) (g' j y)
    rw [inv_one, one_mul, hg'_dist j x y] at h1
    rw [one_mul, hg'_dist j x y] at h2
    exact ⟨h1, h2⟩
  have hpi_lo : dist (f x) (f y) - 6 ≤ dist (ψ x) (ψ y) := by
    have hle : dist (f x) (f y) ≤ dist (ψ x) (ψ y) + 6 :=
      (dist_pi_le_iff (by positivity)).mpr fun j ↦ by
        linarith [(hpi_diff j).1, dist_le_pi_dist (ψ x) (ψ y) j]
    linarith
  have hpi_hi : dist (ψ x) (ψ y) ≤ dist (f x) (f y) + 6 :=
    (dist_pi_le_iff (by positivity)).mpr fun j ↦ by
      linarith [(hpi_diff j).2, dist_le_pi_dist (f x) (f y) j]
  exact ⟨by linarith [hf.le_dist x y], by linarith [hf.dist_le x y]⟩

/-- Every countable pseudometric space admitting a finite metric-tree-product embedding admits an
$\ell^1$ quasi-isometric embedding (`Metric.AdmitsLpEmbedding 1 X`). -/
theorem AdmitsTreeProductEmbedding.admitsLpEmbedding_one {m : ℕ} {X : Type u}
    [PseudoMetricSpace X] [Countable X] (h : AdmitsTreeProductEmbedding.{u} m X) :
    AdmitsLpEmbedding 1 X := by
  by_cases hne : Nonempty X
  · obtain ⟨V, hV_count, G, hG, L, C, ψ, hψ⟩ := h.exists_qi_pi_simplicialTree
    let _ : ∀ j : Fin m, MetricSpace (V j) := fun j ↦ (hG j).connected.metricSpace
    have hpi : AdmitsLpEmbedding 1 (∀ j : Fin m, V j) :=
      AdmitsLpEmbedding.pi fun j ↦ (hG j).admitsLpEmbedding_one
    exact hψ.admitsLpEmbedding hpi
  · refine ⟨1, 0, fun x ↦ absurd ⟨x⟩ hne, le_rfl, le_rfl, fun x ↦ absurd ⟨x⟩ hne⟩

/-- Every countable pseudometric space admitting a finite metric-tree-product embedding admits
concave $\ell^q$ compression for every real $q \ge 1$ and every concave $f : \mathbb{N} \to
\mathbb{N}$ satisfying Hume's condition $(C_q)$. -/
theorem AdmitsTreeProductEmbedding.hasConcaveLpCompression {m : ℕ} {X : Type u}
    [PseudoMetricSpace X] [Countable X] (h : AdmitsTreeProductEmbedding.{u} m X)
    {q : ℝ} (hq : 1 ≤ q) {f : ℕ → ℕ} (hf : IsConcaveNat f) (hCp : SatisfiesCpCondition q f) :
    let _ : Fact (1 ≤ ENNReal.ofReal q) :=
      ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq⟩
    HasConcaveLpCompression (ENNReal.ofReal q) f X := by
  let _ : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq⟩
  by_cases hne : Nonempty X
  · obtain ⟨V, hV_count, G, hG, L, C, ψ, hψ⟩ := h.exists_qi_pi_simplicialTree
    let _ : ∀ j : Fin m, MetricSpace (V j) := fun j ↦ (hG j).connected.metricSpace
    have hpi : HasConcaveLpCompression (ENNReal.ofReal q) f (∀ j : Fin m, V j) :=
      HasConcaveLpCompression.pi fun j ↦ (hG j).hasConcaveLpCompression hq hf hCp
    exact hψ.hasConcaveLpCompression hf hpi
  · exact ⟨fun x ↦ absurd ⟨x⟩ hne, 1, 0, zero_lt_one, le_rfl, fun x ↦ absurd ⟨x⟩ hne⟩

/-- Every countable pseudometric space admitting a finite metric-tree-product embedding has
$\ell^q$ compression exponent $1$ for every real $q \ge 1$. -/
theorem AdmitsTreeProductEmbedding.lpCompressionExponent_eq_one {m : ℕ} {X : Type u}
    [PseudoMetricSpace X] [Countable X] (h : AdmitsTreeProductEmbedding.{u} m X)
    {q : ℝ} (hq : 1 ≤ q) :
    let _ : Fact (1 ≤ ENNReal.ofReal q) :=
      ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq⟩
    lpCompressionExponent (ENNReal.ofReal q) X = 1 := by
  let _ : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq⟩
  by_cases hne : Nonempty X
  · obtain ⟨V, hV_count, G, hG, L, C, ψ, hψ⟩ := h.exists_qi_pi_simplicialTree
    let _ : ∀ j : Fin m, MetricSpace (V j) := fun j ↦ (hG j).connected.metricSpace
    have hpi : lpCompressionExponent (ENNReal.ofReal q) (∀ j : Fin m, V j) = 1 :=
      lpCompressionExponent_pi_eq_one fun j ↦ (hG j).lpCompressionExponent_eq_one hq
    exact le_antisymm (lpCompressionExponent_mem_Icc (ENNReal.ofReal q) X).2
      (hpi ▸ hψ.lpCompressionExponent_ge)
  · have hadm : AdmitsLpEmbedding (ENNReal.ofReal q) X :=
      ⟨1, 0, fun x ↦ absurd ⟨x⟩ hne, le_rfl, le_rfl, fun x ↦ absurd ⟨x⟩ hne⟩
    exact hadm.lpCompressionExponent_eq_one

end TreeProductCorollaries

/-! ### Concrete Witnesses -/

section Witnesses

/-- Positive witness: the bi-infinite integer line tree `SimpleGraph.hasse ℤ` admits an $\ell^1$
quasi-isometric embedding. -/
theorem _root_.SimpleGraph.admitsLpEmbedding_one_hasse_int :
    @AdmitsLpEmbedding 1 _ ℤ
      SimpleGraph.isTree_hasse_int.connected.metricSpace.toPseudoMetricSpace :=
  SimpleGraph.isTree_hasse_int.admitsLpEmbedding_one

/-- Positive witness: the bi-infinite integer line tree `SimpleGraph.hasse ℤ` has $\ell^q$
compression exponent $1$ for every real $q \ge 1$. -/
theorem _root_.SimpleGraph.lpCompressionExponent_hasse_int {q : ℝ} (hq : 1 ≤ q) :
    let _ : Fact (1 ≤ ENNReal.ofReal q) :=
      ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq⟩
    @lpCompressionExponent (ENNReal.ofReal q) _ ℤ
      SimpleGraph.isTree_hasse_int.connected.metricSpace.toPseudoMetricSpace = 1 :=
  SimpleGraph.isTree_hasse_int.lpCompressionExponent_eq_one hq

/-- Positive witness: the countable planar grid $\mathbb{Z} \times \mathbb{Z}$ admits an $\ell^1$
quasi-isometric embedding (via its rank-$2$ tree-product embedding). -/
theorem admitsLpEmbedding_one_int_prod : AdmitsLpEmbedding 1 (ℤ × ℤ) := by
  have h1 : AdmitsTreeProductEmbedding.{0} 1 ℤ :=
    (admitsTreeProductEmbeddingWith_one_real.comp_isQuasiIsometricEmbedding
      isQuasiIsometry_intCast_real.isQuasiIsometricEmbedding).admitsTreeProductEmbedding
  exact (h1.prod h1).admitsLpEmbedding_one

/-- Positive witness: the countable planar grid $\mathbb{Z} \times \mathbb{Z}$ has $\ell^q$
compression exponent $1$ for every real $q \ge 1$. -/
theorem lpCompressionExponent_int_prod {q : ℝ} (hq : 1 ≤ q) :
    let _ : Fact (1 ≤ ENNReal.ofReal q) :=
      ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq⟩
    lpCompressionExponent (ENNReal.ofReal q) (ℤ × ℤ) = 1 := by
  have h1 : AdmitsTreeProductEmbedding.{0} 1 ℤ :=
    (admitsTreeProductEmbeddingWith_one_real.comp_isQuasiIsometricEmbedding
      isQuasiIsometry_intCast_real.isQuasiIsometricEmbedding).admitsTreeProductEmbedding
  exact (h1.prod h1).lpCompressionExponent_eq_one hq

end Witnesses

end Metric
