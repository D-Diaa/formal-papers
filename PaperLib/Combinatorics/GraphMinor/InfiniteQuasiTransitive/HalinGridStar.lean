module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.OneEndedStructure
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.TreeComb
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort

/-!
# Halin Star-vs-Comb Dichotomy and Cofinal Comb-Ray Systems

Pure-proof under standard Lean axioms of the Halin star-vs-comb dichotomy for locally finite,
vertex-transitive,
one-ended simple graphs: for any `m, K ≥ 2`, either `G` contains `K_m` as a minor, or `G` admits
`K` pairwise vertex-disjoint rays `R : Fin K → G.Ray` supporting a `CombLayer G R` beyond any
starting index `n₀` and disjoint from any finite vertex set `F`.

## Main declarations

* `SimpleGraph.raySeg`, `SimpleGraph.raySeg_finite`, `SimpleGraph.raySeg_subset_range`,
  `SimpleGraph.raySeg_nonempty`, `SimpleGraph.connected_induce_raySeg`
* `SimpleGraph.CombLayer`, `SimpleGraph.CombLayer.verts`, `SimpleGraph.CombLayer.verts_finite`,
  `SimpleGraph.CombLayer.horizInterval`, `SimpleGraph.CombLayer.exists_horizPath`,
  `SimpleGraph.CombLayer.disjoint_horiz_intervals`
* `SimpleGraph.exists_hasCliqueMinor_or_cofinal_combRays`
-/

@[expose] public section

namespace SimpleGraph

universe u

/-! ### 1. Ray Segments and Comb Layers -/

section RaySegAndCombLayer

variable {V : Type u}

/-- The finite segment `{r(n) | lo ≤ n ≤ hi}` along a ray `r`. -/
def raySeg {G : SimpleGraph V} (r : G.Ray) (lo hi : ℕ) : Set V :=
  {v | ∃ n, lo ≤ n ∧ n ≤ hi ∧ r.1 n = v}

/-- Definitional expansion of `SimpleGraph.raySeg`. -/
lemma raySeg_def {G : SimpleGraph V} (r : G.Ray) (lo hi : ℕ) :
    raySeg r lo hi = {v | ∃ n, lo ≤ n ∧ n ≤ hi ∧ r.1 n = v} := rfl

/-- Membership characterization of `SimpleGraph.raySeg`. -/
@[simp, grind =]
lemma mem_raySeg_iff {G : SimpleGraph V} {r : G.Ray} {lo hi : ℕ} {v : V} :
    v ∈ raySeg r lo hi ↔ ∃ n, lo ≤ n ∧ n ≤ hi ∧ r.1 n = v := Iff.rfl

/-- Every ray segment is finite. -/
theorem raySeg_finite {G : SimpleGraph V} (r : G.Ray) (lo hi : ℕ) :
    (raySeg r lo hi).Finite := by
  have heq : raySeg r lo hi = r.1 '' Set.Icc lo hi := by
    ext v
    exact ⟨fun ⟨n, h1, h2, hn⟩ ↦ ⟨n, ⟨h1, h2⟩, hn⟩,
      fun ⟨n, ⟨h1, h2⟩, hn⟩ ↦ ⟨n, h1, h2, hn⟩⟩
  rw [heq]
  exact (Set.finite_Icc lo hi).image r.1

/-- Every ray segment is contained in the range of the ray. -/
theorem raySeg_subset_range {G : SimpleGraph V} (r : G.Ray) (lo hi : ℕ) :
    raySeg r lo hi ⊆ Set.range r.1 :=
  fun _ ⟨n, _, _, hn⟩ ↦ ⟨n, hn⟩

/-- Monotonicity of ray segments in `[lo, hi]`. -/
theorem raySeg_mono {G : SimpleGraph V} (r : G.Ray) {lo₁ hi₁ lo₂ hi₂ : ℕ}
    (hlo : lo₂ ≤ lo₁) (hhi : hi₁ ≤ hi₂) :
    raySeg r lo₁ hi₁ ⊆ raySeg r lo₂ hi₂ :=
  fun _ ⟨n, h1, h2, hn⟩ ↦ ⟨n, hlo.trans h1, h2.trans hhi, hn⟩

/-- A ray segment with `lo ≤ hi` is nonempty. -/
theorem raySeg_nonempty {G : SimpleGraph V} (r : G.Ray) {lo hi : ℕ} (h : lo ≤ hi) :
    (raySeg r lo hi).Nonempty :=
  ⟨r.1 lo, lo, le_rfl, h, rfl⟩

/-- A ray segment with `lo ≤ hi` induces a connected subgraph. -/
theorem connected_induce_raySeg {G : SimpleGraph V} (r : G.Ray) {lo hi : ℕ} (h : lo ≤ hi) :
    (G.induce (raySeg r lo hi)).Connected := by
  have hreach : ∀ d (hd : lo + d ≤ hi),
      (G.induce (raySeg r lo hi)).Reachable
        ⟨r.1 lo, lo, le_rfl, h, rfl⟩
        ⟨r.1 (lo + d), lo + d, Nat.le_add_right _ _, hd, rfl⟩ := by
    intro d
    induction d with
    | zero => intro _; exact .refl _
    | succ d ih =>
      intro hd
      exact (ih (Nat.le_of_succ_le hd)).trans (Adj.reachable (r.adj (lo + d)))
  refine (connected_iff _).mpr ⟨?_, ⟨⟨r.1 lo, lo, le_rfl, h, rfl⟩⟩⟩
  rintro ⟨_, n₁, hlo₁, hhi₁, rfl⟩ ⟨_, n₂, hlo₂, hhi₂, rfl⟩
  obtain ⟨d₁, rfl⟩ : ∃ d₁, n₁ = lo + d₁ := ⟨n₁ - lo, by omega⟩
  obtain ⟨d₂, rfl⟩ : ∃ d₂, n₂ = lo + d₂ := ⟨n₂ - lo, by omega⟩
  exact (hreach d₁ hhi₁).symm.trans (hreach d₂ hhi₂)

/-- Union of two connected induced subgraphs joined by an edge is connected. -/
private lemma connected_induce_union_of_adj {G : SimpleGraph V} {S₁ S₂ : Set V}
    (h₁ : (G.induce S₁).Connected) (h₂ : (G.induce S₂).Connected)
    {u v : V} (hu : u ∈ S₁) (hv : v ∈ S₂) (huv : G.Adj u v) :
    (G.induce (S₁ ∪ S₂)).Connected := by
  let ι₁ : G.induce S₁ →g G.induce (S₁ ∪ S₂) :=
    (G.induceHomOfLE Set.subset_union_left).toHom
  let ι₂ : G.induce S₂ →g G.induce (S₁ ∪ S₂) :=
    (G.induceHomOfLE Set.subset_union_right).toHom
  have hedge : (G.induce (S₁ ∪ S₂)).Reachable ⟨u, .inl hu⟩ ⟨v, .inr hv⟩ :=
    Adj.reachable huv
  have hreach_u :
      ∀ x : (S₁ ∪ S₂ : Set V), (G.induce (S₁ ∪ S₂)).Reachable ⟨u, .inl hu⟩ x := by
    rintro ⟨x, hx | hx⟩
    · exact (h₁.preconnected ⟨u, hu⟩ ⟨x, hx⟩).map ι₁
    · exact hedge.trans ((h₂.preconnected ⟨v, hv⟩ ⟨x, hx⟩).map ι₂)
  refine (connected_iff _).mpr
    ⟨fun x y ↦ (hreach_u x).symm.trans (hreach_u y), ⟨⟨u, .inl hu⟩⟩⟩

/-- A comb layer across `K` pairwise disjoint rays `R : Fin K → G.Ray`, consisting of pairwise
disjoint finite connected `node c` sets containing `raySeg (R c) lo hi` and internally disjoint
simple path `bridge`s joining consecutive nodes `node c` and `node (c + 1)`. -/
structure CombLayer (G : SimpleGraph V) {K : ℕ} (R : Fin K → G.Ray) where
  /-- Lower ray index bound of the comb layer. -/
  lo : ℕ
  /-- Upper ray index bound of the comb layer. -/
  hi : ℕ
  /-- `lo ≤ hi`. -/
  lo_le_hi : lo ≤ hi
  /-- Finite connected node set around column `c`. -/
  node : Fin K → Set V
  /-- Every node set is finite. -/
  node_fin : ∀ c, (node c).Finite
  /-- Every node set induces a connected subgraph. -/
  node_conn : ∀ c, (G.induce (node c)).Connected
  /-- Every node set contains the corresponding ray segment `raySeg (R c) lo hi`. -/
  raySeg_sub_node : ∀ c, raySeg (R c) lo hi ⊆ node c
  /-- Every node set is disjoint from all other rays. -/
  node_disj_other_ray : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (node c₁) (Set.range (R c₂).1)
  /-- Every node set intersects its own ray only within `[lo, hi]`. -/
  node_inter_own_ray : ∀ c n, (R c).1 n ∈ node c → lo ≤ n ∧ n ≤ hi
  /-- Distinct node sets are pairwise disjoint. -/
  node_pairwise_disj : Pairwise (fun c₁ c₂ ↦ Disjoint (node c₁) (node c₂))
  /-- Starting endpoint of the bridge leaving column `c`. -/
  bStart : ∀ (c : Fin K), c.1 + 1 < K → V
  /-- Ending endpoint of the bridge entering column `c + 1`. -/
  bEnd : ∀ (c : Fin K), c.1 + 1 < K → V
  /-- The start of bridge `c` belongs to `node c`. -/
  bStart_mem : ∀ c hc, bStart c hc ∈ node c
  /-- The end of bridge `c` belongs to `node (c + 1)`. -/
  bEnd_mem : ∀ c hc, bEnd c hc ∈ node ⟨c.1 + 1, hc⟩
  /-- Simple path bridging column `c` to column `c + 1`. -/
  bridge : ∀ (c : Fin K) (hc : c.1 + 1 < K), G.Walk (bStart c hc) (bEnd c hc)
  /-- Every bridge is a simple path. -/
  bridge_isPath : ∀ c hc, (bridge c hc).IsPath
  /-- Strictly internal vertices of every bridge avoid all node sets. -/
  bridge_int_disj_node : ∀ c hc c' v, v ∈ (bridge c hc).support →
    v ≠ bStart c hc → v ≠ bEnd c hc → v ∉ node c'
  /-- Strictly internal vertices of every bridge avoid all rays. -/
  bridge_int_disj_ray : ∀ c hc c' v, v ∈ (bridge c hc).support →
    v ≠ bStart c hc → v ≠ bEnd c hc → v ∉ Set.range (R c').1
  /-- Distinct bridges can share at most their endpoints. -/
  bridge_int_pairwise_disj : ∀ c₁ hc₁ c₂ hc₂, c₁ ≠ c₂ →
    ∀ v, v ∈ (bridge c₁ hc₁).support → v ∈ (bridge c₂ hc₂).support →
      (v = bStart c₁ hc₁ ∨ v = bEnd c₁ hc₁) ∧
      (v = bStart c₂ hc₂ ∨ v = bEnd c₂ hc₂)

/-- The finite vertex set of a `CombLayer` (union of all nodes and bridges). -/
def CombLayer.verts {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray}
    (L : CombLayer G R) : Set V :=
  (⋃ c : Fin K, L.node c) ∪
    (⋃ (c : Fin K) (hc : c.1 + 1 < K), {v | v ∈ (L.bridge c hc).support})

/-- Definitional expansion of `SimpleGraph.CombLayer.verts`. -/
lemma CombLayer.verts_def {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray}
    (L : CombLayer G R) :
    L.verts = (⋃ c : Fin K, L.node c) ∪
      (⋃ (c : Fin K) (hc : c.1 + 1 < K), {v | v ∈ (L.bridge c hc).support}) := rfl

/-- The vertex set of every `CombLayer` is finite. -/
theorem CombLayer.verts_finite {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray}
    (L : CombLayer G R) : L.verts.Finite :=
  (Set.finite_iUnion L.node_fin).union
    (Set.finite_iUnion fun c ↦ Set.finite_iUnion fun hc ↦ (L.bridge c hc).support.finite_toSet)

/-- The vertex set spanned by columns `i` through `j` of a `CombLayer`. -/
def CombLayer.horizInterval {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray}
    (L : CombLayer G R) (i j : Fin K) : Set V :=
  (⋃ c : {c : Fin K // i.1 ≤ c.1 ∧ c.1 ≤ j.1}, L.node c.1) ∪
    (⋃ c : {c : Fin K // i.1 ≤ c.1 ∧ c.1 < j.1},
      {w | w ∈ (L.bridge c.1 (Nat.lt_of_le_of_lt c.2.2 j.2)).support})

/-- Definitional expansion of `SimpleGraph.CombLayer.horizInterval`. -/
lemma CombLayer.horizInterval_def {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray}
    (L : CombLayer G R) (i j : Fin K) :
    L.horizInterval i j =
      (⋃ c : {c : Fin K // i.1 ≤ c.1 ∧ c.1 ≤ j.1}, L.node c.1) ∪
      (⋃ c : {c : Fin K // i.1 ≤ c.1 ∧ c.1 < j.1},
        {w | w ∈ (L.bridge c.1 (Nat.lt_of_le_of_lt c.2.2 j.2)).support}) := rfl

/-- Every `u ∈ L.node i` and `v ∈ L.node j` with `i ≤ j` are joined by a simple path whose
support lies inside `L.horizInterval i j`. -/
theorem CombLayer.exists_horizPath {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray}
    (L : CombLayer G R) {i j : Fin K} (hij : i.1 ≤ j.1)
    {u v : V} (hu : u ∈ L.node i) (hv : v ∈ L.node j) :
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ w ∈ p.support, w ∈ L.horizInterval i j := by
  classical
  have hwalk : ∀ d : ℕ, ∀ (j' : Fin K), j'.1 = i.1 + d →
      ∀ v' ∈ L.node j',
        ∃ q : G.Walk u v', ∀ w ∈ q.support, w ∈ L.horizInterval i j' := by
    intro d
    induction d with
    | zero =>
      intro j' hj' v' hv'
      have hjeq : j' = i := Fin.ext (by omega)
      rw [hjeq] at hv' ⊢
      obtain ⟨q₀⟩ := (L.node_conn i).preconnected ⟨u, hu⟩ ⟨v', hv'⟩
      let ι : G.induce (L.node i) →g G := { toFun := Subtype.val, map_rel' := id }
      refine ⟨q₀.map ι, fun w hw ↦ ?_⟩
      rw [Walk.support_map] at hw
      rcases List.mem_map.mp hw with ⟨x, -, rfl⟩
      exact .inl (Set.mem_iUnion.mpr ⟨⟨i, le_rfl, le_rfl⟩, x.2⟩)
    | succ d ih =>
      intro j' hj' v' hv'
      have hprev_lt : i.1 + d < K := by omega
      let jprev : Fin K := ⟨i.1 + d, hprev_lt⟩
      have hsucc_lt : jprev.1 + 1 < K := by simp only [jprev]; omega
      have hj'_eq : (⟨jprev.1 + 1, hsucc_lt⟩ : Fin K) = j' :=
        Fin.ext (by simp [jprev]; omega)
      obtain ⟨q₁, hq₁⟩ :=
        ih jprev rfl (L.bStart jprev hsucc_lt) (L.bStart_mem jprev hsucc_lt)
      have hbEnd_mem : L.bEnd jprev hsucc_lt ∈ L.node j' :=
        hj'_eq ▸ L.bEnd_mem jprev hsucc_lt
      obtain ⟨q₃⟩ :=
        (L.node_conn j').preconnected ⟨L.bEnd jprev hsucc_lt, hbEnd_mem⟩ ⟨v', hv'⟩
      let ι : G.induce (L.node j') →g G := { toFun := Subtype.val, map_rel' := id }
      let q : G.Walk u v' := q₁.append ((L.bridge jprev hsucc_lt).append (q₃.map ι))
      refine ⟨q, fun w hw ↦ ?_⟩
      rcases (Walk.mem_support_append_iff _ _).mp hw with hw₁ | hw₂₃
      · rcases hq₁ w hw₁ with hnode | hbr
        · rcases Set.mem_iUnion.mp hnode with ⟨⟨c, hc1, hc2⟩, hwc⟩
          exact .inl (Set.mem_iUnion.mpr
            ⟨⟨c, hc1, by simp only [jprev] at hc2; omega⟩, hwc⟩)
        · rcases Set.mem_iUnion.mp hbr with ⟨⟨c, hc1, hc2⟩, hwc⟩
          exact .inr (Set.mem_iUnion.mpr
            ⟨⟨c, hc1, by simp only [jprev] at hc2; omega⟩, hwc⟩)
      · rcases (Walk.mem_support_append_iff _ _).mp hw₂₃ with hw₂ | hw₃
        · exact .inr (Set.mem_iUnion.mpr
            ⟨⟨jprev, by simp [jprev], by simp [jprev]; omega⟩, hw₂⟩)
        · rw [Walk.support_map] at hw₃
          rcases List.mem_map.mp hw₃ with ⟨x, -, rfl⟩
          exact .inl (Set.mem_iUnion.mpr ⟨⟨j', by omega, le_rfl⟩, x.2⟩)
  obtain ⟨q, hq⟩ := hwalk (j.1 - i.1) j (by omega) v hv
  exact ⟨q.bypass, q.bypass_isPath, fun w hw ↦ hq w (q.support_bypass_subset_support hw)⟩

/-- Horizontal intervals `[i₁, j₁]` and `[i₂, j₂]` with `j₁ < i₂` are disjoint. -/
theorem CombLayer.disjoint_horiz_intervals {G : SimpleGraph V} {K : ℕ} {R : Fin K → G.Ray}
    (L : CombLayer G R) {i₁ j₁ i₂ j₂ : Fin K}
    (h1 : i₁.1 ≤ j₁.1) (hsep : j₁.1 < i₂.1) (h2 : i₂.1 ≤ j₂.1) :
    Disjoint (L.horizInterval i₁ j₁) (L.horizInterval i₂ j₂) := by
  have hord : i₁.1 ≤ j₁.1 ∧ j₁.1 < i₂.1 ∧ i₂.1 ≤ j₂.1 := ⟨h1, hsep, h2⟩
  have hmem_node_le :
      ∀ w ∈ L.horizInterval i₁ j₁, ∀ c : Fin K, j₁.1 < c.1 → w ∉ L.node c := by
    intro w hw c hc hwc
    rw [CombLayer.horizInterval_def] at hw
    rcases hw with hn | hb
    · rcases Set.mem_iUnion.mp hn with ⟨⟨c₁, _, hc₁⟩, hwc₁⟩
      exact Set.disjoint_left.mp
        (L.node_pairwise_disj (show c₁ ≠ c by intro h; subst h; omega)) hwc₁ hwc
    · rcases Set.mem_iUnion.mp hb with ⟨⟨c₁, _, hc₁⟩, hwb⟩
      by_cases hs : w = L.bStart c₁ (Nat.lt_of_le_of_lt hc₁ j₁.2)
      · subst hs
        exact Set.disjoint_left.mp
          (L.node_pairwise_disj (show c₁ ≠ c by intro h; subst h; omega))
          (L.bStart_mem c₁ _) hwc
      · by_cases he : w = L.bEnd c₁ (Nat.lt_of_le_of_lt hc₁ j₁.2)
        · subst he
          exact Set.disjoint_left.mp
            (L.node_pairwise_disj
              (show (⟨c₁.1 + 1, Nat.lt_of_le_of_lt hc₁ j₁.2⟩ : Fin K) ≠ c by
                intro h; have := congrArg Fin.val h; dsimp at this; omega))
            (L.bEnd_mem c₁ _) hwc
        · exact L.bridge_int_disj_node c₁ _ c w hwb hs he hwc
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  rw [CombLayer.horizInterval_def] at hw₂
  rcases hw₂ with hn₂ | hb₂
  · rcases Set.mem_iUnion.mp hn₂ with ⟨⟨c₂, hc₂, _⟩, hwc₂⟩
    exact hmem_node_le w hw₁ c₂ (lt_of_lt_of_le hord.2.1 hc₂) hwc₂
  · rcases Set.mem_iUnion.mp hb₂ with ⟨⟨c₂, hc₂, hc₂j⟩, hwb₂⟩
    by_cases hs₂ : w = L.bStart c₂ (Nat.lt_of_le_of_lt hc₂j j₂.2)
    · subst hs₂
      exact hmem_node_le _ hw₁ c₂ (by omega) (L.bStart_mem c₂ _)
    · by_cases he₂ : w = L.bEnd c₂ (Nat.lt_of_le_of_lt hc₂j j₂.2)
      · subst he₂
        exact hmem_node_le _ hw₁ ⟨c₂.1 + 1, Nat.lt_of_le_of_lt hc₂j j₂.2⟩
          (by dsimp; omega) (L.bEnd_mem c₂ _)
      · rw [CombLayer.horizInterval_def] at hw₁
        rcases hw₁ with hn₁ | hb₁
        · rcases Set.mem_iUnion.mp hn₁ with ⟨⟨c₁, _, _⟩, hwc₁⟩
          exact L.bridge_int_disj_node c₂ _ c₁ w hwb₂ hs₂ he₂ hwc₁
        · rcases Set.mem_iUnion.mp hb₁ with ⟨⟨c₁, _, hc₁j⟩, hwb₁⟩
          have hne : c₁ ≠ c₂ := by intro h; subst h; omega
          have hend := (L.bridge_int_pairwise_disj c₁ _ c₂ _ hne w hwb₁ hwb₂).2
          exact hend.elim hs₂ he₂

end RaySegAndCombLayer

/-! ### 2. One-Layer Contracted Graph Construction -/

section OneLayer

variable {V : Type u}

/-- A star layer on `k` disjoint rays `R₀`: an `m`-subset `I` of ray indices and a finite
connected set `A` avoiding `F` and all rays in `I` that has an edge to every `raySeg (R₀ i) lo hi`
for `i ∈ I`. -/
private structure StarLayer (G : SimpleGraph V) {k : ℕ} (R₀ : Fin k → G.Ray)
    (F : Set V) (m : ℕ) where
  lo : ℕ
  hi : ℕ
  lo_le_hi : lo ≤ hi
  I : Finset (Fin k)
  I_card : I.card = m
  A : Set V
  A_fin : A.Finite
  A_conn : (G.induce A).Connected
  A_disj_F : Disjoint A F
  A_disj_ray_I : ∀ i ∈ I, Disjoint A (Set.range (R₀ i).1)
  A_adj : ∀ i ∈ I, ∃ u ∈ A, ∃ v ∈ raySeg (R₀ i) lo hi, G.Adj u v

/-- Contracted finite graph on `Fin k ⊕ Y` where `inl i` represents `raySeg (R₀ i) lo hi` and
`inr y` represents `{y}`. -/
private def segContractGraph (G : SimpleGraph V) {k : ℕ} (R₀ : Fin k → G.Ray)
    (lo hi : ℕ) (Y : Finset V) : SimpleGraph (Fin k ⊕ Y) where
  Adj u v := match u, v with
    | .inl i, .inl j =>
        i ≠ j ∧ ∃ x ∈ raySeg (R₀ i) lo hi, ∃ y ∈ raySeg (R₀ j) lo hi, G.Adj x y
    | .inl i, .inr y => ∃ x ∈ raySeg (R₀ i) lo hi, G.Adj x y.1
    | .inr y, .inl j => ∃ x ∈ raySeg (R₀ j) lo hi, G.Adj y.1 x
    | .inr y₁, .inr y₂ => G.Adj y₁.1 y₂.1
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · rcases h with ⟨hne, x, hx, y, hy, hxy⟩; exact ⟨hne.symm, y, hy, x, hx, hxy.symm⟩
    · rcases h with ⟨x, hx, hxy⟩; exact ⟨x, hx, hxy.symm⟩
    · rcases h with ⟨x, hx, hxy⟩; exact ⟨x, hx, hxy.symm⟩
    · exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl i => exact h.1 rfl
    | inr y => exact h.ne rfl⟩

/-- Expand a vertex of `Fin k ⊕ Y` to its vertex set in `G`. -/
private def segExpand {G : SimpleGraph V} {k : ℕ} (R₀ : Fin k → G.Ray)
    (lo hi : ℕ) {Y : Finset V} : (Fin k ⊕ Y) → Set V
  | .inl i => raySeg (R₀ i) lo hi
  | .inr y => {y.1}

private lemma segExpand_adj {G : SimpleGraph V} {k : ℕ} {R₀ : Fin k → G.Ray}
    {lo hi : ℕ} {Y : Finset V} {u v : Fin k ⊕ Y}
    (h : (segContractGraph G R₀ lo hi Y).Adj u v) :
    ∃ x ∈ segExpand R₀ lo hi u, ∃ y ∈ segExpand R₀ lo hi v, G.Adj x y := by
  cases u <;> cases v
  · rcases h with ⟨_, x, hx, y, hy, hxy⟩; exact ⟨x, hx, y, hy, hxy⟩
  · rcases h with ⟨x, hx, hxy⟩; exact ⟨x, hx, _, rfl, hxy⟩
  · rcases h with ⟨x, hx, hxy⟩; exact ⟨_, rfl, x, hx, hxy⟩
  · exact ⟨_, rfl, _, rfl, h⟩

private lemma segExpand_connected {G : SimpleGraph V} {k : ℕ} (R₀ : Fin k → G.Ray)
    {lo hi : ℕ} (hlo : lo ≤ hi) {Y : Finset V} (u : Fin k ⊕ Y) :
    (G.induce (segExpand R₀ lo hi u)).Connected := by
  cases u with
  | inl i => exact connected_induce_raySeg (R₀ i) hlo
  | inr y =>
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨y.1, rfl⟩⟩⟩
    have : a = b := Subtype.ext (a.2.trans b.2.symm)
    subst this; exact .refl _

/-- Expanding a connected subset of `segContractGraph` gives a connected induced subgraph of `G`. -/
private lemma connected_induce_biUnion_segExpand {G : SimpleGraph V} {k : ℕ}
    {R₀ : Fin k → G.Ray} {lo hi : ℕ} (hlo : lo ≤ hi) {Y : Finset V} {S : Set (Fin k ⊕ Y)}
    (hS : ((segContractGraph G R₀ lo hi Y).induce S).Connected) :
    (G.induce (⋃ u ∈ S, segExpand R₀ lo hi u)).Connected := by
  let U : Set V := ⋃ u ∈ S, segExpand R₀ lo hi u
  have hsub (u : Fin k ⊕ Y) (hu : u ∈ S) : segExpand R₀ lo hi u ⊆ U :=
    fun x hx ↦ Set.mem_biUnion hu hx
  have hstep : ∀ {u v : S}, (segContractGraph G R₀ lo hi Y).Adj u.1 v.1 →
      ∀ (x : U) (y : U), x.1 ∈ segExpand R₀ lo hi u.1 → y.1 ∈ segExpand R₀ lo hi v.1 →
      (G.induce U).Reachable x y := by
    intro u v huv x y hx hy
    obtain ⟨a, ha, b, hb, hab⟩ := segExpand_adj huv
    have h1 := ((segExpand_connected R₀ hlo u.1).preconnected ⟨x.1, hx⟩ ⟨a, ha⟩).map
      (G.induceHomOfLE (hsub u.1 u.2)).toHom
    have h2 : (G.induce U).Reachable ⟨a, hsub u.1 u.2 ha⟩ ⟨b, hsub v.1 v.2 hb⟩ :=
      Adj.reachable hab
    have h3 := ((segExpand_connected R₀ hlo v.1).preconnected ⟨b, hb⟩ ⟨y.1, hy⟩).map
      (G.induceHomOfLE (hsub v.1 v.2)).toHom
    exact h1.trans (h2.trans h3)
  have hwalk_reach : ∀ {u v : S} (p : ((segContractGraph G R₀ lo hi Y).induce S).Walk u v),
      ∀ (x y : U), x.1 ∈ segExpand R₀ lo hi u.1 → y.1 ∈ segExpand R₀ lo hi v.1 →
      (G.induce U).Reachable x y := by
    intro u v p
    induction p with
    | @nil u =>
      intro x y hx hy
      exact ((segExpand_connected R₀ hlo u.1).preconnected ⟨x.1, hx⟩ ⟨y.1, hy⟩).map
        (G.induceHomOfLE (hsub u.1 u.2)).toHom
    | @cons u c v huc tail ih =>
      intro x y hx hy
      obtain ⟨b⟩ := (segExpand_connected R₀ hlo c.1).nonempty
      exact (hstep huc x ⟨b.1, hsub c.1 c.2 b.2⟩ hx b.2).trans
        (ih ⟨b.1, hsub c.1 c.2 b.2⟩ y b.2 hy)
  obtain ⟨u₀⟩ := hS.nonempty
  obtain ⟨x₀⟩ := (segExpand_connected R₀ hlo u₀.1).nonempty
  refine (connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨x₀.1, hsub u₀.1 u₀.2 x₀.2⟩⟩⟩
  rcases Set.mem_iUnion₂.mp x.2 with ⟨u, hu, hxu⟩
  rcases Set.mem_iUnion₂.mp y.2 with ⟨v, hv, hyv⟩
  obtain ⟨p⟩ := hS.preconnected ⟨u, hu⟩ ⟨v, hv⟩
  exact hwalk_reach p x y hxu hyv

/-- Extract a `G`-walk from a simple path in `segContractGraph` whose strictly internal vertices
are all `Sum.inr y` (`y : Y`), tracking its interior list `w.support.tail.dropLast`. -/
private lemma extract_seg_walk {G : SimpleGraph V} {k : ℕ} {R₀ : Fin k → G.Ray}
    {lo hi : ℕ} {Y : Finset V} {u v : Fin k ⊕ Y}
    (p : (segContractGraph G R₀ lo hi Y).Walk u v) (hp : p.IsPath)
    (hne : u ≠ v)
    (hint : ∀ z ∈ p.support, z ≠ u → z ≠ v → ∃ y : Y, z = .inr y) :
    ∃ (a b : V) (w : G.Walk a b),
      a ∈ segExpand R₀ lo hi u ∧ b ∈ segExpand R₀ lo hi v ∧
      w.support = a :: (w.support.tail.dropLast ++ [b]) ∧
      w.support.tail.dropLast.Nodup ∧
      ∀ x ∈ w.support.tail.dropLast,
        ∃ y : Y, y.1 = x ∧ Sum.inr y ∈ p.support ∧ Sum.inr y ≠ u ∧ Sum.inr y ≠ v := by
  have hchain :
      ∀ {s₁ s₂ : Fin k ⊕ Y} (q : (segContractGraph G R₀ lo hi Y).Walk s₁ s₂),
      q.IsPath → (∀ z ∈ q.support, ∃ y : Y, z = .inr y) →
      ∀ (y₁ y₂ : Y), s₁ = .inr y₁ → s₂ = .inr y₂ →
      ∃ w : G.Walk y₁.1 y₂.1, w.IsPath ∧
        ∀ x ∈ w.support, ∃ y : Y, y.1 = x ∧ Sum.inr y ∈ q.support := by
    intro s₁ s₂ q
    induction q with
    | @nil s =>
      intro _ _ y₁ y₂ h1 h2
      have hy : y₁ = y₂ := Sum.inr.inj (h1.symm.trans h2)
      subst hy
      refine ⟨.nil, Walk.IsPath.nil, fun x hx ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hx
      exact ⟨y₁, hx.symm, h1 ▸ Walk.start_mem_support _⟩
    | @cons s c e hsc tail ih =>
      intro hq_path hall y₁ y₂ h1 h2
      subst h1
      obtain ⟨yc, rfl⟩ := hall c (List.mem_cons_of_mem _ tail.start_mem_support)
      obtain ⟨w, hw_path, hw_supp⟩ := ih ((Walk.cons_isPath_iff _ _).mp hq_path).1
        (fun z hz ↦ hall z (List.mem_cons_of_mem _ hz)) yc y₂ rfl h2
      have hnot : y₁.1 ∉ w.support := by
        intro hmem
        obtain ⟨y', hy'_eq, hy'_supp⟩ := hw_supp y₁.1 hmem
        have : y' = y₁ := Subtype.ext hy'_eq
        exact ((Walk.cons_isPath_iff _ _).mp hq_path).2 (this ▸ hy'_supp)
      refine ⟨Walk.cons hsc w, (Walk.cons_isPath_iff _ _).mpr ⟨hw_path, hnot⟩,
        fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨y₁, rfl, Walk.start_mem_support _⟩
      · obtain ⟨y, hy_eq, hy_supp⟩ := hw_supp x hx'
        exact ⟨y, hy_eq, List.mem_cons_of_mem _ hy_supp⟩
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ c _ huc tail =>
    cases tail with
    | nil =>
      obtain ⟨a, ha, b, hb, hab⟩ := segExpand_adj huc
      exact ⟨a, b, Walk.cons hab .nil, ha, hb, by simp, by simp, fun x hx ↦ by simp at hx⟩
    | @cons _ d _ hcd rest =>
      let tail := Walk.cons hcd rest
      have htail_ne : ¬ tail.Nil := Walk.not_nil_cons
      have htail_path : tail.IsPath := ((Walk.cons_isPath_iff _ _).mp hp).1
      have htail_notu : u ∉ tail.support := ((Walk.cons_isPath_iff _ _).mp hp).2
      have hc_ne_u : c ≠ u := huc.ne.symm
      have hc_ne_v : c ≠ v := by
        intro hcv
        have hnd := htail_path.support_nodup
        simp only [tail, Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (hcv ▸ rest.end_mem_support)
      obtain ⟨yc, rfl⟩ := hint c (List.mem_cons_of_mem u tail.start_mem_support) hc_ne_u hc_ne_v
      let qInit := tail.dropLast
      have hpEnd_mem : tail.penultimate ∈ tail.support :=
        Walk.getVert_mem_support tail (tail.length - 1)
      have hpEnd_ne_v : tail.penultimate ≠ v := (tail.adj_penultimate htail_ne).ne
      have hpEnd_ne_u : tail.penultimate ≠ u := fun h ↦ htail_notu (h ▸ hpEnd_mem)
      obtain ⟨yp, hyp_eq⟩ := hint tail.penultimate (List.mem_cons_of_mem u hpEnd_mem)
        hpEnd_ne_u hpEnd_ne_v
      have hsp := Walk.support_dropLast_concat htail_ne
      have hqInit_path : qInit.IsPath := by
        have hnd := htail_path.support_nodup
        rw [← hsp] at hnd
        exact Walk.IsPath.mk' (List.nodup_append.mp hnd).1
      have hqInit_all : ∀ z ∈ qInit.support, ∃ y : Y, z = .inr y := by
        intro z hz
        have hz_tail : z ∈ tail.support := by
          rw [← hsp]; exact List.mem_append_left _ hz
        have hz_ne_v : z ≠ v := by
          intro hzv; subst hzv
          have hnd := htail_path.support_nodup
          rw [← hsp] at hnd
          exact (List.nodup_append.mp hnd).2.2 z hz z (List.mem_singleton_self z) rfl
        exact hint z (List.mem_cons_of_mem u hz_tail) (fun h ↦ htail_notu (h ▸ hz_tail)) hz_ne_v
      obtain ⟨wMid, hwMid_path, hwMid_supp⟩ :=
        hchain qInit hqInit_path hqInit_all yc yp rfl hyp_eq
      obtain ⟨a, ha, _, h1, hac⟩ := segExpand_adj huc
      have ha_yc : G.Adj a yc.1 := h1 ▸ hac
      have hadj_end : (segContractGraph G R₀ lo hi Y).Adj (.inr yp) v :=
        hyp_eq ▸ tail.adj_penultimate htail_ne
      obtain ⟨_, h2, b, hb, hpb⟩ := segExpand_adj hadj_end
      have hyp_b : G.Adj yp.1 b := h2 ▸ hpb
      let w : G.Walk a b := Walk.cons ha_yc (wMid.concat hyp_b)
      have htail_dl : w.support.tail.dropLast = wMid.support := by
        simp [w, Walk.support_cons, Walk.support_concat]
      refine ⟨a, b, w, ha, hb, ?_, htail_dl ▸ hwMid_path.support_nodup, fun x hx ↦ ?_⟩
      · simp [w, Walk.support_cons, Walk.support_concat]
      · rw [htail_dl] at hx
        obtain ⟨y, hy_eq, hy_q⟩ := hwMid_supp x hx
        have hy_tail : Sum.inr y ∈ tail.support := by
          rw [← hsp]; exact List.mem_append_left _ hy_q
        have hy_ne_v : (Sum.inr y : Fin k ⊕ Y) ≠ v := by
          intro h
          have hnd := htail_path.support_nodup
          rw [← hsp] at hnd
          exact (List.nodup_append.mp hnd).2.2 _ hy_q _ (h ▸ List.mem_singleton_self v) rfl
        exact ⟨y, hy_eq, List.mem_cons_of_mem u hy_tail,
          fun h ↦ htail_notu (h ▸ hy_tail), hy_ne_v⟩

/-- **One-Layer Star-vs-Comb Dichotomy**: given `k = (m + 1)^K + 1` pairwise disjoint rays `R₀`,
a finite set `F`, and `n₀ : ℕ`, there is either a `StarLayer G R₀ F m` with `n₀ ≤ lo`, or
an injection `σ : Fin K ↪ Fin k` and a `CombLayer G (R₀ ∘ σ)` with `n₀ ≤ L.lo` and
`Disjoint L.verts F`. -/
private lemma oneLayer_star_or_comb {G : SimpleGraph V} [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (h1 : G.IsOneEnded)
    {m K : ℕ} (R₀ : Fin ((m + 1) ^ K + 1) → G.Ray)
    (hR₀_disj : Pairwise fun i j ↦ Disjoint (Set.range (R₀ i).1) (Set.range (R₀ j).1))
    (F : Set V) (hF : F.Finite) (n₀ : ℕ) :
    (∃ S : StarLayer G R₀ F m, n₀ ≤ S.lo) ∨
    (∃ (σ : Fin K ↪ Fin ((m + 1) ^ K + 1)) (L : CombLayer G (R₀ ∘ σ)),
      n₀ ≤ L.lo ∧ Disjoint L.verts F) := by
  classical
  let k : ℕ := (m + 1) ^ K + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  have hconn : G.Connected := hvt.connected_of_isOneEnded h1
  -- Step 1: pick `lo ≥ n₀` so all ray tails from `lo` onward avoid `F`.
  have hex_lo :
      ∃ lo : ℕ, n₀ ≤ lo ∧ ∀ (i : Fin k) (n : ℕ), lo ≤ n → (R₀ i).1 n ∉ F := by
    have hall_fin : (⋃ i : Fin k, {n : ℕ | (R₀ i).1 n ∈ F}).Finite :=
      Set.finite_iUnion fun i ↦ hF.preimage (R₀ i).injective.injOn
    obtain ⟨B, hB⟩ := hall_fin.bddAbove
    refine ⟨max n₀ (B + 1), le_max_left _ _, fun i n hn hmem ↦ ?_⟩
    have hle : n ≤ B := hB (Set.mem_iUnion.mpr ⟨i, hmem⟩)
    omega
  obtain ⟨lo, hlo_ge, hlo_notF⟩ := hex_lo
  -- Step 2: add ray prefixes `< lo` to `F`, then connect all rays inside `U₁`.
  let F₁ : Set V := F ∪ ⋃ i : Fin k, {v : V | ∃ n < lo, (R₀ i).1 n = v}
  have hF₁_fin : F₁.Finite := hF.union (Set.finite_iUnion fun i ↦ by
    have heq : {v : V | ∃ n < lo, (R₀ i).1 n = v} = (R₀ i).1 '' Set.Iio lo := by ext v; simp
    rw [heq]; exact (Set.finite_Iio lo).image _)
  let U₁ : Set V := uniqueInfiniteComp G h1 F₁ hF₁_fin
  have hU₁_compl_fin : U₁ᶜ.Finite := by
    have hsub : U₁ᶜ ⊆ F₁ ∪ (F₁ ∪ U₁)ᶜ := fun x hx ↦ by
      by_cases hxF : x ∈ F₁
      · exact .inl hxF
      · exact .inr fun h ↦ h.elim hxF hx
    exact (hF₁_fin.union (finite_compl_union_uniqueInfiniteComp hconn h1 hF₁_fin)).subset hsub
  have hex_m₁ :
      ∃ m₁ : ℕ, lo ≤ m₁ ∧
        ∀ (i : Fin k) (n : ℕ), m₁ ≤ n → (R₀ i).1 n ∈ U₁ := by
    have hall_fin : (⋃ i : Fin k, {n : ℕ | (R₀ i).1 n ∈ U₁ᶜ}).Finite :=
      Set.finite_iUnion fun i ↦ hU₁_compl_fin.preimage (R₀ i).injective.injOn
    obtain ⟨B, hB⟩ := hall_fin.bddAbove
    refine ⟨max lo (B + 1), le_max_left _ _, fun i n hn ↦ ?_⟩
    by_contra hnot
    have hle : n ≤ B := hB (Set.mem_iUnion.mpr ⟨i, hnot⟩)
    omega
  obtain ⟨m₁, hm₁_ge, hm₁_U₁⟩ := hex_m₁
  let i₀ : Fin k := ⟨0, hk_pos⟩
  let walkU (i : Fin k) : (G.induce U₁).Walk ⟨(R₀ i₀).1 m₁, hm₁_U₁ i₀ m₁ le_rfl⟩
      ⟨(R₀ i).1 m₁, hm₁_U₁ i m₁ le_rfl⟩ :=
    ((uniqueInfiniteComp_connected h1 hF₁_fin).preconnected _ _).some
  let Hverts : Set V := ⋃ i : Fin k, {v : V | ∃ u ∈ (walkU i).support, u.1 = v}
  have hHverts_fin : Hverts.Finite := Set.finite_iUnion fun i ↦ by
    have heq : {v : V | ∃ u ∈ (walkU i).support, u.1 = v} =
        Subtype.val '' {u | u ∈ (walkU i).support} := by ext v; simp
    rw [heq]; exact (walkU i).support.finite_toSet.image Subtype.val
  have hHverts_sub_U₁ : Hverts ⊆ U₁ := by
    intro v hv
    rcases Set.mem_iUnion.mp hv with ⟨i, u, -, rfl⟩
    exact u.2
  have hex_hi :
      ∃ hi : ℕ, m₁ ≤ hi ∧
        ∀ (i : Fin k) (n : ℕ), hi < n → (R₀ i).1 n ∉ Hverts := by
    have hall_fin : (⋃ i : Fin k, {n : ℕ | (R₀ i).1 n ∈ Hverts}).Finite :=
      Set.finite_iUnion fun i ↦ hHverts_fin.preimage (R₀ i).injective.injOn
    obtain ⟨B, hB⟩ := hall_fin.bddAbove
    refine ⟨max m₁ B, le_max_left _ _, fun i n hn hmem ↦ ?_⟩
    have hle : n ≤ B := hB (Set.mem_iUnion.mpr ⟨i, hmem⟩)
    omega
  obtain ⟨hi, hhi_ge, hhi_notH⟩ := hex_hi
  have hlo_le_hi : lo ≤ hi := hm₁_ge.trans hhi_ge
  let Yset : Set V := Hverts \ ⋃ i : Fin k, Set.range (R₀ i).1
  have hYset_fin : Yset.Finite := hHverts_fin.sdiff
  let Y : Finset V := hYset_fin.toFinset
  have hY_mem (y : Y) : y.1 ∈ Hverts ∧ ∀ i : Fin k, y.1 ∉ Set.range (R₀ i).1 := by
    have hy := hYset_fin.mem_toFinset.mp y.2
    exact ⟨hy.1, fun i hi ↦ hy.2 (Set.mem_iUnion.mpr ⟨i, hi⟩)⟩
  have hY_notF (y : Y) : y.1 ∉ F := fun hFmem ↦
    Set.disjoint_left.mp (uniqueInfiniteComp_disjoint h1 hF₁_fin)
      (.inl hFmem) (hHverts_sub_U₁ (hY_mem y).1)
  have hseg_notF : ∀ i : Fin k, Disjoint (raySeg (R₀ i) lo hi) F := by
    intro i; rw [Set.disjoint_left]
    rintro _ ⟨n, hlo_n, _, rfl⟩
    exact hlo_notF i n hlo_n
  -- Collapse every vertex of `Hverts` into `Fin k ⊕ Y`:
  let φ : {v : V // v ∈ Hverts} → Fin k ⊕ Y := fun v ↦
    if h : ∃ i : Fin k, v.1 ∈ Set.range (R₀ i).1 then
      .inl h.choose
    else
      .inr ⟨v.1, hYset_fin.mem_toFinset.mpr ⟨v.2, fun hu ↦
        let ⟨i, hi⟩ := Set.mem_iUnion.mp hu; h ⟨i, hi⟩⟩⟩
  have hφ_mem : ∀ v : {v : V // v ∈ Hverts}, v.1 ∈ segExpand R₀ lo hi (φ v) := by
    intro v
    dsimp only [φ]
    split_ifs with h
    · obtain ⟨n, hn⟩ := h.choose_spec
      have hlo_n : lo ≤ n := by
        by_contra hlt
        exact Set.disjoint_left.mp (uniqueInfiniteComp_disjoint h1 hF₁_fin)
          (.inr (Set.mem_iUnion.mpr ⟨h.choose, n, by omega, hn⟩)) (hHverts_sub_U₁ v.2)
      have hhi_n : n ≤ hi := by
        by_contra hgt
        exact hhi_notH h.choose n (by omega) (hn.symm ▸ v.2)
      exact ⟨n, hlo_n, hhi_n, hn⟩
    · exact rfl
  have hφ_adj : ∀ u v : {v : V // v ∈ Hverts}, G.Adj u.1 v.1 →
      φ u = φ v ∨ (segContractGraph G R₀ lo hi Y).Adj (φ u) (φ v) := by
    intro u v huv
    have hu := hφ_mem u
    have hv := hφ_mem v
    cases h1 : φ u with
    | inl i =>
      rw [h1] at hu
      cases h2 : φ v with
      | inl j =>
        rw [h2] at hv
        by_cases hij : i = j
        · exact .inl (congrArg Sum.inl hij)
        · exact .inr ⟨hij, u.1, hu, v.1, hv, huv⟩
      | inr y =>
        rw [h2] at hv
        have hyv : y.1 = v.1 := hv.symm
        exact .inr ⟨u.1, hu, hyv.symm ▸ huv⟩
    | inr y₁ =>
      rw [h1] at hu
      have hy₁u : y₁.1 = u.1 := hu.symm
      cases h2 : φ v with
      | inl j =>
        rw [h2] at hv
        exact .inr ⟨v.1, hv, hy₁u.symm ▸ huv⟩
      | inr y₂ =>
        rw [h2] at hv
        have hy₂v : y₂.1 = v.1 := hv.symm
        exact .inr (show G.Adj y₁.1 y₂.1 by rw [hy₁u, hy₂v]; exact huv)
  let H := segContractGraph G R₀ lo hi Y
  have hφ_walk : ∀ {a b : {v : V // v ∈ Hverts}} (p : (G.induce Hverts).Walk a b),
      H.Reachable (φ a) (φ b) := by
    intro a b p
    induction p with
    | nil => exact .refl _
    | @cons a c b hac tail ih =>
      rcases hφ_adj a c hac with heq | hadj
      · exact heq ▸ ih
      · exact (Adj.reachable hadj).trans ih
  have hφ_ray : ∀ (i : Fin k) (hv : (R₀ i).1 m₁ ∈ Hverts),
      φ ⟨(R₀ i).1 m₁, hv⟩ = .inl i := by
    intro i hv
    dsimp only [φ]
    have hex : ∃ j : Fin k, (R₀ i).1 m₁ ∈ Set.range (R₀ j).1 := ⟨i, m₁, rfl⟩
    rw [dite_eq_left hex]
    congr 1
    by_contra hne
    exact Set.disjoint_left.mp (hR₀_disj hne) hex.choose_spec ⟨m₁, rfl⟩
  have hH_conn : H.Connected := by
    have hreach0 : ∀ z : Fin k ⊕ Y, H.Reachable (.inl i₀) z := by
      intro z
      cases z with
      | inl i =>
        let pH : (G.induce Hverts).Walk
            ⟨(R₀ i₀).1 m₁,
              Set.mem_iUnion.mpr ⟨i, _, (walkU i).start_mem_support, rfl⟩⟩
            ⟨(R₀ i).1 m₁,
              Set.mem_iUnion.mpr ⟨i, _, (walkU i).end_mem_support, rfl⟩⟩ :=
          ((walkU i).map ({ toFun := Subtype.val, map_rel' := id } : G.induce U₁ →g G)).induce
            Hverts fun x hx ↦ by
              rw [Walk.support_map] at hx
              rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
              exact Set.mem_iUnion.mpr ⟨i, w, hw, rfl⟩
        have hr := hφ_walk pH
        rwa [hφ_ray i₀ _, hφ_ray i _] at hr
      | inr y =>
        rcases Set.mem_iUnion.mp (hY_mem y).1 with ⟨i, w, hw_supp, hw_eq⟩
        let pH : (G.induce Hverts).Walk
            ⟨(R₀ i₀).1 m₁,
              Set.mem_iUnion.mpr ⟨i, _, (walkU i).start_mem_support, rfl⟩⟩
            ⟨y.1, (hY_mem y).1⟩ :=
          (((walkU i).takeUntil w hw_supp).map
            ({ toFun := Subtype.val, map_rel' := id } : G.induce U₁ →g G)
              |>.copy rfl hw_eq).induce
            Hverts fun x hx ↦ by
              simp only [Walk.support_copy, Walk.support_map] at hx
              rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
              exact Set.mem_iUnion.mpr
                ⟨i, a, Walk.support_takeUntil_subset_support _ hw_supp ha, rfl⟩
        have hφy : φ ⟨y.1, (hY_mem y).1⟩ = .inr y := by
          dsimp only [φ]
          have hno : ¬ ∃ j : Fin k, y.1 ∈ Set.range (R₀ j).1 :=
            fun ⟨j, hj⟩ ↦ (hY_mem y).2 j hj
          rw [dite_eq_right hno]
        have hr := hφ_walk pH
        rwa [hφ_ray i₀ _, hφy] at hr
    refine (connected_iff _).mpr
      ⟨fun a b ↦ (hreach0 a).symm.trans (hreach0 b), ⟨.inl i₀⟩⟩
  -- Prune a spanning tree of `H` to terminals `X = {inl i | i : Fin k}`:
  let X : Finset (Fin k ⊕ Y) := Finset.univ.image Sum.inl
  have hx₀_X : (Sum.inl i₀ : Fin k ⊕ Y) ∈ X :=
    Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩
  obtain ⟨W', T, hT, hX_sub, hT_le, hprune⟩ := exists_pruned_subtree hH_conn hx₀_X
  let X' : Finset W' := Finset.univ.filter fun w ↦ w.1 ∈ X
  have hX'_card : X'.card = k := by
    let f : Fin k → X' := fun i ↦
      ⟨⟨.inl i, hX_sub (.inl i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩,
        Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨fun a b h ↦ Sum.inl.inj (congrArg (fun x : X' ↦ x.1.1) h),
        fun ⟨⟨z, hz⟩, hzX⟩ ↦ ?_⟩
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hzX).2
      exact ⟨i, Subtype.ext (Subtype.ext hi)⟩
    simpa [Fintype.card_fin, Fintype.card_coe] using (Fintype.card_of_bijective hf_bij).symm
  have hX'_prune :
      ∀ w : W', ∃ x ∈ X',
        w ∈ (treePath hT ⟨.inl i₀, hX_sub _ hx₀_X⟩ x).support := by
    intro w
    obtain ⟨x, hxX, hw⟩ := hprune w
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxX⟩, hw⟩
  have hcard_gt : (m + 1) ^ K < X'.card := by rw [hX'_card]; exact Nat.lt_succ_self _
  -- Apply the Finite Rooted Tree Star-vs-Comb Lemma:
  rcases tree_star_or_comb hT hX'_prune hcard_gt with
    ⟨v, x, q, hx_inj, hxX, hv_ne, hq_path, hq_int, _⟩ |
    ⟨v, x, tooth, spine, hx_inj, hxX, _, ht_int, ht_disj, hs_path, hs_int, hs_t, hs_inter⟩
  · -- STAR CASE
    left
    have hx_inl : ∀ j : Fin m, ∃ i : Fin k, (x j).1 = .inl i := fun j ↦
      let ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hxX j)).2; ⟨i, hi.symm⟩
    let iOf : Fin m → Fin k := fun j ↦ (hx_inl j).choose
    have hiOf_eq (j : Fin m) : (x j).1 = .inl (iOf j) := (hx_inl j).choose_spec
    have hiOf_inj : Function.Injective iOf := fun j₁ j₂ h ↦
      hx_inj (Subtype.ext ((hiOf_eq j₁).trans ((congrArg Sum.inl h).trans (hiOf_eq j₂).symm)))
    let I : Finset (Fin k) := Finset.univ.image iOf
    have hI_card : I.card = m := by
      rw [Finset.card_image_of_injective _ hiOf_inj, Finset.card_univ, Fintype.card_fin]
    let S_T : Set W' := {v} ∪ ⋃ j : Fin m, {z : W' | z ∈ (q j).support ∧ z ≠ x j}
    let S_H : Set (Fin k ⊕ Y) := Subtype.val '' S_T
    have hS_H_conn : (H.induce S_H).Connected := by
      have hreach : ∀ w : S_T, (T.induce S_T).Reachable ⟨v, .inl rfl⟩ w := by
        rintro ⟨w, rfl | hw⟩
        · exact .refl _
        · rcases Set.mem_iUnion.mp hw with ⟨j, hwm, hwx⟩
          refine ⟨((q j).takeUntil w hwm).induce S_T fun z hz ↦ .inr (Set.mem_iUnion.mpr ⟨j,
            Walk.support_takeUntil_subset_support _ hwm hz, fun hzx ↦ ?_⟩)⟩
          have hspec := Walk.take_spec (q j) hwm
          have hnd := (hq_path j).support_nodup
          rw [← hspec, Walk.support_append] at hnd
          have hlast : x j ∈ ((q j).dropUntil w hwm).support.tail := by
            cases hd : (q j).dropUntil w hwm with
            | nil => exact (hwx rfl).elim
            | cons _ tail => exact Walk.end_mem_support tail
          exact (List.nodup_append.mp hnd).2.2 (x j) (hzx ▸ hz) (x j) hlast rfl
      have hT_S_conn : (T.induce S_T).Connected :=
        (connected_iff _).mpr
          ⟨fun a b ↦ (hreach a).symm.trans (hreach b), ⟨⟨v, .inl rfl⟩⟩⟩
      let ι : T.induce S_T →g H.induce S_H :=
        { toFun := fun a ↦ ⟨a.1.1, a.1, a.2, rfl⟩
          map_rel' := fun h ↦ hT_le _ _ h }
      refine (connected_iff _).mpr ⟨?_, ⟨⟨v.1, v, .inl rfl, rfl⟩⟩⟩
      rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
      exact (hT_S_conn.preconnected ⟨a, ha⟩ ⟨b, hb⟩).map ι
    let A : Set V := ⋃ u ∈ S_H, segExpand R₀ lo hi u
    have hA_fin : A.Finite := (Set.toFinite S_H).biUnion fun u _ ↦ by
      cases u with
      | inl i => exact raySeg_finite (R₀ i) lo hi
      | inr y => exact Set.finite_singleton y.1
    have hA_conn : (G.induce A).Connected :=
      connected_induce_biUnion_segExpand hlo_le_hi hS_H_conn
    have hA_disj_F : Disjoint A F := by
      rw [Set.disjoint_left]
      intro z hz
      rcases Set.mem_iUnion₂.mp hz with ⟨u, -, hzu⟩
      cases u with
      | inl i => exact Set.disjoint_left.mp (hseg_notF i) hzu
      | inr y => exact hzu.symm ▸ hY_notF y
    have hA_disj_I : ∀ i ∈ I, Disjoint A (Set.range (R₀ i).1) := by
      intro i hiI
      obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.mp hiI
      rw [Set.disjoint_left]
      intro z hzA hzR
      rcases Set.mem_iUnion₂.mp hzA with ⟨u, ⟨w, hwS, rfl⟩, hzu⟩
      cases hw : w.1 with
      | inr y =>
        rw [hw] at hzu
        exact (hY_mem y).2 (iOf j₀) (hzu ▸ hzR)
      | inl i' =>
        rw [hw] at hzu
        have hne : i' ≠ iOf j₀ := by
          intro heq
          have hw_eq : w = x j₀ :=
            Subtype.ext (hw.trans ((congrArg Sum.inl heq).trans (hiOf_eq j₀).symm))
          rcases hwS with rfl | hwU
          · exact hv_ne j₀ hw_eq
          · rcases Set.mem_iUnion.mp hwU with ⟨j, hw_q, hw_ne⟩
            by_cases hwv : w = v
            · exact hv_ne j₀ (hwv.symm.trans hw_eq)
            · exact hq_int j w hw_q hwv hw_ne (hw_eq ▸ hxX j₀)
        exact Set.disjoint_left.mp (hR₀_disj hne) (raySeg_subset_range (R₀ i') lo hi hzu) hzR
    have hA_adj : ∀ i ∈ I, ∃ u ∈ A, ∃ w ∈ raySeg (R₀ i) lo hi, G.Adj u w := by
      intro i hiI
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hiI
      have hne_nil : ¬ (q j).Nil := Walk.not_nil_of_ne (hv_ne j)
      let p := (q j).penultimate
      have hp_mem : p ∈ (q j).support := Walk.getVert_mem_support (q j) ((q j).length - 1)
      have hp_adj : T.Adj p (x j) := (q j).adj_penultimate hne_nil
      have hp_S : p ∈ S_T := .inr (Set.mem_iUnion.mpr ⟨j, hp_mem, hp_adj.ne⟩)
      obtain ⟨u, hu, w, hw, huw⟩ := segExpand_adj (hT_le _ _ hp_adj)
      rw [hiOf_eq j] at hw
      exact ⟨u, Set.mem_iUnion₂.mpr ⟨p.1, ⟨p, hp_S, rfl⟩, hu⟩, w, hw, huw⟩
    exact ⟨⟨lo, hi, hlo_le_hi, I, hI_card, A, hA_fin, hA_conn, hA_disj_F, hA_disj_I, hA_adj⟩,
      hlo_ge⟩
  · -- COMB CASE
    right
    have hx_inl : ∀ r : Fin K, ∃ i : Fin k, (x r).1 = .inl i := fun r ↦
      let ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hxX r)).2; ⟨i, hi.symm⟩
    let σfun : Fin K → Fin k := fun r ↦ (hx_inl r).choose
    have hσ_eq (r : Fin K) : (x r).1 = .inl (σfun r) := (hx_inl r).choose_spec
    have hσ_inj : Function.Injective σfun := fun r₁ r₂ h ↦
      hx_inj (Subtype.ext ((hσ_eq r₁).trans ((congrArg Sum.inl h).trans (hσ_eq r₂).symm)))
    let σ : Fin K ↪ Fin k := ⟨σfun, hσ_inj⟩
    let ιTH : T →g H := { toFun := Subtype.val, map_rel' := fun h ↦ hT_le _ _ h }
    let toothY (r : Fin K) : Set V :=
      {y : V | ∃ (hy : y ∈ Y) (w : W'), w ∈ (tooth r).support ∧ w.1 = .inr ⟨y, hy⟩}
    let node (r : Fin K) : Set V := raySeg (R₀ (σ r)) lo hi ∪ toothY r
    have htoothY_fin : ∀ r : Fin K, (toothY r).Finite := fun r ↦
      Y.finite_toSet.subset fun _ ⟨hy, _⟩ ↦ hy
    have hnode_fin : ∀ r : Fin K, (node r).Finite := fun r ↦
      (raySeg_finite (R₀ (σ r)) lo hi).union (htoothY_fin r)
    have hexpand_v_sub : ∀ r : Fin K, segExpand R₀ lo hi (v r).1 ⊆ node r := by
      intro r z hz
      by_cases hveq : v r = x r
      · rw [hveq, hσ_eq r] at hz; exact .inl hz
      · have hv_notX : v r ∉ X' := ht_int r (v r) (tooth r).start_mem_support hveq
        cases hv1 : (v r).1 with
        | inl i =>
          exact (hv_notX (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hv1.symm⟩⟩)).elim
        | inr y =>
          rw [hv1] at hz
          have hzy : z = y.1 := hz
          subst hzy
          exact .inr ⟨y.2, v r, (tooth r).start_mem_support, hv1⟩
    have hnode_conn : ∀ r : Fin K, (G.induce (node r)).Connected := by
      intro r
      let S_r : Set (Fin k ⊕ Y) := Subtype.val '' {w : W' | w ∈ (tooth r).support}
      have hS_r_conn : (H.induce S_r).Connected := by
        have hreach : ∀ w : {w : W' | w ∈ (tooth r).support},
            (T.induce {w : W' | w ∈ (tooth r).support}).Reachable
              ⟨v r, (tooth r).start_mem_support⟩ w := fun ⟨w, hw⟩ ↦
          ⟨((tooth r).takeUntil w hw).induce _ fun z hz ↦
            Walk.support_takeUntil_subset_support _ hw hz⟩
        have hTr : (T.induce {w : W' | w ∈ (tooth r).support}).Connected :=
          (connected_iff _).mpr ⟨fun a b ↦ (hreach a).symm.trans (hreach b),
            ⟨⟨v r, (tooth r).start_mem_support⟩⟩⟩
        let ι : T.induce {w : W' | w ∈ (tooth r).support} →g H.induce S_r :=
          { toFun := fun a ↦ ⟨a.1.1, a.1, a.2, rfl⟩, map_rel' := fun h ↦ hT_le _ _ h }
        refine (connected_iff _).mpr
          ⟨?_, ⟨⟨(v r).1, v r, (tooth r).start_mem_support, rfl⟩⟩⟩
        rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
        exact (hTr.preconnected ⟨a, ha⟩ ⟨b, hb⟩).map ι
      have hbi_eq : (⋃ u ∈ S_r, segExpand R₀ lo hi u) = node r := by
        ext z
        simp only [Set.mem_iUnion, exists_prop, node, Set.mem_union]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, hzw⟩
          by_cases hwx : w = x r
          · rw [hwx, hσ_eq r] at hzw; exact .inl hzw
          · have hw_notX := ht_int r w hw hwx
            cases hw1 : w.1 with
            | inl i =>
              exact (hw_notX (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hw1.symm⟩⟩)).elim
            | inr y =>
              rw [hw1] at hzw
              have hzy : z = y.1 := hzw
              subst hzy
              exact .inr ⟨y.2, w, hw, hw1⟩
        · rintro (hz | ⟨hy, w, hw, hw1⟩)
          · exact ⟨.inl (σ r), ⟨x r, (tooth r).end_mem_support, hσ_eq r⟩, hz⟩
          · exact ⟨.inr ⟨z, hy⟩, ⟨w, hw, hw1⟩, rfl⟩
      rw [← hbi_eq]
      exact connected_induce_biUnion_segExpand hlo_le_hi hS_r_conn
    have hnode_disj : Pairwise fun c₁ c₂ : Fin K ↦ Disjoint (node c₁) (node c₂) := by
      intro c₁ c₂ hne
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      rcases hz₁ with hzR₁ | ⟨hy₁, w₁, hw₁, hw₁_eq⟩ <;>
        rcases hz₂ with hzR₂ | ⟨hy₂, w₂, hw₂, hw₂_eq⟩
      · exact Set.disjoint_left.mp (hR₀_disj (σ.injective.ne hne))
          (raySeg_subset_range _ _ _ hzR₁) (raySeg_subset_range _ _ _ hzR₂)
      · exact (hY_mem ⟨z, hy₂⟩).2 (σ c₁) (raySeg_subset_range _ _ _ hzR₁)
      · exact (hY_mem ⟨z, hy₁⟩).2 (σ c₂) (raySeg_subset_range _ _ _ hzR₂)
      · have hw_eq : w₁ = w₂ := Subtype.ext (hw₁_eq.trans hw₂_eq.symm)
        exact List.disjoint_left.mp (ht_disj c₁ c₂ hne) hw₁ (hw_eq ▸ hw₂)
    have hnode_notF : ∀ c : Fin K, Disjoint (node c) F := by
      intro c
      rw [Set.disjoint_union_left]
      refine ⟨hseg_notF (σ c), ?_⟩
      rw [Set.disjoint_left]
      rintro z ⟨hy, _⟩
      exact hY_notF ⟨z, hy⟩
    -- Extract bridges from `spine c hc`:
    have hex_br : ∀ (c : Fin K) (hc : c.1 + 1 < K),
        ∃ (a b : V) (w : G.Walk a b),
          a ∈ node c ∧ b ∈ node ⟨c.1 + 1, hc⟩ ∧ w.IsPath ∧
          (∀ z ∈ w.support, z ≠ a → z ≠ b →
            ∃ (y : Y) (u : W'), y.1 = z ∧ u ∈ (spine c hc).support ∧ u.1 = .inr y ∧
              u ≠ v c ∧ u ≠ v ⟨c.1 + 1, hc⟩) := by
      intro c hc
      have hc_ne : c ≠ ⟨c.1 + 1, hc⟩ := by
        intro he; have := congrArg Fin.val he; dsimp at this; omega
      have hv_ne : v c ≠ v ⟨c.1 + 1, hc⟩ := fun h ↦
        List.disjoint_left.mp (ht_disj c ⟨c.1 + 1, hc⟩ hc_ne) (tooth c).start_mem_support
          (by rw [h]; exact (tooth ⟨c.1 + 1, hc⟩).start_mem_support)
      have hsp_map_path : ((spine c hc).map ιTH).IsPath :=
        (hs_path c hc).map Subtype.val_injective
      have hsp_hint : ∀ z ∈ ((spine c hc).map ιTH).support,
          z ≠ (v c).1 → z ≠ (v ⟨c.1 + 1, hc⟩).1 → ∃ y : Y, z = .inr y := by
        intro z hz hz1 hz2
        rw [Walk.support_map] at hz
        rcases List.mem_map.mp hz with ⟨u, hu, rfl⟩
        have hu_notX := hs_int c hc u hu (fun h ↦ hz1 (congrArg Subtype.val h))
          (fun h ↦ hz2 (congrArg Subtype.val h))
        cases hu1 : u.1 with
        | inr y => exact ⟨y, hu1⟩
        | inl i =>
          exact (hu_notX (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hu1.symm⟩⟩)).elim
      obtain ⟨a, b, w, ha, hb, hw_supp_eq, hw_nd, hw_dl⟩ :=
        extract_seg_walk ((spine c hc).map ιTH) hsp_map_path
          (Subtype.coe_ne_coe.mpr hv_ne) hsp_hint
      have ha_node : a ∈ node c := hexpand_v_sub c ha
      have hb_node : b ∈ node ⟨c.1 + 1, hc⟩ := hexpand_v_sub ⟨c.1 + 1, hc⟩ hb
      have hab_ne : a ≠ b := fun h ↦
        Set.disjoint_left.mp (hnode_disj hc_ne) ha_node (h ▸ hb_node)
      have hdl_lift : ∀ z ∈ w.support.tail.dropLast,
          ∃ (y : Y) (u : W'), y.1 = z ∧ u ∈ (spine c hc).support ∧ u.1 = .inr y ∧
            u ≠ v c ∧ u ≠ v ⟨c.1 + 1, hc⟩ := by
        intro z hz
        obtain ⟨y, hy_eq, hy_supp, hy1, hy2⟩ := hw_dl z hz
        rw [Walk.support_map] at hy_supp
        obtain ⟨u, hu_supp, hu_eq⟩ := List.mem_map.mp hy_supp
        exact ⟨y, u, hy_eq, hu_supp, hu_eq,
          fun h ↦ hy1 (hu_eq.symm.trans (congrArg Subtype.val h)),
          fun h ↦ hy2 (hu_eq.symm.trans (congrArg Subtype.val h))⟩
      have hdl_not_node : ∀ z ∈ w.support.tail.dropLast, ∀ c' : Fin K, z ∉ node c' := by
        intro z hz c' hzc'
        obtain ⟨y, u, rfl, hu_sp, hu_eq, hu1, hu2⟩ := hdl_lift z hz
        rcases hzc' with hzR | ⟨hy', w', hw'_t, hw'_eq⟩
        · exact (hY_mem y).2 (σ c') (raySeg_subset_range _ _ _ hzR)
        · have hu_w' : u = w' := Subtype.ext (hu_eq.trans hw'_eq.symm)
          rcases hs_t c hc c' u hu_sp (hu_w' ▸ hw'_t) with h | h
          · exact hu1 h
          · exact hu2 h
      have hw_path : w.IsPath := by
        refine Walk.IsPath.mk' ?_
        rw [hw_supp_eq, List.nodup_cons, List.nodup_append]
        refine ⟨?_, hw_nd, List.nodup_singleton b, ?_⟩
        · simp only [List.mem_append, List.mem_singleton]
          rintro (ha_dl | rfl)
          · exact hdl_not_node a ha_dl c ha_node
          · exact hab_ne rfl
        · intro z hz x hx heq
          rw [List.mem_singleton] at hx
          subst hx; subst heq
          exact hdl_not_node z hz ⟨c.1 + 1, hc⟩ hb_node
      refine ⟨a, b, w, ha_node, hb_node, hw_path, fun z hz hza hzb ↦ ?_⟩
      rw [hw_supp_eq, List.mem_cons, List.mem_append, List.mem_singleton] at hz
      rcases hz with rfl | hz_dl | rfl
      · exact (hza rfl).elim
      · exact hdl_lift z hz_dl
      · exact (hzb rfl).elim
    let bS (c : Fin K) (hc : c.1 + 1 < K) : V := (hex_br c hc).choose
    let bE (c : Fin K) (hc : c.1 + 1 < K) : V := (hex_br c hc).choose_spec.choose
    let br (c : Fin K) (hc : c.1 + 1 < K) : G.Walk (bS c hc) (bE c hc) :=
      (hex_br c hc).choose_spec.choose_spec.choose
    have hbr_spec (c : Fin K) (hc : c.1 + 1 < K) :=
      (hex_br c hc).choose_spec.choose_spec.choose_spec
    have hbr_int_node : ∀ c hc c' z, z ∈ (br c hc).support →
        z ≠ bS c hc → z ≠ bE c hc → z ∉ node c' := by
      intro c hc c' z hz hzs hze hzc'
      obtain ⟨y, u, rfl, hu_sp, hu_eq, hu1, hu2⟩ := (hbr_spec c hc).2.2.2 z hz hzs hze
      rcases hzc' with hzR | ⟨hy', w', hw'_t, hw'_eq⟩
      · exact (hY_mem y).2 (σ c') (raySeg_subset_range _ _ _ hzR)
      · have hu_w' : u = w' := Subtype.ext (hu_eq.trans hw'_eq.symm)
        rcases hs_t c hc c' u hu_sp (hu_w' ▸ hw'_t) with h | h
        · exact hu1 h
        · exact hu2 h
    let L : CombLayer G (R₀ ∘ σ) :=
      { lo := lo
        hi := hi
        lo_le_hi := hlo_le_hi
        node := node
        node_fin := hnode_fin
        node_conn := hnode_conn
        raySeg_sub_node := fun _ ↦ Set.subset_union_left
        node_disj_other_ray := fun c₁ c₂ hne ↦ by
          rw [Set.disjoint_union_left]
          refine ⟨(hR₀_disj (σ.injective.ne hne)).mono_left (raySeg_subset_range _ _ _), ?_⟩
          rw [Set.disjoint_left]
          rintro z ⟨hy, _⟩ hr
          exact (hY_mem ⟨z, hy⟩).2 (σ c₂) hr
        node_inter_own_ray := fun c n hn ↦ by
          rcases hn with ⟨n', h1, h2, hn'⟩ | ⟨hy, _⟩
          · have heq := (R₀ (σ c)).injective hn'
            exact ⟨heq ▸ h1, heq ▸ h2⟩
          · exact ((hY_mem ⟨_, hy⟩).2 (σ c) ⟨n, rfl⟩).elim
        node_pairwise_disj := hnode_disj
        bStart := bS
        bEnd := bE
        bStart_mem := fun c hc ↦ (hbr_spec c hc).1
        bEnd_mem := fun c hc ↦ (hbr_spec c hc).2.1
        bridge := br
        bridge_isPath := fun c hc ↦ (hbr_spec c hc).2.2.1
        bridge_int_disj_node := hbr_int_node
        bridge_int_disj_ray := fun c hc c' z hz hzs hze hr ↦ by
          obtain ⟨y, _, rfl, _⟩ := (hbr_spec c hc).2.2.2 z hz hzs hze
          exact (hY_mem y).2 (σ c') hr
        bridge_int_pairwise_disj := fun c₁ hc₁ c₂ hc₂ hne z hz₁ hz₂ ↦ by
          have hend₁ : z = bS c₁ hc₁ ∨ z = bE c₁ hc₁ := by
            by_contra hnot
            push Not at hnot
            by_cases hs₂ : z = bS c₂ hc₂
            · exact hbr_int_node c₁ hc₁ c₂ z hz₁ hnot.1 hnot.2
                (hs₂ ▸ (hbr_spec c₂ hc₂).1)
            · by_cases he₂ : z = bE c₂ hc₂
              · exact hbr_int_node c₁ hc₁ ⟨c₂.1 + 1, hc₂⟩ z hz₁ hnot.1 hnot.2
                  (he₂ ▸ (hbr_spec c₂ hc₂).2.1)
              · obtain ⟨y₁, u₁, hy₁, hu₁_sp, hu₁_eq, hu₁a, hu₁b⟩ :=
                  (hbr_spec c₁ hc₁).2.2.2 z hz₁ hnot.1 hnot.2
                obtain ⟨y₂, u₂, hy₂, hu₂_sp, hu₂_eq, _, _⟩ :=
                  (hbr_spec c₂ hc₂).2.2.2 z hz₂ hs₂ he₂
                have hu_eq : u₁ = u₂ := Subtype.ext
                  (hu₁_eq.trans ((congrArg Sum.inr (Subtype.ext (hy₁.trans hy₂.symm))).trans
                    hu₂_eq.symm))
                have h := (hs_inter c₁ hc₁ c₂ hc₂ hne u₁ hu₁_sp (hu_eq ▸ hu₂_sp)).1
                exact h.elim hu₁a hu₁b
          have hend₂ : z = bS c₂ hc₂ ∨ z = bE c₂ hc₂ := by
            by_contra hnot
            push Not at hnot
            rcases hend₁ with rfl | rfl
            · exact hbr_int_node c₂ hc₂ c₁ _ hz₂ hnot.1 hnot.2 (hbr_spec c₁ hc₁).1
            · exact hbr_int_node c₂ hc₂ ⟨c₁.1 + 1, hc₁⟩ _ hz₂ hnot.1 hnot.2
                (hbr_spec c₁ hc₁).2.1
          exact ⟨hend₁, hend₂⟩ }
    refine ⟨σ, L, hlo_ge, ?_⟩
    rw [CombLayer.verts_def, Set.disjoint_union_left]
    refine ⟨Set.disjoint_iUnion_left.mpr hnode_notF,
      Set.disjoint_iUnion_left.mpr fun c ↦ Set.disjoint_iUnion_left.mpr fun hc ↦ ?_⟩
    rw [Set.disjoint_left]
    intro z hz hFmem
    by_cases hs : z = bS c hc
    · exact Set.disjoint_left.mp (hnode_notF c) (hs ▸ (hbr_spec c hc).1) hFmem
    · by_cases he : z = bE c hc
      · exact Set.disjoint_left.mp (hnode_notF ⟨c.1 + 1, hc⟩)
          (he ▸ (hbr_spec c hc).2.1) hFmem
      · obtain ⟨y, _, rfl, _⟩ := (hbr_spec c hc).2.2.2 z hz hs he
        exact hY_notF y hFmem

end OneLayer

/-! ### 3. Cofinality Pigeonhole and Main Dichotomy Theorem -/

section MainTheorem

variable {V : Type u}

/-- **Halin Star-vs-Comb Dichotomy (Cofinal Comb-Ray System)**: every locally finite,
vertex-transitive, one-ended simple graph either contains `K_m` as a minor, or admits `K` pairwise
vertex-disjoint rays `R : Fin K → G.Ray` supporting a `CombLayer G R` beyond any index `n₀` and
disjoint from any finite vertex set `F`. -/
theorem exists_hasCliqueMinor_or_cofinal_combRays
    (G : SimpleGraph V) [G.LocallyFinite]
    (hvt : G.IsVertexTransitive) (h1 : G.IsOneEnded)
    (m K : ℕ) (hm : 2 ≤ m) (hK : 2 ≤ K) :
    G.HasCliqueMinor m ∨
    ∃ R : Fin K → G.Ray,
      Pairwise (fun i j ↦ Disjoint (Set.range (R i).1) (Set.range (R j).1)) ∧
      ∀ (F : Set V), F.Finite → ∀ n₀ : ℕ,
        ∃ L : CombLayer G R, n₀ ≤ L.lo ∧ Disjoint L.verts F := by
  classical
  have hbounds : 2 ≤ m ∧ 2 ≤ K := ⟨hm, hK⟩
  let k : ℕ := (m + 1) ^ K + 1
  obtain ⟨R₀, -, hR₀_disj⟩ := exists_disjoint_rays_avoiding hvt h1 ∅ Set.finite_empty k
  by_cases hcof : ∃ σ : Fin K ↪ Fin k,
      ∀ (F : Set V), F.Finite → ∀ n₀ : ℕ,
        ∃ L : CombLayer G (R₀ ∘ σ), n₀ ≤ L.lo ∧ Disjoint L.verts F
  · right
    obtain ⟨σ, hσ⟩ := hcof
    exact ⟨R₀ ∘ σ, fun i j hij ↦ hR₀_disj (σ.injective.ne hij), hσ⟩
  · left
    push Not at hcof
    -- For every injection `σ : Fin K ↪ Fin k`, choose a blocking `(F_σ, n_σ)`.
    let Fblock (σ : Fin K ↪ Fin k) : Set V := (hcof σ).choose
    have hFblock_fin (σ : Fin K ↪ Fin k) : (Fblock σ).Finite := (hcof σ).choose_spec.1
    let nblock (σ : Fin K ↪ Fin k) : ℕ := (hcof σ).choose_spec.2.choose
    have hblock (σ : Fin K ↪ Fin k) :
        ∀ L : CombLayer G (R₀ ∘ σ), nblock σ ≤ L.lo → ¬ Disjoint L.verts (Fblock σ) :=
      (hcof σ).choose_spec.2.choose_spec
    let _ : Finite (Fin K ↪ Fin k) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    let _ : Fintype (Fin K ↪ Fin k) := Fintype.ofFinite _
    let F_all : Set V := ⋃ σ : Fin K ↪ Fin k, Fblock σ
    have hF_all_fin : F_all.Finite := Set.finite_iUnion hFblock_fin
    let n_all : ℕ := Finset.univ.sup nblock
    -- Any layer avoiding `F_all` beyond `n_all` must fall into the Star Case.
    have hex_star : ∀ (F : Set V), F.Finite → F_all ⊆ F → ∀ n₀ : ℕ, n_all ≤ n₀ →
        ∃ S : StarLayer G R₀ F m, n₀ ≤ S.lo := by
      intro F hF hsub n₀ hn₀
      rcases oneLayer_star_or_comb hvt h1 R₀ hR₀_disj F hF n₀ with
        hstar | ⟨σ, L, hlo, hdisj⟩
      · exact hstar
      · have hle_n : nblock σ ≤ L.lo :=
          (Finset.le_sup (f := nblock) (Finset.mem_univ σ)).trans (hn₀.trans hlo)
        have hdisj_σ : Disjoint L.verts (Fblock σ) :=
          hdisj.mono_right ((Set.subset_iUnion Fblock σ).trans hsub)
        exact (hblock σ L hle_n hdisj_σ).elim
    -- Build `M` pairwise-disjoint StarLayers inductively:
    let P : Finset (Finset (Fin k)) := Finset.powersetCard m Finset.univ
    let M : ℕ := P.card * m + 1
    have hbuild : ∀ t : ℕ, ∃ (S : Fin t → StarLayer G R₀ F_all m),
        (∀ a b : Fin t, a < b → (S a).hi < (S b).lo) ∧
        (∀ a b : Fin t, a < b → Disjoint (S b).A (S a).A) := by
      intro t
      induction t with
      | zero => exact ⟨Fin.elim0, fun a ↦ a.elim0, fun a ↦ a.elim0⟩
      | succ t ih =>
        obtain ⟨S, hS_ord, hS_disj⟩ := ih
        let F_cur : Set V := F_all ∪ ⋃ a : Fin t, (S a).A
        have hF_cur_fin : F_cur.Finite :=
          hF_all_fin.union (Set.finite_iUnion fun a ↦ (S a).A_fin)
        let n_cur : ℕ := max n_all (Finset.univ.sup fun a : Fin t ↦ (S a).hi + 1)
        obtain ⟨Snew, hSnew_lo⟩ := hex_star F_cur hF_cur_fin Set.subset_union_left n_cur
          (le_max_left _ _)
        let Snew' : StarLayer G R₀ F_all m :=
          { lo := Snew.lo
            hi := Snew.hi
            lo_le_hi := Snew.lo_le_hi
            I := Snew.I
            I_card := Snew.I_card
            A := Snew.A
            A_fin := Snew.A_fin
            A_conn := Snew.A_conn
            A_disj_F := Snew.A_disj_F.mono_right Set.subset_union_left
            A_disj_ray_I := Snew.A_disj_ray_I
            A_adj := Snew.A_adj }
        let S' : Fin (t + 1) → StarLayer G R₀ F_all m := Fin.snoc S Snew'
        refine ⟨S', ?_, ?_⟩
        · intro a b hab
          induction b using Fin.lastCases with
          | last =>
            induction a using Fin.lastCases with
            | last => exact (lt_irrefl _ hab).elim
            | cast a₀ =>
              simp only [S', Fin.snoc_last, Fin.snoc_castSucc]
              have hsup : (S a₀).hi + 1 ≤ Finset.univ.sup fun a : Fin t ↦ (S a).hi + 1 :=
                Finset.le_sup (f := fun a : Fin t ↦ (S a).hi + 1) (Finset.mem_univ a₀)
              have : (S a₀).hi + 1 ≤ Snew.lo := hsup.trans ((le_max_right _ _).trans hSnew_lo)
              exact Nat.lt_of_succ_le this
          | cast b₀ =>
            induction a using Fin.lastCases with
            | last =>
              change t < b₀.1 at hab
              omega
            | cast a₀ =>
              simp only [S', Fin.snoc_castSucc]
              exact hS_ord a₀ b₀ hab
        · intro a b hab
          induction b using Fin.lastCases with
          | last =>
            induction a using Fin.lastCases with
            | last => exact (lt_irrefl _ hab).elim
            | cast a₀ =>
              simp only [S', Fin.snoc_last, Fin.snoc_castSucc]
              exact Snew.A_disj_F.mono_right
                ((Set.subset_iUnion (fun x : Fin t ↦ (S x).A) a₀).trans Set.subset_union_right)
          | cast b₀ =>
            induction a using Fin.lastCases with
            | last =>
              change t < b₀.1 at hab
              omega
            | cast a₀ =>
              simp only [S', Fin.snoc_castSucc]
              exact hS_disj a₀ b₀ hab
    obtain ⟨S, hS_ord, hS_disj⟩ := hbuild M
    -- Pigeonhole over `I ∈ P = powersetCard m univ`:
    have hmaps : ∀ t ∈ (Finset.univ : Finset (Fin M)), (S t).I ∈ P := fun t _ ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (S t).I_card⟩
    have hcard_lt : P.card * (m - 1) < (Finset.univ : Finset (Fin M)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      have : P.card * (m - 1) ≤ P.card * m := Nat.mul_le_mul_left _ (Nat.sub_le m 1)
      omega
    obtain ⟨I, hI_P, hfib_gt⟩ :=
      Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard_lt
    let fib : Finset (Fin M) := Finset.univ.filter fun t ↦ (S t).I = I
    have hfib_ge : m ≤ fib.card := by change m - 1 < fib.card at hfib_gt; omega
    have hI_card : I.card = m := (Finset.mem_powersetCard.mp hI_P).2
    let eI : Fin m ≃ I := (I.equivFin.trans (finCongr hI_card)).symm
    let eFib := fib.orderEmbOfFin rfl
    let tOf (j : Fin m) : Fin M := eFib ⟨j.1, lt_of_lt_of_le j.2 hfib_ge⟩
    have htOf_strict : StrictMono tOf := fun j₁ j₂ hlt ↦
      eFib.strictMono (show (⟨j₁.1, _⟩ : Fin fib.card) < ⟨j₂.1, _⟩ from hlt)
    have htOf_I (j : Fin m) : (S (tOf j)).I = I :=
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem fib rfl _)).2
    have hm_pos : 0 < m := Nat.lt_of_lt_of_le (by decide) hbounds.1
    let lo₀ : ℕ := (S (tOf ⟨0, hm_pos⟩)).lo
    let hi₁ : ℕ := (S (tOf ⟨m - 1, by omega⟩)).hi
    have hlo_le_j : ∀ j : Fin m, lo₀ ≤ (S (tOf j)).lo := fun j ↦ by
      by_cases hj0 : j.1 = 0
      · exact le_of_eq (congrArg (fun x : Fin m ↦ (S (tOf x)).lo) (Fin.ext hj0.symm))
      · have hlt := hS_ord _ _ (htOf_strict (show (⟨0, hm_pos⟩ : Fin m) < j by
          change 0 < j.1; omega))
        exact (S (tOf ⟨0, hm_pos⟩)).lo_le_hi.trans hlt.le
    have hhi_le_last : ∀ j : Fin m, (S (tOf j)).hi ≤ hi₁ := fun j ↦ by
      by_cases hjl : j.1 = m - 1
      · exact le_of_eq (congrArg (fun x : Fin m ↦ (S (tOf x)).hi) (Fin.ext hjl))
      · have hlt := hS_ord _ _ (htOf_strict (show j < ⟨m - 1, by omega⟩ by
          change j.1 < m - 1; omega))
        exact hlt.le.trans (S (tOf ⟨m - 1, by omega⟩)).lo_le_hi
    have hlo₀_le_hi₁ : lo₀ ≤ hi₁ := (hlo_le_j ⟨0, hm_pos⟩).trans
      ((S (tOf ⟨0, hm_pos⟩)).lo_le_hi.trans (hhi_le_last ⟨0, hm_pos⟩))
    -- Construct the `K_m`-minor branch sets `B j`:
    let B (j : Fin m) : Set V := raySeg (R₀ (eI j).1) lo₀ hi₁ ∪ (S (tOf j)).A
    rw [hasCliqueMinor_iff, isMinor_iff]
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro j
      exact (raySeg_nonempty (R₀ (eI j).1) hlo₀_le_hi₁).mono Set.subset_union_left
    · intro j
      have heI_mem : (eI j).1 ∈ (S (tOf j)).I := (htOf_I j).symm ▸ (eI j).2
      obtain ⟨u, huA, v, hvSeg, huv⟩ := (S (tOf j)).A_adj (eI j).1 heI_mem
      have hvBig : v ∈ raySeg (R₀ (eI j).1) lo₀ hi₁ :=
        raySeg_mono (R₀ (eI j).1) (hlo_le_j j) (hhi_le_last j) hvSeg
      exact connected_induce_union_of_adj (connected_induce_raySeg (R₀ (eI j).1) hlo₀_le_hi₁)
        (S (tOf j)).A_conn hvBig huA huv.symm
    · intro j₁ j₂ hne
      rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
      have he_ne : (eI j₁).1 ≠ (eI j₂).1 := fun h ↦ hne (eI.injective (Subtype.ext h))
      have hd₁ : Disjoint (S (tOf j₂)).A (Set.range (R₀ (eI j₁).1).1) :=
        (S (tOf j₂)).A_disj_ray_I (eI j₁).1 ((htOf_I j₂).symm ▸ (eI j₁).2)
      have hd₂ : Disjoint (S (tOf j₁)).A (Set.range (R₀ (eI j₂).1).1) :=
        (S (tOf j₁)).A_disj_ray_I (eI j₂).1 ((htOf_I j₁).symm ▸ (eI j₂).2)
      refine ⟨⟨(hR₀_disj he_ne).mono (raySeg_subset_range _ _ _) (raySeg_subset_range _ _ _),
        hd₁.symm.mono_left (raySeg_subset_range _ _ _)⟩,
        ⟨hd₂.mono_right (raySeg_subset_range _ _ _), ?_⟩⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (hS_disj _ _ (htOf_strict hlt)).symm
      · exact hS_disj _ _ (htOf_strict hgt)
    · intro j₁ j₂ _
      have heI₂_mem : (eI j₂).1 ∈ (S (tOf j₁)).I := (htOf_I j₁).symm ▸ (eI j₂).2
      obtain ⟨u, huA, v, hvSeg, huv⟩ := (S (tOf j₁)).A_adj (eI j₂).1 heI₂_mem
      have hvBig : v ∈ raySeg (R₀ (eI j₂).1) lo₀ hi₁ :=
        raySeg_mono (R₀ (eI j₂).1) (hlo_le_j j₁) (hhi_le_last j₁) hvSeg
      exact ⟨u, .inr huA, v, .inl hvBig, huv⟩

end MainTheorem

end SimpleGraph
