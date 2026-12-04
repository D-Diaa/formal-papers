module

public import PaperLib.Combinatorics.SimpleGraph.StrongClique

/-!
# Clique Bounds in Distance Powers of Line Graphs

This module characterizes extended distances in line graphs in terms of endpoint distances in the
underlying graph and proves the Cambie–Cames van Batenburg–de Joannis de Verclos–Kang upper bound
$\omega(L(G)^{(t)}) \le \frac{3}{2} \Delta(G)^t$ for all $t \ge 1$ under standard Lean axioms:

1. **Line-graph distance characterization**: `SimpleGraph.edist_lineGraph_le_iff` showing that for
   every $d \ge 1$, two edges $e_1, e_2 \in E(G)$ satisfy $\mathrm{edist}_{L(G)}(e_1, e_2) \le d$
   if and only if some endpoints $x \in e_1$ and $y \in e_2$ satisfy $\mathrm{edist}_G(x, y) \le
   d - 1$.
2. **Distance-layer walk weights and top-layer optimization**: rooting at a maximum-degree vertex
   $v$ of the clique subgraph $H \le G$, stratifying vertices by exact distance from $v$ in $G$,
   bounding layered walk weights $W_m(a)$ from below by incident $H$-neighborhood reachability, and
   establishing the rational weight inequality $f(a_1) + f(a_2) \ge 1$ across edges inside layer
   $N_t$.
3. **Backward layer induction**: telescoping inter-layer and intra-layer edge counts from layer $t$
   down to layer $1$ to obtain $2 \, \omega(L(G)^{(t)}) \le 3 \, \Delta(G)^t$
   (`SimpleGraph.two_mul_cliqueNum_lineGraph_graphPower_le`).

## Main declarations

* `SimpleGraph.edist_lineGraph_le_iff`: characterization of $\mathrm{edist}_{L(G)}(e_1, e_2) \le d$
  via endpoint distances in $G$ for $d \ge 1$.
* `SimpleGraph.two_mul_cliqueNum_lineGraph_graphPower_le`: natural-number form
  $2 \, \omega(L(G)^{(t)}) \le 3 \, \Delta(G)^t$ for $t \ge 1$.
-/

public section

namespace SimpleGraph

/-! ### 1. Extended Distance Characterization in Line Graphs -/

section LineGraphEdist

private lemma edist_lineGraph_le_one_of_mem_edge {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} {w : V} (hw₁ : w ∈ (e₁ : Sym2 V)) (hw₂ : w ∈ (e₂ : Sym2 V)) :
    G.lineGraph.edist e₁ e₂ ≤ 1 := by
  rw [edist_le_one_iff_adj_or_eq]
  by_cases h : e₁ = e₂
  · exact Or.inr h
  · exact Or.inl (lineGraph_adj_iff_exists.mpr ⟨h, w, hw₁, hw₂⟩)

private lemma adj_or_eq_of_mem_sym2 {V : Type*} {G : SimpleGraph V} {e : G.edgeSet} {x y : V}
    (hx : x ∈ (e : Sym2 V)) (hy : y ∈ (e : Sym2 V)) : x = y ∨ G.Adj x y := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    rw [mem_edgeSet] at he
    simp only [Sym2.mem_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr he
    · exact Or.inr he.symm
    · exact Or.inl rfl

private lemma exists_mem_edist_le_of_walk {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} (p : G.lineGraph.Walk e₁ e₂) :
    ∃ x ∈ (e₁ : Sym2 V), ∃ y ∈ (e₂ : Sym2 V), G.edist x y ≤ ((p.length - 1 : ℕ) : ℕ∞) := by
  induction p with
  | @nil e =>
    rcases e with ⟨e, _⟩
    induction e using Sym2.ind with
    | _ a b =>
      exact ⟨a, Sym2.mem_mk_left a b, a, Sym2.mem_mk_left a b, by simp⟩
  | @cons e₁ _ _ hadj q ih =>
    cases q with
    | nil =>
      obtain ⟨_, w, hw₁, hw₂⟩ := lineGraph_adj_iff_exists.mp hadj
      exact ⟨w, hw₁, w, hw₂, by simp⟩
    | cons hadj' r =>
      obtain ⟨_, x, hx₁, hx'⟩ := lineGraph_adj_iff_exists.mp hadj
      obtain ⟨x', hx'', y, hy₂, hdist⟩ := ih
      refine ⟨x, hx₁, y, hy₂, ?_⟩
      have hxx' : G.edist x x' ≤ 1 := by
        rcases adj_or_eq_of_mem_sym2 hx' hx'' with rfl | hG
        · simp
        · exact (edist_eq_one_iff_adj.mpr hG).le
      calc
        G.edist x y ≤ G.edist x x' + G.edist x' y := G.edist_triangle
        _ ≤ 1 + (((Walk.cons hadj' r).length - 1 : ℕ) : ℕ∞) := add_le_add hxx' hdist
        _ = (((Walk.cons hadj (Walk.cons hadj' r)).length - 1 : ℕ) : ℕ∞) := by
          simp only [Walk.length_cons]
          norm_cast
          omega

private lemma edist_lineGraph_le_of_walk {V : Type*} {G : SimpleGraph V}
    {x y : V} (p : G.Walk x y) {e₁ e₂ : G.edgeSet}
    (hx : x ∈ (e₁ : Sym2 V)) (hy : y ∈ (e₂ : Sym2 V)) :
    G.lineGraph.edist e₁ e₂ ≤ ((p.length + 1 : ℕ) : ℕ∞) := by
  induction p generalizing e₁ with
  | nil =>
    simpa using edist_lineGraph_le_one_of_mem_edge hx hy
  | @cons u z y hadj q ih =>
    let e' : G.edgeSet := ⟨s(u, z), hadj⟩
    have hstep : G.lineGraph.edist e₁ e' ≤ 1 :=
      edist_lineGraph_le_one_of_mem_edge hx (Sym2.mem_mk_left u z)
    have hrest : G.lineGraph.edist e' e₂ ≤ ((q.length + 1 : ℕ) : ℕ∞) :=
      ih (e₁ := e') (Sym2.mem_mk_right u z) hy
    calc
      G.lineGraph.edist e₁ e₂ ≤ G.lineGraph.edist e₁ e' + G.lineGraph.edist e' e₂ :=
        G.lineGraph.edist_triangle
      _ ≤ 1 + ((q.length + 1 : ℕ) : ℕ∞) := add_le_add hstep hrest
      _ = (((Walk.cons hadj q).length + 1 : ℕ) : ℕ∞) := by
        simp only [Walk.length_cons]
        norm_cast
        omega

/-- For every integer $d \ge 1$ and every pair of edges $e_1, e_2$ of a simple graph $G$, the
extended distance between $e_1$ and $e_2$ in $L(G)$ is at most $d$ if and only if some endpoints
$x \in e_1$ and $y \in e_2$ lie at extended distance at most $d - 1$ in $G$. -/
theorem edist_lineGraph_le_iff {V : Type*} {G : SimpleGraph V}
    {e₁ e₂ : G.edgeSet} {d : ℕ} (hd : 1 ≤ d) :
    G.lineGraph.edist e₁ e₂ ≤ (d : ℕ∞) ↔
      ∃ x ∈ (e₁ : Sym2 V), ∃ y ∈ (e₂ : Sym2 V), G.edist x y ≤ ((d - 1 : ℕ) : ℕ∞) := by
  constructor
  · intro hle
    have hne : G.lineGraph.edist e₁ e₂ ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
    obtain ⟨p, hp⟩ := G.lineGraph.exists_walk_of_edist_ne_top hne
    have hplen : p.length - 1 ≤ d - 1 := by
      rw [← hp] at hle
      have hnat : p.length ≤ d := by exact_mod_cast hle
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_mem_edist_le_of_walk p
    exact ⟨x, hx, y, hy, hxy.trans (Nat.cast_le.mpr hplen)⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    have hne : G.edist x y ≠ ⊤ := ne_top_of_le_ne_top (by simp) hxy
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne
    have hplen : p.length + 1 ≤ d := by
      rw [← hp] at hxy
      have hnat : p.length ≤ d - 1 := by exact_mod_cast hxy
      omega
    exact (edist_lineGraph_le_of_walk p hx hy).trans (Nat.cast_le.mpr hplen)

end LineGraphEdist

/-! ### 2. Layered Walk Weights and the $\frac{3}{2} \Delta(G)^t$ Clique Bound -/

section CliqueBound

private lemma rational_top_layer_ineq {j w₁ w₂ m₁ m₂ : ℝ}
    (hj : 1 ≤ j) (hwsum : j ≤ w₁ + w₂)
    (hm₁_nn : 0 ≤ m₁) (hm₁_w : m₁ ≤ w₁) (hm₁_lt : m₁ < j)
    (hm₂_nn : 0 ≤ m₂) (hm₂_w : m₂ ≤ w₂) (hm₂_lt : m₂ < j) :
    1 ≤ (3 * w₁ - 2 * m₁) / (2 * (j - m₁)) + (3 * w₂ - 2 * m₂) / (2 * (j - m₂)) := by
  have hd₁ : 0 < 2 * (j - m₁) := by linarith
  have hd₂ : 0 < 2 * (j - m₂) := by linarith
  have hnn₁ : 0 ≤ (3 * w₁ - 2 * m₁) / (2 * (j - m₁)) :=
    div_nonneg (by linarith) hd₁.le
  have hnn₂ : 0 ≤ (3 * w₂ - 2 * m₂) / (2 * (j - m₂)) :=
    div_nonneg (by linarith) hd₂.le
  by_cases hbig₁ : 2 * j ≤ 3 * w₁
  · have hge₁ : 1 ≤ (3 * w₁ - 2 * m₁) / (2 * (j - m₁)) := by
      rw [le_div_iff₀ hd₁]
      linarith
    linarith
  · by_cases hbig₂ : 2 * j ≤ 3 * w₂
    · have hge₂ : 1 ≤ (3 * w₂ - 2 * m₂) / (2 * (j - m₂)) := by
        rw [le_div_iff₀ hd₂]
        linarith
      linarith
    · push Not at hbig₁ hbig₂
      have hjw₁ : 0 < j - w₁ := by linarith
      have hjw₂ : 0 < j - w₂ := by linarith
      have hw₁_pos : 0 < w₁ := by linarith
      have hw₂_pos : 0 < w₂ := by linarith
      have hmin₁ : w₁ / (2 * (j - w₁)) ≤ (3 * w₁ - 2 * m₁) / (2 * (j - m₁)) := by
        rw [div_le_div_iff₀ (by linarith) hd₁]
        nlinarith
      have hmin₂ : w₂ / (2 * (j - w₂)) ≤ (3 * w₂ - 2 * m₂) / (2 * (j - m₂)) := by
        rw [div_le_div_iff₀ (by linarith) hd₂]
        nlinarith
      have hsub₁ : w₁ / (2 * w₂) ≤ w₁ / (2 * (j - w₁)) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hsub₂ : w₂ / (2 * w₁) ≤ w₂ / (2 * (j - w₂)) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hamgm : 1 ≤ w₁ / (2 * w₂) + w₂ / (2 * w₁) := by
        have hprod : 0 < (2 * w₂) * (2 * w₁) := by positivity
        rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ hprod]
        nlinarith [sq_nonneg (w₁ - w₂)]
      linarith

private noncomputable def distLayer {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V)
    (m : ℕ) : Finset V :=
  by classical exact Finset.univ.filter (fun z ↦ G.edist v z = (m : ℕ∞))

private lemma mem_distLayer_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} {m : ℕ}
    {z : V} : z ∈ distLayer G v m ↔ G.edist v z = (m : ℕ∞) := by
  classical
  simp [distLayer]

private lemma distLayer_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    (v : V) : distLayer G v 0 = {v} := by
  ext z
  rw [mem_distLayer_iff, Finset.mem_singleton, Nat.cast_zero, edist_eq_zero_iff]
  exact eq_comm

private lemma distLayer_one {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : distLayer G v 1 = G.neighborFinset v := by
  ext z
  rw [mem_distLayer_iff, G.mem_neighborFinset, Nat.cast_one, edist_eq_one_iff_adj]

private noncomputable def walkWeight {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : ℕ → V → ℕ
  | 0, z => if z = v then 1 else 0
  | m + 1, a =>
    if a ∈ distLayer G v (m + 1) then
      ∑ z ∈ G.neighborFinset a ∩ distLayer G v m, walkWeight G v m z
    else 0

private lemma walkWeight_zero_self {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : walkWeight G v 0 v = 1 := by
  simp [walkWeight]

private lemma walkWeight_succ_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (m : ℕ) {a : V}
    (ha : a ∈ distLayer G v (m + 1)) :
    walkWeight G v (m + 1) a =
      ∑ z ∈ G.neighborFinset a ∩ distLayer G v m, walkWeight G v m z := by
  simp [walkWeight, ha]

private lemma exists_pred_in_distLayer {V : Type*} [Fintype V] (G : SimpleGraph V)
    {v a : V} {m : ℕ} (ha : a ∈ distLayer G v (m + 1)) :
    ∃ z, G.Adj a z ∧ z ∈ distLayer G v m := by
  have hdist : G.edist v a = ((m + 1 : ℕ) : ℕ∞) := mem_distLayer_iff.mp ha
  have hne : G.edist v a ≠ ⊤ := hdist ▸ by simp
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne
  have hlen : p.reverse.length = m + 1 := by
    rw [Walk.length_reverse]
    rw [← hp] at hdist
    exact_mod_cast hdist
  cases hrev : p.reverse with
  | nil =>
    rw [hrev] at hlen
    simp at hlen
  | @cons _ z _ hadj q =>
    rw [hrev, Walk.length_cons] at hlen
    have hqlen : q.length = m := Nat.succ.inj hlen
    have hvz_le : G.edist v z ≤ (m : ℕ∞) := by
      calc
        G.edist v z ≤ (q.reverse.length : ℕ∞) := q.reverse.edist_le
        _ = (m : ℕ∞) := by simp [Walk.length_reverse, hqlen]
    have hvz_ge : (m : ℕ∞) ≤ G.edist v z := by
      have htri : G.edist v a ≤ G.edist v z + G.edist z a := G.edist_triangle
      rw [hdist, edist_eq_one_iff_adj.mpr hadj.symm] at htri
      rcases eq_or_ne (G.edist v z) ⊤ with htop | hfin
      · simp [htop]
      · lift G.edist v z to ℕ using hfin with k hk
        norm_cast at htri ⊢
        omega
    exact ⟨z, hadj, mem_distLayer_iff.mpr (le_antisymm hvz_le hvz_ge)⟩

private lemma one_le_walkWeight_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ∀ (m : ℕ) {a : V}, a ∈ distLayer G v m → 1 ≤ walkWeight G v m a
  | 0, a, ha => by
    rw [distLayer_zero, Finset.mem_singleton] at ha
    subst ha
    simp [walkWeight_zero_self]
  | m + 1, a, ha => by
    obtain ⟨z, hadj, hz⟩ := exists_pred_in_distLayer G ha
    have hmem : z ∈ G.neighborFinset a ∩ distLayer G v m :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a z).mpr hadj, hz⟩
    rw [walkWeight_succ_of_mem G v m ha]
    exact (one_le_walkWeight_of_mem G v m hz).trans
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)

private lemma walkWeight_one_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {a : V}
    (ha : a ∈ distLayer G v 1) : walkWeight G v 1 a = 1 := by
  rw [walkWeight_succ_of_mem G v 0 ha, distLayer_zero]
  have hvmem : v ∈ G.neighborFinset a := by
    rw [distLayer_one, G.mem_neighborFinset] at ha
    exact (G.mem_neighborFinset a v).mpr ha.symm
  have hinter : G.neighborFinset a ∩ {v} = {v} :=
    Finset.inter_singleton_of_mem hvmem
  rw [hinter, Finset.sum_singleton, walkWeight_zero_self]

private lemma card_pred_le_walkWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {m : ℕ} (hm : 1 ≤ m) {a : V}
    (ha : a ∈ distLayer G v m) :
    (G.neighborFinset a ∩ distLayer G v (m - 1)).card ≤ walkWeight G v m a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel, walkWeight_succ_of_mem G v k ha]
  calc
    (G.neighborFinset a ∩ distLayer G v k).card =
        ∑ _z ∈ G.neighborFinset a ∩ distLayer G v k, 1 := by simp
    _ ≤ ∑ z ∈ G.neighborFinset a ∩ distLayer G v k, walkWeight G v k z :=
      Finset.sum_le_sum fun z hz ↦
        one_le_walkWeight_of_mem G v k (Finset.mem_inter.mp hz).2

private lemma card_reach_le_walkWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (U : Finset V)
    (hU : U ⊆ G.neighborFinset v) :
    ∀ (m : ℕ), 1 ≤ m → ∀ {a : V}, a ∈ distLayer G v m →
      (U.filter (fun u ↦ G.edist u a ≤ ((m - 1 : ℕ) : ℕ∞))).card ≤ walkWeight G v m a := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero =>
    intro a ha
    rw [walkWeight_one_of_mem G v ha]
    have hsub : U.filter (fun u ↦ G.edist u a ≤ ((0 : ℕ) : ℕ∞)) ⊆ {a} := by
      intro u hu
      simp only [Finset.mem_filter, Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff] at hu
      exact Finset.mem_singleton.mpr hu.2
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ k ih =>
    intro a ha
    have hsub : U.filter (fun u ↦ G.edist u a ≤ ((k + 1 : ℕ) : ℕ∞)) ⊆
        (G.neighborFinset a ∩ distLayer G v (k + 1)).biUnion
          (fun z ↦ U.filter (fun u ↦ G.edist u z ≤ ((k : ℕ) : ℕ∞))) := by
      intro u hu
      simp only [Finset.mem_filter] at hu
      rcases hu with ⟨huU, hua⟩
      have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (hU huU)
      have hva : G.edist v a = ((k + 2 : ℕ) : ℕ∞) := mem_distLayer_iff.mp ha
      have hne_top : G.edist u a ≠ ⊤ := ne_top_of_le_ne_top (by simp) hua
      obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne_top
      have hplen : p.reverse.length ≤ k + 1 := by
        rw [Walk.length_reverse]
        rw [← hp] at hua
        exact_mod_cast hua
      cases hrev : p.reverse with
      | nil =>
        exfalso
        have hlen0 : p.length = 0 := by
          rw [← Walk.length_reverse, hrev]
          rfl
        cases p with
        | nil =>
          rw [edist_eq_one_iff_adj.mpr hvu] at hva
          norm_cast at hva
          omega
        | cons _ _ =>
          simp only [Walk.length_cons] at hlen0
          omega
      | @cons _ z _ hadj q =>
        rw [hrev, Walk.length_cons] at hplen
        have huz : G.edist u z ≤ ((k : ℕ) : ℕ∞) := by
          calc
            G.edist u z ≤ (q.reverse.length : ℕ∞) := q.reverse.edist_le
            _ = (q.length : ℕ∞) := by rw [Walk.length_reverse]
            _ ≤ ((k : ℕ) : ℕ∞) := by exact_mod_cast Nat.le_of_succ_le_succ hplen
        have hvz_le : G.edist v z ≤ ((k + 1 : ℕ) : ℕ∞) := by
          calc
            G.edist v z ≤ G.edist v u + G.edist u z := G.edist_triangle
            _ ≤ 1 + ((k : ℕ) : ℕ∞) := add_le_add (edist_eq_one_iff_adj.mpr hvu).le huz
            _ = ((k + 1 : ℕ) : ℕ∞) := by norm_cast; omega
        have hvz_ge : ((k + 1 : ℕ) : ℕ∞) ≤ G.edist v z := by
          have htri : G.edist v a ≤ G.edist v z + G.edist z a := G.edist_triangle
          rw [hva, edist_eq_one_iff_adj.mpr hadj.symm] at htri
          rcases eq_or_ne (G.edist v z) ⊤ with htop | hfin
          · simp [htop]
          · lift G.edist v z to ℕ using hfin with r hr
            norm_cast at htri ⊢
            omega
        have hz_mem : z ∈ G.neighborFinset a ∩ distLayer G v (k + 1) :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a z).mpr hadj,
            mem_distLayer_iff.mpr (le_antisymm hvz_le hvz_ge)⟩
        exact Finset.mem_biUnion.mpr ⟨z, hz_mem, Finset.mem_filter.mpr ⟨huU, huz⟩⟩
    rw [Nat.add_sub_cancel, walkWeight_succ_of_mem G v (k + 1) ha]
    calc
      (U.filter (fun u ↦ G.edist u a ≤ ((k + 1 : ℕ) : ℕ∞))).card ≤
          ∑ z ∈ G.neighborFinset a ∩ distLayer G v (k + 1),
            (U.filter (fun u ↦ G.edist u z ≤ ((k : ℕ) : ℕ∞))).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ z ∈ G.neighborFinset a ∩ distLayer G v (k + 1), walkWeight G v (k + 1) z :=
        Finset.sum_le_sum fun z hz ↦
          ih (Nat.succ_pos k) (Finset.mem_inter.mp hz).2

private lemma sum_walkWeight_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (m : ℕ) :
    ∑ a ∈ distLayer G v (m + 1), walkWeight G v (m + 1) a =
      ∑ z ∈ distLayer G v m,
        walkWeight G v m z * (G.neighborFinset z ∩ distLayer G v (m + 1)).card := by
  have hlhs : ∑ a ∈ distLayer G v (m + 1), walkWeight G v (m + 1) a =
      ∑ a ∈ distLayer G v (m + 1), ∑ z ∈ distLayer G v m,
        if G.Adj z a then walkWeight G v m z else 0 := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [walkWeight_succ_of_mem G v m ha]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext z
    simp [Finset.mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Finset.sum_filter]
  have hfilt : (distLayer G v (m + 1)).filter (fun a ↦ G.Adj z a) =
      G.neighborFinset z ∩ distLayer G v (m + 1) := by
    ext a
    simp [Finset.mem_inter, G.mem_neighborFinset, and_comm]
  rw [hfilt, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_same_add_next_le_maxDegree_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {m : ℕ} (hm : 1 ≤ m) {z : V}
    (hz : z ∈ distLayer G v m) :
    (G.neighborFinset z ∩ distLayer G v m).card +
        (G.neighborFinset z ∩ distLayer G v (m + 1)).card ≤ G.maxDegree - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨w, hzw, hw⟩ := exists_pred_in_distLayer G hz
  have hw_mem : w ∈ G.neighborFinset z ∩ distLayer G v k :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr hzw, hw⟩
  have hpos : 1 ≤ (G.neighborFinset z ∩ distLayer G v k).card :=
    Finset.card_pos.mpr ⟨w, hw_mem⟩
  have hdisj₁ : Disjoint (G.neighborFinset z ∩ distLayer G v (k + 1))
      (G.neighborFinset z ∩ distLayer G v (k + 1 + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h₁ := mem_distLayer_iff.mp (Finset.mem_inter.mp hx₁).2
    have h₂ := mem_distLayer_iff.mp (Finset.mem_inter.mp hx₂).2
    rw [h₁] at h₂
    norm_cast at h₂
    omega
  have hdisj₂ : Disjoint
      ((G.neighborFinset z ∩ distLayer G v (k + 1)) ∪
        (G.neighborFinset z ∩ distLayer G v (k + 1 + 1)))
      (G.neighborFinset z ∩ distLayer G v k) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have hk₀ := mem_distLayer_iff.mp (Finset.mem_inter.mp hx₂).2
    rcases Finset.mem_union.mp hx₁ with h | h
    · have h₁ := mem_distLayer_iff.mp (Finset.mem_inter.mp h).2
      rw [hk₀] at h₁; norm_cast at h₁; omega
    · have h₂ := mem_distLayer_iff.mp (Finset.mem_inter.mp h).2
      rw [hk₀] at h₂; norm_cast at h₂; omega
  have hsub : ((G.neighborFinset z ∩ distLayer G v (k + 1)) ∪
      (G.neighborFinset z ∩ distLayer G v (k + 1 + 1))) ∪
      (G.neighborFinset z ∩ distLayer G v k) ⊆ G.neighborFinset z := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_union.mp h with h₁ | h₂
      · exact (Finset.mem_inter.mp h₁).1
      · exact (Finset.mem_inter.mp h₂).1
    · exact (Finset.mem_inter.mp h).1
  have hcard := (Finset.card_le_card hsub).trans
    ((G.card_neighborFinset_eq_degree z).trans_le (G.degree_le_maxDegree z))
  rw [Finset.card_union_of_disjoint hdisj₂, Finset.card_union_of_disjoint hdisj₁] at hcard
  omega

/-- **Cambie–Cames van Batenburg–de Joannis de Verclos–Kang clique bound (natural-number form)**:
for every integer $t \ge 1$ and every finite simple graph $G$, twice the clique number of the
$t$-th distance power of $L(G)$ is at most $3 \, \Delta(G)^t$. -/
theorem two_mul_cliqueNum_lineGraph_graphPower_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) :
    2 * (G.lineGraph.graphPower t).cliqueNum ≤ 3 * G.maxDegree ^ t := by
  classical
  obtain ⟨s, hs⟩ := (G.lineGraph.graphPower t).exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · simp
  let H : SimpleGraph V :=
    { Adj := fun x y ↦ ∃ e ∈ s, (e : Sym2 V) = s(x, y)
      symm := ⟨by rintro x y ⟨e, hes, he⟩; exact ⟨e, hes, he.trans Sym2.eq_swap⟩⟩
      loopless := ⟨by
        rintro x ⟨e, _, he⟩
        exact G.not_isDiag_of_mem_edgeSet e.2 (he ▸ Sym2.mk_isDiag_iff.mpr rfl)⟩ }
  have hHG : H ≤ G := by
    rintro x y ⟨e, _, he⟩
    exact (G.mem_edgeSet).mp (he ▸ e.2)
  have hs_card : s.card = H.edgeFinset.card := by
    have himg : s.image Subtype.val = H.edgeFinset := by
      ext e'
      simp only [Finset.mem_image, mem_edgeFinset]
      constructor
      · rintro ⟨⟨e'', he''G⟩, hes, rfl⟩
        induction e'' using Sym2.ind with
        | _ x y => exact (H.mem_edgeSet).mpr ⟨⟨s(x, y), he''G⟩, hes, rfl⟩
      · intro he'
        induction e' using Sym2.ind with
        | _ x y =>
          obtain ⟨e, hes, he⟩ := (H.mem_edgeSet).mp he'
          exact ⟨e, hes, he⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
  obtain ⟨⟨e₀, he₀G⟩, he₀s⟩ := hs_ne
  have hV_ne : Nonempty V := by
    induction e₀ using Sym2.ind with
    | _ x _ => exact ⟨x⟩
  obtain ⟨v, hv_deg⟩ := H.exists_maximal_degree_vertex
  let j : ℕ := H.maxDegree
  have hv_eq : H.degree v = j := hv_deg.symm
  have hj_pos : 1 ≤ j := by
    induction e₀ using Sym2.ind with
    | _ x y =>
      have hxy : H.Adj x y := ⟨⟨s(x, y), he₀G⟩, he₀s, rfl⟩
      exact (Nat.succ_le_of_lt hxy.degree_pos_left).trans (H.degree_le_maxDegree x)
  have hj_le_Δ : j ≤ G.maxDegree :=
    H.maxDegree_le_of_forall_degree_le G.maxDegree fun z ↦
      (H.degree_le_of_le hHG).trans (G.degree_le_maxDegree z)
  have hΔ_pos : 1 ≤ G.maxDegree := hj_pos.trans hj_le_Δ
  let U : Finset V := H.neighborFinset v
  have hU_card : U.card = j := (H.card_neighborFinset_eq_degree v).trans hv_eq
  have hU_sub : U ⊆ G.neighborFinset v := fun u hu ↦
    (G.mem_neighborFinset v u).mpr (hHG ((H.mem_neighborFinset v u).mp hu))
  have hclq_dist : ∀ u ∈ U, ∀ {x y : V}, H.Adj x y →
      ∃ z ∈ (s(v, u) : Sym2 V), ∃ w ∈ (s(x, y) : Sym2 V),
        G.edist z w ≤ ((t - 1 : ℕ) : ℕ∞) := by
    intro u hu x y hxy
    have hvu : H.Adj v u := (H.mem_neighborFinset v u).mp hu
    obtain ⟨e₁, he₁s, he₁_eq⟩ := hvu
    obtain ⟨e₂, he₂s, he₂_eq⟩ := hxy
    have hdist : G.lineGraph.edist e₁ e₂ ≤ (t : ℕ∞) := by
      by_cases hne : e₁ = e₂
      · subst hne; simp
      · exact (graphPower_adj.mp (hs.isClique he₁s he₂s hne)).2
    rw [← he₁_eq, ← he₂_eq]
    exact (edist_lineGraph_le_iff ht).mp hdist
  obtain ⟨u₀, hu₀U⟩ := Finset.card_pos.mp (hU_card ▸ hj_pos)
  -- Edge partition across distance layers from `v`
  let interSet (m : ℕ) : Finset (Sym2 V) :=
    (distLayer G v (m + 1)).biUnion fun a ↦
      (H.neighborFinset a ∩ distLayer G v m).image fun z ↦ s(z, a)
  let topOutSet : Finset (Sym2 V) :=
    (distLayer G v t).biUnion fun a ↦
      (H.neighborFinset a ∩ distLayer G v (t + 1)).image fun b ↦ s(a, b)
  let intraSet (m : ℕ) : Finset (Sym2 V) :=
    H.edgeFinset.filter fun e ↦ ∃ x ∈ distLayer G v m, ∃ y ∈ distLayer G v m, e = s(x, y)
  have hedge_cov : H.edgeFinset ⊆
      (Finset.range t).biUnion interSet ∪ topOutSet ∪
        (Finset.range t).biUnion (fun m ↦ intraSet (m + 1)) := by
    intro e heF
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : H.Adj x y := (H.mem_edgeSet).mp (H.mem_edgeFinset.mp heF)
      have hxyG : G.Adj x y := hHG hxy
      obtain ⟨z, hz, w, hw, hzw⟩ := hclq_dist u₀ hu₀U hxy
      have hvz : G.edist v z ≤ 1 := by
        simp only [Sym2.mem_iff] at hz
        rcases hz with hzv | hzu
        · subst z; simp
        · subst z
          exact (edist_eq_one_iff_adj.mpr (hHG ((H.mem_neighborFinset v u₀).mp hu₀U))).le
      have hvw : G.edist v w ≤ (t : ℕ∞) := by
        calc
          G.edist v w ≤ G.edist v z + G.edist z w := G.edist_triangle
          _ ≤ 1 + ((t - 1 : ℕ) : ℕ∞) := add_le_add hvz hzw
          _ = (t : ℕ∞) := by norm_cast; omega
      have hvx_fin : G.edist v x ≠ ⊤ := by
        simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact ne_top_of_le_ne_top (by simp) hvw
        · exact ne_top_of_le_ne_top (by simp)
            (G.edist_triangle.trans (add_le_add hvw (edist_eq_one_iff_adj.mpr hxyG.symm).le))
      have hvy_fin : G.edist v y ≠ ⊤ := by
        simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · exact ne_top_of_le_ne_top (by simp)
            (G.edist_triangle.trans (add_le_add hvw (edist_eq_one_iff_adj.mpr hxyG).le))
        · exact ne_top_of_le_ne_top (by simp) hvw
      lift G.edist v x to ℕ using hvx_fin with dx hdx
      lift G.edist v y to ℕ using hvy_fin with dy hdy
      have hmin_le : min dx dy ≤ t := by
        simp only [Sym2.mem_iff] at hw
        rcases hw with rfl | rfl
        · rw [← hdx] at hvw
          exact (min_le_left dx dy).trans (by exact_mod_cast hvw)
        · rw [← hdy] at hvw
          exact (min_le_right dx dy).trans (by exact_mod_cast hvw)
      have hdiff1 : dx ≤ dy + 1 := by
        have htri : G.edist v x ≤ G.edist v y + G.edist y x := G.edist_triangle
        rw [← hdx, ← hdy, edist_eq_one_iff_adj.mpr hxyG.symm] at htri
        exact_mod_cast htri
      have hdiff2 : dy ≤ dx + 1 := by
        have htri : G.edist v y ≤ G.edist v x + G.edist x y := G.edist_triangle
        rw [← hdx, ← hdy, edist_eq_one_iff_adj.mpr hxyG] at htri
        exact_mod_cast htri
      have hxL : x ∈ distLayer G v dx := mem_distLayer_iff.mpr hdx.symm
      have hyL : y ∈ distLayer G v dy := mem_distLayer_iff.mpr hdy.symm
      rcases lt_trichotomy dx dy with hlt | rfl | hgt
      · have hdy_eq : dy = dx + 1 := by omega
        subst hdy_eq
        have hdx_le : dx ≤ t := by omega
        rcases eq_or_lt_of_le hdx_le with rfl | hdx_lt
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨x, hxL, Finset.mem_image.mpr
              ⟨y, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x y).mpr hxy, hyL⟩, rfl⟩⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨dx, Finset.mem_range.mpr hdx_lt,
              Finset.mem_biUnion.mpr ⟨y, hyL, Finset.mem_image.mpr
                ⟨x, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset y x).mpr hxy.symm, hxL⟩,
                  rfl⟩⟩⟩))
      · have hdx_pos : 1 ≤ dx := by
          rcases Nat.eq_zero_or_pos dx with rfl | hpos
          · rw [distLayer_zero, Finset.mem_singleton] at hxL hyL
            exact False.elim (H.ne_of_adj hxy (hxL.trans hyL.symm))
          · exact hpos
        have hdx_le : dx ≤ t := by omega
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨dx - 1, ?_, ?_⟩)
        · exact Finset.mem_range.mpr (by omega)
        · rw [Nat.sub_add_cancel hdx_pos]
          exact Finset.mem_filter.mpr ⟨heF, x, hxL, y, hyL, rfl⟩
      · have hdx_eq : dx = dy + 1 := by omega
        subst hdx_eq
        have hdy_le : dy ≤ t := by omega
        rcases eq_or_lt_of_le hdy_le with rfl | hdy_lt
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨y, hyL, Finset.mem_image.mpr
              ⟨x, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset y x).mpr hxy.symm, hxL⟩,
                Sym2.eq_swap⟩⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨dy, Finset.mem_range.mpr hdy_lt,
              Finset.mem_biUnion.mpr ⟨x, hxL, Finset.mem_image.mpr
                ⟨y, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset x y).mpr hxy, hyL⟩,
                  Sym2.eq_swap⟩⟩⟩))
  have hinter_card : ∀ m : ℕ,
      (interSet m).card ≤
        ∑ a ∈ distLayer G v (m + 1), (H.neighborFinset a ∩ distLayer G v m).card := fun m ↦
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
  have htopOut_card :
      topOutSet.card ≤
        ∑ a ∈ distLayer G v t, (H.neighborFinset a ∩ distLayer G v (t + 1)).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)
  -- Intra-layer ordered pairs helper
  let ordPairs (r : ℕ) : Finset (V × V) :=
    (distLayer G v r ×ˢ distLayer G v r).filter fun p ↦ H.Adj p.1 p.2
  have hordPairs_card : ∀ r : ℕ,
      (ordPairs r).card =
        ∑ a ∈ distLayer G v r, (H.neighborFinset a ∩ distLayer G v r).card := by
    intro r
    have hbij : ordPairs r =
        (distLayer G v r).biUnion
          (fun a ↦ (H.neighborFinset a ∩ distLayer G v r).image fun b ↦ (a, b)) := by
      ext ⟨a, b⟩
      simp [ordPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter,
        H.mem_neighborFinset, and_left_comm, and_assoc]
    rw [hbij, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun a _ ↦ Finset.card_image_of_injective _ fun _ _ h ↦ ?_
      exact (Prod.mk.inj h).2
    · intro a₁ _ a₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hintra_two_mul : ∀ r : ℕ,
      2 * (intraSet r).card ≤
        ∑ a ∈ distLayer G v r, (H.neighborFinset a ∩ distLayer G v r).card := by
    intro r
    rw [← hordPairs_card r]
    have hfib : ∀ e ∈ intraSet r,
        2 ≤ ((ordPairs r).filter (fun p ↦ s(p.1, p.2) = e)).card := by
      intro e he
      obtain ⟨_, x, hx, y, hy, rfl⟩ := Finset.mem_filter.mp he
      have hxy : H.Adj x y :=
        (H.mem_edgeSet).mp (H.mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
      have hne : (x, y) ≠ (y, x) := fun h ↦ H.ne_of_adj hxy (Prod.mk.inj h).1
      have hsub : ({(x, y), (y, x)} : Finset (V × V)) ⊆
          (ordPairs r).filter (fun p ↦ s(p.1, p.2) = s(x, y)) := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · simp [ordPairs, hx, hy, hxy]
        · simp [ordPairs, hx, hy, hxy.symm]
      exact (Finset.card_pair hne).symm.le.trans (Finset.card_le_card hsub)
    calc
      2 * (intraSet r).card = ∑ _e ∈ intraSet r, 2 := by simp [mul_comm]
      _ ≤ ∑ e ∈ intraSet r, ((ordPairs r).filter (fun p ↦ s(p.1, p.2) = e)).card :=
        Finset.sum_le_sum hfib
      _ = ((intraSet r).biUnion
            (fun e ↦ (ordPairs r).filter (fun p ↦ s(p.1, p.2) = e))).card := by
        rw [Finset.card_biUnion]
        intro e₁ _ e₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
      _ ≤ (ordPairs r).card := Finset.card_le_card fun p hp ↦ by
        rcases Finset.mem_biUnion.mp hp with ⟨_, _, hpf⟩
        exact (Finset.mem_filter.mp hpf).1
  -- Top layer (layer `t`) inequality in ℝ
  let mH (a : V) : ℕ := (H.neighborFinset a ∩ distLayer G v (t - 1)).card
  let q0 (a : V) : ℕ := (H.neighborFinset a ∩ distLayer G v t).card
  let qPlus (a : V) : ℕ := (H.neighborFinset a ∩ distLayer G v (t + 1)).card
  have hmH_le_W : ∀ a ∈ distLayer G v t, mH a ≤ walkWeight G v t a := by
    intro a ha
    have hsub : H.neighborFinset a ∩ distLayer G v (t - 1) ⊆
        G.neighborFinset a ∩ distLayer G v (t - 1) := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzH, hzL⟩
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a z).mpr
        (hHG ((H.mem_neighborFinset a z).mp hzH)), hzL⟩
    exact (Finset.card_le_card hsub).trans (card_pred_le_walkWeight G v ht ha)
  have hdegH_split : ∀ a ∈ distLayer G v t, mH a + q0 a + qPlus a ≤ j := by
    intro a _
    have hdisj₁ : Disjoint (H.neighborFinset a ∩ distLayer G v (t - 1))
        (H.neighborFinset a ∩ distLayer G v t) := by
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      have h₁ := mem_distLayer_iff.mp (Finset.mem_inter.mp hz₁).2
      have h₂ := mem_distLayer_iff.mp (Finset.mem_inter.mp hz₂).2
      rw [h₁] at h₂; norm_cast at h₂; omega
    have hdisj₂ : Disjoint
        ((H.neighborFinset a ∩ distLayer G v (t - 1)) ∪
          (H.neighborFinset a ∩ distLayer G v t))
        (H.neighborFinset a ∩ distLayer G v (t + 1)) := by
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      have h₃ := mem_distLayer_iff.mp (Finset.mem_inter.mp hz₂).2
      rcases Finset.mem_union.mp hz₁ with h | h
      · have h₁ := mem_distLayer_iff.mp (Finset.mem_inter.mp h).2
        rw [h₃] at h₁; norm_cast at h₁; omega
      · have h₂ := mem_distLayer_iff.mp (Finset.mem_inter.mp h).2
        rw [h₃] at h₂; norm_cast at h₂; omega
    have hsub : ((H.neighborFinset a ∩ distLayer G v (t - 1)) ∪
        (H.neighborFinset a ∩ distLayer G v t)) ∪
        (H.neighborFinset a ∩ distLayer G v (t + 1)) ⊆ H.neighborFinset a := by
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · rcases Finset.mem_union.mp h with h₁ | h₂
        · exact (Finset.mem_inter.mp h₁).1
        · exact (Finset.mem_inter.mp h₂).1
      · exact (Finset.mem_inter.mp h).1
    have hcard := (Finset.card_le_card hsub).trans
      ((H.card_neighborFinset_eq_degree a).trans_le (H.degree_le_maxDegree a))
    rw [Finset.card_union_of_disjoint hdisj₂, Finset.card_union_of_disjoint hdisj₁] at hcard
    exact hcard
  have hwsum_adj : ∀ a₁ ∈ distLayer G v t, ∀ a₂ ∈ distLayer G v t, H.Adj a₁ a₂ →
      j ≤ walkWeight G v t a₁ + walkWeight G v t a₂ := by
    intro a₁ ha₁ a₂ ha₂ hadj
    have hU_cov : U ⊆
        U.filter (fun u ↦ G.edist u a₁ ≤ ((t - 1 : ℕ) : ℕ∞)) ∪
          U.filter (fun u ↦ G.edist u a₂ ≤ ((t - 1 : ℕ) : ℕ∞)) := by
      intro u hu
      obtain ⟨z, hz, w, hw, hzw⟩ := hclq_dist u hu hadj
      simp only [Sym2.mem_iff] at hz hw
      rcases hz with rfl | rfl
      · exfalso
        rcases hw with rfl | rfl
        · have hd := mem_distLayer_iff.mp ha₁
          rw [hd] at hzw; norm_cast at hzw; omega
        · have hd := mem_distLayer_iff.mp ha₂
          rw [hd] at hzw; norm_cast at hzw; omega
      · rcases hw with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hzw⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hzw⟩)
    calc
      j = U.card := hU_card.symm
      _ ≤ (U.filter (fun u ↦ G.edist u a₁ ≤ ((t - 1 : ℕ) : ℕ∞))).card +
            (U.filter (fun u ↦ G.edist u a₂ ≤ ((t - 1 : ℕ) : ℕ∞))).card :=
        (Finset.card_le_card hU_cov).trans (Finset.card_union_le _ _)
      _ ≤ walkWeight G v t a₁ + walkWeight G v t a₂ :=
        add_le_add (card_reach_le_walkWeight G v U hU_sub t ht ha₁)
          (card_reach_le_walkWeight G v U hU_sub t ht ha₂)
  have hw_topOut : ∀ a ∈ distLayer G v t, 0 < qPlus a → j ≤ walkWeight G v t a := by
    intro a ha hqp
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hqp
    rcases Finset.mem_inter.mp hb with ⟨hbH, hbL⟩
    have hadj : H.Adj a b := (H.mem_neighborFinset a b).mp hbH
    have hU_cov : U ⊆ U.filter (fun u ↦ G.edist u a ≤ ((t - 1 : ℕ) : ℕ∞)) := by
      intro u hu
      obtain ⟨z, hz, w, hw, hzw⟩ := hclq_dist u hu hadj
      simp only [Sym2.mem_iff] at hz hw
      rcases hz with hzv | hzu
      · subst z
        exfalso
        rcases hw with hwa | hwb
        · subst w
          have hd := mem_distLayer_iff.mp ha
          rw [hd] at hzw; norm_cast at hzw; omega
        · subst w
          have hd := mem_distLayer_iff.mp hbL
          rw [hd] at hzw; norm_cast at hzw; omega
      · subst z
        rcases hw with hwa | hwb
        · subst w
          exact Finset.mem_filter.mpr ⟨hu, hzw⟩
        · subst w
          exfalso
          have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (hU_sub hu)
          have hvb : G.edist v b ≤ (t : ℕ∞) := by
            calc
              G.edist v b ≤ G.edist v u + G.edist u b := G.edist_triangle
              _ ≤ 1 + ((t - 1 : ℕ) : ℕ∞) := add_le_add (edist_eq_one_iff_adj.mpr hvu).le hzw
              _ = (t : ℕ∞) := by norm_cast; omega
          rw [mem_distLayer_iff.mp hbL] at hvb
          norm_cast at hvb
          omega
    calc
      j = U.card := hU_card.symm
      _ ≤ (U.filter (fun u ↦ G.edist u a ≤ ((t - 1 : ℕ) : ℕ∞))).card :=
        Finset.card_le_card hU_cov
      _ ≤ walkWeight G v t a := card_reach_le_walkWeight G v U hU_sub t ht ha
  let fWeight (a : V) : ℝ :=
    if mH a < j then
      (3 * (walkWeight G v t a : ℝ) - 2 * (mH a : ℝ)) / (2 * ((j : ℝ) - (mH a : ℝ)))
    else 0
  have hf_nonneg : ∀ a ∈ distLayer G v t, 0 ≤ fWeight a := by
    intro a ha
    dsimp only [fWeight]
    split_ifs with hlt
    · have hmW : (mH a : ℝ) ≤ (walkWeight G v t a : ℝ) := by exact_mod_cast hmH_le_W a ha
      have hltR : (mH a : ℝ) < (j : ℝ) := by exact_mod_cast hlt
      exact div_nonneg (by linarith) (by linarith)
    · exact le_rfl
  have hf_edge : ∀ p ∈ ordPairs t, 1 ≤ fWeight p.1 + fWeight p.2 := by
    rintro ⟨a₁, a₂⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hprod, hadj⟩
    rcases Finset.mem_product.mp hprod with ⟨ha₁, ha₂⟩
    have hq₁_pos : 1 ≤ q0 a₁ := Finset.card_pos.mpr
      ⟨a₂, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset a₁ a₂).mpr hadj, ha₂⟩⟩
    have hq₂_pos : 1 ≤ q0 a₂ := Finset.card_pos.mpr
      ⟨a₁, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset a₂ a₁).mpr hadj.symm, ha₁⟩⟩
    have hlt₁ : mH a₁ < j := by have := hdegH_split a₁ ha₁; omega
    have hlt₂ : mH a₂ < j := by have := hdegH_split a₂ ha₂; omega
    dsimp only [fWeight]
    simp only [hlt₁, hlt₂, ↓reduceIte]
    exact rational_top_layer_ineq (by exact_mod_cast hj_pos)
      (by exact_mod_cast hwsum_adj a₁ ha₁ a₂ ha₂ hadj)
      (Nat.cast_nonneg _) (by exact_mod_cast hmH_le_W a₁ ha₁) (by exact_mod_cast hlt₁)
      (Nat.cast_nonneg _) (by exact_mod_cast hmH_le_W a₂ ha₂) (by exact_mod_cast hlt₂)
  have hintra_t_real : ((intraSet t).card : ℝ) ≤
      ∑ a ∈ distLayer G v t, (q0 a : ℝ) * fWeight a := by
    have h2 : 2 * ((intraSet t).card : ℝ) ≤ ∑ p ∈ ordPairs t, (fWeight p.1 + fWeight p.2) := by
      have hfib : ∀ e ∈ intraSet t,
          (2 : ℝ) ≤ ∑ p ∈ (ordPairs t).filter (fun p ↦ s(p.1, p.2) = e),
            (fWeight p.1 + fWeight p.2) := by
        intro e he
        obtain ⟨_, x, hx, y, hy, rfl⟩ := Finset.mem_filter.mp he
        have hxy : H.Adj x y :=
          (H.mem_edgeSet).mp (H.mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
        have hne : (x, y) ≠ (y, x) := fun h ↦ H.ne_of_adj hxy (Prod.mk.inj h).1
        have hsub : ({(x, y), (y, x)} : Finset (V × V)) ⊆
            (ordPairs t).filter (fun p ↦ s(p.1, p.2) = s(x, y)) := by
          intro p hp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl
          · simp [ordPairs, hx, hy, hxy]
          · simp [ordPairs, hx, hy, hxy.symm]
        have hpair_ge : (2 : ℝ) ≤ ∑ p ∈ ({(x, y), (y, x)} : Finset (V × V)),
            (fWeight p.1 + fWeight p.2) := by
          rw [Finset.sum_pair hne]
          have h₁ := hf_edge (x, y) (by simp [ordPairs, hx, hy, hxy])
          have h₂ := hf_edge (y, x) (by simp [ordPairs, hx, hy, hxy.symm])
          linarith
        exact hpair_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦ by
          have hp_ord := (Finset.mem_filter.mp hp).1
          rcases Finset.mem_product.mp (Finset.mem_filter.mp hp_ord).1 with ⟨hp₁, hp₂⟩
          exact add_nonneg (hf_nonneg p.1 hp₁) (hf_nonneg p.2 hp₂))
      calc
        2 * ((intraSet t).card : ℝ) = ∑ _e ∈ intraSet t, (2 : ℝ) := by
          simp [mul_comm]
        _ ≤ ∑ e ∈ intraSet t, ∑ p ∈ (ordPairs t).filter (fun p ↦ s(p.1, p.2) = e),
              (fWeight p.1 + fWeight p.2) := Finset.sum_le_sum hfib
        _ = ∑ p ∈ (intraSet t).biUnion (fun e ↦ (ordPairs t).filter (fun p ↦ s(p.1, p.2) = e)),
              (fWeight p.1 + fWeight p.2) := by
          rw [Finset.sum_biUnion]
          intro e₁ _ e₂ _ hne
          simp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
        _ ≤ ∑ p ∈ ordPairs t, (fWeight p.1 + fWeight p.2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p hp _ ↦ ?_
          · rcases Finset.mem_biUnion.mp hp with ⟨_, _, hpf⟩
            exact (Finset.mem_filter.mp hpf).1
          · rcases Finset.mem_product.mp (Finset.mem_filter.mp hp).1 with ⟨hp₁, hp₂⟩
            exact add_nonneg (hf_nonneg p.1 hp₁) (hf_nonneg p.2 hp₂)
    have hsum_eq : ∑ p ∈ ordPairs t, (fWeight p.1 + fWeight p.2) =
        2 * ∑ a ∈ distLayer G v t, (q0 a : ℝ) * fWeight a := by
      rw [Finset.sum_add_distrib]
      have hfst : ∑ p ∈ ordPairs t, fWeight p.1 =
          ∑ a ∈ distLayer G v t, (q0 a : ℝ) * fWeight a := by
        have hbij : ordPairs t = (distLayer G v t).biUnion
            (fun a ↦ (H.neighborFinset a ∩ distLayer G v t).image fun b ↦ (a, b)) := by
          ext ⟨a, b⟩
          simp [ordPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter,
            H.mem_neighborFinset, and_left_comm, and_assoc]
        rw [hbij, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]
          simp [q0]
        · intro a₁ _ a₂ _ hne
          simp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      have hsnd : ∑ p ∈ ordPairs t, fWeight p.2 =
          ∑ b ∈ distLayer G v t, (q0 b : ℝ) * fWeight b := by
        have hbij : ordPairs t = (distLayer G v t).biUnion
            (fun b ↦ (H.neighborFinset b ∩ distLayer G v t).image fun a ↦ (a, b)) := by
          ext ⟨a, b⟩
          simp [ordPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter,
            H.mem_neighborFinset, adj_comm, and_left_comm, and_assoc]
        rw [hbij, Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
          simp [q0]
        · intro b₁ _ b₂ _ hne
          simp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp₁ hp₂
          rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).2.symm
      rw [hfst, hsnd, two_mul]
    linarith
  have htop_total :
      ((interSet (t - 1)).card : ℝ) + ((intraSet t).card : ℝ) + (topOutSet.card : ℝ) ≤
        (3 / 2 : ℝ) * ∑ a ∈ distLayer G v t, (walkWeight G v t a : ℝ) := by
    have hm_card : ((interSet (t - 1)).card : ℝ) ≤ ∑ a ∈ distLayer G v t, (mH a : ℝ) := by
      have h := hinter_card (t - 1)
      rw [Nat.sub_add_cancel ht] at h
      exact_mod_cast h
    have hqp_card : (topOutSet.card : ℝ) ≤ ∑ a ∈ distLayer G v t, (qPlus a : ℝ) := by
      exact_mod_cast htopOut_card
    have hper_vtx : ∀ a ∈ distLayer G v t,
        (mH a : ℝ) + (q0 a : ℝ) * fWeight a + (qPlus a : ℝ) ≤
          (3 / 2 : ℝ) * (walkWeight G v t a : ℝ) := by
      intro a ha
      have hsplit := hdegH_split a ha
      have hmW : (mH a : ℝ) ≤ (walkWeight G v t a : ℝ) := by exact_mod_cast hmH_le_W a ha
      by_cases hlt : mH a < j
      · have hqp_le : (qPlus a : ℝ) ≤ (qPlus a : ℝ) * fWeight a := by
          rcases Nat.eq_zero_or_pos (qPlus a) with h0 | hpos
          · simp [h0]
          · have hjW : (j : ℝ) ≤ (walkWeight G v t a : ℝ) := by
              exact_mod_cast hw_topOut a ha hpos
            have hf1 : 1 ≤ fWeight a := by
              dsimp only [fWeight]
              simp only [hlt, ↓reduceIte]
              have hltR : (mH a : ℝ) < (j : ℝ) := by exact_mod_cast hlt
              rw [le_div_iff₀ (by linarith)]
              linarith
            nlinarith [Nat.cast_nonneg (α := ℝ) (qPlus a)]
        have hq_sum : (q0 a : ℝ) + (qPlus a : ℝ) ≤ (j : ℝ) - (mH a : ℝ) := by
          have hsplitR : (mH a : ℝ) + (q0 a : ℝ) + (qPlus a : ℝ) ≤ (j : ℝ) := by
            exact_mod_cast hsplit
          linarith
        have hfeq : ((j : ℝ) - (mH a : ℝ)) * fWeight a =
            (3 / 2 : ℝ) * (walkWeight G v t a : ℝ) - (mH a : ℝ) := by
          dsimp only [fWeight]
          simp only [hlt, ↓reduceIte]
          have hltR : (mH a : ℝ) < (j : ℝ) := by exact_mod_cast hlt
          have hne : (2 : ℝ) * ((j : ℝ) - (mH a : ℝ)) ≠ 0 := by linarith
          field_simp [hne]
        have hfnn := hf_nonneg a ha
        calc
          (mH a : ℝ) + (q0 a : ℝ) * fWeight a + (qPlus a : ℝ) ≤
              (mH a : ℝ) + ((q0 a : ℝ) + (qPlus a : ℝ)) * fWeight a := by linarith
          _ ≤ (mH a : ℝ) + ((j : ℝ) - (mH a : ℝ)) * fWeight a := by
            nlinarith
          _ = (3 / 2 : ℝ) * (walkWeight G v t a : ℝ) := by linarith
      · have hm_eq : mH a = j := by omega
        have hq0_eq : q0 a = 0 := by omega
        have hqp_eq : qPlus a = 0 := by omega
        rw [hm_eq, hq0_eq, hqp_eq]
        push_cast
        rw [hm_eq] at hmW
        linarith
    calc
      ((interSet (t - 1)).card : ℝ) + ((intraSet t).card : ℝ) + (topOutSet.card : ℝ) ≤
          (∑ a ∈ distLayer G v t, (mH a : ℝ)) +
            (∑ a ∈ distLayer G v t, (q0 a : ℝ) * fWeight a) +
            (∑ a ∈ distLayer G v t, (qPlus a : ℝ)) :=
        add_le_add (add_le_add hm_card hintra_t_real) hqp_card
      _ = ∑ a ∈ distLayer G v t, ((mH a : ℝ) + (q0 a : ℝ) * fWeight a + (qPlus a : ℝ)) := by
        simp only [Finset.sum_add_distrib]
      _ ≤ ∑ a ∈ distLayer G v t, (3 / 2 : ℝ) * (walkWeight G v t a : ℝ) :=
        Finset.sum_le_sum hper_vtx
      _ = (3 / 2 : ℝ) * ∑ a ∈ distLayer G v t, (walkWeight G v t a : ℝ) := by
        rw [← Finset.mul_sum]
  -- Backward induction from `k = 0` (`m = t`) to `k = t - 1` (`m = 1`)
  have hback : ∀ k : ℕ, k ≤ t - 1 →
      (∑ r ∈ Finset.range k,
        (((interSet (t - 2 - r)).card : ℝ) + ((intraSet (t - 1 - r)).card : ℝ))) +
        (((interSet (t - 1)).card : ℝ) + ((intraSet t).card : ℝ) + (topOutSet.card : ℝ)) ≤
        (3 / 2 : ℝ) * (G.maxDegree : ℝ) ^ k *
          ∑ z ∈ distLayer G v (t - k), (walkWeight G v (t - k) z : ℝ) := by
    intro k hk
    induction k with
    | zero =>
      simpa using htop_total
    | succ k ih =>
      have hk_le : k ≤ t - 1 := by omega
      let m := t - (k + 1)
      have hm_pos : 1 ≤ m := by omega
      have htm : t - k = m + 1 := by omega
      have ht2 : t - 2 - k = m - 1 := by omega
      have ht1 : t - 1 - k = m := by omega
      rw [Finset.sum_range_succ, ht2, ht1]
      have hprev := ih hk_le
      rw [htm] at hprev
      have hinter_m : ((interSet (m - 1)).card : ℝ) ≤
          ∑ z ∈ distLayer G v m, (walkWeight G v m z : ℝ) := by
        have hc := hinter_card (m - 1)
        rw [Nat.sub_add_cancel hm_pos] at hc
        have hle_nat : (interSet (m - 1)).card ≤ ∑ z ∈ distLayer G v m, walkWeight G v m z := by
          refine hc.trans (Finset.sum_le_sum fun z hz ↦ ?_)
          have hsub : H.neighborFinset z ∩ distLayer G v (m - 1) ⊆
              G.neighborFinset z ∩ distLayer G v (m - 1) := by
            intro w hw
            rcases Finset.mem_inter.mp hw with ⟨hwH, hwL⟩
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr
              (hHG ((H.mem_neighborFinset z w).mp hwH)), hwL⟩
          exact (Finset.card_le_card hsub).trans (card_pred_le_walkWeight G v hm_pos hz)
        exact_mod_cast hle_nat
      have hintra_m : ((intraSet m).card : ℝ) ≤
          (1 / 2 : ℝ) * ∑ z ∈ distLayer G v m,
            (walkWeight G v m z : ℝ) * ((G.neighborFinset z ∩ distLayer G v m).card : ℝ) := by
        have hc : 2 * (intraSet m).card ≤
            ∑ z ∈ distLayer G v m,
              walkWeight G v m z * (G.neighborFinset z ∩ distLayer G v m).card := by
          refine (hintra_two_mul m).trans (Finset.sum_le_sum fun z hz ↦ ?_)
          have hsub : (H.neighborFinset z ∩ distLayer G v m).card ≤
              (G.neighborFinset z ∩ distLayer G v m).card := by
            refine Finset.card_le_card fun w hw ↦ ?_
            rcases Finset.mem_inter.mp hw with ⟨hwH, hwL⟩
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z w).mpr
              (hHG ((H.mem_neighborFinset z w).mp hwH)), hwL⟩
          have h1W : 1 ≤ walkWeight G v m z := one_le_walkWeight_of_mem G v m hz
          calc
            (H.neighborFinset z ∩ distLayer G v m).card ≤
                1 * (G.neighborFinset z ∩ distLayer G v m).card := by simpa using hsub
            _ ≤ walkWeight G v m z * (G.neighborFinset z ∩ distLayer G v m).card :=
              Nat.mul_le_mul_right _ h1W
        have hcR : (2 : ℝ) * ((intraSet m).card : ℝ) ≤
            ∑ z ∈ distLayer G v m,
              (walkWeight G v m z : ℝ) * ((G.neighborFinset z ∩ distLayer G v m).card : ℝ) := by
          exact_mod_cast hc
        linarith
      have hwalk_next : ∑ a ∈ distLayer G v (m + 1), (walkWeight G v (m + 1) a : ℝ) =
          ∑ z ∈ distLayer G v m,
            (walkWeight G v m z : ℝ) *
              ((G.neighborFinset z ∩ distLayer G v (m + 1)).card : ℝ) := by
        exact_mod_cast sum_walkWeight_succ G v m
      have hstep_vtx : ∀ z ∈ distLayer G v m,
          (walkWeight G v m z : ℝ) +
            (1 / 2 : ℝ) * ((walkWeight G v m z : ℝ) *
              ((G.neighborFinset z ∩ distLayer G v m).card : ℝ)) +
            (3 / 2 : ℝ) * (G.maxDegree : ℝ) ^ k * ((walkWeight G v m z : ℝ) *
              ((G.neighborFinset z ∩ distLayer G v (m + 1)).card : ℝ)) ≤
            (3 / 2 : ℝ) * (G.maxDegree : ℝ) ^ (k + 1) * (walkWeight G v m z : ℝ) := by
        intro z hz
        have hd_le := card_same_add_next_le_maxDegree_sub_one G v hm_pos hz
        have hdR : ((G.neighborFinset z ∩ distLayer G v m).card : ℝ) +
            ((G.neighborFinset z ∩ distLayer G v (m + 1)).card : ℝ) ≤
            (G.maxDegree : ℝ) - 1 := by
          have h1 : ((G.neighborFinset z ∩ distLayer G v m).card : ℝ) +
              ((G.neighborFinset z ∩ distLayer G v (m + 1)).card : ℝ) ≤
              ((G.maxDegree - 1 : ℕ) : ℝ) := by exact_mod_cast hd_le
          rw [Nat.cast_sub hΔ_pos] at h1
          simpa using h1
        have hpow_ge : (1 : ℝ) ≤ (G.maxDegree : ℝ) ^ k :=
          one_le_pow₀ (by exact_mod_cast hΔ_pos)
        have hW_nn : (0 : ℝ) ≤ (walkWeight G v m z : ℝ) := Nat.cast_nonneg _
        have hd0_nn : (0 : ℝ) ≤ ((G.neighborFinset z ∩ distLayer G v m).card : ℝ) :=
          Nat.cast_nonneg _
        have hcoef : (1 : ℝ) +
            (1 / 2 : ℝ) * ((G.neighborFinset z ∩ distLayer G v m).card : ℝ) +
            (3 / 2 : ℝ) * (G.maxDegree : ℝ) ^ k *
              ((G.neighborFinset z ∩ distLayer G v (m + 1)).card : ℝ) ≤
            (3 / 2 : ℝ) * (G.maxDegree : ℝ) ^ (k + 1) := by
          rw [pow_succ]
          nlinarith
        nlinarith
      calc
        ((∑ r ∈ Finset.range k,
          (((interSet (t - 2 - r)).card : ℝ) + ((intraSet (t - 1 - r)).card : ℝ))) +
          (((interSet (m - 1)).card : ℝ) + ((intraSet m).card : ℝ))) +
          (((interSet (t - 1)).card : ℝ) + ((intraSet t).card : ℝ) + (topOutSet.card : ℝ)) =
          (((interSet (m - 1)).card : ℝ) + ((intraSet m).card : ℝ)) +
            ((∑ r ∈ Finset.range k,
              (((interSet (t - 2 - r)).card : ℝ) + ((intraSet (t - 1 - r)).card : ℝ))) +
              (((interSet (t - 1)).card : ℝ) + ((intraSet t).card : ℝ) +
                (topOutSet.card : ℝ))) := by ring
        _ ≤ ((∑ z ∈ distLayer G v m, (walkWeight G v m z : ℝ)) +
              (1 / 2 : ℝ) * ∑ z ∈ distLayer G v m,
                (walkWeight G v m z : ℝ) *
                  ((G.neighborFinset z ∩ distLayer G v m).card : ℝ)) +
              (3 / 2 : ℝ) * (G.maxDegree : ℝ) ^ k *
                ∑ a ∈ distLayer G v (m + 1), (walkWeight G v (m + 1) a : ℝ) :=
          add_le_add (add_le_add hinter_m hintra_m) hprev
        _ = ∑ z ∈ distLayer G v m,
              ((walkWeight G v m z : ℝ) +
                (1 / 2 : ℝ) * ((walkWeight G v m z : ℝ) *
                  ((G.neighborFinset z ∩ distLayer G v m).card : ℝ)) +
                (3 / 2 : ℝ) * (G.maxDegree : ℝ) ^ k * ((walkWeight G v m z : ℝ) *
                  ((G.neighborFinset z ∩ distLayer G v (m + 1)).card : ℝ))) := by
          rw [hwalk_next, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
        _ ≤ ∑ z ∈ distLayer G v m,
              (3 / 2 : ℝ) * (G.maxDegree : ℝ) ^ (k + 1) * (walkWeight G v m z : ℝ) :=
          Finset.sum_le_sum hstep_vtx
        _ = (3 / 2 : ℝ) * (G.maxDegree : ℝ) ^ (k + 1) *
              ∑ z ∈ distLayer G v (t - (k + 1)), (walkWeight G v (t - (k + 1)) z : ℝ) := by
          rw [← Finset.mul_sum]
  -- Evaluate at `k = t - 1` (`t - k = 1`)
  have hfinal := hback (t - 1) le_rfl
  have ht_sub : t - (t - 1) = 1 := by omega
  rw [ht_sub] at hfinal
  have hW1_sum : ∑ z ∈ distLayer G v 1, (walkWeight G v 1 z : ℝ) ≤ (G.maxDegree : ℝ) := by
    have hsum_nat : ∑ z ∈ distLayer G v 1, walkWeight G v 1 z = (distLayer G v 1).card := by
      calc
        ∑ z ∈ distLayer G v 1, walkWeight G v 1 z = ∑ _z ∈ distLayer G v 1, 1 :=
          Finset.sum_congr rfl fun z hz ↦ walkWeight_one_of_mem G v hz
        _ = (distLayer G v 1).card := by simp
    have hcard1 : (distLayer G v 1).card ≤ G.maxDegree := by
      rw [distLayer_one, G.card_neighborFinset_eq_degree]
      exact G.degree_le_maxDegree v
    exact_mod_cast hsum_nat.trans_le hcard1
  -- Relate `H.edgeFinset.card` to the reversed sum in `hfinal`
  have hcov_card : (H.edgeFinset.card : ℝ) ≤
      (∑ r ∈ Finset.range (t - 1),
        (((interSet (t - 2 - r)).card : ℝ) + ((intraSet (t - 1 - r)).card : ℝ))) +
        (((interSet (t - 1)).card : ℝ) + ((intraSet t).card : ℝ) + (topOutSet.card : ℝ)) := by
    have hnat : H.edgeFinset.card ≤
        (∑ m ∈ Finset.range t, (interSet m).card) + topOutSet.card +
          (∑ m ∈ Finset.range t, (intraSet (m + 1)).card) := by
      calc
        H.edgeFinset.card ≤
            (((Finset.range t).biUnion interSet ∪ topOutSet) ∪
              (Finset.range t).biUnion (fun m ↦ intraSet (m + 1))).card :=
          Finset.card_le_card hedge_cov
        _ ≤ ((Finset.range t).biUnion interSet ∪ topOutSet).card +
              ((Finset.range t).biUnion (fun m ↦ intraSet (m + 1))).card :=
          Finset.card_union_le _ _
        _ ≤ ((Finset.range t).biUnion interSet).card + topOutSet.card +
              ((Finset.range t).biUnion (fun m ↦ intraSet (m + 1))).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (∑ m ∈ Finset.range t, (interSet m).card) + topOutSet.card +
              (∑ m ∈ Finset.range t, (intraSet (m + 1)).card) :=
          Nat.add_le_add (Nat.add_le_add_right Finset.card_biUnion_le _) Finset.card_biUnion_le
    have hcast : (H.edgeFinset.card : ℝ) ≤
        (∑ m ∈ Finset.range t, ((interSet m).card : ℝ)) + (topOutSet.card : ℝ) +
          (∑ m ∈ Finset.range t, ((intraSet (m + 1)).card : ℝ)) := by
      exact_mod_cast hnat
    obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le' ht
    simp only [Nat.add_sub_cancel] at hcast ⊢
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at hcast
    have hrev : ∑ m ∈ Finset.range t', (((interSet m).card : ℝ) + ((intraSet (m + 1)).card : ℝ)) =
        ∑ r ∈ Finset.range t',
          (((interSet (t' + 1 - 2 - r)).card : ℝ) + ((intraSet (t' - r)).card : ℝ)) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hlt : r < t' := Finset.mem_range.mp hr
      have h1 : t' - 1 - r = t' + 1 - 2 - r := by omega
      have h2 : t' + 1 - 2 - r + 1 = t' - r := by omega
      rw [h1, h2]
    rw [Finset.sum_add_distrib] at hrev
    linarith
  have hreal_bound : (s.card : ℝ) ≤ (3 / 2 : ℝ) * (G.maxDegree : ℝ) ^ t := by
    rw [hs_card]
    have hpow_eq : (G.maxDegree : ℝ) ^ (t - 1) * (G.maxDegree : ℝ) = (G.maxDegree : ℝ) ^ t := by
      rw [← pow_succ, Nat.sub_add_cancel ht]
    have hmul : (3 / 2 : ℝ) * (G.maxDegree : ℝ) ^ (t - 1) *
        ∑ z ∈ distLayer G v 1, (walkWeight G v 1 z : ℝ) ≤
        (3 / 2 : ℝ) * (G.maxDegree : ℝ) ^ t := by
      have hnn : (0 : ℝ) ≤ (3 / 2 : ℝ) * (G.maxDegree : ℝ) ^ (t - 1) := by positivity
      calc
        (3 / 2 : ℝ) * (G.maxDegree : ℝ) ^ (t - 1) *
            ∑ z ∈ distLayer G v 1, (walkWeight G v 1 z : ℝ) ≤
            (3 / 2 : ℝ) * (G.maxDegree : ℝ) ^ (t - 1) * (G.maxDegree : ℝ) :=
          mul_le_mul_of_nonneg_left hW1_sum hnn
        _ = (3 / 2 : ℝ) * (G.maxDegree : ℝ) ^ t := by rw [mul_assoc, hpow_eq]
    exact (hcov_card.trans hfinal).trans hmul
  have htwo_real : ((2 * s.card : ℕ) : ℝ) ≤ ((3 * G.maxDegree ^ t : ℕ) : ℝ) := by
    push_cast
    linarith
  exact Nat.cast_le.mp htwo_real

end CliqueBound

end SimpleGraph
