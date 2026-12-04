module

public import PaperLib.Combinatorics.SimpleGraph.Spanner.Basic
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Mathlib.Combinatorics.SimpleGraph.Metric

import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Closed Metric Balls, $r$-Nets, and Local Closed-Walk Spectral Inequalities

This module defines induced closed extended-distance $r$-ball subgraphs $G_r(v)$ (on
`SimpleGraph.metricBallFinset`) and metric $r$-nets on finite simple graphs, proves the
$\lfloor (n + r)/(r + 1) \rfloor$ net-size bound on connected graphs, establishes the net-deletion
spectral radius contraction $\rho(G[V \setminus S])^{2r} \le \rho(G)^{2r} - 1$, and bounds even
spectral moments $\sum_i \lambda_i(G)^{2r}$ by local ball spectral radii.

## Main definitions

- `PaperLib.SimpleGraph.ballSubgraph`, `PaperLib.SimpleGraph.IsMetricNet`.

## Main results

- `PaperLib.SimpleGraph.Connected.mem_metricBallFinset_iff_dist_le`.
- `PaperLib.SimpleGraph.Connected.exists_isMetricNet_card_le`,
  `PaperLib.SimpleGraph.Connected.exists_isMetricNet_card_le_ceil`.
- `PaperLib.SimpleGraph.adjSpectralRadius_induce_sdiff_pow_le`.
- `PaperLib.SimpleGraph.dotProduct_adjMatrix_pow_two_mul_le`,
  `PaperLib.SimpleGraph.mem_metricBallFinset_of_mem_support_closed_walk`,
  `PaperLib.SimpleGraph.sum_adjEigenvalues_pow_two_mul_le`.

## References

- M. Haiman, C. Schildkraut, S. Zhang, and Y. Zhao, "Graphs with high second eigenvalue
  multiplicity," *Bull. Lond. Math. Soc.* 54 (2022), no. 5, 1630–1652,
  `doi:10.1112/blms.12647`.
- A. Nilli, "On the second eigenvalue of a graph," *Discrete Math.* 91 (1991), no. 2, 207–210,
  `doi:10.1016/0012-365x(91)90112-f`.
- S. Hoory, N. Linial, and A. Wigderson, "Expander graphs and their applications," *Bull. Amer.
  Math. Soc. (N.S.)* 43 (2006), no. 4, 439–561, `doi:10.1090/s0273-0979-06-01126-8`.
- A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2011,
  `doi:10.1007/978-1-4614-1939-6`.
-/

public section

open Finset Fintype Matrix _root_.SimpleGraph _root_.SimpleGraph.Walk

namespace PaperLib.SimpleGraph

/-! ### 1. Induced $r$-Ball Subgraphs $G_r(v)$ and $r$-Nets -/

section MetricBallsAndNets

/-- On a connected graph, membership in `G.metricBallFinset v r` agrees with `G.dist v u ≤ r`. -/
theorem Connected.mem_metricBallFinset_iff_dist_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {r : ℕ} {v u : V} :
    u ∈ G.metricBallFinset v r ↔ G.dist v u ≤ r := by
  rw [mem_metricBallFinset_iff, ← (hG v u).coe_dist_eq_edist]
  exact_mod_cast Iff.rfl

/-- The $r$-neighborhood subgraph $G_r(v)$ induced by `G.metricBallFinset v r`. -/
@[expose] noncomputable def ballSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (v : V) : SimpleGraph (G.metricBallFinset v r) :=
  G.induce (G.metricBallFinset v r : Set V)

@[simp, grind =]
theorem ballSubgraph_adj {V : Type*} [Fintype V] {G : SimpleGraph V} {r : ℕ} {v : V}
    (x y : G.metricBallFinset v r) :
    (ballSubgraph G r v).Adj x y ↔ G.Adj x.1 y.1 :=
  Iff.rfl

/-- Decidable adjacency on `ballSubgraph G r v`. -/
instance instDecidableRelBallSubgraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) (v : V) : DecidableRel (ballSubgraph G r v).Adj :=
  fun x y ↦ by unfold ballSubgraph; infer_instance

/-- `S : Finset V` is an *$r$-net* in `G` if every vertex of `G` lies within extended graph distance
`r` of some vertex in `S`. -/
def IsMetricNet {V : Type*} (G : SimpleGraph V) (r : ℕ) (S : Finset V) : Prop :=
  ∀ u : V, ∃ s ∈ S, G.edist u s ≤ (r : ℕ∞)

@[grind =]
theorem isMetricNet_iff {V : Type*} {G : SimpleGraph V} {r : ℕ} {S : Finset V} :
    IsMetricNet G r S ↔ ∀ u : V, ∃ s ∈ S, G.edist u s ≤ (r : ℕ∞) :=
  Iff.rfl

/-- Adding edges preserves $r$-nets: if `T ≤ G` and `S` is an $r$-net of `T`, then `S` is an
$r$-net of `G`. -/
theorem IsMetricNet.mono_graph {V : Type*} {T G : SimpleGraph V} (hTG : T ≤ G) {r : ℕ}
    {S : Finset V} (hS : IsMetricNet T r S) :
    IsMetricNet G r S := by
  intro u
  obtain ⟨s, hs, hdist⟩ := hS u
  exact ⟨s, hs, (edist_anti hTG).trans hdist⟩

/-- Enlarging the vertex subset preserves `IsMetricNet`. -/
theorem IsMetricNet.mono_set {V : Type*} {G : SimpleGraph V} {r : ℕ} {S S' : Finset V}
    (hsub : S ⊆ S') (hS : IsMetricNet G r S) :
    IsMetricNet G r S' := by
  intro u
  obtain ⟨s, hs, hdist⟩ := hS u
  exact ⟨s, hsub hs, hdist⟩

end MetricBallsAndNets

/-! ### 2. Small $r$-Nets in Connected Graphs (Lemma 4.2) -/

section SmallDominatingNet

private lemma walk_support_prefix_append {V : Type*} {G : SimpleGraph V} :
    ∀ {x y z : V} (a : G.Walk x y) (b : G.Walk y z), a.support <+: (a.append b).support
  | _, _, _, .nil, b => ⟨b.support.tail, b.cons_tail_support⟩
  | _, _, _, .cons _ a, b => by simp [walk_support_prefix_append a b]

/-- Strong-induction core on trees: every finite tree on `n ≥ 1` vertices admits an $r$-net of
cardinality at most `(n + r) / (r + 1)` (`r ≥ 1`). -/
private lemma tree_path_tail_disjoint_component {V : Type*}
    {T : SimpleGraph V} (hT : T.IsTree) {w u v : V} (hw_ne_u : w ≠ u)
    {p₁ : T.Walk w u} {p₂ : T.Walk u v}
    {p_all : T.Walk w v} (hp_path : p_all.IsPath) (hp_decomp : p₁.append p₂ = p_all)
    {z : V} (hz_p2 : z ∈ p₂.support) :
    ¬ ∃ hz : z ∈ ({u}ᶜ : Set V),
      (T.induce ({u}ᶜ : Set V)).Reachable ⟨w, hw_ne_u⟩ ⟨z, hz⟩ := by
  classical
  rintro ⟨hz_ne_u, hreach_z⟩
  obtain ⟨q₀, hq₀_path, _⟩ := hreach_z.exists_path_of_dist
  let emb₀ := Embedding.induce (G := T) ({u}ᶜ : Set V)
  let q : T.Walk w z := q₀.map emb₀.toHom
  have hq_sup : q.support = q₀.support.map emb₀.toHom := Walk.support_map emb₀.toHom q₀
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, hq_sup]
    exact hq₀_path.support_nodup.map emb₀.injective
  have hu_not_q : u ∉ q.support := by
    rw [hq_sup, List.mem_map]
    rintro ⟨⟨y, hy⟩, _, heq⟩
    exact hy heq
  let p' : T.Walk w z := p₁.append (p₂.takeUntil z hz_p2)
  have hp'_prefix : p'.support <+: p_all.support := by
    have heq_p : p'.append (p₂.dropUntil z hz_p2) = p_all := by
      dsimp only [p']
      rw [← Walk.append_assoc, p₂.take_spec hz_p2, hp_decomp]
    rw [← heq_p]
    exact walk_support_prefix_append p' _
  have hp'_path : p'.IsPath := Walk.IsPath.mk' (hp'_prefix.nodup hp_path.support_nodup)
  have hu_in_p' : u ∈ p'.support :=
    (walk_support_prefix_append p₁ (p₂.takeUntil z hz_p2)).subset p₁.end_mem_support
  have hpath_eq : (⟨q, hq_path⟩ : T.Path w z) = ⟨p', hp'_path⟩ :=
    (hT.isAcyclic.subsingleton_path _ _).elim _ _
  have hwalk_eq : q = p' := congrArg Subtype.val hpath_eq
  exact hu_not_q (hwalk_eq ▸ hu_in_p')

private theorem exists_isMetricNet_card_le_of_isTree_aux.{u} {r : ℕ} (hr : 1 ≤ r) :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] [Nonempty V], Fintype.card V = n →
      ∀ (T : SimpleGraph V), T.IsTree →
        ∃ S : Finset V, IsMetricNet T r S ∧ #S ≤ (n + r) / (r + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ hV_ne hn T hT
    classical
    have hn_pos : 1 ≤ n := by rw [← hn]; exact Fintype.card_pos
    let w : V := Classical.arbitrary V
    obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image univ (T.dist w) univ_nonempty
    set D : ℕ := T.dist w v
    by_cases hDr : D ≤ r
    · refine ⟨{w}, fun x ↦ ⟨w, mem_singleton_self w, ?_⟩, ?_⟩
      · rw [_root_.SimpleGraph.edist_comm, ← (hT.connected w x).coe_dist_eq_edist]
        exact_mod_cast (hv_max x (mem_univ x)).trans hDr
      · rw [card_singleton]
        have h1 : r + 1 ≤ n + r := by omega
        calc
          1 = (r + 1) / (r + 1) := (Nat.div_self (by omega)).symm
          _ ≤ (n + r) / (r + 1) := Nat.div_le_div_right h1
    · push Not at hDr
      obtain ⟨p, hp_path, hp_len⟩ := hT.connected.exists_path_of_dist w v
      have hp_len_D : p.length = D := hp_len
      set k : ℕ := D - r
      have hk_pos : 1 ≤ k := by omega
      have hk_lt_D : k < D := by omega
      have hk_le_len : k ≤ p.length := by omega
      set u : V := p.getVert k
      have hu_mem : u ∈ p.support := p.getVert_mem_support k
      set p₁ : T.Walk w u := p.takeUntil u hu_mem
      set p₂ : T.Walk u v := p.dropUntil u hu_mem
      have hp_decomp : p₁.append p₂ = p := p.take_spec hu_mem
      have hp₁_path : p₁.IsPath := hp_path.takeUntil hu_mem
      have hp₂_path : p₂.IsPath := hp_path.dropUntil hu_mem
      have hp₁_len : p₁.length = k := by
        have hget : p.getVert p₁.length = p.getVert k := p.getVert_length_takeUntil hu_mem
        exact hp_path.getVert_injOn (p.length_takeUntil_le_length hu_mem) hk_le_len hget
      have hp₂_len : p₂.length = r := by
        have hsum : p₁.length + p₂.length = D := by
          rw [← Walk.length_append, hp_decomp, hp_len_D]
        omega
      have hw_ne_u : w ≠ u := by
        intro hwu
        have h0 : p.getVert 0 = p.getVert k := by simp [u, hwu]
        have hk0 : 0 = k := hp_path.getVert_injOn (Nat.zero_le _) hk_le_len h0
        omega
      -- Component of w in T - u
      let U_not : Set V := ({u}ᶜ : Set V)
      let H₀ : SimpleGraph U_not := T.induce U_not
      let w₀ : U_not := ⟨w, hw_ne_u⟩
      let C_fin : Finset V := univ.filter fun x ↦ ∃ hx : x ∈ U_not, H₀.Reachable w₀ ⟨x, hx⟩
      have hw_mem_C : w ∈ C_fin := by
        simp only [C_fin, mem_filter, mem_univ, true_and]
        exact ⟨hw_ne_u, Reachable.refl w₀⟩
      -- Disjointness of C_fin from p₂.support
      have hp₂_disj_C : ∀ z ∈ p₂.support, z ∉ C_fin := by
        intro z hz_p2 hz_C
        simp only [C_fin, mem_filter, mem_univ, true_and] at hz_C
        exact tree_path_tail_disjoint_component hT hw_ne_u hp_path hp_decomp hz_p2 hz_C
      -- Cardinality bound #C_fin + (r + 1) ≤ n
      let P₂_fin : Finset V := p₂.support.toFinset
      have hP₂_card : #P₂_fin = r + 1 := by
        rw [List.toFinset_card_of_nodup hp₂_path.support_nodup, Walk.length_support, hp₂_len]
      have hdisj_CP : Disjoint C_fin P₂_fin := by
        rw [Finset.disjoint_right]
        intro z hzP
        exact hp₂_disj_C z (List.mem_toFinset.mp hzP)
      have hcard_sum : #C_fin + (r + 1) ≤ n := by
        rw [← hP₂_card, ← Finset.card_union_of_disjoint hdisj_CP, ← hn]
        exact Finset.card_le_univ _
      have hcard_C_lt : #C_fin < n := by omega
      -- Induced tree T' on C_fin
      let T' : SimpleGraph {x : V // x ∈ C_fin} := T.induce (C_fin : Set V)
      have _ : Nonempty {x : V // x ∈ C_fin} := ⟨⟨w, hw_mem_C⟩⟩
      have hT'_conn : T'.Connected := by
        refine ⟨fun a b ↦ ?_⟩
        suffices h_from_w : ∀ c : {x : V // x ∈ C_fin}, T'.Reachable ⟨w, hw_mem_C⟩ c from
          (h_from_w a).symm.trans (h_from_w b)
        intro ⟨c, hc⟩
        have hc' := hc
        simp only [C_fin, mem_filter, mem_univ, true_and] at hc'
        obtain ⟨hc_ne_u, ⟨q₀⟩⟩ := hc'
        let emb₀ := Embedding.induce (G := T) U_not
        let q_wc : T.Walk w c := q₀.map emb₀.toHom
        have hq_wc_sup : q_wc.support = q₀.support.map emb₀.toHom :=
          Walk.support_map emb₀.toHom q₀
        have hq_sub_C : ∀ z ∈ q_wc.support, z ∈ (C_fin : Set V) := by
          intro z hz
          rw [hq_wc_sup, List.mem_map] at hz
          obtain ⟨z₀, hz₀_mem, rfl⟩ := hz
          simp only [mem_coe, C_fin, mem_filter, mem_univ, true_and]
          exact ⟨z₀.2, ⟨q₀.takeUntil z₀ hz₀_mem⟩⟩
        exact ⟨q_wc.induce (C_fin : Set V) hq_sub_C⟩
      have hT'_tree : T'.IsTree := ⟨hT'_conn, hT.isAcyclic.induce (C_fin : Set V)⟩
      have hcard_T' : Fintype.card {x : V // x ∈ C_fin} = #C_fin := Fintype.card_coe C_fin
      obtain ⟨S', hS'_net, hS'_card⟩ := ih #C_fin hcard_C_lt hcard_T' T' hT'_tree
      let S : Finset V := insert u (S'.map ⟨Subtype.val, Subtype.val_injective⟩)
      refine ⟨S, ?_, ?_⟩
      · intro y
        by_cases hyC : y ∈ C_fin
        · obtain ⟨s', hs', hdist'⟩ := hS'_net ⟨y, hyC⟩
          refine ⟨s'.1, mem_insert_of_mem (mem_map.mpr ⟨s', hs', rfl⟩), ?_⟩
          have hhom := (Embedding.induce (G := T) (C_fin : Set V)).toHom.edist_le ⟨y, hyC⟩ s'
          exact hhom.trans hdist'
        · refine ⟨u, mem_insert_self u _, ?_⟩
          by_cases hyu : y = u
          · subst hyu; simp
          · obtain ⟨q_wy, hq_wy_path, hq_wy_len⟩ := hT.connected.exists_path_of_dist w y
            have hu_in_q : u ∈ q_wy.support := by
              by_contra hu_not
              have hsub_u : ∀ z ∈ q_wy.support, z ∈ ({u}ᶜ : Set V) :=
                fun z hz hzu ↦ hu_not ((Set.mem_singleton_iff.mp hzu) ▸ hz)
              have hreach_H₀ : H₀.Reachable w₀ ⟨y, hyu⟩ :=
                ⟨q_wy.induce U_not hsub_u⟩
              exact hyC (mem_filter.mpr ⟨mem_univ y, ⟨hyu, hreach_H₀⟩⟩)
            let q₁ : T.Walk w u := q_wy.takeUntil u hu_in_q
            let q₂ : T.Walk u y := q_wy.dropUntil u hu_in_q
            have hq₁_path : q₁.IsPath := hq_wy_path.takeUntil hu_in_q
            have hq₁_eq_p₁ : (⟨q₁, hq₁_path⟩ : T.Path w u) = ⟨p₁, hp₁_path⟩ :=
              (hT.isAcyclic.subsingleton_path _ _).elim _ _
            have hq₁_len : q₁.length = k :=
              (congrArg (fun P : T.Path w u ↦ P.1.length) hq₁_eq_p₁).trans hp₁_len
            have hsum_q : q₁.length + q₂.length ≤ D := by
              rw [← Walk.length_append, q_wy.take_spec hu_in_q, hq_wy_len]
              exact hv_max y (mem_univ y)
            have hq₂_len : q₂.length ≤ r := by omega
            calc
              T.edist y u ≤ q₂.reverse.length := T.edist_le q₂.reverse
              _ = (q₂.length : ℕ∞) := by rw [Walk.length_reverse]
              _ ≤ (r : ℕ∞) := by exact_mod_cast hq₂_len
      · calc
          #S ≤ #(S'.map ⟨Subtype.val, Subtype.val_injective⟩) + 1 := Finset.card_insert_le _ _
          _ = #S' + 1 := by rw [Finset.card_map]
          _ ≤ (#C_fin + r) / (r + 1) + 1 := Nat.add_le_add_right hS'_card 1
          _ = (#C_fin + r + (r + 1)) / (r + 1) :=
            (Nat.add_div_right (#C_fin + r) (by omega : 0 < r + 1)).symm
          _ ≤ (n + r) / (r + 1) := Nat.div_le_div_right (by omega)

/-- **Small $r$-net existence in connected graphs**: for every positive integer `r` and every
nonempty finite connected graph `G` on `n = Fintype.card V` vertices, `G` admits an $r$-net `S` of
size at most `(n + r) / (r + 1) = ⌈n / (r + 1)⌉`. -/
theorem Connected.exists_isMetricNet_card_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {r : ℕ} (hr : 1 ≤ r) :
    ∃ S : Finset V, IsMetricNet G r S ∧ #S ≤ (Fintype.card V + r) / (r + 1) := by
  have _ : Nonempty V := hG.nonempty
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  obtain ⟨S, hS_net, hS_card⟩ :=
    exists_isMetricNet_card_le_of_isTree_aux hr (Fintype.card V) rfl T hT
  exact ⟨S, IsMetricNet.mono_graph hTG hS_net, hS_card⟩

/-- Ceiling formulation of `Connected.exists_isMetricNet_card_le`: `#S ≤ ⌈n / (r + 1)⌉₊`. -/
theorem Connected.exists_isMetricNet_card_le_ceil {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {r : ℕ} (hr : 1 ≤ r) :
    ∃ S : Finset V,
      IsMetricNet G r S ∧ #S ≤ Nat.ceil ((Fintype.card V : ℝ) / ((r : ℝ) + 1)) := by
  obtain ⟨S, hS, hcard⟩ := Connected.exists_isMetricNet_card_le hG hr
  refine ⟨S, hS, hcard.trans ?_⟩
  set c : ℕ := Nat.ceil ((Fintype.card V : ℝ) / ((r : ℝ) + 1))
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hle_mul : (Fintype.card V : ℝ) ≤ (c : ℝ) * ((r : ℝ) + 1) :=
    (div_le_iff₀ hr1_pos).mp (Nat.le_ceil _)
  have hnat_mul : Fintype.card V ≤ c * (r + 1) := by exact_mod_cast hle_mul
  have hlt : Fintype.card V + r < (c + 1) * (r + 1) := by
    calc
      Fintype.card V + r ≤ c * (r + 1) + r := Nat.add_le_add_right hnat_mul r
      _ < c * (r + 1) + (r + 1) := by omega
      _ = (c + 1) * (r + 1) := by ring
  exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr hlt)

end SmallDominatingNet

/-! ### 3. Spectral Trace and Even-Power Rayleigh Bounds -/

section SpectralPowerHelpers

private lemma adjMatrix_pow_eq_unitary_conj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    let hA := G.isHermitian_adjMatrix_real
    let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
    G.adjMatrix ℝ ^ k = U * (diagonal hA.eigenvalues ^ k) * star U := by
  intro hA U
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hAU : G.adjMatrix ℝ * U = U * diagonal hA.eigenvalues := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hcol := congrFun (hA.mulVec_eigenvectorBasis j) i
    simpa [U, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using hcol
  have hAkU : ∀ m : ℕ, G.adjMatrix ℝ ^ m * U = U * (diagonal hA.eigenvalues ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
        rw [pow_succ', Matrix.mul_assoc, ihm, ← Matrix.mul_assoc, hAU, Matrix.mul_assoc,
          ← pow_succ']
  calc
    G.adjMatrix ℝ ^ k = G.adjMatrix ℝ ^ k * (U * star U) := by rw [hU_mul_star, Matrix.mul_one]
    _ = (G.adjMatrix ℝ ^ k * U) * star U := by rw [Matrix.mul_assoc]
    _ = U * (diagonal hA.eigenvalues ^ k) * star U := by rw [hAkU k]

/-- Even-power Rayleigh quotient upper bound: for every finite graph `G`, natural number `r`, and
vector `z : V → ℝ`, `z ⬝ᵥ (A_G^{2r} *ᵥ z) ≤ ρ(G)^{2r} * (z ⬝ᵥ z)`. -/
theorem dotProduct_adjMatrix_pow_two_mul_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (z : V → ℝ) :
    z ⬝ᵥ ((G.adjMatrix ℝ ^ (2 * r)) *ᵥ z) ≤ G.adjSpectralRadius ^ (2 * r) * (z ⬝ᵥ z) := by
  let hA := G.isHermitian_adjMatrix_real
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  have hU_mul_star : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hstar_U : star U = Uᵀ := by ext i j; rfl
  let c : V → ℝ := star U *ᵥ z
  have hc_norm : ∑ i : V, c i ^ 2 = z ⬝ᵥ z := by
    have hdot : c ⬝ᵥ c = z ⬝ᵥ z := by
      dsimp [c]
      rw [Matrix.dotProduct_mulVec, hstar_U, Matrix.vecMul_transpose, ← hstar_U,
        Matrix.mulVec_mulVec, hU_mul_star, Matrix.one_mulVec]
    simpa [dotProduct, sq] using hdot
  have hquad : z ⬝ᵥ ((G.adjMatrix ℝ ^ (2 * r)) *ᵥ z) =
      ∑ i : V, hA.eigenvalues i ^ (2 * r) * c i ^ 2 := by
    rw [adjMatrix_pow_eq_unitary_conj G (2 * r), Matrix.diagonal_pow]
    have hmul : (U * diagonal (hA.eigenvalues ^ (2 * r)) * star U) *ᵥ z =
        U *ᵥ (diagonal (hA.eigenvalues ^ (2 * r)) *ᵥ c) := by
      dsimp [c, U, hA]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hmul, Matrix.dotProduct_mulVec]
    have hvec : z ᵥ* U = c := by
      dsimp [c]
      rw [hstar_U, Matrix.mulVec_transpose]
    rw [hvec]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.pow_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hquad, ← hc_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have habs : |hA.eigenvalues i| ≤ G.adjSpectralRadius := by
    rw [adjSpectralRadius_def]
    exact (G.isSymm_adjMatrix (α := ℝ)).abs_eigenvalue_le_realSpectralRadius i
  have hpow_le : hA.eigenvalues i ^ (2 * r) ≤ G.adjSpectralRadius ^ (2 * r) := by
    have heven : hA.eigenvalues i ^ (2 * r) = |hA.eigenvalues i| ^ (2 * r) := by
      rw [pow_mul, pow_mul, sq_abs]
    rw [heven]
    exact pow_le_pow_left₀ (abs_nonneg _) habs (2 * r)
  exact mul_le_mul_of_nonneg_right hpow_le (sq_nonneg (c i))


end SpectralPowerHelpers

/-! ### 4. Spectral Radius Drop After Deleting an $r$-Net (Lemma 4.3) -/

section ReduceEigen

private def edgeHopWalk {V : Type*} {G : SimpleGraph V} {u z : V} (hadj : G.Adj u z) :
    ℕ → G.Walk u u
  | 0 => .nil
  | m + 1 => .cons hadj (.cons hadj.symm (edgeHopWalk hadj m))

private lemma walk_map_induce_inj {V : Type*} {G : SimpleGraph V} {s : Set V} :
    ∀ {u w : s} {p₁ p₂ : (G.induce s).Walk u w},
      p₁.map (Embedding.induce s).toHom = p₂.map (Embedding.induce s).toHom → p₁ = p₂
  | _, _, .nil, .nil, _ => rfl
  | _, _, .nil, .cons _ _, h => by nomatch h
  | _, _, .cons _ _, .nil, h => by nomatch h
  | _, _, .cons (v := b₁) h₁ p₁, .cons (v := b₂) _ p₂, h => by
      simp only [Walk.map_cons, Walk.cons.injEq] at h
      obtain ⟨hb_val, hrest⟩ := h
      have hb : b₁ = b₂ := Subtype.ext hb_val
      subst hb
      simp only [heq_eq_eq] at hrest
      exact congrArg (Walk.cons h₁) (walk_map_induce_inj hrest)

private lemma length_edgeHopWalk {V : Type*} {G : SimpleGraph V} {u z : V} (hadj : G.Adj u z)
    (m : ℕ) : (edgeHopWalk hadj m).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ihm =>
      simp only [edgeHopWalk, Walk.length_cons, ihm]
      omega

private lemma induced_closed_walks_lt_of_isMetricNet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} {S : Finset V} (hS : IsMetricNet G r S)
    (u : ((univ \ S : Finset V) : Set V)) :
    ((G.induce ((univ \ S : Finset V) : Set V)).adjMatrix ℝ ^ (2 * r)) u u + 1 ≤
      (G.adjMatrix ℝ ^ (2 * r)) u.1 u.1 := by
  let W : Set V := ((univ \ S : Finset V) : Set V)
  let H : SimpleGraph W := G.induce W
  let embW := Embedding.induce (G := G) W
  let toGWalk : {p : H.Walk u u | p.length = 2 * r} → {q : G.Walk u.1 u.1 | q.length = 2 * r} :=
    fun p ↦ ⟨p.1.map embW.toHom, show (p.1.map embW.toHom).length = 2 * r by
      rw [Walk.length_map]; exact p.2⟩
  have htoG_inj : Function.Injective toGWalk := fun p₁ p₂ heq ↦
    Subtype.ext (walk_map_induce_inj (congrArg Subtype.val heq))
  obtain ⟨s, hsS, hdist_us⟩ := hS u.1
  have hu_not_S : u.1 ∉ S := (mem_sdiff.mp u.2).2
  have hus_ne : u.1 ≠ s := fun heq ↦ hu_not_S (heq ▸ hsS)
  have hedist_ne_top : G.edist u.1 s ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hdist_us
  obtain ⟨p₀, hp₀_len_coe⟩ := G.exists_walk_of_edist_ne_top hedist_ne_top
  set d : ℕ := p₀.length
  have hd_le_r : d ≤ r := by
    have hle : (d : ℕ∞) ≤ (r : ℕ∞) := by dsimp [d]; rw [hp₀_len_coe]; exact hdist_us
    exact_mod_cast hle
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_zero : d = 0 := by omega
    have hed0 : G.edist u.1 s = 0 := by rw [← hp₀_len_coe]; exact_mod_cast hd_zero
    exact hus_ne (edist_eq_zero_iff.mp hed0)
  cases hp₀_cases : p₀ with
  | nil =>
      have : d = 0 := by simp [d, hp₀_cases]
      omega
  | @cons _ z _ hadj_uz _ =>
      let q_extra : G.Walk u.1 u.1 :=
        (p₀.append p₀.reverse).append (edgeHopWalk hadj_uz (r - d))
      have hq_len : q_extra.length = 2 * r := by
        simp only [q_extra, Walk.length_append, Walk.length_reverse, length_edgeHopWalk]
        change d + d + 2 * (r - d) = 2 * r
        omega
      have hs_in_q : s ∈ q_extra.support := by
        have hs_p₀ : s ∈ p₀.support := p₀.end_mem_support
        have hs_p₀_rev : s ∈ (p₀.append p₀.reverse).support :=
          (walk_support_prefix_append p₀ p₀.reverse).subset hs_p₀
        exact (walk_support_prefix_append _ _).subset hs_p₀_rev
      have hnot_in_range :
          (⟨q_extra, hq_len⟩ : {q : G.Walk u.1 u.1 | q.length = 2 * r}) ∉ Set.range toGWalk := by
        rintro ⟨pH, hpH_eq⟩
        have hwalk_eq : pH.1.map embW.toHom = q_extra := congrArg Subtype.val hpH_eq
        have hs_mem_map : s ∈ (pH.1.map embW.toHom).support := hwalk_eq ▸ hs_in_q
        rw [Walk.support_map, List.mem_map] at hs_mem_map
        obtain ⟨⟨_, hw'⟩, _, rfl⟩ := hs_mem_map
        exact (mem_sdiff.mp hw').2 hsS
      have hcard_lt :
          Fintype.card {p : H.Walk u u | p.length = 2 * r} <
            Fintype.card {q : G.Walk u.1 u.1 | q.length = 2 * r} := by
        let q₀ : {q : G.Walk u.1 u.1 | q.length = 2 * r} := ⟨q_extra, hq_len⟩
        have himg_ssub : univ.image toGWalk ⊂ univ := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun heq ↦ hnot_in_range ?_⟩
          have hmem : q₀ ∈ univ.image toGWalk := by rw [heq]; exact mem_univ q₀
          obtain ⟨pH, _, hpH_eq⟩ := mem_image.mp hmem
          exact ⟨pH, hpH_eq⟩
        calc
          Fintype.card {p : H.Walk u u | p.length = 2 * r} = #(univ.image toGWalk) :=
            (Finset.card_image_of_injective univ htoG_inj).symm
          _ < #univ := Finset.card_lt_card himg_ssub
          _ = Fintype.card {q : G.Walk u.1 u.1 | q.length = 2 * r} := rfl
      change (H.adjMatrix ℝ ^ (2 * r)) u u + 1 ≤ (G.adjMatrix ℝ ^ (2 * r)) u.1 u.1
      rw [H.adjMatrix_pow_apply_eq_card_walk (2 * r) u u,
        G.adjMatrix_pow_apply_eq_card_walk (2 * r) u.1 u.1]
      exact_mod_cast Nat.succ_le_of_lt hcard_lt

/-- **Spectral radius reduction after deleting an $r$-net**: let `r : ℕ` and let `S` be an $r$-net
in a finite graph `G`. If the vertex-deleted induced subgraph `H = G[univ \ S]` has at least one
vertex, then `H.adjSpectralRadius ^ (2 * r) ≤ G.adjSpectralRadius ^ (2 * r) - 1`. -/
theorem adjSpectralRadius_induce_sdiff_pow_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} {S : Finset V}
    (hS : IsMetricNet G r S) (hne : (univ \ S).Nonempty) :
    (G.induce ((univ \ S : Finset V) : Set V)).adjSpectralRadius ^ (2 * r) ≤
      G.adjSpectralRadius ^ (2 * r) - 1 := by
  set Uset : Finset V := univ \ S
  set W : Set V := (Uset : Set V)
  let H : SimpleGraph W := G.induce W
  have _ : Nonempty W := hne.to_subtype
  obtain ⟨x, hx_nonneg, hx_unit, hx_eig⟩ := H.exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hx_pow : ∀ m : ℕ, (H.adjMatrix ℝ ^ m) *ᵥ x = (H.adjSpectralRadius ^ m) • x := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul, hx_eig, smul_smul,
          ← pow_succ]
  have hH_rayleigh : x ⬝ᵥ ((H.adjMatrix ℝ ^ (2 * r)) *ᵥ x) = H.adjSpectralRadius ^ (2 * r) := by
    rw [hx_pow (2 * r), dotProduct_smul, smul_eq_mul, hx_unit, mul_one]
  let embW := Embedding.induce (G := G) W
  let toGWalk : ∀ (u w : W),
      {p : H.Walk u w | p.length = 2 * r} → {q : G.Walk u.1 w.1 | q.length = 2 * r} :=
    fun u w p ↦ ⟨p.1.map embW.toHom, (Walk.length_map embW.toHom p.1).trans p.2⟩
  have htoG_inj : ∀ u w : W, Function.Injective (toGWalk u w) := by
    intro u w p₁ p₂ heq
    exact Subtype.ext (walk_map_induce_inj (congrArg Subtype.val heq))
  have hentry_le : ∀ u w : W,
      (H.adjMatrix ℝ ^ (2 * r)) u w ≤ (G.adjMatrix ℝ ^ (2 * r)) u.1 w.1 := by
    intro u w
    rw [H.adjMatrix_pow_apply_eq_card_walk (2 * r) u w,
      G.adjMatrix_pow_apply_eq_card_walk (2 * r) u.1 w.1]
    exact_mod_cast Fintype.card_le_of_injective (toGWalk u w) (htoG_inj u w)
  have hdiag_lt : ∀ u : W,
      (H.adjMatrix ℝ ^ (2 * r)) u u + 1 ≤ (G.adjMatrix ℝ ^ (2 * r)) u.1 u.1 :=
    induced_closed_walks_lt_of_isMetricNet hS
  let y : V → ℝ := fun v ↦ if hv : v ∈ W then x ⟨v, hv⟩ else 0
  have hy_unit : y ⬝ᵥ y = 1 := by
    have hsum : (∑ v : V, y v * y v) = ∑ u : W, x u * x u := by
      symm
      refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
      · intro v hv
        have hv' : v ∉ W := fun hW ↦ hv ⟨⟨v, hW⟩, rfl⟩
        simp [y, hv']
      · intro u
        simp [y]
    simpa [dotProduct, hsum] using hx_unit
  have hquad_y_eq :
      y ⬝ᵥ ((G.adjMatrix ℝ ^ (2 * r)) *ᵥ y) =
        ∑ u : W, ∑ w : W, x u * ((G.adjMatrix ℝ ^ (2 * r)) u.1 w.1 * x w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    symm
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro v hv
      have hv' : v ∉ W := fun hW ↦ hv ⟨⟨v, hW⟩, rfl⟩
      simp [y, hv']
    · intro u
      refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
      · intro v' hv'
        have hv'' : v' ∉ W := fun hW ↦ hv' ⟨⟨v', hW⟩, rfl⟩
        simp [y, hv'']
      · intro w
        simp [y]
  have hquad_le :
      H.adjSpectralRadius ^ (2 * r) + 1 ≤ y ⬝ᵥ ((G.adjMatrix ℝ ^ (2 * r)) *ᵥ y) := by
    have hH_expand :
        H.adjSpectralRadius ^ (2 * r) + 1 =
          ∑ u : W, ∑ w : W,
            x u * (((H.adjMatrix ℝ ^ (2 * r)) u w + if u = w then 1 else 0) * x w) := by
      have h1 : (1 : ℝ) =
          ∑ u : W, ∑ w : W, x u * ((if u = w then (1 : ℝ) else 0) * x w) := by
        calc
          (1 : ℝ) = x ⬝ᵥ x := hx_unit.symm
          _ = ∑ u : W, ∑ w : W, x u * ((if u = w then (1 : ℝ) else 0) * x w) := by
            simp [dotProduct]
      calc
        H.adjSpectralRadius ^ (2 * r) + 1 =
            x ⬝ᵥ ((H.adjMatrix ℝ ^ (2 * r)) *ᵥ x) +
              ∑ u : W, ∑ w : W, x u * ((if u = w then (1 : ℝ) else 0) * x w) := by
          rw [hH_rayleigh, ← h1]
        _ = ∑ u : W, ∑ w : W,
              x u * (((H.adjMatrix ℝ ^ (2 * r)) u w + if u = w then 1 else 0) * x w) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ ↦ by ring
    rw [hH_expand, hquad_y_eq]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (hx_nonneg u)
    refine mul_le_mul_of_nonneg_right ?_ (hx_nonneg w)
    by_cases huw : u = w
    · subst huw
      simpa using hdiag_lt u
    · simpa [huw] using hentry_le u w
  have hG_upper : y ⬝ᵥ ((G.adjMatrix ℝ ^ (2 * r)) *ᵥ y) ≤ G.adjSpectralRadius ^ (2 * r) := by
    have h := dotProduct_adjMatrix_pow_two_mul_le G r y
    rwa [hy_unit, mul_one] at h
  linarith

end ReduceEigen

/-! ### 5. Spectral Moment Bound via Local Neighborhood Radii (Lemma 4.4) -/

section EigenBound

/-- Every closed walk of length `2 * r` based at `v` remains entirely within the closed
$r$-neighborhood `G.metricBallFinset v r`. -/
theorem mem_metricBallFinset_of_mem_support_closed_walk {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : ℕ} {v : V} {p : G.Walk v v} (hp : p.length = 2 * r)
    {x : V} (hx : x ∈ p.support) :
    x ∈ G.metricBallFinset v r := by
  classical
  rw [mem_metricBallFinset_iff]
  let p₁ : G.Walk v x := p.takeUntil x hx
  let p₂ : G.Walk x v := p.dropUntil x hx
  have hsum : p₁.length + p₂.length = 2 * r := by
    rw [← Walk.length_append, p.take_spec hx, hp]
  by_cases h1 : p₁.length ≤ r
  · exact (G.edist_le p₁).trans (by exact_mod_cast h1)
  · have h2 : p₂.length ≤ r := by omega
    calc
      G.edist v x ≤ p₂.reverse.length := G.edist_le p₂.reverse
      _ = (p₂.length : ℕ∞) := by rw [Walk.length_reverse]
      _ ≤ (r : ℕ∞) := by exact_mod_cast h2

/-- **Local spectral radius moment inequality**: for every finite graph `G` and every natural
number `r`,
`∑ i, (G.adjEigenvalues i) ^ (2 * r) ≤ ∑ v, (ballSubgraph G r v).adjSpectralRadius ^ (2 * r)`. -/
theorem sum_adjEigenvalues_pow_two_mul_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ (2 * r) ≤
      ∑ v : V, (ballSubgraph G r v).adjSpectralRadius ^ (2 * r) := by
  rw [← G.trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow (2 * r)]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  set B_set : Set V := (G.metricBallFinset v r : Set V)
  let hv : v ∈ B_set := G.self_mem_metricBallFinset v r
  let v₀ : B_set := ⟨v, hv⟩
  let H_v : SimpleGraph B_set := G.induce B_set
  let toBall : {p : G.Walk v v | p.length = 2 * r} →
      {q : H_v.Walk v₀ v₀ | q.length = 2 * r} :=
    fun p ↦
      let hsub : ∀ x ∈ p.1.support, x ∈ B_set := fun x hx ↦
        mem_metricBallFinset_of_mem_support_closed_walk p.2 hx
      ⟨p.1.induce B_set hsub, by
        have hlen := congrArg Walk.length (Walk.map_induce (s := B_set) p.1 hsub)
        rw [Walk.length_map] at hlen
        exact hlen.trans p.2⟩
  have htoBall_inj : Function.Injective toBall := by
    intro p₁ p₂ heq
    apply Subtype.ext
    have hval := congrArg (fun q ↦ q.1.map (Embedding.induce (G := G) B_set).toHom) heq
    dsimp only [toBall] at hval
    rwa [Walk.map_induce, Walk.map_induce] at hval
  have hwalk_le :
      (G.adjMatrix ℝ ^ (2 * r)) v v ≤ (H_v.adjMatrix ℝ ^ (2 * r)) v₀ v₀ := by
    rw [G.adjMatrix_pow_apply_eq_card_walk (2 * r) v v,
      H_v.adjMatrix_pow_apply_eq_card_walk (2 * r) v₀ v₀]
    exact_mod_cast Fintype.card_le_of_injective toBall htoBall_inj
  have hball_rayleigh :
      (H_v.adjMatrix ℝ ^ (2 * r)) v₀ v₀ ≤ (ballSubgraph G r v).adjSpectralRadius ^ (2 * r) := by
    let e₀ : B_set → ℝ := Pi.single v₀ 1
    have he₀_norm : e₀ ⬝ᵥ e₀ = 1 := by simp [e₀]
    have he₀_quad :
        e₀ ⬝ᵥ ((H_v.adjMatrix ℝ ^ (2 * r)) *ᵥ e₀) = (H_v.adjMatrix ℝ ^ (2 * r)) v₀ v₀ := by
      simp [e₀]
    have hrad_eq : H_v.adjSpectralRadius = (ballSubgraph G r v).adjSpectralRadius := by
      let iso : H_v ≃g ballSubgraph G r v :=
        { toEquiv := Equiv.refl _
          map_rel_iff' := Iff.rfl }
      exact iso.adjSpectralRadius_eq
    have h := dotProduct_adjMatrix_pow_two_mul_le H_v r e₀
    rw [he₀_quad, he₀_norm, mul_one, hrad_eq] at h
    exact h
  exact hwalk_le.trans hball_rayleigh

end EigenBound

/-! ### 6. Concrete `[Nontrivial]` Witnesses on `Fin 3` (`pathGraph 3`) -/

section Witnesses

/-- `[Nontrivial]` positive and negative $1$-net witnesses on `pathGraph 3` (`Fin 3`): the center
`{1}` is a $1$-net of cardinality `1 ≤ (3 + 1) / (1 + 1) = 2`, whereas the endpoint `{0}` is not a
$1$-net because `edist 2 0 = 2 > 1`. -/
private theorem isMetricNet_witness_pathGraph_three :
    IsMetricNet (pathGraph 3) 1 ({1} : Finset (Fin 3)) ∧
      ¬ IsMetricNet (pathGraph 3) 1 ({0} : Finset (Fin 3)) := by
  refine ⟨?_, ?_⟩
  · intro u
    refine ⟨1, mem_singleton_self 1, ?_⟩
    fin_cases u
    · have hadj : (pathGraph 3).Adj 0 1 := by decide
      exact (pathGraph 3).edist_le hadj.toWalk
    · simp
    · have hadj : (pathGraph 3).Adj 2 1 := by decide
      exact (pathGraph 3).edist_le hadj.toWalk
  · intro hnet
    obtain ⟨s, hs, hle⟩ := hnet 2
    rw [mem_singleton] at hs
    subst hs
    have hnot_adj : ¬ (pathGraph 3).Adj 2 0 := by decide
    have hne : (2 : Fin 3) ≠ 0 := by decide
    rcases edist_le_one_iff_adj_or_eq.mp hle with hadj | heq
    · exact hnot_adj hadj
    · exact hne heq

end Witnesses

end PaperLib.SimpleGraph
