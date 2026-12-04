module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Odd-Girth Seven Homomorphism Threshold and Bad-Edge Cycle-Seven Coloring

This module proves unconditionally under standard Lean axioms that every finite `{K_3, C_5}`-free
simple graph `G` with minimum degree strictly exceeding `|V| / 4` admits a graph homomorphism into
the `7`-cycle `cycleGraph 7`:
1. **Walk-length `1`/`3` disjointness**: in a `{K_3, C_5}`-free graph, no closed walk has length `3`
   or `5`, so any two vertices connected by a walk of length `1` or `3` have disjoint neighborhoods.
2. **Shortest odd cycle has length `7`**: if `G` is non-bipartite and `|V| < 4 * G.minDegree`, a
   shortest odd closed walk has odd length `k ≥ 7` and every vertex has at most `2` neighbors on it
   (necessarily at cyclic distance `2`), forcing `k * G.minDegree ≤ 2 * |V| < 8 * G.minDegree`,
   whence `k = 7`.
3. **Structure around the `7`-cycle and `2`-SAT reachability homomorphism**: partitioning `V` into
   `T = ⋃_i T_i` and `U = ⋃_j U_j`, no forward path `u_0 ~ u_1 ~ ... ~ u_m` (`u_t ∈ U_{j + t}`) can
   run from a left-forced vertex (`2`-walk to `S_{j + 4}`) to a right-forced vertex (`2`-walk to
   `S_{j + 3}`): for `0 ≤ m ≤ 5` an explicit `4`-tuple has pairwise disjoint neighborhoods
   (`4 * G.minDegree ≤ |V|`), while for `m ≥ 6` all seven `U_j` are nonempty, yielding
   `7 * G.minDegree ≤ |S| + 3 * |R|` which combines with `7 * G.minDegree ≤ 2 * |S| + |R|` to give
   `21 * G.minDegree ≤ 5 * |V|`, contradicting `|V| < 4 * G.minDegree`.
4. **Finite `C_7` subset-compatibility homomorphism**: any graph whose vertices are labeled by
   subsets `I v ⊆ Fin 7` of size at least `2` with no edge allowing `j - i ∈ {0, 2, 5} (mod 7)`
   admits a homomorphism into `cycleGraph 7`.

## Main declarations

* `PaperLib.SimpleGraph.nonempty_hom_cycleGraph_seven_of_minDegree_gt_quarter`: every finite
  `{K_3, C_5}`-free simple graph `G` with `Fintype.card V < 4 * G.minDegree` admits a homomorphism
  `G →g cycleGraph 7`.
* `PaperLib.SimpleGraph.nonempty_hom_cycleGraph_seven_of_fin7_subsets`: finite subset-compatibility
  homomorphism into `cycleGraph 7`.
* `PaperLib.SimpleGraph.isEmpty_hom_cycleGraph_five_seven`: there is no graph homomorphism
  `cycleGraph 5 →g cycleGraph 7`.

## References

* B. Andrásfai, P. Erdős, and V. T. Sós, *On the connection between chromatic number, maximal
  clique and minimal degree of a graph*, Discrete Math. **8** (1974), no. 3, 205–218.
* R. Häggkvist, *Odd cycles of specified length in non-bipartite graphs*, North-Holland Math. Stud.
  **62** (1982), 89–99.
* S. Letzter and R. Snyder, *The homomorphism threshold of `{C_3, C_5}`-free graphs*, J. Graph
  Theory **90** (2019), no. 1, 83–106.
-/

public section

open scoped Finset
open SimpleGraph

namespace PaperLib
namespace SimpleGraph

section CycleSevenHelpers

private lemma cycleGraph_seven_adj_iff (a b : Fin 7) :
    (cycleGraph 7).Adj a b ↔ b = a + 1 ∨ b = a - 1 := by
  fin_cases a <;> fin_cases b <;> decide

private lemma cycleGraph_seven_adj_add_one (a : Fin 7) : (cycleGraph 7).Adj a (a + 1) :=
  (cycleGraph_seven_adj_iff a (a + 1)).mpr (Or.inl rfl)

private lemma cycleGraph_seven_adj_sub_one (a : Fin 7) : (cycleGraph 7).Adj a (a - 1) :=
  (cycleGraph_seven_adj_iff a (a - 1)).mpr (Or.inr rfl)

/-- There is no graph homomorphism from `cycleGraph 5` to `cycleGraph 7`. -/
theorem isEmpty_hom_cycleGraph_five_seven : IsEmpty (cycleGraph 5 →g cycleGraph 7) := by
  refine ⟨fun φ ↦ ?_⟩
  have h01 := (cycleGraph_seven_adj_iff (φ 0) (φ 1)).mp (φ.map_adj (by decide))
  have h12 := (cycleGraph_seven_adj_iff (φ 1) (φ 2)).mp (φ.map_adj (by decide))
  have h23 := (cycleGraph_seven_adj_iff (φ 2) (φ 3)).mp (φ.map_adj (by decide))
  have h34 := (cycleGraph_seven_adj_iff (φ 3) (φ 4)).mp (φ.map_adj (by decide))
  have h40 := (cycleGraph_seven_adj_iff (φ 4) (φ 0)).mp (φ.map_adj (by decide))
  have hsum : (φ 1 - φ 0) + (φ 2 - φ 1) + (φ 3 - φ 2) + (φ 4 - φ 3) + (φ 0 - φ 4) = 0 := by
    rw [add_comm (φ 1 - φ 0), sub_add_sub_cancel, add_comm (φ 2 - φ 0), sub_add_sub_cancel,
      add_comm (φ 3 - φ 0), sub_add_sub_cancel, add_comm (φ 4 - φ 0), sub_add_sub_cancel, sub_self]
  have hd : ∀ {a b : Fin 7}, (b = a + 1 ∨ b = a - 1) → b - a = 1 ∨ b - a = 6 := by
    intro a b h; rcases h with rfl | rfl <;> [left; right] <;> fin_cases a <;> decide
  have d0 := hd h01
  have d1 := hd h12
  have d2 := hd h23
  have d3 := hd h34
  have d4 := hd h40
  rcases d0 with h | h <;> rw [h] at hsum <;>
    rcases d1 with h | h <;> rw [h] at hsum <;>
    rcases d2 with h | h <;> rw [h] at hsum <;>
    rcases d3 with h | h <;> rw [h] at hsum <;>
    rcases d4 with h | h <;> rw [h] at hsum <;>
    exact absurd hsum (by decide)

/-- Any `2`-colorable graph admits a homomorphism into `cycleGraph 7`. -/
private lemma nonempty_hom_cycleGraph_seven_of_colorable_two {V : Type*} {G : SimpleGraph V}
    (hc : G.Colorable 2) : Nonempty (G →g cycleGraph 7) := by
  obtain ⟨c⟩ := hc
  let emb : (⊤ : SimpleGraph (Fin 2)) →g cycleGraph 7 :=
    { toFun := fun i ↦ if i = 0 then 0 else 1
      map_rel' := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · exact absurd rfl hab
        · decide
        · decide
        · exact absurd rfl hab }
  exact ⟨emb.comp c⟩

end CycleSevenHelpers

section NoShortOddWalks

private lemma not_closed_walk_three {V : Type*} {G : SimpleGraph V}
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  apply hK3
  refine ⟨⟨⟨fun i ↦ match i with | 0 => a | 1 => b | 2 => c, ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hab
    · exact hca.symm
    · exact hab.symm
    · exact absurd rfl hij
    · exact hbc
    · exact hca
    · exact hbc.symm
    · exact absurd rfl hij
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [hab.ne, hbc.ne, hca.ne, hab.ne', hbc.ne', hca.ne']

private lemma not_closed_walk_five {V : Type*} {G : SimpleGraph V}
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC5 : (cycleGraph 5).Free G)
    {a b c d e : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hea : G.Adj e a) : False := by
  by_cases hac : a = c
  · exact not_closed_walk_three hK3 (hac ▸ hcd) hde hea
  by_cases had : a = d
  · exact not_closed_walk_three hK3 hab hbc (had ▸ hcd)
  by_cases hbd : b = d
  · exact not_closed_walk_three hK3 (hbd ▸ hde) hea hab
  by_cases hbe : b = e
  · exact not_closed_walk_three hK3 hbc hcd (hbe ▸ hde)
  by_cases hce : c = e
  · exact not_closed_walk_three hK3 hab (hce ▸ hbc) hea
  have hab' : a ≠ b := hab.ne
  have hbc' : b ≠ c := hbc.ne
  have hcd' : c ≠ d := hcd.ne
  have hde' : d ≠ e := hde.ne
  have hea' : e ≠ a := hea.ne
  apply hC5
  refine ⟨⟨⟨fun i ↦ match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e, ?_⟩, ?_⟩⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | exact hab
      | exact hab.symm
      | exact hbc
      | exact hbc.symm
      | exact hcd
      | exact hcd.symm
      | exact hde
      | exact hde.symm
      | exact hea
      | exact hea.symm
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]

/-- In a `{K_3, C_5}`-free graph, adjacent vertices have disjoint neighborhoods. -/
private lemma disjoint_neighborFinset_of_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) {u v : V} (huv : G.Adj u v) :
    Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
  rw [Finset.disjoint_left]
  intro z hzu hzv
  exact not_closed_walk_three hK3 huv ((G.mem_neighborFinset v z).mp hzv)
    ((G.mem_neighborFinset u z).mp hzu).symm

/-- In a `{K_3, C_5}`-free graph, vertices joined by a `3`-walk have disjoint neighborhoods. -/
private lemma disjoint_neighborFinset_of_walk3 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC5 : (cycleGraph 5).Free G)
    {u a b v : V} (h1 : G.Adj u a) (h2 : G.Adj a b) (h3 : G.Adj b v) :
    Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
  rw [Finset.disjoint_left]
  intro z hzu hzv
  exact not_closed_walk_five hK3 hC5 h1 h2 h3
    ((G.mem_neighborFinset v z).mp hzv) ((G.mem_neighborFinset u z).mp hzu).symm

/-- Four vertices with pairwise disjoint neighborhoods contradict `|V| < 4 * G.minDegree`. -/
private lemma false_of_four_disjoint_neighbors {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : Fintype.card V < 4 * G.minDegree) {a b c d : V}
    (hab : Disjoint (G.neighborFinset a) (G.neighborFinset b))
    (hac : Disjoint (G.neighborFinset a) (G.neighborFinset c))
    (had : Disjoint (G.neighborFinset a) (G.neighborFinset d))
    (hbc : Disjoint (G.neighborFinset b) (G.neighborFinset c))
    (hbd : Disjoint (G.neighborFinset b) (G.neighborFinset d))
    (hcd : Disjoint (G.neighborFinset c) (G.neighborFinset d)) : False := by
  classical
  have h1 : Disjoint (G.neighborFinset a ∪ G.neighborFinset b)
      (G.neighborFinset c ∪ G.neighborFinset d) := by
    simp [hac, had, hbc, hbd]
  have hcard :
      #(G.neighborFinset a) + #(G.neighborFinset b) +
        #(G.neighborFinset c) + #(G.neighborFinset d) ≤ Fintype.card V := by
    calc
      #(G.neighborFinset a) + #(G.neighborFinset b) +
          #(G.neighborFinset c) + #(G.neighborFinset d)
        = #(G.neighborFinset a ∪ G.neighborFinset b) +
            #(G.neighborFinset c ∪ G.neighborFinset d) := by
          rw [Finset.card_union_of_disjoint hab, Finset.card_union_of_disjoint hcd, add_assoc]
      _ = #((G.neighborFinset a ∪ G.neighborFinset b) ∪
            (G.neighborFinset c ∪ G.neighborFinset d)) :=
          (Finset.card_union_of_disjoint h1).symm
      _ ≤ Fintype.card V := Finset.card_le_univ _
  have ha := G.minDegree_le_degree a
  have hb := G.minDegree_le_degree b
  have hc := G.minDegree_le_degree c
  have hd := G.minDegree_le_degree d
  simp only [card_neighborFinset_eq_degree] at hcard
  omega

end NoShortOddWalks

section ShortestOddCycleSeven

private lemma exists_walk_of_adj_seq {V : Type*} {G : SimpleGraph V}
    (f : ℕ → V) (hf : ∀ n, G.Adj (f n) (f (n + 1))) :
    ∀ m : ℕ, ∃ p : G.Walk (f 0) (f m), p.length = m
  | 0 => ⟨Walk.nil, rfl⟩
  | m + 1 => by
    obtain ⟨p, hp⟩ := exists_walk_of_adj_seq f hf m
    exact ⟨p.concat (hf m), by simp [hp]⟩

/-- Any non-bipartite `{K_3, C_5}`-free graph with `|V| < 4 * G.minDegree` contains a `7`-cycle. -/
theorem exists_cycleSeven_of_not_colorable_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC5 : (cycleGraph 5).Free G)
    (hdeg : Fintype.card V < 4 * G.minDegree) (hnb : ¬ G.Colorable 2) :
    ∃ v : Fin 7 → V, Function.Injective v ∧ ∀ i : Fin 7, G.Adj (v i) (v (i + 1)) := by
  classical
  have hnbip : ¬ G.IsBipartite := hnb
  rw [isBipartite_iff_forall_walk_even_length] at hnbip
  push Not at hnbip
  obtain ⟨u₀, p₀, hp₀⟩ := hnbip
  have hex : ∃ L : ℕ, Odd L ∧ ∃ (u : V) (p : G.Walk u u), p.length = L :=
    ⟨p₀.length, hp₀, u₀, p₀, rfl⟩
  set k : ℕ := Nat.find hex
  obtain ⟨hk_odd, u, p, hp_len⟩ := Nat.find_spec hex
  have hk_min : ∀ L : ℕ, Odd L → (∃ (v : V) (q : G.Walk v v), q.length = L) → k ≤ L :=
    fun L hLo hq ↦ Nat.find_min' hex ⟨hLo, hq⟩
  have hk_pos : 0 < k := by rcases hk_odd with ⟨m, hm⟩; omega
  let c : ℕ → V := fun n ↦ p.getVert (n % k)
  have hc_per : ∀ n, c (n + k) = c n := fun n ↦ by simp [c, Nat.add_mod_right]
  have hc_adj : ∀ n, G.Adj (c n) (c (n + 1)) := fun n ↦ by
    dsimp only [c]
    have hlt : n % k < p.length := hp_len.symm ▸ Nat.mod_lt n hk_pos
    by_cases hlast : n % k + 1 < k
    · have hmod : (n + 1) % k = n % k + 1 := by
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hlast]
      rw [hmod]
      exact p.adj_getVert_succ hlt
    · have heq : n % k + 1 = k := by omega
      have hmod : (n + 1) % k = 0 := by rw [← Nat.mod_add_mod, heq, Nat.mod_self]
      rw [hmod]
      have hstep : G.Adj (p.getVert (n % k)) (p.getVert p.length) := by
        have h := p.adj_getVert_succ hlt
        rw [heq] at h
        rwa [hp_len]
      rw [Walk.getVert_length] at hstep
      rwa [Walk.getVert_zero]
  have hwalk_arc : ∀ (a d : ℕ), ∃ q : G.Walk (c a) (c (a + d)), q.length = d := by
    intro a d
    obtain ⟨q, hq⟩ := exists_walk_of_adj_seq (fun t ↦ c (a + t))
      (fun t ↦ by simpa [Nat.add_assoc] using hc_adj (a + t)) d
    exact ⟨q, hq⟩
  have hk_ge_7 : 7 ≤ k := by
    by_contra hlt
    rcases hk_odd with ⟨m, hm⟩
    have h135 : k = 1 ∨ k = 3 ∨ k = 5 := by omega
    rcases h135 with hk1 | hk3 | hk5
    · have h1 : c 1 = c 0 := by simpa [hk1] using hc_per 0
      exact G.loopless.irrefl (c 0) (h1 ▸ hc_adj 0)
    · have h3 : c 3 = c 0 := by simpa [hk3] using hc_per 0
      exact not_closed_walk_three hK3 (hc_adj 0) (hc_adj 1) (h3 ▸ hc_adj 2)
    · have h5 : c 5 = c 0 := by simpa [hk5] using hc_per 0
      exact not_closed_walk_five hK3 hC5 (hc_adj 0) (hc_adj 1) (hc_adj 2) (hc_adj 3)
        (h5 ▸ hc_adj 4)
  have hc_inj : ∀ i j : Fin k, c i.1 = c j.1 → i = j := by
    intro i j hij
    by_contra hne
    wlog hlt : i.1 < j.1 generalizing i j
    · exact this j i hij.symm (Ne.symm hne) (by omega)
    let d := j.1 - i.1
    have hd_pos : 0 < d := by omega
    have hd_lt : d < k := by omega
    by_cases hodd : Odd d
    · obtain ⟨q, hq⟩ := hwalk_arc i.1 d
      have hend : c (i.1 + d) = c i.1 := by rw [show i.1 + d = j.1 by omega, hij]
      have hle := hk_min d hodd ⟨c i.1, q.copy rfl hend, by simpa using hq⟩
      omega
    · have hodd' : Odd (k - d) := by
        rcases hk_odd with ⟨m, hm⟩
        have hev : Even d := Nat.not_odd_iff_even.mp hodd
        rcases hev with ⟨t, ht⟩
        exact ⟨m - t, by omega⟩
      obtain ⟨q, hq⟩ := hwalk_arc j.1 (k - d)
      have hend : c (j.1 + (k - d)) = c j.1 := by
        rw [show j.1 + (k - d) = i.1 + k by omega, hc_per, hij]
      have hle := hk_min (k - d) hodd' ⟨c j.1, q.copy rfl hend, by simpa using hq⟩
      omega
  have hnb_le_two : ∀ w : V, #(Finset.univ.filter fun i : Fin k ↦ G.Adj w (c i.1)) ≤ 2 := by
    intro w
    have hdiff : ∀ i j : Fin k, G.Adj w (c i.1) → G.Adj w (c j.1) → i.1 < j.1 →
        j.1 - i.1 = 2 ∨ j.1 - i.1 = k - 2 := by
      intro i j hwi hwj hlt
      let d := j.1 - i.1
      by_cases hodd : Odd d
      · obtain ⟨q, hq⟩ := hwalk_arc i.1 d
        let q' : G.Walk (c i.1) (c j.1) := q.copy rfl (by congr 1; omega)
        let cyc : G.Walk w w := Walk.cons hwi (q'.concat hwj.symm)
        have hlen : cyc.length = d + 2 := by simp [cyc, q', hq]
        have hle := hk_min (d + 2) (by rcases hodd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩)
          ⟨w, cyc, hlen⟩
        rcases hk_odd with ⟨m, hm⟩
        rcases hodd with ⟨t, ht⟩
        omega
      · have hodd' : Odd (k - d) := by
          rcases hk_odd with ⟨m, hm⟩
          rcases Nat.not_odd_iff_even.mp hodd with ⟨t, ht⟩
          exact ⟨m - t, by omega⟩
        obtain ⟨q, hq⟩ := hwalk_arc j.1 (k - d)
        have hend : c (j.1 + (k - d)) = c i.1 := by
          rw [show j.1 + (k - d) = i.1 + k by omega, hc_per]
        let cyc : G.Walk w w := Walk.cons hwj ((q.copy rfl hend).concat hwi.symm)
        have hlen : cyc.length = (k - d) + 2 := by simp [cyc, hq]
        have hle := hk_min ((k - d) + 2) (by rcases hodd' with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩)
          ⟨w, cyc, hlen⟩
        rcases Nat.not_odd_iff_even.mp hodd with ⟨t, ht⟩
        omega
    by_contra hgt
    have h3 : 2 < #(Finset.univ.filter fun i : Fin k ↦ G.Adj w (c i.1)) := by omega
    rw [Finset.two_lt_card] at h3
    obtain ⟨i1, h1, i2, h2, i3, h3', h12, h13, h23⟩ := h3
    have ha1 : G.Adj w (c i1.1) := (Finset.mem_filter.mp h1).2
    have ha2 : G.Adj w (c i2.1) := (Finset.mem_filter.mp h2).2
    have ha3 : G.Adj w (c i3.1) := (Finset.mem_filter.mp h3').2
    have hord : ∀ x y z : Fin k, G.Adj w (c x.1) → G.Adj w (c y.1) → G.Adj w (c z.1) →
        x.1 < y.1 → y.1 < z.1 → False := by
      intro x y z hx hy hz hxy hyz
      have h1 := hdiff x y hx hy hxy
      have h2 := hdiff y z hy hz hyz
      have h3 := hdiff x z hx hz (hxy.trans hyz)
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h12) with h12' | h21'
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h23) with h23' | h32'
      · exact hord i1 i2 i3 ha1 ha2 ha3 h12' h23'
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h13) with h13' | h31'
        · exact hord i1 i3 i2 ha1 ha3 ha2 h13' h32'
        · exact hord i3 i1 i2 ha3 ha1 ha2 h31' h12'
    · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h13) with h13' | h31'
      · exact hord i2 i1 i3 ha2 ha1 ha3 h21' h13'
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h23) with h23' | h32'
        · exact hord i2 i3 i1 ha2 ha3 ha1 h23' h31'
        · exact hord i3 i2 i1 ha3 ha2 ha1 h32' h21'
  have hsum_deg : k * G.minDegree ≤ 2 * Fintype.card V := by
    calc
      k * G.minDegree = ∑ _i : Fin k, G.minDegree := by simp
      _ ≤ ∑ i : Fin k, G.degree (c i.1) := Finset.sum_le_sum fun i _ ↦ G.minDegree_le_degree _
      _ = ∑ i : Fin k, ∑ w : V, if G.Adj w (c i.1) then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
        congr 1
        ext w
        simp [G.mem_neighborFinset, adj_comm]
      _ = ∑ w : V, ∑ i : Fin k, if G.Adj w (c i.1) then 1 else 0 := Finset.sum_comm
      _ = ∑ w : V, #(Finset.univ.filter fun i : Fin k ↦ G.Adj w (c i.1)) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Finset.sum_boole, Nat.cast_id]
      _ ≤ ∑ _w : V, 2 := Finset.sum_le_sum fun w _ ↦ hnb_le_two w
      _ = 2 * Fintype.card V := by simp [mul_comm]
  have hk_eq : k = 7 := by
    have hk_lt : k < 8 := by nlinarith
    rcases hk_odd with ⟨m, hm⟩
    omega
  refine ⟨fun i ↦ c i.1, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hi : i.1 < k := by omega
    have hj : j.1 < k := by omega
    have h := hc_inj ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · dsimp only
    have hmod : ((i + 1 : Fin 7) : ℕ) = (i.1 + 1) % 7 := rfl
    rw [hmod]
    have h7 : c ((i.1 + 1) % 7) = c (i.1 + 1) := by
      dsimp only [c]
      rw [hk_eq, Nat.mod_mod]
    rw [h7]
    exact hc_adj i.1

end ShortestOddCycleSeven

section CycleSevenStructure

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def Sset (v : Fin 7 → V) (i : Fin 7) : Finset V :=
  Finset.univ.filter fun w ↦ G.Adj w (v (i - 1)) ∧ G.Adj w (v (i + 1))

private def Sfull (v : Fin 7 → V) : Finset V :=
  Finset.univ.biUnion (Sset G v)

private def Rset (v : Fin 7 → V) : Finset V :=
  Finset.univ \ Sfull G v

private def Tset (v : Fin 7 → V) (i : Fin 7) : Finset V :=
  Finset.univ.filter fun w ↦
    (∃ a ∈ Sset G v (i - 1), G.Adj w a) ∧ (∃ b ∈ Sset G v (i + 1), G.Adj w b)

private def Uset (v : Fin 7 → V) (j : Fin 7) : Finset V :=
  (Rset G v).filter fun w ↦
    (∃ s ∈ Sset G v j, G.Adj w s) ∧ ∀ k : Fin 7, k ≠ j → ∀ s ∈ Sset G v k, ¬ G.Adj w s

omit [DecidableEq V] in
private lemma mem_Sset {v : Fin 7 → V} {i : Fin 7} {w : V} :
    w ∈ Sset G v i ↔ G.Adj w (v (i - 1)) ∧ G.Adj w (v (i + 1)) := by
  simp [Sset]

private lemma mem_Tset {v : Fin 7 → V} {i : Fin 7} {w : V} :
    w ∈ Tset G v i ↔
      (∃ a ∈ Sset G v (i - 1), G.Adj w a) ∧ (∃ b ∈ Sset G v (i + 1), G.Adj w b) := by
  simp [Tset]

private lemma mem_Uset {v : Fin 7 → V} {j : Fin 7} {w : V} :
    w ∈ Uset G v j ↔
      w ∈ Rset G v ∧ (∃ s ∈ Sset G v j, G.Adj w s) ∧
        ∀ k : Fin 7, k ≠ j → ∀ s ∈ Sset G v k, ¬ G.Adj w s := by
  simp [Uset]

omit [DecidableEq V] in
private lemma v_mem_Sset {v : Fin 7 → V} (hv : ∀ i : Fin 7, G.Adj (v i) (v (i + 1))) (i : Fin 7) :
    v i ∈ Sset G v i := by
  rw [mem_Sset]
  refine ⟨?_, hv i⟩
  have h := hv (i - 1)
  rw [sub_add_cancel] at h
  exact h.symm

omit [DecidableEq V] in
private lemma Sset_disjoint {v : Fin 7 → V} (hv : ∀ i : Fin 7, G.Adj (v i) (v (i + 1)))
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC5 : (cycleGraph 5).Free G)
    {i j : Fin 7} (hij : i ≠ j) : Disjoint (Sset G v i) (Sset G v j) := by
  rw [Finset.disjoint_left]
  intro w hwi hwj
  rw [mem_Sset] at hwi hwj
  have hnot1 : ∀ a : Fin 7, G.Adj w (v a) → G.Adj w (v (a + 1)) → False := fun a ha1 ha2 ↦
    not_closed_walk_three hK3 ha1 (hv a) ha2.symm
  have hnot3 : ∀ a : Fin 7, G.Adj w (v a) → G.Adj w (v (a + 3)) → False := fun a ha1 ha2 ↦
    not_closed_walk_five hK3 hC5 ha1 (hv a) (by simpa [add_assoc] using hv (a + 1))
      (by simpa [add_assoc] using hv (a + 2)) ha2.symm
  have h1 := hwi.1; have h2 := hwi.2; have h3 := hwj.1; have h4 := hwj.2
  have hd : j - i = 1 ∨ j - i = 2 ∨ j - i = 3 ∨ j - i = 4 ∨ j - i = 5 ∨ j - i = 6 := by
    revert hij; fin_cases i <;> fin_cases j <;> decide
  rcases hd with h | h | h | h | h | h
  · have hj : j = i + 1 := eq_add_of_sub_eq' h
    subst hj
    exact hnot1 (i - 1) h1
      (by simpa [show i + 1 - 1 = i - 1 + 1 by fin_cases i <;> decide] using h3)
  · have hj : j = i + 2 := eq_add_of_sub_eq' h
    subst hj
    exact hnot3 (i + 3) (by simpa [show i + 2 + 1 = i + 3 by fin_cases i <;> decide] using h4)
      (by simpa [show i - 1 = i + 3 + 3 by fin_cases i <;> decide] using h1)
  · have hj : j = i + 3 := eq_add_of_sub_eq' h
    subst hj
    exact hnot1 (i + 1) h2
      (by simpa [show i + 3 - 1 = i + 1 + 1 by fin_cases i <;> decide] using h3)
  · have hj : j = i + 4 := eq_add_of_sub_eq' h
    subst hj
    exact hnot1 (i + 5) (by simpa [show i + 4 + 1 = i + 5 by fin_cases i <;> decide] using h4)
      (by simpa [show i - 1 = i + 5 + 1 by fin_cases i <;> decide] using h1)
  · have hj : j = i + 5 := eq_add_of_sub_eq' h
    subst hj
    exact hnot3 (i + 1) h2
      (by simpa [show i + 5 - 1 = i + 1 + 3 by fin_cases i <;> decide] using h3)
  · have hj : j = i + 6 := eq_add_of_sub_eq' h
    subst hj
    exact hnot1 i (by simpa [show i + 6 + 1 = i by fin_cases i <;> decide] using h4) h2

/-- Every vertex has at most `2` neighbors on `v`, and vertices in `Rset` have at most `1`. -/
private lemma card_neighbors_on_cycle_le {v : Fin 7 → V}
    (hv : ∀ i : Fin 7, G.Adj (v i) (v (i + 1)))
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC5 : (cycleGraph 5).Free G) (w : V) :
    #(Finset.univ.filter fun i : Fin 7 ↦ G.Adj w (v i)) ≤ if w ∈ Sfull G v then 2 else 1 := by
  have hnot1 : ∀ a : Fin 7, G.Adj w (v a) → G.Adj w (v (a + 1)) → False := fun a ha1 ha2 ↦
    not_closed_walk_three hK3 ha1 (hv a) ha2.symm
  have hnot3 : ∀ a : Fin 7, G.Adj w (v a) → G.Adj w (v (a + 3)) → False := fun a ha1 ha2 ↦
    not_closed_walk_five hK3 hC5 ha1 (hv a) (by simpa [add_assoc] using hv (a + 1))
      (by simpa [add_assoc] using hv (a + 2)) ha2.symm
  have hpair : ∀ a b : Fin 7, G.Adj w (v a) → G.Adj w (v b) → a ≠ b →
      b = a + 2 ∨ a = b + 2 := by
    intro a b ha hb hab
    have hd : b - a = 1 ∨ b - a = 2 ∨ b - a = 3 ∨ b - a = 4 ∨ b - a = 5 ∨ b - a = 6 := by
      revert hab; fin_cases a <;> fin_cases b <;> decide
    rcases hd with h | h | h | h | h | h
    · exact absurd (eq_add_of_sub_eq' h ▸ hb) (hnot1 a ha)
    · exact Or.inl (eq_add_of_sub_eq' h)
    · exact absurd (eq_add_of_sub_eq' h ▸ hb) (hnot3 a ha)
    · exact absurd (show a = b + 3 by revert h; fin_cases a <;> fin_cases b <;> decide)
        fun h' ↦ hnot3 b hb (h' ▸ ha)
    · exact Or.inr (by revert h; fin_cases a <;> fin_cases b <;> decide)
    · exact absurd (show a = b + 1 by revert h; fin_cases a <;> fin_cases b <;> decide)
        fun h' ↦ hnot1 b hb (h' ▸ ha)
  split_ifs with hwS
  · by_contra hgt
    have h3 : 2 < #(Finset.univ.filter fun i : Fin 7 ↦ G.Adj w (v i)) := by omega
    rw [Finset.two_lt_card] at h3
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := h3
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hc' := (Finset.mem_filter.mp hc).2
    have h1 := hpair a b ha' hb' hab
    have h2 := hpair a c ha' hc' hac
    have h3' := hpair b c hb' hc' hbc
    revert h1 h2 h3' hab hac hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  · by_contra hgt
    have h2 : 1 < #(Finset.univ.filter fun i : Fin 7 ↦ G.Adj w (v i)) := by omega
    rw [Finset.one_lt_card] at h2
    obtain ⟨a, ha, b, hb, hab⟩ := h2
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    rcases hpair a b ha' hb' hab with rfl | rfl
    · apply hwS
      rw [Sfull, Finset.mem_biUnion]
      refine ⟨a + 1, Finset.mem_univ _, (mem_Sset G).mpr ⟨?_, ?_⟩⟩
      · simpa using ha'
      · simpa [add_assoc] using hb'
    · apply hwS
      rw [Sfull, Finset.mem_biUnion]
      refine ⟨b + 1, Finset.mem_univ _, (mem_Sset G).mpr ⟨?_, ?_⟩⟩
      · simpa using hb'
      · simpa [add_assoc] using ha'

/-- Cycle degree-sum inequality: `7 * G.minDegree ≤ 2 * #(Sfull) + #(Rset)`. -/
private lemma seven_mul_minDegree_le_two_S_add_R {v : Fin 7 → V}
    (hv : ∀ i : Fin 7, G.Adj (v i) (v (i + 1)))
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC5 : (cycleGraph 5).Free G) :
    7 * G.minDegree ≤ 2 * #(Sfull G v) + #(Rset G v) := by
  classical
  calc
    7 * G.minDegree = ∑ _i : Fin 7, G.minDegree := by simp
    _ ≤ ∑ i : Fin 7, G.degree (v i) := Finset.sum_le_sum fun i _ ↦ G.minDegree_le_degree _
    _ = ∑ i : Fin 7, ∑ w : V, if G.Adj w (v i) then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
      congr 1; ext w; simp [G.mem_neighborFinset, adj_comm]
    _ = ∑ w : V, ∑ i : Fin 7, if G.Adj w (v i) then 1 else 0 := Finset.sum_comm
    _ = ∑ w : V, #(Finset.univ.filter fun i : Fin 7 ↦ G.Adj w (v i)) := by
      refine Finset.sum_congr rfl fun w _ ↦ by rw [Finset.sum_boole, Nat.cast_id]
    _ ≤ ∑ w : V, if w ∈ Sfull G v then 2 else 1 :=
      Finset.sum_le_sum fun w _ ↦ card_neighbors_on_cycle_le G hv hK3 hC5 w
    _ = 2 * #(Sfull G v) + #(Rset G v) := by
      have hpart : ∑ w : V, (if w ∈ Sfull G v then 2 else 1) =
          (∑ _w ∈ Sfull G v, 2) + (∑ _w ∈ Rset G v, 1) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w ↦ w ∈ Sfull G v)]
        congr 1
        · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          exact Finset.sum_congr rfl fun w hw ↦ ite_eq_left_iff.mpr fun h ↦ (h hw).elim
        · have hR : Finset.univ.filter (fun w ↦ w ∉ Sfull G v) = Rset G v := by
            ext w; simp [Rset]
          rw [hR]
          exact Finset.sum_congr rfl fun w hw ↦
            ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_sdiff.mp hw).2 h).elim
      rw [hpart]
      simp [mul_comm]

omit [DecidableEq V] in
/-- No vertex `w` can have neighbors in `Sset i` and `Sset j` with `j - i ∈ {1, 3, 4, 6}`. -/
private lemma not_adj_Sset_of_diff_odd {v : Fin 7 → V}
    (hv : ∀ i : Fin 7, G.Adj (v i) (v (i + 1)))
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC5 : (cycleGraph 5).Free G)
    {w x y : V} {i j : Fin 7} (hx : x ∈ Sset G v i) (hy : y ∈ Sset G v j)
    (hwx : G.Adj w x) (hwy : G.Adj w y)
    (hd : j - i = 1 ∨ j - i = 3 ∨ j - i = 4 ∨ j - i = 6) : False := by
  rw [mem_Sset] at hx hy
  rcases hd with h | h | h | h
  · have hj : j = i + 1 := eq_add_of_sub_eq' h
    subst hj
    exact not_closed_walk_five hK3 hC5 hwx hx.2 (hv i).symm
      (by simpa [show i + 1 - 1 = i by fin_cases i <;> decide] using hy.1.symm) hwy.symm
  · have hj : j = i + 3 := eq_add_of_sub_eq' h
    subst hj
    exact not_closed_walk_five hK3 hC5 hwx hx.2 (hv (i + 1))
      (by simpa [show i + 3 - 1 = i + 1 + 1 by fin_cases i <;> decide] using hy.1.symm) hwy.symm
  · have hi : i = j + 3 := by revert h; fin_cases i <;> fin_cases j <;> decide
    subst hi
    exact not_closed_walk_five hK3 hC5 hwy hy.2 (hv (j + 1))
      (by simpa [show j + 3 - 1 = j + 1 + 1 by fin_cases j <;> decide] using hx.1.symm) hwx.symm
  · have hi : i = j + 1 := by revert h; fin_cases i <;> fin_cases j <;> decide
    subst hi
    exact not_closed_walk_five hK3 hC5 hwy hy.2 (hv j).symm
      (by simpa [show j + 1 - 1 = j by fin_cases j <;> decide] using hx.1.symm) hwx.symm

/-- Every vertex belongs to `Tset i` for some `i` or to `Uset j` for some `j`. -/
private lemma mem_Tset_or_Uset {v : Fin 7 → V}
    (hv : ∀ i : Fin 7, G.Adj (v i) (v (i + 1)))
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC5 : (cycleGraph 5).Free G)
    (hdeg : Fintype.card V < 4 * G.minDegree) (w : V) :
    (∃ i : Fin 7, w ∈ Tset G v i) ∨ (∃ j : Fin 7, w ∈ Uset G v j) := by
  classical
  by_cases hwS : w ∈ Sfull G v
  · rw [Sfull, Finset.mem_biUnion] at hwS
    obtain ⟨i, _, hwi⟩ := hwS
    rw [mem_Sset] at hwi
    exact Or.inl ⟨i, (mem_Tset G).mpr
      ⟨⟨v (i - 1), v_mem_Sset G hv (i - 1), hwi.1⟩, ⟨v (i + 1), v_mem_Sset G hv (i + 1), hwi.2⟩⟩⟩
  · have hwR : w ∈ Rset G v := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwS⟩
    have hSR : #(Sfull G v) + #(Rset G v) = Fintype.card V := by
      have hdisj : Disjoint (Sfull G v) (Rset G v) := Finset.disjoint_sdiff
      have hunion : Sfull G v ∪ Rset G v = Finset.univ := by
        rw [Rset, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have h7 := seven_mul_minDegree_le_two_S_add_R G hv hK3 hC5
    have hR_lt : #(Rset G v) < G.minDegree := by omega
    have hnb_S : ∃ z ∈ Sfull G v, G.Adj w z := by
      by_contra hno
      push Not at hno
      have hsub : G.neighborFinset w ⊆ Rset G v := fun z hz ↦ by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzS ↦ ?_⟩
        exact hno z hzS ((G.mem_neighborFinset w z).mp hz)
      have hle : G.minDegree ≤ #(Rset G v) :=
        (G.minDegree_le_degree w).trans
          ((card_neighborFinset_eq_degree G w).symm.trans_le (Finset.card_le_card hsub))
      omega
    obtain ⟨z, hzS, hwz⟩ := hnb_S
    rw [Sfull, Finset.mem_biUnion] at hzS
    obtain ⟨j, _, hzj⟩ := hzS
    by_cases hother : ∃ k : Fin 7, k ≠ j ∧ ∃ s ∈ Sset G v k, G.Adj w s
    · obtain ⟨k, hkj, s, hsk, hws⟩ := hother
      have hd : k - j = 2 ∨ k - j = 5 := by
        by_contra hbad
        have hodd : k - j = 1 ∨ k - j = 3 ∨ k - j = 4 ∨ k - j = 6 := by
          revert hkj hbad; fin_cases j <;> fin_cases k <;> decide
        exact not_adj_Sset_of_diff_odd G hv hK3 hC5 hzj hsk hwz hws hodd
      rcases hd with h2 | h5
      · have hk : k = j + 2 := eq_add_of_sub_eq' h2
        subst hk
        refine Or.inl ⟨j + 1, (mem_Tset G).mpr ⟨?_, ?_⟩⟩
        · exact ⟨z, by simpa [show j + 1 - 1 = j by fin_cases j <;> decide] using hzj, hwz⟩
        · exact ⟨s, by simpa [show j + 1 + 1 = j + 2 by fin_cases j <;> decide] using hsk, hws⟩
      · have hk : j = k + 2 := by revert h5; fin_cases j <;> fin_cases k <;> decide
        subst hk
        refine Or.inl ⟨k + 1, (mem_Tset G).mpr ⟨?_, ?_⟩⟩
        · exact ⟨s, by simpa [show k + 1 - 1 = k by fin_cases k <;> decide] using hsk, hws⟩
        · exact ⟨z, by simpa [show k + 1 + 1 = k + 2 by fin_cases k <;> decide] using hzj, hwz⟩
    · push Not at hother
      exact Or.inr ⟨j, (mem_Uset G).mpr ⟨hwR, ⟨z, hzj, hwz⟩, hother⟩⟩

private lemma Tset_unique {v : Fin 7 → V} (hv : ∀ i : Fin 7, G.Adj (v i) (v (i + 1)))
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC5 : (cycleGraph 5).Free G)
    {w : V} {i j : Fin 7} (hi : w ∈ Tset G v i) (hj : w ∈ Tset G v j) : i = j := by
  by_contra hij
  obtain ⟨⟨a, ha, hwa⟩, ⟨b, hb, hwb⟩⟩ := (mem_Tset G).mp hi
  obtain ⟨⟨c, hc, hwc⟩, ⟨d, hd, hwd⟩⟩ := (mem_Tset G).mp hj
  have h1 : (j - 1) - (i - 1) ≠ 1 ∧ (j - 1) - (i - 1) ≠ 3 ∧
      (j - 1) - (i - 1) ≠ 4 ∧ (j - 1) - (i - 1) ≠ 6 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
      exact not_adj_Sset_of_diff_odd G hv hK3 hC5 ha hc hwa hwc (by tauto)
  have h2 : (j + 1) - (i - 1) ≠ 1 ∧ (j + 1) - (i - 1) ≠ 3 ∧
      (j + 1) - (i - 1) ≠ 4 ∧ (j + 1) - (i - 1) ≠ 6 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
      exact not_adj_Sset_of_diff_odd G hv hK3 hC5 ha hd hwa hwd (by tauto)
  have h3 : (j - 1) - (i + 1) ≠ 1 ∧ (j - 1) - (i + 1) ≠ 3 ∧
      (j - 1) - (i + 1) ≠ 4 ∧ (j - 1) - (i + 1) ≠ 6 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
      exact not_adj_Sset_of_diff_odd G hv hK3 hC5 hb hc hwb hwc (by tauto)
  revert hij h1 h2 h3
  fin_cases i <;> fin_cases j <;> decide

private lemma Uset_unique {v : Fin 7 → V} {w : V} {j k : Fin 7}
    (hj : w ∈ Uset G v j) (hk : w ∈ Uset G v k) : j = k := by
  by_contra hjk
  obtain ⟨_, ⟨s, hs, hws⟩, _⟩ := (mem_Uset G).mp hj
  exact ((mem_Uset G).mp hk).2.2 j hjk s hs hws

private lemma Tset_disjoint_Uset {v : Fin 7 → V} {w : V} {i j : Fin 7}
    (hi : w ∈ Tset G v i) (hj : w ∈ Uset G v j) : False := by
  obtain ⟨⟨a, ha, hwa⟩, ⟨b, hb, hwb⟩⟩ := (mem_Tset G).mp hi
  have hno := ((mem_Uset G).mp hj).2.2
  by_cases h1 : i - 1 = j
  · have h2 : i + 1 ≠ j := by revert h1; fin_cases i <;> fin_cases j <;> decide
    exact hno (i + 1) h2 b hb hwb
  · exact hno (i - 1) h1 a ha hwa

/-- Inside `T`, edges only go between `Tset i` and `Tset (i ± 1)`. -/
private lemma Tset_adj_iff_consec {v : Fin 7 → V} (_hv : ∀ i : Fin 7, G.Adj (v i) (v (i + 1)))
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC5 : (cycleGraph 5).Free G)
    {x y : V} {i j : Fin 7} (hx : x ∈ Tset G v i) (hy : y ∈ Tset G v j) (hxy : G.Adj x y) :
    j = i + 1 ∨ j = i - 1 := by
  obtain ⟨⟨a1, ha1, hxa1⟩, ⟨a2, ha2, hxa2⟩⟩ := (mem_Tset G).mp hx
  obtain ⟨⟨b1, hb1, hyb1⟩, ⟨b2, hb2, hyb2⟩⟩ := (mem_Tset G).mp hy
  rw [mem_Sset] at ha1 ha2 hb1 hb2
  have hd : j - i = 0 ∨ j - i = 1 ∨ j - i = 2 ∨ j - i = 3 ∨
      j - i = 4 ∨ j - i = 5 ∨ j - i = 6 := by
    fin_cases i <;> fin_cases j <;> decide
  rcases hd with h | h | h | h | h | h | h
  · have hij : j = i := eq_of_sub_eq_zero h; subst hij
    exfalso
    exact not_closed_walk_five hK3 hC5 hxy hyb2
      (by simpa [show j + 1 - 1 = j by fin_cases j <;> decide] using hb2.1)
      (by simpa [show j - 1 + 1 = j by fin_cases j <;> decide] using ha1.2.symm) hxa1.symm
  · exact Or.inl (eq_add_of_sub_eq' h)
  · have hj : j = i + 2 := eq_add_of_sub_eq' h; subst hj
    exfalso
    exact not_closed_walk_five hK3 hC5 hxy hyb2
      (by simpa [show i + 2 + 1 - 1 = i + 2 by fin_cases i <;> decide] using hb2.1)
      (by simpa [show i + 1 + 1 = i + 2 by fin_cases i <;> decide] using ha2.2.symm) hxa2.symm
  · have hj : j = i + 3 := eq_add_of_sub_eq' h; subst hj
    exfalso
    exact not_closed_walk_five hK3 hC5 hxy hyb2
      (by simpa [show i + 3 + 1 + 1 = i - 2 by fin_cases i <;> decide] using hb2.2)
      (by simpa [show i - 1 - 1 = i - 2 by fin_cases i <;> decide] using ha1.1.symm) hxa1.symm
  · have hi : i = j + 3 := by revert h; fin_cases i <;> fin_cases j <;> decide
    subst hi
    exfalso
    exact not_closed_walk_five hK3 hC5 hxy.symm hxa2
      (by simpa [show j + 3 + 1 + 1 = j - 2 by fin_cases j <;> decide] using ha2.2)
      (by simpa [show j - 1 - 1 = j - 2 by fin_cases j <;> decide] using hb1.1.symm) hyb1.symm
  · have hi : i = j + 2 := by revert h; fin_cases i <;> fin_cases j <;> decide
    subst hi
    exfalso
    exact not_closed_walk_five hK3 hC5 hxy.symm hxa2
      (by simpa [show j + 2 + 1 - 1 = j + 2 by fin_cases j <;> decide] using ha2.1)
      (by simpa [show j + 1 + 1 = j + 2 by fin_cases j <;> decide] using hb2.2.symm) hyb2.symm
  · exact Or.inr (by revert h; fin_cases i <;> fin_cases j <;> decide)

/-- Between `Uset j` and `Tset i`, edges only occur for `i ∈ {j, j - 2, j + 2}`. -/
private lemma Uset_adj_Tset_cases {v : Fin 7 → V} (_hv : ∀ i : Fin 7, G.Adj (v i) (v (i + 1)))
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC5 : (cycleGraph 5).Free G)
    {u x : V} {j i : Fin 7} (hu : u ∈ Uset G v j) (hx : x ∈ Tset G v i) (hux : G.Adj u x) :
    i = j ∨ i = j - 2 ∨ i = j + 2 := by
  obtain ⟨_, ⟨s, hs, hus⟩, _⟩ := (mem_Uset G).mp hu
  obtain ⟨⟨a1, ha1, hxa1⟩, ⟨a2, ha2, hxa2⟩⟩ := (mem_Tset G).mp hx
  rw [mem_Sset] at hs ha1 ha2
  have hd : i - j = 0 ∨ i - j = 1 ∨ i - j = 2 ∨ i - j = 3 ∨
      i - j = 4 ∨ i - j = 5 ∨ i - j = 6 := by
    fin_cases j <;> fin_cases i <;> decide
  rcases hd with h | h | h | h | h | h | h
  · exact Or.inl (eq_of_sub_eq_zero h)
  · have hi : i = j + 1 := eq_add_of_sub_eq' h; subst hi
    exfalso
    exact not_closed_walk_five hK3 hC5 hux hxa2
      (by simpa [show j + 1 + 1 - 1 = j + 1 by fin_cases j <;> decide] using ha2.1)
      hs.2.symm hus.symm
  · exact Or.inr (Or.inr (eq_add_of_sub_eq' h))
  · have hi : i = j + 3 := eq_add_of_sub_eq' h; subst hi
    exfalso
    exact not_closed_walk_five hK3 hC5 hux hxa1
      (by simpa [show j + 3 - 1 - 1 = j + 1 by fin_cases j <;> decide] using ha1.1)
      hs.2.symm hus.symm
  · have hi : i = j + 4 := eq_add_of_sub_eq' h; subst hi
    exfalso
    exact not_closed_walk_five hK3 hC5 hux hxa2
      (by simpa [show j + 4 + 1 + 1 = j - 1 by fin_cases j <;> decide] using ha2.2)
      hs.1.symm hus.symm
  · exact Or.inr (Or.inl (by revert h; fin_cases j <;> fin_cases i <;> decide))
  · have hi : i = j + 6 := eq_add_of_sub_eq' h; subst hi
    exfalso
    exact not_closed_walk_five hK3 hC5 hux hxa1
      (by simpa [show j + 6 - 1 + 1 = j - 1 by fin_cases j <;> decide] using ha1.2)
      hs.1.symm hus.symm

/-- Between `Uset j` and `Uset k`, edges only occur for `k - j ∈ {1, 3, 4, 6}`. -/
private lemma Uset_adj_Uset_cases {v : Fin 7 → V} (_hv : ∀ i : Fin 7, G.Adj (v i) (v (i + 1)))
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC5 : (cycleGraph 5).Free G)
    {u w : V} {j k : Fin 7} (hu : u ∈ Uset G v j) (hw : w ∈ Uset G v k) (huw : G.Adj u w) :
    k = j + 1 ∨ k = j - 1 ∨ k = j + 3 ∨ k = j - 3 := by
  obtain ⟨_, ⟨s, hs, hus⟩, _⟩ := (mem_Uset G).mp hu
  obtain ⟨_, ⟨t, ht, hwt⟩, _⟩ := (mem_Uset G).mp hw
  rw [mem_Sset] at hs ht
  have hd : k - j = 0 ∨ k - j = 1 ∨ k - j = 2 ∨ k - j = 3 ∨
      k - j = 4 ∨ k - j = 5 ∨ k - j = 6 := by
    fin_cases j <;> fin_cases k <;> decide
  rcases hd with h | h | h | h | h | h | h
  · have hk : k = j := eq_of_sub_eq_zero h; subst hk
    exfalso
    exact not_closed_walk_five hK3 hC5 huw hwt ht.2 hs.2.symm hus.symm
  · exact Or.inl (eq_add_of_sub_eq' h)
  · have hk : k = j + 2 := eq_add_of_sub_eq' h; subst hk
    exfalso
    exact not_closed_walk_five hK3 hC5 huw hwt
      (by simpa [show j + 2 - 1 = j + 1 by fin_cases j <;> decide] using ht.1) hs.2.symm hus.symm
  · exact Or.inr (Or.inr (Or.inl (eq_add_of_sub_eq' h)))
  · exact Or.inr (Or.inr (Or.inr (by revert h; fin_cases j <;> fin_cases k <;> decide)))
  · have hj : j = k + 2 := by revert h; fin_cases j <;> fin_cases k <;> decide
    subst hj
    exfalso
    exact not_closed_walk_five hK3 hC5 huw.symm hus
      (by simpa [show k + 2 - 1 = k + 1 by fin_cases k <;> decide] using hs.1) ht.2.symm hwt.symm
  · exact Or.inr (Or.inl (by revert h; fin_cases j <;> fin_cases k <;> decide))

/-- A vertex `u ∈ Uset j` is left-forced if it has a `2`-walk to `Sset (j + 4)` (slot `j - 1`). -/
private def LeftForced (v : Fin 7 → V) (j : Fin 7) (u : V) : Prop :=
  ∃ z a, a ∈ Sset G v (j + 4) ∧ G.Adj u z ∧ G.Adj z a

/-- A vertex `u ∈ Uset j` is right-forced if it has a `2`-walk to `Sset (j + 3)` (slot `j + 1`). -/
private def RightForced (v : Fin 7 → V) (j : Fin 7) (u : V) : Prop :=
  ∃ z b, b ∈ Sset G v (j + 3) ∧ G.Adj u z ∧ G.Adj z b

private lemma leftForced_of_adj_Tset {v : Fin 7 → V} {j : Fin 7} {u x : V}
    (hx : x ∈ Tset G v (j - 2)) (hux : G.Adj u x) : LeftForced G v j u := by
  obtain ⟨⟨a, ha, hxa⟩, _⟩ := (mem_Tset G).mp hx
  exact ⟨x, a, by simpa [show j - 2 - 1 = j + 4 by fin_cases j <;> decide] using ha, hux, hxa⟩

private lemma rightForced_of_adj_Tset {v : Fin 7 → V} {j : Fin 7} {u x : V}
    (hx : x ∈ Tset G v (j + 2)) (hux : G.Adj u x) : RightForced G v j u := by
  obtain ⟨_, ⟨b, hb, hxb⟩⟩ := (mem_Tset G).mp hx
  exact ⟨x, b, by simpa [show j + 2 + 1 = j + 3 by fin_cases j <;> decide] using hb, hux, hxb⟩

private lemma leftForced_of_adj_Uset {v : Fin 7 → V} {j : Fin 7} {u w : V}
    (hw : w ∈ Uset G v (j - 3)) (huw : G.Adj u w) : LeftForced G v j u := by
  obtain ⟨_, ⟨a, ha, hwa⟩, _⟩ := (mem_Uset G).mp hw
  exact ⟨w, a, by simpa [show j - 3 = j + 4 by fin_cases j <;> decide] using ha, huw, hwa⟩

private lemma rightForced_of_adj_Uset {v : Fin 7 → V} {j : Fin 7} {u w : V}
    (hw : w ∈ Uset G v (j + 3)) (huw : G.Adj u w) : RightForced G v j u := by
  obtain ⟨_, ⟨b, hb, hwb⟩, _⟩ := (mem_Uset G).mp hw
  exact ⟨w, b, hb, huw, hwb⟩

omit [DecidableEq V] in
/-- Useful `3`-walk along `C_7`: `v a` and `v (a + 3)` have disjoint neighborhoods. -/
private lemma disjoint_v_add_three {v : Fin 7 → V} (hv : ∀ i : Fin 7, G.Adj (v i) (v (i + 1)))
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC5 : (cycleGraph 5).Free G) (a : Fin 7) :
    Disjoint (G.neighborFinset (v a)) (G.neighborFinset (v (a + 3))) :=
  disjoint_neighborFinset_of_walk3 hK3 hC5 (hv a)
    (by simpa [add_assoc] using hv (a + 1)) (by simpa [add_assoc] using hv (a + 2))

/-- Useful `3`-walk from `u ∈ Uset j` to `v j`: `u - s - v (j + 1) - v j`. -/
private lemma disjoint_Uset_v {v : Fin 7 → V} (hv : ∀ i : Fin 7, G.Adj (v i) (v (i + 1)))
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC5 : (cycleGraph 5).Free G)
    {j : Fin 7} {u : V} (hu : u ∈ Uset G v j) :
    Disjoint (G.neighborFinset u) (G.neighborFinset (v j)) := by
  obtain ⟨_, ⟨s, hs, hus⟩, _⟩ := (mem_Uset G).mp hu
  exact disjoint_neighborFinset_of_walk3 hK3 hC5 hus ((mem_Sset G).mp hs).2 (hv j).symm

omit [DecidableEq V] in
/-- Useful `3`-walk from `a ∈ Sset k` to `v (k + 3)`: `a - v (k + 1) - v (k + 2) - v (k + 3)`. -/
private lemma disjoint_Sset_v_add_three {v : Fin 7 → V}
    (hv : ∀ i : Fin 7, G.Adj (v i) (v (i + 1)))
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC5 : (cycleGraph 5).Free G)
    {k : Fin 7} {a : V} (ha : a ∈ Sset G v k) :
    Disjoint (G.neighborFinset a) (G.neighborFinset (v (k + 3))) :=
  disjoint_neighborFinset_of_walk3 hK3 hC5 ((mem_Sset G).mp ha).2
    (by simpa [add_assoc] using hv (k + 1)) (by simpa [add_assoc] using hv (k + 2))

omit [DecidableEq V] in
/-- Useful `3`-walk from `a ∈ Sset k` to `v (k - 3)`: `a - v (k - 1) - v (k - 2) - v (k - 3)`. -/
private lemma disjoint_Sset_v_sub_three {v : Fin 7 → V}
    (hv : ∀ i : Fin 7, G.Adj (v i) (v (i + 1)))
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC5 : (cycleGraph 5).Free G)
    {k : Fin 7} {a : V} (ha : a ∈ Sset G v k) :
    Disjoint (G.neighborFinset a) (G.neighborFinset (v (k - 3))) := by
  have h1 : G.Adj (v (k - 1)) (v (k - 2)) := by
    have h := hv (k - 2)
    rw [show k - 2 + 1 = k - 1 by fin_cases k <;> decide] at h
    exact h.symm
  have h2 : G.Adj (v (k - 2)) (v (k - 3)) := by
    have h := hv (k - 3)
    rw [show k - 3 + 1 = k - 2 by fin_cases k <;> decide] at h
    exact h.symm
  exact disjoint_neighborFinset_of_walk3 hK3 hC5 ((mem_Sset G).mp ha).1 h1 h2

omit [DecidableEq V] in
/-- Useful `3`-walk between `a ∈ Sset k` and `b ∈ Sset (k + 1)`: `a - v (k + 1) - v k - b`. -/
private lemma disjoint_Sset_add_one {v : Fin 7 → V} (hv : ∀ i : Fin 7, G.Adj (v i) (v (i + 1)))
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC5 : (cycleGraph 5).Free G)
    {k : Fin 7} {a b : V} (ha : a ∈ Sset G v k) (hb : b ∈ Sset G v (k + 1)) :
    Disjoint (G.neighborFinset a) (G.neighborFinset b) :=
  disjoint_neighborFinset_of_walk3 hK3 hC5 ((mem_Sset G).mp ha).2 (hv k).symm
    (by simpa [add_sub_cancel_right] using ((mem_Sset G).mp hb).1.symm)

/-- No `u ∈ Uset j` can be both left-forced and right-forced (`{v j, v (j+3), v (j+4), u}`). -/
private lemma not_leftForced_and_rightForced {v : Fin 7 → V}
    (hv : ∀ i : Fin 7, G.Adj (v i) (v (i + 1)))
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC5 : (cycleGraph 5).Free G)
    (hdeg : Fintype.card V < 4 * G.minDegree)
    {j : Fin 7} {u : V} (hu : u ∈ Uset G v j)
    (hl : LeftForced G v j u) (hr : RightForced G v j u) : False := by
  obtain ⟨z1, a, ha, huz1, hz1a⟩ := hl
  obtain ⟨z2, b, hb, huz2, hz2b⟩ := hr
  have d03 := disjoint_v_add_three G hv hK3 hC5 j
  have d04 : Disjoint (G.neighborFinset (v j)) (G.neighborFinset (v (j + 4))) := by
    have h := disjoint_v_add_three G hv hK3 hC5 (j + 4)
    rw [show j + 4 + 3 = j by fin_cases j <;> decide] at h
    exact h.symm
  have d34 : Disjoint (G.neighborFinset (v (j + 3))) (G.neighborFinset (v (j + 4))) := by
    have h := disjoint_neighborFinset_of_adj hK3 (hv (j + 3))
    rwa [show j + 3 + 1 = j + 4 by fin_cases j <;> decide] at h
  have du0 := (disjoint_Uset_v G hv hK3 hC5 hu).symm
  have du3 : Disjoint (G.neighborFinset (v (j + 3))) (G.neighborFinset u) :=
    (disjoint_neighborFinset_of_walk3 hK3 hC5 huz1 hz1a
      (by simpa [show j + 4 - 1 = j + 3 by fin_cases j <;> decide] using
        ((mem_Sset G).mp ha).1)).symm
  have du4 : Disjoint (G.neighborFinset (v (j + 4))) (G.neighborFinset u) :=
    (disjoint_neighborFinset_of_walk3 hK3 hC5 huz2 hz2b
      (by simpa [show j + 3 + 1 = j + 4 by fin_cases j <;> decide] using
        ((mem_Sset G).mp hb).2)).symm
  exact false_of_four_disjoint_neighbors hdeg d03 d04 du0 d34 du3 du4

/-- Canonical reduction `ℕ → Fin 7`. -/
private def natToFin7 (m : ℕ) : Fin 7 := ⟨m % 7, Nat.mod_lt m (by decide)⟩

private lemma natToFin7_zero : natToFin7 0 = 0 := rfl

private lemma natToFin7_succ (m : ℕ) : natToFin7 (m + 1) = natToFin7 m + 1 := by
  ext
  change (m + 1) % 7 = (m % 7 + 1) % 7
  omega

private lemma natToFin7_val (x : Fin 7) : natToFin7 x.1 = x := by
  ext
  exact Nat.mod_eq_of_lt x.2

/-- A forward path of length `m` in `U` starting at `u₀ ∈ Uset j`. -/
private def ForwardPath (v : Fin 7 → V) (j : Fin 7) : ℕ → V → V → Prop
  | 0, u, w => u = w ∧ u ∈ Uset G v j
  | m + 1, u, w => ∃ x, ForwardPath v j m u x ∧ x ∈ Uset G v (j + natToFin7 m) ∧
      w ∈ Uset G v (j + natToFin7 (m + 1)) ∧ G.Adj x w

/-- No forward path in `U` can go from a left-forced vertex to a right-forced vertex. -/
private lemma no_forwardPath_left_to_right {v : Fin 7 → V}
    (hv : ∀ i : Fin 7, G.Adj (v i) (v (i + 1)))
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC5 : (cycleGraph 5).Free G)
    (hdeg : Fintype.card V < 4 * G.minDegree) :
    ∀ (m : ℕ) (j : Fin 7) (u w : V),
      ForwardPath G v j m u w → LeftForced G v j u →
      RightForced G v (j + natToFin7 m) w → False := by
  intro m
  rcases m with _ | _ | _ | _ | _ | _ | m'
  · -- m = 0: {v j, v (j+3), v (j+4), u}
    intro j u w hfp hl hr
    rcases hfp with ⟨rfl, hu⟩
    exact not_leftForced_and_rightForced G hv hK3 hC5 hdeg hu hl
      (by simpa [natToFin7_zero] using hr)
  · -- m = 1: {v j, v (j+3), b, u0} where b ∈ Sset (j+4)
    intro j u0 u1 hfp hl hr
    obtain ⟨u0', ⟨rfl, hu0⟩, _, hu1, h01⟩ := hfp
    obtain ⟨z1, a, ha, hu0z1, hz1a⟩ := hl
    obtain ⟨z2, b, hb, hu1z2, hz2b⟩ := hr
    have hb4 : b ∈ Sset G v (j + 4) := by
      simpa [show j + natToFin7 1 + 3 = j + 4 by fin_cases j <;> decide] using hb
    have d03 := disjoint_v_add_three G hv hK3 hC5 j
    have d0b : Disjoint (G.neighborFinset (v j)) (G.neighborFinset b) := by
      have h := disjoint_Sset_v_add_three G hv hK3 hC5 hb4
      rw [show j + 4 + 3 = j by fin_cases j <;> decide] at h
      exact h.symm
    have d0u := (disjoint_Uset_v G hv hK3 hC5 hu0).symm
    have d3b : Disjoint (G.neighborFinset (v (j + 3))) (G.neighborFinset b) :=
      disjoint_neighborFinset_of_adj hK3
        (by simpa [show j + 4 - 1 = j + 3 by fin_cases j <;> decide] using
          ((mem_Sset G).mp hb4).1.symm)
    have d3u : Disjoint (G.neighborFinset (v (j + 3))) (G.neighborFinset u0) :=
      (disjoint_neighborFinset_of_walk3 hK3 hC5 hu0z1 hz1a
        (by simpa [show j + 4 - 1 = j + 3 by fin_cases j <;> decide] using
          ((mem_Sset G).mp ha).1)).symm
    have dbu : Disjoint (G.neighborFinset b) (G.neighborFinset u0) :=
      (disjoint_neighborFinset_of_walk3 hK3 hC5 h01 hu1z2 hz2b).symm
    exact false_of_four_disjoint_neighbors hdeg d03 d0b d0u d3b d3u dbu
  · -- m = 2: {v j, v (j+3), z2, u0} where z2 ~ b ∈ Sset (j+5)
    intro j u0 u2 hfp hl hr
    obtain ⟨u1, ⟨u0', ⟨rfl, hu0⟩, _, hu1, h01⟩, _, hu2, h12⟩ := hfp
    obtain ⟨z1, a, ha, hu0z1, hz1a⟩ := hl
    obtain ⟨z2, b, hb, hu2z2, hz2b⟩ := hr
    have hb5 : b ∈ Sset G v (j + 5) := by
      simpa [show j + natToFin7 2 + 3 = j + 5 by fin_cases j <;> decide] using hb
    have d03 := disjoint_v_add_three G hv hK3 hC5 j
    have d0z2 : Disjoint (G.neighborFinset (v j)) (G.neighborFinset z2) :=
      (disjoint_neighborFinset_of_walk3 hK3 hC5 hz2b
        (by simpa [show j + 5 + 1 = j + 6 by fin_cases j <;> decide] using ((mem_Sset G).mp hb5).2)
        (by simpa [show j + 6 + 1 = j by fin_cases j <;> decide] using hv (j + 6))).symm
    have d0u := (disjoint_Uset_v G hv hK3 hC5 hu0).symm
    have d3z2 : Disjoint (G.neighborFinset (v (j + 3))) (G.neighborFinset z2) :=
      (disjoint_neighborFinset_of_walk3 hK3 hC5 hz2b
        (by simpa [show j + 5 - 1 = j + 4 by fin_cases j <;> decide] using ((mem_Sset G).mp hb5).1)
        (by simpa [show j + 3 + 1 = j + 4 by fin_cases j <;> decide] using
          (hv (j + 3)).symm)).symm
    have d3u : Disjoint (G.neighborFinset (v (j + 3))) (G.neighborFinset u0) :=
      (disjoint_neighborFinset_of_walk3 hK3 hC5 hu0z1 hz1a
        (by simpa [show j + 4 - 1 = j + 3 by fin_cases j <;> decide] using
          ((mem_Sset G).mp ha).1)).symm
    have dz2u : Disjoint (G.neighborFinset z2) (G.neighborFinset u0) :=
      (disjoint_neighborFinset_of_walk3 hK3 hC5 h01 h12 hu2z2).symm
    exact false_of_four_disjoint_neighbors hdeg d03 d0z2 d0u d3z2 d3u dz2u
  · -- m = 3: {v j, v (j+3), u0, u3}
    intro j u0 u3 hfp hl hr
    obtain ⟨u2, ⟨u1, ⟨u0', ⟨rfl, hu0⟩, _, hu1, h01⟩, _, hu2, h12⟩, _, hu3, h23⟩ := hfp
    obtain ⟨z1, a, ha, hu0z1, hz1a⟩ := hl
    obtain ⟨z2, b, hb, hu3z2, hz2b⟩ := hr
    have hb6 : b ∈ Sset G v (j + 6) := by
      simpa [show j + natToFin7 3 + 3 = j + 6 by fin_cases j <;> decide] using hb
    have hu3' : u3 ∈ Uset G v (j + 3) := by
      simpa [show j + natToFin7 3 = j + 3 by fin_cases j <;> decide] using hu3
    have d03 := disjoint_v_add_three G hv hK3 hC5 j
    have d0u0 := (disjoint_Uset_v G hv hK3 hC5 hu0).symm
    have d0u3 : Disjoint (G.neighborFinset (v j)) (G.neighborFinset u3) :=
      (disjoint_neighborFinset_of_walk3 hK3 hC5 hu3z2 hz2b
        (by simpa [show j + 6 + 1 = j by fin_cases j <;> decide] using
          ((mem_Sset G).mp hb6).2)).symm
    have d3u0 : Disjoint (G.neighborFinset (v (j + 3))) (G.neighborFinset u0) :=
      (disjoint_neighborFinset_of_walk3 hK3 hC5 hu0z1 hz1a
        (by simpa [show j + 4 - 1 = j + 3 by fin_cases j <;> decide] using
          ((mem_Sset G).mp ha).1)).symm
    have d3u3 := (disjoint_Uset_v G hv hK3 hC5 hu3').symm
    have du0u3 := disjoint_neighborFinset_of_walk3 hK3 hC5 h01 h12 h23
    exact false_of_four_disjoint_neighbors hdeg d03 d0u0 d0u3 d3u0 d3u3 du0u3
  · -- m = 4: {v (j+1), a, u1, u4} where a ∈ Sset (j+4)
    intro j u0 u4 hfp hl hr
    obtain ⟨u3, ⟨u2, ⟨u1, ⟨u0', ⟨rfl, hu0⟩, _, hu1, h01⟩, _, hu2, h12⟩, _, hu3, h23⟩,
      _, hu4, h34⟩ := hfp
    obtain ⟨z1, a, ha, hu0z1, hz1a⟩ := hl
    obtain ⟨z2, b, hb, hu4z2, hz2b⟩ := hr
    have hb0 : b ∈ Sset G v j := by
      simpa [show j + natToFin7 4 + 3 = j by fin_cases j <;> decide] using hb
    have hu1' : u1 ∈ Uset G v (j + 1) := by
      simpa [show j + natToFin7 1 = j + 1 by fin_cases j <;> decide] using hu1
    have hu4' : u4 ∈ Uset G v (j + 4) := by
      simpa [show j + natToFin7 4 = j + 4 by fin_cases j <;> decide] using hu4
    obtain ⟨_, ⟨s4, hs4, hu4s4⟩, _⟩ := (mem_Uset G).mp hu4'
    have d1a : Disjoint (G.neighborFinset (v (j + 1))) (G.neighborFinset a) := by
      have h := disjoint_Sset_v_sub_three G hv hK3 hC5 ha
      rw [show j + 4 - 3 = j + 1 by fin_cases j <;> decide] at h
      exact h.symm
    have d1u1 := (disjoint_Uset_v G hv hK3 hC5 hu1').symm
    have d1u4 : Disjoint (G.neighborFinset (v (j + 1))) (G.neighborFinset u4) :=
      (disjoint_neighborFinset_of_walk3 hK3 hC5 hu4z2 hz2b ((mem_Sset G).mp hb0).2).symm
    have dau1 : Disjoint (G.neighborFinset a) (G.neighborFinset u1) :=
      disjoint_neighborFinset_of_walk3 hK3 hC5 hz1a.symm hu0z1.symm h01
    have dau4 : Disjoint (G.neighborFinset a) (G.neighborFinset u4) :=
      disjoint_neighborFinset_of_walk3 hK3 hC5 ((mem_Sset G).mp ha).1
        ((mem_Sset G).mp hs4).1.symm hu4s4.symm
    have du1u4 := disjoint_neighborFinset_of_walk3 hK3 hC5 h12 h23 h34
    exact false_of_four_disjoint_neighbors hdeg d1a d1u1 d1u4 dau1 dau4 du1u4
  · -- m = 5: {a, b, u1, u4} where a ∈ Sset (j+4), b ∈ Sset (j+1)
    intro j u0 u5 hfp hl hr
    obtain ⟨u4, ⟨u3, ⟨u2, ⟨u1, ⟨u0', ⟨rfl, hu0⟩, _, hu1, h01⟩, _, hu2, h12⟩, _, hu3, h23⟩,
      _, hu4, h34⟩, _, hu5, h45⟩ := hfp
    obtain ⟨z1, a, ha, hu0z1, hz1a⟩ := hl
    obtain ⟨z2, b, hb, hu5z2, hz2b⟩ := hr
    have hb1 : b ∈ Sset G v (j + 1) := by
      simpa [show j + natToFin7 5 + 3 = j + 1 by fin_cases j <;> decide] using hb
    have hu1' : u1 ∈ Uset G v (j + 1) := by
      simpa [show j + natToFin7 1 = j + 1 by fin_cases j <;> decide] using hu1
    have hu4' : u4 ∈ Uset G v (j + 4) := by
      simpa [show j + natToFin7 4 = j + 4 by fin_cases j <;> decide] using hu4
    obtain ⟨_, ⟨s1, hs1, hu1s1⟩, _⟩ := (mem_Uset G).mp hu1'
    obtain ⟨_, ⟨s4, hs4, hu4s4⟩, _⟩ := (mem_Uset G).mp hu4'
    have dab : Disjoint (G.neighborFinset a) (G.neighborFinset b) := by
      have ha1 : G.Adj a (v (j + 3)) := by
        simpa [show j + 4 - 1 = j + 3 by fin_cases j <;> decide] using ((mem_Sset G).mp ha).1
      have hb2 : G.Adj (v (j + 2)) b := by
        simpa [show j + 1 + 1 = j + 2 by fin_cases j <;> decide] using ((mem_Sset G).mp hb1).2.symm
      exact disjoint_neighborFinset_of_walk3 hK3 hC5 ha1
        (by simpa [show j + 2 + 1 = j + 3 by fin_cases j <;> decide] using (hv (j + 2)).symm) hb2
    have dau1 : Disjoint (G.neighborFinset a) (G.neighborFinset u1) :=
      disjoint_neighborFinset_of_walk3 hK3 hC5 hz1a.symm hu0z1.symm h01
    have dau4 : Disjoint (G.neighborFinset a) (G.neighborFinset u4) :=
      disjoint_neighborFinset_of_walk3 hK3 hC5 ((mem_Sset G).mp ha).1
        ((mem_Sset G).mp hs4).1.symm hu4s4.symm
    have dbu1 : Disjoint (G.neighborFinset b) (G.neighborFinset u1) :=
      disjoint_neighborFinset_of_walk3 hK3 hC5 ((mem_Sset G).mp hb1).1
        ((mem_Sset G).mp hs1).1.symm hu1s1.symm
    have dbu4 : Disjoint (G.neighborFinset b) (G.neighborFinset u4) :=
      disjoint_neighborFinset_of_walk3 hK3 hC5 hz2b.symm hu5z2.symm h45.symm
    have du1u4 := disjoint_neighborFinset_of_walk3 hK3 hC5 h12 h23 h34
    exact false_of_four_disjoint_neighbors hdeg dab dau1 dau4 dbu1 dbu4 du1u4
  · -- m ≥ 6: all 7 sets Uset k are nonempty -> 7 * δ ≤ |S| + 3 |R| -> 21 * δ ≤ 5 n!
    classical
    intro j u w hfp _ _
    have hnonempty : ∀ k : Fin 7, (Uset G v k).Nonempty := by
      have hcollect : ∀ (t : ℕ) (x : V), ForwardPath G v j t u x →
          ∀ d : ℕ, d ≤ t → (Uset G v (j + natToFin7 d)).Nonempty := by
        intro t
        induction t with
        | zero =>
          intro x hx d hd
          have hd0 : d = 0 := by omega
          subst hd0
          exact ⟨x, by simpa [natToFin7_zero] using hx.1 ▸ hx.2⟩
        | succ t ih =>
          intro x hx d hd
          obtain ⟨y, hy, _, hxU, _⟩ := hx
          by_cases hdt : d = t + 1
          · subst hdt; exact ⟨x, hxU⟩
          · exact ih y hy d (by omega)
      intro k
      let d : ℕ := (k - j).1
      have hd_lt : d < 7 := (k - j).isLt
      have hd_le : d ≤ m' + 6 := by omega
      have hk_eq : j + natToFin7 d = k := by
        rw [natToFin7_val (k - j), add_sub_cancel]
      rw [← hk_eq]
      exact hcollect (m' + 6) w hfp d hd_le
    choose rep hrep using hnonempty
    have hcard_nb : ∀ z : V,
        #(Finset.univ.filter fun k : Fin 7 ↦ G.Adj z (rep k)) ≤
          if z ∈ Sfull G v then 1 else 3 := by
      intro z
      split_ifs with hzS
      · rw [Sfull, Finset.mem_biUnion] at hzS
        obtain ⟨k₀, _, hzk₀⟩ := hzS
        refine (Finset.card_le_card (t := {k₀}) fun k hk ↦ ?_).trans (by simp)
        have hzk : G.Adj z (rep k) := (Finset.mem_filter.mp hk).2
        rw [Finset.mem_singleton]
        by_contra hne
        exact ((mem_Uset G).mp (hrep k)).2.2 k₀ (Ne.symm hne) z hzk₀ hzk.symm
      · rcases mem_Tset_or_Uset G hv hK3 hC5 hdeg z with ⟨i, hzi⟩ | ⟨i, hzi⟩
        · refine (Finset.card_le_card (t := {i, i - 2, i + 2}) fun k hk ↦ ?_).trans
            (by exact Finset.card_le_three)
          have hzk : G.Adj (rep k) z := ((Finset.mem_filter.mp hk).2).symm
          rcases Uset_adj_Tset_cases G hv hK3 hC5 (hrep k) hzi hzk with h | h | h
          · simp [h]
          · have hk' : k = i + 2 := by revert h; fin_cases i <;> fin_cases k <;> decide
            simp [hk']
          · have hk' : k = i - 2 := by revert h; fin_cases i <;> fin_cases k <;> decide
            simp [hk']
        · by_cases hboth : G.Adj z (rep (i - 3)) ∧ G.Adj z (rep (i + 3))
          · exact absurd (rightForced_of_adj_Uset G (hrep (i + 3)) hboth.2)
              (fun hr ↦ not_leftForced_and_rightForced G hv hK3 hC5 hdeg hzi
                (leftForced_of_adj_Uset G (hrep (i - 3)) hboth.1) hr)
          · rcases not_and_or.mp hboth with hnoL | hnoR
            · refine (Finset.card_le_card (t := {i + 1, i - 1, i + 3}) fun k hk ↦ ?_).trans
                (by exact Finset.card_le_three)
              have hzk : G.Adj z (rep k) := (Finset.mem_filter.mp hk).2
              rcases Uset_adj_Uset_cases G hv hK3 hC5 hzi (hrep k) hzk with h | h | h | h
              · simp [h]
              · simp [h]
              · simp [h]
              · subst h; exact absurd hzk hnoL
            · refine (Finset.card_le_card (t := {i + 1, i - 1, i - 3}) fun k hk ↦ ?_).trans
                (by exact Finset.card_le_three)
              have hzk : G.Adj z (rep k) := (Finset.mem_filter.mp hk).2
              rcases Uset_adj_Uset_cases G hv hK3 hC5 hzi (hrep k) hzk with h | h | h | h
              · simp [h]
              · simp [h]
              · subst h; exact absurd hzk hnoR
              · simp [h]
    have h7U : 7 * G.minDegree ≤ #(Sfull G v) + 3 * #(Rset G v) := by
      calc
        7 * G.minDegree = ∑ _k : Fin 7, G.minDegree := by simp
        _ ≤ ∑ k : Fin 7, G.degree (rep k) := Finset.sum_le_sum fun k _ ↦ G.minDegree_le_degree _
        _ = ∑ k : Fin 7, ∑ z : V, if G.Adj z (rep k) then 1 else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
          congr 1; ext z; simp [G.mem_neighborFinset, adj_comm]
        _ = ∑ z : V, ∑ k : Fin 7, if G.Adj z (rep k) then 1 else 0 := Finset.sum_comm
        _ = ∑ z : V, #(Finset.univ.filter fun k : Fin 7 ↦ G.Adj z (rep k)) := by
          refine Finset.sum_congr rfl fun z _ ↦ by rw [Finset.sum_boole, Nat.cast_id]
        _ ≤ ∑ z : V, if z ∈ Sfull G v then 1 else 3 :=
          Finset.sum_le_sum fun z _ ↦ hcard_nb z
        _ = #(Sfull G v) + 3 * #(Rset G v) := by
          have hpart : ∑ z : V, (if z ∈ Sfull G v then 1 else 3) =
              (∑ _z ∈ Sfull G v, 1) + (∑ _z ∈ Rset G v, 3) := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun z ↦ z ∈ Sfull G v)]
            congr 1
            · rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
              exact Finset.sum_congr rfl fun z hz ↦ by simp only [hz, ite_true]
            · have hR : Finset.univ.filter (fun z ↦ z ∉ Sfull G v) = Rset G v := by
                ext z; simp [Rset]
              rw [hR]
              exact Finset.sum_congr rfl fun z hz ↦ by
                simp only [(Finset.mem_sdiff.mp hz).2, ite_false]
          rw [hpart]
          simp [mul_comm]
    have h7C := seven_mul_minDegree_le_two_S_add_R G hv hK3 hC5
    have hSR : #(Sfull G v) + #(Rset G v) = Fintype.card V := by
      have hdisj : Disjoint (Sfull G v) (Rset G v) := Finset.disjoint_sdiff
      have hunion : Sfull G v ∪ Rset G v = Finset.univ := by
        rw [Rset, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    omega

end CycleSevenStructure

/-- **Chen–Jin–Koh / Häggkvist `C_7`-homomorphism theorem**: every finite `{K_3, C_5}`-free simple
graph `G` with `Fintype.card V < 4 * G.minDegree` admits a graph homomorphism into `cycleGraph 7`.
-/
theorem nonempty_hom_cycleGraph_seven_of_minDegree_gt_quarter {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hK3 : (⊤ : SimpleGraph (Fin 3)).Free G) (hC5 : (cycleGraph 5).Free G)
    (hdeg : Fintype.card V < 4 * G.minDegree) :
    Nonempty (G →g cycleGraph 7) := by
  classical
  by_cases hbip : G.Colorable 2
  · exact nonempty_hom_cycleGraph_seven_of_colorable_two hbip
  obtain ⟨v, _, hv⟩ := exists_cycleSeven_of_not_colorable_two hK3 hC5 hdeg hbip
  -- Reachable from a left-forced vertex via a forward path in U
  let isReachLeft : V → Prop := fun w ↦
    ∃ (m : ℕ) (j : Fin 7) (u : V), ForwardPath G v j m u w ∧ LeftForced G v j u
  let φ : V → Fin 7 := fun w ↦
    if hT : ∃ i : Fin 7, w ∈ Tset G v i then
      Classical.choose hT
    else
      let j := Classical.choose ((mem_Tset_or_Uset G hv hK3 hC5 hdeg w).resolve_left hT)
      if isReachLeft w then j - 1 else j + 1
  have hφ_T : ∀ {w : V} {i : Fin 7}, w ∈ Tset G v i → φ w = i := by
    intro w i hi
    have hT : ∃ k : Fin 7, w ∈ Tset G v k := ⟨i, hi⟩
    simp only [φ, hT, dite_true]
    exact Tset_unique G hv hK3 hC5 (Classical.choose_spec hT) hi
  have hφ_U : ∀ {w : V} {j : Fin 7}, w ∈ Uset G v j →
      φ w = if isReachLeft w then j - 1 else j + 1 := by
    intro w j hj
    have hT : ¬ ∃ i : Fin 7, w ∈ Tset G v i := by
      rintro ⟨i, hi⟩; exact Tset_disjoint_Uset G hi hj
    simp only [φ, hT, dite_false]
    have hj_eq : Classical.choose ((mem_Tset_or_Uset G hv hK3 hC5 hdeg w).resolve_left hT) = j :=
      Uset_unique G (Classical.choose_spec ((mem_Tset_or_Uset G hv hK3 hC5 hdeg w).resolve_left hT))
        hj
    rw [hj_eq]
  have hnot_right_if_reach : ∀ {w : V} {j : Fin 7}, w ∈ Uset G v j → isReachLeft w →
      ¬ RightForced G v j w := by
    intro w j hj ⟨m, j₀, u₀, hfp, hl⟩ hr
    have hfp_U : w ∈ Uset G v (j₀ + natToFin7 m) := by
      cases m with
      | zero => rcases hfp with ⟨rfl, hu0⟩; simpa [natToFin7_zero] using hu0
      | succ m' => exact hfp.choose_spec.2.2.1
    have hjeq : j₀ + natToFin7 m = j := Uset_unique G hfp_U hj
    exact no_forwardPath_left_to_right G hv hK3 hC5 hdeg m j₀ u₀ w hfp hl (hjeq.symm ▸ hr)
  have hreach_step : ∀ {u w : V} {j : Fin 7}, u ∈ Uset G v j → w ∈ Uset G v (j + 1) →
      G.Adj u w → isReachLeft u → isReachLeft w := by
    intro u w j hu hw huw ⟨m, j₀, u₀, hfp, hl⟩
    have hu_mem : u ∈ Uset G v (j₀ + natToFin7 m) := by
      cases m with
      | zero => rcases hfp with ⟨rfl, hu0⟩; simpa [natToFin7_zero] using hu0
      | succ m' => exact hfp.choose_spec.2.2.1
    have hjeq : j₀ + natToFin7 m = j := Uset_unique G hu_mem hu
    refine ⟨m + 1, j₀, u₀, ?_, hl⟩
    refine ⟨u, hfp, hjeq.symm ▸ hu, ?_, huw⟩
    have hnext : j₀ + natToFin7 (m + 1) = j + 1 := by
      rw [natToFin7_succ, ← add_assoc, hjeq]
    rwa [hnext]
  refine ⟨⟨φ, fun {u w} huw ↦ ?_⟩⟩
  rcases mem_Tset_or_Uset G hv hK3 hC5 hdeg u with ⟨i, hu⟩ | ⟨j, hu⟩
  · rcases mem_Tset_or_Uset G hv hK3 hC5 hdeg w with ⟨k, hw⟩ | ⟨k, hw⟩
    · rw [hφ_T hu, hφ_T hw, cycleGraph_seven_adj_iff]
      exact Tset_adj_iff_consec G hv hK3 hC5 hu hw huw
    · rw [hφ_T hu, hφ_U hw]
      rcases Uset_adj_Tset_cases G hv hK3 hC5 hw hu huw.symm with h | h | h
      · subst h
        split_ifs
        · exact cycleGraph_seven_adj_sub_one i
        · exact cycleGraph_seven_adj_add_one i
      · subst h
        have hrl : isReachLeft w := ⟨0, k, w, ⟨rfl, hw⟩, leftForced_of_adj_Tset G hu huw.symm⟩
        simp only [hrl, ite_true, cycleGraph_seven_adj_iff]
        exact Or.inl (by fin_cases k <;> decide)
      · subst h
        have hnrl : ¬ isReachLeft w := fun hrl ↦
          hnot_right_if_reach hw hrl (rightForced_of_adj_Tset G hu huw.symm)
        simp only [hnrl, ite_false, cycleGraph_seven_adj_iff]
        exact Or.inr (by fin_cases k <;> decide)
  · rcases mem_Tset_or_Uset G hv hK3 hC5 hdeg w with ⟨k, hw⟩ | ⟨k, hw⟩
    · rw [hφ_U hu, hφ_T hw]
      rcases Uset_adj_Tset_cases G hv hK3 hC5 hu hw huw with h | h | h
      · subst h
        split_ifs
        · exact (cycleGraph_seven_adj_sub_one k).symm
        · exact (cycleGraph_seven_adj_add_one k).symm
      · subst h
        have hrl : isReachLeft u := ⟨0, j, u, ⟨rfl, hu⟩, leftForced_of_adj_Tset G hw huw⟩
        simp only [hrl, ite_true, cycleGraph_seven_adj_iff]
        exact Or.inr (by fin_cases j <;> decide)
      · subst h
        have hnrl : ¬ isReachLeft u := fun hrl ↦
          hnot_right_if_reach hu hrl (rightForced_of_adj_Tset G hw huw)
        simp only [hnrl, ite_false, cycleGraph_seven_adj_iff]
        exact Or.inl (by fin_cases j <;> decide)
    · rw [hφ_U hu, hφ_U hw]
      rcases Uset_adj_Uset_cases G hv hK3 hC5 hu hw huw with rfl | rfl | rfl | rfl
      · by_cases hru : isReachLeft u
        · have hrw : isReachLeft w := hreach_step hu hw huw hru
          simp only [hru, hrw, ite_true, cycleGraph_seven_adj_iff]
          exact Or.inl (by fin_cases j <;> decide)
        · simp only [hru, ite_false]
          split_ifs
          · rw [cycleGraph_seven_adj_iff]; exact Or.inr (by fin_cases j <;> decide)
          · rw [cycleGraph_seven_adj_iff]; exact Or.inl (by fin_cases j <;> decide)
      · by_cases hrw : isReachLeft w
        · have hru : isReachLeft u := hreach_step hw (by simpa using hu) huw.symm hrw
          simp only [hru, hrw, ite_true, cycleGraph_seven_adj_iff]
          exact Or.inr (by fin_cases j <;> decide)
        · simp only [hrw, ite_false]
          split_ifs
          · rw [cycleGraph_seven_adj_iff]; exact Or.inl (by fin_cases j <;> decide)
          · rw [cycleGraph_seven_adj_iff]; exact Or.inr (by fin_cases j <;> decide)
      · have hnru : ¬ isReachLeft u := fun hru ↦
          hnot_right_if_reach hu hru (rightForced_of_adj_Uset G hw huw)
        have hrw : isReachLeft w :=
          ⟨0, j + 3, w, ⟨rfl, hw⟩,
            leftForced_of_adj_Uset G (by simpa [add_sub_cancel_right] using hu) huw.symm⟩
        simp only [hnru, hrw, ite_false, ite_true, cycleGraph_seven_adj_iff]
        exact Or.inl (by fin_cases j <;> decide)
      · have hru : isReachLeft u :=
          ⟨0, j, u, ⟨rfl, hu⟩, leftForced_of_adj_Uset G hw huw⟩
        have hnrw : ¬ isReachLeft w := fun hrw ↦
          hnot_right_if_reach hw hrw
            (rightForced_of_adj_Uset G (by simpa [sub_add_cancel] using hu) huw.symm)
        simp only [hru, hnrw, ite_true, ite_false, cycleGraph_seven_adj_iff]
        exact Or.inr (by fin_cases j <;> decide)

section SubsetCompatHom

/-- The `21` non-isolated subsets of `Fin 7` under step-`2` incompatibility:
`0 ↦ {a - 1, a + 1}`, `1 ↦ {a - 2, a + 2}`, `2 ↦ {a - 2, a, a + 2}`. -/
private def validSet (a : Fin 7) : Fin 3 → Finset (Fin 7)
  | 0 => {a - 1, a + 1}
  | 1 => {a - 2, a + 2}
  | 2 => {a - 2, a, a + 2}

/-- Target vertex in `cycleGraph 7` for each of the `21` valid subsets. -/
private def validColor (a : Fin 7) : Fin 3 → Fin 7
  | 0 => a
  | 1 => a + 1
  | 2 => a + 1

private lemma validSet_injective :
    Function.Injective (fun p : Fin 7 × Fin 3 ↦ validSet p.1 p.2) := by
  intro ⟨a, t⟩ ⟨b, s⟩ h
  revert h
  fin_cases a <;> fin_cases b <;> fin_cases t <;> fin_cases s <;> decide

private def pairGood (i j : Fin 7) : Finset (Fin 7) :=
  Finset.univ.filter fun k ↦
    k ≠ i ∧ k ≠ i + 2 ∧ k ≠ i - 2 ∧ k ≠ j ∧ k ≠ j + 2 ∧ k ≠ j - 2

private lemma pairGood_classify (i j : Fin 7) (hij : i ≠ j) (h2 : 2 ≤ #(pairGood i j)) :
    ∃ c : Fin 7, pairGood i j = {c - 1, c + 1} ∨ pairGood i j = {c - 2, c, c + 2} := by
  revert hij h2
  fin_cases i <;> fin_cases j <;> decide

private lemma exists_validSet_of_subset_triple {A : Finset (Fin 7)} {c : Fin 7}
    (h2 : 2 ≤ #A) (hsub : A ⊆ ({c - 2, c, c + 2} : Finset (Fin 7))) :
    ∃ p : Fin 7 × Fin 3, A = validSet p.1 p.2 := by
  by_cases h1 : c - 2 ∈ A <;> by_cases h2' : c ∈ A <;> by_cases h3 : c + 2 ∈ A
  · refine ⟨(c, 2), Finset.Subset.antisymm hsub fun x hx ↦ ?_⟩
    simp only [validSet, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · refine ⟨(c - 1, 0), Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
    · have hxc := hsub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxc
      simp only [validSet, Finset.mem_insert, Finset.mem_singleton]
      rcases hxc with hx1 | hx2 | hx3
      · left; rw [hx1]; fin_cases c <;> decide
      · right; rw [hx2]; fin_cases c <;> decide
      · exact (h3 (hx3 ▸ hx)).elim
    · simp only [validSet, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx1 | hx2
      · rw [hx1, show c - 1 - 1 = c - 2 by fin_cases c <;> decide]; exact h1
      · rw [hx2, show c - 1 + 1 = c by fin_cases c <;> decide]; exact h2'
  · refine ⟨(c, 1), Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
    · have hxc := hsub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxc
      simp only [validSet, Finset.mem_insert, Finset.mem_singleton]
      rcases hxc with hx1 | hx2 | hx3
      · exact Or.inl hx1
      · exact (h2' (hx2 ▸ hx)).elim
      · exact Or.inr hx3
    · simp only [validSet, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  · have hle : #A ≤ 1 := by
      have hsub1 : A ⊆ ({c - 2} : Finset (Fin 7)) := fun x hx ↦ by
        have hxc := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxc ⊢
        rcases hxc with hx1 | hx2 | hx3
        · exact hx1
        · exact (h2' (hx2 ▸ hx)).elim
        · exact (h3 (hx3 ▸ hx)).elim
      exact (Finset.card_le_card hsub1).trans (by simp)
    omega
  · refine ⟨(c + 1, 0), Finset.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
    · have hxc := hsub hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxc
      simp only [validSet, Finset.mem_insert, Finset.mem_singleton]
      rcases hxc with hx1 | hx2 | hx3
      · exact (h1 (hx1 ▸ hx)).elim
      · left; rw [hx2]; fin_cases c <;> decide
      · right; rw [hx3]; fin_cases c <;> decide
    · simp only [validSet, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx1 | hx2
      · rw [hx1, show c + 1 - 1 = c by fin_cases c <;> decide]; exact h2'
      · rw [hx2, show c + 1 + 1 = c + 2 by fin_cases c <;> decide]; exact h3
  · have hle : #A ≤ 1 := by
      have hsub1 : A ⊆ ({c} : Finset (Fin 7)) := fun x hx ↦ by
        have hxc := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxc ⊢
        rcases hxc with hx1 | hx2 | hx3
        · exact (h1 (hx1 ▸ hx)).elim
        · exact hx2
        · exact (h3 (hx3 ▸ hx)).elim
      exact (Finset.card_le_card hsub1).trans (by simp)
    omega
  · have hle : #A ≤ 1 := by
      have hsub1 : A ⊆ ({c + 2} : Finset (Fin 7)) := fun x hx ↦ by
        have hxc := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxc ⊢
        rcases hxc with hx1 | hx2 | hx3
        · exact (h1 (hx1 ▸ hx)).elim
        · exact (h2' (hx2 ▸ hx)).elim
        · exact hx3
      exact (Finset.card_le_card hsub1).trans (by simp)
    omega
  · have hle : #A = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        have hxc := hsub hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxc
        rcases hxc with hx1 | hx2 | hx3
        · exact h1 (hx1 ▸ hx)
        · exact h2' (hx2 ▸ hx)
        · exact h3 (hx3 ▸ hx))
    omega

private lemma exists_validSet_of_compat {A B : Finset (Fin 7)}
    (hA : 2 ≤ #A) (hB : 2 ≤ #B)
    (h : ∀ i ∈ A, ∀ j ∈ B, j ≠ i ∧ j ≠ i + 2 ∧ j ≠ i - 2) :
    ∃ p : Fin 7 × Fin 3, A = validSet p.1 p.2 := by
  obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := Finset.one_lt_card.mp (by omega : 1 < #B)
  have hsub : A ⊆ pairGood j₁ j₂ := fun i hi ↦ by
    have h1 := h i hi j₁ hj₁
    have h2 := h i hi j₂ hj₂
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact h1.1.symm
    · intro heq; exact h1.2.2 (by rw [heq]; fin_cases j₁ <;> decide)
    · intro heq; exact h1.2.1 (by rw [heq]; fin_cases j₁ <;> decide)
    · exact h2.1.symm
    · intro heq; exact h2.2.2 (by rw [heq]; fin_cases j₂ <;> decide)
    · intro heq; exact h2.2.1 (by rw [heq]; fin_cases j₂ <;> decide)
  obtain ⟨c, hc | hc⟩ := pairGood_classify j₁ j₂ hjne (hA.trans (Finset.card_le_card hsub))
  · rw [hc] at hsub
    have hcard_pair : #({c - 1, c + 1} : Finset (Fin 7)) = 2 := by fin_cases c <;> decide
    have heq : A = {c - 1, c + 1} := Finset.eq_of_subset_of_card_le hsub (by omega)
    exact ⟨(c, 0), heq⟩
  · rw [hc] at hsub
    exact exists_validSet_of_subset_triple hA hsub

private lemma validColor_adj_of_compat (p q : Fin 7 × Fin 3)
    (h : ∀ i ∈ validSet p.1 p.2, ∀ j ∈ validSet q.1 q.2, j ≠ i ∧ j ≠ i + 2 ∧ j ≠ i - 2) :
    (cycleGraph 7).Adj (validColor p.1 p.2) (validColor q.1 q.2) := by
  rcases p with ⟨a, t⟩
  rcases q with ⟨b, s⟩
  revert h
  decide +revert

/-- Explicit `Fin 7` color assignment for subsets of `Fin 7`. -/
private noncomputable def subsetColor (S : Finset (Fin 7)) : Fin 7 :=
  if h : ∃ p : Fin 7 × Fin 3, S = validSet p.1 p.2 then
    validColor (Classical.choose h).1 (Classical.choose h).2
  else 0

private lemma subsetColor_validSet (p : Fin 7 × Fin 3) :
    subsetColor (validSet p.1 p.2) = validColor p.1 p.2 := by
  have hex : ∃ q : Fin 7 × Fin 3, validSet p.1 p.2 = validSet q.1 q.2 := ⟨p, rfl⟩
  simp only [subsetColor, hex, dite_true]
  have heq : Classical.choose hex = p := validSet_injective (Classical.choose_spec hex).symm
  rw [heq]

/-- Any graph whose vertices carry subsets `I v ⊆ Fin 7` of size at least `2` such that adjacent
vertices have no elements at cyclic distance `0` or `2` admits a homomorphism into `cycleGraph 7`.
-/
theorem nonempty_hom_cycleGraph_seven_of_fin7_subsets {W : Type*} (G : SimpleGraph W)
    (I : W → Finset (Fin 7)) (hcard : ∀ w, 2 ≤ #(I w))
    (hadj : ∀ {u w}, G.Adj u w → ∀ i ∈ I u, ∀ j ∈ I w, j ≠ i ∧ j ≠ i + 2 ∧ j ≠ i - 2) :
    Nonempty (G →g cycleGraph 7) := by
  refine ⟨⟨fun w ↦ subsetColor (I w), fun {u w} huw ↦ ?_⟩⟩
  have hcompat := hadj huw
  have hcompat_symm : ∀ j ∈ I w, ∀ i ∈ I u, i ≠ j ∧ i ≠ j + 2 ∧ i ≠ j - 2 :=
    fun j hj i hi ↦ hadj huw.symm j hj i hi
  obtain ⟨p, hp⟩ := exists_validSet_of_compat (hcard u) (hcard w) hcompat
  obtain ⟨q, hq⟩ := exists_validSet_of_compat (hcard w) (hcard u) hcompat_symm
  rw [hp, hq, subsetColor_validSet, subsetColor_validSet]
  exact validColor_adj_of_compat p q (hp ▸ hq ▸ hcompat)

end SubsetCompatHom

end SimpleGraph
end PaperLib
