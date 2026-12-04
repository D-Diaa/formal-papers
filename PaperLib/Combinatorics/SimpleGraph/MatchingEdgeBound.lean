module

public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Prod

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matching-Edge Bounds, Parity Walks, and Connected Matchings

This module develops finite-set matching edge bounds from the Gallai–Edmonds structure theorem,
bounded-length parity walks in non-bipartite connected graphs, and monochromatic connected-matching
extractions in edge-labeled reduced graphs:

1. **Gallai–Edmonds matching–edge bound**: for any simple graph `H : SimpleGraph W` and finite
   subset `S : Finset W`, the number of ordered adjacent pairs inside `S` satisfies
   `∑ u ∈ S, (S.filter (H.Adj u)).card ≤ H.maxMatchedOn S * S.card`.
2. **Disjoint matching pairs**: `2 * t ≤ H.maxMatchedOn S` yields `t` vertex-disjoint edges inside
   `S`.
3. **Bounded-length parity walks**: any non-bipartite finite connected graph `G` on `U` admits an
   odd closed walk of length `< 2 * Fintype.card U` at any vertex and a walk of any requested parity
   of length `1 ≤ length < 3 * Fintype.card U` between distinct vertices.
4. **Monochromatic connected matchings with parity walks**: in an edge-labeled graph `R` on `Fin K`,
   dense `R` gives an even total-length connected matching, while dense induced sets across `2 ^ c`
   bipartition signatures give an odd total-length connected matching.

## Main declarations

* `SimpleGraph.maxMatchedOn_mono`
* `SimpleGraph.sum_card_filter_adj_le_maxMatchedOn_mul`
* `SimpleGraph.card_ordered_adj_le_maxMatchedOn_mul`
* `SimpleGraph.exists_disjoint_adj_pairs_of_le_maxMatchedOn`
* `SimpleGraph.Connected.exists_odd_closed_walk_length_lt`
* `SimpleGraph.Connected.exists_walk_parity_length_lt`
* `SimpleGraph.exists_even_cycle_walk_connectedMatching`
* `SimpleGraph.exists_odd_cycle_walk_connectedMatching`
-/

public section

namespace SimpleGraph

open Finset

section MatchingEdgeBound

variable {W : Type*}

/-- Maximum matching size on finite subsets is monotone with respect to subset inclusion. -/
theorem maxMatchedOn_mono {H : SimpleGraph W} {S₁ S₂ : Finset W} (hsub : S₁ ⊆ S₂) :
    H.maxMatchedOn S₁ ≤ H.maxMatchedOn S₂ := by
  obtain ⟨m, hm, hmax⟩ := H.exists_isMatchOn_maxMatchedOn S₁
  rw [← hmax, H.matchedOn_eq_of_isMatchOn hm hsub]
  exact H.matchedOn_le_maxMatchedOn (H.isMatchOn_mono hm hsub)

/-- Every vertex subset `S` has at most `H.maxMatchedOn S * S.card` ordered adjacent pairs. -/
theorem sum_card_filter_adj_le_maxMatchedOn_mul {H : SimpleGraph W} [DecidableRel H.Adj]
    (S : Finset W) :
    ∑ u ∈ S, (S.filter (H.Adj u)).card ≤ H.maxMatchedOn S * S.card := by
  classical
  set D := H.gallaiEdmondsD S
  set A := H.gallaiEdmondsA S
  set Comps := H.gallaiEdmondsComps S
  have hDsub : D ⊆ S := H.gallaiEdmondsD_subset S
  obtain ⟨hKprops, hKclosed, hKdisj, hKbiU⟩ := H.gallaiEdmondsComps_props S
  obtain ⟨-, hgeStruct⟩ := H.gallai_edmonds_structure S
  change Comps.biUnion id = D at hKbiU
  change S.card + A.card = H.maxMatchedOn S + Comps.card at hgeStruct
  have hSsplit : ∑ u ∈ S, (S.filter (H.Adj u)).card =
      ∑ u ∈ S \ D, (S.filter (H.Adj u)).card + ∑ u ∈ D, (S.filter (H.Adj u)).card := by
    rw [← sum_sdiff hDsub, add_comm]
  have hOutside : ∑ u ∈ S \ D, (S.filter (H.Adj u)).card ≤ (S \ D).card * S.card := by
    calc ∑ u ∈ S \ D, (S.filter (H.Adj u)).card
        ≤ ∑ _u ∈ S \ D, S.card := sum_le_sum fun u _ ↦ card_le_card (filter_subset _ _)
      _ = (S \ D).card * S.card := by simp [sum_const, smul_eq_mul]
  have hDsum : ∑ u ∈ D, (S.filter (H.Adj u)).card =
      ∑ K ∈ Comps, ∑ u ∈ K, (S.filter (H.Adj u)).card := by
    rw [← hKbiU]
    exact sum_biUnion fun K₁ hK₁ K₂ hK₂ hne ↦ hKdisj hK₁ hK₂ hne
  have hKbound : ∀ K ∈ Comps, ∑ u ∈ K, (S.filter (H.Adj u)).card ≤
      (K.card - 1) * S.card + K.card * A.card := by
    intro K hK
    have hKne : K.Nonempty := (hKprops K hK).1
    have hKsubD : K ⊆ D := (hKprops K hK).2.1
    have hKsubS : K ⊆ S := hKsubD.trans hDsub
    have hdeg : ∀ u ∈ K, (S.filter (H.Adj u)).card ≤ (K.card - 1) + A.card := by
      intro u hu
      have hsub : S.filter (H.Adj u) ⊆ K.erase u ∪ A := by
        intro v hv
        obtain ⟨hvS, hadj⟩ := mem_filter.1 hv
        by_cases hvD : v ∈ D
        · have hvK : v ∈ K := hKclosed K hK u hu v hvD hadj
          exact mem_union_left _ (mem_erase.2 ⟨(H.ne_of_adj hadj).symm, hvK⟩)
        · exact mem_union_right _ (H.mem_gallaiEdmondsA.2 ⟨hvS, hvD, u, hKsubD hu, hadj⟩)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by
        rw [card_erase_of_mem hu]))
    calc ∑ u ∈ K, (S.filter (H.Adj u)).card
        ≤ ∑ _u ∈ K, ((K.card - 1) + A.card) := sum_le_sum hdeg
      _ = K.card * (K.card - 1) + K.card * A.card := by
        simp [sum_const, smul_eq_mul, mul_add]
      _ ≤ S.card * (K.card - 1) + K.card * A.card :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_le_card hKsubS)) _
      _ = (K.card - 1) * S.card + K.card * A.card := by rw [mul_comm S.card]
  have hDcard : ∑ K ∈ Comps, K.card = D.card := by
    rw [← hKbiU]
    exact (card_biUnion (fun K₁ hK₁ K₂ hK₂ hne ↦ hKdisj hK₁ hK₂ hne)).symm
  have hCompsSum : ∑ u ∈ D, (S.filter (H.Adj u)).card ≤
      (∑ K ∈ Comps, (K.card - 1)) * S.card + D.card * A.card := by
    rw [hDsum]
    calc ∑ K ∈ Comps, ∑ u ∈ K, (S.filter (H.Adj u)).card
        ≤ ∑ K ∈ Comps, ((K.card - 1) * S.card + K.card * A.card) := sum_le_sum hKbound
      _ = ∑ K ∈ Comps, (K.card - 1) * S.card + ∑ K ∈ Comps, K.card * A.card := sum_add_distrib
      _ = (∑ K ∈ Comps, (K.card - 1)) * S.card + (∑ K ∈ Comps, K.card) * A.card := by
        rw [sum_mul, sum_mul]
      _ = (∑ K ∈ Comps, (K.card - 1)) * S.card + D.card * A.card := by rw [hDcard]
  have hDleS : D.card * A.card ≤ A.card * S.card := by
    rw [mul_comm A.card]
    exact Nat.mul_le_mul_right A.card (card_le_card hDsub)
  have hTotal : ∑ u ∈ S, (S.filter (H.Adj u)).card ≤
      ((S \ D).card + ∑ K ∈ Comps, (K.card - 1) + A.card) * S.card := by
    rw [hSsplit]
    calc ∑ u ∈ S \ D, (S.filter (H.Adj u)).card + ∑ u ∈ D, (S.filter (H.Adj u)).card
        ≤ (S \ D).card * S.card + ((∑ K ∈ Comps, (K.card - 1)) * S.card + D.card * A.card) :=
          Nat.add_le_add hOutside hCompsSum
      _ ≤ (S \ D).card * S.card + ((∑ K ∈ Comps, (K.card - 1)) * S.card + A.card * S.card) :=
          Nat.add_le_add_left (Nat.add_le_add_left hDleS _) _
      _ = ((S \ D).card + ∑ K ∈ Comps, (K.card - 1) + A.card) * S.card := by ring
  have hCompsPlus : ∑ K ∈ Comps, (K.card - 1) + Comps.card = D.card := by
    have h1 : ∀ K ∈ Comps, (K.card - 1) + 1 = K.card := fun K hK ↦
      Nat.sub_add_cancel (card_pos.2 (hKprops K hK).1)
    calc ∑ K ∈ Comps, (K.card - 1) + Comps.card
        = ∑ K ∈ Comps, ((K.card - 1) + 1) := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      _ = ∑ K ∈ Comps, K.card := sum_congr rfl h1
      _ = D.card := hDcard
  have hSsplitCard : (S \ D).card + D.card = S.card := card_sdiff_add_card_eq_card hDsub
  have hMatchEq : (S \ D).card + ∑ K ∈ Comps, (K.card - 1) + A.card = H.maxMatchedOn S := by
    omega
  rwa [hMatchEq] at hTotal

/-- The number of ordered `H`-adjacent pairs in `S ×ˢ S` is at most
`H.maxMatchedOn S * S.card`. -/
theorem card_ordered_adj_le_maxMatchedOn_mul {H : SimpleGraph W} [DecidableRel H.Adj]
    (S : Finset W) :
    ((S ×ˢ S).filter fun p ↦ H.Adj p.1 p.2).card ≤ H.maxMatchedOn S * S.card := by
  have hEq : ((S ×ˢ S).filter fun p ↦ H.Adj p.1 p.2).card =
      ∑ u ∈ S, (S.filter (H.Adj u)).card := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [card_filter]
  rw [hEq]
  exact sum_card_filter_adj_le_maxMatchedOn_mul S

/-- A matching bound `2 * t ≤ H.maxMatchedOn S` yields `t` pairwise vertex-disjoint `H`-edges
inside `S`. -/
theorem exists_disjoint_adj_pairs_of_le_maxMatchedOn {H : SimpleGraph W} {S : Finset W}
    {t : ℕ} (ht : 2 * t ≤ H.maxMatchedOn S) :
    ∃ a b : Fin t → W, Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
      ∀ i, a i ∈ S ∧ b i ∈ S ∧ H.Adj (a i) (b i) := by
  classical
  induction t generalizing S with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ t ih =>
    obtain ⟨m, hm, hmax⟩ := H.exists_isMatchOn_maxMatchedOn S
    have hpos : 0 < matchedOn S m := by omega
    rw [matchedOn_def, card_pos] at hpos
    obtain ⟨u, hu⟩ := hpos
    rw [mem_filter] at hu
    obtain ⟨huS, huSome⟩ := hu
    cases hmu : m u with
    | none => simp [hmu] at huSome
    | some v =>
      have hvS : v ∈ S := (hm.1 u v hmu).2.1
      have huv : H.Adj u v := (hm.1 u v hmu).2.2
      have hmv : m v = some u := hm.2 u v hmu
      have huv_ne : u ≠ v := H.ne_of_adj huv
      let T : Finset W := (S.erase u).erase v
      let m' : W → Option W := fun x ↦ if x = u ∨ x = v then none else m x
      have hm' : H.IsMatchOn T m' := by
        refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
        · dsimp [m'] at hxy
          split_ifs at hxy with hxu
          have hx_ne : x ≠ u ∧ x ≠ v := not_or.1 hxu
          have hmy : m y = some x := hm.2 x y hxy
          have hy_ne : y ≠ u ∧ y ≠ v := ⟨fun hyu ↦ by
            rw [hyu] at hmy; rw [hmu] at hmy
            exact hx_ne.2 (Option.some.inj hmy).symm,
            fun hyv ↦ by
              rw [hyv] at hmy; rw [hmv] at hmy
              exact hx_ne.1 (Option.some.inj hmy).symm⟩
          obtain ⟨hxS, hyS, hadj⟩ := hm.1 x y hxy
          exact ⟨mem_erase.2 ⟨hx_ne.2, mem_erase.2 ⟨hx_ne.1, hxS⟩⟩,
            mem_erase.2 ⟨hy_ne.2, mem_erase.2 ⟨hy_ne.1, hyS⟩⟩, hadj⟩
        · dsimp [m'] at hxy ⊢
          split_ifs at hxy with hxu
          have hx_ne : x ≠ u ∧ x ≠ v := not_or.1 hxu
          have hmy : m y = some x := hm.2 x y hxy
          have hy_ne : ¬ (y = u ∨ y = v) := by
            rintro (rfl | rfl)
            · rw [hmu] at hmy; exact hx_ne.2 (Option.some.inj hmy).symm
            · rw [hmv] at hmy; exact hx_ne.1 (Option.some.inj hmy).symm
          rw [ite_eq_right hy_ne, hmy]
      have hcard_eq : matchedOn T m' + 2 = matchedOn S m := by
        have hF : S.filter (fun x ↦ (m x).isSome) =
            insert u (insert v (T.filter fun x ↦ (m' x).isSome)) := by
          ext x
          simp only [mem_filter, mem_insert, T, mem_erase, m']
          constructor
          · rintro ⟨hxS, hmx⟩
            by_cases hxu : x = u
            · exact Or.inl hxu
            · by_cases hxv : x = v
              · exact Or.inr (Or.inl hxv)
              · refine Or.inr (Or.inr ⟨⟨hxv, hxu, hxS⟩, ?_⟩)
                simp [hxu, hxv, hmx]
          · rintro (rfl | rfl | ⟨⟨hxv, hxu, hxS⟩, hmx⟩)
            · exact ⟨huS, by simp [hmu]⟩
            · exact ⟨hvS, by simp [hmv]⟩
            · refine ⟨hxS, ?_⟩
              simp only [hxu, hxv, or_self, ↓reduceIte] at hmx
              exact hmx
        have hu_notin : u ∉ insert v (T.filter fun x ↦ (m' x).isSome) := by
          simp [huv_ne, T]
        have hv_notin : v ∉ T.filter fun x ↦ (m' x).isSome := by
          simp [T]
        rw [matchedOn_def, matchedOn_def, hF, card_insert_of_notMem hu_notin,
          card_insert_of_notMem hv_notin]
      have ht' : 2 * t ≤ H.maxMatchedOn T := by
        have hle := H.matchedOn_le_maxMatchedOn hm'
        omega
      obtain ⟨a', b', ha', hb', hdisj', hpair'⟩ := ih ht'
      let a : Fin (t + 1) → W := Fin.cases u a'
      let b : Fin (t + 1) → W := Fin.cases v b'
      have haT : ∀ i : Fin t, a' i ≠ u ∧ a' i ≠ v := fun i ↦ by
        have hmem := (hpair' i).1
        simp only [T, mem_erase] at hmem
        exact ⟨hmem.2.1, hmem.1⟩
      have hbT : ∀ i : Fin t, b' i ≠ u ∧ b' i ≠ v := fun i ↦ by
        have hmem := (hpair' i).2.1
        simp only [T, mem_erase] at hmem
        exact ⟨hmem.2.1, hmem.1⟩
      refine ⟨a, b, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => rfl
          | succ j' => exact absurd hij.symm (haT j').1
        | succ i' =>
          induction j using Fin.cases with
          | zero => exact absurd hij (haT i').1
          | succ j' => exact congrArg Fin.succ (ha' hij)
      · intro i j hij
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => rfl
          | succ j' => exact absurd hij.symm (hbT j').2
        | succ i' =>
          induction j using Fin.cases with
          | zero => exact absurd hij (hbT i').2
          | succ j' => exact congrArg Fin.succ (hb' hij)
      · intro i j
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact huv_ne
          | succ j' => exact (hbT j').1.symm
        | succ i' =>
          induction j using Fin.cases with
          | zero => exact (haT i').2
          | succ j' => exact hdisj' i' j'
      · intro i
        refine Fin.cases ⟨huS, hvS, huv⟩ (fun i' ↦ ?_) i
        obtain ⟨haS, hbS, hadj⟩ := hpair' i'
        exact ⟨erase_subset _ _ (erase_subset _ _ haS),
          erase_subset _ _ (erase_subset _ _ hbS), hadj⟩

end MatchingEdgeBound

section ParityWalks

private lemma walk_parity_of_twoColoring {U : Type*} {G : SimpleGraph U}
    (c : G.Coloring (Fin 2)) :
    ∀ {u v : U} (w : G.Walk u v), w.length % 2 = 0 ↔ c u = c v
  | _, _, .nil => by simp
  | u, v, .cons (v := m) hadj w => by
    have ih := walk_parity_of_twoColoring c w
    have hne : c u ≠ c m := c.valid hadj
    have hne_val : (c u).1 ≠ (c m).1 := fun h ↦ hne (Fin.ext h)
    have hcu := Fin.isLt (c u)
    have hcm := Fin.isLt (c m)
    have hcv := Fin.isLt (c v)
    simp only [Walk.length_cons]
    have hiff : (c u = c v) ↔ ((c u).1 = (c v).1) := Fin.ext_iff
    have hiff2 : (c m = c v) ↔ ((c m).1 = (c v).1) := Fin.ext_iff
    omega

/-- A non-bipartite finite connected graph contains an odd closed walk of length less than
`2 * Fintype.card U` based at any vertex. -/
theorem Connected.exists_odd_closed_walk_length_lt {U : Type*} [Fintype U]
    {G : SimpleGraph U} (hG : G.Connected) (hnb : ¬ G.IsBipartite) (u : U) :
    ∃ c : G.Walk u u, Odd c.length ∧ c.length < 2 * Fintype.card U := by
  let col : U → Fin 2 := fun x ↦ ⟨G.dist u x % 2, Nat.mod_lt _ (by decide)⟩
  have hbad : ∃ x y, G.Adj x y ∧ col x = col y := by
    by_contra! hgood
    exact hnb ⟨Coloring.mk col fun {x y} hadj ↦ hgood x y hadj⟩
  obtain ⟨x, y, hadj, hcol⟩ := hbad
  obtain ⟨p, hplen⟩ := hG.exists_walk_length_eq_dist u x
  obtain ⟨q, hqlen⟩ := hG.exists_walk_length_eq_dist u y
  have hpPath : p.IsPath := Walk.isPath_of_length_eq_dist p hplen
  have hqPath : q.IsPath := Walk.isPath_of_length_eq_dist q hqlen
  have hplen_lt : p.length < Fintype.card U := hpPath.length_lt
  have hqlen_lt : q.length < Fintype.card U := hqPath.length_lt
  have hmod : G.dist u x % 2 = G.dist u y % 2 := by
    simpa [col, Fin.ext_iff] using hcol
  refine ⟨(p.concat hadj).append q.reverse, ?_, ?_⟩
  · rw [Walk.length_append, Walk.length_concat, Walk.length_reverse, hplen, hqlen]
    rw [Nat.odd_iff]
    omega
  · rw [Walk.length_append, Walk.length_concat, Walk.length_reverse]
    omega

/-- Any two distinct vertices in a non-bipartite finite connected graph are joined by a walk of
any desired parity and positive length strictly less than `3 * Fintype.card U`. -/
theorem Connected.exists_walk_parity_length_lt {U : Type*} [Fintype U]
    {G : SimpleGraph U} (hG : G.Connected) (hnb : ¬ G.IsBipartite) {u v : U}
    (huv : u ≠ v) (par : ℕ) :
    ∃ w : G.Walk u v, 1 ≤ w.length ∧ w.length < 3 * Fintype.card U ∧
      w.length % 2 = par % 2 := by
  obtain ⟨p, hplen⟩ := hG.exists_walk_length_eq_dist u v
  have hpPath : p.IsPath := Walk.isPath_of_length_eq_dist p hplen
  have hp_pos : 1 ≤ p.length := by
    have : 0 < G.dist u v := (hG u v).pos_dist_of_ne huv
    omega
  have hp_lt : p.length < Fintype.card U := hpPath.length_lt
  by_cases hpar : p.length % 2 = par % 2
  · exact ⟨p, hp_pos, by omega, hpar⟩
  · obtain ⟨c, hc_odd, hc_lt⟩ := hG.exists_odd_closed_walk_length_lt hnb u
    refine ⟨c.append p, ?_, ?_, ?_⟩
    · rw [Walk.length_append]; omega
    · rw [Walk.length_append]; omega
    · rw [Walk.length_append]
      rw [Nat.odd_iff] at hc_odd
      omega

end ParityWalks

section ConnectedMatchingWalks

private noncomputable def compFinset {K : ℕ} (G : SimpleGraph (Fin K))
    (C : G.ConnectedComponent) : Finset (Fin K) :=
  @Finset.filter (Fin K) (fun v ↦ G.connectedComponentMk v = C) (Classical.decPred _) Finset.univ

private lemma mem_compFinset {K : ℕ} {G : SimpleGraph (Fin K)} {C : G.ConnectedComponent}
    {v : Fin K} : v ∈ compFinset G C ↔ v ∈ C.supp := by
  classical
  simp [compFinset, ConnectedComponent.mem_supp_iff]

private lemma sum_card_filter_adj_eq_twice_edges {K : ℕ} (R : SimpleGraph (Fin K))
    [DecidableRel R.Adj] :
    ∑ u : Fin K, (Finset.univ.filter (R.Adj u)).card = 2 * R.edgeFinset.card := by
  have hdeg : ∀ u : Fin K, (Finset.univ.filter (R.Adj u)).card = R.degree u := by
    intro u
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext v
    simp [mem_neighborFinset]
  simp_rw [hdeg]
  exact R.sum_degrees_eq_twice_card_edges

private lemma card_filter_adj_eq_sum_labelGraph {c K : ℕ} {R : SimpleGraph (Fin K)}
    [DecidableRel R.Adj] (C_R : R.EdgeLabeling (Fin c)) (u : Fin K) :
    (Finset.univ.filter (R.Adj u)).card =
      ∑ col : Fin c, (Finset.univ.filter ((C_R.labelGraph col).Adj u)).card := by
  classical
  have hpart : Finset.univ.filter (R.Adj u) =
      (Finset.univ : Finset (Fin c)).biUnion
        fun col ↦ Finset.univ.filter ((C_R.labelGraph col).Adj u) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, EdgeLabeling.labelGraph_adj]
    exact ⟨fun h ↦ ⟨C_R ⟨s(u, v), h⟩, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin c))
      (fun col ↦ Finset.univ.filter ((C_R.labelGraph col).Adj u)) := by
    intro col₁ _ col₂ _ hne
    exact Finset.disjoint_left.2 fun v hv₁ hv₂ ↦ by
      simp only [mem_filter, mem_univ, true_and, EdgeLabeling.labelGraph_adj] at hv₁ hv₂
      obtain ⟨h₁, hc₁⟩ := hv₁
      obtain ⟨h₂, hc₂⟩ := hv₂
      exact hne (hc₁.symm.trans hc₂)
  rw [hpart, card_biUnion hdisj]

private lemma exists_parity_walks_of_component_matching {c K t : ℕ} (ht : 1 ≤ t)
    {R : SimpleGraph (Fin K)} (C_R : R.EdgeLabeling (Fin c)) (col : Fin c)
    (C : (C_R.labelGraph col).ConnectedComponent)
    (hmatch : 2 * t ≤ (C_R.labelGraph col).maxMatchedOn (compFinset (C_R.labelGraph col) C))
    (targetParity : ℕ) (hOk : C.toSimpleGraph.IsBipartite →
      targetParity % 2 = 0) :
    ∃ a b : Fin t → Fin K,
      Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
      (∀ i, (C_R.labelGraph col).Adj (a i) (b i)) ∧
      ∃ W : ∀ i : Fin t,
        (C_R.labelGraph col).Walk (b i) (a ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩),
        (∀ i, 1 ≤ (W i).length ∧ (W i).length < 3 * K) ∧
        (t + ∑ i, (W i).length) % 2 = targetParity % 2 := by
  classical
  let G := C_R.labelGraph col
  let _ : Fintype ↥C := Fintype.ofFinite ↥C
  obtain ⟨a₀, b₀, ha₀, hb₀, hdisj₀, hpair₀⟩ :=
    exists_disjoint_adj_pairs_of_le_maxMatchedOn hmatch
  have ha₀C : ∀ i, a₀ i ∈ C.supp := fun i ↦ mem_compFinset.1 (hpair₀ i).1
  have hb₀C : ∀ i, b₀ i ∈ C.supp := fun i ↦ mem_compFinset.1 (hpair₀ i).2.1
  have hcardC : Fintype.card ↥C ≤ K :=
    (Fintype.card_le_of_injective (Subtype.val : ↥C → Fin K) Subtype.val_injective).trans_eq
      (Fintype.card_fin K)
  by_cases hbip : C.toSimpleGraph.IsBipartite
  · obtain ⟨col2⟩ := hbip
    let swap : Fin t → Bool := fun i ↦ decide (col2 ⟨a₀ i, ha₀C i⟩ = 1)
    let a : Fin t → Fin K := fun i ↦ if swap i then b₀ i else a₀ i
    let b : Fin t → Fin K := fun i ↦ if swap i then a₀ i else b₀ i
    have hdisj_ab : ∀ i j, a i ≠ b j := by
      intro i j h
      dsimp only [a, b] at h
      split_ifs at h with hsi hsj hsj'
      · exact hdisj₀ j i h.symm
      · have hij := hb₀ h; subst hij; exact absurd hsi hsj
      · have hij := ha₀ h; subst hij; exact absurd hsj' hsi
      · exact hdisj₀ i j h
    have ha_inj : Function.Injective a := by
      intro i j h
      dsimp only [a] at h
      split_ifs at h with hsi hsj
      · exact hb₀ h
      · exact absurd h.symm (hdisj₀ j i)
      · exact absurd h (hdisj₀ i j)
      · exact ha₀ h
    have hb_inj : Function.Injective b := by
      intro i j h
      dsimp only [b] at h
      split_ifs at h with hsi hsj
      · exact ha₀ h
      · exact absurd h (hdisj₀ i j)
      · exact absurd h.symm (hdisj₀ j i)
      · exact hb₀ h
    have hadj : ∀ i, G.Adj (a i) (b i) := by
      intro i
      dsimp [a, b]
      split_ifs
      · exact (hpair₀ i).2.2.symm
      · exact (hpair₀ i).2.2
    have haC : ∀ i, a i ∈ C.supp := fun i ↦ by
      dsimp [a]; split_ifs <;> [exact hb₀C i; exact ha₀C i]
    have hbC : ∀ i, b i ∈ C.supp := fun i ↦ by
      dsimp [b]; split_ifs <;> [exact ha₀C i; exact hb₀C i]
    have hcol_a : ∀ i, col2 ⟨a i, haC i⟩ = 0 := by
      intro i
      dsimp [a]
      split_ifs with hs
      · have hne := col2.valid (show C.toSimpleGraph.Adj ⟨a₀ i, ha₀C i⟩ ⟨b₀ i, hb₀C i⟩ from
          (hpair₀ i).2.2)
        have ha1 : col2 ⟨a₀ i, ha₀C i⟩ = 1 := of_decide_eq_true hs
        have hb_lt := Fin.isLt (col2 ⟨b₀ i, hb₀C i⟩)
        have ha_lt := Fin.isLt (col2 ⟨a₀ i, ha₀C i⟩)
        have hne_val : (col2 ⟨a₀ i, ha₀C i⟩).1 ≠ (col2 ⟨b₀ i, hb₀C i⟩).1 := fun h ↦
          hne (Fin.ext h)
        ext; omega
      · simp only [swap, decide_eq_true_eq] at hs
        have ha_lt := Fin.isLt (col2 ⟨a₀ i, ha₀C i⟩)
        have : (col2 ⟨a₀ i, ha₀C i⟩).1 ≠ 1 := fun h ↦ hs (Fin.ext h)
        ext; omega
    have hcol_b : ∀ i, col2 ⟨b i, hbC i⟩ = 1 := by
      intro i
      have hne := col2.valid (show C.toSimpleGraph.Adj ⟨a i, haC i⟩ ⟨b i, hbC i⟩ from hadj i)
      have ha0 := hcol_a i
      have hb_lt := Fin.isLt (col2 ⟨b i, hbC i⟩)
      have hne_val : (col2 ⟨a i, haC i⟩).1 ≠ (col2 ⟨b i, hbC i⟩).1 := fun h ↦
        hne (Fin.ext h)
      ext; omega
    let Wsub : ∀ i : Fin t, C.toSimpleGraph.Walk ⟨b i, hbC i⟩
        ⟨a ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩, haC _⟩ := fun i ↦
      Classical.choose (C.connected_toSimpleGraph.exists_walk_length_eq_dist ⟨b i, hbC i⟩
        ⟨a ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩, haC _⟩)
    let W : ∀ i : Fin t, G.Walk (b i) (a ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩) := fun i ↦
      (Wsub i).map C.toSimpleGraph_hom
    have hW_len : ∀ i, (W i).length = (Wsub i).length := fun i ↦ by
      dsimp [W]; erw [Walk.length_map]
    have hWlen : ∀ i, 1 ≤ (W i).length ∧ (W i).length < 3 * K := by
      intro i
      have hspec : (Wsub i).length = C.toSimpleGraph.dist ⟨b i, hbC i⟩
          ⟨a ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩, haC _⟩ :=
        Classical.choose_spec (C.connected_toSimpleGraph.exists_walk_length_eq_dist
          ⟨b i, hbC i⟩ ⟨a ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩, haC _⟩)
      have hne_sub : (⟨b i, hbC i⟩ : ↥C) ≠ ⟨a ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩, haC _⟩ := by
        intro h; exact hdisj_ab ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩ i (congrArg Subtype.val h).symm
      have hpos : 0 < C.toSimpleGraph.dist ⟨b i, hbC i⟩
          ⟨a ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩, haC _⟩ :=
        (C.connected_toSimpleGraph _ _).pos_dist_of_ne hne_sub
      have hpath : (Wsub i).IsPath := Walk.isPath_of_length_eq_dist (Wsub i) hspec
      have hlt : (Wsub i).length < Fintype.card ↥C := hpath.length_lt
      rw [hW_len i]
      omega
    have hWodd : ∀ i, (W i).length % 2 = 1 := by
      intro i
      rw [hW_len i]
      by_contra hne
      have hev : (Wsub i).length % 2 = 0 := by omega
      have hceq := (walk_parity_of_twoColoring col2 (Wsub i)).1 hev
      rw [hcol_b i, hcol_a _] at hceq
      exact absurd hceq (by decide)
    refine ⟨a, b, ha_inj, hb_inj, hdisj_ab, hadj, W, hWlen, ?_⟩
    have hev : Even (t + ∑ i : Fin t, (W i).length) := by
      have hsum : t + ∑ i : Fin t, (W i).length = ∑ i : Fin t, (1 + (W i).length) := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      rw [hsum, Nat.even_iff, sum_nat_mod]
      have hzero : ∑ i : Fin t, (1 + (W i).length) % 2 = 0 :=
        sum_eq_zero fun i _ ↦ by have := hWodd i; omega
      simp [hzero]
    rw [Nat.even_iff.1 hev, hOk ⟨col2⟩]
  · have hconn := C.connected_toSimpleGraph
    let Wbase : ∀ i : Fin t, C.toSimpleGraph.Walk ⟨b₀ i, hb₀C i⟩
        ⟨a₀ ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩, ha₀C _⟩ := fun i ↦
      Classical.choose (hconn.exists_walk_length_eq_dist ⟨b₀ i, hb₀C i⟩
        ⟨a₀ ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩, ha₀C _⟩)
    have hWbase_len : ∀ i, 1 ≤ (Wbase i).length ∧ (Wbase i).length < 3 * K := by
      intro i
      have hspec : (Wbase i).length = C.toSimpleGraph.dist ⟨b₀ i, hb₀C i⟩
          ⟨a₀ ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩, ha₀C _⟩ :=
        Classical.choose_spec (hconn.exists_walk_length_eq_dist ⟨b₀ i, hb₀C i⟩
          ⟨a₀ ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩, ha₀C _⟩)
      have hne_sub : (⟨b₀ i, hb₀C i⟩ : ↥C) ≠ ⟨a₀ ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩, ha₀C _⟩ := by
        intro h; exact hdisj₀ ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩ i (congrArg Subtype.val h).symm
      have hpos : 0 < C.toSimpleGraph.dist ⟨b₀ i, hb₀C i⟩
          ⟨a₀ ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩, ha₀C _⟩ :=
        (hconn _ _).pos_dist_of_ne hne_sub
      have hpath : (Wbase i).IsPath := Walk.isPath_of_length_eq_dist (Wbase i) hspec
      have hlt : (Wbase i).length < Fintype.card ↥C := hpath.length_lt
      omega
    let zeroFin : Fin t := ⟨0, ht⟩
    let restSum : ℕ := ∑ j ∈ Finset.univ.erase zeroFin, (Wbase j).length
    let desired0 : ℕ := targetParity + t + restSum
    have hne0 : (⟨b₀ zeroFin, hb₀C zeroFin⟩ : ↥C) ≠
        ⟨a₀ ⟨(zeroFin.1 + 1) % t, Nat.mod_lt _ ht⟩, ha₀C _⟩ := by
      intro h; exact hdisj₀ ⟨(zeroFin.1 + 1) % t, Nat.mod_lt _ ht⟩ zeroFin
        (congrArg Subtype.val h).symm
    obtain ⟨W0sub, hW0_1, hW0_lt, hW0_par⟩ := hconn.exists_walk_parity_length_lt hbip hne0 desired0
    let Wsub : ∀ i : Fin t, C.toSimpleGraph.Walk ⟨b₀ i, hb₀C i⟩
        ⟨a₀ ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩, ha₀C _⟩ := fun i ↦
      if h : i = zeroFin then h ▸ W0sub else Wbase i
    let W : ∀ i : Fin t, G.Walk (b₀ i) (a₀ ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩) := fun i ↦
      (Wsub i).map C.toSimpleGraph_hom
    have hW0_len : (W zeroFin).length = W0sub.length := by
      dsimp [W]; erw [Walk.length_map]; dsimp [Wsub]
    have hWother_len : ∀ j, j ≠ zeroFin → (W j).length = (Wbase j).length := fun j hj ↦ by
      dsimp [W]; erw [Walk.length_map]; dsimp [Wsub]; rw [dite_eq_right hj]
    refine ⟨a₀, b₀, ha₀, hb₀, hdisj₀, fun i ↦ (hpair₀ i).2.2, W, fun i ↦ ?_, ?_⟩
    · by_cases hi : i = zeroFin
      · subst hi
        rw [hW0_len]
        exact ⟨hW0_1, hW0_lt.trans_le (Nat.mul_le_mul_left 3 hcardC)⟩
      · rw [hWother_len i hi]
        exact hWbase_len i
    · have hsum_split : ∑ i : Fin t, (W i).length =
          (W zeroFin).length + ∑ j ∈ Finset.univ.erase zeroFin, (W j).length := by
        rw [← add_sum_erase Finset.univ (fun i ↦ (W i).length) (mem_univ zeroFin)]
      have hrest_eq : ∑ j ∈ Finset.univ.erase zeroFin, (W j).length = restSum := by
        refine sum_congr rfl fun j hj ↦ ?_
        exact hWother_len j (mem_erase.1 hj).1
      rw [hsum_split, hW0_len, hrest_eq]
      dsimp [desired0] at hW0_par
      omega

/-- A sufficiently edge-dense edge-labeled graph `R` on `Fin K` contains a monochromatic
connected matching `(a, b)` linked by short walks `W` with even total cycle length. -/
theorem exists_even_cycle_walk_connectedMatching {c K t : ℕ} (ht : 1 ≤ t)
    {R : SimpleGraph (Fin K)} [DecidableRel R.Adj] (C_R : R.EdgeLabeling (Fin c))
    (hedge : c * (t - 1) * K < R.edgeFinset.card) :
    ∃ (col : Fin c) (a b : Fin t → Fin K),
      Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
      (∀ i, (C_R.labelGraph col).Adj (a i) (b i)) ∧
      ∃ W : ∀ i : Fin t,
        (C_R.labelGraph col).Walk (b i) (a ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩),
        (∀ i, 1 ≤ (W i).length ∧ (W i).length < 3 * K) ∧
        Even (t + ∑ i, (W i).length) := by
  classical
  have hex : ∃ (col : Fin c) (C : (C_R.labelGraph col).ConnectedComponent),
      2 * t ≤ (C_R.labelGraph col).maxMatchedOn (compFinset (C_R.labelGraph col) C) := by
    by_contra! hno
    have hcol_le : ∀ col : Fin c,
        ∑ u : Fin K, (Finset.univ.filter ((C_R.labelGraph col).Adj u)).card ≤
          2 * (t - 1) * K := by
      intro col
      let G := C_R.labelGraph col
      let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
      have hpart : (Finset.univ : Finset (Fin K)) =
          (Finset.univ : Finset G.ConnectedComponent).biUnion (compFinset G) := by
        ext v; simp [compFinset]
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset G.ConnectedComponent)
          (compFinset G) := by
        intro C₁ _ C₂ _ hne
        exact Finset.disjoint_left.2 fun v hv₁ hv₂ ↦ by
          simp only [compFinset, mem_filter, mem_univ, true_and] at hv₁ hv₂
          exact hne (hv₁.symm.trans hv₂)
      have hcard_sum : ∑ C : G.ConnectedComponent, (compFinset G C).card = K := by
        rw [← card_biUnion hdisj, ← hpart, card_fin]
      calc ∑ u : Fin K, (Finset.univ.filter (G.Adj u)).card
          = ∑ C : G.ConnectedComponent,
              ∑ u ∈ compFinset G C, (Finset.univ.filter (G.Adj u)).card := by
            conv_lhs => arg 1; rw [hpart]
            rw [sum_biUnion hdisj]
        _ = ∑ C : G.ConnectedComponent,
              ∑ u ∈ compFinset G C, ((compFinset G C).filter (G.Adj u)).card := by
            refine sum_congr rfl fun C _ ↦ sum_congr rfl fun u hu ↦ ?_
            congr 1; ext v
            simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun hadj ↦ ⟨mem_compFinset.2
              (C.mem_supp_of_adj_mem_supp (mem_compFinset.1 hu) hadj), hadj⟩, fun h ↦ h.2⟩
        _ ≤ ∑ C : G.ConnectedComponent, G.maxMatchedOn (compFinset G C) * (compFinset G C).card :=
            sum_le_sum fun C _ ↦ sum_card_filter_adj_le_maxMatchedOn_mul (compFinset G C)
        _ ≤ ∑ C : G.ConnectedComponent, 2 * (t - 1) * (compFinset G C).card := by
            refine sum_le_sum fun C _ ↦ Nat.mul_le_mul_right _ ?_
            have hlt : G.maxMatchedOn (compFinset G C) < 2 * t := hno col C
            have hev := G.even_maxMatchedOn (compFinset G C)
            rw [Nat.even_iff] at hev
            omega
        _ = 2 * (t - 1) * ∑ C : G.ConnectedComponent, (compFinset G C).card := by
            rw [mul_sum]
        _ = 2 * (t - 1) * K := by rw [hcard_sum]
    have htotal : 2 * R.edgeFinset.card ≤ 2 * (c * (t - 1) * K) := by
      calc 2 * R.edgeFinset.card
          = ∑ u : Fin K, (Finset.univ.filter (R.Adj u)).card :=
            (sum_card_filter_adj_eq_twice_edges R).symm
        _ = ∑ u : Fin K, ∑ col : Fin c,
              (Finset.univ.filter ((C_R.labelGraph col).Adj u)).card :=
            sum_congr rfl fun u _ ↦ card_filter_adj_eq_sum_labelGraph C_R u
        _ = ∑ col : Fin c, ∑ u : Fin K,
              (Finset.univ.filter ((C_R.labelGraph col).Adj u)).card := sum_comm
        _ ≤ ∑ _col : Fin c, 2 * (t - 1) * K := sum_le_sum fun col _ ↦ hcol_le col
        _ = 2 * (c * (t - 1) * K) := by
            rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
    omega
  obtain ⟨col, C, hmatch⟩ := hex
  obtain ⟨a, b, ha, hb, hdisj, hadj, W, hWlen, hWpar⟩ :=
    exists_parity_walks_of_component_matching ht C_R col C hmatch 0 (fun _ ↦ rfl)
  exact ⟨col, a, b, ha, hb, hdisj, hadj, W, hWlen, Nat.even_iff.2 hWpar⟩

/-- If every vertex subset `W` of size at least `K / 2 ^ c` spans more than
`2 * c * (t - 1) * #W` edges in `R` (measured via complement sparsity), then some color class of
`R` contains a non-bipartite connected component with a matching of size `t` and odd cycle-walk
total length. -/
theorem exists_odd_cycle_walk_connectedMatching {c K t : ℕ} (ht : 1 ≤ t)
    {R : SimpleGraph (Fin K)} [DecidableRel R.Adj] (C_R : R.EdgeLabeling (Fin c))
    (hsparse : ∀ w : ℕ, K ≤ 2 ^ c * w →
      2 * c * (t - 1) * w + 2 * Rᶜ.edgeFinset.card < w * (w - 1)) :
    ∃ (col : Fin c) (a b : Fin t → Fin K),
      Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
      (∀ i, (C_R.labelGraph col).Adj (a i) (b i)) ∧
      ∃ W : ∀ i : Fin t,
        (C_R.labelGraph col).Walk (b i) (a ⟨(i.1 + 1) % t, Nat.mod_lt _ ht⟩),
        (∀ i, 1 ≤ (W i).length ∧ (W i).length < 3 * K) ∧
        Odd (t + ∑ i, (W i).length) := by
  classical
  have hex : ∃ (col : Fin c) (C : (C_R.labelGraph col).ConnectedComponent),
      ¬ C.toSimpleGraph.IsBipartite ∧
      2 * t ≤ (C_R.labelGraph col).maxMatchedOn (compFinset (C_R.labelGraph col) C) := by
    by_contra! hno
    let compCol : (col : Fin c) → (C : (C_R.labelGraph col).ConnectedComponent) →
        ↥C → Fin 2 := fun col C ↦
      if h : C.toSimpleGraph.IsBipartite then
        fun v ↦ h.some v
      else fun _ ↦ 0
    let sig : Fin K → (Fin c → Fin 2) := fun u col ↦
      compCol col ((C_R.labelGraph col).connectedComponentMk u) ⟨u, rfl⟩
    let fiber : (Fin c → Fin 2) → Finset (Fin K) := fun y ↦ Finset.univ.filter fun u ↦ sig u = y
    have huniv : (Finset.univ : Finset (Fin c → Fin 2)).Nonempty := ⟨fun _ ↦ 0, mem_univ _⟩
    obtain ⟨y₀, _, hy₀⟩ := Finset.exists_max_image Finset.univ (fun y ↦ (fiber y).card) huniv
    let W : Finset (Fin K) := fiber y₀
    have hK_le : K ≤ 2 ^ c * W.card := by
      have hpartK : (Finset.univ : Finset (Fin K)) =
          (Finset.univ : Finset (Fin c → Fin 2)).biUnion fiber := by
        ext u; simp [fiber]
      have hdisjK : Set.PairwiseDisjoint (Finset.univ : Finset (Fin c → Fin 2)) fiber := by
        intro y₁ _ y₂ _ hne
        exact Finset.disjoint_left.2 fun u hu₁ hu₂ ↦ by
          simp only [fiber, mem_filter, mem_univ, true_and] at hu₁ hu₂
          exact hne (hu₁.symm.trans hu₂)
      calc K = (Finset.univ : Finset (Fin K)).card := (card_fin K).symm
        _ = ∑ y : Fin c → Fin 2, (fiber y).card := by rw [hpartK, card_biUnion hdisjK]
        _ ≤ ∑ _y : Fin c → Fin 2, W.card := sum_le_sum fun y hy ↦ hy₀ y hy
        _ = 2 ^ c * W.card := by simp [sum_const, smul_eq_mul]
    have hnonbip_of_adj : ∀ {col : Fin c} {u v : Fin K},
        u ∈ W → v ∈ W → (C_R.labelGraph col).Adj u v →
        ¬ ((C_R.labelGraph col).connectedComponentMk u).toSimpleGraph.IsBipartite := by
      intro col u v huW hvW hadj hbip
      let C := (C_R.labelGraph col).connectedComponentMk u
      have hvC : v ∈ C.supp := C.mem_supp_of_adj_mem_supp rfl hadj
      have hCeq : (C_R.labelGraph col).connectedComponentMk v = C := hvC
      have hsig_u : sig u col = hbip.some ⟨u, rfl⟩ := by
        dsimp [sig, compCol]; rw [dite_eq_left hbip]
      have hsig_v : sig v col = hbip.some ⟨v, hvC⟩ := by
        have hcongr : ∀ (C' : (C_R.labelGraph col).ConnectedComponent) (hCC : C' = C)
            (hv : v ∈ C'.supp), compCol col C' ⟨v, hv⟩ = hbip.some ⟨v, hvC⟩ := by
          rintro C' rfl hv
          dsimp [compCol]
          rw [dite_eq_left hbip]
        exact hcongr ((C_R.labelGraph col).connectedComponentMk v) hCeq rfl
      have hvalid := hbip.some.valid
        (show C.toSimpleGraph.Adj ⟨u, rfl⟩ ⟨v, hvC⟩ from hadj)
      have hu_eq : sig u col = y₀ col := congrFun (mem_filter.1 huW).2 col
      have hv_eq : sig v col = y₀ col := congrFun (mem_filter.1 hvW).2 col
      exact hvalid (hsig_u.symm.trans (hu_eq.trans (hv_eq.symm.trans hsig_v)))
    have hcol_W : ∀ col : Fin c,
        ∑ u ∈ W, (W.filter ((C_R.labelGraph col).Adj u)).card ≤ 2 * (t - 1) * W.card := by
      intro col
      let G := C_R.labelGraph col
      let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
      let Wcomp : G.ConnectedComponent → Finset (Fin K) := fun C ↦
        W.filter fun v ↦ G.connectedComponentMk v = C
      have hWpart : W = (Finset.univ : Finset G.ConnectedComponent).biUnion Wcomp := by
        ext v; simp [Wcomp]
      have hWdisj : Set.PairwiseDisjoint (Finset.univ : Finset G.ConnectedComponent) Wcomp := by
        intro C₁ _ C₂ _ hne
        exact Finset.disjoint_left.2 fun v hv₁ hv₂ ↦ by
          simp only [Wcomp, mem_filter] at hv₁ hv₂
          exact hne (hv₁.2.symm.trans hv₂.2)
      calc ∑ u ∈ W, (W.filter (G.Adj u)).card
          = ∑ C : G.ConnectedComponent, ∑ u ∈ Wcomp C, (W.filter (G.Adj u)).card := by
            conv_lhs => arg 1; rw [hWpart]
            rw [sum_biUnion hWdisj]
        _ = ∑ C : G.ConnectedComponent, ∑ u ∈ Wcomp C, ((Wcomp C).filter (G.Adj u)).card := by
            refine sum_congr rfl fun C _ ↦ sum_congr rfl fun u hu ↦ ?_
            congr 1; ext v
            simp only [mem_filter, Wcomp]
            constructor
            · rintro ⟨hvW, hadj⟩
              have huC : G.connectedComponentMk u = C := (mem_filter.1 hu).2
              have hvC : G.connectedComponentMk v = C :=
                (ConnectedComponent.mem_supp_congr_adj C hadj).1 huC
              exact ⟨⟨hvW, hvC⟩, hadj⟩
            · rintro ⟨⟨hvW, _⟩, hadj⟩
              exact ⟨hvW, hadj⟩
        _ ≤ ∑ C : G.ConnectedComponent, 2 * (t - 1) * (Wcomp C).card := by
            refine sum_le_sum fun C _ ↦ ?_
            by_cases hbip : C.toSimpleGraph.IsBipartite
            · have hzero : ∑ u ∈ Wcomp C, ((Wcomp C).filter (G.Adj u)).card = 0 := by
                refine sum_eq_zero fun u hu ↦ ?_
                rw [card_eq_zero, eq_empty_iff_forall_notMem]
                intro v hv
                have huW : u ∈ W := (mem_filter.1 hu).1
                have huC : G.connectedComponentMk u = C := (mem_filter.1 hu).2
                have hvW : v ∈ W := (mem_filter.1 (mem_filter.1 hv).1).1
                have hadj : G.Adj u v := (mem_filter.1 hv).2
                have hnb := hnonbip_of_adj huW hvW hadj
                exact hnb (huC.symm ▸ hbip)
              rw [hzero]
              exact Nat.zero_le _
            · refine (sum_card_filter_adj_le_maxMatchedOn_mul (Wcomp C)).trans ?_
              refine Nat.mul_le_mul_right _ ?_
              have hsub : Wcomp C ⊆ compFinset G C := fun v hv ↦ by
                simp only [Wcomp, compFinset, mem_filter, mem_univ, true_and] at hv ⊢
                exact hv.2
              have hle : G.maxMatchedOn (Wcomp C) ≤ G.maxMatchedOn (compFinset G C) :=
                maxMatchedOn_mono hsub
              have hlt : G.maxMatchedOn (compFinset G C) < 2 * t := hno col C hbip
              have hev := G.even_maxMatchedOn (Wcomp C)
              rw [Nat.even_iff] at hev
              omega
        _ = 2 * (t - 1) * ∑ C : G.ConnectedComponent, (Wcomp C).card := by rw [mul_sum]
        _ = 2 * (t - 1) * W.card := by rw [← card_biUnion hWdisj, ← hWpart]
    have htotal_pairs : W.card * (W.card - 1) ≤
        2 * c * (t - 1) * W.card + 2 * Rᶜ.edgeFinset.card := by
      have hoff : (W.offDiag).card = W.card * (W.card - 1) := by
        rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
      have hsplit : W.offDiag ⊆
          (Finset.univ.biUnion fun col : Fin c ↦
            W.biUnion fun u ↦ (W.filter ((C_R.labelGraph col).Adj u)).map
              ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.ext_iff.1 h).2⟩) ∪
          (Finset.univ.filter fun p : Fin K × Fin K ↦ Rᶜ.Adj p.1 p.2) := by
        intro p hp
        obtain ⟨hp1, hp2, hne⟩ := mem_offDiag.1 hp
        by_cases hadj : R.Adj p.1 p.2
        · refine mem_union_left _ (mem_biUnion.2 ⟨C_R ⟨s(p.1, p.2), hadj⟩, mem_univ _, ?_⟩)
          refine mem_biUnion.2 ⟨p.1, hp1, mem_map.2 ⟨p.2, mem_filter.2 ⟨hp2, ?_⟩, rfl⟩⟩
          exact (EdgeLabeling.labelGraph_adj _ _).2 ⟨hadj, rfl⟩
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, ⟨hne, hadj⟩⟩)
      have hR_card : (Finset.univ.biUnion fun col : Fin c ↦
          W.biUnion fun u ↦ (W.filter ((C_R.labelGraph col).Adj u)).map
            ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.ext_iff.1 h).2⟩).card ≤
          2 * c * (t - 1) * W.card := by
        refine card_biUnion_le.trans ?_
        calc ∑ col : Fin c, (W.biUnion fun u ↦ (W.filter ((C_R.labelGraph col).Adj u)).map
              ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.ext_iff.1 h).2⟩).card
            ≤ ∑ col : Fin c, ∑ u ∈ W, (W.filter ((C_R.labelGraph col).Adj u)).card := by
              refine sum_le_sum fun col _ ↦ ?_
              refine card_biUnion_le.trans (sum_le_sum fun u _ ↦ ?_)
              simp
          _ ≤ ∑ _col : Fin c, 2 * (t - 1) * W.card := sum_le_sum fun col _ ↦ hcol_W col
          _ = 2 * c * (t - 1) * W.card := by
              rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring
      have hRc_card : (Finset.univ.filter fun p : Fin K × Fin K ↦ Rᶜ.Adj p.1 p.2).card =
          2 * Rᶜ.edgeFinset.card := by
        rw [← sum_card_filter_adj_eq_twice_edges Rᶜ, card_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun u _ ↦ ?_
        rw [card_filter]
      rw [← hoff]
      exact (card_le_card hsplit).trans ((card_union_le _ _).trans
        (Nat.add_le_add hR_card hRc_card.le))
    have hcontra := hsparse W.card hK_le
    omega
  obtain ⟨col, C, hnb, hmatch⟩ := hex
  obtain ⟨a, b, ha, hb, hdisj, hadj, W, hWlen, hWpar⟩ :=
    exists_parity_walks_of_component_matching ht C_R col C hmatch 1 (fun h ↦ absurd h hnb)
  exact ⟨col, a, b, ha, hb, hdisj, hadj, W, hWlen, Nat.odd_iff.2 hWpar⟩

end ConnectedMatchingWalks

end SimpleGraph
