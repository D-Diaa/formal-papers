module

public import PaperLib.Combinatorics.ExtremalGraphTheory.Andrasfai.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Chen–Jin–Koh Theorem for Triangle-Free 3-Colorable Graphs

This module proves the Chen–Jin–Koh theorem (1997) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`): every finite triangle-free `3`-colorable graph `G` on `n`
vertices with minimum degree strictly greater than `n / 3` admits a graph homomorphism into an
Andrásfai graph `PaperLib.SimpleGraph.andrasfaiGraph d` for some `d ≥ 1`.

Given a proper `3`-coloring `c : G.Coloring (Fin 3)`, orient every edge of `G` cyclically by
color: `u → v` iff `G.Adj u v` and `c v = c u + 1` in `Fin 3`. Every undirected edge receives a
unique orientation. A shortest directed cycle has pairwise distinct vertices and length `3 * m`
(`m ≥ 1`); triangle-freeness and the coloring ensure every vertex in `G` has at most `m`
neighbors on the cycle, contradicting double-counting against `n < 3 * deg(u)`. Hence the
oriented graph is acyclic, so `Relation.TransGen` is well-founded on the finite vertex set `V`.
Well-founded recursion assigns to each `v : V` the maximum number `w v` of `2 → 0` edges on a
directed path ending at `v`, and `v ↦ (c v).val * d + w v` with `d = max_v w v + 2` defines a
graph homomorphism `G →g andrasfaiGraph d`.

## Main results

- `PaperLib.SimpleGraph.exists_hom_andrasfaiGraph_of_cliqueFree_three_of_colorable_three`:
  Chen–Jin–Koh theorem in vertex-degree form `∀ v, Fintype.card V < 3 * G.degree v`.
- `PaperLib.SimpleGraph.exists_hom_andrasfaiGraph_of_cliqueFree_three_of_minDegree`:
  Chen–Jin–Koh theorem in integer minimum-degree form `Fintype.card V < 3 * G.minDegree`.
- `PaperLib.SimpleGraph.exists_hom_andrasfaiGraph_of_cliqueFree_three_of_minDegree_gt`:
  Chen–Jin–Koh theorem in real minimum-degree form `(Fintype.card V : ℝ) / 3 < G.minDegree`.
- `PaperLib.SimpleGraph.exists_hom_andrasfaiGraph_of_cliqueFree_three_of_chromaticNumber_le_three`:
  Chen–Jin–Koh theorem stated with `G.chromaticNumber ≤ 3` and `(Fintype.card V : ℝ) / 3 < δ(G)`.
- `PaperLib.SimpleGraph.chenJinKoh_active_witness_andrasfaiGraph_two`,
  `PaperLib.SimpleGraph.chenJinKoh_sharp_cliqueFree_three`: active and sharpness witnesses on
  `C_5` and `K_3`.

## References

* B. Andrásfai, P. Erdős, and V. T. Sós, *On the connection between chromatic number, maximal
  clique and minimal degree of a graph*, Discrete Math. **8** (1974), 205–218,
  `doi:10.1016/0012-365x(74)90133-2`.
* G. Jin, *Triangle-free four-chromatic graphs*, Discrete Math. **145** (1995), 151–170,
  `doi:10.1016/0012-365x(94)00063-o`.
* C. C. Chen, G. P. Jin, and K. M. Koh, *Triangle-Free Graphs with Large Degree*, Combin. Probab.
  Comput. **6** (1997), 381–396, `doi:10.1017/s0963548397003167`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, New York,
  1998, `doi:10.1007/978-1-4612-0619-4`.
* S. Jukna, *Extremal Combinatorics*, Springer, Berlin, 2011, `doi:10.1007/978-3-642-17364-6`.

## Tags

Chen–Jin–Koh theorem, Andrásfai graph, triangle-free graph, graph homomorphism, 3-colorable graph
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

section ProofHelpers

private def cyclicDir {V : Type*} (G : SimpleGraph V) (c : G.Coloring (Fin 3))
    (u v : V) : Prop :=
  G.Adj u v ∧ c v = c u + 1

private lemma cyclicDir_or_of_adj {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 3))
    {u v : V} (h : G.Adj u v) :
    cyclicDir G c u v ∨ cyclicDir G c v u := by
  have hfin : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ a = b + 1 := by decide
  rcases hfin (c u) (c v) (c.valid h) with h1 | h1
  · exact Or.inl ⟨h, h1⟩
  · exact Or.inr ⟨h.symm, h1⟩

private def IsCyclicList {V : Type*} (r : V → V → Prop) (L : List V) : Prop :=
  0 < L.length ∧
    ∀ i : Fin L.length,
      r L[i.val] (L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))

private lemma exists_path_list_of_transGen {V : Type*} {r : V → V → Prop} {u v : V}
    (h : Relation.TransGen r u v) :
    ∃ (L : List V) (hL : 0 < L.length),
      L[0] = u ∧ r L[L.length - 1] v ∧
        ∀ (i : ℕ) (hi : i + 1 < L.length), r L[i] L[i + 1] := by
  induction h with
  | single huv =>
    exact ⟨[u], by simp, rfl, huv, fun i hi ↦ by simp at hi⟩
  | @tail b c _ hbc ih =>
    obtain ⟨L, hL, h0, hlast, hstep⟩ := ih
    refine ⟨L ++ [b], by simp, ?_, ?_, ?_⟩
    · rw [List.getElem_append_left hL]
      exact h0
    · have hlen : (L ++ [b]).length - 1 = L.length := by simp
      simp only [hlen, List.getElem_append_right (le_refl L.length), Nat.sub_self,
        List.getElem_singleton]
      exact hbc
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i + 1 < L.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hil]
        exact hstep i hil
      · have hieq : i = L.length - 1 := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp only [hieq, List.getElem_singleton]
        exact hlast

private lemma exists_isCyclicList_of_transGen_self {V : Type*} {r : V → V → Prop} {u : V}
    (h : Relation.TransGen r u u) :
    ∃ L : List V, IsCyclicList r L := by
  obtain ⟨L, hL, h0, hlast, hstep⟩ := exists_path_list_of_transGen h
  refine ⟨L, hL, fun i ↦ ?_⟩
  by_cases hi : i.val + 1 < L.length
  · have hmod : (i.val + 1) % L.length = i.val + 1 := Nat.mod_eq_of_lt hi
    simpa only [hmod] using hstep i.val hi
  · have hieq : i.val = L.length - 1 := by omega
    have hmod : (i.val + 1) % L.length = 0 := by
      have : i.val + 1 = L.length := by omega
      rw [this, Nat.mod_self]
    have hget1 : L[i.val] = L[L.length - 1] := by simp only [hieq]
    have hget2 : L[(i.val + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = u := by
      simp only [hmod, h0]
    rw [hget1, hget2]
    exact hlast

private lemma isCyclicList_nodup_of_min_length {V : Type*} {r : V → V → Prop}
    {L : List V} (hL : IsCyclicList r L)
    (hmin : ∀ L' : List V, L'.length < L.length → ¬ IsCyclicList r L') :
    L.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  by_contra hne
  have hlt_or : i.val < j.val ∨ j.val < i.val := by omega
  suffices ∀ (a b : Fin L.length), a.val < b.val → L[a.val] = L[b.val] → False by
    rcases hlt_or with h | h
    · exact this i j h hij
    · exact this j i h hij.symm
  intro a b hab heq
  let L' : List V := (L.drop a.val).take (b.val - a.val)
  have hlen : L'.length = b.val - a.val := by
    simp only [L', List.length_take, List.length_drop]
    omega
  have hget : ∀ (t : ℕ) (ht : t < L'.length), L'[t] = L[a.val + t]'(by omega) := by
    intro t ht
    simp only [L', List.getElem_take, List.getElem_drop]
  refine hmin L' (by omega) ⟨by omega, fun t ↦ ?_⟩
  rw [hget t.val t.isLt]
  by_cases ht1 : t.val + 1 < L'.length
  · have hmod : (t.val + 1) % L'.length = t.val + 1 := Nat.mod_eq_of_lt ht1
    have hnext : L'[(t.val + 1) % L'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)) =
        L[a.val + t.val + 1]'(by omega) := by
      simp only [hmod]
      rw [hget (t.val + 1) ht1]
      simp only [Nat.add_assoc]
    rw [hnext]
    have hstep := hL.2 ⟨a.val + t.val, by omega⟩
    have hmodL : (a.val + t.val + 1) % L.length = a.val + t.val + 1 := Nat.mod_eq_of_lt (by omega)
    simpa only [hmodL] using hstep
  · have hmod : (t.val + 1) % L'.length = 0 := by
      have : t.val + 1 = L'.length := by omega
      rw [this, Nat.mod_self]
    have hnext :
        L'[(t.val + 1) % L'.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt t.isLt)) = L[b.val] := by
      simp only [hmod]
      rw [hget 0 (by omega)]
      simpa only [Nat.add_zero] using heq
    rw [hnext]
    have hstep := hL.2 ⟨a.val + t.val, by omega⟩
    have hidx : a.val + t.val + 1 = b.val := by omega
    have hmodL : (a.val + t.val + 1) % L.length = b.val := by
      rw [hidx, Nat.mod_eq_of_lt b.isLt]
    simpa only [hmodL] using hstep

private lemma isCyclicList_color_val {V : Type*} {G : SimpleGraph V} (c : G.Coloring (Fin 3))
    {L : List V} (hL : IsCyclicList (cyclicDir G c) L) :
    ∀ t : ℕ, (c (L[t % L.length]'(Nat.mod_lt _ hL.1))).val =
      ((c (L[0]'hL.1)).val + t) % 3 := by
  intro t
  induction t with
  | zero =>
    simp [Nat.mod_eq_of_lt (c (L[0]'hL.1)).isLt]
  | succ t ih =>
    have hstep := (hL.2 ⟨t % L.length, Nat.mod_lt _ hL.1⟩).2
    have hmod_idx : (t % L.length + 1) % L.length = (t + 1) % L.length := by
      rw [Nat.mod_add_mod]
    have hval : (c (L[(t + 1) % L.length]'(Nat.mod_lt _ hL.1))).val =
        ((c (L[t % L.length]'(Nat.mod_lt _ hL.1))).val + 1) % 3 := by
      have h' := congrArg Fin.val hstep
      simp only [hmod_idx] at h'
      exact h'
    rw [hval, ih, Nat.mod_add_mod, Nat.add_assoc]

private lemma card_adj_in_cyclicList_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htf : G.CliqueFree 3) (c : G.Coloring (Fin 3))
    {L : List V} (hL : IsCyclicList (cyclicDir G c) L) (hL_nodup : L.Nodup)
    {m : ℕ} (hLm : L.length = 3 * m) (v : V) :
    (L.toFinset.filter (G.Adj v)).card ≤ m := by
  have hL_pos := hL.1
  have : 0 < m := by omega
  have hcard_eq :
      (L.toFinset.filter (G.Adj v)).card =
        (Finset.univ.filter (fun i : Fin L.length ↦ G.Adj v L[i.val])).card := by
    symm
    refine Finset.card_bij (fun i _ ↦ L[i.val]) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at hi ⊢
      exact ⟨List.getElem_mem i.isLt, hi⟩
    · intro i _ j _ hij
      exact (List.nodup_iff_injective_getElem.mp hL_nodup) hij
    · intro u hu
      simp only [Finset.mem_filter, List.mem_toFinset] at hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu.1
      exact ⟨⟨i, hi⟩, by simp [hu.2], rfl⟩
  rw [hcard_eq]
  set r₀ := (c (L[0]'hL_pos)).val
  set r := (c v).val
  set offset := (r + 3 - r₀) % 3
  have hcol := isCyclicList_color_val c hL
  have hoffset_lt : offset < 3 := Nat.mod_lt _ (by decide)
  let φ : Fin L.length → Fin m := fun i ↦
    ⟨((i.val + L.length - offset) % L.length) / 3, by
      have hmod : (i.val + L.length - offset) % L.length < L.length := Nat.mod_lt _ hL_pos
      omega⟩
  have hinj :
      Set.InjOn φ ((Finset.univ.filter (fun i : Fin L.length ↦ G.Adj v L[i.val])) : Set _) := by
    intro i hi j hj hφ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    set a := (i.val + L.length - offset) % L.length
    set b := (j.val + L.length - offset) % L.length
    have ha_lt : a < L.length := Nat.mod_lt _ hL_pos
    have hb_lt : b < L.length := Nat.mod_lt _ hL_pos
    have hdiv : a / 3 = b / 3 := congrArg Fin.val hφ
    have ha_rec : (a + offset) % L.length = i.val := by
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
        Nat.mod_eq_of_lt i.isLt]
    have hb_rec : (b + offset) % L.length = j.val := by
      rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
        Nat.mod_eq_of_lt j.isLt]
    have hnot_zero : ∀ (k : Fin L.length), G.Adj v L[k.val] →
        ((k.val + L.length - offset) % L.length) % 3 ≠ 0 := by
      intro k hk hzero
      set ak := (k.val + L.length - offset) % L.length
      have hak_rec : (ak + offset) % L.length = k.val := by
        rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
          Nat.mod_eq_of_lt k.isLt]
      have hk_mod3 : k.val % 3 = offset % 3 := by
        have h3dvd : 3 ∣ L.length := ⟨m, hLm⟩
        calc
          k.val % 3 = ((ak + offset) % L.length) % 3 := by rw [hak_rec]
          _ = (ak + offset) % 3 := Nat.mod_mod_of_dvd _ h3dvd
          _ = (ak % 3 + offset % 3) % 3 := Nat.add_mod _ _ _
          _ = offset % 3 := by rw [hzero, Nat.zero_add, Nat.mod_mod]
      have hck : (c L[k.val]).val = r := by
        have h1 := hcol k.val
        simp only [Nat.mod_eq_of_lt k.isLt] at h1
        rw [h1, Nat.add_mod, hk_mod3, ← Nat.add_mod]
        have := (c (L[0]'hL_pos)).isLt
        have hr' := (c v).isLt
        omega
      exact c.valid hk (Fin.ext hck.symm)
    have ha_ne0 : a % 3 ≠ 0 := hnot_zero i hi
    have hb_ne0 : b % 3 ≠ 0 := hnot_zero j hj
    have hnot_succ : ∀ (p q : Fin L.length), G.Adj v L[p.val] → G.Adj v L[q.val] →
        (p.val + 1) % L.length = q.val → False := by
      intro p q hp hq hpq
      have hadj_pq : G.Adj L[p.val] L[q.val] := by
        have hstep := (hL.2 p).1
        simpa only [hpq] using hstep
      refine htf {v, L[p.val], L[q.val]} ?_
      rw [isNClique_iff, Finset.card_eq_three]
      refine ⟨?_, v, L[p.val], L[q.val], hp.ne, hq.ne, hadj_pq.ne, rfl⟩
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      all_goals first
        | exact (hxy rfl).elim | exact hp | exact hp.symm
        | exact hq | exact hq.symm | exact hadj_pq | exact hadj_pq.symm
    by_cases hmod_eq : a % 3 = b % 3
    · have hab : a = b := by omega
      exact Fin.ext (by rw [← ha_rec, ← hb_rec, hab])
    · have hab_cases : b = a + 1 ∨ a = b + 1 := by omega
      rcases hab_cases with hba | hab
      · exfalso
        refine hnot_succ i j hi hj ?_
        rw [← ha_rec, ← hb_rec, hba, Nat.mod_add_mod]
        congr 1
        omega
      · exfalso
        refine hnot_succ j i hj hi ?_
        rw [← ha_rec, ← hb_rec, hab, Nat.mod_add_mod]
        congr 1
        omega
  calc
    (Finset.univ.filter (fun i : Fin L.length ↦ G.Adj v L[i.val])).card
        ≤ (Finset.univ : Finset (Fin m)).card :=
          Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = m := by simp

private lemma not_transGen_cyclicDir_self {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (htf : G.CliqueFree 3) (c : G.Coloring (Fin 3))
    (hdeg : ∀ v : V, Fintype.card V < 3 * G.degree v) (u : V) :
    ¬ Relation.TransGen (cyclicDir G c) u u := by
  classical
  intro hcyc
  have hex : ∃ k : ℕ, ∃ L : List V, L.length = k ∧ IsCyclicList (cyclicDir G c) L := by
    obtain ⟨L, hL⟩ := exists_isCyclicList_of_transGen_self hcyc
    exact ⟨L.length, L, rfl, hL⟩
  obtain ⟨L, hL_len, hL⟩ := Nat.find_spec hex
  have hL_pos : 0 < L.length := hL.1
  have hL_nodup : L.Nodup := by
    refine isCyclicList_nodup_of_min_length hL (fun L' hlt' hL' ↦ ?_)
    exact Nat.find_min hex (by omega) ⟨L', rfl, hL'⟩
  have hcol_L := isCyclicList_color_val c hL L.length
  simp only [Nat.mod_self] at hcol_L
  have hdiv3 : L.length % 3 = 0 := by
    have := (c (L[0]'hL_pos)).isLt
    omega
  let m := L.length / 3
  have hLm : L.length = 3 * m := by omega
  have : 0 < m := by omega
  let S : Finset V := L.toFinset
  have hS_card : S.card = 3 * m := by
    rw [List.toFinset_card_of_nodup hL_nodup, hLm]
  have hS_nonempty : S.Nonempty := Finset.card_pos.mp (by omega)
  have hupper : ∑ x ∈ S, G.degree x ≤ Fintype.card V * m := by
    calc
      ∑ x ∈ S, G.degree x
          = ∑ x ∈ S, ∑ v : V, if G.Adj x v then 1 else 0 := by
            refine Finset.sum_congr rfl (fun x _ ↦ ?_)
            rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter, Finset.card_filter]
      _ = ∑ v : V, ∑ x ∈ S, if G.Adj v x then 1 else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun v _ ↦ Finset.sum_congr rfl (fun x _ ↦ ?_))
            simp only [G.adj_comm]
      _ = ∑ v : V, (S.filter (G.Adj v)).card := by
            refine Finset.sum_congr rfl (fun v _ ↦ ?_)
            rw [Finset.card_filter]
      _ ≤ ∑ _v : V, m :=
            Finset.sum_le_sum (fun v _ ↦ card_adj_in_cyclicList_le htf c hL hL_nodup hLm v)
      _ = Fintype.card V * m := by simp
  have hlower : 3 * (Fintype.card V * m) < 3 * ∑ x ∈ S, G.degree x := by
    calc
      3 * (Fintype.card V * m) = S.card * Fintype.card V := by
        rw [hS_card, Nat.mul_comm (Fintype.card V) m, Nat.mul_assoc]
      _ = ∑ _x ∈ S, Fintype.card V := by simp
      _ < ∑ x ∈ S, (3 * G.degree x) :=
            Finset.sum_lt_sum_of_nonempty hS_nonempty (fun x _ ↦ hdeg x)
      _ = 3 * ∑ x ∈ S, G.degree x := by rw [Finset.mul_sum]
  omega

end ProofHelpers

/-! ### Main Theorems (Chen–Jin–Koh, 1997) -/

/-- **Chen–Jin–Koh theorem (vertex-degree form)**: every finite triangle-free `3`-colorable graph
`G` on `V` such that `|V| < 3 * G.degree v` for all `v : V` admits a graph homomorphism into
`andrasfaiGraph d` for some `d ≥ 1`. -/
theorem exists_hom_andrasfaiGraph_of_cliqueFree_three_of_colorable_three
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (hcol : G.Colorable 3)
    (hdeg : ∀ v : V, Fintype.card V < 3 * G.degree v) :
    ∃ d : ℕ, 1 ≤ d ∧ Nonempty (G →g andrasfaiGraph d) := by
  classical
  obtain ⟨c⟩ := hcol
  let R : V → V → Prop := Relation.TransGen (cyclicDir G c)
  have hirrefl : Std.Irrefl R := ⟨not_transGen_cyclicDir_self htf c hdeg⟩
  have htrans : IsTrans V R := ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩
  have hwf : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
  let w : V → ℕ := hwf.fix fun v rec ↦
    Finset.univ.sup fun u : V ↦
      if huv : cyclicDir G c u v then
        rec u (Relation.TransGen.single huv) + (if c v = 0 then 1 else 0)
      else 0
  have hw_step : ∀ {u v : V}, cyclicDir G c u v →
      w u + (if c v = 0 then 1 else 0) ≤ w v := by
    intro u v huv
    have hfix : w v =
        Finset.univ.sup fun x : V ↦
          if hxv : cyclicDir G c x v then
            w x + (if c v = 0 then 1 else 0)
          else 0 := WellFounded.fix_eq hwf _ v
    rw [hfix]
    have hle := Finset.le_sup (f := fun x : V ↦
      if hxv : cyclicDir G c x v then
        w x + (if c v = 0 then 1 else 0)
      else 0) (Finset.mem_univ u)
    simpa only [huv, ↓reduceDIte] using hle
  let M : ℕ := Finset.univ.sup w
  have hw_le : ∀ v : V, w v ≤ M := fun v ↦ Finset.le_sup (Finset.mem_univ v)
  let d : ℕ := M + 2
  have hbound : ∀ v : V, (c v).val * d + w v < 3 * d - 1 := fun v ↦ by
    have hc : (c v).val ≤ 2 := Nat.le_of_lt_succ (c v).isLt
    have hmul : (c v).val * d ≤ 2 * d := Nat.mul_le_mul_right d hc
    have hvw : w v ≤ M := hw_le v
    omega
  refine ⟨d, by omega, ⟨{
    toFun := fun v ↦ ⟨(c v).val * d + w v, hbound v⟩
    map_rel' := by
      intro u v huv
      suffices ∀ x y : V, cyclicDir G c x y →
          (andrasfaiGraph d).Adj
            ⟨(c x).val * d + w x, hbound x⟩
            ⟨(c y).val * d + w y, hbound y⟩ by
        rcases cyclicDir_or_of_adj c huv with h | h
        · exact this u v h
        · exact (this v u h).symm
      intro x y hxy
      rw [andrasfaiGraph_adj]
      have hstep := hw_step hxy
      have hwx := hw_le x
      have hwy := hw_le y
      have hcy := hxy.2
      have hcases : c x = 0 ∨ c x = 1 ∨ c x = 2 :=
        (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) (c x)
      rcases hcases with hcx | hcx | hcx
      · have hcy' : c y = 1 := by simp [hcy, hcx]
        simp only [hcx, hcy', Fin.val_zero, Fin.val_one, zero_mul, one_mul, zero_add] at hstep ⊢
        have hne0 : (1 : Fin 3) ≠ 0 := by decide
        simp only [hne0, ↓reduceIte, add_zero] at hstep
        omega
      · have hcy' : c y = 2 := by simp [hcy, hcx]
        simp only [hcx, hcy', Fin.val_one, Fin.val_two, one_mul] at hstep ⊢
        have hne0 : (2 : Fin 3) ≠ 0 := by decide
        simp only [hne0, ↓reduceIte, add_zero] at hstep
        omega
      · have hcy' : c y = 0 := by simp [hcy, hcx]
        simp only [hcx, hcy', Fin.val_two, Fin.val_zero, zero_mul, zero_add, ↓reduceIte] at hstep ⊢
        omega
  }⟩⟩

/-- **Chen–Jin–Koh theorem (integer minimum-degree form)**: every finite triangle-free
`3`-colorable graph `G` with `Fintype.card V < 3 * G.minDegree` admits a graph homomorphism into
`andrasfaiGraph d` for some `d ≥ 1`. -/
theorem exists_hom_andrasfaiGraph_of_cliqueFree_three_of_minDegree
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (hcol : G.Colorable 3)
    (hdeg : Fintype.card V < 3 * G.minDegree) :
    ∃ d : ℕ, 1 ≤ d ∧ Nonempty (G →g andrasfaiGraph d) := by
  refine exists_hom_andrasfaiGraph_of_cliqueFree_three_of_colorable_three htf hcol fun v ↦ ?_
  have hle : G.minDegree ≤ G.degree v := G.minDegree_le_degree v
  omega

/-- **Chen–Jin–Koh theorem (real minimum-degree form)**: every finite triangle-free `3`-colorable
graph `G` with `(Fintype.card V : ℝ) / 3 < G.minDegree` admits a graph homomorphism into
`andrasfaiGraph d` for some `d ≥ 1`. -/
theorem exists_hom_andrasfaiGraph_of_cliqueFree_three_of_minDegree_gt
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (hcol : G.Colorable 3)
    (hdeg : (Fintype.card V : ℝ) / 3 < G.minDegree) :
    ∃ d : ℕ, 1 ≤ d ∧ Nonempty (G →g andrasfaiGraph d) := by
  refine exists_hom_andrasfaiGraph_of_cliqueFree_three_of_minDegree htf hcol ?_
  have hreal : (Fintype.card V : ℝ) < ((3 * G.minDegree : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hreal

/-- **Chen–Jin–Koh theorem (`chromaticNumber` form)**: every finite triangle-free graph `G` with
`G.chromaticNumber ≤ 3` and `(Fintype.card V : ℝ) / 3 < G.minDegree` admits a graph homomorphism
into `andrasfaiGraph d` for some `d ≥ 1`. -/
theorem exists_hom_andrasfaiGraph_of_cliqueFree_three_of_chromaticNumber_le_three
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (htf : G.CliqueFree 3) (hchi : G.chromaticNumber ≤ 3)
    (hdeg : (Fintype.card V : ℝ) / 3 < G.minDegree) :
    ∃ d : ℕ, 1 ≤ d ∧ Nonempty (G →g andrasfaiGraph d) := by
  have hcol : G.Colorable 3 := by
    rw [← chromaticNumber_le_iff_colorable]
    exact_mod_cast hchi
  exact exists_hom_andrasfaiGraph_of_cliqueFree_three_of_minDegree_gt htf hcol hdeg

/-! ### Active and Sharpness Witnesses -/

/-- Active witness: `andrasfaiGraph 2` (`C_5`) satisfies all hypotheses of the Chen–Jin–Koh
theorem (`CliqueFree 3`, `Colorable 3`, and `5 < 3 * 2`). -/
theorem chenJinKoh_active_witness_andrasfaiGraph_two :
    (andrasfaiGraph 2).CliqueFree 3 ∧
      (andrasfaiGraph 2).Colorable 3 ∧
      Fintype.card (Fin 5) < 3 * (andrasfaiGraph 2).minDegree := by
  refine ⟨cliqueFree_three_andrasfaiGraph 2, colorable_three_andrasfaiGraph 2, ?_⟩
  rw [minDegree_andrasfaiGraph (by decide), Fintype.card_fin]
  decide

/-- Sharpness witness for `CliqueFree 3`: `K_3` is `3`-colorable and satisfies
`Fintype.card (Fin 3) < 3 * minDegree`, yet admits no homomorphism into any `andrasfaiGraph d`
since every Andrásfai graph is triangle-free. -/
theorem chenJinKoh_sharp_cliqueFree_three :
    (⊤ : SimpleGraph (Fin 3)).Colorable 3 ∧
      Fintype.card (Fin 3) < 3 * (⊤ : SimpleGraph (Fin 3)).minDegree ∧
      ∀ d : ℕ, IsEmpty ((⊤ : SimpleGraph (Fin 3)) →g andrasfaiGraph d) := by
  refine ⟨colorable_of_fintype _, ?_, fun d ↦ ⟨fun φ ↦ ?_⟩⟩
  · have hdeg : (⊤ : SimpleGraph (Fin 3)).minDegree = 2 := by
      obtain ⟨v, hv⟩ := (⊤ : SimpleGraph (Fin 3)).exists_minimal_degree_vertex
      rw [hv, complete_graph_degree, Fintype.card_fin]
    rw [hdeg, Fintype.card_fin]
    decide
  · have h01 : (andrasfaiGraph d).Adj (φ 0) (φ 1) := φ.map_rel (by decide)
    have h02 : (andrasfaiGraph d).Adj (φ 0) (φ 2) := φ.map_rel (by decide)
    have h12 : (andrasfaiGraph d).Adj (φ 1) (φ 2) := φ.map_rel (by decide)
    refine cliqueFree_three_andrasfaiGraph d {φ 0, φ 1, φ 2} ?_
    rw [isNClique_iff, Finset.card_eq_three]
    refine ⟨?_, φ 0, φ 1, φ 2, h01.ne, h02.ne, h12.ne, rfl⟩
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact (hxy rfl).elim | exact h01 | exact h01.symm
      | exact h02 | exact h02.symm | exact h12 | exact h12.symm

end PaperLib.SimpleGraph
