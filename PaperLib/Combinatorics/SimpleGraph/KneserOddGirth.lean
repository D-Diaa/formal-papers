module

public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import PaperLib.Combinatorics.SimpleGraph.OddGirth

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Odd Girth, Bipartiteness Threshold, and Homomorphism Obstructions for Kneser Graphs

This module establishes the bipartite-threshold characterization and exact odd girth of canonical
Kneser graphs `SimpleGraph.kneserGraph V r`, together with odd-girth homomorphism obstructions
between Kneser graphs:

1. **Bipartiteness at or below `2 * r`**: `kneserGraph V r` is bipartite whenever
   `Fintype.card V ≤ 2 * r` (in particular, `kneserGraph (Fin (2 * r)) r` is bipartite).
2. **Double-counting odd-walk lower bound**: every odd closed walk `w` in `kneserGraph V r`
   (`1 ≤ r`) satisfies `2 * w.length * r ≤ Fintype.card V * (w.length - 1)`, forcing
   `2 * r + 1 ≤ w.length` whenever `Fintype.card V = 2 * r + 1`.
3. **Exact odd girth of odd Kneser graphs**: constructing an explicit homomorphism
   `cycleGraph (2 * r + 1) →g kneserGraph (Fin (2 * r + 1)) r` yields
   `(kneserGraph V r).eoddGirth = ((2 * r + 1 : ℕ) : ℕ∞)` and
   `(kneserGraph V r).oddGirth = 2 * r + 1` whenever `Fintype.card V = 2 * r + 1` and `1 ≤ r`,
   and shows `kneserGraph V r` is nonbipartite whenever `2 * r + 1 ≤ Fintype.card V` and `1 ≤ r`.
4. **Homomorphism monotonicity and Kneser obstructions**: graph homomorphisms satisfy
   `H.eoddGirth ≤ G.eoddGirth`, whence `IsEmpty (kneserGraph V r →g kneserGraph W s)` whenever
   `1 ≤ r`, `r < s`, `2 * r + 1 ≤ Fintype.card V`, and `Fintype.card W = 2 * s + 1` (or when
   `Fintype.card W ≤ 2 * s`).

## Main declarations

- `SimpleGraph.isBipartite_kneserGraph_of_card_le_two_mul`,
  `SimpleGraph.isBipartite_kneserGraph_two_mul`,
  `SimpleGraph.eoddGirth_kneserGraph_eq_top_of_card_le_two_mul`
- `SimpleGraph.two_mul_length_mul_le_card_mul_sub_one_of_odd_walk_kneserGraph`,
  `SimpleGraph.two_mul_add_one_le_length_of_odd_walk_kneserGraph`
- `SimpleGraph.cycleGraphToKneserGraph`, `SimpleGraph.eoddGirth_kneserGraph`,
  `SimpleGraph.oddGirth_kneserGraph`, `SimpleGraph.not_isBipartite_kneserGraph`
- `SimpleGraph.eoddGirth_le_of_hom`, `SimpleGraph.isEmpty_hom_of_eoddGirth_lt`,
  `SimpleGraph.isEmpty_hom_of_not_isBipartite_of_isBipartite`,
  `SimpleGraph.isEmpty_hom_kneserGraph_of_lt`,
  `SimpleGraph.isEmpty_embedding_kneserGraph_of_lt`,
  `SimpleGraph.isEmpty_hom_kneserGraph_of_card_le_two_mul`
- Concrete witnesses on `Fin 3`, `Fin 4`, `Fin 5`, `Fin 7`, and `Fin 9`.
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Bipartiteness of Kneser Graphs with `|V| ≤ 2r` -/

section BipartiteThreshold

variable {V : Type*}

/-- Whenever `Fintype.card V ≤ 2 * r`, the Kneser graph `kneserGraph V r` is bipartite. -/
theorem isBipartite_kneserGraph_of_card_le_two_mul [Fintype V] {r : ℕ}
    (h : Fintype.card V ≤ 2 * r) : (kneserGraph V r).IsBipartite := by
  classical
  rcases lt_or_eq_of_le h with hlt | heq
  · rw [kneserGraph_eq_bot_of_card_lt_two_mul hlt]
    exact ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) fun hadj ↦ by simp at hadj⟩
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [kneserGraph_zero]
      exact ⟨Coloring.mk (fun _ ↦ (0 : Fin 2)) fun hadj ↦ by simp at hadj⟩
    · have hpos : 0 < Fintype.card V := by omega
      have hne : Nonempty V := Fintype.card_pos_iff.mp hpos
      let v₀ : V := Classical.arbitrary V
      refine ⟨Coloring.mk (fun s ↦ if v₀ ∈ s.1 then (0 : Fin 2) else 1) fun {s t} hadj ↦ ?_⟩
      have hdisj : Disjoint s.1 t.1 := (kneserGraph_adj r s t).mp hadj |>.2
      by_cases hs : v₀ ∈ s.1 <;> by_cases ht : v₀ ∈ t.1
      · exact False.elim (Finset.disjoint_left.mp hdisj hs ht)
      · simp [hs, ht]
      · simp [hs, ht]
      · exfalso
        have hsub : s.1 ∪ t.1 ⊆ Finset.univ.erase v₀ := by
          intro x hx
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
          rintro rfl
          exact (Finset.mem_union.mp hx).elim hs ht
        have hcard_union : (s.1 ∪ t.1).card = 2 * r := by
          rw [Finset.card_union_of_disjoint hdisj, s.2, t.2, two_mul]
        have hcard_erase : (Finset.univ.erase v₀).card = Fintype.card V - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ]
        have hle := Finset.card_le_card hsub
        omega

/-- For every `r : ℕ`, `kneserGraph (Fin (2 * r)) r` is bipartite. -/
theorem isBipartite_kneserGraph_two_mul (r : ℕ) :
    (kneserGraph (Fin (2 * r)) r).IsBipartite :=
  isBipartite_kneserGraph_of_card_le_two_mul (by simp)

/-- Whenever `Fintype.card V ≤ 2 * r`, `(kneserGraph V r).eoddGirth = ⊤`. -/
theorem eoddGirth_kneserGraph_eq_top_of_card_le_two_mul [Fintype V] {r : ℕ}
    (h : Fintype.card V ≤ 2 * r) : (kneserGraph V r).eoddGirth = ⊤ :=
  eoddGirth_eq_top.mpr (isBipartite_kneserGraph_of_card_le_two_mul h)

end BipartiteThreshold

/-! ### 2. Double-Counting Odd Closed Walk Lower Bound -/

section WalkBound

variable {V : Type*}

/-- Every odd closed walk `w` in `kneserGraph V r` (`1 ≤ r`) satisfies
`2 * w.length * r ≤ Fintype.card V * (w.length - 1)`. -/
theorem two_mul_length_mul_le_card_mul_sub_one_of_odd_walk_kneserGraph [Fintype V] {r : ℕ}
    (hr : 1 ≤ r) {s : {s : Finset V // s.card = r}} {w : (kneserGraph V r).Walk s s}
    (hodd : Odd w.length) :
    2 * w.length * r ≤ Fintype.card V * (w.length - 1) := by
  classical
  set m := w.length
  have hm_pos : 0 < m := Odd.pos hodd
  let next : Fin m → Fin m := fun i ↦ ⟨(i.1 + 1) % m, Nat.mod_lt _ hm_pos⟩
  have hnext_inj : Function.Injective next := by
    intro i j hij
    have h1 : (i.1 + 1) % m = (j.1 + 1) % m := congrArg Fin.val hij
    have hi : i.1 < m := i.isLt
    have hj : j.1 < m := j.isLt
    by_cases hi1 : i.1 + 1 < m <;> by_cases hj1 : j.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at h1
      exact Fin.ext (by omega)
    · have hj_eq : j.1 + 1 = m := by omega
      rw [Nat.mod_eq_of_lt hi1, hj_eq, Nat.mod_self] at h1
      omega
    · have hi_eq : i.1 + 1 = m := by omega
      rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj1] at h1
      omega
    · exact Fin.ext (by omega)
  let W : Fin m → Finset V := fun i ↦ (w.getVert i.1).1
  have hdisj : ∀ i : Fin m, Disjoint (W i) (W (next i)) := by
    intro i
    have hadj : (kneserGraph V r).Adj (w.getVert i.1) (w.getVert (i.1 + 1)) :=
      w.adj_getVert_succ i.isLt
    have hvert : w.getVert (i.1 + 1) = w.getVert (next i).1 := by
      by_cases hlt : i.1 + 1 < m
      · simp [next, Nat.mod_eq_of_lt hlt]
      · have heq : i.1 + 1 = m := by omega
        have hnext0 : (next i).1 = 0 := by simp [next, heq]
        rw [heq, hnext0, w.getVert_length, w.getVert_zero]
    rw [hvert] at hadj
    exact (kneserGraph_adj_iff_disjoint hr _ _).mp hadj
  let hits : V → Finset (Fin m) := fun x ↦ Finset.univ.filter fun i ↦ x ∈ W i
  have hhits_bound : ∀ x : V, 2 * (hits x).card ≤ m - 1 := by
    intro x
    have hdisj_sets : Disjoint (hits x) ((hits x).map ⟨next, hnext_inj⟩) := by
      refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj₂
      have hx₁ : x ∈ W i := (Finset.mem_filter.mp hi).2
      have hx₂ : x ∈ W (next i) := (Finset.mem_filter.mp hj₁).2
      exact Finset.disjoint_left.mp (hdisj i) hx₁ hx₂
    have hcard_union :
        2 * (hits x).card = (hits x ∪ (hits x).map ⟨next, hnext_inj⟩).card := by
      rw [Finset.card_union_of_disjoint hdisj_sets, Finset.card_map, two_mul]
    have hle_m : 2 * (hits x).card ≤ m := by
      rw [hcard_union]
      simpa using (hits x ∪ (hits x).map ⟨next, hnext_inj⟩).card_le_univ
    obtain ⟨t, ht⟩ := hodd
    omega
  have hdouble :
      m * r = ∑ x : V, (hits x).card := by
    have h1 : m * r = ∑ i : Fin m, (W i).card := by
      have hcard : ∀ i : Fin m, (W i).card = r := fun i ↦ (w.getVert i.1).2
      simp [hcard]
    have h2 : ∑ i : Fin m, (W i).card = ∑ i : Fin m, ∑ x : V, if x ∈ W i then 1 else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.card_filter (p := fun x : V ↦ x ∈ W i), Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    have h3 : (∑ i : Fin m, ∑ x : V, if x ∈ W i then 1 else 0) =
        ∑ x : V, ∑ i : Fin m, if x ∈ W i then 1 else 0 := Finset.sum_comm
    have h4 : (∑ x : V, ∑ i : Fin m, if x ∈ W i then 1 else 0) = ∑ x : V, (hits x).card := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.card_filter]
    exact h1.trans (h2.trans (h3.trans h4))
  calc
    2 * w.length * r = 2 * (m * r) := by ring
    _ = 2 * ∑ x : V, (hits x).card := by rw [hdouble]
    _ = ∑ x : V, 2 * (hits x).card := Finset.mul_sum _ _ _
    _ ≤ ∑ _x : V, (m - 1) := Finset.sum_le_sum fun x _ ↦ hhits_bound x
    _ = Fintype.card V * (w.length - 1) := by simp [m]

/-- In `kneserGraph V r` with `Fintype.card V = 2 * r + 1` and `1 ≤ r`, every odd closed walk has
length at least `2 * r + 1`. -/
theorem two_mul_add_one_le_length_of_odd_walk_kneserGraph [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    (hcard : Fintype.card V = 2 * r + 1) {s : {s : Finset V // s.card = r}}
    {w : (kneserGraph V r).Walk s s} (hodd : Odd w.length) :
    2 * r + 1 ≤ w.length := by
  have hbound := two_mul_length_mul_le_card_mul_sub_one_of_odd_walk_kneserGraph hr hodd
  rw [hcard] at hbound
  have hm_pos : 1 ≤ w.length := Odd.pos hodd
  have hmul : (2 * r + 1) * (w.length - 1) + (2 * r + 1) = (2 * r + 1) * w.length := by
    conv_rhs => rw [← Nat.sub_add_cancel hm_pos, Nat.mul_add, Nat.mul_one]
  have hleft : 2 * w.length * r + w.length = (2 * r + 1) * w.length := by ring
  omega

end WalkBound

/-! ### 3. Exact Odd Girth of Odd Kneser Graphs `K(2r + 1, r)` -/

section OddKneserGirth

private lemma mod_add_lt_ne {X d m : ℕ} (hd0 : 0 < d) (hdm : d < m) :
    X % m ≠ (X + d) % m := by
  intro heq
  rw [Nat.add_mod, Nat.mod_eq_of_lt hdm] at heq
  by_cases hlt : X % m + d < m
  · rw [Nat.mod_eq_of_lt hlt] at heq; omega
  · have hlt2 : X % m + d - m < m := by
      have := Nat.mod_lt X (by omega : 0 < m)
      omega
    have hstep : (X % m + d) % m = X % m + d - m := by
      conv_lhs =>
        rw [show X % m + d = (X % m + d - m) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hlt2]
    rw [hstep] at heq
    omega

private def cycleInterval (r : ℕ) (t : Fin (2 * r + 1)) : Finset (Fin (2 * r + 1)) :=
  Finset.univ.image fun a : Fin r ↦ ⟨(t.1 * r + a.1) % (2 * r + 1), Nat.mod_lt _ (by omega)⟩

private lemma card_cycleInterval (r : ℕ) (t : Fin (2 * r + 1)) :
    (cycleInterval r t).card = r := by
  unfold cycleInterval
  rw [Finset.card_image_of_injective _ fun a b hab ↦ ?_, Finset.card_univ, Fintype.card_fin]
  have hmod : (t.1 * r + a.1) % (2 * r + 1) = (t.1 * r + b.1) % (2 * r + 1) :=
    congrArg Fin.val hab
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hsum : t.1 * r + b.1 = (t.1 * r + a.1) + (b.1 - a.1) := by omega
    rw [hsum] at hmod
    exact mod_add_lt_ne (by omega) (by omega) hmod
  · have hsum : t.1 * r + a.1 = (t.1 * r + b.1) + (a.1 - b.1) := by omega
    rw [hsum] at hmod
    exact mod_add_lt_ne (by omega) (by omega) hmod.symm

private lemma disjoint_cycleInterval_add_one {r : ℕ} (hr : 1 ≤ r) (t : Fin (2 * r + 1)) :
    Disjoint (cycleInterval r t) (cycleInterval r (t + 1)) := by
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  unfold cycleInterval at hx₁ hx₂
  obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hx₁
  obtain ⟨a₂, _, ha₂⟩ := Finset.mem_image.mp hx₂
  have hmod : ((t + 1).1 * r + a₂.1) % (2 * r + 1) = (t.1 * r + a₁.1) % (2 * r + 1) :=
    congrArg Fin.val ha₂
  have ht1 : (t + 1).1 = (t.1 + 1) % (2 * r + 1) := by
    change (t.1 + 1 % (2 * r + 1)) % (2 * r + 1) = (t.1 + 1) % (2 * r + 1)
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * r + 1)]
  rw [ht1] at hmod
  by_cases hlt : t.1 + 1 < 2 * r + 1
  · rw [Nat.mod_eq_of_lt hlt] at hmod
    have hsum : (t.1 + 1) * r + a₂.1 = (t.1 * r + a₁.1) + (r + a₂.1 - a₁.1) := by
      have ha₁ : a₁.1 < r := a₁.isLt
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hsum] at hmod
    exact mod_add_lt_ne (by omega : 0 < r + a₂.1 - a₁.1)
      (by have := a₂.isLt; omega : r + a₂.1 - a₁.1 < 2 * r + 1) hmod.symm
  · have ht_eq : t.1 = 2 * r := by omega
    rw [ht_eq, Nat.mod_self, zero_mul, zero_add] at hmod
    have hmul : 2 * r * r + a₁.1 = (r - 1) * (2 * r + 1) + (r + 1 + a₁.1) := by
      zify [hr]; ring
    rw [hmul, mul_comm (r - 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := a₁.isLt; omega),
      Nat.mod_eq_of_lt (by have := a₂.isLt; omega)] at hmod
    omega

/-- Explicit graph homomorphism `cycleGraph (2 * r + 1) →g kneserGraph (Fin (2 * r + 1)) r`
for `1 ≤ r`, sending vertex `t` to the cyclic `r`-interval starting at `t * r`. -/
def cycleGraphToKneserGraph {r : ℕ} (hr : 1 ≤ r) :
    cycleGraph (2 * r + 1) →g kneserGraph (Fin (2 * r + 1)) r where
  toFun t := ⟨cycleInterval r t, card_cycleInterval r t⟩
  map_rel' {u v} hadj := by
    rw [kneserGraph_adj_iff_disjoint hr]
    have hadj' : (u - v).val = 1 ∨ (v - u).val = 1 := cycleGraph_adj'.mp hadj
    have h1 : (1 : Fin (2 * r + 1)).val = 1 := by
      change 1 % (2 * r + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    rcases hadj' with h | h
    · have huv : u = v + 1 := sub_eq_iff_eq_add'.mp (Fin.ext (h.trans h1.symm))
      subst huv
      exact (disjoint_cycleInterval_add_one hr v).symm
    · have hvu : v = u + 1 := sub_eq_iff_eq_add'.mp (Fin.ext (h.trans h1.symm))
      subst hvu
      exact disjoint_cycleInterval_add_one hr u

private def cycleGraph_congr_iso {m n : ℕ} (h : m = n) : cycleGraph m ≃g cycleGraph n where
  toEquiv := finCongr h
  map_rel_iff' := by subst h; simp

/-- Every odd Kneser graph `kneserGraph V r` with `Fintype.card V = 2 * r + 1` and `1 ≤ r` has
extended odd girth equal to `2 * r + 1`. -/
theorem eoddGirth_kneserGraph {V : Type*} [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    (hcard : Fintype.card V = 2 * r + 1) :
    (kneserGraph V r).eoddGirth = ((2 * r + 1 : ℕ) : ℕ∞) := by
  have he : kneserGraph (Fin (2 * r + 1)) r ≃g kneserGraph V r :=
    kneserGraphIso (Fintype.equivFinOfCardEq hcard).symm r
  rw [← he.eoddGirth_eq]
  refine le_antisymm ?_ ?_
  · let iso := cycleGraph_congr_iso (by omega : 2 * r - 2 + 3 = 2 * r + 1)
    let c := (cycleGraph.cycle (2 * r - 2)).map iso.toHom
    have hclen : c.length = 2 * r + 1 := by
      simp only [c, Walk.length_map, cycleGraph.length_cycle]
      omega
    let w := c.map (cycleGraphToKneserGraph hr)
    have hwlen : w.length = 2 * r + 1 := (c.length_map _).trans hclen
    have hodd : Odd w.length := by rw [hwlen]; exact ⟨r, rfl⟩
    simpa [hwlen] using w.eoddGirth_le_length_of_odd hodd
  · rw [le_eoddGirth]
    intro s w _ hodd
    exact ENat.natCast_le_natCast.mpr
      (two_mul_add_one_le_length_of_odd_walk_kneserGraph hr (by simp) hodd)

/-- Every odd Kneser graph `kneserGraph V r` with `Fintype.card V = 2 * r + 1` and `1 ≤ r` has
odd girth `2 * r + 1`. -/
theorem oddGirth_kneserGraph {V : Type*} [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    (hcard : Fintype.card V = 2 * r + 1) :
    (kneserGraph V r).oddGirth = 2 * r + 1 := by
  simp [oddGirth_def, eoddGirth_kneserGraph hr hcard]

/-- Whenever `1 ≤ r` and `2 * r + 1 ≤ Fintype.card V`, `kneserGraph V r` is nonbipartite (and in
particular `(kneserGraph V r).eoddGirth ≤ 2 * r + 1`). -/
theorem eoddGirth_kneserGraph_le_of_le {V : Type*} [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    (hcard : 2 * r + 1 ≤ Fintype.card V) :
    (kneserGraph V r).eoddGirth ≤ ((2 * r + 1 : ℕ) : ℕ∞) := by
  let f : Fin (2 * r + 1) ↪ V :=
    ⟨fun i ↦ (Fintype.equivFin V).symm ⟨i.1, lt_of_lt_of_le i.isLt hcard⟩,
      fun i j hij ↦ by
        have h1 := congrArg Fin.val ((Fintype.equivFin V).symm.injective hij)
        exact Fin.ext h1⟩
  have hle : (kneserGraph V r).eoddGirth ≤ (kneserGraph (Fin (2 * r + 1)) r).eoddGirth :=
    (kneserGraphMap f r).isContained.eoddGirth_le
  rw [eoddGirth_kneserGraph (V := Fin (2 * r + 1)) hr (by simp)] at hle
  exact hle

/-- Whenever `1 ≤ r` and `2 * r + 1 ≤ Fintype.card V`, `kneserGraph V r` is nonbipartite. -/
theorem not_isBipartite_kneserGraph {V : Type*} [Fintype V] {r : ℕ} (hr : 1 ≤ r)
    (hcard : 2 * r + 1 ≤ Fintype.card V) :
    ¬ (kneserGraph V r).IsBipartite := by
  rw [← eoddGirth_eq_top]
  intro htop
  have hle := eoddGirth_kneserGraph_le_of_le hr hcard
  rw [htop] at hle
  exact ENat.natCast_ne_top _ (top_le_iff.mp hle)

end OddKneserGirth

/-! ### 4. Homomorphism Obstructions Between Kneser Graphs -/

section HomomorphismObstructions

variable {V W : Type*}

/-- Every graph homomorphism `f : G →g H` satisfies `H.eoddGirth ≤ G.eoddGirth`. -/
theorem eoddGirth_le_of_hom {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) :
    H.eoddGirth ≤ G.eoddGirth := by
  by_cases hbip : G.IsBipartite
  · simp [eoddGirth_eq_top.mpr hbip]
  · obtain ⟨v, c, _, hodd, hlen⟩ := exists_eoddGirth_eq_length hbip
    have hodd' : Odd (c.map f).length := by simpa [c.length_map f] using hodd
    calc
      H.eoddGirth ≤ ((c.map f).length : ℕ∞) := Walk.eoddGirth_le_length_of_odd hodd'
      _ = (c.length : ℕ∞) := by rw [c.length_map f]
      _ = G.eoddGirth := hlen.symm

/-- If `G.eoddGirth < H.eoddGirth`, no graph homomorphism `G →g H` exists. -/
theorem isEmpty_hom_of_eoddGirth_lt {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.eoddGirth < H.eoddGirth) : IsEmpty (G →g H) :=
  ⟨fun f ↦ not_le_of_gt h (eoddGirth_le_of_hom f)⟩

/-- No homomorphism exists from a nonbipartite graph to a bipartite graph. -/
theorem isEmpty_hom_of_not_isBipartite_of_isBipartite {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : ¬ G.IsBipartite) (hH : H.IsBipartite) : IsEmpty (G →g H) :=
  isEmpty_hom_of_eoddGirth_lt (lt_of_lt_of_eq (lt_top_iff_ne_top.mpr (eoddGirth_ne_top.mpr hG))
    (eoddGirth_eq_top.mpr hH).symm)

/-- **Kneser odd-girth homomorphism obstruction**: whenever `1 ≤ r`, `r < s`,
`2 * r + 1 ≤ Fintype.card V`, and `Fintype.card W = 2 * s + 1`, there is no graph homomorphism
`kneserGraph V r →g kneserGraph W s`. -/
theorem isEmpty_hom_kneserGraph_of_lt [Fintype V] [Fintype W] {r s : ℕ} (hr : 1 ≤ r) (hrs : r < s)
    (hV : 2 * r + 1 ≤ Fintype.card V) (hW : Fintype.card W = 2 * s + 1) :
    IsEmpty (kneserGraph V r →g kneserGraph W s) := by
  refine isEmpty_hom_of_eoddGirth_lt ?_
  have hs : 1 ≤ s := by omega
  rw [eoddGirth_kneserGraph hs hW]
  refine lt_of_le_of_lt (eoddGirth_kneserGraph_le_of_le hr hV) ?_
  exact ENat.natCast_lt_natCast.mpr (by omega)

/-- Consequently, no induced embedding `kneserGraph V r ↪g kneserGraph W s` exists either under the
same hypotheses. -/
theorem isEmpty_embedding_kneserGraph_of_lt [Fintype V] [Fintype W] {r s : ℕ} (hr : 1 ≤ r)
    (hrs : r < s) (hV : 2 * r + 1 ≤ Fintype.card V) (hW : Fintype.card W = 2 * s + 1) :
    IsEmpty (kneserGraph V r ↪g kneserGraph W s) :=
  ⟨fun e ↦ (isEmpty_hom_kneserGraph_of_lt hr hrs hV hW).false e.toHom⟩

/-- No homomorphism exists from a nonbipartite Kneser graph `kneserGraph V r`
(`1 ≤ r`, `2 * r + 1 ≤ Fintype.card V`) into any bipartite Kneser graph `kneserGraph W s`
(`Fintype.card W ≤ 2 * s`). -/
theorem isEmpty_hom_kneserGraph_of_card_le_two_mul [Fintype V] [Fintype W] {r s : ℕ} (hr : 1 ≤ r)
    (hV : 2 * r + 1 ≤ Fintype.card V) (hW : Fintype.card W ≤ 2 * s) :
    IsEmpty (kneserGraph V r →g kneserGraph W s) :=
  isEmpty_hom_of_not_isBipartite_of_isBipartite
    (not_isBipartite_kneserGraph hr hV)
    (isBipartite_kneserGraph_of_card_le_two_mul hW)

end HomomorphismObstructions

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- The Petersen graph `kneserGraph (Fin 5) 2` has extended odd girth `5`. -/
theorem eoddGirth_kneserGraph_fin_five_two :
    (kneserGraph (Fin 5) 2).eoddGirth = 5 :=
  eoddGirth_kneserGraph (by omega) (by simp)

/-- There is no graph homomorphism from `kneserGraph (Fin 5) 2` into `kneserGraph (Fin 9) 4`. -/
theorem isEmpty_hom_kneserGraph_fin_five_two_fin_nine_four :
    IsEmpty (kneserGraph (Fin 5) 2 →g kneserGraph (Fin 9) 4) :=
  isEmpty_hom_kneserGraph_of_lt (by omega) (by omega) (by simp) (by simp)

/-- There is no graph homomorphism from `kneserGraph (Fin 5) 2` into the bipartite graph
`kneserGraph (Fin 4) 2`. -/
theorem isEmpty_hom_kneserGraph_fin_five_two_fin_four_two :
    IsEmpty (kneserGraph (Fin 5) 2 →g kneserGraph (Fin 4) 2) :=
  isEmpty_hom_kneserGraph_of_card_le_two_mul (by omega) (by simp) (by simp)

end Witnesses

end SimpleGraph
