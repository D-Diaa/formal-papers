module

public import PaperLib.Combinatorics.SimpleGraph.ColoredBipartite
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartition and Bi-Acyclicity of Monogenic Factorial Bipartite Graph Classes

This module proves under standard Lean axioms Allen's $F^*_{p,p}$-free bipartition theorem and the
acyclicity criterion for finite colored bipartite obstructions defining factorial monogenic classes
(established via Erdős's probabilistic deletion construction of dense high-girth bipartite graphs).

## Main results

* `PaperLib.SimpleGraph.allen_fStar_free_bipartition_proof`: constructive one-vertex pivot
  bipartition of finite $F^*_{p,p}$-free colored bipartite graphs.
* `PaperLib.SimpleGraph.isAcyclic_of_hasAtMostFactorialSpeed_hFree`: every finite colored bipartite
  graph `H` whose `H`-free colored bipartite family has at most factorial speed is acyclic.

## References

* P. Allen, "Forbidden Induced Bipartite Subgraphs and Factorial Properties",
  *J. Graph Theory* **60**:3 (2009), 219–241, Theorem 2 & Corollary 9,
  `doi:10.1002/jgt.20355`.
* P. Erdős, "Graph Theory and Probability", *Canad. J. Math.* **11** (1959), 34–38,
  `doi:10.4153/CJM-1959-003-9`.
* V. V. Lozin and V. Zamaraev, "The Structure and the Number of $P_7$-Free Bipartite Graphs",
  *European J. Combin.* **65** (2017), 143–153, Theorem 1,
  `doi:10.1016/j.ejc.2017.05.008`.
-/

public section

namespace PaperLib.SimpleGraph

open Finset
open scoped BigOperators Nat

/-! ### 1. Allen's $F^*_{p,p}$-Free Bipartition -/

/-- Constructive one-vertex pivot proof of Allen's $F^*_{p,p}$-free bipartition (Allen 2009,
Corollary 9). -/
theorem allen_fStar_free_bipartition_proof {X Y : Type*}
    (G : ColoredBipartiteGraph X Y) {p : ℕ} (_hp : 1 ≤ p)
    (hfree : ¬HasInducedBipartiteSubgraph (doubleStarFStar p p) G) :
    ∃ (X₁ : Set X) (Y₁ : Set Y), Y₁ᶜ.ncard ≤ 1 ∧
      IsEmpty (LeftInducedEmb (doubleStarF p p) (G.induce X₁ Y₁)) ∧
      IsEmpty (LeftInducedEmb (doubleStarF p p) (G.induce X₁ᶜ Y₁).bipCompl) := by
  by_cases hY : IsEmpty Y
  · refine ⟨∅, Set.univ, by simp, ⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩⟩
    · exact hY.false (f.mapRight ⟨0, by omega⟩).1
    · exact hY.false (f.mapRight ⟨0, by omega⟩).1
  · rw [not_isEmpty_iff] at hY
    obtain ⟨y₀⟩ := hY
    let X₁ : Set X := {x : X | ¬G.Adj x y₀}
    let Y₁ : Set Y := ({y₀} : Set Y)ᶜ
    have hY₁c : Y₁ᶜ.ncard ≤ 1 := by simp [Y₁]
    refine ⟨X₁, Y₁, hY₁c, ⟨fun f ↦ ?_⟩, ⟨fun f ↦ ?_⟩⟩
    · -- Extend `f : doubleStarF p p ↪ G[X₁, Y₁]` to `doubleStarFStar p p ↪ G` via `2p + 1 ↦ y₀`
      let mapL : Fin 2 ↪ X :=
        { toFun := fun u ↦ (f.mapLeft u).1
          inj' := fun u v h ↦ f.mapLeft.injective (Subtype.ext h) }
      let mapR : Fin (p + p + 2) ↪ Y :=
        { toFun := fun v ↦
            if hv : v.1 < p + p + 1 then (f.mapRight ⟨v.1, hv⟩).1 else y₀
          inj' := fun u v heq ↦ by
            dsimp only at heq
            by_cases hu : u.1 < p + p + 1 <;> by_cases hv : v.1 < p + p + 1 <;>
              simp only [hu, hv, ↓reduceDIte] at heq
            · have hmk := f.mapRight.injective (Subtype.ext heq)
              exact Fin.ext (Fin.mk.inj hmk)
            · exact False.elim ((f.mapRight ⟨u.1, hu⟩).2 (Set.mem_singleton_iff.mpr heq))
            · exact False.elim ((f.mapRight ⟨v.1, hv⟩).2 (Set.mem_singleton_iff.mpr heq.symm))
            · exact Fin.ext (by omega) }
      refine hfree (Or.inl ⟨⟨mapL, mapR, fun u v ↦ ?_⟩⟩)
      change (doubleStarFStar p p).Adj u v ↔
        G.Adj (f.mapLeft u).1 (if hv : v.1 < p + p + 1 then (f.mapRight ⟨v.1, hv⟩).1 else y₀)
      by_cases hv : v.1 < p + p + 1
      · simp only [hv, ↓reduceDIte]
        exact (f.map_adj_iff u ⟨v.1, hv⟩)
      · simp only [hv, ↓reduceDIte]
        have hnotG : ¬G.Adj (f.mapLeft u).1 y₀ := (f.mapLeft u).2
        have hnotF : ¬(doubleStarFStar p p).Adj u v := by
          rw [doubleStarFStar_adj_iff]
          rintro (⟨_, h | h⟩ | ⟨_, ⟨_, h⟩ | h⟩) <;> omega
        exact iff_of_false hnotF hnotG
    · -- Extend `f : doubleStarF p p ↪ (G[X₁ᶜ, Y₁]).bipCompl` to `doubleStarFStar p p ↪ G`
      -- by swapping `0 ↔ 1` on the left, sending `2p ↦ y₀`, and sending `2p + 1 ↦ fR (2p)`!
      let flip2 (u : Fin 2) : Fin 2 := if u = 0 then 1 else 0
      have hflip2_inj : Function.Injective flip2 := by decide
      let mapL : Fin 2 ↪ X :=
        { toFun := fun u ↦ (f.mapLeft (flip2 u)).1
          inj' := fun u v h ↦ hflip2_inj (f.mapLeft.injective (Subtype.ext h)) }
      let mapR : Fin (p + p + 2) ↪ Y :=
        { toFun := fun v ↦
            if hv : v.1 < p + p then (f.mapRight ⟨v.1, by omega⟩).1
            else if v.1 = p + p then y₀
            else (f.mapRight ⟨p + p, by omega⟩).1
          inj' := fun u v heq ↦ by
            dsimp only at heq
            by_cases hu1 : u.1 < p + p <;> by_cases hv1 : v.1 < p + p
            · simp only [hu1, hv1, ↓reduceDIte] at heq
              exact Fin.ext (Fin.mk.inj (f.mapRight.injective (Subtype.ext heq)))
            · simp only [hu1, hv1, ↓reduceDIte] at heq
              by_cases hv2 : v.1 = p + p
              · simp only [hv2, ↓reduceIte] at heq
                exact False.elim ((f.mapRight ⟨u.1, by omega⟩).2 (Set.mem_singleton_iff.mpr heq))
              · simp only [hv2, ↓reduceIte] at heq
                have := Fin.mk.inj (f.mapRight.injective (Subtype.ext heq)); omega
            · simp only [hu1, hv1, ↓reduceDIte] at heq
              by_cases hu2 : u.1 = p + p
              · simp only [hu2, ↓reduceIte] at heq
                exact False.elim
                  ((f.mapRight ⟨v.1, by omega⟩).2 (Set.mem_singleton_iff.mpr heq.symm))
              · simp only [hu2, ↓reduceIte] at heq
                have := Fin.mk.inj (f.mapRight.injective (Subtype.ext heq)); omega
            · simp only [hu1, hv1, ↓reduceDIte] at heq
              by_cases hu2 : u.1 = p + p <;> by_cases hv2 : v.1 = p + p
              · exact Fin.ext (by omega)
              · simp only [hu2, hv2, ↓reduceIte] at heq
                exact False.elim
                  ((f.mapRight ⟨p + p, by omega⟩).2 (Set.mem_singleton_iff.mpr heq.symm))
              · simp only [hu2, hv2, ↓reduceIte] at heq
                exact False.elim
                  ((f.mapRight ⟨p + p, by omega⟩).2 (Set.mem_singleton_iff.mpr heq))
              · exact Fin.ext (by omega) }
      refine hfree (Or.inl ⟨⟨mapL, mapR, fun u v ↦ ?_⟩⟩)
      change (doubleStarFStar p p).Adj u v ↔
        G.Adj (f.mapLeft (flip2 u)).1
          (if hv : v.1 < p + p then (f.mapRight ⟨v.1, by omega⟩).1
           else if v.1 = p + p then y₀
           else (f.mapRight ⟨p + p, by omega⟩).1)
      by_cases hv1 : v.1 < p + p
      · simp only [hv1, ↓reduceDIte]
        have hspec := f.map_adj_iff (flip2 u) ⟨v.1, by omega⟩
        simp only [ColoredBipartiteGraph.bipCompl_adj_iff,
          ColoredBipartiteGraph.induce_adj_iff] at hspec
        have hGiff : G.Adj (f.mapLeft (flip2 u)).1 (f.mapRight ⟨v.1, by omega⟩).1 ↔
            ¬(doubleStarF p p).Adj (flip2 u) ⟨v.1, by omega⟩ :=
          (not_iff_comm.mp hspec.symm).symm
        rw [hGiff, doubleStarFStar_adj_iff, doubleStarF_adj_iff]
        fin_cases u <;> simp [flip2] <;> omega
      · simp only [hv1, ↓reduceDIte]
        by_cases hv2 : v.1 = p + p
        · simp only [hv2, ↓reduceIte]
          have hGadj : G.Adj (f.mapLeft (flip2 u)).1 y₀ := by
            have hmem : (f.mapLeft (flip2 u)).1 ∈ X₁ᶜ := (f.mapLeft (flip2 u)).2
            exact Classical.not_not.mp hmem
          have hFadj : (doubleStarFStar p p).Adj u v := by
            rw [doubleStarFStar_adj_iff]; fin_cases u <;> simp [hv2]
          exact iff_of_true hFadj hGadj
        · simp only [hv2, ↓reduceIte]
          have hspec := f.map_adj_iff (flip2 u) ⟨p + p, by omega⟩
          simp only [ColoredBipartiteGraph.bipCompl_adj_iff,
            ColoredBipartiteGraph.induce_adj_iff] at hspec
          have hbridge : (doubleStarF p p).Adj (flip2 u) ⟨p + p, by omega⟩ := by
            rw [doubleStarF_adj_iff]; fin_cases u <;> simp [flip2]
          have hnotG : ¬G.Adj (f.mapLeft (flip2 u)).1 (f.mapRight ⟨p + p, by omega⟩).1 :=
            hspec.mp hbridge
          have hnotF : ¬(doubleStarFStar p p).Adj u v := by
            rw [doubleStarFStar_adj_iff]
            rintro (⟨_, h | h⟩ | ⟨_, ⟨_, h⟩ | h⟩) <;> omega
          exact iff_of_false hnotF hnotG

/-! ### 2. Acyclicity of Both `H` and `H.bipCompl` via Probabilistic Deletion -/

private lemma sq_lt_two_pow : ∀ n : ℕ, 5 ≤ n → n * n < 2 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by decide
  | n + 6, _ => by
    have ih := sq_lt_two_pow (n + 5) (by omega)
    rw [Nat.pow_succ]
    nlinarith

private lemma sub_pow_le_descFactorial (N : ℕ) : ∀ t : ℕ, (N - t) ^ t ≤ N.descFactorial t
  | 0 => by simp
  | t + 1 => by
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega : N - (t + 1) ≤ N - t)
      ((Nat.pow_le_pow_left (by omega : N - (t + 1) ≤ N - t) t).trans
        (sub_pow_le_descFactorial N t))

private lemma factorial_mul_descFactorial_eq (N : ℕ) :
    ∀ t : ℕ, t ≤ N → (N - t)! * N.descFactorial t = N !
  | 0, _ => by simp
  | t + 1, ht => by
    rw [Nat.descFactorial_succ]
    have hsub : N - t = (N - (t + 1)) + 1 := by omega
    calc (N - (t + 1))! * ((N - t) * N.descFactorial t)
        = ((N - (t + 1) + 1) * (N - (t + 1))!) * N.descFactorial t := by rw [hsub]; ring
      _ = (N - t)! * N.descFactorial t := by rw [← Nat.factorial_succ, ← hsub]
      _ = N ! := factorial_mul_descFactorial_eq N t (by omega)

private lemma choose_sub_mul_descFactorial (N m t : ℕ) (htm : t ≤ m) (hmN : m ≤ N) :
    (N - t).choose (m - t) * N.descFactorial t = N.choose m * m.descFactorial t := by
  have hpos : 0 < (m - t)! * (N - m)! :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  have h1 : (N - t).choose (m - t) * (m - t)! * (N - m)! = (N - t)! := by
    have hsub : (N - t) - (m - t) = N - m := by omega
    rw [← hsub]
    exact Nat.choose_mul_factorial_mul_factorial (by omega : m - t ≤ N - t)
  have h2 : (N - t)! * N.descFactorial t = N ! :=
    factorial_mul_descFactorial_eq N t (by omega)
  have h3 : (m - t)! * m.descFactorial t = m ! := factorial_mul_descFactorial_eq m t htm
  have h4 : N.choose m * m ! * (N - m)! = N ! := Nat.choose_mul_factorial_mul_factorial hmN
  calc (N - t).choose (m - t) * N.descFactorial t * ((m - t)! * (N - m)!)
      = ((N - t).choose (m - t) * (m - t)! * (N - m)!) * N.descFactorial t := by ring
    _ = (N - t)! * N.descFactorial t := by rw [h1]
    _ = N ! := h2
    _ = N.choose m * m ! * (N - m)! := h4.symm
    _ = N.choose m * ((m - t)! * m.descFactorial t) * (N - m)! := by rw [h3]
    _ = N.choose m * m.descFactorial t * ((m - t)! * (N - m)!) := by ring

private def bipCycleEdges {n r : ℕ} (hr : 0 < r) (xs ys : Fin r → Fin n) :
    Finset (Fin n × Fin n) :=
  Finset.univ.image (fun i : Fin r ↦ (xs i, ys i)) ∪
    Finset.univ.image (fun i : Fin r ↦ (xs ⟨(i.1 + 1) % r, Nat.mod_lt _ hr⟩, ys i))

private lemma card_bipCycleEdges_of_inj {n r : ℕ} (hr : 2 ≤ r) {xs ys : Fin r → Fin n}
    (hxs : Function.Injective xs) (hys : Function.Injective ys) :
    (bipCycleEdges (by omega : 0 < r) xs ys).card = 2 * r := by
  have hdisj : Disjoint (Finset.univ.image (fun i : Fin r ↦ (xs i, ys i)))
      (Finset.univ.image (fun i : Fin r ↦ (xs ⟨(i.1 +
        1) % r, Nat.mod_lt _ (by omega)⟩, ys i))) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
    have hij : j = i := hys (Prod.mk.inj heq).2
    subst hij
    have hmod := congrArg Fin.val (hxs (Prod.mk.inj heq).1)
    dsimp only at hmod
    by_cases hlt : j.1 + 1 < r
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · have hj : j.1 + 1 = r := by have := j.2; omega
      rw [hj, Nat.mod_self] at hmod; omega
  rw [bipCycleEdges, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ hxs (Prod.mk.inj h).1),
    Finset.card_image_of_injective _ (fun _ _ h ↦ hys (Prod.mk.inj h).2),
    Finset.card_univ, Fintype.card_fin]
  omega

private lemma exists_bipCycleEdges_subset_of_isCycle {n g : ℕ}
    (E : Finset (Fin n × Fin n)) {u : Fin n ⊕ Fin n}
    {c : (ColoredBipartiteGraph.mk (E : Set (Fin n × Fin n))).toSimpleGraph.Walk u u}
    (hc : c.IsCycle) (hlen : c.length < g) :
    ∃ (r : ℕ) (hr : 2 ≤ r), 2 * r < g ∧
      ∃ (xs ys : Fin r → Fin n),
        (bipCycleEdges (by omega : 0 < r) xs ys).card = 2 * r ∧
        bipCycleEdges (by omega : 0 < r) xs ys ⊆ E := by
  classical
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hget_inj : ∀ i j : ℕ, i < c.length → j < c.length → c.getVert i = c.getVert j → i = j := by
    intro i j hi hj heq
    have hnodup : c.support.tail.Nodup := hc.support_nodup
    have hsup_len : c.support.length = c.length + 1 := SimpleGraph.Walk.length_support c
    have htail_len : c.support.tail.length = c.length := by
      rw [List.length_tail, hsup_len]; omega
    have hget_tail : ∀ t : ℕ, (ht : t < c.length) →
        c.support.tail[t]'(by omega) = c.getVert (t + 1) := fun t ht ↦ by
      rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)]
    by_contra hne
    have hlt_aux : ∀ a b : ℕ, a < b → b < c.length → c.getVert a = c.getVert b → False := by
      intro a b hab hblt hge
      rcases eq_or_ne a 0 with rfl | ha0
      · have he1 : c.support.tail[b - 1]'(by omega) = u := by
          rw [hget_tail (b - 1) (by omega), Nat.sub_add_cancel (by omega), ← hge,
            SimpleGraph.Walk.getVert_zero]
        have he2 : c.support.tail[c.length - 1]'(by omega) = u := by
          rw [hget_tail (c.length - 1) (by omega), Nat.sub_add_cancel (by omega),
            SimpleGraph.Walk.getVert_length]
        have hidx := (List.Nodup.getElem_inj_iff hnodup).mp (he1.trans he2.symm)
        omega
      · have he1 : c.support.tail[a - 1]'(by omega) = c.support.tail[b - 1]'(by omega) := by
          rw [hget_tail (a - 1) (by omega), hget_tail (b - 1) (by omega),
            Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
          exact hge
        have hidx := (List.Nodup.getElem_inj_iff hnodup).mp he1
        omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hlt_aux i j hlt hj heq
    · exact hlt_aux j i hlt hi heq.symm
  cases u with
  | inl x₀ =>
    have hpar : ∀ t : ℕ, t ≤ c.length →
        (t % 2 = 0 → ∃ x : Fin n, c.getVert t = Sum.inl x) ∧
        (t % 2 = 1 → ∃ y : Fin n, c.getVert t = Sum.inr y) := by
      intro t ht
      induction t with
      | zero => exact ⟨fun _ ↦ ⟨x₀, SimpleGraph.Walk.getVert_zero c⟩, fun h ↦ by omega⟩
      | succ t ih =>
        have ih' := ih (by omega)
        have hadj := c.adj_getVert_succ (by omega : t < c.length)
        constructor
        · intro hev
          obtain ⟨y, hy⟩ := ih'.2 (by omega)
          rw [hy] at hadj
          cases hnext : c.getVert (t + 1) with
          | inl x => exact ⟨x, rfl⟩
          | inr _ => rw [hnext] at hadj; cases hadj
        · intro hodd
          obtain ⟨x, hx⟩ := ih'.1 (by omega)
          rw [hx] at hadj
          cases hnext : c.getVert (t + 1) with
          | inl _ => rw [hnext] at hadj; cases hadj
          | inr y => exact ⟨y, rfl⟩
    have heven : c.length % 2 = 0 := by
      by_contra hodd
      obtain ⟨y, hy⟩ := (hpar c.length le_rfl).2 (by omega)
      rw [SimpleGraph.Walk.getVert_length] at hy; cases hy
    let r := c.length / 2
    have hr2 : 2 ≤ r := by omega
    have h2r : 2 * r = c.length := by omega
    have hx_ex : ∀ i : Fin r, ∃ x : Fin n, c.getVert (2 * i.1) = Sum.inl x := fun i ↦
      (hpar (2 * i.1) (by omega)).1 (by omega)
    have hy_ex : ∀ i : Fin r, ∃ y : Fin n, c.getVert (2 * i.1 + 1) = Sum.inr y := fun i ↦
      (hpar (2 * i.1 + 1) (by omega)).2 (by omega)
    choose xs hxs using hx_ex
    choose ys hys using hy_ex
    have hxs_inj : Function.Injective xs := fun i j hij ↦ Fin.ext (by
      have h := hget_inj (2 * i.1) (2 * j.1) (by omega) (by omega) (by rw [hxs i, hxs j, hij])
      omega)
    have hys_inj : Function.Injective ys := fun i j hij ↦ Fin.ext (by
      have h := hget_inj (2 * i.1 + 1) (2 * j.1 + 1) (by omega) (by omega)
        (by rw [hys i, hys j, hij])
      omega)
    refine ⟨r, hr2, by omega, xs, ys, card_bipCycleEdges_of_inj hr2 hxs_inj hys_inj, ?_⟩
    intro p hp
    simp only [bipCycleEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hadj := c.adj_getVert_succ (show 2 * i.1 < c.length by omega)
      rw [hxs i, hys i] at hadj
      exact hadj
    · have hadj := c.adj_getVert_succ (show 2 * i.1 + 1 < c.length by omega)
      rw [hys i] at hadj
      by_cases hlt : i.1 + 1 < r
      · have hmod : (⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨i.1 + 1, hlt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hlt)
        rw [show 2 * i.1 + 1 + 1 = 2 * (i.1 + 1) by omega, hxs ⟨i.1 + 1, hlt⟩] at hadj
        rw [hmod]
        exact hadj
      · have hi_last : i.1 + 1 = r := by have := i.2; omega
        have hmod : (⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp only; rw [hi_last, Nat.mod_self])
        have hxs0 : xs ⟨0, by omega⟩ = x₀ := by
          have h0 := hxs ⟨0, by omega⟩
          rw [show 2 * (⟨0, by omega⟩ : Fin r).1 = 0 by rfl, SimpleGraph.Walk.getVert_zero] at h0
          exact Sum.inl.inj h0.symm
        rw [hmod, hxs0]
        rw [show 2 * i.1 + 1 + 1 = c.length by omega, SimpleGraph.Walk.getVert_length] at hadj
        exact hadj
  | inr y₀ =>
    have hpar : ∀ t : ℕ, t ≤ c.length →
        (t % 2 = 0 → ∃ y : Fin n, c.getVert t = Sum.inr y) ∧
        (t % 2 = 1 → ∃ x : Fin n, c.getVert t = Sum.inl x) := by
      intro t ht
      induction t with
      | zero => exact ⟨fun _ ↦ ⟨y₀, SimpleGraph.Walk.getVert_zero c⟩, fun h ↦ by omega⟩
      | succ t ih =>
        have ih' := ih (by omega)
        have hadj := c.adj_getVert_succ (by omega : t < c.length)
        constructor
        · intro hev
          obtain ⟨x, hx⟩ := ih'.2 (by omega)
          rw [hx] at hadj
          cases hnext : c.getVert (t + 1) with
          | inr y => exact ⟨y, rfl⟩
          | inl _ => rw [hnext] at hadj; cases hadj
        · intro hodd
          obtain ⟨y, hy⟩ := ih'.1 (by omega)
          rw [hy] at hadj
          cases hnext : c.getVert (t + 1) with
          | inr _ => rw [hnext] at hadj; cases hadj
          | inl x => exact ⟨x, rfl⟩
    have heven : c.length % 2 = 0 := by
      by_contra hodd
      obtain ⟨x, hx⟩ := (hpar c.length le_rfl).2 (by omega)
      rw [SimpleGraph.Walk.getVert_length] at hx; cases hx
    let r := c.length / 2
    have hr2 : 2 ≤ r := by omega
    have h2r : 2 * r = c.length := by omega
    have hy_ex : ∀ i : Fin r, ∃ y : Fin n, c.getVert (2 * i.1) = Sum.inr y := fun i ↦
      (hpar (2 * i.1) (by omega)).1 (by omega)
    have hx_ex : ∀ i : Fin r, ∃ x : Fin n, c.getVert (2 * i.1 + 1) = Sum.inl x := fun i ↦
      (hpar (2 * i.1 + 1) (by omega)).2 (by omega)
    choose ys₀ hys₀ using hy_ex
    choose xs₀ hxs₀ using hx_ex
    let rev (i : Fin r) : Fin r := ⟨r - 1 - i.1, by have := i.2; omega⟩
    let xs (i : Fin r) : Fin n := xs₀ (rev i)
    let ys (i : Fin r) : Fin n := ys₀ (rev i)
    have hrev_inj : Function.Injective rev := fun i j hij ↦ Fin.ext (by
      have hv := Fin.mk.inj hij; have := i.2; have := j.2; omega)
    have hxs_inj : Function.Injective xs := fun i j hij ↦ hrev_inj (Fin.ext (by
      dsimp only [xs] at hij
      have h := hget_inj (2 * (rev i).1 + 1) (2 * (rev j).1 + 1) (by omega) (by omega)
        (by rw [hxs₀ (rev i), hxs₀ (rev j), hij])
      omega))
    have hys_inj : Function.Injective ys := fun i j hij ↦ hrev_inj (Fin.ext (by
      dsimp only [ys] at hij
      have h := hget_inj (2 * (rev i).1) (2 * (rev j).1) (by omega) (by omega)
        (by rw [hys₀ (rev i), hys₀ (rev j), hij])
      omega))
    refine ⟨r, hr2, by omega, xs, ys, card_bipCycleEdges_of_inj hr2 hxs_inj hys_inj, ?_⟩
    intro p hp
    simp only [bipCycleEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hadj := c.adj_getVert_succ (show 2 * (rev i).1 < c.length by omega)
      rw [hys₀ (rev i), hxs₀ (rev i)] at hadj
      exact hadj
    · by_cases hlt : i.1 + 1 < r
      · have hmod : rev ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ =
            ⟨(rev i).1 - 1, by dsimp [rev]; have := i.2; omega⟩ := by
          apply Fin.ext; dsimp [rev]; rw [Nat.mod_eq_of_lt hlt]; have := i.2; omega
        have hpos_rev : 1 ≤ (rev i).1 := by dsimp [rev]; omega
        have hadj := c.adj_getVert_succ (show 2 * ((rev i).1 - 1) + 1 < c.length by omega)
        rw [hxs₀ ⟨(rev i).1 - 1, by omega⟩,
          show 2 * ((rev i).1 - 1) + 1 + 1 = 2 * (rev i).1 by omega, hys₀ (rev i)] at hadj
        dsimp only [xs, ys]; rw [hmod]; exact hadj
      · have hi_last : i.1 + 1 = r := by have := i.2; omega
        have hmod : rev ⟨(i.1 + 1) % r, Nat.mod_lt _ (by omega)⟩ = ⟨r - 1, by omega⟩ := by
          apply Fin.ext; dsimp [rev]; rw [hi_last, Nat.mod_self]; omega
        have hrev_i : rev i = ⟨0, by omega⟩ := by apply Fin.ext; dsimp [rev]; omega
        have hys0 : ys₀ ⟨0, by omega⟩ = y₀ := by
          have h0 := hys₀ ⟨0, by omega⟩
          rw [show 2 * (⟨0, by omega⟩ : Fin r).1 = 0 by rfl, SimpleGraph.Walk.getVert_zero] at h0
          exact Sum.inr.inj h0.symm
        have hadj := c.adj_getVert_succ (show 2 * (r - 1) + 1 < c.length by omega)
        rw [hxs₀ ⟨r - 1, by omega⟩,
          show 2 * (r - 1) + 1 + 1 = c.length by omega, SimpleGraph.Walk.getVert_length] at hadj
        dsimp only [xs, ys]; rw [hmod, hrev_i, hys0]; exact hadj

private lemma exists_high_girth_dense_bipartite (k g : ℕ) (hk : 2 ≤ k) (hg : 3 ≤ g) :
    let n : ℕ := g * (4 * k) ^ g
    ∃ E : Finset (Fin n × Fin n), k * n ≤ E.card ∧
      ∀ (u : Fin n ⊕ Fin n)
        (c : (ColoredBipartiteGraph.mk (E : Set (Fin n × Fin n))).toSimpleGraph.Walk u u),
        c.IsCycle → g ≤ c.length := by
  classical
  intro n
  let m : ℕ := 2 * k * n
  have h4k_pow : 4 * k ≤ (4 * k) ^ g := by
    calc 4 * k = (4 * k) ^ 1 := (pow_one _).symm
      _ ≤ (4 * k) ^ g := Nat.pow_le_pow_right (by omega) (by omega)
  have hn_ge_4k : 4 * k ≤ n := by
    calc 4 * k ≤ 1 * (4 * k) ^ g := by rw [one_mul]; exact h4k_pow
      _ ≤ g * (4 * k) ^ g := Nat.mul_le_mul_right _ (by omega)
  have hn_pos : 1 ≤ n := by omega
  have hm_le_n2 : m ≤ n * n := by
    dsimp only [m]; calc 2 * k * n ≤ 4 * k * n := Nat.mul_le_mul_right n (by omega)
      _ ≤ n * n := Nat.mul_le_mul_right n hn_ge_4k
  let Ω : Finset (Finset (Fin n × Fin n)) :=
    (Finset.univ : Finset (Fin n × Fin n)).powersetCard m
  have hΩ_card : Ω.card = (n * n).choose m := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hΩ_pos : 0 < Ω.card := by
    rw [hΩ_card]; exact Nat.choose_pos hm_le_n2
  let R : Finset ℕ := Finset.Ico 2 ((g + 1) / 2)
  let Cyc (r : ℕ) : Finset ((Fin r → Fin n) × (Fin r → Fin n)) :=
    if hr : 0 < r then
      Finset.univ.filter fun p ↦ (bipCycleEdges hr p.1 p.2).card = 2 * r
    else ∅
  let bad (E : Finset (Fin n × Fin n)) : ℕ :=
    ∑ r ∈ R, if hr : 0 < r then
      ((Cyc r).filter fun p ↦ bipCycleEdges hr p.1 p.2 ⊆ E).card else 0
  have hper_r : ∀ r ∈ R,
      (∑ E ∈ Ω, if hr : 0 < r then
        ((Cyc r).filter fun p ↦ bipCycleEdges hr p.1 p.2 ⊆ E).card else 0) ≤
        Ω.card * (4 * k) ^ (2 * r) := by
    intro r hrR
    have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hrR).1
    have hr_lt : 2 * r < g := by have := (Finset.mem_Ico.mp hrR).2; omega
    have hr0 : 0 < r := by omega
    simp only [hr0, ↓reduceDIte]
    have hswap : (∑ E ∈ Ω, ((Cyc r).filter fun p ↦ bipCycleEdges hr0 p.1 p.2 ⊆ E).card) =
        ∑ p ∈ Cyc r, (Ω.filter fun E ↦ bipCycleEdges hr0 p.1 p.2 ⊆ E).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hfib : ∀ p ∈ Cyc r,
        (Ω.filter fun E ↦ bipCycleEdges hr0 p.1 p.2 ⊆ E).card =
          (n * n - 2 * r).choose (m - 2 * r) := by
      intro p hp
      have hScard : (bipCycleEdges hr0 p.1 p.2).card = 2 * r := by
        dsimp only [Cyc] at hp; simp only [hr0,
          ↓reduceDIte] at hp; exact (Finset.mem_filter.mp hp).2
      let S := bipCycleEdges hr0 p.1 p.2
      have hbij : (Ω.filter fun E ↦ S ⊆ E).card =
          ((Finset.univ \ S : Finset (Fin n × Fin n)).powersetCard (m - 2 * r)).card :=
        Finset.card_bij (fun E _ ↦ E \ S)
          (fun E hE ↦ by
            have hEΩ := (Finset.mem_filter.mp hE).1
            have hSE := (Finset.mem_filter.mp hE).2
            rw [Finset.mem_powersetCard]
            refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ E) Subset.rfl, ?_⟩
            rw [Finset.card_sdiff_of_subset hSE, (Finset.mem_powersetCard.mp hEΩ).2, hScard])
          (fun E₁ hE₁ E₂ hE₂ heq ↦ by
            have h1 := (Finset.mem_filter.mp hE₁).2
            have h2 := (Finset.mem_filter.mp hE₂).2
            rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq])
          (fun T hT ↦ by
            obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
            have hdisj : Disjoint T S :=
              Finset.disjoint_of_subset_left hTsub Finset.sdiff_disjoint
            have h2rm : 2 * r ≤ m := by
              have : 2 * r ≤ n := by
                have hg_le : g ≤ n := by
                  calc g = g * 1 := (mul_one g).symm
                    _ ≤ g * (4 * k) ^ g := Nat.mul_le_mul_left g (Nat.one_le_pow _ _ (by omega))
                omega
              dsimp only [m]; nlinarith
            refine ⟨T ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, by
                rw [Finset.card_union_of_disjoint hdisj, hTcard, hScard]; omega⟩,
              Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩)
      rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hScard]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    have hCyc_card : (Cyc r).card ≤ n ^ (2 * r) := by
      dsimp only [Cyc]; simp only [hr0, ↓reduceDIte]
      refine (Finset.card_le_univ _).trans_eq ?_
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← Nat.pow_add,
        show r + r = 2 * r by omega]
    have h2r_le_m : 2 * r ≤ m := by
      have hg_le : g ≤ n := by
        calc g = g * 1 := (mul_one g).symm
          _ ≤ g * (4 * k) ^ g := Nat.mul_le_mul_left g (Nat.one_le_pow _ _ (by omega))
      dsimp only [m]; nlinarith
    have h2r_half : 4 * r ≤ n * n := by
      have hg_le : g ≤ n := by
        calc g = g * 1 := (mul_one g).symm
          _ ≤ g * (4 * k) ^ g := Nat.mul_le_mul_left g (Nat.one_le_pow _ _ (by omega))
      nlinarith
    have hid := choose_sub_mul_descFactorial (n * n) m (2 * r) h2r_le_m hm_le_n2
    have hden : (n * n) ^ (2 * r) ≤ 2 ^ (2 * r) * (n * n).descFactorial (2 * r) := by
      calc (n * n) ^ (2 * r)
          ≤ (2 * (n * n - 2 * r)) ^ (2 * r) := Nat.pow_le_pow_left (by omega) _
        _ = 2 ^ (2 * r) * (n * n - 2 * r) ^ (2 * r) := Nat.mul_pow _ _ _
        _ ≤ 2 ^ (2 * r) * (n * n).descFactorial (2 * r) :=
            Nat.mul_le_mul_left _ (sub_pow_le_descFactorial (n * n) (2 * r))
    have hmul : (Cyc r).card * (n * n - 2 * r).choose (m - 2 * r) * (n * n) ^ (2 * r) ≤
        Ω.card * (4 * k) ^ (2 * r) * (n * n) ^ (2 * r) := by
      calc (Cyc r).card * (n * n - 2 * r).choose (m - 2 * r) * (n * n) ^ (2 * r)
          ≤ n ^ (2 * r) * ((n * n - 2 * r).choose (m - 2 * r) *
              (2 ^ (2 * r) * (n * n).descFactorial (2 * r))) := by
            rw [mul_assoc]
            exact Nat.mul_le_mul hCyc_card (Nat.mul_le_mul_left _ hden)
        _ = n ^ (2 * r) * 2 ^ (2 * r) *
              ((n * n - 2 * r).choose (m - 2 * r) * (n * n).descFactorial (2 * r)) := by ring
        _ = n ^ (2 * r) * 2 ^ (2 * r) * (Ω.card * m.descFactorial (2 * r)) := by
            rw [hid, hΩ_card]
        _ ≤ n ^ (2 * r) * 2 ^ (2 * r) * (Ω.card * m ^ (2 * r)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow m (2 * r)))
        _ = Ω.card * (4 * k) ^ (2 * r) * (n * n) ^ (2 * r) := by
            dsimp only [m]
            simp only [Nat.mul_pow, show 4 = 2 * 2 by rfl]
            ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (Nat.mul_pos hn_pos hn_pos))
  have hsum_bad : ∑ E ∈ Ω, bad E < Ω.card * (k * n) := by
    have hswap : ∑ E ∈ Ω, bad E =
        ∑ r ∈ R, ∑ E ∈ Ω, if hr : 0 < r then
          ((Cyc r).filter fun p ↦ bipCycleEdges hr p.1 p.2 ⊆ E).card else 0 := Finset.sum_comm
    rw [hswap]
    have hle1 : (∑ r ∈ R, ∑ E ∈ Ω, if hr : 0 < r then
          ((Cyc r).filter fun p ↦ bipCycleEdges hr p.1 p.2 ⊆ E).card else 0) ≤
        ∑ r ∈ R, Ω.card * (4 * k) ^ g := by
      refine Finset.sum_le_sum fun r hrR ↦ (hper_r r hrR).trans ?_
      have hlt : 2 * r < g := by have := (Finset.mem_Ico.mp hrR).2; omega
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have hRcard : R.card ≤ g := by dsimp only [R]; rw [Nat.card_Ico]; omega
    calc (∑ r ∈ R, ∑ E ∈ Ω, if hr : 0 < r then
            ((Cyc r).filter fun p ↦ bipCycleEdges hr p.1 p.2 ⊆ E).card else 0)
        ≤ R.card * (Ω.card * (4 * k) ^ g) := by
          simpa [Finset.sum_const, smul_eq_mul] using hle1
      _ ≤ g * (Ω.card * (4 * k) ^ g) := Nat.mul_le_mul_right _ hRcard
      _ = Ω.card * n := by dsimp only [n]; ring
      _ < Ω.card * (k * n) := Nat.mul_lt_mul_of_pos_left
          (by calc n = 1 * n := (one_mul n).symm
                _ < k * n := Nat.mul_lt_mul_of_pos_right (by omega) hn_pos) hΩ_pos
  have hex_good : ∃ E₀ ∈ Ω, bad E₀ < k * n := by
    by_contra hnot
    push Not at hnot
    have hge : Ω.card * (k * n) ≤ ∑ E ∈ Ω, bad E := by
      calc Ω.card * (k * n) = ∑ _E ∈ Ω, k * n := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ E ∈ Ω, bad E := Finset.sum_le_sum hnot
    omega
  obtain ⟨E₀, hE₀Ω, hbad₀⟩ := hex_good
  have hE₀_card : E₀.card = 2 * k * n := (Finset.mem_powersetCard.mp hE₀Ω).2
  -- Inductively delete one edge from each short cycle
  have hdel : ∀ (b : ℕ) (E : Finset (Fin n × Fin n)), bad E ≤ b →
      ∃ E' : Finset (Fin n × Fin n), E.card - b ≤ E'.card ∧ bad E' = 0 := by
    intro b
    induction b with
    | zero => intro E hE; exact ⟨E, by omega, by omega⟩
    | succ b ih =>
      intro E hE
      by_cases h0 : bad E = 0
      · exact ⟨E, by omega, h0⟩
      · have hex_r : ∃ r ∈ R, 0 < (if hr : 0 < r then
            ((Cyc r).filter fun p ↦ bipCycleEdges hr p.1 p.2 ⊆ E).card else 0) := by
          by_contra hn; push Not at hn
          have : bad E = 0 := Finset.sum_eq_zero fun r hr ↦ Nat.eq_zero_of_le_zero (hn r hr)
          exact h0 this
        obtain ⟨r₀, hr₀R, hpos₀⟩ := hex_r
        have hr₀0 : 0 < r₀ := by have := (Finset.mem_Ico.mp hr₀R).1; omega
        simp only [hr₀0, ↓reduceDIte] at hpos₀
        obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hpos₀
        have hp₀_cyc : p₀ ∈ Cyc r₀ := (Finset.mem_filter.mp hp₀).1
        have hp₀_sub : bipCycleEdges hr₀0 p₀.1 p₀.2 ⊆ E := (Finset.mem_filter.mp hp₀).2
        have hScard : (bipCycleEdges hr₀0 p₀.1 p₀.2).card = 2 * r₀ := by
          dsimp only [Cyc] at hp₀_cyc; simp only [hr₀0, ↓reduceDIte] at hp₀_cyc
          exact (Finset.mem_filter.mp hp₀_cyc).2
        obtain ⟨e, heS⟩ := Finset.card_pos.mp (by omega : 0 < (bipCycleEdges hr₀0 p₀.1 p₀.2).card)
        have heE : e ∈ E := hp₀_sub heS
        have hbad_lt : bad (E.erase e) < bad E := by
          refine Finset.sum_lt_sum (fun r hr ↦ ?_) ⟨r₀, hr₀R, ?_⟩
          · by_cases hr0 : 0 < r
            · simp only [hr0, ↓reduceDIte]
              refine Finset.card_le_card fun p hp ↦ ?_
              have hpm := Finset.mem_filter.mp hp
              exact Finset.mem_filter.mpr ⟨hpm.1, hpm.2.trans (Finset.erase_subset e E)⟩
            · simp [hr0]
          · simp only [hr₀0, ↓reduceDIte]
            refine Finset.card_lt_card ?_
            rw [Finset.ssubset_iff_of_subset (fun p hp ↦ by
              have hpm := Finset.mem_filter.mp hp
              exact Finset.mem_filter.mpr ⟨hpm.1, hpm.2.trans (Finset.erase_subset e E)⟩)]
            refine ⟨p₀, hp₀, fun hmem ↦ ?_⟩
            exact (Finset.mem_erase.mp ((Finset.mem_filter.mp hmem).2 heS)).1 rfl
        obtain ⟨E', hcard', hzero'⟩ := ih (E.erase e) (by omega)
        have her_card : (E.erase e).card = E.card - 1 := Finset.card_erase_of_mem heE
        exact ⟨E', by omega, hzero'⟩
  obtain ⟨E', hcard', hzero'⟩ := hdel (bad E₀) E₀ le_rfl
  have h2kn : 2 * k * n = k * n + k * n := by ring
  refine ⟨E', by omega, fun u c hc ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hr2, h2r_lt, xs, ys, hcard_cyc, hsub_cyc⟩ :=
    exists_bipCycleEdges_subset_of_isCycle E' hc hlt
  have hrR : r ∈ R := Finset.mem_Ico.mpr ⟨hr2, by omega⟩
  have hterm_zero : (if hr : 0 < r then
      ((Cyc r).filter fun p ↦ bipCycleEdges hr p.1 p.2 ⊆ E').card else 0) = 0 :=
    (Finset.sum_eq_zero_iff.mp hzero') r hrR
  have hr0 : 0 < r := by omega
  simp only [hr0, ↓reduceDIte] at hterm_zero
  have hmem : (xs, ys) ∈ (Cyc r).filter fun p ↦ bipCycleEdges hr0 p.1 p.2 ⊆ E' := by
    refine Finset.mem_filter.mpr ⟨?_, hsub_cyc⟩
    dsimp only [Cyc]; simp only [hr0, ↓reduceDIte]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_cyc⟩
  have hpos := Finset.card_pos.mpr ⟨(xs, ys), hmem⟩
  omega

theorem isAcyclic_of_hasAtMostFactorialSpeed_hFree {a b : ℕ}
    (H : ColoredBipartiteGraph (Fin a) (Fin b))
    (hfac : (hFreeBipartiteFamily H).HasAtMostFactorialSpeed) :
    H.toSimpleGraph.IsAcyclic := by
  classical
  by_contra hnot
  unfold _root_.SimpleGraph.IsAcyclic at hnot
  push Not at hnot
  obtain ⟨v₀, c, hc⟩ := hnot
  have hclen : c.length ≤ a + b := by
    have hnodup : c.support.tail.Nodup := hc.support_nodup
    have hlen : c.support.tail.length = c.length := by
      simp [SimpleGraph.Walk.length_support]
    rw [← hlen]
    calc c.support.tail.length
        ≤ Fintype.card (Fin a ⊕ Fin b) := hnodup.length_le_card
      _ = a + b := by simp
  obtain ⟨C, hC⟩ := hfac
  let g : ℕ := max (a + b + 1) 3
  let t : ℕ := 4 * C * g + 20
  let k : ℕ := 2 ^ t
  let n : ℕ := g * (4 * k) ^ g
  have hg3 : 3 ≤ g := le_max_right _ _
  have hab_lt_g : a + b < g := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hk_ge : 2 ≤ k := by
    change 2 ^ 1 ≤ 2 ^ t
    exact Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega)
  obtain ⟨E, hEcard, hEgirth⟩ := exists_high_girth_dense_bipartite k g hk_ge hg3
  -- Every spanning subgraph `S ⊆ E` is `H`-free since its girth is at least `g > a + b`
  have hsub_free : ∀ S : Finset (Fin n × Fin n), S ∈ E.powerset →
      (ColoredBipartiteGraph.mk (S : Set (Fin n × Fin n))) ∈
        (hFreeBipartiteFamily H).slice n n := by
    intro S hS hemb
    have hSE : S ⊆ E := Finset.mem_powerset.mp hS
    let G : ColoredBipartiteGraph (Fin n) (Fin n) := ⟨(S : Set (Fin n × Fin n))⟩
    let B : ColoredBipartiteGraph (Fin n) (Fin n) := ⟨(E : Set (Fin n × Fin n))⟩
    have hG_to_B : ∀ u v : Fin n ⊕ Fin n, G.toSimpleGraph.Adj u v → B.toSimpleGraph.Adj u v := by
      rintro (i | j) (i' | j') h
      · cases h
      · exact hSE h
      · exact hSE h
      · cases h
    have hex_hom : ∃ f : H.toSimpleGraph →g B.toSimpleGraph, Function.Injective f := by
      rcases hemb with ⟨⟨emb⟩⟩ | ⟨⟨emb⟩⟩
      · refine ⟨{ toFun := emb.toSimpleGraphEmb
                  map_rel' := fun h ↦ hG_to_B _ _ (emb.toSimpleGraphEmb.map_adj_iff.mpr h) },
          emb.toSimpleGraphEmb.injective⟩
      · let sw : G.swap.toSimpleGraph ≃g G.toSimpleGraph :=
          { toEquiv := Equiv.sumComm (Fin n) (Fin n)
            map_rel_iff' := by rintro (y | x) (y' | x') <;> rfl }
        let gEmb : H.toSimpleGraph ↪g G.toSimpleGraph := emb.toSimpleGraphEmb.trans sw.toEmbedding
        refine ⟨{ toFun := gEmb
                  map_rel' := fun h ↦ hG_to_B _ _ (gEmb.map_adj_iff.mpr h) },
          gEmb.injective⟩
    obtain ⟨f, hf_inj⟩ := hex_hom
    have hcycB : (c.map f).IsCycle := hc.map hf_inj
    have hg_le : g ≤ (c.map f).length := hEgirth (f v₀) (c.map f) hcycB
    rw [SimpleGraph.Walk.length_map] at hg_le
    omega
  -- Count `2 ^ (k * n) ≤ (hFreeBipartiteFamily H).sliceCard n n`
  have hlower : 2 ^ (k * n) ≤ (hFreeBipartiteFamily H).sliceCard n n := by
    let toG : {S : Finset (Fin n × Fin n) // S ∈ E.powerset} →
        {G : ColoredBipartiteGraph (Fin n) (Fin n) // G ∈ (hFreeBipartiteFamily H).slice n n} :=
      fun ⟨S, hS⟩ ↦ ⟨⟨(S : Set (Fin n × Fin n))⟩, hsub_free S hS⟩
    have htoG_inj : Function.Injective toG := by
      rintro ⟨S₁, _⟩ ⟨S₂, _⟩ heq
      have hEeq : (S₁ : Set (Fin n × Fin n)) = (S₂ : Set (Fin n × Fin n)) :=
        congrArg (fun x ↦ x.1.edges) heq
      exact Subtype.ext (Finset.coe_injective hEeq)
    have : Finite (ColoredBipartiteGraph (Fin n) (Fin n)) :=
      Finite.of_injective (fun G : ColoredBipartiteGraph (Fin n) (Fin n) ↦ G.edges)
        (fun G₁ G₂ h ↦ ColoredBipartiteGraph.ext h)
    have hle := Nat.card_le_card_of_injective toG htoG_inj
    have hdom : Nat.card {S : Finset (Fin n × Fin n) // S ∈ E.powerset} = 2 ^ E.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powerset]
    rw [hdom] at hle
    exact (Nat.pow_le_pow_right (by decide) hEcard).trans hle
  have hupper := hC n n
  -- Exponent comparison: `C * (2 * n) * Nat.log 2 (2 * n + 2) + C < k * n`
  have hn_pos : 1 ≤ n := by
    dsimp only [n]
    exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have hlog_le : Nat.log 2 (2 * n + 2) ≤ 2 + g * (t + 3) := by
    have hlt_pow : 2 * n + 2 < 2 ^ (3 + g * (t + 3)) := by
      have h1 : 2 * n + 2 ≤ 4 * n := by omega
      have h4k : 4 * k = 2 ^ (t + 2) := by
        have hk_eq : k = 2 ^ t := rfl
        have h4 : (4 : ℕ) = 2 ^ 2 := rfl
        rw [hk_eq, h4, ← Nat.pow_add, add_comm]
      have hn_lt : n < 2 ^ (g + g * (t + 2)) := by
        have hn_eq : n = g * (4 * k) ^ g := rfl
        rw [hn_eq, h4k, ← Nat.pow_mul, mul_comm (t + 2) g, Nat.pow_add]
        exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.pow_pos (by decide))
      have h4n_lt : 4 * n < 2 ^ (3 + g * (t + 3)) := by
        have h4 : (4 : ℕ) = 2 ^ 2 := rfl
        have hmul : 2 ^ 2 * n < 2 ^ 2 * 2 ^ (g + g * (t + 2)) :=
          Nat.mul_lt_mul_of_pos_left hn_lt (by decide)
        have hexp : 2 + (g + g * (t + 2)) = 2 + g * (t + 3) := by ring
        have hpow_eq : 2 ^ 2 * 2 ^ (g + g * (t + 2)) = 2 ^ (2 + g * (t + 3)) := by
          rw [← Nat.pow_add, hexp]
        rw [hpow_eq, ← h4] at hmul
        exact hmul.trans (Nat.pow_lt_pow_right (by decide) (by omega))
      exact lt_of_le_of_lt h1 h4n_lt
    have hlog_lt := Nat.log_lt_of_lt_pow (by omega : 2 * n + 2 ≠ 0) hlt_pow
    omega
  have hexp_lt : C * (n + n) * Nat.log 2 (n + n + 2) + C < k * n := by
    have hcoeff_lt : 2 * C * (2 + g * (t + 3)) + C < k := by
      have ht_sq : t * t < k := sq_lt_two_pow t (by dsimp [t]; omega)
      have hlin : 2 * C * (2 + g * (t + 3)) + C < t * t := by
        have h4Cg : 4 * C * g + 20 = t := rfl
        have hC_le : 5 * C ≤ 2 * C * g := by nlinarith
        nlinarith
      exact hlin.trans ht_sq
    calc C * (n + n) * Nat.log 2 (n + n + 2) + C
        ≤ C * (2 * n) * (2 + g * (t + 3)) + C * n := by
          have h1 : C * (n + n) * Nat.log 2 (n + n + 2) ≤ C * (2 * n) * (2 + g * (t + 3)) := by
            rw [show n + n = 2 * n by omega]
            exact Nat.mul_le_mul_left _ hlog_le
          have h2 : C ≤ C * n := Nat.le_mul_of_pos_right C hn_pos
          omega
      _ = (2 * C * (2 + g * (t + 3)) + C) * n := by ring
      _ < k * n := Nat.mul_lt_mul_of_pos_right hcoeff_lt hn_pos
  have hpow_lt : 2 ^ (C * (n + n) * Nat.log 2 (n + n + 2) + C) < 2 ^ (k * n) :=
    Nat.pow_lt_pow_right (by decide) hexp_lt
  omega


end PaperLib.SimpleGraph
