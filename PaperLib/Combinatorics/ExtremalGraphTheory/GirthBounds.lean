module

public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Extremal Girth Bounds for Sparse Graphs with Excess Edges

This module proves Bollobás's sharp upper bounds on the girth of finite simple graphs with
$|E(G)| \ge |V(G)| + 1$ and $|E(G)| \ge |V(G)| + 2$ via the binary cycle space over $\mathbb{F}_2$:

* Every finite simple graph $G$ on $n$ vertices with $|E(G)| \ge n + 1$ contains a cycle of length
  at most $\lfloor 2(n + 1)/3 \rfloor$ (so `¬ G.IsAcyclic` and `G.girth ≤ 2 * (n + 1) / 3`).
* Every finite simple graph $G$ on $n$ vertices with $|E(G)| \ge n + 2$ contains a cycle of length
  at most $\lfloor (n + 2)/2 \rfloor$ (so `¬ G.IsAcyclic` and `G.girth ≤ (n + 2) / 2`).

Sharpness of both bounds for all $n \ge 4$ (via subdivided theta graphs and subdivided $K_4$)
is established in `PaperLib.Combinatorics.ExtremalGraphTheory.GirthSharpness`.

## Main declarations

* `SimpleGraph.IsAcyclic.card_edgeFinset_add_one_le`:
  every nonempty finite acyclic simple graph satisfies `|E(G)| + 1 ≤ |V(G)|`.
* `SimpleGraph.Walk.IsCycle.even_card_incident_edges`:
  every vertex is incident to an even number of edges of a cycle.
* `SimpleGraph.girth_le_of_card_edgeFinset_eq_add_one`,
  `SimpleGraph.girth_le_of_card_edgeFinset_ge_add_one`:
  `¬ G.IsAcyclic ∧ G.girth ≤ 2 * (n + 1) / 3` whenever `|E(G)| ≥ n + 1`.
* `SimpleGraph.girth_le_of_card_edgeFinset_eq_add_two`,
  `SimpleGraph.girth_le_of_card_edgeFinset_ge_add_two`:
  `¬ G.IsAcyclic ∧ G.girth ≤ (n + 2) / 2` whenever `|E(G)| ≥ n + 2`.

## References

* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer, 1998.
-/

public section

open Finset

namespace SimpleGraph

section AcyclicAndCycleSpace

private lemma not_isAcyclic_of_minDegree_ge_two {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    ¬ G.IsAcyclic := by
  classical
  intro hAcyc
  let v0 : V := Classical.arbitrary V
  let S : Set V := {v : V | G.Reachable v0 v}
  have hv0 : v0 ∈ S := Reachable.refl v0
  have : Nonempty S := ⟨⟨v0, hv0⟩⟩
  let H := G.induce S
  have hConn : H.Connected := by
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
    obtain ⟨p⟩ := ha.symm.trans hb
    exact ⟨p.induce S fun x hx ↦ ha.trans (p.takeUntil x hx).reachable⟩
  have hTree : H.IsTree := ⟨hConn, hAcyc.induce S⟩
  have hCard : H.edgeFinset.card + 1 = Fintype.card S := hTree.card_edgeFinset
  have hDegH : ∀ x : S, 2 ≤ H.degree x := by
    intro ⟨x, hx⟩
    have hEq : H.degree ⟨x, hx⟩ = G.degree x := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine card_bij (fun (y : S) _ ↦ y.1) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ?_)
      · exact (mem_neighborFinset G x y.1).mpr ((mem_neighborFinset H ⟨x, hx⟩ y).mp hy)
      · have hadj := (mem_neighborFinset G x y).mp hy
        exact ⟨⟨y, hx.trans hadj.reachable⟩, (mem_neighborFinset H _ _).mpr hadj, rfl⟩
    rw [hEq]
    exact hdeg x
  have hSum := H.sum_degrees_eq_twice_card_edges
  have hLe : 2 * Fintype.card S ≤ ∑ x : S, H.degree x := by
    calc 2 * Fintype.card S = Fintype.card S * 2 := Nat.mul_comm _ _
      _ = ∑ _ : S, 2 := by rw [sum_const, card_univ, smul_eq_mul]
      _ ≤ ∑ x : S, H.degree x := sum_le_sum fun x _ ↦ hDegH x
  omega

namespace IsAcyclic

/-- Every nonempty finite acyclic simple graph satisfies `|E(G)| + 1 ≤ |V(G)|`. -/
theorem card_edgeFinset_add_one_le {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsAcyclic) :
    G.edgeFinset.card + 1 ≤ Fintype.card V := by
  have key : ∀ n : ℕ, ∀ (W : Type _) [Fintype W] [Nonempty W] (H : SimpleGraph W)
      [DecidableRel H.Adj], Fintype.card W = n → H.IsAcyclic → H.edgeFinset.card + 1 ≤ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ _ H _ hcard hH
      classical
      by_cases h1 : n ≤ 1
      · have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have hempty : H.edgeFinset = ∅ := by
          ext e
          simp only [mem_edgeFinset, notMem_empty, iff_false]
          induction e using Sym2.ind with
          | _ a b => exact fun h ↦ H.ne_of_adj h (Subsingleton.elim a b)
        rw [hempty, card_empty]
        have : 1 ≤ Fintype.card W := Fintype.card_pos
        omega
      · have hEx : ∃ v : W, H.degree v ≤ 1 := by
          by_contra! hAll
          exact not_isAcyclic_of_minDegree_ge_two H hAll hH
        obtain ⟨v, hv⟩ := hEx
        let S : Set W := {v}ᶜ
        have hcardS : Fintype.card S = n - 1 := by
          rw [Fintype.card_compl_set]
          simp only [hcard, Fintype.card_unique]
        have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
        have hInd : (H.induce S).edgeFinset.card + 1 ≤ n - 1 :=
          ih (n - 1) (by omega) S (H.induce S) hcardS (hH.induce S)
        have hEdge : (H.induce S).edgeFinset.card = H.edgeFinset.card - H.degree v := by
          convert (H.card_edgeFinset_induce_compl_singleton v).trans
            (H.card_edgeFinset_deleteIncidenceSet v)
        have hDegLe := H.degree_le_card_edgeFinset v
        rw [hEdge] at hInd
        omega
  exact key (Fintype.card V) V G rfl hG

end IsAcyclic

private lemma walk_even_count_incident {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (v : V) :
    Even ((p.edges.filter fun e ↦ decide (v ∈ e)).length +
      (if v = a then 1 else 0) + (if v = b then 1 else 0)) := by
  induction p with
  | nil =>
    simp only [Walk.edges_nil, List.filter_nil, List.length_nil, zero_add]
    split_ifs <;> decide
  | @cons a c b h q ih =>
    have hne : a ≠ c := G.ne_of_adj h
    simp only [Walk.edges_cons, List.filter_cons]
    obtain ⟨k, hk⟩ := ih
    by_cases hva : v = a
    · subst hva
      have hmem : decide (v ∈ s(v, c)) = true := by simp
      simp only [hne, ↓reduceIte, hmem, List.length_cons] at hk ⊢
      exact ⟨k + 1, by omega⟩
    · by_cases hvc : v = c
      · subst hvc
        have hmem : decide (v ∈ s(a, v)) = true := by simp
        simp only [hva, ↓reduceIte, hmem, List.length_cons] at hk ⊢
        exact ⟨k, by omega⟩
      · have hnotmem : decide (v ∈ s(a, c)) = false := by simp [hva, hvc]
        simp only [hva, hvc, ↓reduceIte, hnotmem, Bool.false_eq_true] at hk ⊢
        exact ⟨k, by omega⟩

namespace Walk

namespace IsCycle

/-- Every vertex is incident to an even number of edges in the edge finset of a cycle. -/
theorem even_card_incident_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} {w : G.Walk u u} (hw : w.IsCycle) (v : V) :
    Even (w.edges.toFinset.filter fun e ↦ v ∈ e).card := by
  have hfilter : (w.edges.toFinset.filter fun e ↦ v ∈ e).card =
      (w.edges.filter fun e ↦ decide (v ∈ e)).length := by
    rw [← List.toFinset_card_of_nodup (hw.edges_nodup.filter _)]
    congr 1
    ext e
    simp only [mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  rw [hfilter]
  obtain ⟨k, hk⟩ := walk_even_count_incident w v
  by_cases hvu : v = u
  · subst hvu
    simp only [↓reduceIte] at hk
    exact ⟨k - 1, by omega⟩
  · simp only [hvu, ↓reduceIte] at hk
    exact ⟨k, by omega⟩

end IsCycle

end Walk

private lemma girth_le_card_of_even_degree_finset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset (Sym2 V)) (hsub : C ⊆ G.edgeFinset)
    (hne : C.Nonempty) (heven : ∀ v : V, Even (C.filter fun e ↦ v ∈ e).card) :
    ¬ G.IsAcyclic ∧ G.girth ≤ C.card := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun x y ↦ G.Adj x y ∧ s(x, y) ∈ C
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun x ⟨h1, _⟩ ↦ G.loopless.irrefl x h1⟩ }
  have hHG : H ≤ G := fun _ _ h ↦ h.1
  have hEdge : H.edgeFinset = C := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_edgeFinset, mem_edgeSet, H]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      have := hsub h
      rwa [mem_edgeFinset, mem_edgeSet] at this
  have hDegH : ∀ v : V, H.degree v = (C.filter fun e ↦ v ∈ e).card := by
    intro v
    rw [← H.card_incidenceFinset_eq_degree v]
    congr 1
    ext e
    rw [mem_incidenceFinset, mem_filter, incidenceSet, Set.mem_sep_iff, ← mem_edgeFinset, hEdge]
  let U : Set V := {v : V | 0 < H.degree v}
  have : Nonempty U := by
    obtain ⟨e, he⟩ := hne
    rw [← hEdge, mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      exact ⟨⟨x, card_pos.mpr ⟨y, (H.mem_neighborFinset x y).mpr he⟩⟩⟩
  let H' : SimpleGraph U := H.induce U
  have hMinDeg : ∀ u : U, 2 ≤ H'.degree u := by
    intro ⟨u, hu⟩
    have hEq : H'.degree ⟨u, hu⟩ = H.degree u := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine card_bij (fun (y : U) _ ↦ y.1) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun y hy ↦ ?_)
      · exact (mem_neighborFinset H u y.1).mpr ((mem_neighborFinset H' ⟨u, hu⟩ y).mp hy)
      · have hadj := (mem_neighborFinset H u y).mp hy
        have hyU : y ∈ U := card_pos.mpr ⟨u, (H.mem_neighborFinset y u).mpr hadj.symm⟩
        exact ⟨⟨y, hyU⟩, (mem_neighborFinset H' _ _).mpr hadj, rfl⟩
    rw [hEq]
    have hev : Even (H.degree u) := by rw [hDegH]; exact heven u
    obtain ⟨k, hk⟩ := hev
    have hpos : 0 < H.degree u := hu
    omega
  have hNotAcycU : ¬ H'.IsAcyclic := not_isAcyclic_of_minDegree_ge_two H' hMinDeg
  have hNotAcycH : ¬ H.IsAcyclic := fun h ↦ hNotAcycU (h.induce U)
  have hNotAcycG : ¬ G.IsAcyclic := fun h ↦ hNotAcycH (h.anti hHG)
  obtain ⟨u, w, hw, _⟩ := exists_girth_eq_length.mpr hNotAcycH
  have hwG : (w.mapLe hHG).IsCycle := hw.mapLe hHG
  have hGirthLe : G.girth ≤ w.length := by
    have := Walk.IsCycle.girth_le_length hwG
    simpa [Walk.mapLe] using this
  have hLenLe : w.length ≤ C.card := by
    rw [← hEdge]
    exact hw.isTrail.length_le_card_edgeFinset
  exact ⟨hNotAcycG, hGirthLe.trans hLenLe⟩

private def dot2 (a b : Fin 2 → Bool) : Bool := (a 0 && b 0) ^^ (a 1 && b 1)

private lemma dot2_props :
    let A : Finset (Fin 2 → Bool) := univ.filter fun a ↦ a ≠ fun _ ↦ false
    A.card = 3 ∧
    (∀ a ∈ A, ∃ i, a i = true) ∧
    (∀ y : Fin 2 → Bool, (A.filter fun a ↦ dot2 a y = true).card ≤ 2) := by
  decide

private def dot3 (a b : Fin 3 → Bool) : Bool :=
  (a 0 && b 0) ^^ (a 1 && b 1) ^^ (a 2 && b 2)

private lemma dot3_props (ξ : Fin 3 → Bool) (hξ : ξ ≠ fun _ ↦ false) :
    let A : Finset (Fin 3 → Bool) := univ.filter fun a ↦ dot3 a ξ = true
    A.card = 4 ∧
    (∀ a ∈ A, ∃ i, a i = true) ∧
    (∀ y : Fin 3 → Bool, y ≠ ξ → (A.filter fun a ↦ dot3 a y = true).card ≤ 2) := by
  revert ξ hξ
  decide

private lemma sum_card_filter_le {α β : Type*} (A : Finset α) (E : Finset β) (P : α → β → Prop)
    [DecidableRel P] (c : ℕ) (hc : ∀ e ∈ E, (A.filter fun a ↦ P a e).card ≤ c) :
    ∑ a ∈ A, (E.filter fun e ↦ P a e).card ≤ c * E.card := by
  calc ∑ a ∈ A, (E.filter fun e ↦ P a e).card
      = ∑ a ∈ A, ∑ e ∈ E, if P a e then 1 else 0 := by simp_rw [card_filter]
    _ = ∑ e ∈ E, ∑ a ∈ A, if P a e then 1 else 0 := sum_comm
    _ = ∑ e ∈ E, (A.filter fun a ↦ P a e).card := by simp_rw [card_filter]
    _ ≤ ∑ _ ∈ E, c := sum_le_sum hc
    _ = c * E.card := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma even_filter_xor {α : Type*} (E : Finset α) (P Q R : α → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hP : Even (E.filter fun x ↦ P x ∧ R x).card)
    (hQ : Even (E.filter fun x ↦ Q x ∧ R x).card) :
    Even (E.filter fun x ↦ (decide (P x) ^^ decide (Q x)) = true ∧ R x).card := by
  have hId : ∀ x : α,
      (if (decide (P x) ^^ decide (Q x)) = true ∧ R x then 1 else 0) +
      2 * (if P x ∧ Q x ∧ R x then 1 else 0) =
      (if P x ∧ R x then 1 else 0) + (if Q x ∧ R x then 1 else 0) := by
    intro x
    by_cases hp : P x <;> by_cases hq : Q x <;> by_cases hr : R x <;> simp [hp, hq, hr]
  have hSum :
      (E.filter fun x ↦ (decide (P x) ^^ decide (Q x)) = true ∧ R x).card +
      2 * (E.filter fun x ↦ P x ∧ Q x ∧ R x).card =
      (E.filter fun x ↦ P x ∧ R x).card + (E.filter fun x ↦ Q x ∧ R x).card := by
    simp only [card_filter, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ hId x
  obtain ⟨kp, hkp⟩ := hP
  obtain ⟨kq, hkq⟩ := hQ
  exact ⟨kp + kq - (E.filter fun x ↦ P x ∧ Q x ∧ R x).card, by omega⟩

private lemma even_filter_and_bool {V : Type*} [DecidableEq V] {E C : Finset (Sym2 V)}
    (hC_sub : C ⊆ E) (hC_even : ∀ v : V, Even (C.filter fun e ↦ v ∈ e).card) (b : Bool) (v : V) :
    Even (E.filter fun e ↦ (b && decide (e ∈ C)) = true ∧ v ∈ e).card := by
  cases b with
  | false => simp
  | true =>
    have hset : (E.filter fun e ↦ (true && decide (e ∈ C)) = true ∧ v ∈ e) =
        C.filter fun e ↦ v ∈ e := by
      ext e
      simp only [Bool.true_and, decide_eq_true_eq, mem_filter]
      exact ⟨fun ⟨_, heC, hv⟩ ↦ ⟨heC, hv⟩, fun ⟨heC, hv⟩ ↦ ⟨hC_sub heC, heC, hv⟩⟩
    rw [hset]
    exact hC_even v

private lemma mem_iff_mem_of_incident_eq_pair {V : Type*} [DecidableEq V] {E C : Finset (Sym2 V)}
    (hsub : C ⊆ E) {v : V} {e1 e2 : Sym2 V} (hne : e1 ≠ e2)
    (hinc : E.filter (fun e ↦ v ∈ e) = {e1, e2})
    (heven : Even (C.filter fun e ↦ v ∈ e).card) :
    e1 ∈ C ↔ e2 ∈ C := by
  have hfilter : C.filter (fun e ↦ v ∈ e) = ({e1, e2} : Finset (Sym2 V)).filter (· ∈ C) := by
    ext e
    have hmem : e ∈ E.filter (fun e ↦ v ∈ e) ↔ e ∈ ({e1, e2} : Finset (Sym2 V)) :=
      iff_of_eq (congrArg (e ∈ ·) hinc)
    have hCE : e ∈ C → e ∈ E := fun h ↦ hsub h
    simp only [mem_filter, mem_insert, mem_singleton] at hmem ⊢
    tauto
  rw [hfilter] at heven
  by_cases h1 : e1 ∈ C <;> by_cases h2 : e2 ∈ C
  · simp [h1, h2]
  · have hset : ({e1, e2} : Finset (Sym2 V)).filter (· ∈ C) = {e1} := by
      ext x; simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · rfl
        · exact absurd hx h2
      · rintro rfl; exact ⟨.inl rfl, h1⟩
    rw [hset, card_singleton] at heven
    obtain ⟨k, hk⟩ := heven; omega
  · have hset : ({e1, e2} : Finset (Sym2 V)).filter (· ∈ C) = {e2} := by
      ext x; simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · exact absurd hx h1
        · rfl
      · rintro rfl; exact ⟨.inr rfl, h2⟩
    rw [hset, card_singleton] at heven
    obtain ⟨k, hk⟩ := heven; omega
  · simp [h1, h2]

private def addEdgeGraph {V : Type*} (F : SimpleGraph V) (e : Sym2 V) (hnd : ¬ e.IsDiag) :
    SimpleGraph V where
  Adj x y := F.Adj x y ∨ s(x, y) = e
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ .inl h1.symm) (fun h2 ↦ .inr (Sym2.eq_swap.trans h2))⟩
  loopless := ⟨fun x h ↦ h.elim (F.loopless.irrefl x)
    (fun h2 ↦ hnd (h2 ▸ Sym2.mk_isDiag_iff.mpr rfl))⟩

private def subGraphOfFinset {W : Type*} (E0 : Finset (Sym2 W)) (hnd : ∀ e ∈ E0, ¬ e.IsDiag) :
    SimpleGraph W where
  Adj x y := s(x, y) ∈ E0
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun x h ↦ hnd s(x, x) h (Sym2.mk_isDiag_iff.mpr rfl)⟩

private lemma sum_inc_eq_two_mul_card {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (K : Finset (Sym2 V)) (hK : K ⊆ G.edgeFinset) :
    ∑ u : V, (K.filter fun e ↦ u ∈ e).card = 2 * K.card := by
  have h1 : ∑ u : V, (K.filter fun e ↦ u ∈ e).card =
      ∑ e ∈ K, (univ.filter fun u : V ↦ u ∈ e).card := by
    simp only [card_filter]
    exact sum_comm
  rw [h1]
  have h2 : ∀ e ∈ K, (univ.filter fun u : V ↦ u ∈ e).card = 2 := by
    intro e he
    have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hK he))
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := fun h ↦ hnd (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
      have hset : (univ.filter fun u : V ↦ u ∈ s(x, y)) = {x, y} := by
        ext u; simp [Sym2.mem_iff]
      rw [hset, card_pair hxy]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]

private lemma card_le_card_add_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    A.card ≤ B.card + (A \ B).card := by
  have hsub : A ⊆ B ∪ (A \ B) := fun x hx ↦ by
    by_cases h : x ∈ B <;> simp [h, hx]
  exact (card_le_card hsub).trans (card_union_le _ _)

private lemma fundamental_cycle_finset {V : Type*} [Fintype V] [DecidableEq V] {G F : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel F.Adj] (hFG : F ≤ G) (hF_acyc : F.IsAcyclic)
    (hF_max : ∀ ⦃H : SimpleGraph V⦄, H ≤ G ∧ H.IsAcyclic → F ≤ H → H ≤ F)
    {e : Sym2 V} (heG : e ∈ G.edgeFinset) (heF : e ∉ F.edgeFinset) :
    ∃ C : Finset (Sym2 V),
      C ⊆ F.edgeFinset ∪ {e} ∧ e ∈ C ∧ (∀ v : V, Even (C.filter fun x ↦ v ∈ x).card) := by
  classical
  have hnd_e : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp heG)
  let F' : SimpleGraph V := addEdgeGraph F e hnd_e
  have hle1 : F ≤ F' := fun _ _ h ↦ .inl h
  have hle2 : F' ≤ G := fun _ _ h ↦ h.elim (fun h1 ↦ hFG h1)
    (fun h2 ↦ (mem_edgeSet (G := G)).mp (h2 ▸ mem_edgeFinset.mp heG))
  have he_mem_F' : e ∈ F'.edgeSet := by
    induction e using Sym2.ind with
    | _ x y => exact .inr rfl
  have hne : F' ≠ F := fun heq ↦ heF (mem_edgeFinset.mpr (heq ▸ he_mem_F'))
  have hnot_acyc : ¬ F'.IsAcyclic :=
    fun h ↦ hne (le_antisymm (hF_max ⟨hle2, h⟩ hle1) hle1)
  obtain ⟨u, w, hw, _⟩ := exists_girth_eq_length.mpr hnot_acyc
  let C := w.edges.toFinset
  have hC_sub' : C ⊆ F'.edgeFinset := fun x hx ↦
    mem_edgeFinset.mpr (w.edges_subset_edgeSet (List.mem_toFinset.mp hx))
  have hC_ne : C.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h
    have hcard : C.card = w.length := by
      rw [List.toFinset_card_of_nodup hw.edges_nodup, w.length_edges]
    have h3 := hw.three_le_length
    rw [h, card_empty] at hcard
    omega
  have hC_even : ∀ v : V, Even (C.filter fun x ↦ v ∈ x).card := hw.even_card_incident_edges
  have hC_sub : C ⊆ F.edgeFinset ∪ {e} := by
    intro x hx
    have hx' : x ∈ F'.edgeSet := mem_edgeFinset.mp (hC_sub' hx)
    simp only [mem_union, mem_edgeFinset, mem_singleton]
    induction x using Sym2.ind with
    | _ a b => exact hx'
  have heC : e ∈ C := by
    by_contra hnot
    have hCF : C ⊆ F.edgeFinset := fun x hx ↦ by
      rcases mem_union.mp (hC_sub hx) with h1 | h2
      · exact h1
      · exact absurd (mem_singleton.mp h2 ▸ hx) hnot
    exact (girth_le_card_of_even_degree_finset F C hCF hC_ne hC_even).1 hF_acyc
  exact ⟨C, hC_sub, heC, hC_even⟩

private lemma girth_le_of_spanning_subgraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m B : ℕ} (hm : Fintype.card V + 1 ≤ m) (hge : m ≤ G.edgeFinset.card)
    (hbound : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.edgeFinset.card = m → H.girth ≤ B) :
    G.girth ≤ B := by
  classical
  obtain ⟨E0, hE0_sub, hE0_card⟩ := exists_subset_card_eq hge
  have hnd0 : ∀ e ∈ E0, ¬ e.IsDiag :=
    fun e he ↦ G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hE0_sub he))
  let H : SimpleGraph V := subGraphOfFinset E0 hnd0
  have hHG : H ≤ G := fun _ _ h ↦ (mem_edgeSet (G := G)).mp (mem_edgeFinset.mp (hE0_sub h))
  have hH_finset : H.edgeFinset = E0 := by
    ext e
    induction e using Sym2.ind with
    | _ x y => rw [mem_edgeFinset, mem_edgeSet]; rfl
  have hH_card : H.edgeFinset.card = m := hH_finset ▸ hE0_card
  have : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : H.edgeFinset.card = 0 := card_eq_zero.mpr (eq_empty_of_isEmpty _)
    omega
  have hnot_acyc : ¬ H.IsAcyclic := fun h ↦ by
    have := h.card_edgeFinset_add_one_le
    omega
  obtain ⟨u, w, hw, hwg⟩ := exists_girth_eq_length.mpr hnot_acyc
  have hg_le : G.girth ≤ H.girth := by
    have h1 := Walk.IsCycle.girth_le_length (hw.mapLe hHG)
    have h2 : (w.mapLe hHG).length = w.length := Walk.length_map _ w
    omega
  exact hg_le.trans (hbound H hH_card)

private lemma not_isAcyclic_of_card_lt_card_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : Fintype.card V < G.edgeFinset.card) :
    ¬ G.IsAcyclic := by
  have : Nonempty V := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have : G.edgeFinset.card = 0 := card_eq_zero.mpr (eq_empty_of_isEmpty _)
    omega
  intro hacyc
  have := hacyc.card_edgeFinset_add_one_le
  omega

end AcyclicAndCycleSpace

section GirthAddOne

/-- **Bollobás's girth bound for `|E(G)| = |V(G)| + 1`**: every finite simple graph on `n` vertices
with `n + 1` edges is non-acyclic and has girth at most `2 * (n + 1) / 3`. -/
theorem girth_le_of_card_edgeFinset_eq_add_one {n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = n) (hE : G.edgeFinset.card = n + 1) :
    ¬ G.IsAcyclic ∧ G.girth ≤ 2 * (n + 1) / 3 := by
  refine ⟨not_isAcyclic_of_card_lt_card_edgeFinset (by omega), ?_⟩
  classical
  have : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : G.edgeFinset.card = 0 := card_eq_zero.mpr (eq_empty_of_isEmpty _)
    omega
  obtain ⟨F, _, ⟨hFG, hF_acyc⟩, hF_max⟩ :=
    exists_maximal_isAcyclic_of_le_isAcyclic (bot_le : (⊥ : SimpleGraph V) ≤ G) isAcyclic_bot
  have hF_card : F.edgeFinset.card + 1 ≤ n := hV ▸ hF_acyc.card_edgeFinset_add_one_le
  have hsubFG : F.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hFG
  have hD_lt : 1 < (G.edgeFinset \ F.edgeFinset).card := by
    have := card_le_card_add_sdiff G.edgeFinset F.edgeFinset; omega
  obtain ⟨e0, he0D, e1, he1D, he01⟩ := one_lt_card.mp hD_lt
  simp only [mem_sdiff] at he0D he1D
  obtain ⟨C0, hC0_sub, he0_C0, hC0_even⟩ :=
    fundamental_cycle_finset hFG hF_acyc hF_max he0D.1 he0D.2
  obtain ⟨C1, hC1_sub, he1_C1, hC1_even⟩ :=
    fundamental_cycle_finset hFG hF_acyc hF_max he1D.1 he1D.2
  have hC0_G : C0 ⊆ G.edgeFinset := fun x hx ↦
    (mem_union.mp (hC0_sub hx)).elim (fun h1 ↦ hsubFG h1) (fun h2 ↦ mem_singleton.mp h2 ▸ he0D.1)
  have hC1_G : C1 ⊆ G.edgeFinset := fun x hx ↦
    (mem_union.mp (hC1_sub hx)).elim (fun h1 ↦ hsubFG h1) (fun h2 ↦ mem_singleton.mp h2 ▸ he1D.1)
  have he0_not_C1 : e0 ∉ C1 := fun h ↦
    (mem_union.mp (hC1_sub h)).elim he0D.2 (fun h2 ↦ he01 (mem_singleton.mp h2))
  have he1_not_C0 : e1 ∉ C0 := fun h ↦
    (mem_union.mp (hC0_sub h)).elim he1D.2 (fun h2 ↦ he01.symm (mem_singleton.mp h2))
  let ψ (e : Sym2 V) : Fin 2 → Bool := fun i ↦ if i = 0 then decide (e ∈ C0) else decide (e ∈ C1)
  have hH_even : ∀ (a : Fin 2 → Bool) (v : V),
      Even (G.edgeFinset.filter fun e ↦ dot2 a (ψ e) = true ∧ v ∈ e).card := by
    intro a v
    have hxor := even_filter_xor G.edgeFinset
      (fun e ↦ (a 0 && decide (e ∈ C0)) = true)
      (fun e ↦ (a 1 && decide (e ∈ C1)) = true)
      (fun e ↦ v ∈ e)
      (even_filter_and_bool hC0_G hC0_even (a 0) v)
      (even_filter_and_bool hC1_G hC1_even (a 1) v)
    convert hxor using 2
    ext e
    simp [dot2, ψ]
  set A : Finset (Fin 2 → Bool) := univ.filter fun a ↦ a ≠ fun _ ↦ false
  have hA_card : A.card = 3 := dot2_props.1
  have hA_ex : ∀ a ∈ A, ∃ i, a i = true := dot2_props.2.1
  have hA_le : ∀ y : Fin 2 → Bool, (A.filter fun a ↦ dot2 a y = true).card ≤ 2 := dot2_props.2.2
  have hH_ne : ∀ a ∈ A, (G.edgeFinset.filter fun e ↦ dot2 a (ψ e) = true).Nonempty := by
    intro a ha
    obtain ⟨i, hi⟩ := hA_ex a ha
    fin_cases i <;> dsimp at hi
    · exact ⟨e0, mem_filter.mpr ⟨he0D.1, by simp [dot2, ψ, hi, he0_C0, he0_not_C1]⟩⟩
    · exact ⟨e1, mem_filter.mpr ⟨he1D.1, by simp [dot2, ψ, hi, he1_not_C0, he1_C1]⟩⟩
  have hg_le : ∀ a ∈ A, G.girth ≤ (G.edgeFinset.filter fun e ↦ dot2 a (ψ e) = true).card := by
    intro a ha
    refine (girth_le_card_of_even_degree_finset G _ (filter_subset _ _) (hH_ne a ha) ?_).2
    intro v
    rw [filter_filter]
    exact hH_even a v
  have hsum1 : 3 * G.girth ≤ ∑ a ∈ A, (G.edgeFinset.filter fun e ↦ dot2 a (ψ e) = true).card := by
    calc 3 * G.girth = ∑ _a ∈ A, G.girth := by rw [sum_const, hA_card, smul_eq_mul]
      _ ≤ ∑ a ∈ A, (G.edgeFinset.filter fun e ↦ dot2 a (ψ e) = true).card := sum_le_sum hg_le
  have hsum2 : ∑ a ∈ A, (G.edgeFinset.filter fun e ↦ dot2 a (ψ e) = true).card ≤
      2 * G.edgeFinset.card :=
    sum_card_filter_le A G.edgeFinset (fun a e ↦ dot2 a (ψ e) = true) 2 fun e _ ↦ hA_le (ψ e)
  omega

/-- Every finite simple graph on `n` vertices with at least `n + 1` edges is non-acyclic and has
girth at most `2 * (n + 1) / 3`. -/
theorem girth_le_of_card_edgeFinset_ge_add_one {n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = n) (hE : n + 1 ≤ G.edgeFinset.card) :
    ¬ G.IsAcyclic ∧ G.girth ≤ 2 * (n + 1) / 3 :=
  ⟨not_isAcyclic_of_card_lt_card_edgeFinset (by omega),
    girth_le_of_spanning_subgraph (by omega) hE fun H _ hH ↦
      (girth_le_of_card_edgeFinset_eq_add_one hV hH).2⟩

end GirthAddOne

section GirthAddTwo

private lemma card_edgeFinset_le_induce_add_out {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (P : V → Prop) [DecidablePred P] :
    G.edgeFinset.card ≤ (G.induce (Set.ofPred P)).edgeFinset.card +
      (G.edgeFinset.filter fun e ↦ ∃ u : V, ¬ P u ∧ u ∈ e).card := by
  let f : ↑(Set.ofPred P) → V := Subtype.val
  let E_in : Finset (Sym2 V) := (G.induce (Set.ofPred P)).edgeFinset.image (Sym2.map f)
  let E_out : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ∃ u : V, ¬ P u ∧ u ∈ e
  have hcard_in : E_in.card = (G.induce (Set.ofPred P)).edgeFinset.card :=
    card_image_of_injective _ (Sym2.map.injective Subtype.coe_injective)
  rw [← hcard_in]
  have hsub : G.edgeFinset ⊆ E_in ∪ E_out := fun e he ↦ by
    rw [mem_union]
    induction e using Sym2.ind with
    | _ x y =>
      by_cases hx : P x
      · by_cases hy : P y
        · left
          exact mem_image.mpr ⟨s(⟨x, hx⟩, ⟨y, hy⟩),
            mem_edgeFinset.mpr ((mem_edgeSet (G := G)).mp (mem_edgeFinset.mp he)), rfl⟩
        · right
          exact mem_filter.mpr ⟨he, y, hy, Sym2.mem_mk_right x y⟩
      · right
        exact mem_filter.mpr ⟨he, x, hx, Sym2.mem_mk_left x y⟩
  exact (card_le_card hsub).trans (card_union_le _ _)

private def cycleSig {V : Type*} [DecidableEq V] (C0 C1 C2 : Finset (Sym2 V))
    (e : Sym2 V) : Fin 3 → Bool := fun i ↦
  match i.1 with
  | 0 => decide (e ∈ C0)
  | 1 => decide (e ∈ C1)
  | _ => decide (e ∈ C2)

private lemma deg2_sigClass_zero_or_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C0 C1 C2 : Finset (Sym2 V)}
    (hC0_G : C0 ⊆ G.edgeFinset) (hC1_G : C1 ⊆ G.edgeFinset) (hC2_G : C2 ⊆ G.edgeFinset)
    (hC0_even : ∀ v : V, Even (C0.filter fun e ↦ v ∈ e).card)
    (hC1_even : ∀ v : V, Even (C1.filter fun e ↦ v ∈ e).card)
    (hC2_even : ∀ v : V, Even (C2.filter fun e ↦ v ∈ e).card)
    (ξ : Fin 3 → Bool) {v : V} (hv2 : (G.edgeFinset.filter fun e ↦ v ∈ e).card = 2) :
    let K := G.edgeFinset.filter fun e ↦ cycleSig C0 C1 C2 e = ξ
    (K.filter fun e ↦ v ∈ e).card = 0 ∨ (K.filter fun e ↦ v ∈ e).card = 2 := by
  intro K
  obtain ⟨a, b, hab, heq_ab⟩ := card_eq_two.mp hv2
  have h0 := mem_iff_mem_of_incident_eq_pair hC0_G hab heq_ab (hC0_even v)
  have h1 := mem_iff_mem_of_incident_eq_pair hC1_G hab heq_ab (hC1_even v)
  have h2 := mem_iff_mem_of_incident_eq_pair hC2_G hab heq_ab (hC2_even v)
  have hψab : cycleSig C0 C1 C2 a = cycleSig C0 C1 C2 b := by
    ext j
    fin_cases j <;> simp [cycleSig, h0, h1, h2]
  have hfilt : (K.filter fun e ↦ v ∈ e) =
      ({a, b} : Finset (Sym2 V)).filter fun e ↦ cycleSig C0 C1 C2 e = ξ := by
    ext e
    simp only [K, mem_filter]
    constructor
    · rintro ⟨⟨heG, hψ⟩, hv⟩
      have hmem : e ∈ G.edgeFinset.filter fun x ↦ v ∈ x := mem_filter.mpr ⟨heG, hv⟩
      rw [heq_ab] at hmem
      exact ⟨hmem, hψ⟩
    · rintro ⟨hmem, hψ⟩
      rw [← heq_ab, mem_filter] at hmem
      exact ⟨⟨hmem.1, hψ⟩, hmem.2⟩
  rw [hfilt]
  by_cases hξa : cycleSig C0 C1 C2 a = ξ
  · have hξb : cycleSig C0 C1 C2 b = ξ := hψab.symm.trans hξa
    right
    have hpair : (({a, b} : Finset (Sym2 V)).filter fun e ↦ cycleSig C0 C1 C2 e = ξ) = {a, b} := by
      ext x
      simp only [mem_filter, mem_insert, mem_singleton, and_iff_left_iff_imp]
      rintro (rfl | rfl) <;> assumption
    rw [hpair, card_pair hab]
  · have hξb : cycleSig C0 C1 C2 b ≠ ξ := fun h ↦ hξa (hψab.trans h)
    left
    have hemp : (({a, b} : Finset (Sym2 V)).filter fun e ↦ cycleSig C0 C1 C2 e = ξ) = ∅ := by
      ext x
      simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨rfl | rfl, h⟩
      · exact hξa h
      · exact hξb h
    rw [hemp, card_empty]

private lemma exists_zero_branching_signature {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (hV : Fintype.card V = m) (hE : G.edgeFinset.card = m + 2)
    (hdeg1 : ∀ v : V, 2 ≤ (G.edgeFinset.filter fun e ↦ v ∈ e).card)
    {C0 C1 C2 : Finset (Sym2 V)}
    (hdeg2_K : ∀ (ξ : Fin 3 → Bool) (v : V),
      (G.edgeFinset.filter fun e ↦ v ∈ e).card = 2 →
      ((G.edgeFinset.filter fun e ↦ cycleSig C0 C1 C2 e = ξ).filter fun e ↦ v ∈ e).card = 0 ∨
      ((G.edgeFinset.filter fun e ↦ cycleSig C0 C1 C2 e = ξ).filter fun e ↦ v ∈ e).card = 2) :
    ∃ ξ : Fin 3 → Bool, ξ ≠ (fun _ ↦ false) ∧
      (∑ v : V, if 3 ≤ (G.edgeFinset.filter fun e ↦ v ∈ e).card then
        ((G.edgeFinset.filter fun e ↦ cycleSig C0 C1 C2 e = ξ).filter fun e ↦ v ∈ e).card
        else 0) = 0 := by
  let ψ := cycleSig C0 C1 C2
  let K (ξ : Fin 3 → Bool) : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ψ e = ξ
  let S (ξ : Fin 3 → Bool) : ℕ :=
    ∑ v : V, if 3 ≤ (G.edgeFinset.filter fun e ↦ v ∈ e).card then
      ((K ξ).filter fun e ↦ v ∈ e).card else 0
  have hS_even : ∀ ξ : Fin 3 → Bool, Even (S ξ) := by
    intro ξ
    have htot : ∑ v : V, ((K ξ).filter fun e ↦ v ∈ e).card = 2 * (K ξ).card :=
      sum_inc_eq_two_mul_card (K ξ) (filter_subset _ _)
    have hsplit : ∀ v : V, ((K ξ).filter fun e ↦ v ∈ e).card =
        (if 3 ≤ (G.edgeFinset.filter fun e ↦ v ∈ e).card then
          ((K ξ).filter fun e ↦ v ∈ e).card else 0) +
        (if (G.edgeFinset.filter fun e ↦ v ∈ e).card = 2 then
          ((K ξ).filter fun e ↦ v ∈ e).card else 0) := by
      intro v
      have hv := hdeg1 v
      by_cases h3 : 3 ≤ (G.edgeFinset.filter fun e ↦ v ∈ e).card
      · have hne2 : (G.edgeFinset.filter fun e ↦ v ∈ e).card ≠ 2 := by omega
        simp [h3, hne2]
      · have heq2 : (G.edgeFinset.filter fun e ↦ v ∈ e).card = 2 := by omega
        simp [heq2]
    have hsum_split : S ξ + ∑ v : V, (if (G.edgeFinset.filter fun e ↦ v ∈ e).card = 2 then
        ((K ξ).filter fun e ↦ v ∈ e).card else 0) = 2 * (K ξ).card := by
      rw [← htot, sum_congr rfl fun v _ ↦ hsplit v, sum_add_distrib]
    have hB_even : Even (∑ v : V, if (G.edgeFinset.filter fun e ↦ v ∈ e).card = 2 then
        ((K ξ).filter fun e ↦ v ∈ e).card else 0) := by
      have hstep : ∀ s : Finset V, Even (∑ v ∈ s,
          if (G.edgeFinset.filter fun e ↦ v ∈ e).card = 2 then
            ((K ξ).filter fun e ↦ v ∈ e).card else 0) := fun s ↦ by
        refine Finset.induction_on s ⟨0, rfl⟩ fun v s hvs ih_s ↦ ?_
        rw [sum_insert hvs]
        by_cases h2 : (G.edgeFinset.filter fun e ↦ v ∈ e).card = 2
        · simp only [h2, ↓reduceIte]
          rcases hdeg2_K ξ v h2 with kc | kc
          · rw [kc]; simpa using ih_s
          · rw [kc]; exact Even.add ⟨1, rfl⟩ ih_s
        · simp only [h2, ↓reduceIte]; simpa using ih_s
      exact hstep univ
    obtain ⟨b, hb⟩ := hB_even
    exact ⟨(K ξ).card - b, by omega⟩
  set N3 : Finset (Fin 3 → Bool) := univ.filter fun ξ ↦ ξ ≠ fun _ ↦ false
  have hN3_card : N3.card = 7 := by decide
  have hS_sum_le : ∑ ξ ∈ N3, S ξ ≤ 12 := by
    have hswap : ∑ ξ ∈ N3, S ξ = ∑ v : V,
        if 3 ≤ (G.edgeFinset.filter fun e ↦ v ∈ e).card then
          (∑ ξ ∈ N3, ((K ξ).filter fun e ↦ v ∈ e).card) else 0 := by
      simp only [S]
      rw [sum_comm]
      refine sum_congr rfl fun v _ ↦ ?_
      by_cases h3 : 3 ≤ (G.edgeFinset.filter fun e ↦ v ∈ e).card <;> simp [h3]
    have hpt_ξ : ∀ v : V, ∑ ξ ∈ N3, ((K ξ).filter fun e ↦ v ∈ e).card ≤
        (G.edgeFinset.filter fun e ↦ v ∈ e).card := by
      intro v
      have hc1 : ∀ ξ : Fin 3 → Bool, ((K ξ).filter fun e ↦ v ∈ e).card =
          ∑ e ∈ G.edgeFinset, if ψ e = ξ ∧ v ∈ e then 1 else 0 := fun ξ ↦ by
        have hff : ((K ξ).filter fun e ↦ v ∈ e) =
            G.edgeFinset.filter fun e ↦ ψ e = ξ ∧ v ∈ e := by
          ext e; simp [K, and_assoc]
        rw [hff, card_filter]
      simp_rw [hc1]
      rw [sum_comm, card_filter]
      refine sum_le_sum fun e _ ↦ ?_
      by_cases hve : v ∈ e
      · simp only [hve, and_true, ↓reduceIte]
        have hsub1 : (N3.filter fun ξ ↦ ψ e = ξ) ⊆ {ψ e} := fun ξ hξ ↦
          mem_singleton.mpr (mem_filter.mp hξ).2.symm
        rw [← card_filter]
        exact (card_le_card hsub1).trans (by simp)
      · simp [hve]
    have hstep1 : ∑ ξ ∈ N3, S ξ ≤ ∑ v : V,
        if 3 ≤ (G.edgeFinset.filter fun e ↦ v ∈ e).card then
          (G.edgeFinset.filter fun e ↦ v ∈ e).card else 0 := by
      rw [hswap]
      refine sum_le_sum fun v _ ↦ ?_
      by_cases h3 : 3 ≤ (G.edgeFinset.filter fun e ↦ v ∈ e).card
      · simp only [h3, ↓reduceIte]; exact hpt_ξ v
      · simp [h3]
    have hstep2 : ∑ v : V,
        (if 3 ≤ (G.edgeFinset.filter fun e ↦ v ∈ e).card then
          (G.edgeFinset.filter fun e ↦ v ∈ e).card else 0) ≤
        ∑ v : V, 3 * ((G.edgeFinset.filter fun e ↦ v ∈ e).card - 2) := by
      refine sum_le_sum fun v _ ↦ ?_
      have hv := hdeg1 v
      by_cases h3 : 3 ≤ (G.edgeFinset.filter fun e ↦ v ∈ e).card
      · simp only [h3, ↓reduceIte]; omega
      · simp [h3]
    have hhand : (∑ v : V, ((G.edgeFinset.filter fun e ↦ v ∈ e).card - 2)) + 2 * m =
        2 * (m + 2) := by
      have h2e : ∑ v : V, (G.edgeFinset.filter fun e ↦ v ∈ e).card = 2 * (m + 2) := by
        rw [sum_inc_eq_two_mul_card G.edgeFinset (Subset.refl _), hE]
      have hadd : ∑ v : V, (((G.edgeFinset.filter fun e ↦ v ∈ e).card - 2) + 2) =
          ∑ v : V, (G.edgeFinset.filter fun e ↦ v ∈ e).card :=
        sum_congr rfl fun v _ ↦ by have := hdeg1 v; omega
      rw [sum_add_distrib, sum_const, card_univ, hV, smul_eq_mul] at hadd
      omega
    rw [← mul_sum] at hstep2
    omega
  have hex_ξ : ∃ ξ ∈ N3, S ξ = 0 := by
    by_contra hall
    push Not at hall
    have hge2 : ∀ ξ ∈ N3, 2 ≤ S ξ := fun ξ hξ ↦ by
      have hne0 := hall ξ hξ
      obtain ⟨r, hr⟩ := hS_even ξ
      omega
    have h14 : 14 ≤ ∑ ξ ∈ N3, S ξ :=
      calc 14 = ∑ _ξ ∈ N3, 2 := by rw [sum_const, hN3_card, smul_eq_mul]
        _ ≤ ∑ ξ ∈ N3, S ξ := sum_le_sum hge2
    omega
  obtain ⟨ξ, hξN3, hS0⟩ := hex_ξ
  exact ⟨ξ, (mem_filter.mp hξN3).2, hS0⟩

private lemma induce_bound_of_nonempty_sigClass {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (hV : Fintype.card V = m) (hE : G.edgeFinset.card = m + 2)
    (hdeg1 : ∀ v : V, 2 ≤ (G.edgeFinset.filter fun e ↦ v ∈ e).card)
    {K : Finset (Sym2 V)} (hK_sub : K ⊆ G.edgeFinset) (hK_ne : K.Nonempty)
    (hdeg2_K : ∀ v : V, (G.edgeFinset.filter fun e ↦ v ∈ e).card = 2 →
      (K.filter fun e ↦ v ∈ e).card = 0 ∨ (K.filter fun e ↦ v ∈ e).card = 2)
    (hS0 : (∑ v : V, if 3 ≤ (G.edgeFinset.filter fun e ↦ v ∈ e).card then
      (K.filter fun e ↦ v ∈ e).card else 0) = 0) :
    let Q : V → Prop := fun u ↦ 0 < (K.filter fun e ↦ u ∈ e).card
    Fintype.card {v : V // ¬ Q v} < m ∧
      Fintype.card {v : V // ¬ Q v} + 2 ≤
        (G.induce (Set.ofPred fun v ↦ ¬ Q v)).edgeFinset.card := by
  intro Q
  have hQ_deg2 : ∀ u : V, Q u →
      (G.edgeFinset.filter fun e ↦ u ∈ e).card = 2 ∧ (K.filter fun e ↦ u ∈ e).card = 2 := by
    intro u huQ
    have hterm0 := (sum_eq_zero_iff.mp hS0) u (mem_univ u)
    have hnot3 : ¬ 3 ≤ (G.edgeFinset.filter fun e ↦ u ∈ e).card := fun h3 ↦ by
      simp only [h3, ↓reduceIte] at hterm0
      dsimp [Q] at huQ
      omega
    have hdeg_u2 : (G.edgeFinset.filter fun e ↦ u ∈ e).card = 2 := by
      have := hdeg1 u; omega
    have hK_u2 : (K.filter fun e ↦ u ∈ e).card = 2 := by
      rcases hdeg2_K u hdeg_u2 with h0 | h2
      · dsimp [Q] at huQ; omega
      · exact h2
    exact ⟨hdeg_u2, hK_u2⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨e_wit, he_wit⟩ := hK_ne
    obtain ⟨u_wit, hu_wit⟩ : ∃ u : V, u ∈ e_wit := by
      induction e_wit using Sym2.ind with
      | _ x y => exact ⟨x, Sym2.mem_mk_left x y⟩
    have hQu : Q u_wit := card_pos.mpr ⟨e_wit, mem_filter.mpr ⟨he_wit, hu_wit⟩⟩
    have hlt : (univ.filter fun v : V ↦ ¬ Q v).card < (univ : Finset V).card :=
      card_lt_card ⟨filter_subset _ _, fun hsub_all ↦
        (mem_filter.mp (hsub_all (mem_univ u_wit))).2 hQu⟩
    rw [Fintype.card_subtype, ← hV, ← card_univ]
    exact hlt
  · have hbound := card_edgeFinset_le_induce_add_out G (fun v ↦ ¬ Q v)
    have hout_sub_K : (G.edgeFinset.filter fun e ↦ ∃ u : V, ¬ (¬ Q u) ∧ u ∈ e) ⊆ K := by
      intro e he
      simp only [mem_filter] at he
      obtain ⟨heG, u, huQ, hue⟩ := he
      rw [not_not] at huQ
      obtain ⟨hdeg_u2, hK_u2⟩ := hQ_deg2 u huQ
      have hsub_u : (K.filter fun x ↦ u ∈ x) ⊆ G.edgeFinset.filter fun x ↦ u ∈ x :=
        filter_subset_filter _ hK_sub
      have heq_u := eq_of_subset_of_card_le hsub_u (by omega)
      have hmem_u : e ∈ K.filter fun x ↦ u ∈ x := heq_u ▸ mem_filter.mpr ⟨heG, hue⟩
      exact (mem_filter.mp hmem_u).1
    have hout_le_K := card_le_card hout_sub_K
    have hK_eq_Q : 2 * K.card = 2 * (univ.filter Q).card := by
      rw [← sum_inc_eq_two_mul_card K hK_sub]
      have hpt : ∀ u : V, (K.filter fun e ↦ u ∈ e).card = if Q u then 2 else 0 := by
        intro u
        by_cases hu : Q u
        · simp only [hu, ↓reduceIte]; exact (hQ_deg2 u hu).2
        · simp only [hu, ↓reduceIte]; dsimp [Q] at hu; omega
      rw [sum_congr rfl fun u _ ↦ hpt u]
      simp only [card_filter, mul_sum, mul_ite, mul_one, mul_zero]
    have hpart_V : (univ.filter fun v : V ↦ ¬ Q v).card + (univ.filter Q).card =
        Fintype.card V := by
      have := card_filter_add_card_filter_not (s := (univ : Finset V)) (p := Q)
      rw [card_univ] at this
      omega
    rw [Fintype.card_subtype]
    omega

private lemma girth_le_of_empty_sigClass {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (hE : G.edgeFinset.card = m + 2)
    {C0 C1 C2 : Finset (Sym2 V)}
    (hC0_G : C0 ⊆ G.edgeFinset) (hC1_G : C1 ⊆ G.edgeFinset) (hC2_G : C2 ⊆ G.edgeFinset)
    (hC0_even : ∀ v : V, Even (C0.filter fun e ↦ v ∈ e).card)
    (hC1_even : ∀ v : V, Even (C1.filter fun e ↦ v ∈ e).card)
    (hC2_even : ∀ v : V, Even (C2.filter fun e ↦ v ∈ e).card)
    {e0 e1 e2 : Sym2 V}
    (he0G : e0 ∈ G.edgeFinset) (he1G : e1 ∈ G.edgeFinset) (he2G : e2 ∈ G.edgeFinset)
    (he0_C0 : e0 ∈ C0) (he0_not_C1 : e0 ∉ C1) (he0_not_C2 : e0 ∉ C2)
    (he1_not_C0 : e1 ∉ C0) (he1_C1 : e1 ∈ C1) (he1_not_C2 : e1 ∉ C2)
    (he2_not_C0 : e2 ∉ C0) (he2_not_C1 : e2 ∉ C1) (he2_C2 : e2 ∈ C2)
    {ξ : Fin 3 → Bool} (hξ_ne : ξ ≠ fun _ ↦ false)
    (hK_empty : (G.edgeFinset.filter fun e ↦ cycleSig C0 C1 C2 e = ξ) = ∅) :
    G.girth ≤ (m + 2) / 2 := by
  let ψ := cycleSig C0 C1 C2
  have hψ_ne_ξ : ∀ e ∈ G.edgeFinset, ψ e ≠ ξ := fun e he h ↦ by
    have : e ∈ G.edgeFinset.filter fun e ↦ ψ e = ξ := mem_filter.mpr ⟨he, h⟩
    rw [hK_empty] at this
    exact notMem_empty e this
  set A3 : Finset (Fin 3 → Bool) := univ.filter fun a ↦ dot3 a ξ = true
  have hA3_card : A3.card = 4 := (dot3_props ξ hξ_ne).1
  have hA3_ex : ∀ a ∈ A3, ∃ i, a i = true := (dot3_props ξ hξ_ne).2.1
  have hA3_le : ∀ y : Fin 3 → Bool, y ≠ ξ → (A3.filter fun a ↦ dot3 a y = true).card ≤ 2 :=
    (dot3_props ξ hξ_ne).2.2
  have hH3_even : ∀ (a : Fin 3 → Bool) (v : V),
      Even (G.edgeFinset.filter fun e ↦ dot3 a (ψ e) = true ∧ v ∈ e).card := by
    intro a v
    have hp01 := even_filter_xor G.edgeFinset
      (fun e ↦ (a 0 && decide (e ∈ C0)) = true)
      (fun e ↦ (a 1 && decide (e ∈ C1)) = true)
      (fun e ↦ v ∈ e)
      (even_filter_and_bool hC0_G hC0_even (a 0) v)
      (even_filter_and_bool hC1_G hC1_even (a 1) v)
    have hp012 := even_filter_xor G.edgeFinset
      (fun e ↦ (decide ((a 0 && decide (e ∈ C0)) = true) ^^
        decide ((a 1 && decide (e ∈ C1)) = true)) = true)
      (fun e ↦ (a 2 && decide (e ∈ C2)) = true)
      (fun e ↦ v ∈ e) hp01 (even_filter_and_bool hC2_G hC2_even (a 2) v)
    convert hp012 using 2
    ext e
    have hbool : ∀ b0 b1 b2 : Bool,
        (decide ((decide (b0 = true) ^^ decide (b1 = true)) = true) ^^ decide (b2 = true)) =
        (b0 ^^ b1 ^^ b2) := by decide
    dsimp [dot3, ψ, cycleSig]
    simp_rw [hbool]
  have hH3_ne : ∀ a ∈ A3, (G.edgeFinset.filter fun e ↦ dot3 a (ψ e) = true).Nonempty := by
    intro a ha
    obtain ⟨i, hi⟩ := hA3_ex a ha
    fin_cases i <;> dsimp at hi
    · exact ⟨e0, mem_filter.mpr ⟨he0G, by simp [dot3, ψ, cycleSig, hi, he0_C0, he0_not_C1,
        he0_not_C2]⟩⟩
    · exact ⟨e1, mem_filter.mpr ⟨he1G, by simp [dot3, ψ, cycleSig, hi, he1_not_C0, he1_C1,
        he1_not_C2]⟩⟩
    · exact ⟨e2, mem_filter.mpr ⟨he2G, by simp [dot3, ψ, cycleSig, hi, he2_not_C0, he2_not_C1,
        he2_C2]⟩⟩
  have hg3_le : ∀ a ∈ A3, G.girth ≤ (G.edgeFinset.filter fun e ↦ dot3 a (ψ e) = true).card := by
    intro a ha
    refine (girth_le_card_of_even_degree_finset G _ (filter_subset _ _) (hH3_ne a ha) ?_).2
    intro v
    rw [filter_filter]
    exact hH3_even a v
  have hsum3_1 : 4 * G.girth ≤
      ∑ a ∈ A3, (G.edgeFinset.filter fun e ↦ dot3 a (ψ e) = true).card := by
    calc 4 * G.girth = ∑ _a ∈ A3, G.girth := by rw [sum_const, hA3_card, smul_eq_mul]
      _ ≤ ∑ a ∈ A3, (G.edgeFinset.filter fun e ↦ dot3 a (ψ e) = true).card := sum_le_sum hg3_le
  have hsum3_2 : ∑ a ∈ A3, (G.edgeFinset.filter fun e ↦ dot3 a (ψ e) = true).card ≤
      2 * G.edgeFinset.card :=
    sum_card_filter_le A3 G.edgeFinset (fun a e ↦ dot3 a (ψ e) = true) 2 fun e he ↦
      hA3_le (ψ e) (hψ_ne_ξ e he)
  omega

private lemma girth_le_of_card_eq_add_two_aux (m : ℕ) :
    ∀ (V : Type _) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = m → G.edgeFinset.card = m + 2 → G.girth ≤ (m + 2) / 2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro V _ G _ hV hE
    classical
    have hinduce : ∀ (P : V → Prop) [DecidablePred P],
        Fintype.card (Subtype P) < m →
        Fintype.card (Subtype P) + 2 ≤ (G.induce (Set.ofPred P)).edgeFinset.card →
        G.girth ≤ (m + 2) / 2 := by
      intro P _ hcard_lt hcard_ge
      set W := Subtype P
      set G' := G.induce (Set.ofPred P)
      set k := Fintype.card W
      obtain ⟨E0, hE0_sub, hE0_card⟩ := exists_subset_card_eq hcard_ge
      have hnd0 : ∀ e ∈ E0, ¬ e.IsDiag :=
        fun e he ↦ G'.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hE0_sub he))
      let H : SimpleGraph W := subGraphOfFinset E0 hnd0
      have hH_finset : H.edgeFinset = E0 := by
        ext e
        induction e using Sym2.ind with
        | _ x y => rw [mem_edgeFinset, mem_edgeSet]; rfl
      have hH_card : H.edgeFinset.card = k + 2 := hH_finset ▸ hE0_card
      have : Nonempty W := by
        by_contra h
        rw [not_nonempty_iff] at h
        have : H.edgeFinset.card = 0 := card_eq_zero.mpr (eq_empty_of_isEmpty _)
        omega
      have hnot_acyc : ¬ H.IsAcyclic := fun h ↦ by
        have := h.card_edgeFinset_add_one_le; omega
      have hHgirth : H.girth ≤ (k + 2) / 2 := ih k hcard_lt W H rfl hH_card
      obtain ⟨u, w, hw, hwg⟩ := exists_girth_eq_length.mpr hnot_acyc
      let φ : H →g G :=
        { toFun := Subtype.val
          map_rel' := fun h ↦ (mem_edgeSet (G := G')).mp (mem_edgeFinset.mp (hE0_sub h)) }
      have hwG : (w.map φ).IsCycle := hw.map Subtype.coe_injective
      have hlenG : (w.map φ).length = w.length := Walk.length_map φ w
      have hgG : G.girth ≤ (w.map φ).length := Walk.IsCycle.girth_le_length hwG
      omega
    have : Nonempty V := by
      by_contra h
      rw [not_nonempty_iff] at h
      have : G.edgeFinset.card = 0 := card_eq_zero.mpr (eq_empty_of_isEmpty _)
      omega
    -- Step 1: Reduction to minimum degree ≥ 2.
    by_cases hdeg1 : ∃ v0 : V, (G.edgeFinset.filter fun e ↦ v0 ∈ e).card ≤ 1
    · obtain ⟨v0, hv0⟩ := hdeg1
      have hcard_ne : Fintype.card {v : V // v ≠ v0} + 1 = Fintype.card V := by
        have h1 : (univ.filter fun v : V ↦ v ≠ v0) = univ.erase v0 := by
          ext v; simp [ne_eq, eq_comm]
        rw [Fintype.card_subtype, h1, card_erase_of_mem (mem_univ v0), card_univ]
        have : 1 ≤ Fintype.card V := Fintype.card_pos
        omega
      refine hinduce (fun v ↦ v ≠ v0) (by omega) ?_
      have hbound := card_edgeFinset_le_induce_add_out G (fun v ↦ v ≠ v0)
      have hout_sub : (G.edgeFinset.filter fun e ↦ ∃ u : V, ¬ (u ≠ v0) ∧ u ∈ e) ⊆
          G.edgeFinset.filter fun e ↦ v0 ∈ e := fun e he ↦ by
        simp only [mem_filter] at he ⊢
        obtain ⟨heG, u, hu, hue⟩ := he
        rw [not_not] at hu; subst hu
        exact ⟨heG, hue⟩
      have hout_le := (card_le_card hout_sub).trans hv0
      omega
    push Not at hdeg1
    -- Step 2: Maximal acyclic subgraph `F ≤ G` and 3 fundamental cycles `C0, C1, C2`.
    obtain ⟨F, _, ⟨hFG, hF_acyc⟩, hF_max⟩ :=
      exists_maximal_isAcyclic_of_le_isAcyclic (bot_le : (⊥ : SimpleGraph V) ≤ G) isAcyclic_bot
    have hF_card : F.edgeFinset.card + 1 ≤ m := hV ▸ hF_acyc.card_edgeFinset_add_one_le
    have hsubFG : F.edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hFG
    have hD_card : 3 ≤ (G.edgeFinset \ F.edgeFinset).card := by
      have := card_le_card_add_sdiff G.edgeFinset F.edgeFinset; omega
    obtain ⟨e0, he0D⟩ := card_pos.mp (by omega : 0 < (G.edgeFinset \ F.edgeFinset).card)
    have hD1_lt : 1 < ((G.edgeFinset \ F.edgeFinset).erase e0).card := by
      rw [card_erase_of_mem he0D]; omega
    obtain ⟨e1, he1D1, e2, he2D1, he12⟩ := one_lt_card.mp hD1_lt
    obtain ⟨he10, he1D⟩ := mem_erase.mp he1D1
    obtain ⟨he20, he2D⟩ := mem_erase.mp he2D1
    simp only [mem_sdiff] at he0D he1D he2D
    obtain ⟨C0, hC0_sub, he0_C0, hC0_even⟩ :=
      fundamental_cycle_finset hFG hF_acyc hF_max he0D.1 he0D.2
    obtain ⟨C1, hC1_sub, he1_C1, hC1_even⟩ :=
      fundamental_cycle_finset hFG hF_acyc hF_max he1D.1 he1D.2
    obtain ⟨C2, hC2_sub, he2_C2, hC2_even⟩ :=
      fundamental_cycle_finset hFG hF_acyc hF_max he2D.1 he2D.2
    have hC0_G : C0 ⊆ G.edgeFinset := fun x hx ↦
      (mem_union.mp (hC0_sub hx)).elim (fun h1 ↦ hsubFG h1) (fun h2 ↦ mem_singleton.mp h2 ▸ he0D.1)
    have hC1_G : C1 ⊆ G.edgeFinset := fun x hx ↦
      (mem_union.mp (hC1_sub hx)).elim (fun h1 ↦ hsubFG h1) (fun h2 ↦ mem_singleton.mp h2 ▸ he1D.1)
    have hC2_G : C2 ⊆ G.edgeFinset := fun x hx ↦
      (mem_union.mp (hC2_sub hx)).elim (fun h1 ↦ hsubFG h1) (fun h2 ↦ mem_singleton.mp h2 ▸ he2D.1)
    have he0_not_C1 : e0 ∉ C1 := fun h ↦
      (mem_union.mp (hC1_sub h)).elim he0D.2 (fun h2 ↦ he10.symm (mem_singleton.mp h2))
    have he0_not_C2 : e0 ∉ C2 := fun h ↦
      (mem_union.mp (hC2_sub h)).elim he0D.2 (fun h2 ↦ he20.symm (mem_singleton.mp h2))
    have he1_not_C0 : e1 ∉ C0 := fun h ↦
      (mem_union.mp (hC0_sub h)).elim he1D.2 (fun h2 ↦ he10 (mem_singleton.mp h2))
    have he1_not_C2 : e1 ∉ C2 := fun h ↦
      (mem_union.mp (hC2_sub h)).elim he1D.2 (fun h2 ↦ he12 (mem_singleton.mp h2))
    have he2_not_C0 : e2 ∉ C0 := fun h ↦
      (mem_union.mp (hC0_sub h)).elim he2D.2 (fun h2 ↦ he20 (mem_singleton.mp h2))
    have he2_not_C1 : e2 ∉ C1 := fun h ↦
      (mem_union.mp (hC1_sub h)).elim he2D.2 (fun h2 ↦ he12.symm (mem_singleton.mp h2))
    have hdeg2_K := fun ξ (v : V) hv2 ↦
      deg2_sigClass_zero_or_two hC0_G hC1_G hC2_G hC0_even hC1_even hC2_even ξ (v := v) hv2
    obtain ⟨ξ, hξ_ne, hS0⟩ := exists_zero_branching_signature hV hE hdeg1 hdeg2_K
    let K : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ cycleSig C0 C1 C2 e = ξ
    by_cases hK_ne : K.Nonempty
    · obtain ⟨hlt, hge⟩ := induce_bound_of_nonempty_sigClass hV hE hdeg1
        (filter_subset _ _) hK_ne (hdeg2_K ξ) hS0
      exact hinduce (fun v ↦ ¬ (0 < (K.filter fun e ↦ v ∈ e).card)) hlt hge
    · rw [not_nonempty_iff_eq_empty] at hK_ne
      exact girth_le_of_empty_sigClass hE hC0_G hC1_G hC2_G hC0_even hC1_even hC2_even
        he0D.1 he1D.1 he2D.1 he0_C0 he0_not_C1 he0_not_C2 he1_not_C0 he1_C1 he1_not_C2
        he2_not_C0 he2_not_C1 he2_C2 hξ_ne hK_ne

/-- **Bollobás's girth bound for `|E(G)| = |V(G)| + 2`**: every finite simple graph on `n` vertices
with `n + 2` edges is non-acyclic and has girth at most `(n + 2) / 2`. -/
theorem girth_le_of_card_edgeFinset_eq_add_two {n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = n) (hE : G.edgeFinset.card = n + 2) :
    ¬ G.IsAcyclic ∧ G.girth ≤ (n + 2) / 2 :=
  ⟨not_isAcyclic_of_card_lt_card_edgeFinset (by omega),
    girth_le_of_card_eq_add_two_aux n V G hV hE⟩

/-- Every finite simple graph on `n` vertices with at least `n + 2` edges is non-acyclic and has
girth at most `(n + 2) / 2`. -/
theorem girth_le_of_card_edgeFinset_ge_add_two {n : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hV : Fintype.card V = n) (hE : n + 2 ≤ G.edgeFinset.card) :
    ¬ G.IsAcyclic ∧ G.girth ≤ (n + 2) / 2 :=
  ⟨not_isAcyclic_of_card_lt_card_edgeFinset (by omega),
    girth_le_of_spanning_subgraph (by omega) hE fun H _ hH ↦
      (girth_le_of_card_edgeFinset_eq_add_two hV hH).2⟩

end GirthAddTwo

end SimpleGraph
