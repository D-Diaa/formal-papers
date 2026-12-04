module

public import PaperLib.Combinatorics.Domination.OpenPacking
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.TotalDomination.CyclePath
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Rall's Theorem for Total Domination and Open Packing in Forests and Trees

Formalization of Rall's theorem (2005) on equality between the total domination number
$\gamma_t(T)$ and the open packing number $\rho_o(T)$ for every finite tree $T$ with $|V| \ge 2$,
together with its full isolate-free acyclic (forest) generalization under standard Lean axioms.

The proof proceeds via a bipartite acyclic packing–hitting duality theorem: given an acyclic
graph `B`, a bipartition class `A` such that every vertex of `A` has at least one neighbor in `B`,
there exist a `B`-open packing `S ⊆ A` and a hitting set `D` disjoint from `A` dominating `A`
in `B` with `S.card = D.card`. Combining the two bipartition classes of a two-coloring of an
isolate-free forest `G` yields $\gamma_t(G) = \rho_o(G)$.

## Main declarations

- `SimpleGraph.exists_openPacking_hitting_card_eq_of_isAcyclic`: bipartite acyclic packing–hitting
  duality lemma for an acyclic graph `B` and bipartition class `A` with no isolated vertices in
  `A`.
- `SimpleGraph.IsAcyclic.totalDominationNumber_eq_openPackingNumber`: $\gamma_t(G) = \rho_o(G)$
  for every finite acyclic graph `G` with no isolated vertices.
- `SimpleGraph.IsTree.totalDominationNumber_eq_openPackingNumber`: Rall's theorem
  $\gamma_t(T) = \rho_o(T)$ for every finite tree `T` with $|V| \ge 2$.
- `SimpleGraph.openPackingNumber_pathGraph`, `SimpleGraph.openPackingNumber_starGraph`: exact open
  packing numbers for finite paths ($n \ge 2$) and nontrivial stars.
- `SimpleGraph.totalDominationNumber_eq_openPackingNumber_pathGraph_four`,
  `SimpleGraph.totalDominationNumber_eq_openPackingNumber_starGraph_fin_four`,
  `SimpleGraph.openPackingNumber_lt_totalDominationNumber_cycleGraph_three`: concrete positive and
  non-acyclic separation witnesses.
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Bipartite Acyclic Packing–Hitting Duality -/

section BipartiteAcyclicDuality

private lemma isAcyclic_degree_start_eq_one_of_longestPath {V : Type*} [Fintype V]
    {B : SimpleGraph V} [DecidableRel B.Adj] (hB : B.IsAcyclic) {u v : V} {p : B.Walk u v}
    (hp : p.IsPath) (hp_ne : ¬p.Nil)
    (hmax : ∀ (a b : V) (q : B.Walk a b), q.IsPath → q.length ≤ p.length) :
    B.degree u = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨p.snd, p.adj_snd hp_ne, fun w hw ↦ ?_⟩
  have hw_mem : w ∈ p.support := by
    by_contra hnot
    have hle := hmax w v _ ((Walk.cons_isPath_iff hw.symm p).mpr ⟨hp, hnot⟩)
    rw [Walk.length_cons] at hle
    omega
  exact hB.eq_snd_of_adj_start hp hw hw_mem

private lemma exists_adj_mem_of_hitting_card_eq {V : Type*} {B : SimpleGraph V}
    {A S D : Finset V} (hSsub : S ⊆ A) (hSpack : B.IsOpenPacking (S : Set V))
    (hDhit : ∀ a ∈ A, ∃ y ∈ D, B.Adj a y) (hcard : S.card = D.card) :
    ∀ d ∈ D, ∃ s ∈ S, B.Adj s d := by
  classical
  have hwit : ∀ s ∈ S, ∃ y ∈ D, B.Adj s y := fun s hs ↦ hDhit s (hSsub hs)
  let f : V → V := fun s ↦ if hs : s ∈ S then (hwit s hs).choose else s
  have hinj : Set.InjOn f (S : Set V) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hs₁' : s₁ ∈ S := Finset.mem_coe.mp hs₁
    have hs₂' : s₂ ∈ S := Finset.mem_coe.mp hs₂
    have h₁ : B.Adj s₁ (f s₁) := by simpa [f, hs₁'] using (hwit s₁ hs₁').choose_spec.2
    have h₂ : B.Adj s₂ (f s₁) := by
      have h₂' : B.Adj s₂ (f s₂) := by simpa [f, hs₂'] using (hwit s₂ hs₂').choose_spec.2
      rwa [← heq] at h₂'
    exact hSpack.eq_of_adj hs₁ hs₂ h₁ h₂
  have himg_sub : S.image f ⊆ D := by
    intro d hd
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd
    simpa [f, hs] using (hwit s hs).choose_spec.1
  have himg_eq : S.image f = D := Finset.eq_of_subset_of_card_le himg_sub
    (by rw [Finset.card_image_of_injOn hinj, hcard])
  intro d hd
  have hd_img : d ∈ S.image f := himg_eq.symm ▸ hd
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hd_img
  exact ⟨s, hs, by simpa [f, hs] using (hwit s hs).choose_spec.2⟩

/-- **Bipartite acyclic packing–hitting duality**: in any finite acyclic graph `B` with a vertex
subset `A` such that every edge of `B` meets `A` in exactly one endpoint and every vertex of `A`
has at least one neighbor in `B`, there exist a `B`-open packing `S ⊆ A` and a hitting set `D`
disjoint from `A` that dominates `A` in `B` with `S.card = D.card`. -/
theorem exists_openPacking_hitting_card_eq_of_isAcyclic {V : Type*} [Finite V]
    {B : SimpleGraph V} (hB : B.IsAcyclic) {A : Finset V}
    (hbip : ∀ x y : V, B.Adj x y → (x ∈ A ↔ y ∉ A))
    (hdeg : ∀ a ∈ A, ∃ y : V, B.Adj a y) :
    ∃ S D : Finset V, S ⊆ A ∧ Disjoint D A ∧
      B.IsOpenPacking (S : Set V) ∧ (∀ a ∈ A, ∃ y ∈ D, B.Adj a y) ∧ S.card = D.card := by
  have := Fintype.ofFinite V
  classical
  let P : ℕ → Prop := fun n ↦
    ∀ (B : SimpleGraph V) (A : Finset V),
      A.card + B.edgeSet.ncard = n →
      B.IsAcyclic →
      (∀ x y : V, B.Adj x y → (x ∈ A ↔ y ∉ A)) →
      (∀ a ∈ A, ∃ y : V, B.Adj a y) →
      ∃ S D : Finset V, S ⊆ A ∧ Disjoint D A ∧
        B.IsOpenPacking (S : Set V) ∧ (∀ a ∈ A, ∃ y ∈ D, B.Adj a y) ∧ S.card = D.card
  suffices hP : ∀ n, P n from hP (A.card + B.edgeSet.ncard) B A rfl hB hbip hdeg
  intro n
  refine Nat.strong_induction_on n fun m ih B A hm hB hbip hdeg ↦ ?_
  by_cases hAempty : A = ∅
  · subst hAempty
    exact ⟨∅, ∅, Finset.Subset.refl _, Finset.disjoint_empty_left _, by simp,
      fun _ ha ↦ (Finset.notMem_empty _ ha).elim, rfl⟩
  have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
  by_cases hleaf : ∃ a ∈ A, B.degree a = 1
  · obtain ⟨a, haA, hdega⟩ := hleaf
    obtain ⟨y, hay, huniq_y⟩ := (B.degree_eq_one_iff_existsUnique_adj (v := a)).mp hdega
    have hyA : y ∉ A := (hbip a y hay).mp haA
    let A' : Finset V := A.filter fun x ↦ ¬ B.Adj x y
    have hA'sub : A' ⊆ A := Finset.filter_subset _ A
    have ha_not_A' : a ∉ A' := fun hmem ↦ (Finset.mem_filter.mp hmem).2 hay
    have hA'lt : A'.card < A.card :=
      Finset.card_lt_card (Finset.ssubset_iff_of_subset hA'sub |>.mpr ⟨a, haA, ha_not_A'⟩)
    let B' : SimpleGraph V :=
      { Adj := fun x z ↦ B.Adj x z ∧ (x ∈ A' ∨ z ∈ A')
        symm := ⟨fun _ _ ⟨h, hor⟩ ↦ ⟨h.symm, hor.symm⟩⟩
        loopless := ⟨fun _ ⟨h, _⟩ ↦ B.loopless.irrefl _ h⟩ }
    have hB'le : B' ≤ B := fun _ _ h ↦ h.1
    have hB'acyc : B'.IsAcyclic := hB.anti hB'le
    have hB'edges : B'.edgeSet.ncard ≤ B.edgeSet.ncard :=
      Set.ncard_le_ncard (edgeSet_mono hB'le) (Set.toFinite _)
    have hm' : A'.card + B'.edgeSet.ncard < m := by omega
    have hbip' : ∀ x z : V, B'.Adj x z → (x ∈ A' ↔ z ∉ A') := fun x z ⟨hxz, hor⟩ ↦ by
      refine ⟨fun hx hz ↦ ?_, fun hz ↦ hor.resolve_right hz⟩
      exact (hbip x z hxz).mp (hA'sub hx) (hA'sub hz)
    have hdeg' : ∀ x ∈ A', ∃ z : V, B'.Adj x z := fun x hx ↦ by
      obtain ⟨z, hxz⟩ := hdeg x (hA'sub hx)
      exact ⟨z, hxz, Or.inl hx⟩
    obtain ⟨S', D', hS'sub, _, hS'pack, hD'hit, hcard'⟩ :=
      ih (A'.card + B'.edgeSet.ncard) hm' B' A' rfl hB'acyc hbip' hdeg'
    have hD'adj : ∀ d ∈ D', ∃ s ∈ S', B'.Adj s d :=
      exists_adj_mem_of_hitting_card_eq hS'sub hS'pack hD'hit hcard'
    have hD'disjA : Disjoint D' A := by
      rw [Finset.disjoint_left]
      intro d hd hdA
      obtain ⟨s, hs, hsd⟩ := hD'adj d hd
      exact (hbip s d hsd.1).mp (hA'sub (hS'sub hs)) hdA
    have ha_not_S' : a ∉ S' := fun haS' ↦ ha_not_A' (hS'sub haS')
    have hy_not_D' : y ∉ D' := fun hyD' ↦ by
      obtain ⟨s, hs, hsy⟩ := hD'adj y hyD'
      exact (Finset.mem_filter.mp (hS'sub hs)).2 hsy.1
    refine ⟨insert a S', insert y D', Finset.insert_subset_iff.mpr ⟨haA, hS'sub.trans hA'sub⟩,
      Finset.disjoint_insert_left.mpr ⟨hyA, hD'disjA⟩, ?_, ?_, ?_⟩
    · rw [isOpenPacking_iff]
      intro u hu v hv hne
      rw [Set.disjoint_left]
      intro w huw hvw
      rw [Finset.mem_coe] at hu hv
      rw [mem_neighborSet] at huw hvw
      rcases Finset.mem_insert.mp hu with rfl | hu' <;>
        rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact hne rfl
      · have hwy : w = y := huniq_y w huw
        rw [hwy] at hvw
        exact (Finset.mem_filter.mp (hS'sub hv')).2 hvw
      · have hwy : w = y := huniq_y w hvw
        rw [hwy] at huw
        exact (Finset.mem_filter.mp (hS'sub hu')).2 huw
      · have huw' : B'.Adj u w := ⟨huw, Or.inl (hS'sub hu')⟩
        have hvw' : B'.Adj v w := ⟨hvw, Or.inl (hS'sub hv')⟩
        exact hne (hS'pack.eq_of_adj (Finset.mem_coe.mpr hu') (Finset.mem_coe.mpr hv') huw' hvw')
    · intro x hxA
      by_cases hxy : B.Adj x y
      · exact ⟨y, Finset.mem_insert_self y D', hxy⟩
      · have hxA' : x ∈ A' := Finset.mem_filter.mpr ⟨hxA, hxy⟩
        obtain ⟨z, hzD', hxz'⟩ := hD'hit x hxA'
        exact ⟨z, Finset.mem_insert_of_mem hzD', hxz'.1⟩
    · rw [Finset.card_insert_of_notMem ha_not_S', Finset.card_insert_of_notMem hy_not_D', hcard']
  · have h2deg : ∀ a ∈ A, 2 ≤ B.degree a := fun a haA ↦ by
      have hpos : 1 ≤ B.degree a := by
        obtain ⟨y, hay⟩ := hdeg a haA
        rw [← B.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y, (B.mem_neighborFinset a y).mpr hay⟩
      have hne1 : B.degree a ≠ 1 := fun h1 ↦ hleaf ⟨a, haA, h1⟩
      omega
    obtain ⟨a₁, ha₁⟩ := hAne
    have : Nonempty V := ⟨a₁⟩
    obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length B
    have hp_ne : ¬ p.Nil := by
      obtain ⟨y₁, hay₁⟩ := hdeg a₁ ha₁
      let q : B.Walk a₁ y₁ := Walk.cons hay₁ Walk.nil
      have hq : q.IsPath := (Walk.cons_isPath_iff hay₁ Walk.nil).mpr
        ⟨Walk.IsPath.nil, by simp [hay₁.ne]⟩
      have hle := hmax a₁ y₁ q hq
      rw [Walk.length_cons, Walk.length_nil] at hle
      exact Walk.not_nil_iff_lt_length.mpr (by omega)
    have hdegu : B.degree u = 1 := isAcyclic_degree_start_eq_one_of_longestPath hB hp hp_ne hmax
    have huA : u ∉ A := fun hu ↦ by have := h2deg u hu; omega
    obtain ⟨a₀, hua₀, huniq_a₀⟩ := (B.degree_eq_one_iff_existsUnique_adj (v := u)).mp hdegu
    let B' : SimpleGraph V := B.deleteEdges {s(u, a₀)}
    have hB'le : B' ≤ B := B.deleteEdges_le {s(u, a₀)}
    have hB'acyc : B'.IsAcyclic := hB.anti hB'le
    have hmem_edge : s(u, a₀) ∈ B.edgeSet := hua₀
    have hnotmem_edge : s(u, a₀) ∉ B'.edgeSet := by
      rw [mem_edgeSet, deleteEdges_adj]
      simp
    have hB'lt : B'.edgeSet.ncard < B.edgeSet.ncard := Set.ncard_lt_ncard
      (Set.ssubset_iff_of_subset (edgeSet_mono hB'le) |>.mpr ⟨s(u, a₀), hmem_edge, hnotmem_edge⟩)
      (Set.toFinite _)
    have hm' : A.card + B'.edgeSet.ncard < m := by omega
    have hbip' : ∀ x y : V, B'.Adj x y → (x ∈ A ↔ y ∉ A) := fun x y hxy ↦ hbip x y (hB'le hxy)
    have hdeg' : ∀ a ∈ A, ∃ y : V, B'.Adj a y := fun a haA ↦ by
      have hcard_nbr : 1 < (B.neighborFinset a).card := by
        rw [B.card_neighborFinset_eq_degree]
        exact h2deg a haA
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard_nbr
      have hne_u : x ≠ u ∨ y ≠ u := by
        by_contra! hboth
        exact hxy (hboth.1.trans hboth.2.symm)
      obtain ⟨z, hz, hzu⟩ : ∃ z ∈ B.neighborFinset a, z ≠ u :=
        hne_u.elim (fun hxu ↦ ⟨x, hx, hxu⟩) (fun hyu ↦ ⟨y, hy, hyu⟩)
      have haz : B.Adj a z := (B.mem_neighborFinset a z).mp hz
      have hau : a ≠ u := fun h ↦ huA (h ▸ haA)
      refine ⟨z, deleteEdges_adj.mpr ⟨haz, ?_⟩⟩
      simp only [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> contradiction
    obtain ⟨S, D, hSsub, hDdisj, hSpack, hDhit, hcard⟩ :=
      ih (A.card + B'.edgeSet.ncard) hm' B' A rfl hB'acyc hbip' hdeg'
    refine ⟨S, D, hSsub, hDdisj, ?_, ?_, hcard⟩
    · rw [isOpenPacking_iff]
      intro x hx z hz hne
      rw [Set.disjoint_left]
      intro w hxw hzw
      rw [mem_neighborSet] at hxw hzw
      have hwu : w ≠ u := by
        rintro rfl
        have hxa : x = a₀ := huniq_a₀ x hxw.symm
        have hza : z = a₀ := huniq_a₀ z hzw.symm
        exact hne (hxa.trans hza.symm)
      have hxu : x ≠ u := fun h ↦ huA (h ▸ hSsub (Finset.mem_coe.mp hx))
      have hzu : z ≠ u := fun h ↦ huA (h ▸ hSsub (Finset.mem_coe.mp hz))
      have hxw' : B'.Adj x w := deleteEdges_adj.mpr ⟨hxw, by
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> contradiction⟩
      have hzw' : B'.Adj z w := deleteEdges_adj.mpr ⟨hzw, by
        simp only [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> contradiction⟩
      exact hne (hSpack.eq_of_adj hx hz hxw' hzw')
    · intro a haA
      obtain ⟨y, hyD, hay'⟩ := hDhit a haA
      exact ⟨y, hyD, hB'le hay'⟩

end BipartiteAcyclicDuality

/-! ### 2. Rall's Theorem for Acyclic Graphs and Trees -/

section RallsTheorem

/-- **Rall's theorem (forest generalization)**: every finite acyclic simple graph `G` with no
isolated vertices satisfies $\gamma_t(G) = \rho_o(G)$. -/
theorem IsAcyclic.totalDominationNumber_eq_openPackingNumber {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) (hiso : G.HasNoIsolatedVertices) :
    totalDominationNumber G = G.openPackingNumber := by
  classical
  let c : G.Coloring (Fin 2) := hG.coloringTwo
  let X : Finset V := Finset.univ.filter fun v ↦ c v = 0
  let Y : Finset V := Finset.univ.filter fun v ↦ c v = 1
  have hXY_part : ∀ v : V, v ∈ X ↔ v ∉ Y := fun v ↦ by
    simp only [X, Y, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_zero,
      Fin.val_one]
    have hlt := (c v).isLt
    omega
  have hXY_disj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    exact (hXY_part v).mp hvX hvY
  have hbipX : ∀ x y : V, G.Adj x y → (x ∈ X ↔ y ∉ X) := fun x y hxy ↦ by
    have hne : (c x).val ≠ (c y).val := fun h ↦ c.valid hxy (Fin.ext h)
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_zero]
    have hx := (c x).isLt
    have hy := (c y).isLt
    omega
  have hbipY : ∀ x y : V, G.Adj x y → (x ∈ Y ↔ y ∉ Y) := fun x y hxy ↦ by
    have hne : (c x).val ≠ (c y).val := fun h ↦ c.valid hxy (Fin.ext h)
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, Fin.val_one]
    have hx := (c x).isLt
    have hy := (c y).isLt
    omega
  obtain ⟨SX, DX, hSX_sub, hDX_disj, hSX_pack, hDX_hit, hcardX⟩ :=
    exists_openPacking_hitting_card_eq_of_isAcyclic hG hbipX (fun a _ ↦ hiso a)
  obtain ⟨SY, DY, hSY_sub, hDY_disj, hSY_pack, hDY_hit, hcardY⟩ :=
    exists_openPacking_hitting_card_eq_of_isAcyclic hG hbipY (fun a _ ↦ hiso a)
  have hS_disj : Disjoint SX SY := Disjoint.mono hSX_sub hSY_sub hXY_disj
  have hD_disj : Disjoint DX DY := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    have hv_notX : v ∉ X := Finset.disjoint_left.mp hDX_disj hvX
    have hv_notY : v ∉ Y := Finset.disjoint_left.mp hDY_disj hvY
    exact hv_notY (not_not.mp ((hXY_part v).not.mp hv_notX))
  let S : Finset V := SX ∪ SY
  let D : Finset V := DX ∪ DY
  have hS_pack : G.IsOpenPacking (S : Set V) := by
    rw [isOpenPacking_iff]
    intro u hu v hv hne
    rw [Set.disjoint_left]
    intro w huw hvw
    rw [Finset.mem_coe] at hu hv
    rw [mem_neighborSet] at huw hvw
    rcases Finset.mem_union.mp hu with huX | huY <;>
      rcases Finset.mem_union.mp hv with hvX | hvY
    · exact hne (hSX_pack.eq_of_adj (Finset.mem_coe.mpr huX) (Finset.mem_coe.mpr hvX) huw hvw)
    · have hc_u : (c u).val = 0 := congrArg Fin.val (Finset.mem_filter.mp (hSX_sub huX)).2
      have hc_v : (c v).val = 1 := congrArg Fin.val (Finset.mem_filter.mp (hSY_sub hvY)).2
      have hwu : (c u).val ≠ (c w).val := fun h ↦ c.valid huw (Fin.ext h)
      have hwv : (c v).val ≠ (c w).val := fun h ↦ c.valid hvw (Fin.ext h)
      have hw := (c w).isLt
      omega
    · have hc_u : (c u).val = 1 := congrArg Fin.val (Finset.mem_filter.mp (hSY_sub huY)).2
      have hc_v : (c v).val = 0 := congrArg Fin.val (Finset.mem_filter.mp (hSX_sub hvX)).2
      have hwu : (c u).val ≠ (c w).val := fun h ↦ c.valid huw (Fin.ext h)
      have hwv : (c v).val ≠ (c w).val := fun h ↦ c.valid hvw (Fin.ext h)
      have hw := (c w).isLt
      omega
    · exact hne (hSY_pack.eq_of_adj (Finset.mem_coe.mpr huY) (Finset.mem_coe.mpr hvY) huw hvw)
  have hD_dom : IsTotalDominatingSet G (D : Set V) := fun v ↦ by
    by_cases hvX : v ∈ X
    · obtain ⟨y, hy, hvy⟩ := hDX_hit v hvX
      exact ⟨y, Finset.mem_coe.mpr (Finset.mem_union_left DY hy), hvy⟩
    · have hvY : v ∈ Y := not_not.mp ((hXY_part v).not.mp hvX)
      obtain ⟨y, hy, hvy⟩ := hDY_hit v hvY
      exact ⟨y, Finset.mem_coe.mpr (Finset.mem_union_right DX hy), hvy⟩
  have h_le1 : totalDominationNumber G ≤ D.card :=
    totalDominationNumber_le_of_isTotalDominatingSet hD_dom
  have h_eq_card : S.card = D.card := by
    rw [Finset.card_union_of_disjoint hS_disj, Finset.card_union_of_disjoint hD_disj, hcardX,
      hcardY]
  have h_le2 : S.card ≤ G.openPackingNumber := G.openPackingNumber_le_of_isOpenPacking hS_pack
  have h_le3 : G.openPackingNumber ≤ totalDominationNumber G :=
    hiso.openPackingNumber_le_totalDominationNumber
  omega

/-- **Rall's theorem (2005)**: every finite tree `T` with at least two vertices satisfies
$\gamma_t(T) = \rho_o(T)$. -/
theorem IsTree.totalDominationNumber_eq_openPackingNumber {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    totalDominationNumber T = T.openPackingNumber := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact hT.isAcyclic.totalDominationNumber_eq_openPackingNumber
    (PaperLib.SimpleGraph.HasNoIsolatedVertices.connected hT.connected)

end RallsTheorem

/-! ### 3. Exact Values on Paths and Stars and Concrete Witnesses -/

section Witnesses

/-- Exact open packing number of a finite path graph $P_n$ ($n \ge 2$):
$\rho_o(P_n) = \gamma_t(P_n) = n / 2$ if $4 \mid n$, and $\lfloor n / 2 \rfloor + 1$ otherwise. -/
private theorem openPackingNumber_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).openPackingNumber = if n % 4 = 0 then n / 2 else n / 2 + 1 := by
  have htree : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
  rw [← htree.totalDominationNumber_eq_openPackingNumber (by simpa using hn),
    totalDominationNumber_pathGraph hn]

/-- Exact open packing number of any nontrivial finite star graph $K_{1,t}$:
$\rho_o(K_{1,t}) = 2$. -/
theorem openPackingNumber_starGraph {V : Type*} [Fintype V] [Nontrivial V] (r : V) :
    (starGraph r).openPackingNumber = 2 := by
  rw [← (isTree_starGraph r).totalDominationNumber_eq_openPackingNumber Fintype.one_lt_card,
    totalDominationNumber_starGraph r]

/-- Positive tree witness: Rall's equality holds on $P_4$, $\gamma_t(P_4) = \rho_o(P_4)$. -/
theorem totalDominationNumber_eq_openPackingNumber_pathGraph_four :
    totalDominationNumber (pathGraph 4) = (pathGraph 4).openPackingNumber :=
  (isTree_pathGraph_add_one 3).totalDominationNumber_eq_openPackingNumber (by decide)

/-- Positive star witness: Rall's equality holds on $K_{1,3}$,
$\gamma_t(K_{1,3}) = \rho_o(K_{1,3})$. -/
theorem totalDominationNumber_eq_openPackingNumber_starGraph_fin_four :
    totalDominationNumber (starGraph (0 : Fin 4)) = (starGraph (0 : Fin 4)).openPackingNumber :=
  (isTree_starGraph (0 : Fin 4)).totalDominationNumber_eq_openPackingNumber (by decide)

/-- Negative non-acyclic witness: Rall's equality fails on $C_3$, where
$\rho_o(C_3) = 1 < 2 = \gamma_t(C_3)$. -/
theorem openPackingNumber_lt_totalDominationNumber_cycleGraph_three :
    (cycleGraph 3).openPackingNumber < totalDominationNumber (cycleGraph 3) := by
  rw [openPackingNumber_cycleGraph_three, totalDominationNumber_cycleGraph (n := 3) (by decide)]
  decide

end Witnesses

end SimpleGraph
