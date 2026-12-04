module

public import PaperLib.Combinatorics.SimpleGraph.ColoredBipartite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# $k$-Chain Decomposition of Connected Co-Connected $P_7$-Free Bipartite Graphs

This module proves under standard Lean axioms Lemma 5 of Lozin and Zamaraev (2017): every finite
$P_7$-free colored bipartite graph `G : ColoredBipartiteGraph X Y` on nonempty parts `X, Y` such
that both `G.toSimpleGraph` and `G.bipCompl.toSimpleGraph` are connected admits a $k$-chain
decomposition (`k ≥ 2`) in `G` or in `G.bipCompl`.

## Main results

* `PaperLib.SimpleGraph.lozin_zamaraev_p7_free_chain_decomposition_proof`: every finite
  `bipartitePath7`-free colored bipartite graph on nonempty parts such that both `G` and
  `G.bipCompl` are connected admits a $k$-chain decomposition (`k ≥ 2`) in `G` or `G.bipCompl`.

## References

* V. V. Lozin and V. Zamaraev, "The Structure and the Number of $P_7$-Free Bipartite Graphs",
  *European J. Combin.* **65** (2017), 143–153, Lemma 5, `doi:10.1016/j.ejc.2017.05.008`.
-/

public section

namespace PaperLib.SimpleGraph

open Finset

/-! ### 1. Basic $P_7$-Freeness Transport, Connectedness Transport, and Induced $P_7$ Builders -/

private lemma connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) : H.Connected := by
  have : Nonempty W := ⟨e (Classical.choice hG.nonempty)⟩
  refine ⟨fun p q ↦ ?_⟩
  obtain ⟨w⟩ := hG.preconnected (e.symm p) (e.symm q)
  have hr : H.Reachable (e (e.symm p)) (e (e.symm q)) := ⟨w.map e.toHom⟩
  simpa only [RelIso.apply_symm_apply] using hr

private lemma not_hasP7_swap {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph bipartitePath7 G) :
    ¬HasInducedBipartiteSubgraph bipartitePath7 G.swap := by
  rintro (h | h)
  · obtain ⟨f⟩ := h; exact hfree (Or.inr ⟨f⟩)
  · obtain ⟨f⟩ := h
    exact hfree (Or.inl ⟨⟨f.mapLeft, f.mapRight, fun x y ↦ f.map_adj_iff x y⟩⟩)

private lemma not_hasP7_bipCompl {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph bipartitePath7 G) :
    ¬HasInducedBipartiteSubgraph bipartitePath7 G.bipCompl := by
  intro h
  rcases bipCompl_bipartitePath7_iso with ⟨ex, ey, hiff⟩ | ⟨ex, _, _⟩
  · rcases h with h | h
    · obtain ⟨f⟩ := h
      refine hfree (Or.inl ⟨⟨ex.toEmbedding.trans f.mapLeft, ey.toEmbedding.trans f.mapRight,
        fun x y ↦ ?_⟩⟩)
      have h1 := hiff x y; have h2 := f.map_adj_iff (ex x) (ey y)
      simp only [ColoredBipartiteGraph.bipCompl_adj_iff, Function.Embedding.trans_apply,
        Equiv.coe_toEmbedding] at h1 h2 ⊢
      rw [h1, h2, not_not]
    · obtain ⟨f⟩ := h
      refine hfree (Or.inr ⟨⟨ex.toEmbedding.trans f.mapLeft, ey.toEmbedding.trans f.mapRight,
        fun x y ↦ ?_⟩⟩)
      have h1 := hiff x y; have h2 := f.map_adj_iff (ex x) (ey y)
      simp only [ColoredBipartiteGraph.swap_adj_iff, ColoredBipartiteGraph.bipCompl_adj_iff,
        Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at h1 h2 ⊢
      rw [h1, h2, not_not]
  · exact absurd (Fintype.card_congr ex) (by decide)

private lemma not_hasP7_induce {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph bipartitePath7 G) (A : Set X) (B : Set Y) :
    ¬HasInducedBipartiteSubgraph bipartitePath7 (G.induce A B) := by
  rintro (h | h)
  · obtain ⟨f⟩ := h
    exact hfree (Or.inl ⟨⟨f.mapLeft.trans (Function.Embedding.subtype _),
      f.mapRight.trans (Function.Embedding.subtype _), fun x y ↦ f.map_adj_iff x y⟩⟩)
  · obtain ⟨f⟩ := h
    exact hfree (Or.inr ⟨⟨f.mapLeft.trans (Function.Embedding.subtype _),
      f.mapRight.trans (Function.Embedding.subtype _), fun x y ↦ f.map_adj_iff x y⟩⟩)

/-- Build an induced `bipartitePath7` on the left (`x0 - y0 - x1 - y1 - x2 - y2 - x3`). -/
private lemma hasP7_left {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    {x0 x1 x2 x3 : X} {y0 y1 y2 : Y}
    (h00 : G.Adj x0 y0) (h01 : ¬G.Adj x0 y1) (h02 : ¬G.Adj x0 y2)
    (h10 : G.Adj x1 y0) (h11 : G.Adj x1 y1) (h12 : ¬G.Adj x1 y2)
    (h20 : ¬G.Adj x2 y0) (h21 : G.Adj x2 y1) (h22 : G.Adj x2 y2)
    (h30 : ¬G.Adj x3 y0) (h31 : ¬G.Adj x3 y1) (h32 : G.Adj x3 y2) :
    HasInducedBipartiteSubgraph bipartitePath7 G := by
  let fx : Fin 4 → X := fun i ↦ match i with | 0 => x0 | 1 => x1 | 2 => x2 | 3 => x3
  let fy : Fin 3 → Y := fun j ↦ match j with | 0 => y0 | 1 => y1 | 2 => y2
  have hx_inj : Function.Injective fx := by
    intro i j heq
    fin_cases i <;> fin_cases j <;> dsimp only [fx] at heq
    · rfl
    · exact (h01 (heq ▸ h11)).elim
    · exact (h20 (heq ▸ h00)).elim
    · exact (h30 (heq ▸ h00)).elim
    · exact (h01 (heq.symm ▸ h11)).elim
    · rfl
    · exact (h20 (heq ▸ h10)).elim
    · exact (h30 (heq ▸ h10)).elim
    · exact (h20 (heq.symm ▸ h00)).elim
    · exact (h20 (heq.symm ▸ h10)).elim
    · rfl
    · exact (h31 (heq ▸ h21)).elim
    · exact (h30 (heq.symm ▸ h00)).elim
    · exact (h30 (heq.symm ▸ h10)).elim
    · exact (h31 (heq.symm ▸ h21)).elim
    · rfl
  have hy_inj : Function.Injective fy := by
    intro i j heq
    fin_cases i <;> fin_cases j <;> dsimp only [fy] at heq
    · rfl
    · exact (h01 (heq ▸ h00)).elim
    · exact (h02 (heq ▸ h00)).elim
    · exact (h01 (heq.symm ▸ h00)).elim
    · rfl
    · exact (h12 (heq ▸ h11)).elim
    · exact (h02 (heq.symm ▸ h00)).elim
    · exact (h12 (heq.symm ▸ h11)).elim
    · rfl
  refine Or.inl ⟨⟨⟨fx, hx_inj⟩, ⟨fy, hy_inj⟩, fun i j ↦ ?_⟩⟩
  change (i.1 = j.1 ∨ i.1 = j.1 + 1) ↔ G.Adj (fx i) (fy j)
  fin_cases i <;> fin_cases j <;> simp [fx, fy, h00, h01, h02, h10, h11, h12, h20, h21, h22,
    h30, h31, h32]

/-- Build an induced `bipartitePath7` on the right (`y0 - x0 - y1 - x1 - y2 - x2 - y3`). -/
private lemma hasP7_right {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    {y0 y1 y2 y3 : Y} {x0 x1 x2 : X}
    (h00 : G.Adj x0 y0) (h01 : G.Adj x0 y1) (h02 : ¬G.Adj x0 y2) (h03 : ¬G.Adj x0 y3)
    (h10 : ¬G.Adj x1 y0) (h11 : G.Adj x1 y1) (h12 : G.Adj x1 y2) (h13 : ¬G.Adj x1 y3)
    (h20 : ¬G.Adj x2 y0) (h21 : ¬G.Adj x2 y1) (h22 : G.Adj x2 y2) (h23 : G.Adj x2 y3) :
    HasInducedBipartiteSubgraph bipartitePath7 G := by
  have h := hasP7_left (G := G.swap) (x0 := y0) (x1 := y1) (x2 := y2) (x3 := y3)
    (y0 := x0) (y1 := x1) (y2 := x2)
    h00 h10 h20 h01 h11 h21 h02 h12 h22 h03 h13 h23
  rcases h with h | h
  · obtain ⟨f⟩ := h; exact Or.inr ⟨f⟩
  · obtain ⟨f⟩ := h; exact Or.inl ⟨⟨f.mapLeft, f.mapRight, fun x y ↦ f.map_adj_iff x y⟩⟩

/-! ### 2. Connectedness and Walk-Split Helpers -/

private lemma exists_adj_right_of_connected {X Y : Type*} [Nonempty Y]
    {G : ColoredBipartiteGraph X Y} (hconn : G.toSimpleGraph.Connected) (x : X) :
    ∃ y : Y, G.Adj x y := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨p⟩ := hconn.preconnected (Sum.inl x) (Sum.inr y₀)
  cases p with
  | cons hadj _ =>
    rename_i u _
    rcases u with _ | y
    · exact False.elim hadj
    · exact ⟨y, hadj⟩

private lemma exists_adj_left_of_connected {X Y : Type*} [Nonempty X]
    {G : ColoredBipartiteGraph X Y} (hconn : G.toSimpleGraph.Connected) (y : Y) :
    ∃ x : X, G.Adj x y := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p⟩ := hconn.preconnected (Sum.inr y) (Sum.inl x₀)
  cases p with
  | cons hadj _ =>
    rename_i u _
    rcases u with x | _
    · exact ⟨x, hadj⟩
    · exact False.elim hadj

/-- Along any walk in `G[A, B]` from a neighbor `b₁ ∈ B` of `x` to a non-neighbor `b₂ ∈ B` of `x`,
there exists a 2-step subpath `b₁' - a - b₂'` (`a ∈ A`, `b₁', b₂' ∈ B`) where `x ~ b₁'` and
`x ≁ b₂'`. -/
private lemma exists_adj_notAdj_pair_of_connected {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    {A : Set X} {B : Set Y} (hconn : (G.induce A B).toSimpleGraph.Connected) {x : X}
    {b₁ b₂ : Y} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (h1 : G.Adj x b₁) (h2 : ¬G.Adj x b₂) :
    ∃ a ∈ A, ∃ b₁' ∈ B, ∃ b₂' ∈ B,
      G.Adj a b₁' ∧ G.Adj a b₂' ∧ G.Adj x b₁' ∧ ¬G.Adj x b₂' := by
  have hwalk : ∀ (n : ℕ) {u v : A ⊕ B} (p : (G.induce A B).toSimpleGraph.Walk u v),
      p.length = n →
      ∀ (b₁ : B), u = Sum.inr b₁ → G.Adj x b₁.1 →
      ∀ (b₂ : B), v = Sum.inr b₂ → ¬G.Adj x b₂.1 →
      ∃ (a : A) (b₁' b₂' : B), G.Adj a.1 b₁'.1 ∧ G.Adj a.1 b₂'.1 ∧
        G.Adj x b₁'.1 ∧ ¬G.Adj x b₂'.1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u v p hlen b₁ hu h1 b₂ hv h2
      cases p with
      | nil =>
        have : b₁ = b₂ := Sum.inr.inj (hu.symm.trans hv)
        subst this; exact (h2 h1).elim
      | cons hadj1 rest1 =>
        rename_i w₁
        subst hu
        rcases w₁ with a | b'
        · cases rest1 with
          | nil => exact (Sum.inl_ne_inr hv).elim
          | cons hadj2 rest2 =>
            rename_i w₂
            rcases w₂ with a' | bmid
            · exact False.elim hadj2
            · by_cases hmid : G.Adj x bmid.1
              · exact ih rest2.length (by simp at hlen; omega) rest2 rfl bmid rfl hmid b₂ hv h2
              · exact ⟨a, b₁, bmid, hadj1, hadj2, h1, hmid⟩
        · exact False.elim hadj1
  obtain ⟨p⟩ := hconn.preconnected (Sum.inr ⟨b₁, hb₁⟩) (Sum.inr ⟨b₂, hb₂⟩)
  obtain ⟨a, b₁', b₂', h1', h2', hx1, hx2⟩ :=
    hwalk p.length p rfl ⟨b₁, hb₁⟩ rfl h1 ⟨b₂, hb₂⟩ rfl h2
  exact ⟨a.1, a.2, b₁'.1, b₁'.2, b₂'.1, b₂'.2, h1', h2', hx1, hx2⟩

/-! ### 3. Connected-Seed Absorption and Max-Seed Lemma -/

private noncomputable def nhdX {X Y : Type*} [Fintype Y] (G : ColoredBipartiteGraph X Y)
    (A : Finset X) : Finset Y := by
  classical
  exact Finset.univ.filter fun y : Y ↦ ∃ x ∈ A, G.Adj x y

private lemma mem_nhdX {X Y : Type*} [Fintype Y] {G : ColoredBipartiteGraph X Y} {A : Finset X}
    {y : Y} : y ∈ nhdX G A ↔ ∃ x ∈ A, G.Adj x y := by
  classical
  simp [nhdX]

private lemma nhdX_mono {X Y : Type*} [Fintype Y] {G : ColoredBipartiteGraph X Y}
    {A₁ A₂ : Finset X} (h : A₁ ⊆ A₂) : nhdX G A₁ ⊆ nhdX G A₂ := fun y hy ↦ by
  obtain ⟨x, hx, hxy⟩ := mem_nhdX.mp hy
  exact mem_nhdX.mpr ⟨x, h hx, hxy⟩

/-- A *good base seed* `(A₀, C₀)` for `G`: nonempty parts with disjoint neighborhoods
`B₀ = nhdX G A₀` and `D₀ = nhdX G C₀`, connected `G[A₀, B₀]`, and every outside vertex in `X`
touches both `B₀` and `D₀`. -/
private def IsGoodSeed {X Y : Type*} [Fintype Y] (G : ColoredBipartiteGraph X Y)
    (A₀ C₀ : Finset X) : Prop :=
  A₀.Nonempty ∧ C₀.Nonempty ∧ Disjoint A₀ C₀ ∧
    Disjoint (nhdX G A₀) (nhdX G C₀) ∧
    (G.induce (A₀ : Set X) (nhdX G A₀ : Set Y)).toSimpleGraph.Connected ∧
    ∀ x : X, x ∉ A₀ → x ∉ C₀ →
      (∃ b ∈ nhdX G A₀, G.Adj x b) ∧ (∃ d ∈ nhdX G C₀, G.Adj x d)

private lemma connected_induce_insert {X Y : Type*} [Fintype Y] [DecidableEq X]
    {G : ColoredBipartiteGraph X Y} {A₀ : Finset X}
    (hconn : (G.induce (A₀ : Set X) (nhdX G A₀ : Set Y)).toSimpleGraph.Connected)
    {x₀ : X} {b₀ : Y} (hb₀ : b₀ ∈ nhdX G A₀) (hxb : G.Adj x₀ b₀) :
    (G.induce ((insert x₀ A₀ : Finset X) : Set X)
      (nhdX G (insert x₀ A₀) : Set Y)).toSimpleGraph.Connected := by
  let A' := insert x₀ A₀
  let B' := nhdX G A'
  have hAsub : A₀ ⊆ A' := Finset.subset_insert x₀ A₀
  have hBsub : nhdX G A₀ ⊆ B' := nhdX_mono hAsub
  have hx₀A' : x₀ ∈ A' := Finset.mem_insert_self x₀ A₀
  have hb₀B' : b₀ ∈ B' := hBsub hb₀
  let G0 := (G.induce (A₀ : Set X) (nhdX G A₀ : Set Y)).toSimpleGraph
  let G1 := (G.induce (A' : Set X) (B' : Set Y)).toSimpleGraph
  let emb : G0 ↪g G1 :=
    { toFun := Sum.map (fun a ↦ ⟨a.1, hAsub a.2⟩) (fun b ↦ ⟨b.1, hBsub b.2⟩)
      inj' := by
        rintro (⟨a₁, _⟩ | ⟨b₁, _⟩) (⟨a₂, _⟩ | ⟨b₂, _⟩) heq
        · exact congrArg Sum.inl (Subtype.ext (Subtype.mk.inj (Sum.inl.inj heq)))
        · cases heq
        · cases heq
        · exact congrArg Sum.inr (Subtype.ext (Subtype.mk.inj (Sum.inr.inj heq)))
      map_rel_iff' := by
        rintro (⟨a₁, _⟩ | ⟨b₁, _⟩) (⟨a₂, _⟩ | ⟨b₂, _⟩) <;> rfl }
  have hreach_b₀ : ∀ w : (A' : Set X) ⊕ (B' : Set Y), G1.Reachable w (Sum.inr ⟨b₀, hb₀B'⟩) := by
    have hreach_A₀ : ∀ a : (A₀ : Set X),
        G1.Reachable (Sum.inl ⟨a.1, hAsub a.2⟩) (Sum.inr ⟨b₀, hb₀B'⟩) := fun a ↦ by
      obtain ⟨p⟩ := hconn.preconnected (Sum.inl a) (Sum.inr ⟨b₀, hb₀⟩)
      exact ⟨p.map emb.toHom⟩
    have hreach_x₀ : G1.Reachable (Sum.inl ⟨x₀, hx₀A'⟩) (Sum.inr ⟨b₀, hb₀B'⟩) :=
      SimpleGraph.Adj.reachable hxb
    rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · rcases Finset.mem_insert.mp hx with rfl | hx₀
      · exact hreach_x₀
      · exact hreach_A₀ ⟨x, hx₀⟩
    · obtain ⟨a, haA', hay⟩ := mem_nhdX.mp hy
      have hadj : G1.Adj (Sum.inr ⟨y, hy⟩) (Sum.inl ⟨a, haA'⟩) := hay
      rcases Finset.mem_insert.mp haA' with rfl | ha₀
      · exact hadj.reachable.trans hreach_x₀
      · exact hadj.reachable.trans (hreach_A₀ ⟨a, ha₀⟩)
  have : Nonempty ((A' : Set X) ⊕ (B' : Set Y)) := ⟨Sum.inl ⟨x₀, hx₀A'⟩⟩
  exact ⟨fun u v ↦ (hreach_b₀ u).trans (hreach_b₀ v).symm⟩

/-- Greedy absorption: any connected seed `(A₀, C₀)` with disjoint neighborhoods extends to a
`GoodSeed (A₀', C₀')` with `A₀ ⊆ A₀'` and `C₀ ⊆ C₀'`. -/
private lemma exists_goodSeed_extend {X Y : Type*} [Finite X] [Fintype Y]
    {G : ColoredBipartiteGraph X Y}
    (hnoiso : ∀ x : X, ∃ y : Y, G.Adj x y)
    (A₀ C₀ : Finset X) (hAne : A₀.Nonempty) (hCne : C₀.Nonempty)
    (hdisjN : Disjoint (nhdX G A₀) (nhdX G C₀))
    (hconn : (G.induce (A₀ : Set X) (nhdX G A₀ : Set Y)).toSimpleGraph.Connected) :
    ∃ A₀' C₀' : Finset X, A₀ ⊆ A₀' ∧ C₀ ⊆ C₀' ∧ IsGoodSeed G A₀' C₀' := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  suffices h : ∀ (rem : ℕ) (A₀ C₀ : Finset X),
      Fintype.card X - (A₀ ∪ C₀).card = rem → A₀.Nonempty → C₀.Nonempty →
      Disjoint (nhdX G A₀) (nhdX G C₀) →
      (G.induce (A₀ : Set X) (nhdX G A₀ : Set Y)).toSimpleGraph.Connected →
      ∃ A₀' C₀' : Finset X, A₀ ⊆ A₀' ∧ C₀ ⊆ C₀' ∧ IsGoodSeed G A₀' C₀' from
    h (Fintype.card X - (A₀ ∪ C₀).card) A₀ C₀ rfl hAne hCne hdisjN hconn
  intro rem
  induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro A₀ C₀ hrem hAne hCne hdisjN hconn
    have hdisjAC : Disjoint A₀ C₀ := Finset.disjoint_left.mpr fun x hxA hxC ↦ by
      obtain ⟨y, hxy⟩ := hnoiso x
      exact Finset.disjoint_left.mp hdisjN (mem_nhdX.mpr ⟨x, hxA, hxy⟩)
        (mem_nhdX.mpr ⟨x, hxC, hxy⟩)
    by_cases hgood : ∀ x : X, x ∉ A₀ → x ∉ C₀ →
        (∃ b ∈ nhdX G A₀, G.Adj x b) ∧ (∃ d ∈ nhdX G C₀, G.Adj x d)
    · exact ⟨A₀, C₀, subset_rfl, subset_rfl, hAne, hCne, hdisjAC, hdisjN, hconn, hgood⟩
    · push Not at hgood
      obtain ⟨x₀, hxA, hxC, hbad⟩ := hgood
      have hxnotU : x₀ ∉ A₀ ∪ C₀ := by simp [hxA, hxC]
      have hcard_lt : (A₀ ∪ C₀).card < Fintype.card X := by
        have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, fun (h : A₀ ∪ C₀ = Finset.univ) ↦
            hxnotU (by rw [h]; exact Finset.mem_univ x₀)⟩)
        simpa using hlt
      by_cases hb : ∃ b ∈ nhdX G A₀, G.Adj x₀ b
      · obtain ⟨b₀, hb₀, hxb₀⟩ := hb
        have hnoD : ∀ d ∈ nhdX G C₀, ¬G.Adj x₀ d := hbad ⟨b₀, hb₀, hxb₀⟩
        have hdisjN' : Disjoint (nhdX G (insert x₀ A₀)) (nhdX G C₀) :=
          Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
            obtain ⟨a, ha, hay⟩ := mem_nhdX.mp hy1
            rcases Finset.mem_insert.mp ha with rfl | ha₀
            · exact hnoD y hy2 hay
            · exact Finset.disjoint_left.mp hdisjN (mem_nhdX.mpr ⟨a, ha₀, hay⟩) hy2
        have hcard_eq : (insert x₀ A₀ ∪ C₀).card = (A₀ ∪ C₀).card + 1 := by
          rw [Finset.insert_union, Finset.card_insert_of_notMem hxnotU]
        obtain ⟨A', C', hAsub, hCsub, hgs⟩ := ih (Fintype.card X - (insert x₀ A₀ ∪ C₀).card)
          (by omega) (insert x₀ A₀) C₀ rfl (Finset.insert_nonempty x₀ A₀) hCne hdisjN'
          (connected_induce_insert hconn hb₀ hxb₀)
        exact ⟨A', C', (Finset.subset_insert x₀ A₀).trans hAsub, hCsub, hgs⟩
      · have hnoB : ∀ b ∈ nhdX G A₀, ¬G.Adj x₀ b := fun b hbB hxb ↦ hb ⟨b, hbB, hxb⟩
        have hdisjN' : Disjoint (nhdX G A₀) (nhdX G (insert x₀ C₀)) :=
          Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
            obtain ⟨c, hc, hcy⟩ := mem_nhdX.mp hy2
            rcases Finset.mem_insert.mp hc with rfl | hc₀
            · exact hnoB y hy1 hcy
            · exact Finset.disjoint_left.mp hdisjN hy1 (mem_nhdX.mpr ⟨c, hc₀, hcy⟩)
        have hcard_eq : (A₀ ∪ insert x₀ C₀).card = (A₀ ∪ C₀).card + 1 := by
          rw [Finset.union_insert, Finset.card_insert_of_notMem hxnotU]
        obtain ⟨A', C', hAsub, hCsub, hgs⟩ := ih (Fintype.card X - (A₀ ∪ insert x₀ C₀).card)
          (by omega) A₀ (insert x₀ C₀) rfl hAne (Finset.insert_nonempty x₀ C₀) hdisjN' hconn
        exact ⟨A', C', hAsub, (Finset.subset_insert x₀ C₀).trans hCsub, hgs⟩

/-- **Max-Seed Lemma**: if `G` is `P_7`-free with no isolated vertices in `X` and two left vertices
with disjoint neighborhoods, there exists a good seed `(A₀, C₀)` such that EVERY vertex outside
`A₀ ∪ C₀` is complete to `B₀ = N(A₀)` or complete to `D₀ = N(C₀)`. -/
private lemma exists_complete_goodSeed {X Y : Type*} [Finite X] [Fintype Y]
    {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph bipartitePath7 G)
    (hnoiso : ∀ x : X, ∃ y : Y, G.Adj x y)
    {u₀ v₀ : X} (hdisj0 : ∀ y : Y, ¬(G.Adj u₀ y ∧ G.Adj v₀ y)) :
    ∃ A₀ C₀ : Finset X, IsGoodSeed G A₀ C₀ ∧
      ∀ x : X, x ∉ A₀ → x ∉ C₀ →
        (∀ b ∈ nhdX G A₀, G.Adj x b) ∨ (∀ d ∈ nhdX G C₀, G.Adj x d) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have hdisj_uv : Disjoint (nhdX G {u₀}) (nhdX G {v₀}) :=
    Finset.disjoint_left.mpr fun y h1 h2 ↦ by
      obtain ⟨a, ha, hay⟩ := mem_nhdX.mp h1
      obtain ⟨c, hc, hcy⟩ := mem_nhdX.mp h2
      rw [Finset.mem_singleton] at ha hc; subst ha; subst hc
      exact hdisj0 y ⟨hay, hcy⟩
  have hconn_u₀ : (G.induce (({u₀} : Finset X) : Set X)
      (nhdX G {u₀} : Set Y)).toSimpleGraph.Connected := by
    let Gu := (G.induce (({u₀} : Finset X) : Set X) (nhdX G {u₀} : Set Y)).toSimpleGraph
    have : Nonempty ((({u₀} : Finset X) : Set X) ⊕ (nhdX G {u₀} : Set Y)) :=
      ⟨Sum.inl ⟨u₀, Finset.mem_singleton_self u₀⟩⟩
    have hto : ∀ w : (({u₀} : Finset X) : Set X) ⊕ (nhdX G {u₀} : Set Y),
        Gu.Reachable w (Sum.inl ⟨u₀, Finset.mem_singleton_self u₀⟩) := by
      rintro (⟨a, ha⟩ | ⟨y, hy⟩)
      · have hau : a = u₀ := Finset.mem_singleton.mp ha
        subst hau; exact .refl _
      · obtain ⟨a, ha, hay⟩ := mem_nhdX.mp hy
        have hau : a = u₀ := Finset.mem_singleton.mp ha
        subst hau; exact SimpleGraph.Adj.reachable hay
    exact ⟨fun u v ↦ (hto u).trans (hto v).symm⟩
  obtain ⟨A_init, C_init, _, _, hinit⟩ := exists_goodSeed_extend hnoiso {u₀} {v₀}
    (Finset.singleton_nonempty u₀) (Finset.singleton_nonempty v₀) hdisj_uv hconn_u₀
  let S : Finset (Finset X × Finset X) :=
    Finset.univ.filter fun p : Finset X × Finset X ↦ IsGoodSeed G p.1 p.2
  have hSne : S.Nonempty := ⟨(A_init, C_init), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinit⟩⟩
  obtain ⟨⟨A₀, C₀⟩, hmemS, hmax⟩ := S.exists_max_image (fun p ↦ (p.1 ∪ p.2).card) hSne
  obtain ⟨hAne, hCne, hdisjAC, hdisjBD, hconnA, htouch⟩ := (Finset.mem_filter.mp hmemS).2
  refine ⟨A₀, C₀, ⟨hAne, hCne, hdisjAC, hdisjBD, hconnA, htouch⟩, fun x₀ hxA hxC ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨b₂, hb₂, hxb₂⟩, ⟨d₂, hd₂, hxd₂⟩⟩ := hnot
  obtain ⟨⟨b₁, hb₁, hxb₁⟩, ⟨_, _, _⟩⟩ := htouch x₀ hxA hxC
  obtain ⟨a₀, ha₀A, b₁', hb₁'B, b₂', hb₂'B, ha₀b₁, ha₀b₂, hxb₁', hxb₂'⟩ :=
    exists_adj_notAdj_pair_of_connected hconnA hb₁ hb₂ hxb₁ hxb₂
  let HC := (G.induce (C₀ : Set X) (nhdX G C₀ : Set Y)).toSimpleGraph
  let K := HC.connectedComponentMk (Sum.inr ⟨d₂, hd₂⟩)
  let A₀' : Finset X := C₀.filter fun c ↦ ∃ hc : c ∈ C₀, Sum.inl ⟨c, hc⟩ ∈ K.supp
  let B₀' : Finset Y := (nhdX G C₀).filter fun d ↦
    ∃ hd : d ∈ nhdX G C₀, Sum.inr ⟨d, hd⟩ ∈ K.supp
  have hA₀'sub : A₀' ⊆ C₀ := Finset.filter_subset _ _
  have hB₀'eq : nhdX G A₀' = B₀' := by
    ext y
    rw [mem_nhdX]
    simp only [B₀', Finset.mem_filter, A₀']
    constructor
    · rintro ⟨c, ⟨hcC, _, hcK⟩, hcy⟩
      have hyD : y ∈ nhdX G C₀ := mem_nhdX.mpr ⟨c, hcC, hcy⟩
      refine ⟨hyD, hyD, ?_⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hcK ⊢
      have hadj : HC.Adj (Sum.inr ⟨y, hyD⟩) (Sum.inl ⟨c, hcC⟩) := hcy
      exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hcK
    · rintro ⟨hyD, _, hyK⟩
      obtain ⟨c, hcC, hcy⟩ := mem_nhdX.mp hyD
      refine ⟨c, ⟨hcC, hcC, ?_⟩, hcy⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hyK ⊢
      have hadj : HC.Adj (Sum.inl ⟨c, hcC⟩) (Sum.inr ⟨y, hyD⟩) := hcy
      exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hyK
  have hd₂B' : d₂ ∈ B₀' := Finset.mem_filter.mpr ⟨hd₂, hd₂, by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]⟩
  have hA₀'ne : A₀'.Nonempty := by
    obtain ⟨c, hc, _⟩ := mem_nhdX.mp (hB₀'eq.symm ▸ hd₂B')
    exact ⟨c, hc⟩
  have hconnA' : (G.induce (A₀' : Set X) (nhdX G A₀' : Set Y)).toSimpleGraph.Connected := by
    let GA' := (G.induce (A₀' : Set X) (nhdX G A₀' : Set Y)).toSimpleGraph
    have : Nonempty ((A₀' : Set X) ⊕ (nhdX G A₀' : Set Y)) :=
      ⟨Sum.inr ⟨d₂, hB₀'eq.symm ▸ hd₂B'⟩⟩
    let liftVert (u : (C₀ : Set X) ⊕ (nhdX G C₀ : Set Y)) (hu : u ∈ K.supp) :
        (A₀' : Set X) ⊕ (nhdX G A₀' : Set Y) :=
      match u with
      | Sum.inl ⟨x, hx⟩ => Sum.inl ⟨x, Finset.mem_filter.mpr ⟨hx, hx, hu⟩⟩
      | Sum.inr ⟨y, hy⟩ => Sum.inr ⟨y, hB₀'eq.symm ▸ Finset.mem_filter.mpr ⟨hy, hy, hu⟩⟩
    have liftWalk : ∀ {u v : (C₀ : Set X) ⊕ (nhdX G C₀ : Set Y)} (p : HC.Walk u v)
        (hu : u ∈ K.supp) (hv : v ∈ K.supp),
        GA'.Reachable (liftVert u hu) (liftVert v hv) := by
      intro u v p
      induction p with
      | nil => intro hu hv; exact .refl _
      | @cons u₁ u₂ v hadj rest ih =>
        intro hu₁ hv
        have hu₂ : u₂ ∈ K.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu₁ ⊢
          exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans hu₁
        have hadj' : GA'.Adj (liftVert u₁ hu₁) (liftVert u₂ hu₂) := by
          rcases u₁ with ⟨x₁, hx₁⟩ | ⟨y₁, hy₁⟩ <;> rcases u₂ with ⟨x₂, hx₂⟩ | ⟨y₂, hy₂⟩ <;>
            exact hadj
        exact hadj'.reachable.trans (ih hu₂ hv)
    have hreach : ∀ w : (A₀' : Set X) ⊕ (nhdX G A₀' : Set Y),
        GA'.Reachable w (Sum.inr ⟨d₂, hB₀'eq.symm ▸ hd₂B'⟩) := by
      rintro (⟨c, hc⟩ | ⟨d, hd⟩)
      · obtain ⟨hcC, hcK⟩ := (Finset.mem_filter.mp hc).2
        have hr : HC.Reachable (Sum.inl ⟨c, hcC⟩) (Sum.inr ⟨d₂, hd₂⟩) := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hcK
          exact SimpleGraph.ConnectedComponent.exact hcK
        obtain ⟨p⟩ := hr
        exact liftWalk p hcK (by rw [SimpleGraph.ConnectedComponent.mem_supp_iff])
      · obtain ⟨hdD, hdK⟩ := (Finset.mem_filter.mp (hB₀'eq ▸ hd)).2
        have hr : HC.Reachable (Sum.inr ⟨d, hdD⟩) (Sum.inr ⟨d₂, hd₂⟩) := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hdK
          exact SimpleGraph.ConnectedComponent.exact hdK
        obtain ⟨p⟩ := hr
        exact liftWalk p hdK (by rw [SimpleGraph.ConnectedComponent.mem_supp_iff])
    exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩
  have hx₀_noB' : ∀ d ∈ nhdX G A₀', ¬G.Adj x₀ d := by
    intro d hd hxd
    obtain ⟨c₀, hc₀A', d₁', hd₁'B', d₂', hd₂'B', hc₀d₁, hc₀d₂, hxd₁', hxd₂'⟩ :=
      exists_adj_notAdj_pair_of_connected hconnA' hd (hB₀'eq.symm ▸ hd₂B') hxd hxd₂
    have hd₁'D : d₁' ∈ nhdX G C₀ := (Finset.mem_filter.mp (hB₀'eq ▸ hd₁'B')).1
    have hd₂'D : d₂' ∈ nhdX G C₀ := (Finset.mem_filter.mp (hB₀'eq ▸ hd₂'B')).1
    have hc₀C : c₀ ∈ C₀ := hA₀'sub hc₀A'
    have hno_a₀d₁ : ¬G.Adj a₀ d₁' := fun h ↦
      Finset.disjoint_left.mp hdisjBD (mem_nhdX.mpr ⟨a₀, ha₀A, h⟩) hd₁'D
    have hno_a₀d₂ : ¬G.Adj a₀ d₂' := fun h ↦
      Finset.disjoint_left.mp hdisjBD (mem_nhdX.mpr ⟨a₀, ha₀A, h⟩) hd₂'D
    have hno_c₀b₁ : ¬G.Adj c₀ b₁' := fun h ↦
      Finset.disjoint_left.mp hdisjBD hb₁'B (mem_nhdX.mpr ⟨c₀, hc₀C, h⟩)
    have hno_c₀b₂ : ¬G.Adj c₀ b₂' := fun h ↦
      Finset.disjoint_left.mp hdisjBD hb₂'B (mem_nhdX.mpr ⟨c₀, hc₀C, h⟩)
    exact hfree (hasP7_right (y0 := b₂') (y1 := b₁') (y2 := d₁') (y3 := d₂')
      (x0 := a₀) (x1 := x₀) (x2 := c₀)
      ha₀b₂ ha₀b₁ hno_a₀d₁ hno_a₀d₂
      hxb₂' hxb₁' hxd₁' hxd₂'
      hno_c₀b₂ hno_c₀b₁ hc₀d₁ hc₀d₂)
  let C₀' : Finset X := insert x₀ (A₀ ∪ (C₀ \ A₀'))
  have hdisjN' : Disjoint (nhdX G A₀') (nhdX G C₀') :=
    Finset.disjoint_left.mpr fun y hy1 hy2 ↦ by
      have hyD : y ∈ nhdX G C₀ := (Finset.mem_filter.mp (hB₀'eq ▸ hy1)).1
      have hyK : Sum.inr ⟨y, hyD⟩ ∈ K.supp := (Finset.mem_filter.mp (hB₀'eq ▸ hy1)).2.2
      obtain ⟨z, hzC', hzy⟩ := mem_nhdX.mp hy2
      rcases Finset.mem_insert.mp hzC' with rfl | hzU
      · exact hx₀_noB' y hy1 hzy
      · rcases Finset.mem_union.mp hzU with hzA | hzS
        · exact Finset.disjoint_left.mp hdisjBD (mem_nhdX.mpr ⟨z, hzA, hzy⟩) hyD
        · obtain ⟨hzC, hznotA'⟩ := Finset.mem_sdiff.mp hzS
          have hzK : Sum.inl ⟨z, hzC⟩ ∈ K.supp := by
            rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hyK ⊢
            have hadj : HC.Adj (Sum.inl ⟨z, hzC⟩) (Sum.inr ⟨y, hyD⟩) := hzy
            exact (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hyK
          exact hznotA' (Finset.mem_filter.mpr ⟨hzC, hzC, hzK⟩)
  obtain ⟨A'', C'', hA''sub, hC''sub, hgs''⟩ :=
    exists_goodSeed_extend hnoiso A₀' C₀' hA₀'ne (Finset.insert_nonempty x₀ _) hdisjN' hconnA'
  have hsub_u : insert x₀ (A₀ ∪ C₀) ⊆ A'' ∪ C'' := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hzU
    · exact Finset.mem_union_right _ (hC''sub (Finset.mem_insert_self z _))
    · rcases Finset.mem_union.mp hzU with hzA | hzC
      · exact Finset.mem_union_right _
          (hC''sub (Finset.mem_insert_of_mem (Finset.mem_union_left _ hzA)))
      · by_cases hzA' : z ∈ A₀'
        · exact Finset.mem_union_left _ (hA''sub hzA')
        · exact Finset.mem_union_right _ (hC''sub (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzC, hzA'⟩))))
  have hlt : (A₀ ∪ C₀).card < (A'' ∪ C'').card := by
    have h1 := Finset.card_le_card hsub_u
    rw [Finset.card_insert_of_notMem (by simp [hxA, hxC])] at h1
    omega
  have hle := hmax (A'', C'') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgs''⟩)
  dsimp only at hle
  omega

/-! ### 4. Iterative Layer Construction of a Side Chain Decomposition -/

private lemma pairwise_disj_snoc {α : Type*} {m : ℕ} (F : Fin m → Finset α) (Fm : Finset α)
    (hdisj : Pairwise fun i j ↦ Disjoint (F i) (F j))
    (hnew : ∀ i : Fin m, Disjoint (F i) Fm) :
    Pairwise fun i j : Fin (m + 1) ↦
      Disjoint (if h : i.1 < m then F ⟨i.1, h⟩ else Fm)
        (if h : j.1 < m then F ⟨j.1, h⟩ else Fm) := by
  intro i j hne
  split_ifs with hi hj hj
  · exact hdisj fun h ↦ hne (Fin.ext (Fin.mk.inj h))
  · exact hnew ⟨i.1, hi⟩
  · exact (hnew ⟨j.1, hj⟩).symm
  · exact (hne (Fin.ext (by have := i.2; have := j.2; omega))).elim

private lemma disj_snoc_cross {α : Type*} {m : ℕ} (F G : Fin m → Finset α) (Fm Gm : Finset α)
    (hFG : ∀ i j, Disjoint (F i) (G j)) (hFGm : ∀ i, Disjoint (F i) Gm)
    (hFmG : ∀ j, Disjoint Fm (G j)) (hFmGm : Disjoint Fm Gm) :
    ∀ i j : Fin (m + 1),
      Disjoint (if h : i.1 < m then F ⟨i.1, h⟩ else Fm)
        (if h : j.1 < m then G ⟨j.1, h⟩ else Gm) := by
  intro i j
  split_ifs with hi hj hj
  · exact hFG ⟨i.1, hi⟩ ⟨j.1, hj⟩
  · exact hFGm ⟨i.1, hi⟩
  · exact hFmG ⟨j.1, hj⟩
  · exact hFmGm

/-- Invariant of a partial prefix of `m ≥ 1` full layers `(A, B, C, D)` of a side chain
decomposition. -/
private structure ChainPrefix {X Y : Type*} (G : ColoredBipartiteGraph X Y) (m : ℕ) where
  hm : 1 ≤ m
  A : Fin m → Finset X
  B : Fin m → Finset Y
  C : Fin m → Finset X
  D : Fin m → Finset Y
  disjA : Pairwise fun i j ↦ Disjoint (A i) (A j)
  disjC : Pairwise fun i j ↦ Disjoint (C i) (C j)
  disjAC : ∀ i j, Disjoint (A i) (C j)
  disjB : Pairwise fun i j ↦ Disjoint (B i) (B j)
  disjD : Pairwise fun i j ↦ Disjoint (D i) (D j)
  disjBD : ∀ i j, Disjoint (B i) (D j)
  nonempty : ∀ i, (A i).Nonempty ∧ (B i).Nonempty ∧ (C i).Nonempty ∧ (D i).Nonempty
  b2B : ∀ i, ∀ y ∈ B i, ∃ x ∈ A i, G.Adj x y
  b2D : ∀ i, ∀ y ∈ D i, ∃ x ∈ C i, G.Adj x y
  b3 : ∀ (i prev : Fin m), prev.1 + 1 = i.1 →
    (∀ x ∈ A i, ∃ y ∈ B prev, ¬G.Adj x y) ∧ (∀ x ∈ C i, ∃ y ∈ D prev, ¬G.Adj x y)
  b4lt : ∀ i j : Fin m, i < j →
    (∀ x ∈ A i, ∀ y ∈ B j, ¬G.Adj x y) ∧ (∀ x ∈ C i, ∀ y ∈ D j, ¬G.Adj x y)
  b4gt : ∀ i j : Fin m, j.1 + 1 < i.1 →
    (∀ x ∈ A i, ∀ y ∈ B j, G.Adj x y) ∧ (∀ x ∈ C i, ∀ y ∈ D j, G.Adj x y)
  b5gt : ∀ i j : Fin m, j < i →
    (∀ x ∈ A i, ∀ y ∈ D j, G.Adj x y) ∧ (∀ x ∈ C i, ∀ y ∈ B j, G.Adj x y)
  b5le : ∀ i j : Fin m, i ≤ j →
    (∀ x ∈ A i, ∀ y ∈ D j, ¬G.Adj x y) ∧ (∀ x ∈ C i, ∀ y ∈ B j, ¬G.Adj x y)
  remX : Finset X
  remY : Finset Y
  covX : ∀ x : X, x ∈ remX ↔ (∀ i, x ∉ A i) ∧ (∀ i, x ∉ C i)
  covY : ∀ y : Y, y ∈ remY ↔ (∀ i, y ∉ B i) ∧ (∀ i, y ∉ D i)
  no_edge_remY : ∀ i, (∀ x ∈ A i, ∀ y ∈ remY, ¬G.Adj x y) ∧ (∀ x ∈ C i, ∀ y ∈ remY, ¬G.Adj x y)
  remX_old : ∀ x ∈ remX, ∀ j : Fin m, j.1 + 1 < m →
    (∀ y ∈ B j, G.Adj x y) ∧ (∀ y ∈ D j, G.Adj x y)
  remX_last : ∀ x ∈ remX,
    (∀ y ∈ B ⟨m - 1, by omega⟩, G.Adj x y) ∨ (∀ y ∈ D ⟨m - 1, by omega⟩, G.Adj x y)

/-- Append one final layer `(Am, Bm, Cm, Dm)` to a `ChainPrefix` to produce a full
`HasSideChainDecomposition (m + 1)`. -/
private lemma hasSideChainDecomposition_of_finish {X Y : Type*} {G : ColoredBipartiteGraph X Y}
    {m : ℕ} (P : ChainPrefix G m) (Am Cm : Finset X) (Bm Dm : Finset Y)
    (hdisjX : Disjoint Am Cm) (hdisjY : Disjoint Bm Dm)
    (hpartX : ∀ x : X, x ∈ P.remX ↔ x ∈ Am ∨ x ∈ Cm)
    (hpartY : ∀ y : Y, y ∈ P.remY ↔ y ∈ Bm ∨ y ∈ Dm)
    (hne : Am.Nonempty ∨ Bm.Nonempty ∨ Cm.Nonempty ∨ Dm.Nonempty)
    (hb2B : ∀ y ∈ Bm, ∃ x ∈ Am, G.Adj x y)
    (hb2D : ∀ y ∈ Dm, ∃ x ∈ Cm, G.Adj x y)
    (hAmD : ∀ x ∈ Am, ∀ y ∈ P.D ⟨m - 1, by have := P.hm; omega⟩, G.Adj x y)
    (hCmB : ∀ x ∈ Cm, ∀ y ∈ P.B ⟨m - 1, by have := P.hm; omega⟩, G.Adj x y)
    (hAmDm : ∀ x ∈ Am, ∀ y ∈ Dm, ¬G.Adj x y)
    (hCmBm : ∀ x ∈ Cm, ∀ y ∈ Bm, ¬G.Adj x y) :
    G.HasSideChainDecomposition (m + 1) := by
  let extA (i : Fin (m + 1)) : Finset X := if h : i.1 < m then P.A ⟨i.1, h⟩ else Am
  let extC (i : Fin (m + 1)) : Finset X := if h : i.1 < m then P.C ⟨i.1, h⟩ else Cm
  let extB (i : Fin (m + 1)) : Finset Y := if h : i.1 < m then P.B ⟨i.1, h⟩ else Bm
  let extD (i : Fin (m + 1)) : Finset Y := if h : i.1 < m then P.D ⟨i.1, h⟩ else Dm
  have hAm_rem : ∀ x ∈ Am, x ∈ P.remX := fun x hx ↦ (hpartX x).mpr (Or.inl hx)
  have hCm_rem : ∀ x ∈ Cm, x ∈ P.remX := fun x hx ↦ (hpartX x).mpr (Or.inr hx)
  have hBm_rem : ∀ y ∈ Bm, y ∈ P.remY := fun y hy ↦ (hpartY y).mpr (Or.inl hy)
  have hDm_rem : ∀ y ∈ Dm, y ∈ P.remY := fun y hy ↦ (hpartY y).mpr (Or.inr hy)
  have hA_Am : ∀ i, Disjoint (P.A i) Am := fun i ↦
    Finset.disjoint_left.mpr fun x h1 h2 ↦ ((P.covX x).mp (hAm_rem x h2)).1 i h1
  have hC_Cm : ∀ i, Disjoint (P.C i) Cm := fun i ↦
    Finset.disjoint_left.mpr fun x h1 h2 ↦ ((P.covX x).mp (hCm_rem x h2)).2 i h1
  have hA_Cm : ∀ i, Disjoint (P.A i) Cm := fun i ↦
    Finset.disjoint_left.mpr fun x h1 h2 ↦ ((P.covX x).mp (hCm_rem x h2)).1 i h1
  have hAm_C : ∀ j, Disjoint Am (P.C j) := fun j ↦
    Finset.disjoint_left.mpr fun x h1 h2 ↦ ((P.covX x).mp (hAm_rem x h1)).2 j h2
  have hB_Bm : ∀ i, Disjoint (P.B i) Bm := fun i ↦
    Finset.disjoint_left.mpr fun y h1 h2 ↦ ((P.covY y).mp (hBm_rem y h2)).1 i h1
  have hD_Dm : ∀ i, Disjoint (P.D i) Dm := fun i ↦
    Finset.disjoint_left.mpr fun y h1 h2 ↦ ((P.covY y).mp (hDm_rem y h2)).2 i h1
  have hB_Dm : ∀ i, Disjoint (P.B i) Dm := fun i ↦
    Finset.disjoint_left.mpr fun y h1 h2 ↦ ((P.covY y).mp (hDm_rem y h2)).1 i h1
  have hBm_D : ∀ j, Disjoint Bm (P.D j) := fun j ↦
    Finset.disjoint_left.mpr fun y h1 h2 ↦ ((P.covY y).mp (hBm_rem y h1)).2 j h2
  refine ⟨fun i ↦ (extA i : Set X), fun i ↦ (extC i : Set X),
    fun i ↦ (extB i : Set Y), fun i ↦ (extD i : Set Y),
    ?_, fun i j h ↦ Finset.disjoint_coe.mpr (pairwise_disj_snoc P.A Am P.disjA hA_Am h),
    fun i j h ↦ Finset.disjoint_coe.mpr (pairwise_disj_snoc P.C Cm P.disjC hC_Cm h),
    fun i j ↦ Finset.disjoint_coe.mpr
      (disj_snoc_cross P.A P.C Am Cm P.disjAC hA_Cm hAm_C hdisjX i j),
    ?_, fun i j h ↦ Finset.disjoint_coe.mpr (pairwise_disj_snoc P.B Bm P.disjB hB_Bm h),
    fun i j h ↦ Finset.disjoint_coe.mpr (pairwise_disj_snoc P.D Dm P.disjD hD_Dm h),
    fun i j ↦ Finset.disjoint_coe.mpr
      (disj_snoc_cross P.B P.D Bm Dm P.disjBD hB_Dm hBm_D hdisjY i j),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hr : x ∈ P.remX
    · rcases (hpartX x).mp hr with hA | hC
      · exact Or.inl ⟨Fin.last m, by simp [extA, hA]⟩
      · exact Or.inr ⟨Fin.last m, by simp [extC, hC]⟩
    · have hnot := mt (P.covX x).mpr hr; push Not at hnot
      by_cases hA : ∃ i, x ∈ P.A i
      · obtain ⟨i, hi⟩ := hA; exact Or.inl ⟨i.castSucc, by simp [extA, i.2, hi]⟩
      · push Not at hA; obtain ⟨i, hi⟩ := hnot hA
        exact Or.inr ⟨i.castSucc, by simp [extC, i.2, hi]⟩
  · intro y
    by_cases hr : y ∈ P.remY
    · rcases (hpartY y).mp hr with hB | hD
      · exact Or.inl ⟨Fin.last m, by simp [extB, hB]⟩
      · exact Or.inr ⟨Fin.last m, by simp [extD, hD]⟩
    · have hnot := mt (P.covY y).mpr hr; push Not at hnot
      by_cases hB : ∃ i, y ∈ P.B i
      · obtain ⟨i, hi⟩ := hB; exact Or.inl ⟨i.castSucc, by simp [extB, i.2, hi]⟩
      · push Not at hB; obtain ⟨i, hi⟩ := hnot hB
        exact Or.inr ⟨i.castSucc, by simp [extD, i.2, hi]⟩
  · intro i hi
    have him : i.1 < m := by omega
    simp only [extA, extB, extC, extD, him, ↓reduceDIte, Finset.coe_nonempty]
    exact P.nonempty ⟨i.1, him⟩
  · intro i hi
    have hnot : ¬i.1 < m := by omega
    simp only [extA, extB, extC, extD, hnot, ↓reduceDIte, Finset.coe_nonempty]
    exact hne
  · intro i y hy
    simp only [Finset.mem_coe, extB] at hy; simp only [Finset.mem_coe, extA]
    split_ifs at hy ⊢ with hi
    · exact P.b2B ⟨i.1, hi⟩ y hy
    · exact hb2B y hy
  · intro i y hy
    simp only [Finset.mem_coe, extD] at hy; simp only [Finset.mem_coe, extC]
    split_ifs at hy ⊢ with hi
    · exact P.b2D ⟨i.1, hi⟩ y hy
    · exact hb2D y hy
  · intro i prev hprev hi
    have him : i.1 < m := by omega
    have hpm : prev.1 < m := by omega
    simp only [Finset.mem_coe, extA, extB, extC, extD, him, hpm, ↓reduceDIte]
    exact P.b3 ⟨i.1, him⟩ ⟨prev.1, hpm⟩ hprev
  · intro i j hij
    have him : i.1 < m := by have := j.2; omega
    simp only [Finset.mem_coe, extA, extC, him, ↓reduceDIte, extB, extD]
    split_ifs with hjm
    · exact P.b4lt ⟨i.1, him⟩ ⟨j.1, hjm⟩ hij
    · exact ⟨fun x hx y hy ↦ (P.no_edge_remY ⟨i.1, him⟩).1 x hx y (hBm_rem y hy),
        fun x hx y hy ↦ (P.no_edge_remY ⟨i.1, him⟩).2 x hx y (hDm_rem y hy)⟩
  · intro i j hji
    have hjm : j.1 < m := by have := i.2; omega
    simp only [Finset.mem_coe, extB, extD, hjm, ↓reduceDIte, extA, extC]
    split_ifs with him
    · exact P.b4gt ⟨i.1, him⟩ ⟨j.1, hjm⟩ hji
    · have hjlt : j.1 + 1 < m := by have := i.2; omega
      exact ⟨fun x hx y hy ↦ (P.remX_old x (hAm_rem x hx) ⟨j.1, hjm⟩ hjlt).1 y hy,
        fun x hx y hy ↦ (P.remX_old x (hCm_rem x hx) ⟨j.1, hjm⟩ hjlt).2 y hy⟩
  · intro i j hji
    have hjm : j.1 < m := by have := i.2; omega
    simp only [Finset.mem_coe, extB, extD, hjm, ↓reduceDIte, extA, extC]
    split_ifs with him
    · exact P.b5gt ⟨i.1, him⟩ ⟨j.1, hjm⟩ hji
    · by_cases hjlast : j.1 + 1 < m
      · exact ⟨fun x hx y hy ↦ (P.remX_old x (hAm_rem x hx) ⟨j.1, hjm⟩ hjlast).2 y hy,
          fun x hx y hy ↦ (P.remX_old x (hCm_rem x hx) ⟨j.1, hjm⟩ hjlast).1 y hy⟩
      · have hjeq : (⟨j.1, hjm⟩ : Fin m) = ⟨m - 1, by have := P.hm; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hjeq]; exact ⟨hAmD, hCmB⟩
  · intro i j hij
    simp only [Finset.mem_coe, extA, extC, extB, extD]
    split_ifs with him hjm hjm
    · exact P.b5le ⟨i.1, him⟩ ⟨j.1, hjm⟩ hij
    · exact ⟨fun x hx y hy ↦ (P.no_edge_remY ⟨i.1, him⟩).1 x hx y (hDm_rem y hy),
        fun x hx y hy ↦ (P.no_edge_remY ⟨i.1, him⟩).2 x hx y (hBm_rem y hy)⟩
    · exfalso; exact him (lt_of_le_of_lt hij hjm)
    · exact ⟨hAmDm, hCmBm⟩

/-- Extend a `ChainPrefix G m` (with `P.remX.Nonempty ∨ P.remY.Nonempty`) into a complete
`HasSideChainDecomposition k` with `2 ≤ k` by strong induction on `P.remX.card`. -/
private lemma hasSideChainDecomposition_of_prefix {X Y : Type*} [Nonempty X]
    {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph bipartitePath7 G)
    (hconn : G.toSimpleGraph.Connected) :
    ∀ (r : ℕ) (m : ℕ) (P : ChainPrefix G m), P.remX.card = r →
      (P.remX.Nonempty ∨ P.remY.Nonempty) →
      ∃ k : ℕ, 2 ≤ k ∧ G.HasSideChainDecomposition k := by
  classical
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro m P hr hne_rem
    have hm1 := P.hm
    let last : Fin m := ⟨m - 1, by omega⟩
    let prevB := P.B last
    let prevD := P.D last
    let Am : Finset X := P.remX.filter fun x ↦
      (∀ y ∈ prevD, G.Adj x y) ∧ ∃ y ∈ prevB, ¬G.Adj x y
    let Cm : Finset X := P.remX.filter fun x ↦
      (∀ y ∈ prevB, G.Adj x y) ∧ ∃ y ∈ prevD, ¬G.Adj x y
    let both : Finset X := P.remX.filter fun x ↦
      (∀ y ∈ prevB, G.Adj x y) ∧ (∀ y ∈ prevD, G.Adj x y)
    have hdisj_AC : Disjoint Am Cm := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      obtain ⟨_, _, b, hb, hnb⟩ := Finset.mem_filter.mp h1
      exact hnb ((Finset.mem_filter.mp h2).2.1 b hb)
    have hdisj_Ab : Disjoint Am both := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      obtain ⟨_, _, b, hb, hnb⟩ := Finset.mem_filter.mp h1
      exact hnb ((Finset.mem_filter.mp h2).2.1 b hb)
    have hdisj_Cb : Disjoint Cm both := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      obtain ⟨_, _, d, hd, hnd⟩ := Finset.mem_filter.mp h1
      exact hnd ((Finset.mem_filter.mp h2).2.2 d hd)
    have hremX_split : ∀ x ∈ P.remX, x ∈ Am ∨ x ∈ Cm ∨ x ∈ both := fun x hx ↦ by
      by_cases hB : ∀ y ∈ prevB, G.Adj x y
      · by_cases hD : ∀ y ∈ prevD, G.Adj x y
        · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hx, hB, hD⟩))
        · push Not at hD
          exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hx, hB, hD⟩))
      · have hD : ∀ y ∈ prevD, G.Adj x y := (P.remX_last x hx).resolve_left hB
        push Not at hB
        exact Or.inl (Finset.mem_filter.mpr ⟨hx, hD, hB⟩)
    let Bm : Finset Y := P.remY.filter fun y ↦ ∃ x ∈ Am, G.Adj x y
    let Dm : Finset Y := P.remY.filter fun y ↦ ∃ x ∈ Cm, G.Adj x y
    have hdisj_BD : Disjoint Bm Dm := Finset.disjoint_left.mpr fun y hyB hyD ↦ by
      obtain ⟨hyR, ai, hai, haiy⟩ := Finset.mem_filter.mp hyB
      obtain ⟨_, ci, hci, hciy⟩ := Finset.mem_filter.mp hyD
      obtain ⟨_, haiD, b, hb, haib⟩ := Finset.mem_filter.mp hai
      obtain ⟨_, hciB, d, hd, hcid⟩ := Finset.mem_filter.mp hci
      obtain ⟨a0, ha0, ha0b⟩ := P.b2B last b hb
      obtain ⟨c0, hc0, hc0d⟩ := P.b2D last d hd
      exact hfree (hasP7_left (x0 := a0) (x1 := ci) (x2 := ai) (x3 := c0)
        (y0 := b) (y1 := y) (y2 := d)
        ha0b ((P.no_edge_remY last).1 a0 ha0 y hyR)
        ((P.b5le last last le_rfl).1 a0 ha0 d hd)
        (hciB b hb) hciy hcid
        haib haiy (haiD d hd)
        ((P.b5le last last le_rfl).2 c0 hc0 b hb)
        ((P.no_edge_remY last).2 c0 hc0 y hyR) hc0d)
    let remY' : Finset Y := P.remY \ (Bm ∪ Dm)
    have hremY'_nhd : ∀ y ∈ remY', ∃ x ∈ both, G.Adj x y := fun y hy ↦ by
      obtain ⟨hyR, hynot⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨x, hxy⟩ := exists_adj_left_of_connected hconn y
      have hxR : x ∈ P.remX := (P.covX x).mpr
        ⟨fun i hxA ↦ (P.no_edge_remY i).1 x hxA y hyR hxy,
         fun i hxC ↦ (P.no_edge_remY i).2 x hxC y hyR hxy⟩
      rcases hremX_split x hxR with hxA | hxC | hxB
      · exact (hynot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hyR, x, hxA, hxy⟩))).elim
      · exact (hynot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyR, x, hxC, hxy⟩))).elim
      · exact ⟨x, hxB, hxy⟩
    by_cases hdone : both = ∅ ∧ remY' = ∅
    · refine ⟨m + 1, by omega, hasSideChainDecomposition_of_finish P Am Cm Bm Dm hdisj_AC
        hdisj_BD ?_ ?_ ?_ (fun _ hy ↦ (Finset.mem_filter.mp hy).2)
        (fun _ hy ↦ (Finset.mem_filter.mp hy).2)
        (fun _ hx y hy ↦ (Finset.mem_filter.mp hx).2.1 y hy)
        (fun _ hx y hy ↦ (Finset.mem_filter.mp hx).2.1 y hy)
        (fun x hx y hy hxy ↦ Finset.disjoint_left.mp hdisj_BD
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, x, hx, hxy⟩) hy)
        (fun x hx y hy hxy ↦ Finset.disjoint_left.mp hdisj_BD hy
          (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, x, hx, hxy⟩))⟩
      · intro x; refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun h ↦ (Finset.mem_filter.mp h).1)
          (fun h ↦ (Finset.mem_filter.mp h).1)⟩
        rcases hremX_split x hx with hA | hC | hB
        · exact Or.inl hA
        · exact Or.inr hC
        · rw [hdone.1] at hB; exact False.elim (Finset.notMem_empty x hB)
      · intro y; refine ⟨fun hy ↦ ?_, fun h ↦ h.elim (fun h ↦ (Finset.mem_filter.mp h).1)
          (fun h ↦ (Finset.mem_filter.mp h).1)⟩
        by_contra hnot; push Not at hnot
        have hy' : y ∈ remY' := Finset.mem_sdiff.mpr ⟨hy, by simp [hnot]⟩
        rw [hdone.2] at hy'; exact Finset.notMem_empty y hy'
      · rcases hne_rem with ⟨x, hx⟩ | ⟨y, hy⟩
        · rcases hremX_split x hx with hA | hC | hB
          · exact Or.inl ⟨x, hA⟩
          · exact Or.inr (Or.inr (Or.inl ⟨x, hC⟩))
          · rw [hdone.1] at hB; exact False.elim (Finset.notMem_empty x hB)
        · by_cases hyB : y ∈ Bm
          · exact Or.inr (Or.inl ⟨y, hyB⟩)
          · by_cases hyD : y ∈ Dm
            · exact Or.inr (Or.inr (Or.inr ⟨y, hyD⟩))
            · have hy' : y ∈ remY' := Finset.mem_sdiff.mpr ⟨hy, by simp [hyB, hyD]⟩
              rw [hdone.2] at hy'; exact False.elim (Finset.notMem_empty y hy')
    · by_cases hDm_emp : Dm = ∅
      · refine ⟨m + 1, by omega, hasSideChainDecomposition_of_finish P (Am ∪ both) Cm P.remY ∅
          (Finset.disjoint_union_left.mpr ⟨hdisj_AC, hdisj_Cb.symm⟩) (Finset.disjoint_empty_right _)
          (fun x ↦ ⟨fun hx ↦ (hremX_split x hx).elim (fun h ↦ Or.inl (Finset.mem_union_left _ h))
              (fun h ↦ h.elim Or.inr (fun h ↦ Or.inl (Finset.mem_union_right _ h))),
            fun h ↦ h.elim (fun hU ↦ (Finset.mem_union.mp hU).elim
              (fun h ↦ (Finset.mem_filter.mp h).1) (fun h ↦ (Finset.mem_filter.mp h).1))
              (fun h ↦ (Finset.mem_filter.mp h).1)⟩)
          (fun _ ↦ by simp) ?_ ?_ (fun _ hy ↦ False.elim (Finset.notMem_empty _ hy))
          (fun x hx y hy ↦ (Finset.mem_union.mp hx).elim
            (fun h ↦ (Finset.mem_filter.mp h).2.1 y hy)
            (fun h ↦ (Finset.mem_filter.mp h).2.2 y hy))
          (fun _ hx y hy ↦ (Finset.mem_filter.mp hx).2.1 y hy)
          (fun _ _ _ hy ↦ False.elim (Finset.notMem_empty _ hy))
          (fun x hx y hy hxy ↦ by
            have : y ∈ Dm := Finset.mem_filter.mpr ⟨hy, x, hx, hxy⟩
            rw [hDm_emp] at this; exact Finset.notMem_empty y this)⟩
        · rcases hne_rem with ⟨x, hx⟩ | ⟨y, hy⟩
          · rcases hremX_split x hx with hA | hC | hB
            · exact Or.inl ⟨x, Finset.mem_union_left _ hA⟩
            · exact Or.inr (Or.inr (Or.inl ⟨x, hC⟩))
            · exact Or.inl ⟨x, Finset.mem_union_right _ hB⟩
          · exact Or.inr (Or.inl ⟨y, hy⟩)
        · intro y hy
          by_cases hyB : y ∈ Bm
          · obtain ⟨x, hxA, hxy⟩ := (Finset.mem_filter.mp hyB).2
            exact ⟨x, Finset.mem_union_left _ hxA, hxy⟩
          · obtain ⟨x, hxB, hxy⟩ :=
              hremY'_nhd y (Finset.mem_sdiff.mpr ⟨hy, by simp [hyB, hDm_emp]⟩)
            exact ⟨x, Finset.mem_union_right _ hxB, hxy⟩
      · by_cases hBm_emp : Bm = ∅
        · refine ⟨m + 1, by omega, hasSideChainDecomposition_of_finish P Am (Cm ∪ both) ∅ P.remY
            (Finset.disjoint_union_right.mpr ⟨hdisj_AC, hdisj_Ab⟩) (Finset.disjoint_empty_left _)
            (fun x ↦ ⟨fun hx ↦ (hremX_split x hx).elim Or.inl
                (fun h ↦ h.elim (fun h ↦ Or.inr (Finset.mem_union_left _ h))
                  (fun h ↦ Or.inr (Finset.mem_union_right _ h))),
              fun h ↦ h.elim (fun h ↦ (Finset.mem_filter.mp h).1)
                (fun hU ↦ (Finset.mem_union.mp hU).elim
                  (fun h ↦ (Finset.mem_filter.mp h).1) (fun h ↦ (Finset.mem_filter.mp h).1))⟩)
            (fun _ ↦ by simp) ?_ (fun _ hy ↦ False.elim (Finset.notMem_empty _ hy)) ?_
            (fun _ hx y hy ↦ (Finset.mem_filter.mp hx).2.1 y hy)
            (fun x hx y hy ↦ (Finset.mem_union.mp hx).elim
              (fun h ↦ (Finset.mem_filter.mp h).2.1 y hy)
              (fun h ↦ (Finset.mem_filter.mp h).2.1 y hy))
            (fun x hx y hy hxy ↦ by
              have : y ∈ Bm := Finset.mem_filter.mpr ⟨hy, x, hx, hxy⟩
              rw [hBm_emp] at this; exact Finset.notMem_empty y this)
            (fun _ _ _ hy ↦ False.elim (Finset.notMem_empty _ hy))⟩
          · rcases hne_rem with ⟨x, hx⟩ | ⟨y, hy⟩
            · rcases hremX_split x hx with hA | hC | hB
              · exact Or.inl ⟨x, hA⟩
              · exact Or.inr (Or.inr (Or.inl ⟨x, Finset.mem_union_left _ hC⟩))
              · exact Or.inr (Or.inr (Or.inl ⟨x, Finset.mem_union_right _ hB⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨y, hy⟩))
          · intro y hy
            by_cases hyD : y ∈ Dm
            · obtain ⟨x, hxC, hxy⟩ := (Finset.mem_filter.mp hyD).2
              exact ⟨x, Finset.mem_union_left _ hxC, hxy⟩
            · obtain ⟨x, hxB, hxy⟩ :=
                hremY'_nhd y (Finset.mem_sdiff.mpr ⟨hy, by simp [hBm_emp, hyD]⟩)
              exact ⟨x, Finset.mem_union_right _ hxB, hxy⟩
        · have hBm_ne : Bm.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBm_emp
          have hDm_ne : Dm.Nonempty := Finset.nonempty_iff_ne_empty.mpr hDm_emp
          have ⟨yb, hyb⟩ := hBm_ne
          have ⟨xa, hxa, _⟩ := (Finset.mem_filter.mp hyb).2
          have hAm_ne : Am.Nonempty := ⟨xa, hxa⟩
          have ⟨yd, hyd⟩ := hDm_ne
          have ⟨xc, hxc, _⟩ := (Finset.mem_filter.mp hyd).2
          have hCm_ne : Cm.Nonempty := ⟨xc, hxc⟩
          have hboth_comp : ∀ x ∈ both, (∀ y ∈ Bm, G.Adj x y) ∨ (∀ y ∈ Dm, G.Adj x y) := by
            intro x hx
            by_contra hnot; push Not at hnot
            obtain ⟨⟨bi, hbi, hxbi⟩, ⟨di, hdi, hxdi⟩⟩ := hnot
            obtain ⟨hbiR, ai, hai, haibi⟩ := Finset.mem_filter.mp hbi
            obtain ⟨hdiR, ci, hci, hcidi⟩ := Finset.mem_filter.mp hdi
            obtain ⟨_, haiD, b0, hb0, haib0⟩ := Finset.mem_filter.mp hai
            obtain ⟨_, hciB, d0, hd0, hcid0⟩ := Finset.mem_filter.mp hci
            obtain ⟨_, hxB0, hxD0⟩ := Finset.mem_filter.mp hx
            have haidi : ¬G.Adj ai di := fun h ↦
              Finset.disjoint_left.mp hdisj_BD (Finset.mem_filter.mpr ⟨hdiR, ai, hai, h⟩) hdi
            have hcibi : ¬G.Adj ci bi := fun h ↦
              Finset.disjoint_left.mp hdisj_BD hbi (Finset.mem_filter.mpr ⟨hbiR, ci, hci, h⟩)
            exact hfree (hasP7_right (y0 := bi) (y1 := d0) (y2 := b0) (y3 := di)
              (x0 := ai) (x1 := x) (x2 := ci)
              haibi (haiD d0 hd0) haib0 haidi
              hxbi (hxD0 d0 hd0) (hxB0 b0 hb0) hxdi
              hcibi hcid0 (hciB b0 hb0) hcidi)
          let extA (i : Fin (m + 1)) : Finset X := if h : i.1 < m then P.A ⟨i.1, h⟩ else Am
          let extB (i : Fin (m + 1)) : Finset Y := if h : i.1 < m then P.B ⟨i.1, h⟩ else Bm
          let extC (i : Fin (m + 1)) : Finset X := if h : i.1 < m then P.C ⟨i.1, h⟩ else Cm
          let extD (i : Fin (m + 1)) : Finset Y := if h : i.1 < m then P.D ⟨i.1, h⟩ else Dm
          let P' : ChainPrefix G (m + 1) :=
            { hm := by omega
              A := extA, B := extB, C := extC, D := extD
              disjA := pairwise_disj_snoc P.A Am P.disjA fun i ↦
                Finset.disjoint_left.mpr fun x h1 h2 ↦
                  ((P.covX x).mp (Finset.mem_filter.mp h2).1).1 i h1
              disjC := pairwise_disj_snoc P.C Cm P.disjC fun i ↦
                Finset.disjoint_left.mpr fun x h1 h2 ↦
                  ((P.covX x).mp (Finset.mem_filter.mp h2).1).2 i h1
              disjAC := disj_snoc_cross P.A P.C Am Cm P.disjAC
                (fun i ↦ Finset.disjoint_left.mpr fun x h1 h2 ↦
                  ((P.covX x).mp (Finset.mem_filter.mp h2).1).1 i h1)
                (fun j ↦ Finset.disjoint_left.mpr fun x h1 h2 ↦
                  ((P.covX x).mp (Finset.mem_filter.mp h1).1).2 j h2) hdisj_AC
              disjB := pairwise_disj_snoc P.B Bm P.disjB fun i ↦
                Finset.disjoint_left.mpr fun y h1 h2 ↦
                  ((P.covY y).mp (Finset.mem_filter.mp h2).1).1 i h1
              disjD := pairwise_disj_snoc P.D Dm P.disjD fun i ↦
                Finset.disjoint_left.mpr fun y h1 h2 ↦
                  ((P.covY y).mp (Finset.mem_filter.mp h2).1).2 i h1
              disjBD := disj_snoc_cross P.B P.D Bm Dm P.disjBD
                (fun i ↦ Finset.disjoint_left.mpr fun y h1 h2 ↦
                  ((P.covY y).mp (Finset.mem_filter.mp h2).1).1 i h1)
                (fun j ↦ Finset.disjoint_left.mpr fun y h1 h2 ↦
                  ((P.covY y).mp (Finset.mem_filter.mp h1).1).2 j h2) hdisj_BD
              nonempty := fun i ↦ by
                dsimp only [extA, extB, extC, extD]
                split_ifs with hi
                · exact P.nonempty ⟨i.1, hi⟩
                · exact ⟨hAm_ne, hBm_ne, hCm_ne, hDm_ne⟩
              b2B := fun i y hy ↦ by
                dsimp only [extB] at hy; dsimp only [extA]
                split_ifs at hy ⊢ with hi
                · exact P.b2B ⟨i.1, hi⟩ y hy
                · exact (Finset.mem_filter.mp hy).2
              b2D := fun i y hy ↦ by
                dsimp only [extD] at hy; dsimp only [extC]
                split_ifs at hy ⊢ with hi
                · exact P.b2D ⟨i.1, hi⟩ y hy
                · exact (Finset.mem_filter.mp hy).2
              b3 := fun i prev hprev ↦ by
                have hpm : prev.1 < m := by have := i.2; omega
                simp only [extB, extD, hpm, ↓reduceDIte, extA, extC]
                split_ifs with him
                · exact P.b3 ⟨i.1, him⟩ ⟨prev.1, hpm⟩ hprev
                · rw [show (⟨prev.1, hpm⟩ : Fin m) = last from
                    Fin.ext (by have := i.2; dsimp [last]; omega)]
                  exact ⟨fun _ hx ↦ (Finset.mem_filter.mp hx).2.2,
                    fun _ hx ↦ (Finset.mem_filter.mp hx).2.2⟩
              b4lt := fun i j hij ↦ by
                have him : i.1 < m := by have := j.2; omega
                simp only [extA, extC, him, ↓reduceDIte, extB, extD]
                split_ifs with hjm
                · exact P.b4lt ⟨i.1, him⟩ ⟨j.1, hjm⟩ hij
                · exact ⟨fun x hx y hy ↦ (P.no_edge_remY ⟨i.1, him⟩).1 x hx y
                    (Finset.mem_filter.mp hy).1,
                    fun x hx y hy ↦ (P.no_edge_remY ⟨i.1, him⟩).2 x hx y
                      (Finset.mem_filter.mp hy).1⟩
              b4gt := fun i j hji ↦ by
                have hjm : j.1 < m := by have := i.2; omega
                simp only [extB, extD, hjm, ↓reduceDIte, extA, extC]
                split_ifs with him
                · exact P.b4gt ⟨i.1, him⟩ ⟨j.1, hjm⟩ hji
                · have hjlt : j.1 + 1 < m := by have := i.2; omega
                  exact ⟨fun x hx y hy ↦ (P.remX_old x (Finset.mem_filter.mp hx).1
                      ⟨j.1, hjm⟩ hjlt).1 y hy,
                    fun x hx y hy ↦ (P.remX_old x (Finset.mem_filter.mp hx).1
                      ⟨j.1, hjm⟩ hjlt).2 y hy⟩
              b5gt := fun i j hji ↦ by
                have hjm : j.1 < m := by have := i.2; omega
                simp only [extB, extD, hjm, ↓reduceDIte, extA, extC]
                split_ifs with him
                · exact P.b5gt ⟨i.1, him⟩ ⟨j.1, hjm⟩ hji
                · by_cases hjlt : j.1 + 1 < m
                  · exact ⟨fun x hx y hy ↦ (P.remX_old x (Finset.mem_filter.mp hx).1
                        ⟨j.1, hjm⟩ hjlt).2 y hy,
                      fun x hx y hy ↦ (P.remX_old x (Finset.mem_filter.mp hx).1
                        ⟨j.1, hjm⟩ hjlt).1 y hy⟩
                  · rw [show (⟨j.1, hjm⟩ : Fin m) = last from Fin.ext (by dsimp [last]; omega)]
                    exact ⟨fun _ hx y hy ↦ (Finset.mem_filter.mp hx).2.1 y hy,
                      fun _ hx y hy ↦ (Finset.mem_filter.mp hx).2.1 y hy⟩
              b5le := fun i j hij ↦ by
                dsimp only [extA, extC, extB, extD]
                split_ifs with him hjm hjm
                · exact P.b5le ⟨i.1, him⟩ ⟨j.1, hjm⟩ hij
                · exact ⟨fun x hx y hy ↦ (P.no_edge_remY ⟨i.1, him⟩).1 x hx y
                    (Finset.mem_filter.mp hy).1,
                    fun x hx y hy ↦ (P.no_edge_remY ⟨i.1, him⟩).2 x hx y
                      (Finset.mem_filter.mp hy).1⟩
                · exact (him (lt_of_le_of_lt hij hjm)).elim
                · exact ⟨fun x hx y hy hxy ↦ Finset.disjoint_left.mp hdisj_BD
                    (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, x, hx, hxy⟩) hy,
                    fun x hx y hy hxy ↦ Finset.disjoint_left.mp hdisj_BD hy
                      (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, x, hx, hxy⟩)⟩
              remX := both, remY := remY'
              covX := fun x ↦ ⟨fun hxb ↦
                ⟨fun i ↦ by
                  dsimp only [extA]; split_ifs with hi
                  · exact ((P.covX x).mp (Finset.mem_filter.mp hxb).1).1 ⟨i.1, hi⟩
                  · exact Finset.disjoint_right.mp hdisj_Ab hxb,
                 fun i ↦ by
                  dsimp only [extC]; split_ifs with hi
                  · exact ((P.covX x).mp (Finset.mem_filter.mp hxb).1).2 ⟨i.1, hi⟩
                  · exact Finset.disjoint_right.mp hdisj_Cb hxb⟩,
                fun ⟨hA, hC⟩ ↦ by
                  have hxR : x ∈ P.remX := (P.covX x).mpr
                    ⟨fun i ↦ by simpa [extA, i.2] using hA i.castSucc,
                     fun i ↦ by simpa [extC, i.2] using hC i.castSucc⟩
                  have hnotA : x ∉ Am := by simpa [extA] using hA (Fin.last m)
                  have hnotC : x ∉ Cm := by simpa [extC] using hC (Fin.last m)
                  exact ((hremX_split x hxR).resolve_left hnotA).resolve_left hnotC⟩
              covY := fun y ↦ ⟨fun hy' ↦
                ⟨fun i ↦ by
                  dsimp only [extB]; split_ifs with hi
                  · exact ((P.covY y).mp (Finset.mem_sdiff.mp hy').1).1 ⟨i.1, hi⟩
                  · exact fun h ↦ (Finset.mem_sdiff.mp hy').2 (Finset.mem_union_left _ h),
                 fun i ↦ by
                  dsimp only [extD]; split_ifs with hi
                  · exact ((P.covY y).mp (Finset.mem_sdiff.mp hy').1).2 ⟨i.1, hi⟩
                  · exact fun h ↦ (Finset.mem_sdiff.mp hy').2 (Finset.mem_union_right _ h)⟩,
                fun ⟨hB, hD⟩ ↦ Finset.mem_sdiff.mpr ⟨(P.covY y).mpr
                    ⟨fun i ↦ by simpa [extB, i.2] using hB i.castSucc,
                     fun i ↦ by simpa [extD, i.2] using hD i.castSucc⟩,
                  by simp [show y ∉ Bm by simpa [extB] using hB (Fin.last m),
                           show y ∉ Dm by simpa [extD] using hD (Fin.last m)]⟩⟩
              no_edge_remY := fun i ↦ by
                dsimp only [extA, extC]; split_ifs with hi
                · exact ⟨fun x hx y hy ↦ (P.no_edge_remY ⟨i.1, hi⟩).1 x hx y
                    (Finset.mem_sdiff.mp hy).1,
                    fun x hx y hy ↦ (P.no_edge_remY ⟨i.1, hi⟩).2 x hx y
                      (Finset.mem_sdiff.mp hy).1⟩
                · exact ⟨fun x hx y hy hxy ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_left _
                      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, x, hx, hxy⟩)),
                    fun x hx y hy hxy ↦ (Finset.mem_sdiff.mp hy).2 (Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, x, hx, hxy⟩))⟩
              remX_old := fun x hx j hj ↦ by
                have hjm : j.1 < m := by omega
                simp only [extB, extD, hjm, ↓reduceDIte]
                by_cases hjlt : j.1 + 1 < m
                · exact P.remX_old x (Finset.mem_filter.mp hx).1 ⟨j.1, hjm⟩ hjlt
                · rw [show (⟨j.1, hjm⟩ : Fin m) = last from Fin.ext (by dsimp [last]; omega)]
                  exact (Finset.mem_filter.mp hx).2
              remX_last := fun x hx ↦ by
                have hnot : ¬((⟨m + 1 - 1, by omega⟩ : Fin (m + 1)).1 < m) := by dsimp; omega
                simp only [extB, extD, hnot, ↓reduceDIte]
                exact hboth_comp x hx }
          have hboth_lt : both.card < r := by
            rw [← hr]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.filter_subset _ _, fun heq ↦
                Finset.disjoint_left.mp hdisj_Ab hxa (heq ▸ (Finset.mem_filter.mp hxa).1)⟩)
          have hne' : both.Nonempty ∨ remY'.Nonempty := by
            by_contra hboth_emp
            push Not at hboth_emp
            exact hdone hboth_emp
          exact ih both.card hboth_lt (m + 1) P' rfl hne'

/-- **Lemma B**: if `G` is finite, `P_7`-free, connected, and has two left vertices with disjoint
neighborhoods, then `G` admits a left-oriented $k$-chain decomposition (`k ≥ 2`). -/
private lemma hasSideChainDecomposition_of_exists_disjoint_nhds {X Y : Type*}
    [Finite X] [Finite Y] [Nonempty X] [Nonempty Y] {G : ColoredBipartiteGraph X Y}
    (hfree : ¬HasInducedBipartiteSubgraph bipartitePath7 G)
    (hconn : G.toSimpleGraph.Connected)
    {u₀ v₀ : X} (hdisj0 : ∀ y : Y, ¬(G.Adj u₀ y ∧ G.Adj v₀ y)) :
    ∃ k : ℕ, 2 ≤ k ∧ G.HasSideChainDecomposition k := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  have hnoiso : ∀ x : X, ∃ y : Y, G.Adj x y := exists_adj_right_of_connected hconn
  obtain ⟨A₀, C₀, ⟨hAne, hCne, hdisjAC, hdisjBD, _, _⟩, hcomp⟩ :=
    exists_complete_goodSeed hfree hnoiso hdisj0
  let B₀ := nhdX G A₀
  let D₀ := nhdX G C₀
  have hBne : B₀.Nonempty := by
    obtain ⟨a, ha⟩ := hAne; obtain ⟨y, hay⟩ := hnoiso a
    exact ⟨y, mem_nhdX.mpr ⟨a, ha, hay⟩⟩
  have hDne : D₀.Nonempty := by
    obtain ⟨c, hc⟩ := hCne; obtain ⟨y, hcy⟩ := hnoiso c
    exact ⟨y, mem_nhdX.mpr ⟨c, hc, hcy⟩⟩
  let remX := Finset.univ \ (A₀ ∪ C₀)
  let remY := Finset.univ \ (B₀ ∪ D₀)
  let P0 : ChainPrefix G 1 :=
    { hm := le_rfl
      A := fun _ ↦ A₀, B := fun _ ↦ B₀, C := fun _ ↦ C₀, D := fun _ ↦ D₀
      disjA := fun i j h ↦ (h (Subsingleton.elim i j)).elim
      disjC := fun i j h ↦ (h (Subsingleton.elim i j)).elim
      disjAC := fun _ _ ↦ hdisjAC
      disjB := fun i j h ↦ (h (Subsingleton.elim i j)).elim
      disjD := fun i j h ↦ (h (Subsingleton.elim i j)).elim
      disjBD := fun _ _ ↦ hdisjBD
      nonempty := fun _ ↦ ⟨hAne, hBne, hCne, hDne⟩
      b2B := fun _ y hy ↦ mem_nhdX.mp hy
      b2D := fun _ y hy ↦ mem_nhdX.mp hy
      b3 := fun i prev h ↦ by have := i.2; omega
      b4lt := fun i j h ↦ by have := i.2; have := j.2; omega
      b4gt := fun i j h ↦ by have := i.2; have := j.2; omega
      b5gt := fun i j h ↦ by have := i.2; have := j.2; omega
      b5le := fun _ _ _ ↦
        ⟨fun x hx y hy hxy ↦ Finset.disjoint_left.mp hdisjBD (mem_nhdX.mpr ⟨x, hx, hxy⟩) hy,
         fun x hx y hy hxy ↦ Finset.disjoint_left.mp hdisjBD hy (mem_nhdX.mpr ⟨x, hx, hxy⟩)⟩
      remX := remX, remY := remY
      covX := fun x ↦ by simp [remX]
      covY := fun y ↦ by simp [remY]
      no_edge_remY := fun _ ↦
        ⟨fun x hx y hy hxy ↦ (Finset.mem_sdiff.mp hy).2
          (Finset.mem_union_left _ (mem_nhdX.mpr ⟨x, hx, hxy⟩)),
         fun x hx y hy hxy ↦ (Finset.mem_sdiff.mp hy).2
          (Finset.mem_union_right _ (mem_nhdX.mpr ⟨x, hx, hxy⟩))⟩
      remX_old := fun _ _ j hj ↦ by have := j.2; omega
      remX_last := fun x hx ↦ by
        have hnot := (Finset.mem_sdiff.mp hx).2
        simp only [Finset.mem_union, not_or] at hnot
        exact hcomp x hnot.1 hnot.2 }
  have hne_rem : remX.Nonempty ∨ remY.Nonempty := by
    by_contra hemp
    push Not at hemp
    have hXemp : remX = ∅ := hemp.1
    obtain ⟨a0, ha0⟩ := hAne
    obtain ⟨c0, hc0⟩ := hCne
    obtain ⟨p⟩ := hconn.preconnected (Sum.inl a0) (Sum.inl c0)
    let inAB : X ⊕ Y → Prop
      | Sum.inl x => x ∈ A₀
      | Sum.inr y => y ∈ B₀
    have hstay : ∀ {u v : X ⊕ Y} (_ : G.toSimpleGraph.Walk u v), inAB u → inAB v := by
      intro u v q
      induction q with
      | nil => exact id
      | @cons u₁ u₂ v hadj _ ih =>
        intro hu₁
        apply ih
        rcases u₁ with x₁ | y₁ <;> rcases u₂ with x₂ | y₂
        · exact False.elim hadj
        · exact mem_nhdX.mpr ⟨x₁, hu₁, hadj⟩
        · have hx₂_in : x₂ ∈ A₀ ∪ C₀ := by
            by_contra hnot
            have : x₂ ∈ remX := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
            rw [hXemp] at this; exact Finset.notMem_empty x₂ this
          rcases Finset.mem_union.mp hx₂_in with hA | hC
          · exact hA
          · exact (Finset.disjoint_left.mp hdisjBD hu₁ (mem_nhdX.mpr ⟨x₂, hC, hadj⟩)).elim
        · exact False.elim hadj
    have hc0A : c0 ∈ A₀ := hstay p ha0
    exact Finset.disjoint_left.mp hdisjAC hc0A hc0
  exact hasSideChainDecomposition_of_prefix hfree hconn remX.card 1 P0 rfl hne_rem

/-! ### 5. Main Theorem via Strong Induction on `|X| + |Y|` -/

/-- If `G.HasSideChainDecomposition k` (`k ≥ 2`), then there exist two left vertices with disjoint
neighborhoods. -/
private lemma exists_disjoint_nhds_of_hasSideChainDecomposition {X Y : Type*}
    {G : ColoredBipartiteGraph X Y} {k : ℕ} (hk : 2 ≤ k) (h : G.HasSideChainDecomposition k) :
    ∃ x₁ x₂ : X, ∀ y : Y, ¬(G.Adj x₁ y ∧ G.Adj x₂ y) := by
  obtain ⟨A, C, B, D, _, _, _, _, hcovY, _, _, _, hne, _, _, _, _, hb4lt, _, _, hb5le⟩ := h
  obtain ⟨⟨a₀, ha₀⟩, _, ⟨c₀, hc₀⟩, _⟩ := hne ⟨0, by omega⟩ (by dsimp; omega)
  refine ⟨a₀, c₀, fun y ⟨h1, h2⟩ ↦ ?_⟩
  rcases hcovY y with ⟨j, hjB⟩ | ⟨j, hjD⟩
  · by_cases hj0 : j.1 = 0
    · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
      exact (hb5le ⟨0, by omega⟩ ⟨0, by omega⟩ le_rfl).2 c₀ hc₀ y (hjeq ▸ hjB) h2
    · have hlt : (⟨0, by omega⟩ : Fin k) < j := by simp [Fin.lt_def]; omega
      exact (hb4lt ⟨0, by omega⟩ j hlt).1 a₀ ha₀ y hjB h1
  · by_cases hj0 : j.1 = 0
    · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
      exact (hb5le ⟨0, by omega⟩ ⟨0, by omega⟩ le_rfl).1 a₀ ha₀ y (hjeq ▸ hjD) h1
    · have hlt : (⟨0, by omega⟩ : Fin k) < j := by simp [Fin.lt_def]; omega
      exact (hb4lt ⟨0, by omega⟩ j hlt).2 c₀ hc₀ y hjD h2

/-- Contradiction when `(1)–(4)` hold on `G`, `G` is `P_7`-free, and `H := G[X \ {x₀}, Y]` admits
a right-oriented `k`-chain decomposition (`H.swap.HasSideChainDecomposition k`, `k ≥ 2`). -/
private lemma contradiction_of_swap_decomp_delete {X Y : Type*}
    {G : ColoredBipartiteGraph X Y} (hfree : ¬HasInducedBipartiteSubgraph bipartitePath7 G)
    (h2 : ∀ y₁ y₂ : Y, ∃ x : X, G.Adj x y₁ ∧ G.Adj x y₂)
    (h3 : ∀ x₁ x₂ : X, ∃ y : Y, ¬G.Adj x₁ y ∧ ¬G.Adj x₂ y)
    (x₀ : X) {k : ℕ} (hk : 2 ≤ k)
    (hdec : (G.induce ({x₀}ᶜ : Set X) Set.univ).swap.HasSideChainDecomposition k) : False := by
  obtain ⟨A, C, B, D, hcovY, _, _, _, hcovX', _, _, _, hne, _,
    hb2B, hb2D, _, hb4lt, hb4gt, hb5gt, hb5le⟩ := hdec
  have h01 : (0 : ℕ) + 1 < k := by omega
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  obtain ⟨_, ⟨b0, hb0⟩, _, ⟨d0, hd0⟩⟩ := hne i0 h01
  have hx₀_AC : ∀ a ∈ A i0, ∀ c ∈ C i0, G.Adj x₀ a.1 ∧ G.Adj x₀ c.1 := by
    intro a ha c hc
    obtain ⟨x, hxa, hxc⟩ := h2 a.1 c.1
    by_cases hxeq : x = x₀
    · exact hxeq ▸ ⟨hxa, hxc⟩
    · exfalso
      let x' : ({x₀}ᶜ : Set X) := ⟨x, hxeq⟩
      rcases hcovX' x' with ⟨j, hjB⟩ | ⟨j, hjD⟩
      · by_cases hj0 : j = i0
        · subst hj0; exact (hb5le i0 i0 le_rfl).2 c hc x' hjB hxc
        · have hlt : i0 < j := by
            have hne0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            simp [Fin.lt_def, i0]; omega
          exact (hb4lt i0 j hlt).1 a ha x' hjB hxa
      · by_cases hj0 : j = i0
        · subst hj0; exact (hb5le i0 i0 le_rfl).1 a ha x' hjD hxa
        · have hlt : i0 < j := by
            have hne0 : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            simp [Fin.lt_def, i0]; omega
          exact (hb4lt i0 j hlt).2 c hc x' hjD hxc
  obtain ⟨a₀, ha₀A, ha₀b⟩ := hb2B i0 b0 hb0
  obtain ⟨c₀, hc₀C, hc₀d⟩ := hb2D i0 d0 hd0
  obtain ⟨hx₀a₀, hx₀c₀⟩ := hx₀_AC a₀ ha₀A c₀ hc₀C
  obtain ⟨y0, hny0_x0, hny0_b0⟩ := h3 x₀ b0.1
  let y0' : (Set.univ : Set Y) := ⟨y0, trivial⟩
  have hy0_A1 : y0' ∈ A i1 := by
    rcases hcovY y0' with ⟨j, hjA⟩ | ⟨j, hjC⟩
    · by_cases hj0 : j.1 = 0
      · have hjeq : j = i0 := Fin.ext hj0
        exact (hny0_x0 (hx₀_AC y0' (hjeq ▸ hjA) c₀ hc₀C).1).elim
      · by_cases hj1 : j.1 = 1
        · exact (Fin.ext hj1 : j = i1) ▸ hjA
        · have hgt : i0.1 + 1 < j.1 := by dsimp [i0]; omega
          exact (hny0_b0 ((hb4gt j i0 hgt).1 y0' hjA b0 hb0)).elim
    · by_cases hj0 : j.1 = 0
      · have hjeq : j = i0 := Fin.ext hj0
        exact (hny0_x0 (hx₀_AC a₀ ha₀A y0' (hjeq ▸ hjC)).2).elim
      · have hgt : i0 < j := by simp [Fin.lt_def, i0]; omega
        exact (hny0_b0 ((hb5gt j i0 hgt).2 y0' hjC b0 hb0)).elim
  obtain ⟨y1, hny1_x0, hny1_d0⟩ := h3 x₀ d0.1
  let y1' : (Set.univ : Set Y) := ⟨y1, trivial⟩
  have hy1_C1 : y1' ∈ C i1 := by
    rcases hcovY y1' with ⟨j, hjA⟩ | ⟨j, hjC⟩
    · by_cases hj0 : j.1 = 0
      · have hjeq : j = i0 := Fin.ext hj0
        exact (hny1_x0 (hx₀_AC y1' (hjeq ▸ hjA) c₀ hc₀C).1).elim
      · have hgt : i0 < j := by simp [Fin.lt_def, i0]; omega
        exact (hny1_d0 ((hb5gt j i0 hgt).1 y1' hjA d0 hd0)).elim
    · by_cases hj0 : j.1 = 0
      · have hjeq : j = i0 := Fin.ext hj0
        exact (hny1_x0 (hx₀_AC a₀ ha₀A y1' (hjeq ▸ hjC)).2).elim
      · by_cases hj1 : j.1 = 1
        · exact (Fin.ext hj1 : j = i1) ▸ hjC
        · have hgt : i0.1 + 1 < j.1 := by dsimp [i0]; omega
          exact (hny1_d0 ((hb4gt j i0 hgt).2 y1' hjC d0 hd0)).elim
  have hlt01 : i0 < i1 := by simp [Fin.lt_def, i0, i1]
  have hy0_d0 : G.Adj d0.1 y0 := (hb5gt i1 i0 hlt01).1 y0' hy0_A1 d0 hd0
  have hy1_b0 : G.Adj b0.1 y1 := (hb5gt i1 i0 hlt01).2 y1' hy1_C1 b0 hb0
  have ha0_not_d0 : ¬G.Adj d0.1 a₀.1 := (hb5le i0 i0 le_rfl).1 a₀ ha₀A d0 hd0
  have hc0_not_b0 : ¬G.Adj b0.1 c₀.1 := (hb5le i0 i0 le_rfl).2 c₀ hc₀C b0 hb0
  exact hfree (hasP7_right (y0 := y0) (y1 := c₀.1) (y2 := a₀.1) (y3 := y1)
    (x0 := d0.1) (x1 := x₀) (x2 := b0.1)
    hy0_d0 hc₀d ha0_not_d0 hny1_d0
    hny0_x0 hx₀c₀ hx₀a₀ hny1_x0
    hny0_b0 hc0_not_b0 ha₀b hy1_b0)

/-- Transport `HasSideChainDecomposition k` across an isomorphism of colored bipartite graphs. -/
private lemma hasSideChainDecomposition_of_equiv {X Y X' Y' : Type*}
    {G : ColoredBipartiteGraph X Y} {H : ColoredBipartiteGraph X' Y'}
    (eX : X ≃ X') (eY : Y ≃ Y') (hadj : ∀ x y, G.Adj x y ↔ H.Adj (eX x) (eY y)) {k : ℕ}
    (hG : G.HasSideChainDecomposition k) : H.HasSideChainDecomposition k := by
  obtain ⟨A, C, B, D, hcovX, hdisjA, hdisjC, hdisjAC, hcovY, hdisjB, hdisjD, hdisjBD,
    hne, hneL, hb2B, hb2D, hb3, hb4lt, hb4gt, hb5gt, hb5le⟩ := hG
  have hneg {S : Set X} {T : Set Y} (h : ∀ x ∈ S, ∀ y ∈ T, ¬G.Adj x y) :
      ∀ x' ∈ eX '' S, ∀ y' ∈ eY '' T, ¬H.Adj x' y' := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact mt (hadj x y).mpr (h x hx y hy)
  have hpos {S : Set X} {T : Set Y} (h : ∀ x ∈ S, ∀ y ∈ T, G.Adj x y) :
      ∀ x' ∈ eX '' S, ∀ y' ∈ eY '' T, H.Adj x' y' := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩; exact (hadj x y).mp (h x hx y hy)
  refine ⟨fun i ↦ eX '' A i, fun i ↦ eX '' C i, fun i ↦ eY '' B i, fun i ↦ eY '' D i,
    fun x' ↦ (hcovX (eX.symm x')).imp
      (fun ⟨i, hi⟩ ↦ ⟨i, eX.symm x', hi, eX.apply_symm_apply x'⟩)
      (fun ⟨i, hi⟩ ↦ ⟨i, eX.symm x', hi, eX.apply_symm_apply x'⟩),
    fun _ _ h ↦ Set.disjoint_image_of_injective eX.injective (hdisjA h),
    fun _ _ h ↦ Set.disjoint_image_of_injective eX.injective (hdisjC h),
    fun i j ↦ Set.disjoint_image_of_injective eX.injective (hdisjAC i j),
    fun y' ↦ (hcovY (eY.symm y')).imp
      (fun ⟨i, hi⟩ ↦ ⟨i, eY.symm y', hi, eY.apply_symm_apply y'⟩)
      (fun ⟨i, hi⟩ ↦ ⟨i, eY.symm y', hi, eY.apply_symm_apply y'⟩),
    fun _ _ h ↦ Set.disjoint_image_of_injective eY.injective (hdisjB h),
    fun _ _ h ↦ Set.disjoint_image_of_injective eY.injective (hdisjD h),
    fun i j ↦ Set.disjoint_image_of_injective eY.injective (hdisjBD i j),
    fun i hi ↦ ⟨(hne i hi).1.image eX, (hne i hi).2.1.image eY, (hne i hi).2.2.1.image eX,
      (hne i hi).2.2.2.image eY⟩,
    fun i hi ↦ (hneL i hi).imp (·.image eX) fun h ↦ h.imp (·.image eY) fun h ↦
      h.imp (·.image eX) (·.image eY),
    by rintro i _ ⟨y, hy, rfl⟩; obtain ⟨x, hx, hxy⟩ := hb2B i y hy
       exact ⟨eX x, ⟨x, hx, rfl⟩, (hadj x y).mp hxy⟩,
    by rintro i _ ⟨y, hy, rfl⟩; obtain ⟨x, hx, hxy⟩ := hb2D i y hy
       exact ⟨eX x, ⟨x, hx, rfl⟩, (hadj x y).mp hxy⟩,
    fun i prev hp hi ↦ ⟨by rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, hy, hny⟩ := (hb3 i prev hp hi).1 x hx
                           exact ⟨eY y, ⟨y, hy, rfl⟩, mt (hadj x y).mpr hny⟩,
      by rintro _ ⟨x, hx, rfl⟩; obtain ⟨y, hy, hny⟩ := (hb3 i prev hp hi).2 x hx
         exact ⟨eY y, ⟨y, hy, rfl⟩, mt (hadj x y).mpr hny⟩⟩,
    fun i j hij ↦ ⟨hneg (hb4lt i j hij).1, hneg (hb4lt i j hij).2⟩,
    fun i j hji ↦ ⟨hpos (hb4gt i j hji).1, hpos (hb4gt i j hji).2⟩,
    fun i j hji ↦ ⟨hpos (hb5gt i j hji).1, hpos (hb5gt i j hji).2⟩,
    fun i j hij ↦ ⟨hneg (hb5le i j hij).1, hneg (hb5le i j hij).2⟩⟩

private lemma lozin_zamaraev_p7_free_fin :
    ∀ (N : ℕ) (a b : ℕ), a + b = N → 1 ≤ a → 1 ≤ b →
      ∀ (G : ColoredBipartiteGraph (Fin a) (Fin b)),
        ¬HasInducedBipartiteSubgraph bipartitePath7 G →
        G.toSimpleGraph.Connected →
        G.bipCompl.toSimpleGraph.Connected →
        ∃ k : ℕ, 2 ≤ k ∧ (G.HasKChainDecomposition k ∨ G.bipCompl.HasKChainDecomposition k) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a b hN ha hb G hfree hconn hcoconn
    have : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
    have : Nonempty (Fin b) := ⟨⟨0, by omega⟩⟩
    by_cases h1 : ∃ u v : Fin a, ∀ y : Fin b, ¬(G.Adj u y ∧ G.Adj v y)
    · obtain ⟨u, v, huv⟩ := h1
      obtain ⟨k, hk, hdec⟩ :=
        hasSideChainDecomposition_of_exists_disjoint_nhds hfree hconn huv
      exact ⟨k, hk, Or.inl (Or.inl hdec)⟩
    · by_cases h2 : ∃ u v : Fin b, ∀ x : Fin a, ¬(G.Adj x u ∧ G.Adj x v)
      · obtain ⟨u, v, huv⟩ := h2
        have hconn_s : G.swap.toSimpleGraph.Connected := connected_of_iso
          { toEquiv := Equiv.sumComm _ _
            map_rel_iff' := by rintro (x | y) (x' | y') <;> rfl } hconn
        obtain ⟨k, hk, hdec⟩ := hasSideChainDecomposition_of_exists_disjoint_nhds
          (not_hasP7_swap hfree) hconn_s huv
        exact ⟨k, hk, Or.inl (Or.inr hdec)⟩
      · by_cases h3 : ∃ u v : Fin a, ∀ y : Fin b, ¬(G.bipCompl.Adj u y ∧ G.bipCompl.Adj v y)
        · obtain ⟨u, v, huv⟩ := h3
          obtain ⟨k, hk, hdec⟩ := hasSideChainDecomposition_of_exists_disjoint_nhds
            (not_hasP7_bipCompl hfree) hcoconn huv
          exact ⟨k, hk, Or.inr (Or.inl hdec)⟩
        · by_cases h4 : ∃ u v : Fin b, ∀ x : Fin a, ¬(G.bipCompl.Adj x u ∧ G.bipCompl.Adj x v)
          · obtain ⟨u, v, huv⟩ := h4
            have hconn_bs : G.bipCompl.swap.toSimpleGraph.Connected := connected_of_iso
              { toEquiv := Equiv.sumComm _ _
                map_rel_iff' := by rintro (x | y) (x' | y') <;> rfl } hcoconn
            obtain ⟨k, hk, hdec⟩ := hasSideChainDecomposition_of_exists_disjoint_nhds
              (not_hasP7_swap (not_hasP7_bipCompl hfree)) hconn_bs huv
            exact ⟨k, hk, Or.inr (Or.inr hdec)⟩
          · exfalso
            push Not at h1 h2 h3 h4
            let x₀ : Fin a := ⟨0, by omega⟩
            obtain ⟨y_non, hy_non, _⟩ := h3 x₀ x₀
            obtain ⟨y_adj, hy_adj, _⟩ := h1 x₀ x₀
            have hY_has_nhd : ∀ y : Fin b, ∃ x : Fin a, x ≠ x₀ ∧ G.Adj x y := fun y ↦ by
              obtain ⟨x, hx1, hx2⟩ := h2 y y_non
              exact ⟨x, fun h ↦ hy_non (h ▸ hx2), hx1⟩
            have hY_has_non : ∀ y : Fin b, ∃ x : Fin a, x ≠ x₀ ∧ ¬G.Adj x y := fun y ↦ by
              obtain ⟨x, hx1, hx2⟩ := h4 y y_adj
              exact ⟨x, fun h ↦ hx2 (h ▸ hy_adj), hx1⟩
            obtain ⟨x₁, hx₁ne, _⟩ := hY_has_nhd y_non
            have ha2 : 2 ≤ a := by
              by_contra hlt
              have ha1 : a = 1 := by omega
              exact hx₁ne (Fin.ext (by have := x₁.2; dsimp [x₀]; omega))
            let H := G.induce ({x₀}ᶜ : Set (Fin a)) (Set.univ : Set (Fin b))
            let x₁' : ({x₀}ᶜ : Set (Fin a)) := ⟨x₁, hx₁ne⟩
            have : Nonempty (({x₀}ᶜ : Set (Fin a)) ⊕ (Set.univ : Set (Fin b))) := ⟨Sum.inl x₁'⟩
            have hHconn : H.toSimpleGraph.Connected := by
              have hreach : ∀ w : ({x₀}ᶜ : Set (Fin a)) ⊕ (Set.univ : Set (Fin b)),
                  H.toSimpleGraph.Reachable w (Sum.inl x₁') := by
                have hx_to : ∀ x : ({x₀}ᶜ : Set (Fin a)),
                    H.toSimpleGraph.Reachable (Sum.inl x) (Sum.inl x₁') := fun x ↦ by
                  obtain ⟨y, hy1, hy2⟩ := h1 x.1 x₁
                  have ha1 : H.toSimpleGraph.Adj (Sum.inl x) (Sum.inr ⟨y, trivial⟩) := hy1
                  have ha2 : H.toSimpleGraph.Adj (Sum.inr ⟨y, trivial⟩) (Sum.inl x₁') := hy2
                  exact ha1.reachable.trans ha2.reachable
                rintro (x | ⟨y, _⟩)
                · exact hx_to x
                · obtain ⟨x, hxne, hxy⟩ := hY_has_nhd y
                  have ha1 : H.toSimpleGraph.Adj (Sum.inr ⟨y, trivial⟩)
                      (Sum.inl ⟨x, hxne⟩) := hxy
                  exact ha1.reachable.trans (hx_to ⟨x, hxne⟩)
              exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩
            have hHcoconn : H.bipCompl.toSimpleGraph.Connected := by
              have hreach : ∀ w : ({x₀}ᶜ : Set (Fin a)) ⊕ (Set.univ : Set (Fin b)),
                  H.bipCompl.toSimpleGraph.Reachable w (Sum.inl x₁') := by
                have hx_to : ∀ x : ({x₀}ᶜ : Set (Fin a)),
                    H.bipCompl.toSimpleGraph.Reachable (Sum.inl x) (Sum.inl x₁') := fun x ↦ by
                  obtain ⟨y, hy1, hy2⟩ := h3 x.1 x₁
                  have ha1 : H.bipCompl.toSimpleGraph.Adj (Sum.inl x) (Sum.inr ⟨y, trivial⟩) :=
                    hy1
                  have ha2 : H.bipCompl.toSimpleGraph.Adj (Sum.inr ⟨y, trivial⟩) (Sum.inl x₁') :=
                    hy2
                  exact ha1.reachable.trans ha2.reachable
                rintro (x | ⟨y, _⟩)
                · exact hx_to x
                · obtain ⟨x, hxne, hxy⟩ := hY_has_non y
                  have ha1 : H.bipCompl.toSimpleGraph.Adj (Sum.inr ⟨y, trivial⟩)
                      (Sum.inl ⟨x, hxne⟩) := hxy
                  exact ha1.reachable.trans (hx_to ⟨x, hxne⟩)
              exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩
            let eX : Fin (a - 1) ≃ ({x₀}ᶜ : Set (Fin a)) :=
              { toFun := fun i ↦ ⟨⟨i.1 + 1, by omega⟩, fun h ↦ by
                  have := congrArg Fin.val h; dsimp [x₀] at this; omega⟩
                invFun := fun x ↦ ⟨x.1.1 - 1, by
                  have hne0 : x.1.1 ≠ 0 := fun h ↦ x.2 (Fin.ext h)
                  have := x.1.2; omega⟩
                left_inv := fun i ↦ Fin.ext (Nat.add_sub_cancel i.1 1)
                right_inv := fun x ↦ Subtype.ext (Fin.ext (by
                  have hne0 : x.1.1 ≠ 0 := fun h ↦ x.2 (Fin.ext h)
                  dsimp; omega)) }
            let eY : Fin b ≃ (Set.univ : Set (Fin b)) := (Equiv.Set.univ (Fin b)).symm
            let Hfin : ColoredBipartiteGraph (Fin (a - 1)) (Fin b) :=
              ⟨{p | H.Adj (eX p.1) (eY p.2)}⟩
            have hHfin_iso : H.toSimpleGraph ≃g Hfin.toSimpleGraph :=
              { toEquiv := (Equiv.sumCongr eX eY).symm
                map_rel_iff' := by
                  rintro (x | y) (x' | y') <;> simp [Hfin] }
            have hHfin_coiso : H.bipCompl.toSimpleGraph ≃g Hfin.bipCompl.toSimpleGraph :=
              { toEquiv := (Equiv.sumCongr eX eY).symm
                map_rel_iff' := by
                  rintro (x | y) (x' | y') <;> simp [Hfin] }
            have hHfin_free : ¬HasInducedBipartiteSubgraph bipartitePath7 Hfin := by
              intro h
              have hHfree := not_hasP7_induce hfree ({x₀}ᶜ : Set (Fin a)) Set.univ
              rcases h with h | h
              · obtain ⟨f⟩ := h
                exact hHfree (Or.inl ⟨⟨f.mapLeft.trans eX.toEmbedding,
                  f.mapRight.trans eY.toEmbedding, fun x y ↦ f.map_adj_iff x y⟩⟩)
              · obtain ⟨f⟩ := h
                exact hHfree (Or.inr ⟨⟨f.mapLeft.trans eY.toEmbedding,
                  f.mapRight.trans eX.toEmbedding, fun x y ↦ f.map_adj_iff x y⟩⟩)
            obtain ⟨k, hk, hdec⟩ := ih (a - 1 + b) (by omega) (a - 1) b rfl (by omega) hb Hfin
              hHfin_free (connected_of_iso hHfin_iso hHconn)
              (connected_of_iso hHfin_coiso hHcoconn)
            rcases hdec with (hHL | hHR) | (hHbL | hHbR)
            · have hHL' := hasSideChainDecomposition_of_equiv (H := H) eX eY (fun _ _ ↦ Iff.rfl) hHL
              obtain ⟨u, v, huv⟩ := exists_disjoint_nhds_of_hasSideChainDecomposition hk hHL'
              obtain ⟨y, hy1, hy2⟩ := h1 u.1 v.1
              exact huv ⟨y, trivial⟩ ⟨hy1, hy2⟩
            · have hHR' := hasSideChainDecomposition_of_equiv (H := H.swap) eY eX
                (fun _ _ ↦ Iff.rfl) hHR
              exact contradiction_of_swap_decomp_delete hfree h2 h3 x₀ hk hHR'
            · have hHbL' := hasSideChainDecomposition_of_equiv (H := H.bipCompl) eX eY
                (fun _ _ ↦ Iff.rfl) hHbL
              obtain ⟨u, v, huv⟩ := exists_disjoint_nhds_of_hasSideChainDecomposition hk hHbL'
              obtain ⟨y, hy1, hy2⟩ := h3 u.1 v.1
              exact huv ⟨y, trivial⟩ ⟨hy1, hy2⟩
            · have hHbR' : (G.bipCompl.induce ({x₀}ᶜ : Set (Fin a))
                  Set.univ).swap.HasSideChainDecomposition k :=
                hasSideChainDecomposition_of_equiv eY eX (fun _ _ ↦ Iff.rfl) hHbR
              have h1' : ∀ x₁ x₂ : Fin a, ∃ y : Fin b,
                  ¬G.bipCompl.Adj x₁ y ∧ ¬G.bipCompl.Adj x₂ y := fun x₁ x₂ ↦ by
                obtain ⟨y, hy1, hy2⟩ := h1 x₁ x₂; exact ⟨y, not_not.mpr hy1, not_not.mpr hy2⟩
              exact contradiction_of_swap_decomp_delete (not_hasP7_bipCompl hfree) h4 h1' x₀ hk
                hHbR'

/-- **Lozin–Zamaraev $k$-chain decomposition of connected co-connected $P_7$-free bipartite
graphs** (Lozin–Zamaraev 2017, Lemma 5): every finite `bipartitePath7`-free colored bipartite graph
`G` on nonempty parts `X` and `Y` such that both `G.toSimpleGraph` and `G.bipCompl.toSimpleGraph`
are connected admits a $k$-chain decomposition (`k ≥ 2`) in `G` or in `G.bipCompl`. -/
theorem lozin_zamaraev_p7_free_chain_decomposition_proof {X Y : Type*} [Finite X] [Finite Y]
    [Nonempty X] [Nonempty Y] (G : ColoredBipartiteGraph X Y)
    (hfree : ¬HasInducedBipartiteSubgraph bipartitePath7 G)
    (hconn : G.toSimpleGraph.Connected) (hcoconn : G.bipCompl.toSimpleGraph.Connected) :
    ∃ k : ℕ, 2 ≤ k ∧ (G.HasKChainDecomposition k ∨ G.bipCompl.HasKChainDecomposition k) := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Y := Fintype.ofFinite Y
  let eX : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let eY : Y ≃ Fin (Fintype.card Y) := Fintype.equivFin Y
  let Gfin : ColoredBipartiteGraph (Fin (Fintype.card X)) (Fin (Fintype.card Y)) :=
    ⟨{p | G.Adj (eX.symm p.1) (eY.symm p.2)}⟩
  have hiso : G.toSimpleGraph ≃g Gfin.toSimpleGraph :=
    { toEquiv := Equiv.sumCongr eX eY
      map_rel_iff' := by
        rintro (x | y) (x' | y') <;> simp [Gfin] }
  have hcoiso : G.bipCompl.toSimpleGraph ≃g Gfin.bipCompl.toSimpleGraph :=
    { toEquiv := Equiv.sumCongr eX eY
      map_rel_iff' := by
        rintro (x | y) (x' | y') <;> simp [Gfin] }
  have hfree_fin : ¬HasInducedBipartiteSubgraph bipartitePath7 Gfin := by
    rintro (h | h)
    · obtain ⟨f⟩ := h
      exact hfree (Or.inl ⟨⟨f.mapLeft.trans eX.symm.toEmbedding,
        f.mapRight.trans eY.symm.toEmbedding, fun x y ↦ f.map_adj_iff x y⟩⟩)
    · obtain ⟨f⟩ := h
      exact hfree (Or.inr ⟨⟨f.mapLeft.trans eY.symm.toEmbedding,
        f.mapRight.trans eX.symm.toEmbedding, fun x y ↦ f.map_adj_iff x y⟩⟩)
  obtain ⟨k, hk, hdec⟩ := lozin_zamaraev_p7_free_fin (Fintype.card X + Fintype.card Y)
    (Fintype.card X) (Fintype.card Y) rfl Fintype.card_pos Fintype.card_pos Gfin
    hfree_fin (connected_of_iso hiso hconn) (connected_of_iso hcoiso hcoconn)
  refine ⟨k, hk, ?_⟩
  rcases hdec with (hL | hR) | (hbL | hbR)
  · exact Or.inl (Or.inl (hasSideChainDecomposition_of_equiv eX.symm eY.symm
      (fun _ _ ↦ Iff.rfl) hL))
  · exact Or.inl (Or.inr (hasSideChainDecomposition_of_equiv eY.symm eX.symm
      (fun _ _ ↦ Iff.rfl) hR))
  · exact Or.inr (Or.inl (hasSideChainDecomposition_of_equiv eX.symm eY.symm
      (fun _ _ ↦ Iff.rfl) hbL))
  · exact Or.inr (Or.inr (hasSideChainDecomposition_of_equiv eY.symm eX.symm
      (fun _ _ ↦ Iff.rfl) hbR))

end PaperLib.SimpleGraph
