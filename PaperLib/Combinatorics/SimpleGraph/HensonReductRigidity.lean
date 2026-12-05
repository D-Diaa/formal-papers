module

public import PaperLib.Combinatorics.SimpleGraph.HensonReductCanon
public import Mathlib.ModelTheory.Fraisse
public import Mathlib.ModelTheory.Graph
import PaperLib.Combinatorics.SimpleGraph.ColoredOrderedRamsey
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Prod.Lex.Basic

/-!
# Reduct Rigidity of Universal Clique-Free Ultrahomogeneous Graphs

This module proves the reduct rigidity dichotomy for universal `K_n`-free ultrahomogeneous graphs
(`n ≥ 3`), establishing that every first-order reduct of such a graph has automorphism group either
equal to the full graph automorphism group or equal to the full symmetric group on the vertex set.

The proof is entirely finitary and uses standard Lean axioms only. Building on local
interpolation, edge-count reduction, and iterated structural Ramsey canonization from
`PaperLib.Combinatorics.SimpleGraph.HensonReductCanon`, we construct a finite disjoint union
of `4`-colored test and placement components whose edge-adjoined extension is `K_n`-free and carry
out a factored case analysis to decrease the ordered edge-pair count of any finite vertex subset.
-/

public section

namespace SimpleGraph

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure PaperLib.SimpleGraph

universe u v w

local notation "L₄" => coloredOrderedGraphLang 4
local notation "lt₄" => coloredOrderedGraphLt 4

/-! ### Part 1: Colored Components and Disjoint-Union Criterion -/

private lemma exists_mem_ne_of_one_lt_card {α : Type*} {s : Finset α}
    (h : 1 < s.card) (a : α) : ∃ x ∈ s, x ≠ a := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h
  by_cases hxa : x = a
  · exact ⟨y, hy, fun hya ↦ hxy (hxa.trans hya.symm)⟩
  · exact ⟨x, hx, hxa⟩

private lemma sigma_mk_ne {ι : Type*} {α : ι → Type*} {i : ι} {x y : α i} (h : x ≠ y) :
    (⟨i, x⟩ : Σ i, α i) ≠ ⟨i, y⟩ :=
  fun heq ↦ h (eq_of_heq (Sigma.mk.inj heq).2)

/-- Criterion for `adjoinEdgeGraph G col` to be `K_n`-free. -/
private lemma adjoinEdgeGraph_cliqueFree_of_bounds {n : ℕ} {M : Type*}
    (G : SimpleGraph M) (col : M → Fin 4)
    (h0 : G.CliqueFree n)
    (h1 : ∀ s : Finset M, G.IsNClique (n - 1) s → ∃ x ∈ s, col x ≠ 1 ∧ col x ≠ 3)
    (h2 : ∀ s : Finset M, G.IsNClique (n - 1) s → ∃ x ∈ s, col x ≠ 2 ∧ col x ≠ 3)
    (h3 : ∀ s : Finset M, G.IsNClique (n - 2) s → ∃ x ∈ s, col x ≠ 3) :
    (adjoinEdgeGraph G col).CliqueFree n := by
  classical
  intro t ht
  let s : Finset M := t.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h)
  let tL : Finset (Bool ⊕ M) :=
    t.filter (fun x ↦ match x with | Sum.inl _ => true | Sum.inr _ => false)
  have ht_eq : t = tL ∪ s.image Sum.inr := by ext x; cases x <;> simp [tL, s]
  have hdisj : Disjoint tL (s.image Sum.inr) := by
    rw [Finset.disjoint_left]; intro x hxL hxR
    rcases Finset.mem_image.mp hxR with ⟨_, _, rfl⟩; simp [tL] at hxL
  have hcard : t.card = tL.card + s.card := by
    rw [ht_eq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inr_injective]
  have htc : t.card = n := ht.2
  have hs_cl : G.IsClique (s : Set M) := fun x hx y hy hxy ↦
    (adjoinEdgeGraph_adj_inr_inr G col x y).mp
      (ht.1 (Finset.mem_preimage.mp hx) (Finset.mem_preimage.mp hy) (fun h ↦ hxy (Sum.inr.inj h)))
  by_cases hf : Sum.inl false ∈ t <;> by_cases ht' : Sum.inl true ∈ t
  · have htL : tL = {Sum.inl false, Sum.inl true} := by
      ext x; cases x with | inl b => cases b <;> simp [tL, hf, ht'] | inr _ => simp [tL]
    have htLcard : tL.card = 2 := by rw [htL, Finset.card_pair (by simp)]
    obtain ⟨x, hx, hx3⟩ := h3 s ⟨hs_cl, by omega⟩
    have hx' : Sum.inr x ∈ t := Finset.mem_preimage.mp hx
    have ha : col x = 1 ∨ col x = 3 :=
      (adjoinEdgeGraph_adj_inl_false_inr G col x).mp (ht.1 hf hx' (by simp))
    have hb : col x = 2 ∨ col x = 3 :=
      (adjoinEdgeGraph_adj_inl_true_inr G col x).mp (ht.1 ht' hx' (by simp))
    rcases ha with h1' | h3' <;> rcases hb with h2' | h3'' <;> simp_all
  · have htL : tL = {Sum.inl false} := by
      ext x; cases x with | inl b => cases b <;> simp [tL, hf, ht'] | inr _ => simp [tL]
    have htLcard : tL.card = 1 := by rw [htL]; simp
    obtain ⟨x, hx, hx1, hx3⟩ := h1 s ⟨hs_cl, by omega⟩
    have ha : col x = 1 ∨ col x = 3 :=
      (adjoinEdgeGraph_adj_inl_false_inr G col x).mp
        (ht.1 hf (Finset.mem_preimage.mp hx) (by simp))
    rcases ha with h | h <;> contradiction
  · have htL : tL = {Sum.inl true} := by
      ext x; cases x with | inl b => cases b <;> simp [tL, hf, ht'] | inr _ => simp [tL]
    have htLcard : tL.card = 1 := by rw [htL]; simp
    obtain ⟨x, hx, hx2, hx3⟩ := h2 s ⟨hs_cl, by omega⟩
    have hb : col x = 2 ∨ col x = 3 :=
      (adjoinEdgeGraph_adj_inl_true_inr G col x).mp
        (ht.1 ht' (Finset.mem_preimage.mp hx) (by simp))
    rcases hb with h | h <;> contradiction
  · have htL : tL = ∅ := by
      ext x; cases x with | inl b => cases b <;> simp [tL, hf, ht'] | inr _ => simp [tL]
    have htLcard : tL.card = 0 := by rw [htL]; simp
    exact h0 s ⟨hs_cl, by omega⟩

/-- A finite `4`-colored component on `V` whose edge-adjoined extension is `K_n`-free. -/
private structure ColoredComp (n : ℕ) (V : Type) where
  instFin : Fintype V
  G : SimpleGraph V
  col : V → Fin 4
  hcf : (adjoinEdgeGraph G col).CliqueFree n

private def unionG {n : ℕ} {ι : Type} {V : ι → Type} (f : ∀ i, ColoredComp n (V i)) :
    SimpleGraph (Σ i, V i) where
  Adj p q := ∃ h : p.1 = q.1, (f p.1).G.Adj p.2 (h ▸ q.2)
  symm := ⟨fun ⟨_, _⟩ ⟨_, _⟩ ⟨h, hadj⟩ ↦ ⟨h.symm, by cases h; exact hadj.symm⟩⟩
  loopless := ⟨fun p ⟨_, hadj⟩ ↦ (f p.1).G.loopless.irrefl p.2 hadj⟩

private lemma unionG_adj_same {n : ℕ} {ι : Type} {V : ι → Type} (f : ∀ i, ColoredComp n (V i))
    {i : ι} (x y : V i) :
    (unionG f).Adj ⟨i, x⟩ ⟨i, y⟩ ↔ (f i).G.Adj x y :=
  ⟨fun ⟨h, hadj⟩ ↦ by cases h; exact hadj, fun hadj ↦ ⟨rfl, hadj⟩⟩

private def unionCol {n : ℕ} {ι : Type} {V : ι → Type} (f : ∀ i, ColoredComp n (V i))
    (p : Σ i, V i) : Fin 4 :=
  (f p.1).col p.2

private noncomputable def unionKey {n : ℕ} {ι : Type} {V : ι → Type}
    (f : ∀ i, ColoredComp n (V i)) (p : Σ i, V i) : Lex (Fin 4 × Lex (ι × ℕ)) :=
  let _ := (f p.1).instFin
  toLex (unionCol f p, toLex (p.1, (Fintype.equivFin (V p.1) p.2).val))

private lemma unionKey_injective {n : ℕ} {ι : Type} {V : ι → Type}
    (f : ∀ i, ColoredComp n (V i)) : Function.Injective (unionKey f) := by
  intro p q h
  unfold unionKey at h
  have h1 := congrArg (fun z ↦ (ofLex (ofLex z).2).1) h
  have h2 := congrArg (fun z ↦ (ofLex (ofLex z).2).2) h
  rcases p with ⟨i, x⟩; rcases q with ⟨j, y⟩
  dsimp at h1 h2; subst h1; congr 1
  let _ := (f i).instFin
  exact (Fintype.equivFin (V i)).injective (Fin.ext h2)

@[instance_reducible]
private noncomputable def unionLinOrd {n : ℕ} {ι : Type} {V : ι → Type} [LinearOrder ι]
    (f : ∀ i, ColoredComp n (V i)) : LinearOrder (Σ i, V i) :=
  LinearOrder.lift' (unionKey f) (unionKey_injective f)

private lemma unionLinOrd_lt_of_col_lt {n : ℕ} {ι : Type} {V : ι → Type} [LinearOrder ι]
    (f : ∀ i, ColoredComp n (V i)) {p q : Σ i, V i} (hcol : unionCol f p < unionCol f q) :
    (unionLinOrd f).lt p q :=
  Prod.Lex.left _ _ hcol

private lemma union_adjoinEdge_cliqueFree {n : ℕ} (hn : 3 ≤ n) {ι : Type} {V : ι → Type}
    (f : ∀ i, ColoredComp n (V i)) :
    (adjoinEdgeGraph (unionG f) (unionCol f)).CliqueFree n := by
  classical
  intro t ht
  let s : Finset (Σ i, V i) := t.preimage Sum.inr (fun _ _ _ _ h ↦ Sum.inr.inj h)
  let tL : Finset (Bool ⊕ Σ i, V i) :=
    t.filter (fun x ↦ match x with | Sum.inl _ => true | Sum.inr _ => false)
  have ht_eq : t = tL ∪ s.image Sum.inr := by ext x; cases x <;> simp [tL, s]
  have hdisj : Disjoint tL (s.image Sum.inr) := by
    rw [Finset.disjoint_left]; intro x hxL hxR
    rcases Finset.mem_image.mp hxR with ⟨_, _, rfl⟩; simp [tL] at hxL
  have htL_le : tL.card ≤ 2 := by
    have hsub : tL ⊆ ({Sum.inl false, Sum.inl true} : Finset (Bool ⊕ Σ i, V i)) := by
      intro x hx; cases x with | inl b => cases b <;> simp | inr _ => simp [tL] at hx
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hcard : t.card = tL.card + s.card := by
    rw [ht_eq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Sum.inr_injective]
  have htc : t.card = n := ht.2
  obtain ⟨⟨i₀, x₀⟩, hx₀⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hall_i₀ : ∀ p : Σ i, V i, Sum.inr p ∈ t → p.1 = i₀ := by
    intro p hp
    by_cases hpeq : p = ⟨i₀, x₀⟩
    · exact congrArg Sigma.fst hpeq
    · exact ((adjoinEdgeGraph_adj_inr_inr _ _ _ _).mp
        (ht.1 hp (Finset.mem_preimage.mp hx₀) (fun h ↦ hpeq (Sum.inr.inj h)))).1
  let ψ : (Bool ⊕ Σ i, V i) → Bool ⊕ V i₀ := fun x ↦
    match x with
    | Sum.inl b => Sum.inl b
    | Sum.inr p => if h : p.1 = i₀ then Sum.inr (h ▸ p.2) else Sum.inl false
  have hψ_inj : Set.InjOn ψ t := by
    intro x hx y hy hxy
    cases x with
    | inl bx =>
      cases y with
      | inl by_ => simpa [ψ] using hxy
      | inr py => have hpy := hall_i₀ py hy; simp [ψ, hpy] at hxy
    | inr px =>
      have hpx := hall_i₀ px hx
      cases y with
      | inl by_ => simp [ψ, hpx] at hxy
      | inr py =>
        have hpy := hall_i₀ py hy
        simp only [ψ, hpx, hpy, ↓reduceDIte, Sum.inr.injEq] at hxy
        rcases px with ⟨ix, vx⟩; rcases py with ⟨iy, vy⟩
        dsimp at hpx hpy hxy; subst hpx; subst hpy; congr 1; congr 1
  refine (f i₀).hcf (t.image ψ) ⟨?_, ?_⟩
  · intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    have hadj := ht.1 hx hy (fun h ↦ huv (by rw [h]))
    cases x with
    | inl bx =>
      cases y with
      | inl by_ => simpa [ψ, adjoinEdgeGraph_adj_inl_inl] using hadj
      | inr py =>
        have hpy := hall_i₀ py hy; rcases py with ⟨iy, vy⟩; dsimp at hpy; subst hpy
        cases bx <;> simpa [ψ, adjoinEdgeGraph_adj_inl_false_inr,
          adjoinEdgeGraph_adj_inl_true_inr, unionCol] using hadj
    | inr px =>
      have hpx := hall_i₀ px hx; rcases px with ⟨ix, vx⟩; dsimp at hpx; subst hpx
      cases y with
      | inl by_ =>
        cases by_ <;> simpa [ψ, adjoinEdgeGraph_adj_inr_inl_false,
          adjoinEdgeGraph_adj_inr_inl_true, unionCol] using hadj
      | inr py =>
        have hpy := hall_i₀ py hy; rcases py with ⟨iy, vy⟩; dsimp at hpy; subst hpy
        simp only [ψ, ↓reduceDIte, adjoinEdgeGraph_adj_inr_inr] at hadj ⊢
        exact hadj.2
  · rw [Finset.card_image_of_injOn hψ_inj, ht.2]

private def IsActive (n : ℕ) (c : Fin 4) : Prop :=
  c = 1 ∨ c = 2 ∨ (4 ≤ n ∧ c = 3)

private lemma isActive_one (n : ℕ) : IsActive n 1 := Or.inl rfl

private lemma isActive_two (n : ℕ) : IsActive n 2 := Or.inr (Or.inl rfl)

private lemma isActive_three {n : ℕ} (h4 : 4 ≤ n) : IsActive n 3 := Or.inr (Or.inr ⟨h4, rfl⟩)

private lemma isActive_pos {n : ℕ} {c : Fin 4} (hc : IsActive n c) : (0 : Fin 4) < c := by
  rcases hc with rfl | rfl | ⟨_, rfl⟩ <;> decide

private lemma ne_three_of_isActive_of_lt_four {n : ℕ} {c : Fin 4} (hc : IsActive n c)
    (h : ¬ 4 ≤ n) : c ≠ 3 := by
  rcases hc with rfl | rfl | ⟨h4, rfl⟩
  · decide
  · decide
  · exact absurd h4 h

/-! ### Part 2: Test Components -/

private def mkTestIndep {n : ℕ} (hn : 3 ≤ n) : ColoredComp n (Fin n) where
  instFin := inferInstance
  G := ⊥
  col := fun _ ↦ 0
  hcf := adjoinEdgeGraph_cliqueFree_of_bounds _ _
    (fun s hs ↦ by
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by rw [hs.2]; omega)
      exact hs.1 hx hy hxy)
    (fun s hs ↦ let ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hs.2]; omega)
      ⟨x, hx, by decide, by decide⟩)
    (fun s hs ↦ let ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hs.2]; omega)
      ⟨x, hx, by decide, by decide⟩)
    (fun s hs ↦ let ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hs.2]; omega); ⟨x, hx, by decide⟩)

private def mkTestClique0 {n : ℕ} (hn : 3 ≤ n) : ColoredComp n (Fin (n - 1)) where
  instFin := inferInstance
  G := ⊤
  col := fun _ ↦ 0
  hcf := adjoinEdgeGraph_cliqueFree_of_bounds _ _
    (fun s hs ↦ by have h1 := s.card_le_univ; have h2 := hs.2; simp at h1; omega)
    (fun s hs ↦ let ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hs.2]; omega)
      ⟨x, hx, by decide, by decide⟩)
    (fun s hs ↦ let ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hs.2]; omega)
      ⟨x, hx, by decide, by decide⟩)
    (fun s hs ↦ let ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hs.2]; omega); ⟨x, hx, by decide⟩)

private def testCliquePlusG (n : ℕ) : SimpleGraph (Fin (n - 1) ⊕ Unit) where
  Adj x y := match x, y with | Sum.inl i, Sum.inl j => i ≠ j | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all [ne_comm]⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp_all⟩

private def mkTestCliquePlus {n : ℕ} (hn : 3 ≤ n) (c : Fin 4) (hc : IsActive n c) :
    ColoredComp n (Fin (n - 1) ⊕ Unit) where
  instFin := inferInstance
  G := testCliquePlusG n
  col := fun x ↦ match x with | Sum.inl _ => 0 | Sum.inr _ => c
  hcf := adjoinEdgeGraph_cliqueFree_of_bounds _ _
    (fun s hs ↦ by
      have hnot : Sum.inr () ∉ s := fun hmem ↦ by
        obtain ⟨y, hy, hne⟩ := exists_mem_ne_of_one_lt_card (by rw [hs.2]; omega) (Sum.inr ())
        have hadj := hs.1 hmem hy hne.symm
        cases y <;> exact hadj
      have hsub : s ⊆ Finset.univ.image Sum.inl := fun x hx ↦ by
        cases x with
        | inl i => exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        | inr u => exact absurd hx hnot
      have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
      have hsc := hs.2
      simp only [Finset.card_univ, Fintype.card_fin] at hle; omega)
    (fun s hs ↦ by
      obtain ⟨x, hx, hne⟩ := exists_mem_ne_of_one_lt_card (by rw [hs.2]; omega) (Sum.inr ())
      cases x with
      | inl i => exact ⟨Sum.inl i, hx, by simp, by simp⟩
      | inr u => exact absurd rfl hne)
    (fun s hs ↦ by
      obtain ⟨x, hx, hne⟩ := exists_mem_ne_of_one_lt_card (by rw [hs.2]; omega) (Sum.inr ())
      cases x with
      | inl i => exact ⟨Sum.inl i, hx, by simp, by simp⟩
      | inr u => exact absurd rfl hne)
    (fun s hs ↦ by
      by_cases h4 : 4 ≤ n
      · obtain ⟨x, hx, hne⟩ := exists_mem_ne_of_one_lt_card (by rw [hs.2]; omega) (Sum.inr ())
        cases x with
        | inl i => exact ⟨Sum.inl i, hx, by simp⟩
        | inr u => exact absurd rfl hne
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.2]; omega)
        cases x with
        | inl i => exact ⟨Sum.inl i, hx, by simp⟩
        | inr u => exact ⟨Sum.inr u, hx, ne_three_of_isActive_of_lt_four hc h4⟩)

private def testKMinusTwoI2G (n : ℕ) : SimpleGraph (Fin (n - 2) ⊕ Bool) where
  Adj x y := match x, y with
    | Sum.inl i, Sum.inl j => i ≠ j
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all [ne_comm]⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp_all⟩

private def mkTestKMinusTwoI2 {n : ℕ} (hn : 3 ≤ n) (c₁ c₂ : Fin 4)
    (hc₁ : IsActive n c₁) (hc₂ : IsActive n c₂) : ColoredComp n (Fin (n - 2) ⊕ Bool) where
  instFin := inferInstance
  G := testKMinusTwoI2G n
  col := fun x ↦ match x with | Sum.inl _ => 0 | Sum.inr false => c₁ | Sum.inr true => c₂
  hcf := by
    classical
    have hsplit : ∀ s : Finset (Fin (n - 2) ⊕ Bool), (testKMinusTwoI2G n).IsClique (s : Set _) →
        (s.filter (fun x ↦ match x with | Sum.inl _ => true | Sum.inr _ => false)).card ≤ n - 2 ∧
        s.card ≤
          (s.filter (fun x ↦ match x with | Sum.inl _ => true | Sum.inr _ => false)).card + 1 := by
      intro s hs
      let sL := s.filter (fun x ↦ match x with | Sum.inl _ => true | Sum.inr _ => false)
      let sR := s.filter (fun x ↦ match x with | Sum.inr _ => true | Sum.inl _ => false)
      have hcard : s.card = sL.card + sR.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x; cases x <;> simp [sL, sR]
        · rw [Finset.disjoint_left]; intro x hxL hxR; cases x <;> simp [sL, sR] at hxL hxR
      have hsL_le : sL.card ≤ n - 2 := by
        have hsub : sL ⊆ Finset.univ.image Sum.inl := fun x hx ↦ by
          cases x with
          | inl i => exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
          | inr _ => simp [sL] at hx
        exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans (by simp)
      have hsR_le : sR.card ≤ 1 := by
        rw [Finset.card_le_one]; intro x hx y hy
        simp only [sR, Finset.mem_filter] at hx hy
        cases x with
        | inl _ => simp at hx
        | inr bx =>
          cases y with
          | inl _ => simp at hy
          | inr by_ => by_contra hne; exact hs hx.1 hy.1 hne
      exact show sL.card ≤ n - 2 ∧ s.card ≤ sL.card + 1 from ⟨hsL_le, by omega⟩
    have hex_inl : ∀ s : Finset (Fin (n - 2) ⊕ Bool),
        (testKMinusTwoI2G n).IsClique (s : Set _) → 2 ≤ s.card →
        ∃ i : Fin (n - 2), Sum.inl i ∈ s := by
      intro s hs hge2
      have hsp := (hsplit s hs).2
      have hpos : 0 < (s.filter
          (fun x ↦ match x with | Sum.inl _ => true | Sum.inr _ => false)).card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter] at hx
      cases x with | inl i => exact ⟨i, hx.1⟩ | inr _ => simp at hx
    refine adjoinEdgeGraph_cliqueFree_of_bounds _ _
      (fun s hs ↦ by have ⟨h1, h2⟩ := hsplit s hs.1; have h3 := hs.2; omega)
      (fun s hs ↦ let ⟨i, hi⟩ := hex_inl s hs.1 (by rw [hs.2]; omega)
        ⟨Sum.inl i, hi, by simp, by simp⟩)
      (fun s hs ↦ let ⟨i, hi⟩ := hex_inl s hs.1 (by rw [hs.2]; omega)
        ⟨Sum.inl i, hi, by simp, by simp⟩)
      (fun s hs ↦ by
        by_cases h4 : 4 ≤ n
        · obtain ⟨i, hi⟩ := hex_inl s hs.1 (by rw [hs.2]; omega)
          exact ⟨Sum.inl i, hi, by simp⟩
        · obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.2]; omega)
          cases x with
          | inl i => exact ⟨Sum.inl i, hx, by simp⟩
          | inr b =>
            cases b
            · exact ⟨Sum.inr false, hx, ne_three_of_isActive_of_lt_four hc₁ h4⟩
            · exact ⟨Sum.inr true, hx, ne_three_of_isActive_of_lt_four hc₂ h4⟩)

private def mkTestK12 {n : ℕ} (hn : 3 ≤ n) (cMaj cMin : Fin 4) (hneq : cMaj ≠ cMin)
    (hc1 : cMaj = 1 ∨ cMaj = 2) (hc2 : cMin = 1 ∨ cMin = 2) :
    ColoredComp n (Fin (n - 2) ⊕ Unit) where
  instFin := inferInstance
  G := ⊤
  col := fun x ↦ match x with | Sum.inl _ => cMaj | Sum.inr _ => cMin
  hcf := adjoinEdgeGraph_cliqueFree_of_bounds _ _
    (fun s hs ↦ by
      have h1 := s.card_le_univ; have h2 := hs.2
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1; omega)
    (fun s hs ↦ by
      have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by
        rw [hs.2]; simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
      rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
      · exact absurd rfl hneq
      · exact ⟨Sum.inr (), by simp [huniv], by simp, by simp⟩
      · exact ⟨Sum.inl ⟨0, by omega⟩, by simp [huniv], by simp, by simp⟩
      · exact absurd rfl hneq)
    (fun s hs ↦ by
      have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by
        rw [hs.2]; simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
      rcases hc1 with rfl | rfl <;> rcases hc2 with rfl | rfl
      · exact absurd rfl hneq
      · exact ⟨Sum.inl ⟨0, by omega⟩, by simp [huniv], by simp, by simp⟩
      · exact ⟨Sum.inr (), by simp [huniv], by simp, by simp⟩
      · exact absurd rfl hneq)
    (fun s hs ↦ by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.2]; omega)
      cases x with
      | inl i => refine ⟨Sum.inl i, hx, ?_⟩; rcases hc1 with rfl | rfl <;> simp
      | inr u => refine ⟨Sum.inr u, hx, ?_⟩; rcases hc2 with rfl | rfl <;> simp)

/-! ### Part 3: Placement Components for `H : SimpleGraph (Fin m)` -/

private def mkPlace00 {n m : ℕ} (hn : 3 ≤ n) (H : SimpleGraph (Fin m)) (hHcf : H.CliqueFree n) :
    ColoredComp n (Fin m) where
  instFin := inferInstance
  G := H
  col := fun _ ↦ 0
  hcf := adjoinEdgeGraph_cliqueFree_of_bounds _ _ hHcf
    (fun s hs ↦ let ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hs.2]; omega)
      ⟨x, hx, by decide, by decide⟩)
    (fun s hs ↦ let ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hs.2]; omega)
      ⟨x, hx, by decide, by decide⟩)
    (fun s hs ↦ let ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hs.2]; omega); ⟨x, hx, by decide⟩)

private def mkPlaceIso {n m : ℕ} (hn : 3 ≤ n) (H : SimpleGraph (Fin m)) (hHcf : H.CliqueFree n)
    (v₀ : Fin m) (c : Fin 4) (hc : IsActive n c) : ColoredComp n (Fin m) where
  instFin := inferInstance
  G := H
  col := fun x ↦ if x = v₀ then c else 0
  hcf := adjoinEdgeGraph_cliqueFree_of_bounds _ _ hHcf
    (fun s hs ↦ let ⟨x, hx, hne⟩ := exists_mem_ne_of_one_lt_card (by rw [hs.2]; omega) v₀
      ⟨x, hx, by simp [hne], by simp [hne]⟩)
    (fun s hs ↦ let ⟨x, hx, hne⟩ := exists_mem_ne_of_one_lt_card (by rw [hs.2]; omega) v₀
      ⟨x, hx, by simp [hne], by simp [hne]⟩)
    (fun s hs ↦ by
      by_cases h4 : 4 ≤ n
      · obtain ⟨x, hx, hne⟩ := exists_mem_ne_of_one_lt_card (by rw [hs.2]; omega) v₀
        exact ⟨x, hx, by simp [hne]⟩
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.2]; omega)
        refine ⟨x, hx, ?_⟩
        by_cases hxv : x = v₀
        · simp [hxv, ne_three_of_isActive_of_lt_four hc h4]
        · simp [hxv])

private def mkPlaceEdge {n m : ℕ} (hn : 3 ≤ n) (H : SimpleGraph (Fin m)) (hHcf : H.CliqueFree n)
    {u₀ v₀ : Fin m} (huv : H.Adj u₀ v₀) (c₁ c₂ : Fin 4)
    (hc₁ : c₁ ≠ 3) (hc₂ : c₂ ≠ 3) (hcond : 4 ≤ n ∨ (c₁ = 1 ∧ c₂ = 2)) :
    ColoredComp n (Fin m) where
  instFin := inferInstance
  G := H
  col := fun x ↦ if x = u₀ then c₁ else if x = v₀ then c₂ else 0
  hcf := by
    have hneuv : u₀ ≠ v₀ := huv.ne
    have hpair_or_out : ∀ (s : Finset (Fin m)), 2 ≤ s.card →
        (∃ x ∈ s, x ≠ u₀ ∧ x ≠ v₀) ∨ s = {u₀, v₀} := by
      intro s hs
      by_cases hsub : s ⊆ ({u₀, v₀} : Finset (Fin m))
      · right; exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hneuv]; exact hs)
      · left; rw [Finset.not_subset] at hsub; rcases hsub with ⟨x, hx, hxnot⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
        exact ⟨x, hx, hxnot⟩
    refine adjoinEdgeGraph_cliqueFree_of_bounds _ _ hHcf ?_ ?_ ?_
    · intro s hs
      rcases hpair_or_out s (by rw [hs.2]; omega) with ⟨x, hx, hxu, hxv⟩ | rfl
      · exact ⟨x, hx, by simp [hxu, hxv], by simp [hxu, hxv]⟩
      · rcases hcond with h4 | ⟨rfl, rfl⟩
        · have hcard := hs.2; rw [Finset.card_pair hneuv] at hcard; omega
        · exact ⟨v₀, by simp, by simp [hneuv.symm], by simp [hneuv.symm]⟩
    · intro s hs
      rcases hpair_or_out s (by rw [hs.2]; omega) with ⟨x, hx, hxu, hxv⟩ | rfl
      · exact ⟨x, hx, by simp [hxu, hxv], by simp [hxu, hxv]⟩
      · rcases hcond with h4 | ⟨rfl, rfl⟩
        · have hcard := hs.2; rw [Finset.card_pair hneuv] at hcard; omega
        · exact ⟨u₀, by simp, by simp, by simp⟩
    · intro s hs
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.2]; omega)
      refine ⟨x, hx, ?_⟩
      split_ifs <;> first | exact hc₁ | exact hc₂ | decide

private lemma induce_cliqueFree {m n : ℕ} {H : SimpleGraph (Fin m)} (hHcf : H.CliqueFree n)
    (P : Set (Fin m)) : (H.induce P).CliqueFree n := by
  classical
  intro s hs
  refine hHcf (s.image Subtype.val) ⟨?_, ?_⟩
  · intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    exact hs.1 hx hy (fun h ↦ hab (congrArg Subtype.val h))
  · rw [Finset.card_image_of_injective _ Subtype.val_injective, hs.2]

private lemma not_all_adj_in_induce_clique {m n : ℕ} (hn : 3 ≤ n) {H : SimpleGraph (Fin m)}
    (hHcf : H.CliqueFree n) {P : Set (Fin m)} (w : Fin m) (hw : w ∉ P)
    {s : Finset {x : Fin m // x ∈ P}} (hs : (H.induce P).IsNClique (n - 1) s) :
    ∃ x ∈ s, ¬ H.Adj w x.1 := by
  classical
  by_contra hall; push Not at hall
  have hwnot : w ∉ s.image Subtype.val := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro x _ hx; exact hw (hx ▸ x.2)
  refine hHcf (insert w (s.image Subtype.val)) ⟨?_, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
      Finset.mem_coe] at ha hb
    rcases ha with rfl | ⟨x, hx, rfl⟩ <;> rcases hb with rfl | ⟨y, hy, rfl⟩
    · exact absurd rfl hab
    · exact hall y hy
    · exact (hall x hx).symm
    · exact hs.1 hx hy (fun h ↦ hab (congrArg Subtype.val h))
  · simp only [Finset.card_insert_of_notMem hwnot,
      Finset.card_image_of_injective _ Subtype.val_injective, hs.2]; omega

private def mkPlaceSingle {n m : ℕ} (hn : 3 ≤ n) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (hHcf : H.CliqueFree n) (v₀ : Fin m) (c : Fin 4) (hc : c = 1 ∨ c = 2) :
    ColoredComp n {x : Fin m // x ≠ v₀} where
  instFin := inferInstance
  G := H.induce {x : Fin m | x ≠ v₀}
  col := fun x ↦ if H.Adj v₀ x.1 then c else 0
  hcf := adjoinEdgeGraph_cliqueFree_of_bounds _ _ (induce_cliqueFree hHcf _)
    (fun s hs ↦ by
      rcases hc with rfl | rfl
      · obtain ⟨x, hx, hna⟩ := not_all_adj_in_induce_clique hn hHcf v₀ (by simp) hs
        exact ⟨x, hx, by simp [hna], by simp [hna]⟩
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.2]; omega)
        refine ⟨x, hx, ?_, ?_⟩ <;> split_ifs <;> decide)
    (fun s hs ↦ by
      rcases hc with rfl | rfl
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.2]; omega)
        refine ⟨x, hx, ?_, ?_⟩ <;> split_ifs <;> decide
      · obtain ⟨x, hx, hna⟩ := not_all_adj_in_induce_clique hn hHcf v₀ (by simp) hs
        exact ⟨x, hx, by simp [hna], by simp [hna]⟩)
    (fun s hs ↦ by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by rw [hs.2]; omega)
      refine ⟨x, hx, ?_⟩; rcases hc with rfl | rfl <;> split_ifs <;> decide)

private def mkPlaceAB {n m : ℕ} (hn : 3 ≤ n) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (hHcf : H.CliqueFree n) {u₀ v₀ : Fin m} (huv : H.Adj u₀ v₀) :
    ColoredComp n {x : Fin m // x ≠ u₀ ∧ x ≠ v₀} where
  instFin := inferInstance
  G := H.induce {x : Fin m | x ≠ u₀ ∧ x ≠ v₀}
  col := fun x ↦
    if H.Adj u₀ x.1 then (if H.Adj v₀ x.1 then 3 else 1)
    else (if H.Adj v₀ x.1 then 2 else 0)
  hcf := adjoinEdgeGraph_cliqueFree_of_bounds _ _ (induce_cliqueFree hHcf _)
    (fun s hs ↦ by
      obtain ⟨x, hx, hna⟩ := not_all_adj_in_induce_clique hn hHcf u₀ (by simp) hs
      refine ⟨x, hx, ?_, ?_⟩ <;> simp only [hna, ↓reduceIte] <;> split_ifs <;> decide)
    (fun s hs ↦ by
      obtain ⟨x, hx, hna⟩ := not_all_adj_in_induce_clique hn hHcf v₀ (by simp) hs
      refine ⟨x, hx, ?_, ?_⟩ <;> simp only [hna, ↓reduceIte] <;> split_ifs <;> decide)
    (fun s hs ↦ by
      by_contra hall; push Not at hall
      have huvadj : ∀ x ∈ s, H.Adj u₀ x.1 ∧ H.Adj v₀ x.1 := fun x hx ↦ by
        have hcol := hall x hx
        by_cases hu : H.Adj u₀ x.1 <;> by_cases hv : H.Adj v₀ x.1 <;>
          simp [hu, hv] at hcol ⊢
      have hunot : u₀ ∉ insert v₀ (s.image Subtype.val) := by
        simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and]
        exact ⟨huv.ne, fun x _ hx ↦ x.2.1 hx⟩
      have hvnot : v₀ ∉ s.image Subtype.val := by
        simp only [Finset.mem_image, not_exists, not_and]
        intro x _ hx; exact x.2.2 hx
      refine hHcf (insert u₀ (insert v₀ (s.image Subtype.val))) ⟨?_, ?_⟩
      · intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
          Finset.mem_coe] at ha hb
        rcases ha with rfl | rfl | ⟨x, hx, rfl⟩ <;> rcases hb with rfl | rfl | ⟨y, hy, rfl⟩
        · exact absurd rfl hab
        · exact huv
        · exact (huvadj y hy).1
        · exact huv.symm
        · exact absurd rfl hab
        · exact (huvadj y hy).2
        · exact (huvadj x hx).1.symm
        · exact (huvadj x hx).2.symm
        · exact hs.1 hx hy (fun h ↦ hab (congrArg Subtype.val h))
      · simp only [Finset.card_insert_of_notMem hunot, Finset.card_insert_of_notMem hvnot,
          Finset.card_image_of_injective _ Subtype.val_injective, hs.2]; omega)

/-! ### Part 4: Component Index, `CanonCtx`, and Factored Test Lemmas -/

private inductive CompTag (n : ℕ) : Type
  | testIndep
  | testClique0
  | testCliquePlus (c : {c : Fin 4 // IsActive n c})
  | testKMinusTwoI2 (p : {p : Fin 4 × Fin 4 // IsActive n p.1 ∧ IsActive n p.2 ∧ p.1 ≤ p.2})
  | testK12a
  | testK12b
  | place00
  | placeIso (c : {c : Fin 4 // IsActive n c})
  | placeEdge12
  | placeEdge11 (h4 : 4 ≤ n)
  | placeEdge22 (h4 : 4 ≤ n)
  | placeA1
  | placeB2
  | placeAB

private abbrev compV (n m : ℕ) (u₀ v₀ : Fin m) : CompTag n → Type
  | .testIndep => Fin n
  | .testClique0 => Fin (n - 1)
  | .testCliquePlus _ => Fin (n - 1) ⊕ Unit
  | .testKMinusTwoI2 _ => Fin (n - 2) ⊕ Bool
  | .testK12a => Fin (n - 2) ⊕ Unit
  | .testK12b => Fin (n - 2) ⊕ Unit
  | .place00 => Fin m
  | .placeIso _ => Fin m
  | .placeEdge12 => Fin m
  | .placeEdge11 _ => Fin m
  | .placeEdge22 _ => Fin m
  | .placeA1 => {x : Fin m // x ≠ v₀}
  | .placeB2 => {x : Fin m // x ≠ v₀}
  | .placeAB => {x : Fin m // x ≠ u₀ ∧ x ≠ v₀}

private def CompTag.toFin {n : ℕ} : CompTag n → Fin 35
  | .testIndep => ⟨0, by decide⟩
  | .testClique0 => ⟨1, by decide⟩
  | .testCliquePlus c => ⟨2 + c.1.val, by omega⟩
  | .testKMinusTwoI2 p => ⟨6 + 4 * p.1.1.val + p.1.2.val, by omega⟩
  | .testK12a => ⟨22, by decide⟩
  | .testK12b => ⟨23, by decide⟩
  | .place00 => ⟨24, by decide⟩
  | .placeIso c => ⟨25 + c.1.val, by omega⟩
  | .placeEdge12 => ⟨29, by decide⟩
  | .placeEdge11 _ => ⟨30, by decide⟩
  | .placeEdge22 _ => ⟨31, by decide⟩
  | .placeA1 => ⟨32, by decide⟩
  | .placeB2 => ⟨33, by decide⟩
  | .placeAB => ⟨34, by decide⟩

private lemma CompTag.toFin_injective {n : ℕ} : Function.Injective (@CompTag.toFin n) := by
  intro x y h
  have hv := congrArg Fin.val h
  cases x <;> cases y <;> simp only [CompTag.toFin] at hv
  all_goals first
    | rfl
    | omega
    | (congr 1; apply Subtype.ext; exact Fin.ext (by omega))
    | (congr 1; apply Subtype.ext; apply Prod.ext <;> exact Fin.ext (by omega))

private def buildComps {n m : ℕ} (hn : 3 ≤ n) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj]
    (hHcf : H.CliqueFree n) {u₀ v₀ : Fin m} (huv : H.Adj u₀ v₀) :
    ∀ t : CompTag n, ColoredComp n (compV n m u₀ v₀ t)
  | .testIndep => mkTestIndep hn
  | .testClique0 => mkTestClique0 hn
  | .testCliquePlus c => mkTestCliquePlus hn c.1 c.2
  | .testKMinusTwoI2 p => mkTestKMinusTwoI2 hn p.1.1 p.1.2 p.2.1 p.2.2.1
  | .testK12a => mkTestK12 hn 1 2 (by decide) (Or.inl rfl) (Or.inr rfl)
  | .testK12b => mkTestK12 hn 2 1 (by decide) (Or.inr rfl) (Or.inl rfl)
  | .place00 => mkPlace00 hn H hHcf
  | .placeIso c => mkPlaceIso hn H hHcf v₀ c.1 c.2
  | .placeEdge12 => mkPlaceEdge hn H hHcf huv 1 2 (by decide) (by decide) (Or.inr ⟨rfl, rfl⟩)
  | .placeEdge11 h4 => mkPlaceEdge hn H hHcf huv 1 1 (by decide) (by decide) (Or.inl h4)
  | .placeEdge22 h4 => mkPlaceEdge hn H hHcf huv 2 2 (by decide) (by decide) (Or.inl h4)
  | .placeA1 => mkPlaceSingle hn H hHcf v₀ 1 (Or.inl rfl)
  | .placeB2 => mkPlaceSingle hn H hHcf v₀ 2 (Or.inr rfl)
  | .placeAB => mkPlaceAB hn H hHcf huv

/-- Bundled canonical embedding data on `Σ t, compV n m u₀ v₀ t` to keep each case-analysis
helper lemma small and fast to elaborate. -/
private structure CanonCtx {n m : ℕ} {V : Type w} (hn : 3 ≤ n) (G : SimpleGraph V)
    (H : SimpleGraph (Fin m)) [DecidableRel H.Adj] (hHcf : H.CliqueFree n)
    {u₀ v₀ : Fin m} (huv : H.Adj u₀ v₀) (g₀ : Equiv.Perm V) (a b : V) where
  eB : (Σ t : CompTag n, compV n m u₀ v₀ t) → V
  ga : Fin 4 → Bool
  gb : Fin 4 → Bool
  ge : Fin 4 → Fin 4 → Bool → Bool
  heB_inj : Function.Injective eB
  heB_a : ∀ x, eB x ≠ a
  heB_b : ∀ x, eB x ≠ b
  heB_adj : ∀ x y, G.Adj (eB x) (eB y) ↔ (unionG (buildComps hn H hHcf huv)).Adj x y
  heB_adja : ∀ x, G.Adj a (eB x) ↔
    unionCol (buildComps hn H hHcf huv) x = 1 ∨ unionCol (buildComps hn H hHcf huv) x = 3
  heB_adjb : ∀ x, G.Adj b (eB x) ↔
    unionCol (buildComps hn H hHcf huv) x = 2 ∨ unionCol (buildComps hn H hHcf huv) x = 3
  hga : ∀ x, G.Adj (g₀ a) (g₀ (eB x)) ↔ ga (unionCol (buildComps hn H hHcf huv) x) = true
  hgb : ∀ x, G.Adj (g₀ b) (g₀ (eB x)) ↔ gb (unionCol (buildComps hn H hHcf huv) x) = true
  hge_le : ∀ x y, x ≠ y →
    unionCol (buildComps hn H hHcf huv) x ≤ unionCol (buildComps hn H hHcf huv) y →
    ∀ bAdj : Bool, ((unionG (buildComps hn H hHcf huv)).Adj x y ↔ bAdj = true) →
    (G.Adj (g₀ (eB x)) (g₀ (eB y)) ↔
      ge (unionCol (buildComps hn H hHcf huv) x) (unionCol (buildComps hn H hHcf huv) y) bAdj =
        true)

private lemma clique_contra_of_inj {n : ℕ} {V : Type w} {G : SimpleGraph V} (hCF : G.CliqueFree n)
    {α : Type} [Fintype α] (hcard : Fintype.card α = n) (f : α → V)
    (hfinj : Function.Injective f) (hfadj : ∀ i j : α, i ≠ j → G.Adj (f i) (f j)) : False := by
  classical
  refine hCF (Finset.univ.image f) ⟨?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact hfadj i j (fun h ↦ hxy (by rw [h]))
  · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, hcard]

section CanonCtxTests

variable {n m : ℕ} {V : Type w} {hn : 3 ≤ n} {G : SimpleGraph V}
  {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] {hHcf : H.CliqueFree n}
  {u₀ v₀ : Fin m} {huv : H.Adj u₀ v₀} {g₀ : Equiv.Perm V} {a b : V}

private lemma CanonCtx.ge_false_symm (ctx : CanonCtx hn G H hHcf huv g₀ a b)
    {x y : Σ t : CompTag n, compV n m u₀ v₀ t} (hne : x ≠ y)
    (hna : ¬ (unionG (buildComps hn H hHcf huv)).Adj x y)
    (hzero : ∀ c₁ c₂ : Fin 4, c₁ ≤ c₂ →
      ((c₁ = unionCol (buildComps hn H hHcf huv) x ∧
        c₂ = unionCol (buildComps hn H hHcf huv) y) ∨
       (c₁ = unionCol (buildComps hn H hHcf huv) y ∧
        c₂ = unionCol (buildComps hn H hHcf huv) x)) →
      ctx.ge c₁ c₂ false = false) :
    ¬ G.Adj (g₀ (ctx.eB x)) (g₀ (ctx.eB y)) := by
  rcases le_total (unionCol (buildComps hn H hHcf huv) x)
      (unionCol (buildComps hn H hHcf huv) y) with hle | hle
  · have h := ctx.hge_le x y hne hle false (by simp [hna])
    rw [hzero _ _ hle (Or.inl ⟨rfl, rfl⟩)] at h; simpa using h
  · have h := ctx.hge_le y x hne.symm hle false (by simp [SimpleGraph.adj_comm, hna])
    rw [hzero _ _ hle (Or.inr ⟨rfl, rfl⟩), G.adj_comm] at h; simpa using h

private lemma CanonCtx.ge00_false (ctx : CanonCtx hn G H hHcf huv g₀ a b)
    (hCF : G.CliqueFree n) : ctx.ge 0 0 false = false := by
  by_contra hne
  have ht : ctx.ge 0 0 false = true := by cases h : ctx.ge 0 0 false <;> simp_all
  refine clique_contra_of_inj hCF (Fintype.card_fin n)
    (fun i : Fin n ↦ g₀ (ctx.eB ⟨.testIndep, i⟩))
    (fun i j h ↦ eq_of_heq (Sigma.mk.inj (ctx.heB_inj (g₀.injective h))).2)
    (fun i j hij ↦ ?_)
  have h := ctx.hge_le ⟨.testIndep, i⟩ ⟨.testIndep, j⟩ (sigma_mk_ne hij) (le_refl _) false
    (by simp [unionG_adj_same, buildComps, mkTestIndep])
  simpa [unionCol, buildComps, mkTestIndep, ht] using h

private lemma CanonCtx.g_zero_false (ctx : CanonCtx hn G H hHcf huv g₀ a b)
    (hCF : G.CliqueFree n) (h00 : ctx.ge 0 0 true = true)
    (v : V) (hv : ∀ x, ctx.eB x ≠ v) (gv : Bool)
    (hgv : ∀ x, unionCol (buildComps hn H hHcf huv) x = 0 →
      (G.Adj (g₀ v) (g₀ (ctx.eB x)) ↔ gv = true)) : gv = false := by
  by_contra hne
  have ht : gv = true := by cases h : gv <;> simp_all
  refine clique_contra_of_inj hCF (α := Fin (n - 1) ⊕ Unit)
    (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
    (fun x ↦ match x with | Sum.inl i => g₀ (ctx.eB ⟨.testClique0, i⟩) | Sum.inr _ => g₀ v)
    (fun x y h ↦ by
      cases x with
      | inl i =>
        cases y with
        | inl j => congr 1; exact eq_of_heq (Sigma.mk.inj (ctx.heB_inj (g₀.injective h))).2
        | inr _ => exact absurd (g₀.injective h) (hv _)
      | inr _ =>
        cases y with
        | inl _ => exact absurd (g₀.injective h).symm (hv _)
        | inr _ => rfl)
    (fun x y hne ↦ by
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          have hij : i ≠ j := fun h ↦ hne (by rw [h])
          have h := ctx.hge_le ⟨.testClique0, i⟩ ⟨.testClique0, j⟩ (sigma_mk_ne hij) (le_refl _)
            true (by simp [unionG_adj_same, buildComps, mkTestClique0, hij])
          simpa [unionCol, buildComps, mkTestClique0, h00] using h
        | inr _ =>
          rw [G.adj_comm]; exact (hgv ⟨.testClique0, i⟩ rfl).mpr ht
      | inr _ =>
        cases y with
        | inl j => exact (hgv ⟨.testClique0, j⟩ rfl).mpr ht
        | inr _ => exact absurd rfl hne)

private lemma CanonCtx.ge0c_false (ctx : CanonCtx hn G H hHcf huv g₀ a b)
    (hCF : G.CliqueFree n) (h00 : ctx.ge 0 0 true = true)
    (c : Fin 4) (hc : IsActive n c) : ctx.ge 0 c false = false := by
  by_contra hne
  have ht : ctx.ge 0 c false = true := by cases h : ctx.ge 0 c false <;> simp_all
  let tag : CompTag n := .testCliquePlus ⟨c, hc⟩
  refine clique_contra_of_inj hCF (α := Fin (n - 1) ⊕ Unit)
    (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
    (fun x ↦ g₀ (ctx.eB ⟨tag, x⟩))
    (fun x y h ↦ eq_of_heq (Sigma.mk.inj (ctx.heB_inj (g₀.injective h))).2)
    (fun x y hne ↦ by
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          have hij : i ≠ j := fun h ↦ hne (by rw [h])
          have h := ctx.hge_le ⟨tag, Sum.inl i⟩ ⟨tag, Sum.inl j⟩ (sigma_mk_ne hne)
            (le_refl _) true
            (by simp [unionG_adj_same, buildComps, tag, mkTestCliquePlus, testCliquePlusG, hij])
          simpa [unionCol, buildComps, tag, mkTestCliquePlus, h00] using h
        | inr u =>
          have h := ctx.hge_le ⟨tag, Sum.inl i⟩ ⟨tag, Sum.inr u⟩ (sigma_mk_ne hne)
            (Fin.zero_le c) false
            (by simp [unionG_adj_same, buildComps, tag, mkTestCliquePlus, testCliquePlusG])
          simpa [unionCol, buildComps, tag, mkTestCliquePlus, ht] using h
      | inr u =>
        cases y with
        | inl j =>
          rw [G.adj_comm]
          have h := ctx.hge_le ⟨tag, Sum.inl j⟩ ⟨tag, Sum.inr u⟩ (sigma_mk_ne hne.symm)
            (Fin.zero_le c) false
            (by simp [unionG_adj_same, buildComps, tag, mkTestCliquePlus, testCliquePlusG])
          simpa [unionCol, buildComps, tag, mkTestCliquePlus, ht] using h
        | inr _ => exact absurd rfl hne)

private lemma CanonCtx.ge_act_false (ctx : CanonCtx hn G H hHcf huv g₀ a b)
    (hCF : G.CliqueFree n) (h00 : ctx.ge 0 0 true = true)
    (h0c : ∀ c : Fin 4, IsActive n c → ctx.ge 0 c true = true)
    (c₁ c₂ : Fin 4) (hc₁ : IsActive n c₁) (hc₂ : IsActive n c₂) (hle : c₁ ≤ c₂) :
    ctx.ge c₁ c₂ false = false := by
  by_contra hne
  have ht : ctx.ge c₁ c₂ false = true := by cases h : ctx.ge c₁ c₂ false <;> simp_all
  let tag : CompTag n := .testKMinusTwoI2 ⟨(c₁, c₂), hc₁, hc₂, hle⟩
  refine clique_contra_of_inj hCF (α := Fin (n - 2) ⊕ Bool)
    (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]; omega)
    (fun x ↦ g₀ (ctx.eB ⟨tag, x⟩))
    (fun x y h ↦ eq_of_heq (Sigma.mk.inj (ctx.heB_inj (g₀.injective h))).2)
    (fun x y hne ↦ by
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          have hij : i ≠ j := fun h ↦ hne (by rw [h])
          have h := ctx.hge_le ⟨tag, Sum.inl i⟩ ⟨tag, Sum.inl j⟩ (sigma_mk_ne hne)
            (le_refl _) true
            (by simp [unionG_adj_same, buildComps, tag, mkTestKMinusTwoI2, testKMinusTwoI2G, hij])
          simpa [unionCol, buildComps, tag, mkTestKMinusTwoI2, h00] using h
        | inr by_ =>
          cases by_
          · have h := ctx.hge_le ⟨tag, Sum.inl i⟩ ⟨tag, Sum.inr false⟩ (sigma_mk_ne hne)
              (Fin.zero_le c₁) true
              (by simp [unionG_adj_same, buildComps, tag, mkTestKMinusTwoI2, testKMinusTwoI2G])
            simpa [unionCol, buildComps, tag, mkTestKMinusTwoI2, h0c c₁ hc₁] using h
          · have h := ctx.hge_le ⟨tag, Sum.inl i⟩ ⟨tag, Sum.inr true⟩ (sigma_mk_ne hne)
              (Fin.zero_le c₂) true
              (by simp [unionG_adj_same, buildComps, tag, mkTestKMinusTwoI2, testKMinusTwoI2G])
            simpa [unionCol, buildComps, tag, mkTestKMinusTwoI2, h0c c₂ hc₂] using h
      | inr bx =>
        cases y with
        | inl j =>
          rw [G.adj_comm]
          cases bx
          · have h := ctx.hge_le ⟨tag, Sum.inl j⟩ ⟨tag, Sum.inr false⟩ (sigma_mk_ne hne.symm)
              (Fin.zero_le c₁) true
              (by simp [unionG_adj_same, buildComps, tag, mkTestKMinusTwoI2, testKMinusTwoI2G])
            simpa [unionCol, buildComps, tag, mkTestKMinusTwoI2, h0c c₁ hc₁] using h
          · have h := ctx.hge_le ⟨tag, Sum.inl j⟩ ⟨tag, Sum.inr true⟩ (sigma_mk_ne hne.symm)
              (Fin.zero_le c₂) true
              (by simp [unionG_adj_same, buildComps, tag, mkTestKMinusTwoI2, testKMinusTwoI2G])
            simpa [unionCol, buildComps, tag, mkTestKMinusTwoI2, h0c c₂ hc₂] using h
        | inr by_ =>
          cases bx <;> cases by_
          · exact absurd rfl hne
          · have h := ctx.hge_le ⟨tag, Sum.inr false⟩ ⟨tag, Sum.inr true⟩ (sigma_mk_ne hne)
              hle false
              (by simp [unionG_adj_same, buildComps, tag, mkTestKMinusTwoI2, testKMinusTwoI2G])
            simpa [unionCol, buildComps, tag, mkTestKMinusTwoI2, ht] using h
          · rw [G.adj_comm]
            have h := ctx.hge_le ⟨tag, Sum.inr false⟩ ⟨tag, Sum.inr true⟩ (sigma_mk_ne hne.symm)
              hle false
              (by simp [unionG_adj_same, buildComps, tag, mkTestKMinusTwoI2, testKMinusTwoI2G])
            simpa [unionCol, buildComps, tag, mkTestKMinusTwoI2, ht] using h
          · exact absurd rfl hne)

private lemma CanonCtx.ga2_gb1_false (ctx : CanonCtx hn G H hHcf huv g₀ a b)
    (hCF : G.CliqueFree n) (hge12 : ctx.ge 1 2 true = true)
    (hge11 : 4 ≤ n → ctx.ge 1 1 true = true)
    (hge22 : 4 ≤ n → ctx.ge 2 2 true = true)
    (hga1 : ctx.ga 1 = true) (hgb2 : ctx.gb 2 = true) :
    ctx.ga 2 = false ∧ ctx.gb 1 = false := by
  have helper : ∀ (tag : CompTag n) (v : V) (hv : ∀ x, ctx.eB x ≠ v)
      (hV : compV n m u₀ v₀ tag = (Fin (n - 2) ⊕ Unit))
      (hG : ∀ x y : Fin (n - 2) ⊕ Unit,
        (unionG (buildComps hn H hHcf huv)).Adj ⟨tag, cast hV.symm x⟩ ⟨tag, cast hV.symm y⟩ ↔
        x ≠ y)
      (cMaj cMin : Fin 4)
      (hcolL : ∀ i : Fin (n - 2),
        unionCol (buildComps hn H hHcf huv) ⟨tag, cast hV.symm (Sum.inl i)⟩ = cMaj)
      (hcolR : unionCol (buildComps hn H hHcf huv) ⟨tag, cast hV.symm (Sum.inr ())⟩ = cMin)
      (hMajMaj : 4 ≤ n → ctx.ge cMaj cMaj true = true)
      (hMajMin : (cMaj ≤ cMin ∧ ctx.ge cMaj cMin true = true) ∨
        (cMin ≤ cMaj ∧ ctx.ge cMin cMaj true = true))
      (gv : Fin 4 → Bool)
      (hgv : ∀ x, G.Adj (g₀ v) (g₀ (ctx.eB x)) ↔
        gv (unionCol (buildComps hn H hHcf huv) x) = true)
      (hgMaj : gv cMaj = true), gv cMin = false := by
    intro tag v hv hV hG cMaj cMin hcolL hcolR hMajMaj hMajMin gv hgv hgMaj
    by_contra hne
    have ht : gv cMin = true := by cases h : gv cMin <;> simp_all
    refine clique_contra_of_inj hCF (α := (Fin (n - 2) ⊕ Unit) ⊕ Unit)
      (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
      (fun x ↦ match x with | Sum.inl y => g₀ (ctx.eB ⟨tag, cast hV.symm y⟩) | Sum.inr _ => g₀ v)
      (fun x y h ↦ by
        cases x with
        | inl x' =>
          cases y with
          | inl y' =>
            congr 1
            exact (cast_inj _).mp (eq_of_heq (Sigma.mk.inj (ctx.heB_inj (g₀.injective h))).2)
          | inr _ => exact absurd (g₀.injective h) (hv _)
        | inr _ =>
          cases y with
          | inl _ => exact absurd (g₀.injective h).symm (hv _)
          | inr _ => rfl)
      (fun x y hne ↦ by
        cases x with
        | inl x' =>
          cases y with
          | inl y' =>
            have hxy : x' ≠ y' := fun h ↦ hne (by rw [h])
            have hsig : (⟨tag, cast hV.symm x'⟩ : Σ t, compV n m u₀ v₀ t) ≠
                ⟨tag, cast hV.symm y'⟩ :=
              fun heq ↦ hxy ((cast_inj _).mp (eq_of_heq (Sigma.mk.inj heq).2))
            cases x' with
            | inl i =>
              cases y' with
              | inl j =>
                have hij : i ≠ j := fun h ↦ hxy (by rw [h])
                have h4 : 4 ≤ n := by have := i.2; have := j.2; omega
                have h := ctx.hge_le _ _ hsig (by rw [hcolL i, hcolL j]) true
                  (by rw [hG]; simp [hxy])
                rw [hcolL i, hcolL j, hMajMaj h4] at h; exact h.mpr rfl
              | inr u =>
                rcases hMajMin with ⟨hle, hge⟩ | ⟨hle, hge⟩
                · have h := ctx.hge_le _ _ hsig (by rw [hcolL i, hcolR]; exact hle) true
                    (by rw [hG]; simp [hxy])
                  rw [hcolL i, hcolR, hge] at h; exact h.mpr rfl
                · rw [G.adj_comm]
                  have h := ctx.hge_le _ _ hsig.symm (by rw [hcolL i, hcolR]; exact hle) true
                    (by rw [hG]; simp [hxy.symm])
                  rw [hcolL i, hcolR, hge] at h; exact h.mpr rfl
            | inr u =>
              cases y' with
              | inl j =>
                rcases hMajMin with ⟨hle, hge⟩ | ⟨hle, hge⟩
                · rw [G.adj_comm]
                  have h := ctx.hge_le _ _ hsig.symm (by rw [hcolL j, hcolR]; exact hle) true
                    (by rw [hG]; simp [hxy.symm])
                  rw [hcolL j, hcolR, hge] at h; exact h.mpr rfl
                · have h := ctx.hge_le _ _ hsig (by rw [hcolL j, hcolR]; exact hle) true
                    (by rw [hG]; simp [hxy])
                  rw [hcolL j, hcolR, hge] at h; exact h.mpr rfl
              | inr _ => exact absurd rfl hxy
          | inr _ =>
            rw [G.adj_comm]
            cases x' with
            | inl i => rw [hgv, hcolL i]; exact hgMaj
            | inr u => rw [hgv, hcolR]; exact ht
        | inr _ =>
          cases y with
          | inl y' =>
            cases y' with
            | inl i => rw [hgv, hcolL i]; exact hgMaj
            | inr u => rw [hgv, hcolR]; exact ht
          | inr _ => exact absurd rfl hne)
  exact ⟨helper .testK12a a ctx.heB_a rfl
      (fun _ _ ↦ by rw [cast_eq, cast_eq, unionG_adj_same]; rfl)
      1 2 (fun _ ↦ rfl) rfl hge11 (Or.inl ⟨by decide, hge12⟩) ctx.ga ctx.hga hga1,
    helper .testK12b b ctx.heB_b rfl
      (fun _ _ ↦ by rw [cast_eq, cast_eq, unionG_adj_same]; rfl)
      2 1 (fun _ ↦ rfl) rfl hge22 (Or.inr ⟨by decide, hge12⟩) ctx.gb ctx.hgb hgb2⟩

end CanonCtxTests

/-! ### Part 5: Factored Placement Lemmas and Edge-Count Decrease -/

/-- Existence of a graph embedding of `H` into `G` whose image under `g₀` creates no new edges
and destroys the distinguished edge `u₀ ~ v₀`. -/
private def HasGoodPlacement {m : ℕ} {V : Type w} (G : SimpleGraph V) (H : SimpleGraph (Fin m))
    (u₀ v₀ : Fin m) (g₀ : Equiv.Perm V) : Prop :=
  ∃ φ : Fin m → V,
    Function.Injective φ ∧
    (∀ i j : Fin m, G.Adj (φ i) (φ j) ↔ H.Adj i j) ∧
    (∀ i j : Fin m, ¬ H.Adj i j → ¬ G.Adj (g₀ (φ i)) (g₀ (φ j))) ∧
    ¬ G.Adj (g₀ (φ u₀)) (g₀ (φ v₀))

private lemma edge_decrease_of_placement
    {m : ℕ} {V : Type w} [DecidableEq V] {G : SimpleGraph V}
    (hUltra : @Language.IsUltrahomogeneous Language.graph V G.structure)
    {L0 : Language.{u, v}} {S0 : L0.Structure V}
    (hRed : ∀ f : G ≃g G, ∃ g : @Language.Equiv L0 V V S0 S0, g.toEquiv = f.toEquiv)
    {g₀ : Equiv.Perm V} (hg₀ : ∃ g : @Language.Equiv L0 V V S0 S0, g.toEquiv = g₀)
    {S : Finset V} (eS : Fin m ≃ {x : V // x ∈ S})
    {H : SimpleGraph (Fin m)} (hH : ∀ i j, H.Adj i j ↔ G.Adj (eS i).1 (eS j).1)
    {u₀ v₀ : Fin m} (huv : H.Adj u₀ v₀)
    (hPlace : HasGoodPlacement G H u₀ v₀ g₀) :
    ∃ h : Equiv.Perm V,
      (∃ g : @Language.Equiv L0 V V S0 S0, g.toEquiv = h) ∧
      orderedEdgePairCount G (S.image h) < orderedEdgePairCount G S := by
  rcases hPlace with ⟨φ, hφ_inj, hφ_adj, hφ_non, hφ_destr⟩
  let ψ : V → V := fun x ↦ if hx : x ∈ S then φ (eS.symm ⟨x, hx⟩) else x
  obtain ⟨σ, hσ⟩ := exists_graphIso_of_finset_map hUltra S ψ
    (fun x hx y hy hxy ↦ by
      simp only [ψ, hx, hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (eS.symm.injective (hφ_inj hxy)))
    (fun x hx y hy ↦ by
      simp only [ψ, hx, hy, ↓reduceDIte]; rw [hφ_adj, hH]; simp)
  have hAut : ∃ g : @Language.Equiv L0 V V S0 S0, g.toEquiv = g₀ * σ.toEquiv := by
    rcases hg₀ with ⟨g₁, rfl⟩
    rcases hRed σ with ⟨g₂, hg₂⟩
    exact ⟨g₁.comp g₂, by rw [← hg₂]; rfl⟩
  refine ⟨g₀ * σ.toEquiv, hAut, ?_⟩
  refine orderedEdgePairCount_image_lt_of_strict_subset G S (g₀ * σ.toEquiv) ?_
    (eS u₀).2 (eS v₀).2 ((hH u₀ v₀).mp huv) ?_
  · intro x hx y hy hadj; by_contra hna
    have hσx : (g₀ * σ.toEquiv) x = g₀ (φ (eS.symm ⟨x, hx⟩)) := by
      simp only [Equiv.Perm.mul_apply]; change g₀ (σ x) = _; rw [hσ x hx]; simp [ψ, hx]
    have hσy : (g₀ * σ.toEquiv) y = g₀ (φ (eS.symm ⟨y, hy⟩)) := by
      simp only [Equiv.Perm.mul_apply]; change g₀ (σ y) = _; rw [hσ y hy]; simp [ψ, hy]
    rw [hσx, hσy] at hadj
    have hHna : ¬ H.Adj (eS.symm ⟨x, hx⟩) (eS.symm ⟨y, hy⟩) := by
      rw [hH]; simpa using hna
    exact hφ_non _ _ hHna hadj
  · have hσx : (g₀ * σ.toEquiv) (eS u₀).1 = g₀ (φ u₀) := by
      simp only [Equiv.Perm.mul_apply]; change g₀ (σ (eS u₀).1) = _
      rw [hσ (eS u₀).1 (eS u₀).2]; simp [ψ, (eS u₀).2]
    have hσy : (g₀ * σ.toEquiv) (eS v₀).1 = g₀ (φ v₀) := by
      simp only [Equiv.Perm.mul_apply]; change g₀ (σ (eS v₀).1) = _
      rw [hσ (eS v₀).1 (eS v₀).2]; simp [ψ, (eS v₀).2]
    rw [hσx, hσy]; exact hφ_destr

section CanonCtxPlacements

variable {n m : ℕ} {V : Type w} {hn : 3 ≤ n} {G : SimpleGraph V}
  {H : SimpleGraph (Fin m)} [DecidableRel H.Adj] {hHcf : H.CliqueFree n}
  {u₀ v₀ : Fin m} {huv : H.Adj u₀ v₀} {g₀ : Equiv.Perm V} {a b : V}

private lemma CanonCtx.placement_of_place00 (ctx : CanonCtx hn G H hHcf huv g₀ a b)
    (hge00_f : ctx.ge 0 0 false = false) (hge00_t : ctx.ge 0 0 true = false) :
    HasGoodPlacement G H u₀ v₀ g₀ := by
  refine ⟨fun i ↦ ctx.eB ⟨.place00, i⟩,
    fun i j h ↦ eq_of_heq (Sigma.mk.inj (ctx.heB_inj h)).2,
    fun i j ↦ by rw [ctx.heB_adj, unionG_adj_same]; rfl,
    fun i j hna ↦ ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij; exact G.loopless.irrefl _
    · refine ctx.ge_false_symm (sigma_mk_ne hij)
        (by rw [unionG_adj_same]; exact hna) ?_
      intro _ _ _ hc; rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hge00_f
  · have h := ctx.hge_le ⟨.place00, u₀⟩ ⟨.place00, v₀⟩ (sigma_mk_ne huv.ne) (le_refl _) true
      (by rw [unionG_adj_same]; simp [buildComps, mkPlace00, huv])
    simpa [unionCol, buildComps, mkPlace00, hge00_t] using h

private lemma CanonCtx.placement_of_placeIso (ctx : CanonCtx hn G H hHcf huv g₀ a b)
    (hge00_f : ctx.ge 0 0 false = false)
    {c : Fin 4} (hc : IsActive n c)
    (hge0c_f : ctx.ge 0 c false = false) (hct : ctx.ge 0 c true = false) :
    HasGoodPlacement G H u₀ v₀ g₀ := by
  let tag : CompTag n := .placeIso ⟨c, hc⟩
  refine ⟨fun i ↦ ctx.eB ⟨tag, i⟩,
    fun i j h ↦ eq_of_heq (Sigma.mk.inj (ctx.heB_inj h)).2,
    fun i j ↦ by rw [ctx.heB_adj, unionG_adj_same]; rfl,
    fun i j hna ↦ ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij; exact G.loopless.irrefl _
    · refine ctx.ge_false_symm (sigma_mk_ne hij)
        (by rw [unionG_adj_same]; exact hna) ?_
      intro c₁ c₂ hle hpair
      have hci : unionCol (buildComps hn H hHcf huv) ⟨tag, i⟩ = if i = v₀ then c else 0 := rfl
      have hcj : unionCol (buildComps hn H hHcf huv) ⟨tag, j⟩ = if j = v₀ then c else 0 := rfl
      by_cases hi : i = v₀ <;> by_cases hj : j = v₀
      · exact absurd (hi.trans hj.symm) hij
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hci, hcj] at hle; simp only [hi, hj, ↓reduceIte] at hle
          exact absurd hle (not_le.mpr (isActive_pos hc))
        · rw [hci, hcj]; simp only [hi, hj, ↓reduceIte]; exact hge0c_f
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hci, hcj]; simp only [hi, hj, ↓reduceIte]; exact hge0c_f
        · rw [hci, hcj] at hle; simp only [hi, hj, ↓reduceIte] at hle
          exact absurd hle (not_le.mpr (isActive_pos hc))
      · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (rw [hci, hcj]; simp only [hi, hj, ↓reduceIte]; exact hge00_f)
  · have h := ctx.hge_le ⟨tag, u₀⟩ ⟨tag, v₀⟩ (sigma_mk_ne huv.ne)
      (by simp [unionCol, buildComps, tag, mkPlaceIso, huv.ne]) true
      (by rw [unionG_adj_same]; simp [buildComps, tag, mkPlaceIso, huv])
    simpa [unionCol, buildComps, tag, mkPlaceIso, huv.ne, hct] using h

private lemma CanonCtx.placement_of_placeEdge (ctx : CanonCtx hn G H hHcf huv g₀ a b)
    (hge_all_f : ∀ c₁ c₂ : Fin 4, c₁ ≤ c₂ →
      (c₁ = 0 ∨ IsActive n c₁) → (c₂ = 0 ∨ IsActive n c₂) → ctx.ge c₁ c₂ false = false)
    (tag : CompTag n) (c₁ c₂ : Fin 4)
    (hV : compV n m u₀ v₀ tag = Fin m)
    (hGadj : ∀ i j : Fin m, (unionG (buildComps hn H hHcf huv)).Adj
        ⟨tag, cast hV.symm i⟩ ⟨tag, cast hV.symm j⟩ ↔ H.Adj i j)
    (hcol : ∀ i : Fin m, unionCol (buildComps hn H hHcf huv) ⟨tag, cast hV.symm i⟩ =
        if i = u₀ then c₁ else if i = v₀ then c₂ else 0)
    (hc₁ : IsActive n c₁) (hc₂ : IsActive n c₂) (hle : c₁ ≤ c₂)
    (hfalse : ctx.ge c₁ c₂ true = false) :
    HasGoodPlacement G H u₀ v₀ g₀ := by
  refine ⟨fun i ↦ ctx.eB ⟨tag, cast hV.symm i⟩,
    fun i j h ↦ (cast_inj _).mp (eq_of_heq (Sigma.mk.inj (ctx.heB_inj h)).2),
    fun i j ↦ by rw [ctx.heB_adj]; exact hGadj i j,
    fun i j hna ↦ ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij; exact G.loopless.irrefl _
    · refine ctx.ge_false_symm
        (fun heq ↦ hij ((cast_inj _).mp (eq_of_heq (Sigma.mk.inj heq).2)))
        (fun hadj ↦ hna ((hGadj i j).mp hadj)) ?_
      intro a₁ a₂ ha_le hpair
      have hmem : ∀ k : Fin m, unionCol (buildComps hn H hHcf huv) ⟨tag, cast hV.symm k⟩ = 0 ∨
          IsActive n (unionCol (buildComps hn H hHcf huv) ⟨tag, cast hV.symm k⟩) := fun k ↦ by
        rw [hcol k]; split_ifs
        · exact Or.inr hc₁
        · exact Or.inr hc₂
        · exact Or.inl rfl
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hge_all_f _ _ ha_le (hmem i) (hmem j)
      · exact hge_all_f _ _ ha_le (hmem j) (hmem i)
  · have h := ctx.hge_le ⟨tag, cast hV.symm u₀⟩ ⟨tag, cast hV.symm v₀⟩
      (fun heq ↦ huv.ne ((cast_inj _).mp (eq_of_heq (Sigma.mk.inj heq).2)))
      (by rw [hcol u₀, hcol v₀]; simp [huv.ne.symm, hle]) true
      (by rw [hGadj u₀ v₀]; simp [huv])
    rw [hcol u₀, hcol v₀] at h; simpa [huv.ne.symm, hfalse] using h

private lemma CanonCtx.placement_of_placeSingle (ctx : CanonCtx hn G H hHcf huv g₀ a b)
    (hge_all_f : ∀ c₁ c₂ : Fin 4, c₁ ≤ c₂ →
      (c₁ = 0 ∨ IsActive n c₁) → (c₂ = 0 ∨ IsActive n c₂) → ctx.ge c₁ c₂ false = false)
    (tag : CompTag n) (v : V) (hv : ∀ x, ctx.eB x ≠ v)
    (hV : compV n m u₀ v₀ tag = {x : Fin m // x ≠ v₀})
    (hG : ∀ x y : {x : Fin m // x ≠ v₀},
      (unionG (buildComps hn H hHcf huv)).Adj ⟨tag, cast hV.symm x⟩ ⟨tag, cast hV.symm y⟩ ↔
      H.Adj x.1 y.1)
    (c : Fin 4) (hc : IsActive n c)
    (hcol : ∀ x : {x : Fin m // x ≠ v₀},
      unionCol (buildComps hn H hHcf huv) ⟨tag, cast hV.symm x⟩ =
        if H.Adj v₀ x.1 then c else 0)
    (hadjv : ∀ x : {x : Fin m // x ≠ v₀},
      G.Adj v (ctx.eB ⟨tag, cast hV.symm x⟩) ↔ H.Adj v₀ x.1)
    (gv : Fin 4 → Bool)
    (hgv : ∀ x, G.Adj (g₀ v) (g₀ (ctx.eB x)) ↔
      gv (unionCol (buildComps hn H hHcf huv) x) = true)
    (hg0 : gv 0 = false) (hgc : gv c = false) :
    HasGoodPlacement G H u₀ v₀ g₀ := by
  refine ⟨fun i ↦ if hi : i = v₀ then v else ctx.eB ⟨tag, cast hV.symm ⟨i, hi⟩⟩,
    fun i j h ↦ ?_, fun i j ↦ ?_, fun i j hna ↦ ?_, ?_⟩
  · by_cases hi : i = v₀ <;> by_cases hj : j = v₀
    · exact hi.trans hj.symm
    · simp only [hi, hj, ↓reduceDIte] at h; exact absurd h.symm (hv _)
    · simp only [hi, hj, ↓reduceDIte] at h; exact absurd h (hv _)
    · simp only [hi, hj, ↓reduceDIte] at h
      exact congrArg Subtype.val ((cast_inj _).mp (eq_of_heq (Sigma.mk.inj (ctx.heB_inj h)).2))
  · by_cases hi : i = v₀ <;> by_cases hj : j = v₀
    · subst hi; subst hj; simp
    · subst hi; simp only [↓reduceDIte, hj]; exact hadjv ⟨j, hj⟩
    · subst hj; simp only [↓reduceDIte, hi]; rw [G.adj_comm]
      exact (hadjv ⟨i, hi⟩).trans (H.adj_comm _ _)
    · simp only [hi, hj, ↓reduceDIte, ctx.heB_adj]; exact hG ⟨i, hi⟩ ⟨j, hj⟩
  · by_cases hi : i = v₀ <;> by_cases hj : j = v₀
    · subst hi; subst hj; simp
    · subst hi; simp only [↓reduceDIte, hj, hgv, hcol]; simp [hna, hg0]
    · subst hj; simp only [↓reduceDIte, hi]; rw [G.adj_comm, hgv, hcol]
      have hna' : ¬ H.Adj j i := fun h ↦ hna h.symm; simp [hna', hg0]
    · simp only [hi, hj, ↓reduceDIte]
      by_cases hij : i = j
      · subst hij; exact G.loopless.irrefl _
      · refine ctx.ge_false_symm
          (fun heq ↦ hij (congrArg Subtype.val ((cast_inj _).mp (eq_of_heq (Sigma.mk.inj heq).2))))
          (fun hadj ↦ hna ((hG ⟨i, hi⟩ ⟨j, hj⟩).mp hadj)) ?_
        intro a₁ a₂ ha_le hpair
        have hmem : ∀ (k : Fin m) (hk : k ≠ v₀),
            unionCol (buildComps hn H hHcf huv) ⟨tag, cast hV.symm ⟨k, hk⟩⟩ = 0 ∨
            IsActive n (unionCol (buildComps hn H hHcf huv) ⟨tag, cast hV.symm ⟨k, hk⟩⟩) :=
          fun k hk ↦ by rw [hcol ⟨k, hk⟩]; split_ifs <;> [exact Or.inr hc; exact Or.inl rfl]
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hge_all_f _ _ ha_le (hmem i hi) (hmem j hj)
        · exact hge_all_f _ _ ha_le (hmem j hj) (hmem i hi)
  · simp only [huv.ne, ↓reduceDIte]; rw [G.adj_comm, hgv, hcol]; simp [huv.symm, hgc]

private lemma placeAB_col_zero_or_active (k : Fin m) (hku : k ≠ u₀) (hkv : k ≠ v₀) :
    unionCol (buildComps hn H hHcf huv) ⟨.placeAB, ⟨k, hku, hkv⟩⟩ = 0 ∨
    IsActive n (unionCol (buildComps hn H hHcf huv) ⟨.placeAB, ⟨k, hku, hkv⟩⟩) := by
  have hcol : unionCol (buildComps hn H hHcf huv) ⟨.placeAB, ⟨k, hku, hkv⟩⟩ =
      if H.Adj u₀ k then (if H.Adj v₀ k then (3 : Fin 4) else 1)
      else (if H.Adj v₀ k then 2 else 0) := rfl
  rw [hcol]
  by_cases h1 : H.Adj u₀ k <;> by_cases h2 : H.Adj v₀ k
  · simp only [h1, h2, ↓reduceIte]; right; refine isActive_three ?_
    by_contra hlt4; have hn3 : n = 3 := by omega
    refine (hn3 ▸ hHcf) ({u₀, v₀, k} : Finset (Fin m)) ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact absurd rfl hxy | exact huv | exact huv.symm
              | exact h1 | exact h1.symm | exact h2 | exact h2.symm
    · rw [Finset.card_insert_of_notMem (by simp [huv.ne, hku.symm]),
        Finset.card_insert_of_notMem (by simp [hkv.symm]), Finset.card_singleton]
  · simp only [h1, h2, ↓reduceIte]; exact Or.inr (isActive_one n)
  · simp only [h1, h2, ↓reduceIte]; exact Or.inr (isActive_two n)
  · simp [h1, h2]

private lemma CanonCtx.placement_of_placeAB (ctx : CanonCtx hn G H hHcf huv g₀ a b)
    (hab : G.Adj a b) (hnab : ¬ G.Adj (g₀ a) (g₀ b))
    (hge_all_f : ∀ c₁ c₂ : Fin 4, c₁ ≤ c₂ →
      (c₁ = 0 ∨ IsActive n c₁) → (c₂ = 0 ∨ IsActive n c₂) → ctx.ge c₁ c₂ false = false)
    (hga0 : ctx.ga 0 = false) (hgb0 : ctx.gb 0 = false)
    (hga2 : ctx.ga 2 = false) (hgb1 : ctx.gb 1 = false) :
    HasGoodPlacement G H u₀ v₀ g₀ := by
  have hcol_ab : ∀ x : {k : Fin m // k ≠ u₀ ∧ k ≠ v₀},
      unionCol (buildComps hn H hHcf huv) ⟨.placeAB, x⟩ =
        if H.Adj u₀ x.1 then (if H.Adj v₀ x.1 then (3 : Fin 4) else 1)
        else (if H.Adj v₀ x.1 then 2 else 0) := fun _ ↦ rfl
  have hab_adja : ∀ (k : Fin m) (hku : k ≠ u₀) (hkv : k ≠ v₀),
      G.Adj a (ctx.eB ⟨.placeAB, ⟨k, hku, hkv⟩⟩) ↔ H.Adj u₀ k := fun k hku hkv ↦ by
    rw [ctx.heB_adja, hcol_ab]
    by_cases h1 : H.Adj u₀ k <;> by_cases h2 : H.Adj v₀ k <;> simp [h1, h2]
  have hab_adjb : ∀ (k : Fin m) (hku : k ≠ u₀) (hkv : k ≠ v₀),
      G.Adj b (ctx.eB ⟨.placeAB, ⟨k, hku, hkv⟩⟩) ↔ H.Adj v₀ k := fun k hku hkv ↦ by
    rw [ctx.heB_adjb, hcol_ab]
    by_cases h1 : H.Adj u₀ k <;> by_cases h2 : H.Adj v₀ k <;> simp [h1, h2]
  refine ⟨fun i ↦
      if hi : i = u₀ then a else if hj : i = v₀ then b else ctx.eB ⟨.placeAB, ⟨i, hi, hj⟩⟩,
    fun i j h ↦ ?_, fun i j ↦ ?_, fun i j hna ↦ ?_, by simp [huv.ne.symm, hnab]⟩
  · dsimp only at h
    split_ifs at h with hiu hju hjv hiv hju' hjv' hju'' hjv''
    all_goals first
      | exact hiu.trans hju.symm
      | exact hiv.trans hjv'.symm
      | exact absurd h hab.ne
      | exact absurd h.symm hab.ne
      | exact absurd h (ctx.heB_a _)
      | exact absurd h.symm (ctx.heB_a _)
      | exact absurd h (ctx.heB_b _)
      | exact absurd h.symm (ctx.heB_b _)
      | exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (ctx.heB_inj h)).2)
  · dsimp only
    split_ifs with hiu hju hjv hiv hju' hjv' hju'' hjv''
    · subst i; subst j; simp
    · subst i; subst j; simp [hab, huv]
    · subst i; exact hab_adja j hju hjv
    · subst i; subst j; simp [hab.symm, huv.symm]
    · subst i; subst j; simp
    · subst i; exact hab_adjb j hju' hjv'
    · subst j; rw [G.adj_comm]; exact (hab_adja i hiu hiv).trans (H.adj_comm _ _)
    · subst j; rw [G.adj_comm]; exact (hab_adjb i hiu hiv).trans (H.adj_comm _ _)
    · rw [ctx.heB_adj, unionG_adj_same]; rfl
  · dsimp only
    split_ifs with hiu hju hjv hiv hju' hjv' hju'' hjv''
    · subst i; subst j; simp
    · subst i; subst j; exact absurd huv hna
    · subst i; rw [ctx.hga, hcol_ab]
      by_cases h2 : H.Adj v₀ j <;> simp [hna, h2, hga0, hga2]
    · subst i; subst j; exact absurd huv.symm hna
    · subst i; subst j; simp
    · subst i; rw [ctx.hgb, hcol_ab]
      by_cases h1 : H.Adj u₀ j <;> simp [hna, h1, hgb0, hgb1]
    · subst j; rw [G.adj_comm, ctx.hga, hcol_ab]
      have hna' : ¬ H.Adj u₀ i := fun h ↦ hna h.symm
      by_cases h2 : H.Adj v₀ i <;> simp [hna', h2, hga0, hga2]
    · subst j; rw [G.adj_comm, ctx.hgb, hcol_ab]
      have hna' : ¬ H.Adj v₀ i := fun h ↦ hna h.symm
      by_cases h1 : H.Adj u₀ i <;> simp [hna', h1, hgb0, hgb1]
    · by_cases hij : i = j
      · subst hij; exact G.loopless.irrefl _
      · refine ctx.ge_false_symm (sigma_mk_ne (fun h ↦ hij (congrArg Subtype.val h)))
          (by rw [unionG_adj_same]; exact hna) ?_
        intro a₁ a₂ ha_le hpair
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hge_all_f _ _ ha_le
            (placeAB_col_zero_or_active (hn := hn) (hHcf := hHcf) (huv := huv) i hiu hiv)
            (placeAB_col_zero_or_active (hn := hn) (hHcf := hHcf) (huv := huv) j hju'' hjv'')
        · exact hge_all_f _ _ ha_le
            (placeAB_col_zero_or_active (hn := hn) (hHcf := hHcf) (huv := huv) j hju'' hjv'')
            (placeAB_col_zero_or_active (hn := hn) (hHcf := hHcf) (huv := huv) i hiu hiv)

private lemma CanonCtx.exists_goodPlacement (ctx : CanonCtx hn G H hHcf huv g₀ a b)
    (hCF : G.CliqueFree n) (hab : G.Adj a b) (hnab : ¬ G.Adj (g₀ a) (g₀ b)) :
    HasGoodPlacement G H u₀ v₀ g₀ := by
  have hge00_f : ctx.ge 0 0 false = false := ctx.ge00_false hCF
  by_cases hge00_t : ctx.ge 0 0 true = false
  · exact ctx.placement_of_place00 hge00_f hge00_t
  have hge00_t' : ctx.ge 0 0 true = true := by cases h : ctx.ge 0 0 true <;> simp_all
  have hga0 : ctx.ga 0 = false :=
    ctx.g_zero_false hCF hge00_t' a ctx.heB_a (ctx.ga 0) (fun x hx ↦ by rw [ctx.hga, hx])
  have hgb0 : ctx.gb 0 = false :=
    ctx.g_zero_false hCF hge00_t' b ctx.heB_b (ctx.gb 0) (fun x hx ↦ by rw [ctx.hgb, hx])
  have hge0c_f : ∀ c : Fin 4, IsActive n c → ctx.ge 0 c false = false :=
    ctx.ge0c_false hCF hge00_t'
  by_cases h0c_fail : ∃ c : Fin 4, IsActive n c ∧ ctx.ge 0 c true = false
  · rcases h0c_fail with ⟨c, hc, hct⟩
    exact ctx.placement_of_placeIso hge00_f hc (hge0c_f c hc) hct
  have hge0c_t : ∀ c : Fin 4, IsActive n c → ctx.ge 0 c true = true := fun c hc ↦ by
    cases h : ctx.ge 0 c true
    · exact absurd ⟨c, hc, h⟩ h0c_fail
    · rfl
  have hge_all_f : ∀ c₁ c₂ : Fin 4, c₁ ≤ c₂ →
      (c₁ = 0 ∨ IsActive n c₁) → (c₂ = 0 ∨ IsActive n c₂) → ctx.ge c₁ c₂ false = false := by
    intro c₁ c₂ hle h1 h2
    rcases h1 with rfl | hc₁ <;> rcases h2 with rfl | hc₂
    · exact hge00_f
    · exact hge0c_f c₂ hc₂
    · exact absurd hle (not_le.mpr (isActive_pos hc₁))
    · exact ctx.ge_act_false hCF hge00_t' hge0c_t c₁ c₂ hc₁ hc₂ hle
  by_cases hge12 : ctx.ge 1 2 true = false
  · exact ctx.placement_of_placeEdge hge_all_f .placeEdge12 1 2 rfl
      (fun _ _ ↦ by rw [cast_eq, cast_eq, unionG_adj_same]; rfl)
      (fun _ ↦ rfl) (isActive_one n) (isActive_two n) (by decide) hge12
  have hge12' : ctx.ge 1 2 true = true := by cases h : ctx.ge 1 2 true <;> simp_all
  by_cases h11_fail : 4 ≤ n ∧ ctx.ge 1 1 true = false
  · exact ctx.placement_of_placeEdge hge_all_f (.placeEdge11 h11_fail.1) 1 1 rfl
      (fun _ _ ↦ by rw [cast_eq, cast_eq, unionG_adj_same]; rfl)
      (fun _ ↦ rfl) (isActive_one n) (isActive_one n) (le_refl _) h11_fail.2
  have hge11' : 4 ≤ n → ctx.ge 1 1 true = true := fun h4 ↦ by
    cases h : ctx.ge 1 1 true
    · exact absurd ⟨h4, h⟩ h11_fail
    · rfl
  by_cases h22_fail : 4 ≤ n ∧ ctx.ge 2 2 true = false
  · exact ctx.placement_of_placeEdge hge_all_f (.placeEdge22 h22_fail.1) 2 2 rfl
      (fun _ _ ↦ by rw [cast_eq, cast_eq, unionG_adj_same]; rfl)
      (fun _ ↦ rfl) (isActive_two n) (isActive_two n) (le_refl _) h22_fail.2
  have hge22' : 4 ≤ n → ctx.ge 2 2 true = true := fun h4 ↦ by
    cases h : ctx.ge 2 2 true
    · exact absurd ⟨h4, h⟩ h22_fail
    · rfl
  by_cases hga1 : ctx.ga 1 = false
  · exact ctx.placement_of_placeSingle hge_all_f .placeA1 a ctx.heB_a rfl
      (fun _ _ ↦ by rw [cast_eq, cast_eq, unionG_adj_same]; rfl)
      1 (isActive_one n) (fun _ ↦ rfl)
      (fun x ↦ by
        rw [cast_eq, ctx.heB_adja]
        change (if H.Adj v₀ x.1 then (1 : Fin 4) else 0) = 1 ∨
          (if H.Adj v₀ x.1 then (1 : Fin 4) else 0) = 3 ↔ H.Adj v₀ x.1
        by_cases h : H.Adj v₀ x.1 <;> simp [h])
      ctx.ga ctx.hga hga0 hga1
  have hga1' : ctx.ga 1 = true := by cases h : ctx.ga 1 <;> simp_all
  by_cases hgb2 : ctx.gb 2 = false
  · exact ctx.placement_of_placeSingle hge_all_f .placeB2 b ctx.heB_b rfl
      (fun _ _ ↦ by rw [cast_eq, cast_eq, unionG_adj_same]; rfl)
      2 (isActive_two n) (fun _ ↦ rfl)
      (fun x ↦ by
        rw [cast_eq, ctx.heB_adjb]
        change (if H.Adj v₀ x.1 then (2 : Fin 4) else 0) = 2 ∨
          (if H.Adj v₀ x.1 then (2 : Fin 4) else 0) = 3 ↔ H.Adj v₀ x.1
        by_cases h : H.Adj v₀ x.1 <;> simp [h])
      ctx.gb ctx.hgb hgb0 hgb2
  have hgb2' : ctx.gb 2 = true := by cases h : ctx.gb 2 <;> simp_all
  obtain ⟨hga2, hgb1⟩ := ctx.ga2_gb1_false hCF hge12' hge11' hge22' hga1' hgb2'
  exact ctx.placement_of_placeAB hab hnab hge_all_f hga0 hgb0 hga2 hgb1

end CanonCtxPlacements

/-- Core edge-decrease lemma: given `g₀ ∈ Aut(S0)` sending an edge `a ~ b` to a non-edge,
any finite subset `S` with at least one edge can be mapped by some `h ∈ Aut(S0)` to a subset
with strictly fewer ordered adjacent pairs. -/
private lemma edge_decrease_of_nonEdge_image
    {n : ℕ} (hn : 3 ≤ n) {V : Type w} [DecidableEq V] (G : SimpleGraph V)
    (hUltra : @Language.IsUltrahomogeneous Language.graph V G.structure)
    (hCF : G.CliqueFree n)
    (hUniv : ∀ {W : Type} [Finite W] (H : SimpleGraph W), H.CliqueFree n → Nonempty (H ↪g G))
    {L0 : Language.{u, v}} {S0 : L0.Structure V}
    (hRed : ∀ f : G ≃g G, ∃ g : @Language.Equiv L0 V V S0 S0, g.toEquiv = f.toEquiv)
    {g₀ : Equiv.Perm V} (hg₀ : ∃ g : @Language.Equiv L0 V V S0 S0, g.toEquiv = g₀)
    {a b : V} (hab : G.Adj a b) (hnab : ¬ G.Adj (g₀ a) (g₀ b))
    (S : Finset V) (hpos : 0 < orderedEdgePairCount G S) :
    ∃ h : Equiv.Perm V,
      (∃ g : @Language.Equiv L0 V V S0 S0, g.toEquiv = h) ∧
      orderedEdgePairCount G (S.image h) < orderedEdgePairCount G S := by
  classical
  have hex_edge : ∃ x ∈ S, ∃ y ∈ S, G.Adj x y := by
    by_contra h; push Not at h
    exact (Nat.ne_of_gt hpos) ((orderedEdgePairCount_eq_zero_iff G S).mpr h)
  rcases hex_edge with ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩
  let m : ℕ := S.card
  let eS : Fin m ≃ {x : V // x ∈ S} :=
    (Fintype.equivFinOfCardEq (by simp [m])).symm
  let H : SimpleGraph (Fin m) :=
    { Adj := fun i j ↦ G.Adj (eS i).1 (eS j).1
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩ }
  have hHcf : H.CliqueFree n := by
    intro s hs
    refine hCF (s.image (fun i ↦ (eS i).1)) ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      exact hs.1 hi hj (fun hij ↦ hxy (by rw [hij]))
    · rw [Finset.card_image_of_injective _ (fun i j h ↦ eS.injective (Subtype.ext h)), hs.2]
  let u₀ : Fin m := eS.symm ⟨x₀, hx₀⟩
  let v₀ : Fin m := eS.symm ⟨y₀, hy₀⟩
  have huv : H.Adj u₀ v₀ := by
    change G.Adj (eS (eS.symm ⟨x₀, hx₀⟩)).1 (eS (eS.symm ⟨y₀, hy₀⟩)).1; simpa using hxy₀
  let comps := buildComps hn H hHcf huv
  let _ : Finite (CompTag n) := Finite.of_injective CompTag.toFin CompTag.toFin_injective
  let _ : Fintype (CompTag n) := Fintype.ofFinite (CompTag n)
  let _ : LinearOrder (CompTag n) := LinearOrder.lift' CompTag.toFin CompTag.toFin_injective
  let B : Type := Σ t : CompTag n, compV n m u₀ v₀ t
  let _ : ∀ t : CompTag n, Fintype (compV n m u₀ v₀ t) := fun t ↦ (comps t).instFin
  let _ : Fintype B := inferInstance
  let _ : LinearOrder B := unionLinOrd comps
  let _ : (L₄).Structure B := mkColoredOrderedGraphStruct (unionG comps) (unionCol comps)
  have hB : IsColoredOrderedGraph 4 B := isColoredOrderedGraph_mk (unionG comps) (unionCol comps)
  have hBcf : (adjoinEdgeGraph hB.toSimpleGraph hB.vertexColor).CliqueFree n := by
    rw [toSimpleGraph_mk, show hB.vertexColor = unionCol comps from funext (vertexColor_mk _ _)]
    exact union_adjoinEdge_cliqueFree hn comps
  obtain ⟨eB, ga, gb, ge, heB_inj, heB_a, heB_b, heB_adj, heB_adja, heB_adjb,
      hga, hgb, hge⟩ := exists_canonical_adjoinEdge_embedding hn G hUltra hUniv B hB hBcf g₀ hab
  have hB_graph : ∀ x y : B, hB.toSimpleGraph.Adj x y ↔ (unionG comps).Adj x y := fun _ _ ↦ by
    rw [toSimpleGraph_mk]
  have hB_col : ∀ x : B, hB.vertexColor x = unionCol comps x := vertexColor_mk _ _
  let ctx : CanonCtx hn G H hHcf huv g₀ a b :=
    { eB, ga, gb, ge, heB_inj, heB_a, heB_b
      heB_adj := fun x y ↦ (heB_adj x y).trans (hB_graph x y)
      heB_adja := fun x ↦ by simpa [hB_col] using heB_adja x
      heB_adjb := fun x ↦ by simpa [hB_col] using heB_adjb x
      hga := fun x ↦ by simpa [hB_col] using hga x
      hgb := fun x ↦ by simpa [hB_col] using hgb x
      hge_le := fun x y hne hle bAdj hb ↦ by
        rcases lt_or_eq_of_le hle with hlt | heq
        · have hltB : RelMap lt₄ ![x, y] := by
            rw [mkColoredOrderedGraphStruct_relMap_lt]; exact unionLinOrd_lt_of_col_lt comps hlt
          simpa [hB_col] using hge x y hltB bAdj (by rw [hB_graph]; exact hb)
        · rcases hB.1.trichotomous x y with hltB | rfl | hgtB
          · simpa [hB_col] using hge x y hltB bAdj (by rw [hB_graph]; exact hb)
          · exact absurd rfl hne
          · have hrev := hge y x hgtB bAdj (by rw [hB_graph, (unionG comps).adj_comm]; exact hb)
            rw [G.adj_comm, hB_col, hB_col, heq] at hrev; simpa [heq] using hrev }
  exact edge_decrease_of_placement hUltra hRed hg₀ eS (fun _ _ ↦ Iff.rfl) huv
    (ctx.exists_goodPlacement hCF hab hnab)

/-! ### Part 6: Reduct Rigidity Dichotomy -/

/-- **Henson Graph Reduct Rigidity Dichotomy**: Let `n ≥ 3` and let `G` be a universal `K_n`-free
ultrahomogeneous graph on `V`. For every first-order reduct `(V, S0)` of `G` (meaning every graph
automorphism of `G` is an `L0`-automorphism of `S0`), either every `L0`-automorphism of `S0` is a
graph automorphism of `G`, or every permutation of `V` is an `L0`-automorphism of `S0`. -/
theorem reduct_dichotomy_of_universal_cliqueFree
    {n : ℕ} (hn : 3 ≤ n) {V : Type w} (G : SimpleGraph V)
    (hUltra : @FirstOrder.Language.IsUltrahomogeneous FirstOrder.Language.graph V G.structure)
    (hCF : G.CliqueFree n)
    (hUniv : ∀ {W : Type} [Finite W] (H : SimpleGraph W), H.CliqueFree n → Nonempty (H ↪g G))
    (L0 : FirstOrder.Language.{u, v}) (S0 : L0.Structure V)
    (hRed : ∀ f : G ≃g G, ∃ g : @FirstOrder.Language.Equiv L0 V V S0 S0, g.toEquiv = f.toEquiv) :
    (∀ g : @FirstOrder.Language.Equiv L0 V V S0 S0, ∃ f : G ≃g G, f.toEquiv = g.toEquiv) ∨
    (∀ p : Equiv.Perm V, ∃ g : @FirstOrder.Language.Equiv L0 V V S0 S0, g.toEquiv = p) := by
  classical
  by_cases hAll : ∀ g : @Language.Equiv L0 V V S0 S0, ∃ f : G ≃g G, f.toEquiv = g.toEquiv
  · exact Or.inl hAll
  · right
    obtain ⟨g₀, a, b, hg₀, hab, hnab⟩ := exists_nonEdge_image_of_not_all_graphIso hAll
    have hDec : ∀ S : Finset V, 0 < orderedEdgePairCount G S →
        ∃ h : Equiv.Perm V,
          (∃ g : @Language.Equiv L0 V V S0 S0, g.toEquiv = h) ∧
          orderedEdgePairCount G (S.image h) < orderedEdgePairCount G S :=
      edge_decrease_of_nonEdge_image hn G hUltra hCF hUniv hRed hg₀ hab hnab
    exact exists_perm_of_indep_all hUltra hRed (exists_indep_of_edge_decrease hDec)

end SimpleGraph
