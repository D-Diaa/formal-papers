module

public import PaperLib.Combinatorics.SimpleGraph.ChainDecomposition
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.SimpleGraph.TricyclicBase.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation

/-!
# Sufficiency for the Geng–Li Tricyclic Base Families

This module proves the sufficiency direction of Geng–Li's classification of pendant-free tricyclic
graphs: every finite simple graph belonging to one of the eight canonical families
`SimpleGraph.IsTricyclicBase1` through `SimpleGraph.IsTricyclicBase8` is tricyclic and has minimum
degree at least `2`.

## Main declarations

* `SimpleGraph.IsTricyclicBase1.isTricyclic_and_two_le_degree` ..
  `SimpleGraph.IsTricyclicBase8.isTricyclic_and_two_le_degree`
-/

@[expose] public section

namespace SimpleGraph

section TricyclicBaseSufficiency

private theorem tricyclic_minDeg_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (h : H.IsTricyclic ∧ ∀ w : W, 2 ≤ H.degree w) :
    G.IsTricyclic ∧ ∀ v : V, 2 ≤ G.degree v :=
  ⟨e.isTricyclic_iff.mpr h.1, fun v ↦ by rw [← e.degree_eq v]; exact h.2 (e v)⟩

private theorem isTricyclic_and_minDeg_of_chainGraph {r : ℕ}
    {src dst : Fin (r + 2) → Fin r} {len : Fin (r + 2) → ℕ}
    (hValid : IsSimpleSubdivision src dst len)
    (hConn : (chainGraph src dst len).Connected)
    (hDeg : ∀ b : Fin r, 2 ≤ (chainGraph src dst len).degree (Sum.inl b)) :
    (chainGraph src dst len).IsTricyclic ∧ ∀ x, 2 ≤ (chainGraph src dst len).degree x := by
  refine ⟨⟨hConn, ?_⟩, ?_⟩
  · have hcyc := card_edgeFinset_chainGraph_add_card_branch hValid
    simp only [Fintype.card_fin] at hcyc; omega
  · rintro (b | ⟨e, i⟩)
    · exact hDeg b
    · rw [degree_chainGraph_inr hValid e i]

private theorem connected_chainGraph_of_steps {r m : ℕ} [NeZero r]
    {src dst : Fin m → Fin r} {len : Fin m → ℕ} (hValid : IsSimpleSubdivision src dst len)
    (h0 : ∀ v : Fin r, Relation.ReflTransGen
      (fun x y : Fin r ↦ ∃ e : Fin m, (src e = x ∧ dst e = y) ∨ (dst e = x ∧ src e = y)) 0 v) :
    (chainGraph src dst len).Connected := by
  let R : Fin r → Fin r → Prop := fun x y ↦ ∃ e : Fin m,
    (src e = x ∧ dst e = y) ∨ (dst e = x ∧ src e = y)
  have hsym : ∀ {a b}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro a b h; induction h with
    | refl => exact .refl
    | tail _ hbc ih =>
      obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hbc
      · exact (Relation.ReflTransGen.single ⟨e, Or.inr ⟨h2, h1⟩⟩).trans ih
      · exact (Relation.ReflTransGen.single ⟨e, Or.inl ⟨h2, h1⟩⟩).trans ih
  exact (connected_chainGraph_iff hValid).mpr fun u v ↦ (hsym (h0 u)).trans (h0 v)

private theorem isSimpleSubdivision_of_fin {r m : ℕ}
    {src dst : Fin m → Fin r} {len : Fin m → ℕ}
    (hpos : ∀ e : Fin m, 1 ≤ len e)
    (hloop : ∀ e : Fin m, src e ≠ dst e)
    (hpar : ∀ e₁ e₂ : Fin m, e₁ ≠ e₂ → s(src e₁, dst e₁) = s(src e₂, dst e₂) →
      ¬(len e₁ = 1 ∧ len e₂ = 1)) :
    IsSimpleSubdivision src dst len :=
  ⟨hpos, fun e h ↦ absurd h (hloop e), fun e₁ e₂ hne h1 h2 hs ↦ hpar e₁ e₂ hne hs ⟨h1, h2⟩⟩

private theorem isSimpleSubdivision_const01 {m : ℕ} {len : Fin m → ℕ}
    (hpos : ∀ e : Fin m, 1 ≤ len e)
    (hpar : ∀ e₁ e₂ : Fin m, e₁ ≠ e₂ → ¬(len e₁ = 1 ∧ len e₂ = 1)) :
    IsSimpleSubdivision (fun _ : Fin m ↦ (0 : Fin 2)) (fun _ ↦ 1) len :=
  ⟨hpos, fun _ h ↦ absurd h (Fin.zero_ne_one), fun e₁ e₂ hne h1 h2 _ ↦ hpar e₁ e₂ hne ⟨h1, h2⟩⟩

private theorem isTricyclic_and_minDeg_of_base1 {c₁ c₂ c₃ n m k : ℕ}
    (hc1 : 3 ≤ c₁) (hc2 : 3 ≤ c₂) (hc3 : 3 ≤ c₃) :
    (tricyclicBase1 c₁ c₂ c₃ n m k).IsTricyclic ∧
      ∀ x, 2 ≤ (tricyclicBase1 c₁ c₂ c₃ n m k).degree x := by
  let G1 := (⊥ : SimpleGraph Unit).attachTadpole () (n - 1) c₁
  let G2 := G1.attachTadpole (Sum.inl ()) (m - 1) c₂
  have hConn3 : (tricyclicBase1 c₁ c₂ c₃ n m k).Connected :=
    (connected_attachTadpole_iff G2 _ _ _ hc3).mpr <|
      (connected_attachTadpole_iff G1 _ _ _ hc2).mpr <|
        (connected_attachTadpole_iff (⊥ : SimpleGraph Unit) _ _ _ hc1).mpr
          ⟨fun _ _ ↦ Reachable.refl _⟩
  have hE1 := card_edgeFinset_attachTadpole (⊥ : SimpleGraph Unit) () (n - 1) c₁ hc1
  have hE2 := card_edgeFinset_attachTadpole G1 (Sum.inl ()) (m - 1) c₂ hc2
  have hE3 := card_edgeFinset_attachTadpole G2 (Sum.inl (Sum.inl ())) (k - 1) c₃ hc3
  have hD1 : 1 ≤ G1.degree (Sum.inl ()) := by
    rw [degree_attachTadpole_inl_self (⊥ : SimpleGraph Unit) () (n - 1) c₁ hc1]; split_ifs <;> omega
  have hMin2 : ∀ u, 2 ≤ G2.degree u :=
    two_le_degree_attachTadpole G1 (Sum.inl ()) (m - 1) c₂ hc2
      (fun u hu ↦ by
        rcases u with ⟨⟩ | i
        · exact absurd rfl hu
        · rw [degree_attachTadpole_inr (⊥ : SimpleGraph Unit) () (n - 1) c₁ hc1 i]
          split_ifs <;> omega)
      (by split_ifs <;> omega)
  refine ⟨⟨hConn3, ?_⟩, two_le_degree_attachTadpole G2 (Sum.inl (Sum.inl ())) (k - 1) c₃ hc3
    (fun u _ ↦ hMin2 u) (by have := hMin2 (Sum.inl (Sum.inl ())); split_ifs <;> omega)⟩
  change (G2.attachTadpole (Sum.inl (Sum.inl ())) (k - 1) c₃).edgeFinset.card = _
  have ec1 : G1.edgeFinset.card = n - 1 + c₁ := by
    refine Eq.trans hE1 ?_
    have h0 : @Finset.card _ (@edgeFinset _ (⊥ : SimpleGraph Unit) (fintypeEdgeSet _)) = 0 := by
      rw [Subsingleton.elim (fintypeEdgeSet (⊥ : SimpleGraph Unit)) inferInstance]; simp
    rw [h0, zero_add]
  have ec2 : G2.edgeFinset.card = (m - 1 + c₂) + (n - 1 + c₁) := by
    change (G1.attachTadpole (Sum.inl ()) (m - 1) c₂).edgeFinset.card = _
    rw [hE2, ec1]; omega
  rw [hE3, ec2]; simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]; omega

/-- Every finite graph in `IsTricyclicBase1` is tricyclic with minimum degree at least `2`. -/
theorem IsTricyclicBase1.isTricyclic_and_two_le_degree {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (h : H.IsTricyclicBase1) :
    H.IsTricyclic ∧ ∀ v : V, 2 ≤ H.degree v := by
  classical
  obtain ⟨c₁, c₂, c₃, n, m, k, h1, h2, h3, _, _, _, ⟨φ⟩⟩ := h
  exact tricyclic_minDeg_of_iso φ (isTricyclic_and_minDeg_of_base1 h1 h2 h3)

private theorem isTricyclic_and_minDeg_of_base2 {c₁ c₂ k l n m : ℕ}
    (hc1 : 3 ≤ c₁) (hc2 : 3 ≤ c₂) (hm : 2 ≤ m) (hn : 3 ≤ n)
    [DecidableEq (Fin 2 ⊕ Σ e : Fin 2, Fin ((![n - 1, m - 1] : Fin 2 → ℕ) e - 1))]
    [DecidableEq ((Fin 2 ⊕ Σ e : Fin 2, Fin ((![n - 1, m - 1] : Fin 2 → ℕ) e - 1)) ⊕
      Fin (k - 1 + c₁ - 1))] :
    (tricyclicBase2 c₁ c₂ k l n m).IsTricyclic ∧
      ∀ x, 2 ≤ (tricyclicBase2 c₁ c₂ k l n m).degree x := by
  let len : Fin 2 → ℕ := ![n - 1, m - 1]
  have hValid := isSimpleSubdivision_const01 (len := len)
    (fun e ↦ by fin_cases e <;> simp [len] <;> omega)
    (fun e₁ e₂ hne ⟨h1, h2⟩ ↦ by
      fin_cases e₁ <;> fin_cases e₂ <;> simp [len] at h1 h2 hne <;> omega)
  let G0 := chainGraph (fun _ : Fin 2 ↦ (0 : Fin 2)) (fun _ ↦ 1) len
  let G1 := G0.attachTadpole (Sum.inl 0) (k - 1) c₁
  have hConn0 : G0.Connected := connected_chainGraph_of_steps hValid fun v ↦ by
    fin_cases v
    · exact .refl
    · exact .single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  have hCyc0 := card_edgeFinset_chainGraph_add_card_branch hValid
  have hE1 := card_edgeFinset_attachTadpole G0 (Sum.inl 0) (k - 1) c₁ hc1
  have hE2 := card_edgeFinset_attachTadpole G1 (Sum.inl (Sum.inl 1)) (l - 1) c₂ hc2
  have hMin0 : ∀ x, 2 ≤ G0.degree x := fun x ↦ by
    rcases x with b | ⟨e, i⟩
    · rw [degree_chainGraph_inl hValid b]; fin_cases b <;> decide
    · rw [degree_chainGraph_inr hValid e i]
  have hMin1 := two_le_degree_attachTadpole G0 (Sum.inl 0) (k - 1) c₁ hc1
    (fun u _ ↦ hMin0 u) (by have := hMin0 (Sum.inl 0); split_ifs <;> omega)
  refine ⟨⟨(connected_attachTadpole_iff G1 _ _ _ hc2).mpr
    ((connected_attachTadpole_iff G0 _ _ _ hc1).mpr hConn0), ?_⟩,
    two_le_degree_attachTadpole G1 (Sum.inl (Sum.inl 1)) (l - 1) c₂ hc2
      (fun u _ ↦ hMin1 u)
      (by have h := hMin1 (Sum.inl (Sum.inl 1)); dsimp only [G1] at h ⊢; split_ifs <;> omega)⟩
  change (G1.attachTadpole (Sum.inl (Sum.inl 1)) (l - 1) c₂).edgeFinset.card =
    Fintype.card (((Fin 2 ⊕ Σ e : Fin 2, Fin (len e - 1)) ⊕ Fin (k - 1 + c₁ - 1)) ⊕
      Fin (l - 1 + c₂ - 1)) + 2
  change G0.edgeFinset.card + Fintype.card (Fin 2) =
    Fintype.card (Fin 2 ⊕ Σ e : Fin 2, Fin (len e - 1)) + Fintype.card (Fin 2) at hCyc0
  have ec1 : G1.edgeFinset.card = G0.edgeFinset.card + (k - 1 + c₁) := hE1
  rw [hE2, ec1]; simp only [Fintype.card_sum, Fintype.card_fin] at hCyc0 ⊢; omega

/-- Every finite graph in `IsTricyclicBase2` is tricyclic with minimum degree at least `2`. -/
theorem IsTricyclicBase2.isTricyclic_and_two_le_degree {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (h : H.IsTricyclicBase2) :
    H.IsTricyclic ∧ ∀ v : V, 2 ≤ H.degree v := by
  classical
  obtain ⟨c₁, c₂, k, l, n, m, h1, h2, _, _, h5, _, h7, ⟨φ⟩⟩ := h
  exact tricyclic_minDeg_of_iso φ (isTricyclic_and_minDeg_of_base2 h1 h2 h5 h7)

private theorem isTricyclic_and_minDeg_of_base3 {c l n m k : ℕ}
    (hc : 3 ≤ c) (hk : 2 ≤ k) (hmn : m ≤ n) (hm : 3 ≤ m)
    [DecidableEq (Fin 2 ⊕ Σ e : Fin 3, Fin ((![n - 1, m - 1, k - 1] : Fin 3 → ℕ) e - 1))] :
    (tricyclicBase3 c l n m k).IsTricyclic ∧ ∀ x, 2 ≤ (tricyclicBase3 c l n m k).degree x := by
  let len : Fin 3 → ℕ := ![n - 1, m - 1, k - 1]
  have hValid := isSimpleSubdivision_const01 (len := len)
    (fun e ↦ by fin_cases e <;> simp [len] <;> omega)
    (fun e₁ e₂ hne ⟨h1, h2⟩ ↦ by
      fin_cases e₁ <;> fin_cases e₂ <;> simp [len] at h1 h2 hne <;> omega)
  let G0 := chainGraph (fun _ : Fin 3 ↦ (0 : Fin 2)) (fun _ ↦ 1) len
  have hConn0 : G0.Connected := connected_chainGraph_of_steps hValid fun v ↦ by
    fin_cases v
    · exact .refl
    · exact .single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
  have hCyc0 := card_edgeFinset_chainGraph_add_card_branch hValid
  have hE1 := card_edgeFinset_attachTadpole G0 (Sum.inl 1) (l - 1) c hc
  have hMin0 : ∀ x, 2 ≤ G0.degree x := fun x ↦ by
    rcases x with b | ⟨e, i⟩
    · rw [degree_chainGraph_inl hValid b]; fin_cases b <;> decide
    · rw [degree_chainGraph_inr hValid e i]
  refine ⟨⟨(connected_attachTadpole_iff G0 _ _ _ hc).mpr hConn0, ?_⟩,
    two_le_degree_attachTadpole G0 (Sum.inl 1) (l - 1) c hc
      (fun u _ ↦ hMin0 u) (by have := hMin0 (Sum.inl 1); split_ifs <;> omega)⟩
  change (G0.attachTadpole (Sum.inl 1) (l - 1) c).edgeFinset.card =
    Fintype.card ((Fin 2 ⊕ Σ e : Fin 3, Fin (len e - 1)) ⊕ Fin (l - 1 + c - 1)) + 2
  change G0.edgeFinset.card + Fintype.card (Fin 2) =
    Fintype.card (Fin 2 ⊕ Σ e : Fin 3, Fin (len e - 1)) + Fintype.card (Fin 3) at hCyc0
  rw [hE1]; simp only [Fintype.card_sum, Fintype.card_fin] at hCyc0 ⊢; omega

/-- Every finite graph in `IsTricyclicBase3` is tricyclic with minimum degree at least `2`. -/
theorem IsTricyclicBase3.isTricyclic_and_two_le_degree {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (h : H.IsTricyclicBase3) :
    H.IsTricyclic ∧ ∀ v : V, 2 ≤ H.degree v := by
  classical
  obtain ⟨c, l, n, m, k, h1, _, h3, _, h5, h6, ⟨φ⟩⟩ := h
  exact tricyclic_minDeg_of_iso φ (isTricyclic_and_minDeg_of_base3 h1 h3 h5 h6)

private theorem isTricyclic_and_minDeg_of_base4 {c k p q n m : ℕ}
    (hc : 3 ≤ c) (hp : 2 ≤ p) (hq : 2 ≤ q) (hm : 2 ≤ m) (hn : 3 ≤ n)
    [DecidableEq
      (Fin 3 ⊕ Σ e : Fin 4, Fin ((![n - 1, m - 1, p - 1, q - 1] : Fin 4 → ℕ) e - 1))] :
    (tricyclicBase4 c k p q n m).IsTricyclic ∧ ∀ x, 2 ≤ (tricyclicBase4 c k p q n m).degree x := by
  let src : Fin 4 → Fin 3 := ![0, 0, 0, 1]; let dst : Fin 4 → Fin 3 := ![1, 1, 2, 2]
  let len : Fin 4 → ℕ := ![n - 1, m - 1, p - 1, q - 1]
  have hValid : IsSimpleSubdivision src dst len := isSimpleSubdivision_of_fin
    (fun e ↦ by fin_cases e <;> simp [len] <;> omega) (fun e ↦ by fin_cases e <;> decide)
    (fun e₁ e₂ hne hs ⟨h1, h2⟩ ↦ by
      fin_cases e₁ <;> fin_cases e₂ <;> simp [src, dst, len] at h1 h2 hne hs <;> omega)
  let G0 := chainGraph src dst len
  have hConn0 : G0.Connected := connected_chainGraph_of_steps hValid fun v ↦ by
    fin_cases v
    · exact .refl
    · exact .single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨2, Or.inl ⟨rfl, rfl⟩⟩
  have hCyc0 := card_edgeFinset_chainGraph_add_card_branch hValid
  have hE1 := card_edgeFinset_attachTadpole G0 (Sum.inl 2) (k - 1) c hc
  have hMin0 : ∀ x, 2 ≤ G0.degree x := fun x ↦ by
    rcases x with b | ⟨e, i⟩
    · rw [degree_chainGraph_inl hValid b]; fin_cases b <;> decide
    · rw [degree_chainGraph_inr hValid e i]
  refine ⟨⟨(connected_attachTadpole_iff G0 _ _ _ hc).mpr hConn0, ?_⟩,
    two_le_degree_attachTadpole G0 (Sum.inl 2) (k - 1) c hc
      (fun u _ ↦ hMin0 u) (by have := hMin0 (Sum.inl 2); split_ifs <;> omega)⟩
  change (G0.attachTadpole (Sum.inl 2) (k - 1) c).edgeFinset.card =
    Fintype.card ((Fin 3 ⊕ Σ e : Fin 4, Fin (len e - 1)) ⊕ Fin (k - 1 + c - 1)) + 2
  change G0.edgeFinset.card + Fintype.card (Fin 3) =
    Fintype.card (Fin 3 ⊕ Σ e : Fin 4, Fin (len e - 1)) + Fintype.card (Fin 4) at hCyc0
  rw [hE1]; simp only [Fintype.card_sum, Fintype.card_fin] at hCyc0 ⊢; omega

/-- Every finite graph in `IsTricyclicBase4` is tricyclic with minimum degree at least `2`. -/
theorem IsTricyclicBase4.isTricyclic_and_two_le_degree {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (h : H.IsTricyclicBase4) :
    H.IsTricyclic ∧ ∀ v : V, 2 ≤ H.degree v := by
  classical
  obtain ⟨c, k, p, q, n, m, h1, _, h3, h4, h5, _, h7, ⟨φ⟩⟩ := h
  exact tricyclic_minDeg_of_iso φ (isTricyclic_and_minDeg_of_base4 h1 h3 h4 h5 h7)

private theorem isTricyclic_and_minDeg_of_base5 {n m p k q : ℕ}
    (hn : 2 ≤ n) (hp : 2 ≤ p) (hm : 3 ≤ m) (hq : 2 ≤ q) (hk : 3 ≤ k) :
    (tricyclicBase5 n m p k q).IsTricyclic ∧ ∀ x, 2 ≤ (tricyclicBase5 n m p k q).degree x := by
  let src : Fin 5 → Fin 3 := ![0, 0, 0, 1, 1]; let dst : Fin 5 → Fin 3 := ![1, 2, 2, 2, 2]
  let len : Fin 5 → ℕ := ![n - 1, m - 1, p - 1, k - 1, q - 1]
  have hValid : IsSimpleSubdivision src dst len := isSimpleSubdivision_of_fin
    (fun e ↦ by fin_cases e <;> simp [len] <;> omega) (fun e ↦ by fin_cases e <;> decide)
    (fun e₁ e₂ hne hs ⟨h1, h2⟩ ↦ by
      fin_cases e₁ <;> fin_cases e₂ <;> simp [src, dst, len] at h1 h2 hne hs <;> omega)
  refine isTricyclic_and_minDeg_of_chainGraph hValid
    (connected_chainGraph_of_steps hValid fun v ↦ by
      fin_cases v
      · exact .refl
      · exact .single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
      · exact .single ⟨1, Or.inl ⟨rfl, rfl⟩⟩)
    (fun b ↦ by rw [degree_chainGraph_inl hValid b]; fin_cases b <;> decide)

/-- Every finite graph in `IsTricyclicBase5` is tricyclic with minimum degree at least `2`. -/
theorem IsTricyclicBase5.isTricyclic_and_two_le_degree {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (h : H.IsTricyclicBase5) :
    H.IsTricyclic ∧ ∀ v : V, 2 ≤ H.degree v := by
  classical
  obtain ⟨n, m, p, k, q, h1, h2, _, h4, h5, _, h7, ⟨φ⟩⟩ := h
  exact tricyclic_minDeg_of_iso φ (isTricyclic_and_minDeg_of_base5 h1 h2 h4 h5 h7)

private theorem isTricyclic_and_minDeg_of_base6 {n m p k : ℕ}
    (hk : 2 ≤ k) (hpm : p ≤ m) (hmn : m ≤ n) (hp : 3 ≤ p) :
    (tricyclicBase6 n m p k).IsTricyclic ∧ ∀ x, 2 ≤ (tricyclicBase6 n m p k).degree x := by
  let len : Fin 4 → ℕ := ![n - 1, m - 1, p - 1, k - 1]
  have hValid := isSimpleSubdivision_const01 (len := len)
    (fun e ↦ by fin_cases e <;> simp [len] <;> omega)
    (fun e₁ e₂ hne ⟨h1, h2⟩ ↦ by
      fin_cases e₁ <;> fin_cases e₂ <;> simp [len] at h1 h2 hne <;> omega)
  refine isTricyclic_and_minDeg_of_chainGraph hValid
    (connected_chainGraph_of_steps hValid fun v ↦ by
      fin_cases v
      · exact .refl
      · exact .single ⟨0, Or.inl ⟨rfl, rfl⟩⟩)
    (fun b ↦ by rw [degree_chainGraph_inl hValid b]; fin_cases b <;> decide)

/-- Every finite graph in `IsTricyclicBase6` is tricyclic with minimum degree at least `2`. -/
theorem IsTricyclicBase6.isTricyclic_and_two_le_degree {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (h : H.IsTricyclicBase6) :
    H.IsTricyclic ∧ ∀ v : V, 2 ≤ H.degree v := by
  classical
  obtain ⟨n, m, p, k, h1, _, h3, h4, h5, ⟨φ⟩⟩ := h
  exact tricyclic_minDeg_of_iso φ (isTricyclic_and_minDeg_of_base6 h1 h3 h4 h5)

private theorem isTricyclic_and_minDeg_of_base7 {n k m l p q : ℕ}
    (hk : 2 ≤ k) (hn : 3 ≤ n) (hl : 2 ≤ l) (hm : 3 ≤ m) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (tricyclicBase7 n k m l p q).IsTricyclic ∧ ∀ x, 2 ≤ (tricyclicBase7 n k m l p q).degree x := by
  let src : Fin 6 → Fin 4 := ![0, 0, 2, 2, 0, 1]; let dst : Fin 6 → Fin 4 := ![1, 1, 3, 3, 2, 3]
  let len : Fin 6 → ℕ := ![n - 1, k - 1, m - 1, l - 1, p - 1, q - 1]
  have hValid : IsSimpleSubdivision src dst len := isSimpleSubdivision_of_fin
    (fun e ↦ by fin_cases e <;> simp [len] <;> omega) (fun e ↦ by fin_cases e <;> decide)
    (fun e₁ e₂ hne hs ⟨h1, h2⟩ ↦ by
      fin_cases e₁ <;> fin_cases e₂ <;> simp [src, dst, len] at h1 h2 hne hs <;> omega)
  refine isTricyclic_and_minDeg_of_chainGraph hValid
    (connected_chainGraph_of_steps hValid fun v ↦ by
      fin_cases v
      · exact .refl
      · exact .single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
      · exact .single ⟨4, Or.inl ⟨rfl, rfl⟩⟩
      · exact (Relation.ReflTransGen.single ⟨0, Or.inl ⟨rfl, rfl⟩⟩).trans
          (Relation.ReflTransGen.single ⟨5, Or.inl ⟨rfl, rfl⟩⟩))
    (fun b ↦ by rw [degree_chainGraph_inl hValid b]; fin_cases b <;> decide)

/-- Every finite graph in `IsTricyclicBase7` is tricyclic with minimum degree at least `2`. -/
theorem IsTricyclicBase7.isTricyclic_and_two_le_degree {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (h : H.IsTricyclicBase7) :
    H.IsTricyclic ∧ ∀ v : V, 2 ≤ H.degree v := by
  classical
  obtain ⟨n, k, m, l, p, q, h1, _, h3, h4, _, h6, h7, h8, ⟨φ⟩⟩ := h
  exact tricyclic_minDeg_of_iso φ (isTricyclic_and_minDeg_of_base7 h1 h3 h4 h6 h7 h8)

private theorem isTricyclic_and_minDeg_of_base8 {n m k l p q : ℕ}
    (hn : 2 ≤ n) (hm : 2 ≤ m) (hk : 2 ≤ k) (hl : 2 ≤ l) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (tricyclicBase8 n m k l p q).IsTricyclic ∧ ∀ x, 2 ≤ (tricyclicBase8 n m k l p q).degree x := by
  let src : Fin 6 → Fin 4 := ![0, 0, 0, 3, 3, 1]; let dst : Fin 6 → Fin 4 := ![1, 2, 3, 2, 1, 2]
  let len : Fin 6 → ℕ := ![n - 1, m - 1, k - 1, l - 1, p - 1, q - 1]
  have hValid : IsSimpleSubdivision src dst len :=
    isSimpleSubdivision_of_fin
      (fun e ↦ by fin_cases e <;> simp [len] <;> omega)
      (fun e ↦ by fin_cases e <;> decide)
      (fun e₁ e₂ hne hsym _ ↦ by fin_cases e₁ <;> fin_cases e₂ <;> simp [src, dst] at hne hsym)
  refine isTricyclic_and_minDeg_of_chainGraph hValid
    (connected_chainGraph_of_steps hValid fun v ↦ by
      fin_cases v
      · exact .refl
      · exact .single ⟨0, Or.inl ⟨rfl, rfl⟩⟩
      · exact .single ⟨1, Or.inl ⟨rfl, rfl⟩⟩
      · exact .single ⟨2, Or.inl ⟨rfl, rfl⟩⟩)
    (fun b ↦ by rw [degree_chainGraph_inl hValid b]; fin_cases b <;> decide)

/-- Every finite graph in `IsTricyclicBase8` is tricyclic with minimum degree at least `2`. -/
theorem IsTricyclicBase8.isTricyclic_and_two_le_degree {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (h : H.IsTricyclicBase8) :
    H.IsTricyclic ∧ ∀ v : V, 2 ≤ H.degree v := by
  classical
  obtain ⟨n, m, k, l, p, q, h1, h2, h3, h4, h5, h6, ⟨φ⟩⟩ := h
  exact tricyclic_minDeg_of_iso φ (isTricyclic_and_minDeg_of_base8 h1 h2 h3 h4 h5 h6)

end TricyclicBaseSufficiency

end SimpleGraph
