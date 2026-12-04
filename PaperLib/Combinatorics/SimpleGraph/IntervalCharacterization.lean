/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.AsteroidalTriple
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.Combinatorics.SimpleGraph.CliquePath
import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTreeRelocation
import PaperLib.Combinatorics.SimpleGraph.RootedTree
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Lekkerkerker–Boland Characterization of Interval Graphs

This module proves the Lekkerkerker–Boland (1962) characterization of finite interval graphs:
a finite simple graph is an interval graph if and only if it is both chordal and
asteroidal-triple-free (AT-free). As a corollary, every finite AT-free non-interval graph without
induced cycles of length at least `5` contains an induced `4`-cycle.

## Main Results

* `PaperLib.SimpleGraph.IsChordal.exists_isCliquePath_of_isATFree`: Every finite chordal AT-free
  graph admits a clique path.
* `PaperLib.SimpleGraph.IsChordal.isIntervalGraph_of_isATFree`: Every finite chordal AT-free graph
  is an interval graph.
* `PaperLib.SimpleGraph.isIntervalGraph_iff_isChordal_and_isATFree`: **Lekkerkerker–Boland
  Theorem**: for any finite simple graph `G`,
  `IsIntervalGraph G ↔ G.IsChordal ∧ PaperLib.SimpleGraph.IsATFree G`.
* `PaperLib.SimpleGraph.IsATFree.exists_cycleGraph_four_embedding_of_not_isIntervalGraph`: A finite
  AT-free non-interval graph with no induced cycle of length `≥ 5` embeds `cycleGraph 4`.

All results are proved under standard Lean axioms.

## References

* C. G. Lekkerkerker and J. Ch. Boland, *Representation of a finite graph by a set of intervals on
  the real line*, Fund. Math. **51** (1962), 45–64.
* J. R. S. Blair and B. W. Peyton, *An introduction to chordal graphs and clique trees*, in
  *Graph Theory and Sparse Matrix Computation*, IMA Vol. Math. Appl. **56**, Springer, 1993, 1–29.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open PaperLib.Combinatorics.IntervalGraph (IsIntervalGraph isAsteroidalTriple_iff)

section BranchingAT

variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {bag : I → Set V}

private lemma walk_avoid_aux (hJT : G.IsJunctionTree T bag) {x₂ x₃ : I} {z₂ z₃ : V}
    (hz₂_mem : z₂ ∈ bag x₂) (hz₂_not : z₂ ∉ bag x₃)
    (hnot_adj : ∀ {y : V}, y ∉ bag x₃ → ¬ G.Adj y z₃) {u : I} (r : T.Walk u x₂) :
    ∀ {a : V}, a ∈ bag u → a ∉ bag x₃ →
      (∀ ⦃α β : I⦄, s(α, β) ∈ r.edges → ¬ (bag α ∩ bag β ⊆ bag x₃)) →
      ∃ q : G.Walk a z₂, ∀ y ∈ q.support, ¬ G.Adj y z₃ := by
  have clique_step {w : I} {c d : V} (hc : c ∈ bag w) (hd : d ∈ bag w)
      (hc₃ : c ∉ bag x₃) (hd₃ : d ∉ bag x₃) :
      ∃ q : G.Walk c d, ∀ y ∈ q.support, ¬ G.Adj y z₃ := by
    by_cases hcd : c = d
    · subst hcd
      exact ⟨.nil, fun y hy ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hy; subst hy; exact hnot_adj hc₃⟩
    · refine ⟨.cons (hJT.bag_isClique w hc hd hcd) .nil, fun y hy ↦ ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      · exact hnot_adj hc₃
      · exact hnot_adj hd₃
      · simp at hy
  induction r with
  | nil => intro a ha ha₃ _; exact clique_step ha hz₂_mem ha₃ hz₂_not
  | @cons α β _ hαβ rest ih =>
    intro a ha ha₃ hr
    have hnot_sub : ¬ (bag α ∩ bag β ⊆ bag x₃) :=
      hr (by rw [Walk.edges_cons]; exact List.mem_cons_self ..)
    obtain ⟨s, ⟨hsα, hsβ⟩, hs₃⟩ := Set.not_subset.mp hnot_sub
    obtain ⟨q₁, hq₁⟩ := clique_step ha hsα ha₃ hs₃
    obtain ⟨q₂, hq₂⟩ := ih hz₂_mem hsβ hs₃ fun _ _ hmem ↦
      hr (by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ hmem)
    refine ⟨q₁.append q₂, fun y hy ↦ ?_⟩
    rw [Walk.support_append, List.mem_append] at hy
    rcases hy with hy₁ | hy₂
    · exact hq₁ y hy₁
    · exact hq₂ y (List.mem_of_mem_tail hy₂)

private lemma exists_walk_avoid_of_no_sep_subset (hJT : G.IsJunctionTree T bag)
    {x₁ x₂ x₃ : I} {z₁ z₂ z₃ : V}
    (hz₁ : IsUniqueBagVertex bag x₁ z₁) (hz₂ : IsUniqueBagVertex bag x₂ z₂)
    (hz₃ : IsUniqueBagVertex bag x₃ z₃) (hx₁₃ : x₁ ≠ x₃) (hx₂₃ : x₂ ≠ x₃)
    (hno : ∀ ⦃u v : I⦄, s(u, v) ∈ (hJT.isTree.uniquePath x₁ x₂).edges →
      ¬ (bag u ∩ bag v ⊆ bag x₃)) :
    ∃ q : G.Walk z₁ z₂, ∀ y ∈ q.support, ¬ G.Adj y z₃ :=
  walk_avoid_aux hJT hz₂.1 (hz₂.2 x₃ hx₂₃.symm)
    (fun hy hadj ↦ hy (closedNeighborSet_subset_bag_of_isUniqueBagVertex hJT hz₃
      ((G.mem_closedNeighborSet z₃ _).mpr (.inr hadj.symm))))
    (hJT.isTree.uniquePath x₁ x₂) hz₁.1 (hz₁.2 x₃ hx₁₃.symm) hno

/-- Inductive chain of branch candidates starting from branch leaves `ℓ : Fin 3 → I` and moving
upward through degree-2 vertices whose child separator is contained in another branch. -/
private inductive BranchCand {V I : Type*} (T : SimpleGraph I) (hT : T.IsTree)
    (c : I) (a ℓ : Fin 3 → I) (bag : I → Set V) : Fin 3 → I → Prop
  | leaf (i : Fin 3) : BranchCand T hT c a ℓ bag i (ℓ i)
  | step (i k : Fin 3) (hik : i ≠ k) {u v y : I}
      (hu_sec : u ∈ hT.sector c (a i))
      (hch : hT.IsChild c u v)
      (hdu : (T.neighborSet u).ncard = 2)
      (hy : BranchCand T hT c a ℓ bag k y)
      (hsub : bag u ∩ bag v ⊆ bag y) :
      BranchCand T hT c a ℓ bag i u

private lemma branchCand_mem_sector {T : SimpleGraph I} {hT : T.IsTree} {c : I} {a ℓ : Fin 3 → I}
    (hℓ_sec : ∀ i : Fin 3, ℓ i ∈ hT.sector c (a i)) {i : Fin 3} {x : I}
    (hx : BranchCand T hT c a ℓ bag i x) : x ∈ hT.sector c (a i) := by
  cases hx with
  | leaf i => exact hℓ_sec i
  | step _ _ _ hu_sec _ _ _ _ => exact hu_sec

private lemma branchCand_exists_isUniqueBagVertex [Finite I]
    (hJT : G.IsJunctionTree T bag) {c : I} {a ℓ : Fin 3 → I}
    (hca : ∀ i : Fin 3, T.Adj c (a i)) (ha_inj : Function.Injective a)
    (hℓ_sec : ∀ i : Fin 3, ℓ i ∈ hJT.isTree.sector c (a i))
    (hℓ_deg : ∀ i : Fin 3, (T.neighborSet (ℓ i)).ncard = 1)
    {i : Fin 3} {x : I} (hx : BranchCand T hJT.isTree c a ℓ bag i x) :
    ∃ z : V, IsUniqueBagVertex bag x z := by
  let hT := hJT.isTree
  induction hx with
  | leaf i => exact exists_isUniqueBagVertex_of_ncard_eq_one hJT (hℓ_deg i)
  | @step i k hik u v y hu_sec hch hdu hy hsub _ =>
    have hu_ne_c : u ≠ c := fun h ↦
      hT.notMem_sector_of_isChild ⟨hca i, hT.isAncestor_root c (a i)⟩ (h ▸ hu_sec)
    have hpu_ne_v : hT.treeParent c u ≠ v := by
      intro h; have h1 := hT.vertexLength_treeParent_add_one hu_ne_c
      have h2 := hch.vertexLength_eq; rw [h] at h1; omega
    have hpu_on : hT.treeParent c u ∈ (hT.uniquePath v y).support :=
      parent_mem_uniquePath_across_root hT (hca i) (hca k) (ha_inj.ne hik) hu_sec
        hch.isAncestor (branchCand_mem_sector hℓ_sec hy)
    have hsub_pu : bag u ∩ bag v ⊆ bag u ∩ bag (hT.treeParent c u) := fun w hw ↦
      ⟨hw.1, hJT.isTreeDecomposition.inter_subset_of_mem_path
        (hT.uniquePath_isPath v y) hpu_on ⟨hw.2, hsub hw⟩⟩
    exact exists_isUniqueBagVertex_of_ncard_eq_two hJT hdu hch.adj
      (hT.adj_treeParent hu_ne_c).symm hpu_ne_v.symm hsub_pu

/-- A finite relocation chain of length `m` from a high-degree edge `(u, v)` to a branch leaf. -/
private structure BranchRelocChain {V I : Type*} (T : SimpleGraph I) (hT : T.IsTree)
    (c : I) (a ℓ : Fin 3 → I) (bag : I → Set V) (u v : I) (m : ℕ) where
  y : Fin (m + 1) → I
  v_ch : Fin m → I
  k : Fin (m + 1) → Fin 3
  hsub₀ : bag u ∩ bag v ⊆ bag (y 0)
  hy₀_not : y 0 ∉ hT.sector u v
  h_sec : ∀ r : Fin (m + 1), y r ∈ hT.sector c (a (k r))
  h_ch : ∀ r : Fin m, hT.IsChild c (y r.castSucc) (v_ch r)
  h_deg : ∀ r : Fin m, (T.neighborSet (y r.castSucc)).ncard = 2
  h_sub : ∀ r : Fin m, bag (y r.castSucc) ∩ bag (v_ch r) ⊆ bag (y r.succ)
  h_k_ne : ∀ r : Fin m, k r.castSucc ≠ k r.succ
  h_leaf : y ⟨m, Nat.lt_succ_self m⟩ = ℓ (k ⟨m, Nat.lt_succ_self m⟩)

private def chainP {hT : T.IsTree} {c : I} {a ℓ : Fin 3 → I} {u v : I} {m : ℕ}
    (ch : BranchRelocChain T hT c a ℓ bag u v m) : Fin (m + 1) → I :=
  Fin.cases u fun r : Fin m ↦ ch.y r.castSucc

private def chainQ {hT : T.IsTree} {c : I} {a ℓ : Fin 3 → I} {u v : I} {m : ℕ}
    (ch : BranchRelocChain T hT c a ℓ bag u v m) : Fin (m + 1) → I :=
  Fin.cases v fun r : Fin m ↦ ch.v_ch r

private lemma chainP_zero {hT : T.IsTree} {c : I} {a ℓ : Fin 3 → I} {u v : I} {m : ℕ}
    (ch : BranchRelocChain T hT c a ℓ bag u v m) : chainP ch 0 = u := rfl

private lemma chainP_succ {hT : T.IsTree} {c : I} {a ℓ : Fin 3 → I} {u v : I} {m : ℕ}
    (ch : BranchRelocChain T hT c a ℓ bag u v m) (r : Fin m) :
    chainP ch r.succ = ch.y r.castSucc := Fin.cases_succ ..

private lemma chainQ_zero {hT : T.IsTree} {c : I} {a ℓ : Fin 3 → I} {u v : I} {m : ℕ}
    (ch : BranchRelocChain T hT c a ℓ bag u v m) : chainQ ch 0 = v := rfl

private lemma chainQ_succ {hT : T.IsTree} {c : I} {a ℓ : Fin 3 → I} {u v : I} {m : ℕ}
    (ch : BranchRelocChain T hT c a ℓ bag u v m) (r : Fin m) :
    chainQ ch r.succ = ch.v_ch r := Fin.cases_succ ..

private lemma branchCand_to_chain {hT : T.IsTree} {c : I} {a ℓ : Fin 3 → I}
    (hℓ_sec : ∀ i : Fin 3, ℓ i ∈ hT.sector c (a i))
    {k₀ : Fin 3} {y₀ : I} (hy₀ : BranchCand T hT c a ℓ bag k₀ y₀)
    {u v : I} (hsub_uv : bag u ∩ bag v ⊆ bag y₀) (hy₀_not : y₀ ∉ hT.sector u v) :
    ∃ m : ℕ, Nonempty (BranchRelocChain T hT c a ℓ bag u v m) := by
  have tail_exists : ∀ {i : Fin 3} {x : I}, BranchCand T hT c a ℓ bag i x →
      ∃ (m : ℕ) (y : Fin (m + 1) → I) (v_ch : Fin m → I) (k : Fin (m + 1) → Fin 3),
        y 0 = x ∧ k 0 = i ∧ (∀ r, y r ∈ hT.sector c (a (k r))) ∧
        (∀ r : Fin m, hT.IsChild c (y r.castSucc) (v_ch r)) ∧
        (∀ r : Fin m, (T.neighborSet (y r.castSucc)).ncard = 2) ∧
        (∀ r : Fin m, bag (y r.castSucc) ∩ bag (v_ch r) ⊆ bag (y r.succ)) ∧
        (∀ r : Fin m, k r.castSucc ≠ k r.succ) ∧
        y ⟨m, Nat.lt_succ_self m⟩ = ℓ (k ⟨m, Nat.lt_succ_self m⟩) := by
    intro i x hx
    induction hx with
    | leaf j =>
      exact ⟨0, fun _ ↦ ℓ j, Fin.elim0, fun _ ↦ j, rfl, rfl, fun _ ↦ hℓ_sec j,
        fun r ↦ r.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0, fun r ↦ r.elim0, rfl⟩
    | @step j₁ _ hj u₁ v₁ _ hu₁ hch₁ hdu₁ _ hsub₁ ih =>
      obtain ⟨m, y, v_ch, k, hy_eq, hk_eq, hsec, hch, hdeg, hsub, hkne, hleaf⟩ := ih
      refine ⟨m + 1, Fin.cons u₁ y, Fin.cons v₁ v_ch, Fin.cons j₁ k, rfl, rfl,
        Fin.cases hu₁ hsec, Fin.cases hch₁ hch, Fin.cases hdu₁ hdeg,
        Fin.cases (by simpa [hy_eq] using hsub₁) hsub,
        Fin.cases (by simpa [hk_eq] using hj) hkne, ?_⟩
      have hlast : (⟨m + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)) =
          (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).succ := Fin.ext rfl
      rw [hlast, Fin.cons_succ, Fin.cons_succ]; exact hleaf
  obtain ⟨m, y, v_ch, k, hy_eq, -, hsec, hch, hdeg, hsub, hkne, hleaf⟩ := tail_exists hy₀
  exact ⟨m, ⟨⟨y, v_ch, k, hy_eq.symm ▸ hsub_uv, hy_eq.symm ▸ hy₀_not, hsec, hch, hdeg, hsub,
    hkne, hleaf⟩⟩⟩

private lemma branchRelocChain_branchCand {hT : T.IsTree} {c : I} {a ℓ : Fin 3 → I}
    {u v : I} {m : ℕ} (ch : BranchRelocChain T hT c a ℓ bag u v m) (r : Fin (m + 1)) :
    BranchCand T hT c a ℓ bag (ch.k r) (ch.y r) := by
  suffices h : ∀ d (r : Fin (m + 1)), m = r.1 + d → BranchCand T hT c a ℓ bag (ch.k r) (ch.y r) from
    h (m - r.1) r (by omega)
  intro d
  induction d with
  | zero =>
    intro r hd
    have hr : r = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by simp at hd; exact hd.symm)
    rw [hr, ch.h_leaf]; exact .leaf _
  | succ d ih =>
    intro r hd
    let r' : Fin m := ⟨r.1, by omega⟩
    have hr_cast : r'.castSucc = r := Fin.ext rfl
    rw [← hr_cast]
    exact .step (ch.k r'.castSucc) (ch.k r'.succ) (ch.h_k_ne r') (ch.h_sec r'.castSucc)
      (ch.h_ch r') (ch.h_deg r') (ih r'.succ (by dsimp [r']; omega)) (ch.h_sub r')

private lemma branchRelocChain_shorten {hT : T.IsTree} {c : I} {a ℓ : Fin 3 → I}
    {u v : I} {m : ℕ} (ch : BranchRelocChain T hT c a ℓ bag u v m)
    {r : Fin (m + 1)} {b : Fin m} (hrb : r.1 < b.1)
    (h0 : r.1 = 0 → bag u ∩ bag v ⊆ bag (ch.y b.castSucc) ∧ ch.y b.castSucc ∉ hT.sector u v)
    (h1 : 0 < r.1 → ∀ r' : Fin m, r'.succ = r →
      bag (ch.y r'.castSucc) ∩ bag (ch.v_ch r') ⊆ bag (ch.y b.castSucc) ∧
        ch.k r'.castSucc ≠ ch.k b.castSucc) :
    ∃ m' < m, Nonempty (BranchRelocChain T hT c a ℓ bag u v m') := by
  let d : ℕ := b.1 - r.1
  let m' : ℕ := m - d
  have hm'_lt : m' < m := by omega
  have hm'_add : m' + d = m := by omega
  let idx : Fin (m' + 1) → Fin (m + 1) := fun t ↦
    if t.1 < r.1 then ⟨t.1, by omega⟩ else ⟨t.1 + d, by omega⟩
  let idxE : Fin m' → Fin m := fun t ↦
    if t.1 < r.1 then ⟨t.1, by omega⟩ else ⟨t.1 + d, by omega⟩
  have hidx_cast (t : Fin m') : (idxE t).castSucc = idx t.castSucc := by
    dsimp [idx, idxE]; split_ifs <;> rfl
  have hidx_last : idx ⟨m', Nat.lt_succ_self m'⟩ = ⟨m, Nat.lt_succ_self m⟩ := by
    dsimp [idx]; split_ifs <;> exact Fin.ext (by omega)
  have hidx0 : idx 0 = if r.1 = 0 then b.castSucc else 0 := by
    by_cases hr0 : r.1 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hr0 h]
      dsimp only [idx]
      rw [ite_eq_right_iff.mpr (by simp [hr0])]
      exact Fin.ext (by simp [d, hr0])
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr0]
      dsimp only [idx]
      rw [ite_eq_left_iff.mpr (by simp only [Fin.val_zero]; omega)]
      exact Fin.ext (by simp)
  have hidx_step (t : Fin m') : (idxE t).succ = idx t.succ ∨
      (0 < r.1 ∧ t.1 + 1 = r.1 ∧ (idxE t).succ = r ∧ idx t.succ = b.castSucc) := by
    by_cases ht1 : t.1 + 1 < r.1
    · left; dsimp [idx, idxE]; split_ifs <;> apply Fin.ext <;> simp only [Fin.val_succ]; omega
    · by_cases ht2 : t.1 + 1 = r.1
      · right; refine ⟨by omega, ht2, ?_, ?_⟩
        · dsimp only [idxE]
          rw [ite_eq_left_iff.mpr (by omega)]
          exact Fin.ext (by simp [ht2])
        · dsimp only [idx]
          rw [ite_eq_right_iff.mpr (by simp only [Fin.val_succ]; omega)]
          exact Fin.ext (by simp only [Fin.val_succ, Fin.val_castSucc, d]; omega)
      · left; dsimp [idx, idxE]; split_ifs <;> apply Fin.ext <;> simp only [Fin.val_succ] <;> omega
  refine ⟨m', hm'_lt, ⟨⟨ch.y ∘ idx, ch.v_ch ∘ idxE, ch.k ∘ idx, ?_, ?_,
    fun t ↦ ch.h_sec (idx t),
    fun t ↦ by dsimp; rw [← hidx_cast]; exact ch.h_ch (idxE t),
    fun t ↦ by dsimp; rw [← hidx_cast]; exact ch.h_deg (idxE t),
    fun t ↦ by
      dsimp; rw [← hidx_cast]
      rcases hidx_step t with h | ⟨hr_pos, -, h_es, h_s⟩
      · rw [← h]; exact ch.h_sub (idxE t)
      · rw [h_s]; exact (h1 hr_pos (idxE t) h_es).1,
    fun t ↦ by
      dsimp; rw [← hidx_cast]
      rcases hidx_step t with h | ⟨hr_pos, -, h_es, h_s⟩
      · rw [← h]; exact ch.h_k_ne (idxE t)
      · rw [h_s]; exact (h1 hr_pos (idxE t) h_es).2,
    by dsimp; rw [hidx_last]; exact ch.h_leaf⟩⟩⟩
  · dsimp; rw [hidx0]; split_ifs with hr0
    · exact (h0 hr0).1
    · exact ch.hsub₀
  · dsimp; rw [hidx0]; split_ifs with hr0
    · exact (h0 hr0).2
    · exact ch.hy₀_not

private lemma relocSeq_step_props (hJT : G.IsJunctionTree T bag)
    {c : I} {a ℓ : Fin 3 → I} (hca : ∀ i, T.Adj c (a i)) (ha_inj : Function.Injective a)
    (hℓ_deg : ∀ i, (T.neighborSet (ℓ i)).ncard = 1)
    {u v : I} (hch_uv : hJT.isTree.IsChild c u v) (hdu : 3 ≤ (T.neighborSet u).ncard)
    {m : ℕ} (ch : BranchRelocChain T hJT.isTree c a ℓ bag u v m)
    (hm_min : ∀ m' < m, IsEmpty (BranchRelocChain T hJT.isTree c a ℓ bag u v m'))
    (hu_not_B : ∀ b : Fin m, u ∉ hJT.isTree.sector (ch.y b.castSucc) (ch.v_ch b)) :
    (∀ s₁ s₂ : Fin (m + 1), s₁ ≠ s₂ → ch.y s₁ ≠ ch.y s₂) ∧
    (∀ s : Fin (m + 1), u ≠ ch.y s) ∧
    (∀ (s : Fin (m + 1)) (b : Fin m), s.1 ≤ b.1 →
      chainP ch s ∉ hJT.isTree.sector (ch.y b.castSucc) (ch.v_ch b)) ∧
    (∀ (s : Fin (m + 1)) (b : Fin m), s.1 ≤ b.1 →
      chainQ ch s ∉ hJT.isTree.sector (ch.y b.castSucc) (ch.v_ch b)) ∧
    (∀ s : Fin (m + 1), ch.y s ∉ hJT.isTree.sector (chainP ch s) (chainQ ch s)) := by
  let hT := hJT.isTree
  have hy_inj : ∀ s₁ s₂ : Fin (m + 1), s₁ ≠ s₂ → ch.y s₁ ≠ ch.y s₂ := by
    suffices h : ∀ s₁ s₂ : Fin (m + 1), s₁.1 < s₂.1 → ch.y s₁ ≠ ch.y s₂ by
      intro s₁ s₂ hne
      rcases lt_trichotomy s₁.1 s₂.1 with hlt | heq | hgt
      · exact h s₁ s₂ hlt
      · exact (hne (Fin.ext heq)).elim
      · exact (h s₂ s₁ hgt).symm
    intro s₁ s₂ hlt heq
    by_cases hs₂ : s₂.1 = m
    · have hs₁ : s₁.1 < m := by omega
      have hs₂_eq : s₂ = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hs₂
      have h1 := ch.h_deg ⟨s₁.1, hs₁⟩
      have h2 := hℓ_deg (ch.k ⟨m, Nat.lt_succ_self m⟩)
      rw [← ch.h_leaf, ← hs₂_eq, ← heq] at h2
      have hcast : (⟨s₁.1, hs₁⟩ : Fin m).castSucc = s₁ := Fin.ext rfl
      rw [hcast] at h1; omega
    · let b : Fin m := ⟨s₂.1, by omega⟩
      have hb_cast : b.castSucc = s₂ := Fin.ext rfl
      have hk_eq : ch.k s₁ = ch.k s₂ := by
        by_contra hkne
        exact Set.disjoint_left.mp
          (hT.disjoint_sector_of_isChild_ne ⟨hca (ch.k s₁), hT.isAncestor_root c _⟩
            ⟨hca (ch.k s₂), hT.isAncestor_root c _⟩ (ha_inj.ne hkne))
          (ch.h_sec s₁) (heq ▸ ch.h_sec s₂)
      obtain ⟨m', hm'_lt, ⟨ch'⟩⟩ := branchRelocChain_shorten ch (r := s₁) (b := b)
        (by dsimp [b]; exact hlt)
        (fun hs0 ↦ by rw [hb_cast, ← heq, (Fin.ext hs0 : s₁ = 0)]; exact ⟨ch.hsub₀, ch.hy₀_not⟩)
        (fun _ r' hr' ↦ by
          rw [hb_cast, ← heq, ← hk_eq, ← hr']; exact ⟨ch.h_sub r', ch.h_k_ne r'⟩)
      exact (hm_min m' hm'_lt).false ch'
  have hu_ne_y : ∀ s : Fin (m + 1), u ≠ ch.y s := by
    intro s heq
    by_cases hsm : s.1 = m
    · have h2 := hℓ_deg (ch.k ⟨m, Nat.lt_succ_self m⟩)
      rw [← ch.h_leaf, ← (Fin.ext hsm : s = ⟨m, Nat.lt_succ_self m⟩), ← heq] at h2; omega
    · have h1 := ch.h_deg ⟨s.1, by omega⟩
      have hcast : (⟨s.1, by omega⟩ : Fin m).castSucc = s := Fin.ext rfl
      rw [hcast, ← heq] at h1; omega
  have hy_not_Bb : ∀ (r : Fin (m + 1)) (b : Fin m), r.1 < b.1 →
      ch.y r ∉ hT.sector (ch.y b.castSucc) (ch.v_ch b) := by
    intro r b hrb hy_in
    have hsec_sub :
        hT.sector (ch.y b.castSucc) (ch.v_ch b) ⊆ hT.sector c (a (ch.k b.castSucc)) := by
      rw [sector_eq_of_isChild hT (ch.h_ch b)]
      exact fun _ hw ↦ hT.isAncestor_trans (hT.isAncestor_trans (ch.h_sec b.castSucc)
        (ch.h_ch b).isAncestor) hw
    obtain ⟨m', hm'_lt, ⟨ch'⟩⟩ := branchRelocChain_shorten ch hrb
      (fun hr0 ↦ by
        have hr_eq : r = 0 := Fin.ext hr0
        have he_mem := mem_edges_of_notMem_sector_of_mem_sector hT (ch.h_ch b).adj (hu_not_B b)
          (hr_eq ▸ hy_in) (hT.uniquePath u (ch.y 0))
        have hsub' : bag u ∩ bag v ⊆ bag (ch.y b.castSucc) := fun w hw ↦
          hJT.isTreeDecomposition.inter_subset_of_mem_path (hT.uniquePath_isPath u (ch.y 0))
            (Walk.fst_mem_support_of_mem_edges _ he_mem) ⟨hw.1, ch.hsub₀ hw⟩
        have hyb_not : ch.y b.castSucc ∉ hT.sector u v := by
          intro hyb_uv
          rw [sector_eq_of_isChild hT hch_uv] at hyb_uv
          have hsec_sub_uv : hT.sector (ch.y b.castSucc) (ch.v_ch b) ⊆ hT.sector u v := by
            rw [sector_eq_of_isChild hT (ch.h_ch b), sector_eq_of_isChild hT hch_uv]
            exact fun _ hw ↦ hT.isAncestor_trans (hT.isAncestor_trans hyb_uv
              (ch.h_ch b).isAncestor) hw
          exact ch.hy₀_not (hsec_sub_uv (hr_eq ▸ hy_in))
        exact ⟨hsub', hyb_not⟩)
      (fun _ r' hr' ↦ by
        have hk_eq : ch.k r = ch.k b.castSucc := by
          by_contra hkne
          exact Set.disjoint_left.mp
            (hT.disjoint_sector_of_isChild_ne ⟨hca (ch.k r), hT.isAncestor_root c _⟩
              ⟨hca (ch.k b.castSucc), hT.isAncestor_root c _⟩ (ha_inj.ne hkne))
            (ch.h_sec r) (hsec_sub hy_in)
        have hkne' : ch.k r'.castSucc ≠ ch.k b.castSucc := hk_eq ▸ hr' ▸ ch.h_k_ne r'
        have hr'_not : ch.y r'.castSucc ∉ hT.sector (ch.y b.castSucc) (ch.v_ch b) := fun hmem ↦
          Set.disjoint_left.mp
            (hT.disjoint_sector_of_isChild_ne ⟨hca (ch.k r'.castSucc), hT.isAncestor_root c _⟩
              ⟨hca (ch.k b.castSucc), hT.isAncestor_root c _⟩ (ha_inj.ne hkne'))
            (ch.h_sec r'.castSucc) (hsec_sub hmem)
        have he_mem := mem_edges_of_notMem_sector_of_mem_sector hT (ch.h_ch b).adj hr'_not hy_in
          (hT.uniquePath (ch.y r'.castSucc) (ch.y r))
        have hsub' : bag (ch.y r'.castSucc) ∩ bag (ch.v_ch r') ⊆ bag (ch.y b.castSucc) :=
          fun w hw ↦ hJT.isTreeDecomposition.inter_subset_of_mem_path
            (hT.uniquePath_isPath (ch.y r'.castSucc) (ch.y r))
            (Walk.fst_mem_support_of_mem_edges _ he_mem) ⟨hw.1, hr' ▸ ch.h_sub r' <| hw⟩
        exact ⟨hsub', hkne'⟩)
    exact (hm_min m' hm'_lt).false ch'
  refine ⟨hy_inj, hu_ne_y, ?_, ?_, ?_⟩
  · intro s b hsb
    cases s using Fin.cases with
    | zero => exact hu_not_B b
    | succ r =>
      rw [chainP_succ]
      exact hy_not_Bb r.castSucc b (by simp only [Fin.val_succ, Fin.val_castSucc] at *; omega)
  · intro s b hsb
    cases s using Fin.cases with
    | zero =>
      intro hv_in
      exact hu_ne_y b.castSucc
        (eq_of_adj_sector_notMem hT (ch.h_ch b).adj hch_uv.adj.symm hv_in (hu_not_B b)).2
    | succ r =>
      rw [chainQ_succ]; intro hv_in
      have hrb : r.castSucc.1 < b.1 := by simp only [Fin.val_succ, Fin.val_castSucc] at *; omega
      have h := eq_of_adj_sector_notMem hT (ch.h_ch b).adj (ch.h_ch r).adj.symm hv_in
        (hy_not_Bb r.castSucc b hrb)
      exact hy_inj r.castSucc b.castSucc
        (Fin.ne_of_val_ne (by simp only [Fin.val_castSucc] at hrb ⊢; omega)) h.2
  · intro s
    cases s using Fin.cases with
    | zero => exact ch.hy₀_not
    | succ r =>
      rw [chainP_succ, chainQ_succ]
      have hsec_sub :
          hT.sector (ch.y r.castSucc) (ch.v_ch r) ⊆ hT.sector c (a (ch.k r.castSucc)) := by
        rw [sector_eq_of_isChild hT (ch.h_ch r)]
        exact fun _ hw ↦ hT.isAncestor_trans (hT.isAncestor_trans (ch.h_sec r.castSucc)
          (ch.h_ch r).isAncestor) hw
      intro hmem
      exact Set.disjoint_left.mp
        (hT.disjoint_sector_of_isChild_ne ⟨hca (ch.k r.castSucc), hT.isAncestor_root c _⟩
          ⟨hca (ch.k r.succ), hT.isAncestor_root c _⟩ (ha_inj.ne (ch.h_k_ne r)))
        (hsec_sub hmem) (ch.h_sec r.succ)

private noncomputable def relocSeq {I : Type*} {m : ℕ} (T : SimpleGraph I)
    (p q z : Fin (m + 1) → I) : ℕ → SimpleGraph I
  | 0 => T
  | t + 1 =>
    if h : t ≤ m then
      relocateEdge (relocSeq T p q z t) (p ⟨t, by omega⟩) (q ⟨t, by omega⟩) (z ⟨t, by omega⟩)
    else relocSeq T p q z t

private lemma relocSeq_succ_of_le {I : Type*} {m : ℕ} {T : SimpleGraph I}
    {p q z : Fin (m + 1) → I} {t : ℕ} (ht : t ≤ m) :
    relocSeq T p q z (t + 1) =
      relocateEdge (relocSeq T p q z t) (p ⟨t, by omega⟩) (q ⟨t, by omega⟩) (z ⟨t, by omega⟩) := by
  simp [relocSeq, ht]

private lemma relocSeq_inv [Finite I] (hJT : G.IsJunctionTree T bag)
    {c : I} {a ℓ : Fin 3 → I} (hca : ∀ i, T.Adj c (a i)) (ha_inj : Function.Injective a)
    (hℓ_deg : ∀ i, (T.neighborSet (ℓ i)).ncard = 1)
    {u v : I} (hch_uv : hJT.isTree.IsChild c u v) (hdu : 3 ≤ (T.neighborSet u).ncard)
    {m : ℕ} (ch : BranchRelocChain T hJT.isTree c a ℓ bag u v m)
    (hm_min : ∀ m' < m, IsEmpty (BranchRelocChain T hJT.isTree c a ℓ bag u v m'))
    (hu_not_B : ∀ b : Fin m, u ∉ hJT.isTree.sector (ch.y b.castSucc) (ch.v_ch b)) :
    ∀ t : ℕ, t ≤ m + 1 →
      ∃ hJT_t : G.IsJunctionTree (relocSeq T (chainP ch) (chainQ ch) ch.y t) bag,
        (∀ b : Fin (m + 1), t ≤ b.1 →
          (relocSeq T (chainP ch) (chainQ ch) ch.y t).Adj (chainP ch b) (chainQ ch b) ∧
          hJT_t.isTree.sector (chainP ch b) (chainQ ch b) =
            hJT.isTree.sector (chainP ch b) (chainQ ch b)) ∧
        (0 < t →
          ((relocSeq T (chainP ch) (chainQ ch) ch.y t).neighborSet u).ncard + 1 =
            (T.neighborSet u).ncard) ∧
        (∀ s : Fin (m + 1),
          (t ≤ s.1 → ((relocSeq T (chainP ch) (chainQ ch) ch.y t).neighborSet (ch.y s)).ncard =
            (T.neighborSet (ch.y s)).ncard) ∧
          (t = s.1 + 1 →
            ((relocSeq T (chainP ch) (chainQ ch) ch.y t).neighborSet (ch.y s)).ncard =
              (T.neighborSet (ch.y s)).ncard + 1) ∧
          (s.1 + 2 ≤ t →
            ((relocSeq T (chainP ch) (chainQ ch) ch.y t).neighborSet (ch.y s)).ncard =
              (T.neighborSet (ch.y s)).ncard)) ∧
        (∀ x : I, x ≠ u → (∀ s, x ≠ ch.y s) →
          ((relocSeq T (chainP ch) (chainQ ch) ch.y t).neighborSet x).ncard =
            (T.neighborSet x).ncard) := by
  intro t ht_le
  let p := chainP ch; let q := chainQ ch
  obtain ⟨hy_inj, hu_ne_y, hp_not_B, hq_not_B, hy_not_B⟩ :=
    relocSeq_step_props hJT hca ha_inj hℓ_deg hch_uv hdu ch hm_min hu_not_B
  have hp_adj_T : ∀ b : Fin (m + 1), T.Adj (p b) (q b) := fun b ↦ by
    cases b using Fin.cases with
    | zero => exact hch_uv.adj
    | succ r => exact (ch.h_ch r).adj
  have hp_not_B_gen : ∀ (s b : Fin (m + 1)), s.1 < b.1 →
      p s ∉ hJT.isTree.sector (p b) (q b) := fun s b hsb ↦ by
    cases b using Fin.cases with
    | zero => simp at hsb
    | succ b' =>
      dsimp only [p, q]
      rw [chainP_succ, chainQ_succ]
      exact hp_not_B s b' (by simp only [Fin.val_succ] at hsb; omega)
  have hq_not_B_gen : ∀ (s b : Fin (m + 1)), s.1 < b.1 →
      q s ∉ hJT.isTree.sector (p b) (q b) := fun s b hsb ↦ by
    cases b using Fin.cases with
    | zero => simp at hsb
    | succ b' =>
      dsimp only [p, q]
      rw [chainP_succ, chainQ_succ]
      exact hq_not_B s b' (by simp only [Fin.val_succ] at hsb; omega)
  have hy_not_B_gen : ∀ (s b : Fin (m + 1)), s.1 < b.1 →
      ch.y s ∉ hJT.isTree.sector (p b) (q b) := fun s b hsb ↦ by
    cases b using Fin.cases with
    | zero => simp at hsb
    | succ b' =>
      dsimp only [p, q]
      by_cases hs1 : s.1 = b'.1
      · have hs_eq : s = b'.castSucc := Fin.ext hs1
        rw [hs_eq, chainP_succ, chainQ_succ]
        exact hJT.isTree.notMem_sector_of_isChild ⟨(ch.h_ch b').adj, hJT.isTree.isAncestor_root _ _⟩
      · have hs_lt : s.1 < b'.1 := by simp only [Fin.val_succ] at hsb; omega
        let s' : Fin m := ⟨s.1, by omega⟩
        have hps' : chainP ch s'.succ = ch.y s := by rw [chainP_succ]; rfl
        rw [← hps', chainP_succ, chainQ_succ]
        exact hp_not_B s'.succ b' (by simp [s']; omega)
  induction t with
  | zero =>
    refine ⟨hJT, fun b _ ↦ ⟨hp_adj_T b, rfl⟩, fun h ↦ by omega,
      fun s ↦ ⟨fun _ ↦ rfl, fun h ↦ by omega, fun h ↦ by omega⟩, fun _ _ _ ↦ rfl⟩
  | succ t ih =>
    have ht_m : t ≤ m := by omega
    obtain ⟨hJT_t, h_edges_t, hu_deg_t, hy_deg_t, hother_t⟩ := ih (by omega)
    let ts : Fin (m + 1) := ⟨t, by omega⟩
    have hts_adj : (relocSeq T p q ch.y t).Adj (p ts) (q ts) := (h_edges_t ts le_rfl).1
    have hts_sec : hJT_t.isTree.sector (p ts) (q ts) = hJT.isTree.sector (p ts) (q ts) :=
      (h_edges_t ts le_rfl).2
    have hy_not_t : ch.y ts ∉ hJT_t.isTree.sector (p ts) (q ts) := hts_sec ▸ hy_not_B ts
    have hy_ne_p : ch.y ts ≠ p ts := by
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · exact (hu_ne_y ts).symm
      · let r : Fin m := ⟨t - 1, by omega⟩
        have hts : ts = r.succ := Fin.ext (by simp [ts, r]; omega)
        dsimp only [p]
        rw [hts, chainP_succ]
        exact hy_inj r.succ r.castSucc (Fin.ne_of_val_ne (by simp [r]))
    have hsub_t : bag (p ts) ∩ bag (q ts) ⊆ bag (ch.y ts) := by
      dsimp only [p, q]
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · have hts0 : ts = 0 := Fin.ext rfl
        rw [hts0, chainP_zero, chainQ_zero]; exact ch.hsub₀
      · let r : Fin m := ⟨t - 1, by omega⟩
        have hts : ts = r.succ := Fin.ext (by simp [ts, r]; omega)
        rw [hts, chainP_succ, chainQ_succ]; exact ch.h_sub r
    have hreloc_eq : relocSeq T p q ch.y (t + 1) =
        relocateEdge (relocSeq T p q ch.y t) (p ts) (q ts) (ch.y ts) :=
      relocSeq_succ_of_le ht_m
    have hJT_succ : G.IsJunctionTree (relocSeq T p q ch.y (t + 1)) bag := by
      rw [hreloc_eq]; exact relocateEdge_isJunctionTree hJT_t hts_adj hy_not_t hy_ne_p hsub_t
    refine ⟨hJT_succ, ?_, ?_, ?_, ?_⟩
    · intro b htb
      have hsb : ts.1 < b.1 := by dsimp [ts]; omega
      obtain ⟨hb_adj_t, hb_sec_t⟩ := h_edges_t b (by omega)
      have hb_adj_succ : (relocSeq T p q ch.y (t + 1)).Adj (p b) (q b) := by
        rw [hreloc_eq]
        refine relocateEdge_adj_of_ne hb_adj_t fun heq ↦ ?_
        have hqb_in : q b ∈ hJT.isTree.sector (p b) (q b) := hJT.isTree.self_mem_sector _ _
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact hq_not_B_gen ts b hsb (h2.symm ▸ hqb_in)
        · exact hp_not_B_gen ts b hsb (h2.symm ▸ hqb_in)
      refine ⟨hb_adj_succ, ?_⟩
      rw [← hb_sec_t]
      have hJT_rel : G.IsJunctionTree
          (relocateEdge (relocSeq T p q ch.y t) (p ts) (q ts) (ch.y ts)) bag :=
        hreloc_eq ▸ hJT_succ
      have hsec_eq := relocateEdge_sector_eq hJT_t.isTree (u := p ts) (v := q ts) (y := ch.y ts)
        hJT_rel.isTree hb_adj_t (hreloc_eq ▸ hb_adj_succ)
        (hb_sec_t ▸ hq_not_B_gen ts b hsb) (hb_sec_t ▸ hy_not_B_gen ts b hsb)
      have htree_eq : (⟨relocSeq T p q ch.y (t + 1), hJT_succ.isTree⟩ :
          { H : SimpleGraph I // H.IsTree }) =
          ⟨relocateEdge (relocSeq T p q ch.y t) (p ts) (q ts) (ch.y ts), hJT_rel.isTree⟩ :=
        Subtype.ext hreloc_eq
      exact (congrArg (fun H : { H : SimpleGraph I // H.IsTree } ↦
        H.2.sector (chainP ch b) (chainQ ch b)) htree_eq).trans hsec_eq
    · intro _
      rw [hreloc_eq]
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · have hts0 : ts = 0 := Fin.ext rfl
        have hpts : p ts = u := by dsimp only [p]; rw [hts0]; rfl
        have hts_adj' : (relocSeq T p q ch.y 0).Adj u (q ts) :=
          (congrArg (fun x ↦ (relocSeq T p q ch.y 0).Adj x (q ts)) hpts).mp hts_adj
        have hnc := relocateEdge_ncard_u hJT_t.isTree hts_adj' (hu_ne_y ts).symm
        have hreloc_pt : (relocSeq T p q ch.y 0).relocateEdge (p ts) (q ts) (ch.y ts) =
            (relocSeq T p q ch.y 0).relocateEdge u (q ts) (ch.y ts) :=
          congrArg (fun x ↦ (relocSeq T p q ch.y 0).relocateEdge x (q ts) (ch.y ts)) hpts
        change (((relocSeq T p q ch.y 0).relocateEdge (p ts) (q ts) (ch.y ts)).neighborSet
          u).ncard + 1 = ((relocSeq T p q ch.y 0).neighborSet u).ncard
        rw [hreloc_pt]
        exact hnc
      · let r : Fin m := ⟨t - 1, by omega⟩
        have hts : ts = r.succ := Fin.ext (by simp [ts, r]; omega)
        have hpu : u ≠ p ts := by dsimp only [p]; rw [hts, chainP_succ]; exact hu_ne_y r.castSucc
        rw [relocateEdge_ncard_of_ne hJT_t.isTree hts_adj hy_not_t hy_ne_p hpu (hu_ne_y ts)]
        exact hu_deg_t (by omega)
    · intro s
      rw [hreloc_eq]
      by_cases hst : s.1 = t
      · have hs_eq : s = ts := Fin.ext hst
        rw [hs_eq]
        refine ⟨fun h ↦ by omega, fun _ ↦ ?_, fun h ↦ by omega⟩
        rw [relocateEdge_ncard_y hJT_t.isTree hts_adj hy_not_t hy_ne_p]
        exact congrArg (· + 1) ((hy_deg_t ts).1 le_rfl)
      · by_cases hst1 : s.1 + 1 = t
        · let r : Fin m := ⟨s.1, by omega⟩
          have hts : ts = r.succ := Fin.ext (by simp [ts, r]; omega)
          have hpts : p ts = ch.y s := by dsimp only [p]; rw [hts, chainP_succ]; rfl
          have hne_ys : ch.y s ≠ ch.y ts := hy_inj s ts (Fin.ne_of_val_ne hst)
          have hts_adj' : (relocSeq T p q ch.y t).Adj (ch.y s) (q ts) :=
            (congrArg (fun x ↦ (relocSeq T p q ch.y t).Adj x (q ts)) hpts).mp hts_adj
          have h1 := relocateEdge_ncard_u hJT_t.isTree hts_adj' hne_ys.symm
          have h2 := (hy_deg_t s).2.1 hst1.symm
          have hreloc_pt : (relocSeq T p q ch.y t).relocateEdge (p ts) (q ts) (ch.y ts) =
              (relocSeq T p q ch.y t).relocateEdge (ch.y s) (q ts) (ch.y ts) :=
            congrArg (fun x ↦ (relocSeq T p q ch.y t).relocateEdge x (q ts) (ch.y ts)) hpts
          rw [hreloc_pt]
          dsimp only [p, q] at h1 ⊢
          rw [h2] at h1
          exact ⟨fun h ↦ by omega, fun h ↦ by omega, fun _ ↦ by omega⟩
        · have hne_p : ch.y s ≠ p ts := by
            change ch.y s ≠ chainP ch ts
            rcases Nat.eq_zero_or_pos t with rfl | ht_pos
            · have hts0 : ts = 0 := Fin.ext rfl; rw [hts0, chainP_zero]; exact (hu_ne_y s).symm
            · let r : Fin m := ⟨t - 1, by omega⟩
              have hts : ts = r.succ := Fin.ext (by simp [ts, r]; omega)
              rw [hts, chainP_succ]
              exact hy_inj s r.castSucc (Fin.ne_of_val_ne (by simp [r]; omega))
          have hne_y : ch.y s ≠ ch.y ts := hy_inj s ts (Fin.ne_of_val_ne hst)
          rw [relocateEdge_ncard_of_ne hJT_t.isTree hts_adj hy_not_t hy_ne_p hne_p hne_y]
          exact ⟨fun h ↦ (hy_deg_t s).1 (by omega), fun h ↦ by omega,
            fun h ↦ (hy_deg_t s).2.2 (by omega)⟩
    · intro x hxu hxy
      rw [hreloc_eq]
      have hxp : x ≠ p ts := by
        change x ≠ chainP ch ts
        rcases Nat.eq_zero_or_pos t with rfl | ht_pos
        · have hts0 : ts = 0 := Fin.ext rfl; rw [hts0, chainP_zero]; exact hxu
        · let r : Fin m := ⟨t - 1, by omega⟩
          have hts : ts = r.succ := Fin.ext (by simp [ts, r]; omega)
          rw [hts, chainP_succ]; exact hxy r.castSucc
      rw [relocateEdge_ncard_of_ne hJT_t.isTree hts_adj hy_not_t hy_ne_p hxp (hxy ts)]
      exact hother_t x hxu hxy

private lemma not_exists_three_le_ncard_of_min_leaves [Finite I]
    (hJT : G.IsJunctionTree T bag)
    (hmin : ∀ T' : SimpleGraph I, G.IsJunctionTree T' bag → numLeaves T ≤ numLeaves T')
    (hAT : IsATFree G) :
    ∀ x : I, (T.neighborSet x).ncard ≤ 2 := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let hT := hJT.isTree
  intro c
  by_contra hc_not
  have hdeg_c : 3 ≤ (T.neighborSet c).ncard := by omega
  have hcard_c : 3 ≤ (T.neighborFinset c).card := by
    change 3 ≤ T.degree c; rwa [← ncard_neighborSet]
  obtain ⟨S₃, hS₃_sub, hS₃_card⟩ := Finset.exists_subset_card_eq hcard_c
  let e₃ : Fin 3 ≃ S₃ := (S₃.equivFinOfCardEq hS₃_card).symm
  let a : Fin 3 → I := fun i ↦ (e₃ i).1
  have ha_inj : Function.Injective a := fun i j h ↦ e₃.injective (Subtype.ext h)
  have hca : ∀ i : Fin 3, T.Adj c (a i) := fun i ↦
    (T.mem_neighborFinset c (a i)).mp (hS₃_sub (e₃ i).2)
  have hℓ_ex : ∀ i : Fin 3, ∃ ℓ ∈ hT.sector c (a i), (T.neighborSet ℓ).ncard = 1 :=
    fun i ↦ exists_leaf_in_sector hT (hca i)
  let ℓ : Fin 3 → I := fun i ↦ Classical.choose (hℓ_ex i)
  have hℓ_sec : ∀ i : Fin 3, ℓ i ∈ hT.sector c (a i) := fun i ↦ (Classical.choose_spec (hℓ_ex i)).1
  have hℓ_deg : ∀ i : Fin 3, (T.neighborSet (ℓ i)).ncard = 1 :=
    fun i ↦ (Classical.choose_spec (hℓ_ex i)).2
  let P : Finset (I × I × I) := Finset.univ.filter fun p : I × I × I ↦
    BranchCand T hT c a ℓ bag 0 p.1 ∧ BranchCand T hT c a ℓ bag 1 p.2.1 ∧
      BranchCand T hT c a ℓ bag 2 p.2.2
  have hP_ne : P.Nonempty := ⟨(ℓ 0, ℓ 1, ℓ 2), Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, .leaf 0, .leaf 1, .leaf 2⟩⟩
  obtain ⟨⟨x₀, x₁, x₂⟩, hxP, hx_min⟩ :=
    Finset.exists_min_image P (fun p ↦ T.dist c p.1 + T.dist c p.2.1 + T.dist c p.2.2) hP_ne
  rw [Finset.mem_filter] at hxP
  obtain ⟨-, hx₀, hx₁, hx₂⟩ := hxP
  have hx₀' : BranchCand T hT c a ℓ bag 0 x₀ := hx₀
  have hx₁' : BranchCand T hT c a ℓ bag 1 x₁ := hx₁
  have hx₂' : BranchCand T hT c a ℓ bag 2 x₂ := hx₂
  let x : Fin 3 → I := fun i ↦ match i.1 with | 0 => x₀ | 1 => x₁ | _ => x₂
  have hx : ∀ i : Fin 3, BranchCand T hT c a ℓ bag i (x i) := by
    intro i; fin_cases i <;> assumption
  have hx_dist_min : ∀ (i : Fin 3) (y : I),
      BranchCand T hT c a ℓ bag i y → T.dist c (x i) ≤ T.dist c y := by
    intro i y hy
    fin_cases i
    · have h := hx_min (y, x₁, x₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hx₁', hx₂'⟩)
      change T.dist c x₀ ≤ T.dist c y
      change T.dist c x₀ + T.dist c x₁ + T.dist c x₂ ≤
        T.dist c y + T.dist c x₁ + T.dist c x₂ at h
      omega
    · have h := hx_min (x₀, y, x₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀', hy, hx₂'⟩)
      change T.dist c x₁ ≤ T.dist c y
      change T.dist c x₀ + T.dist c x₁ + T.dist c x₂ ≤
        T.dist c x₀ + T.dist c y + T.dist c x₂ at h
      omega
    · have h := hx_min (x₀, x₁, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀', hx₁', hy⟩)
      change T.dist c x₂ ≤ T.dist c y
      change T.dist c x₀ + T.dist c x₁ + T.dist c x₂ ≤
        T.dist c x₀ + T.dist c x₁ + T.dist c y at h
      omega
  have hx_inj : Function.Injective x := by
    intro i j hij; by_contra hne
    exact Set.disjoint_left.mp
      (hT.disjoint_sector_of_isChild_ne ⟨hca i, hT.isAncestor_root c _⟩
        ⟨hca j, hT.isAncestor_root c _⟩ (ha_inj.ne hne))
      (branchCand_mem_sector hℓ_sec (hx i)) (hij ▸ branchCand_mem_sector hℓ_sec (hx j))
  have hz_ex : ∀ i : Fin 3, ∃ z : V, IsUniqueBagVertex bag (x i) z :=
    fun i ↦ branchCand_exists_isUniqueBagVertex hJT hca ha_inj hℓ_sec hℓ_deg (hx i)
  let z : Fin 3 → V := fun i ↦ Classical.choose (hz_ex i)
  have hz : ∀ i : Fin 3, IsUniqueBagVertex bag (x i) (z i) :=
    fun i ↦ Classical.choose_spec (hz_ex i)
  have hz_ne {i j : Fin 3} (hij : i ≠ j) : z i ≠ z j := fun h ↦
    (hz j).2 (x i) (hx_inj.ne hij) (h ▸ (hz i).1)
  have hz_not_adj {i j : Fin 3} (hij : i ≠ j) : ¬ G.Adj (z i) (z j) := by
    intro hadj
    obtain ⟨t, hti, htj⟩ := hJT.isTreeDecomposition.exists_bag_of_adj hadj
    exact hij (hx_inj ((by_contra fun h ↦ (hz i).2 t h hti : t = x i).symm.trans
      (by_contra fun h ↦ (hz j).2 t h htj)))
  have hsep_ex : ∃ (i j k : Fin 3) (u v : I), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      s(u, v) ∈ (hT.uniquePath (x i) (x j)).edges ∧ bag u ∩ bag v ⊆ bag (x k) := by
    by_contra hnone; push Not at hnone
    have walk_av {i j k : Fin 3} (hik : i ≠ k) (hjk : j ≠ k) (hij : i ≠ j) :
        ∃ q : G.Walk (z i) (z j), ∀ y ∈ q.support, ¬ G.Adj y (z k) :=
      exists_walk_avoid_of_no_sep_subset hJT (hz i) (hz j) (hz k) (hx_inj.ne hik) (hx_inj.ne hjk)
        fun _ _ hmem ↦ hnone i j k _ _ hij hik hjk hmem
    exact (PaperLib.SimpleGraph.isATFree_iff.mp hAT) (z 0) (z 1) (z 2)
      ((isAsteroidalTriple_iff).mpr
        ⟨hz_ne (by decide : (0 : Fin 3) ≠ 1),
         hz_ne (by decide : (0 : Fin 3) ≠ 2),
         hz_ne (by decide : (1 : Fin 3) ≠ 2),
         hz_not_adj (by decide : (0 : Fin 3) ≠ 1),
         hz_not_adj (by decide : (0 : Fin 3) ≠ 2),
         hz_not_adj (by decide : (1 : Fin 3) ≠ 2),
         walk_av (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
           (by decide : (0 : Fin 3) ≠ 1),
         walk_av (by decide : (0 : Fin 3) ≠ 1) (by decide : (2 : Fin 3) ≠ 1)
           (by decide : (0 : Fin 3) ≠ 2),
         walk_av (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0)
           (by decide : (1 : Fin 3) ≠ 2)⟩)
  obtain ⟨i, j, k, u₀, v₀, hij, hik, hjk, hedge₀, hsub₀⟩ := hsep_ex
  have huv₀ : T.Adj u₀ v₀ := (hT.uniquePath (x i) (x j)).adj_of_mem_edges hedge₀
  obtain ⟨u, v, hch_uv, hedge, hsub_uv⟩ :
      ∃ u v : I, hT.IsChild c u v ∧ s(u, v) ∈ (hT.uniquePath (x i) (x j)).edges ∧
        bag u ∩ bag v ⊆ bag (x k) := by
    rcases (hT.adj_iff_isChild_or_isChild (o := c)).mp huv₀ with hc | hc
    · exact ⟨u₀, v₀, hc, hedge₀, hsub₀⟩
    · exact ⟨v₀, u₀, hc, Sym2.eq_swap ▸ hedge₀, Set.inter_comm (bag v₀) (bag u₀) ▸ hsub₀⟩
  have hc_on_ij : c ∈ (hT.uniquePath (x i) (x j)).support :=
    mem_uniquePath_of_disjoint_sector hT (hca i) (hca j) (ha_inj.ne hij)
      (branchCand_mem_sector hℓ_sec (hx i)) (branchCand_mem_sector hℓ_sec (hx j))
  have hm_ex : ∃ m : Fin 3, m ≠ k ∧ s(u, v) ∈ (hT.uniquePath c (x m)).edges := by
    have he := hedge
    rw [← hT.uniquePath_append_of_mem_support hc_on_ij, Walk.edges_append, List.mem_append] at he
    rcases he with h_ic | h_cj
    · rw [← hT.uniquePath_reverse c (x i), Walk.edges_reverse, List.mem_reverse] at h_ic
      exact ⟨i, hik, h_ic⟩
    · exact ⟨j, hjk, h_cj⟩
  obtain ⟨m, hmk, hedge_m⟩ := hm_ex
  have hanc_u : hT.IsAncestor c u (x m) := Walk.fst_mem_support_of_mem_edges _ hedge_m
  have hanc_v : hT.IsAncestor c v (x m) := Walk.snd_mem_support_of_mem_edges _ hedge_m
  have hdist_u_lt : T.dist c u < T.dist c (x m) := by
    have h1 := (hT.isChild_iff_adj_and_dist_eq.mp hch_uv).2
    have h2 := hT.vertexLength_le_of_isAncestor hanc_v
    rw [vertexLength_def, vertexLength_def] at h2; omega
  have hv_sec_m : v ∈ hT.sector c (a m) := mem_sector_of_isAncestor_ne_root hT (hca m)
    (branchCand_mem_sector hℓ_sec (hx m)) hanc_v hch_uv.ne_root
  have hxk_not_uv : x k ∉ hT.sector u v := by
    intro hmem
    rw [sector_eq_of_isChild hT hch_uv] at hmem
    exact Set.disjoint_left.mp
      (hT.disjoint_sector_of_isChild_ne ⟨hca k, hT.isAncestor_root c _⟩
        ⟨hca m, hT.isAncestor_root c _⟩ (ha_inj.ne hmk.symm))
      (branchCand_mem_sector hℓ_sec (hx k)) (hT.isAncestor_trans hv_sec_m hmem)
  have hdu : 3 ≤ (T.neighborSet u).ncard := by
    by_contra hdu_lt
    by_cases huc : u = c
    · subst huc; exact hdu_lt hdeg_c
    · have hp_adj : T.Adj u (hT.treeParent c u) := (hT.adj_treeParent huc).symm
      have hp_ne_v : hT.treeParent c u ≠ v := by
        intro h; have h1 := (hT.isChild_iff_adj_and_dist_eq.mp hch_uv).2
        have h2 := hT.vertexLength_treeParent_add_one huc
        rw [vertexLength_def, vertexLength_def] at h2; rw [h] at h2; omega
      have hge2 : 2 ≤ (T.neighborSet u).ncard := by
        have hsub_ns : ({v, hT.treeParent c u} : Set I) ⊆ T.neighborSet u := by
          rintro w (rfl | rfl) <;> [exact hch_uv.adj; exact hp_adj]
        have := Set.ncard_le_ncard hsub_ns (Set.toFinite _)
        rwa [Set.ncard_pair hp_ne_v.symm] at this
      have hu_sec_m : u ∈ hT.sector c (a m) := mem_sector_of_isAncestor_ne_root hT (hca m)
        (branchCand_mem_sector hℓ_sec (hx m)) hanc_u huc
      have := hx_dist_min m u (.step m k hmk hu_sec_m hch_uv (by omega) (hx k) hsub_uv)
      omega
  have hex_chain : ∃ m' : ℕ, Nonempty (BranchRelocChain T hT c a ℓ bag u v m') :=
    branchCand_to_chain hℓ_sec (hx k) hsub_uv hxk_not_uv
  let m_min := Nat.find hex_chain
  obtain ⟨ch⟩ := Nat.find_spec hex_chain
  have hm_min : ∀ m' < m_min, IsEmpty (BranchRelocChain T hT c a ℓ bag u v m') :=
    fun m' hm' ↦ not_nonempty_iff.mp (Nat.find_min hex_chain hm')
  have hu_not_B : ∀ b : Fin m_min, u ∉ hT.sector (ch.y b.castSucc) (ch.v_ch b) := by
    intro b hu_in
    rw [sector_eq_of_isChild hT (ch.h_ch b)] at hu_in
    have hu_sec_kb : u ∈ hT.sector c (a (ch.k b.castSucc)) := hT.isAncestor_trans
      (hT.isAncestor_trans (ch.h_sec b.castSucc) (ch.h_ch b).isAncestor) hu_in
    have huc : u ≠ c := fun h ↦
      hT.notMem_sector_of_isChild ⟨hca (ch.k b.castSucc), hT.isAncestor_root c _⟩ (h ▸ hu_sec_kb)
    have hu_sec_m : u ∈ hT.sector c (a m) := mem_sector_of_isAncestor_ne_root hT (hca m)
      (branchCand_mem_sector hℓ_sec (hx m)) hanc_u huc
    have hkb_m : ch.k b.castSucc = m := by
      by_contra hne
      exact Set.disjoint_left.mp
        (hT.disjoint_sector_of_isChild_ne ⟨hca (ch.k b.castSucc), hT.isAncestor_root c _⟩
          ⟨hca m, hT.isAncestor_root c _⟩ (ha_inj.ne hne))
        hu_sec_kb hu_sec_m
    have hyb_anc : hT.IsAncestor c (ch.y b.castSucc) (x m) :=
      hT.isAncestor_trans (ch.h_ch b).isAncestor (hT.isAncestor_trans hu_in hanc_u)
    have hlt_yb : T.dist c (ch.y b.castSucc) < T.dist c (x m) := by
      have h1 := hT.vertexLength_lt_of_isAncestor_ne hyb_anc fun h ↦ by
        have := hT.vertexLength_le_of_isAncestor (hT.isAncestor_trans hu_in hanc_u)
        have hvb_len := (ch.h_ch b).vertexLength_eq
        rw [vertexLength_def, vertexLength_def] at this hvb_len; rw [← h] at this; omega
      rw [vertexLength_def, vertexLength_def] at h1; exact h1
    exact absurd
      (hx_dist_min m (ch.y b.castSucc) (hkb_m ▸ branchRelocChain_branchCand ch b.castSucc))
      (by omega)
  obtain ⟨hJT', -, hu_deg', hy_deg', hother'⟩ :=
    relocSeq_inv hJT hca ha_inj hℓ_deg hch_uv hdu ch hm_min hu_not_B (m_min + 1) le_rfl
  let T' := relocSeq T (chainP ch) (chainQ ch) ch.y (m_min + 1)
  have hlt_leaves : numLeaves T' < numLeaves T := by
    let last : Fin (m_min + 1) := ⟨m_min, Nat.lt_succ_self m_min⟩
    have hlast_T : (T.neighborSet (ch.y last)).ncard = 1 := by
      rw [ch.h_leaf]; exact hℓ_deg (ch.k last)
    have hlast_T' : (T'.neighborSet (ch.y last)).ncard = 2 := by
      rw [(hy_deg' last).2.1 rfl, hlast_T]
    have hset : {w : I | (T'.neighborSet w).ncard = 1} =
        {w : I | (T.neighborSet w).ncard = 1} \ {ch.y last} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases hwu : w = u
      · subst hwu
        have h1 : (T'.neighborSet w).ncard + 1 = (T.neighborSet w).ncard :=
          hu_deg' (Nat.succ_pos m_min)
        have hTu : (T.neighborSet w).ncard ≠ 1 := by omega
        have hT'u : (T'.neighborSet w).ncard ≠ 1 := by omega
        exact iff_of_false hT'u fun h ↦ hTu h.1
      · by_cases hwy : ∃ s : Fin (m_min + 1), w = ch.y s
        · obtain ⟨s, rfl⟩ := hwy
          by_cases hsl : s = last
          · subst hsl; simp [hlast_T']
          · have hs_lt : s.1 < m_min := by
              have := s.2; have : s.1 ≠ m_min := fun h ↦ hsl (Fin.ext h); omega
            have h_eq : (T'.neighborSet (ch.y s)).ncard = (T.neighborSet (ch.y s)).ncard :=
              (hy_deg' s).2.2 (by omega)
            have hT_deg2 : (T.neighborSet (ch.y s)).ncard = 2 := by
              have hcast : (⟨s.1, hs_lt⟩ : Fin m_min).castSucc = s := Fin.ext rfl
              rw [← hcast]; exact ch.h_deg ⟨s.1, hs_lt⟩
            simp [h_eq, hT_deg2]
        · push Not at hwy
          have h_eq : (T'.neighborSet w).ncard = (T.neighborSet w).ncard := hother' w hwu hwy
          rw [h_eq]
          exact ⟨fun h ↦ ⟨h, fun heq ↦ hwy last heq⟩, fun h ↦ h.1⟩
    rw [numLeaves_def, numLeaves_def, hset, Set.ncard_sdiff_singleton_of_mem hlast_T]
    have hpos : 0 < {w : I | (T.neighborSet w).ncard = 1}.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨ch.y last, hlast_T⟩
    omega
  exact absurd (hmin T' hJT') (by omega)

end BranchingAT

section LekkerkerkerBoland

variable {V : Type*}

/-- Every finite chordal AT-free simple graph admits a clique path. -/
theorem IsChordal.exists_isCliquePath_of_isATFree [Finite V] {G : SimpleGraph V}
    (hC : G.IsChordal) (hAT : IsATFree G) :
    ∃ (n : ℕ) (bag : Fin n → Set V), G.IsCliquePath n bag := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let I := {C : Finset V // C ∈ G.maximalCliquesFinset}
  let bag : I → Set V := fun C ↦ (C.1 : Set V)
  have hex_k : ∃ k : ℕ, ∃ T : SimpleGraph I, G.IsJunctionTree T bag ∧ numLeaves T = k := by
    obtain ⟨T, hJT⟩ := hC.exists_isJunctionTree_on_maximalCliques
    exact ⟨numLeaves T, T, hJT, rfl⟩
  let k_min := Nat.find hex_k
  obtain ⟨T, hJT, hk_eq⟩ := Nat.find_spec hex_k
  have hmin : ∀ T' : SimpleGraph I, G.IsJunctionTree T' bag → numLeaves T ≤ numLeaves T' := by
    intro T' hJT'; rw [hk_eq]; exact Nat.find_min' hex_k ⟨T', hJT', rfl⟩
  have hncard_le := not_exists_three_le_ncard_of_min_leaves hJT hmin hAT
  have hdeg_le : ∀ x : I, T.degree x ≤ 2 := fun x ↦ by rw [← ncard_neighborSet]; exact hncard_le x
  obtain ⟨e⟩ := hJT.isTree.nonempty_iso_pathGraph_of_degree_le_two hdeg_le
  exact ⟨Fintype.card I, bag ∘ e.symm, hJT.comap_treeIso e.symm⟩

/-- Every finite chordal AT-free simple graph is an interval graph. -/
theorem IsChordal.isIntervalGraph_of_isATFree [Finite V] {G : SimpleGraph V}
    (hC : G.IsChordal) (hAT : IsATFree G) : IsIntervalGraph G := by
  obtain ⟨_, _, h⟩ := IsChordal.exists_isCliquePath_of_isATFree hC hAT
  exact h.isIntervalGraph

/-- **Lekkerkerker–Boland Theorem**: a finite simple graph is an interval graph if and only if it
is both chordal and asteroidal-triple-free. -/
theorem isIntervalGraph_iff_isChordal_and_isATFree [Finite V] {G : SimpleGraph V} :
    IsIntervalGraph G ↔ G.IsChordal ∧ IsATFree G :=
  ⟨fun h ↦ ⟨h.isChordal, isATFree_iff.mpr fun _ _ _ ↦ h.not_isAsteroidalTriple⟩,
    fun ⟨hC, hAT⟩ ↦ IsChordal.isIntervalGraph_of_isATFree hC hAT⟩

/-- Every finite AT-free non-interval graph with no induced cycle of length at least `5` contains
an induced `4`-cycle. -/
theorem IsATFree.exists_cycleGraph_four_embedding_of_not_isIntervalGraph [Finite V]
    {G : SimpleGraph V} (hAT : IsATFree G) (hNI : ¬ IsIntervalGraph G)
    (hNoLong : ∀ m : ℕ, 5 ≤ m → IsEmpty (cycleGraph m ↪g G)) :
    Nonempty (cycleGraph 4 ↪g G) := by
  have hNC : ¬ G.IsChordal := fun hC ↦ hNI (IsChordal.isIntervalGraph_of_isATFree hC hAT)
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding] at hNC
  push Not at hNC
  obtain ⟨m, hm_ge, hm_ne⟩ := hNC
  have hm_lt : m < 5 := by
    by_contra h5
    exact (hNoLong m (not_lt.mp h5)).false hm_ne.some
  have hm_eq : m = 4 := by omega
  exact hm_eq ▸ hm_ne

end LekkerkerkerBoland

end PaperLib.SimpleGraph
