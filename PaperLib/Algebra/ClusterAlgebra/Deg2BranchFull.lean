module

public import PaperLib.Algebra.ClusterAlgebra.Deg2BranchZero
public import PaperLib.Algebra.ClusterAlgebra.CycleObstructions

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Full Degree-2 Interior-Branch Tree Reduction

This module completes the degree-2 tree-extension reduction when the unique branch vertex `p j`
of the simply-laced Dynkin tree `T = diagramGraph B \ {v₀}` lies strictly inside the cycle path
`p 0 - ... - p m`, combining `exists_tree_of_deg2_branch_pos_left_zero` with the two-nonleaf
`a₁ = 2` cases (`m = 2, 3, 4`) and both cycle orientations `σ ∈ {1, -1}`.

## Main results

* `PaperLib.ClusterAlgebra.exists_tree_of_deg2_branch`: reduces any degree-2 interior-branch tree
  extension of a simply-laced Dynkin tree to a tree by matrix mutations.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras. II. Finite type classification*, Invent. Math.
  **154** (2003), no. 1, 63–121, Section 9 (Proposition 9.3, Lemmas 9.6–9.8).
  DOI: `10.1007/s00222-003-0302-y`.
-/

public section

namespace PaperLib.ClusterAlgebra

open Matrix

private lemma skew_symm_fm {K : Type*} {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (i j : K) :
    B i j = -B j i := by
  have h := congrFun (congrFun hSkew j) i
  simpa [Matrix.transpose_apply, Matrix.neg_apply] using h

private lemma skew_diag_fm {K : Type*} {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (i : K) :
    B i i = 0 := by
  have := skew_symm_fm hSkew i i; omega

private lemma edgeCard_congr_fm {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.edgeFinset.card = G₂.edgeFinset.card := by
  subst h; convert rfl

private lemma degree_congr_fm {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (h : G₁ = G₂) (x : V) :
    G₁.degree x = G₂.degree x := by
  subst h; convert rfl

private lemma armCard_congr_fm {V : Type*} {inst₁ inst₂ : Fintype V} {G₁ G₂ : SimpleGraph V}
    (h : G₁ = G₂) (a b : V) :
    @armCard V inst₁ G₁ a b = @armCard V inst₂ G₂ a b := by
  subst h; rw [Subsingleton.elim inst₁ inst₂]

section Deg2BranchFull

private lemma card_filter_ge_three {V : Type*} [Fintype V] {P : V → Prop}
    [DecidablePred P]
    {a b c : V} (ha : P a) (hb : P b) (hc : P c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ (Finset.univ.filter P).card := by
  classical
  have hsub : ({a, b, c} : Finset V) ⊆ Finset.univ.filter P := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hab, hac]
  exact hcard ▸ Finset.card_le_card hsub

private lemma card_filter_ge_two {V : Type*} [Fintype V] {P : V → Prop}
    [DecidablePred P]
    {a b : V} (ha : P a) (hb : P b) (hab : a ≠ b) :
    2 ≤ (Finset.univ.filter P).card := by
  classical
  have hsub : ({a, b} : Finset V) ⊆ Finset.univ.filter P := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hx with rfl | rfl <;> assumption
  have hcard : ({a, b} : Finset V).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
  exact hcard ▸ Finset.card_le_card hsub

private lemma fin8_inj_of_ne {K : Type*} {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : K}
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃) (h04 : a₀ ≠ a₄) (h05 : a₀ ≠ a₅)
    (h06 : a₀ ≠ a₆) (h07 : a₀ ≠ a₇) (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄)
    (h15 : a₁ ≠ a₅) (h16 : a₁ ≠ a₆) (h17 : a₁ ≠ a₇) (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄)
    (h25 : a₂ ≠ a₅) (h26 : a₂ ≠ a₆) (h27 : a₂ ≠ a₇) (h34 : a₃ ≠ a₄) (h35 : a₃ ≠ a₅)
    (h36 : a₃ ≠ a₆) (h37 : a₃ ≠ a₇) (h45 : a₄ ≠ a₅) (h46 : a₄ ≠ a₆) (h47 : a₄ ≠ a₇)
    (h56 : a₅ ≠ a₆) (h57 : a₅ ≠ a₇) (h67 : a₆ ≠ a₇) :
    Function.Injective ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> dsimp at hab
  all_goals first
    | rfl | exact absurd hab h01 | exact absurd hab h02 | exact absurd hab h03
    | exact absurd hab h04 | exact absurd hab h05 | exact absurd hab h06 | exact absurd hab h07
    | exact absurd hab h12 | exact absurd hab h13 | exact absurd hab h14 | exact absurd hab h15
    | exact absurd hab h16 | exact absurd hab h17 | exact absurd hab h23 | exact absurd hab h24
    | exact absurd hab h25 | exact absurd hab h26 | exact absurd hab h27 | exact absurd hab h34
    | exact absurd hab h35 | exact absurd hab h36 | exact absurd hab h37 | exact absurd hab h45
    | exact absurd hab h46 | exact absurd hab h47 | exact absurd hab h56 | exact absurd hab h57
    | exact absurd hab h67
    | exact absurd hab.symm h01 | exact absurd hab.symm h02 | exact absurd hab.symm h03
    | exact absurd hab.symm h04 | exact absurd hab.symm h05 | exact absurd hab.symm h06
    | exact absurd hab.symm h07 | exact absurd hab.symm h12 | exact absurd hab.symm h13
    | exact absurd hab.symm h14 | exact absurd hab.symm h15 | exact absurd hab.symm h16
    | exact absurd hab.symm h17 | exact absurd hab.symm h23 | exact absurd hab.symm h24
    | exact absurd hab.symm h25 | exact absurd hab.symm h26 | exact absurd hab.symm h27
    | exact absurd hab.symm h34 | exact absurd hab.symm h35 | exact absurd hab.symm h36
    | exact absurd hab.symm h37 | exact absurd hab.symm h45 | exact absurd hab.symm h46
    | exact absurd hab.symm h47 | exact absurd hab.symm h56 | exact absurd hab.symm h57
    | exact absurd hab.symm h67

private lemma fin7_inj_of_ne_fm {K : Type*} {a₀ a₁ a₂ a₃ a₄ a₅ a₆ : K}
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃) (h04 : a₀ ≠ a₄) (h05 : a₀ ≠ a₅)
    (h06 : a₀ ≠ a₆) (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄) (h15 : a₁ ≠ a₅)
    (h16 : a₁ ≠ a₆) (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h25 : a₂ ≠ a₅) (h26 : a₂ ≠ a₆)
    (h34 : a₃ ≠ a₄) (h35 : a₃ ≠ a₅) (h36 : a₃ ≠ a₆) (h45 : a₄ ≠ a₅) (h46 : a₄ ≠ a₆)
    (h56 : a₅ ≠ a₆) :
    Function.Injective ![a₀, a₁, a₂, a₃, a₄, a₅, a₆] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> dsimp at hab
  all_goals first
    | rfl | exact absurd hab h01 | exact absurd hab h02 | exact absurd hab h03
    | exact absurd hab h04 | exact absurd hab h05 | exact absurd hab h06 | exact absurd hab h12
    | exact absurd hab h13 | exact absurd hab h14 | exact absurd hab h15 | exact absurd hab h16
    | exact absurd hab h23 | exact absurd hab h24 | exact absurd hab h25 | exact absurd hab h26
    | exact absurd hab h34 | exact absurd hab h35 | exact absurd hab h36 | exact absurd hab h45
    | exact absurd hab h46 | exact absurd hab h56
    | exact absurd hab.symm h01 | exact absurd hab.symm h02 | exact absurd hab.symm h03
    | exact absurd hab.symm h04 | exact absurd hab.symm h05 | exact absurd hab.symm h06
    | exact absurd hab.symm h12 | exact absurd hab.symm h13 | exact absurd hab.symm h14
    | exact absurd hab.symm h15 | exact absurd hab.symm h16 | exact absurd hab.symm h23
    | exact absurd hab.symm h24 | exact absurd hab.symm h25 | exact absurd hab.symm h26
    | exact absurd hab.symm h34 | exact absurd hab.symm h35 | exact absurd hab.symm h36
    | exact absurd hab.symm h45 | exact absurd hab.symm h46 | exact absurd hab.symm h56

private lemma inducedTree_path_setup {K : Type*}
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (v₀ : K)
    {m : ℕ} (p : Fin (m + 1) → K) (hp_inj : Function.Injective p)
    (hp_ne : ∀ i : Fin (m + 1), p i ≠ v₀)
    (hp_step : ∀ i : Fin m, B (p i.castSucc) (p i.succ) ≠ 0) :
    let V := {x : K // x ≠ v₀}
    let T : SimpleGraph V := (TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}
    let pV : Fin (m + 1) → V := fun i ↦ ⟨p i, hp_ne i⟩
    Function.Injective pV ∧
      (∀ x y : V, T.Adj x y ↔ B x.val y.val ≠ 0) ∧
      (∀ i : Fin m, T.Adj (pV i.castSucc) (pV i.succ)) := by
  refine ⟨fun a b h ↦ hp_inj (congrArg Subtype.val h),
    fun x y ↦ diagramGraph_adj_iff_ne_zero hSkew,
    fun i ↦ (diagramGraph_adj_iff_ne_zero hSkew).mpr (hp_step i)⟩

private lemma exists_tree_of_deg2_branch_pos_a1_two {K : Type*} [Fintype K] [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    (hConn : (TauCeti.diagramGraph B).Connected)
    (v₀ : K)
    (hTree : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).IsTree)
    {m : ℕ} (hm : 2 ≤ m) (p : Fin (m + 1) → K) (hp_inj : Function.Injective p)
    (hp_ne : ∀ i : Fin (m + 1), p i ≠ v₀)
    (hB_v0_p0 : B v₀ (p ⟨0, by omega⟩) = 1)
    (hB_step : ∀ i : Fin m, B (p i.castSucc) (p i.succ) = 1)
    (hB_pm_v0 : B (p ⟨m, by omega⟩) v₀ = 1)
    (hv0_adj : ∀ z : K, B v₀ z ≠ 0 ↔ z = p ⟨0, by omega⟩ ∨ z = p ⟨m, by omega⟩)
    (hdeg_le : ∀ x : {x : K // x ≠ v₀},
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree x ≤ 3)
    (hdeg_uniq : ∀ x y : {x : K // x ≠ v₀},
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree x = 3 →
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree y = 3 → x = y)
    (harms : ∀ b u₁ u₂ u₃ : {x : K // x ≠ v₀},
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).Adj b u₁ →
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).Adj b u₂ →
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).Adj b u₃ →
      u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
      let T := (TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}
      let a₁ := armCard T b u₁
      let a₂ := armCard T b u₂
      let a₃ := armCard T b u₃
      ((a₁ = 1 ∧ a₂ = 1) ∨ (a₁ = 1 ∧ a₃ = 1) ∨ (a₂ = 1 ∧ a₃ = 1)) ∨
      (a₁ + a₂ + a₃ ≤ 7 ∧
        ((a₁ = 1 ∧ (a₂ = 2 ∨ a₃ = 2)) ∨
         (a₂ = 1 ∧ (a₁ = 2 ∨ a₃ = 2)) ∨
         (a₃ = 1 ∧ (a₁ = 2 ∨ a₂ = 2)))))
    (j : Fin (m + 1)) (hj0 : 0 < j.val) (hjm : j.val < m)
    (hb_deg : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree ⟨p j, hp_ne j⟩ = 3)
    (hp0_ne1 : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree
      ⟨p ⟨0, by omega⟩, hp_ne _⟩ ≠ 1)
    (hpm_ne1 : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree
      ⟨p ⟨m, by omega⟩, hp_ne _⟩ ≠ 1)
    (ha1_two : armCard ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀})
      ⟨p j, hp_ne j⟩ ⟨p ⟨j.val - 1, by omega⟩, hp_ne _⟩ = 2) :
    ∃ w : List K, (TauCeti.diagramGraph (matMutWord B w)).IsTree := by
  classical
  let V := {x : K // x ≠ v₀}
  let T : SimpleGraph V := (TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}
  let pV : Fin (m + 1) → V := fun i ↦ ⟨p i, hp_ne i⟩
  obtain ⟨hpV_inj, hT_adj, hpV_step⟩ :=
    inducedTree_path_setup hSkew v₀ p hp_inj hp_ne (fun i ↦ by rw [hB_step i]; decide)
  have hdegT : ∀ x : V, T.degree x =
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree x := fun _ ↦ by convert rfl
  have hdeg_other : ∀ x : V, x ≠ pV j → T.degree x ≤ 2 := fun x hx ↦ by
    have hle := hdeg_le x; rw [← hdegT x] at hle; by_contra hgt
    exact hx (hdeg_uniq x (pV j) (by rw [← hdegT]; omega) hb_deg)
  have hbu1 : T.Adj (pV j) (pV ⟨j.val - 1, by omega⟩) := by
    have h := (hpV_step ⟨j.val - 1, by omega⟩).symm
    have h1 : (⟨j.val - 1, by omega⟩ : Fin m).succ = j := Fin.ext (by dsimp; omega)
    rwa [h1] at h
  have hbu2 : T.Adj (pV j) (pV ⟨j.val + 1, by omega⟩) := hpV_step ⟨j.val, hjm⟩
  have hu12 : pV ⟨j.val - 1, by omega⟩ ≠ pV ⟨j.val + 1, by omega⟩ :=
    hpV_inj.ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
  obtain ⟨wb, hwb_adj, hwb_ne1, hwb_ne2, hb_adj_iff⟩ :=
    deg_eq_three_exists_third (by rw [hdegT]; exact hb_deg) hbu1 hbu2 hu12
  have hwb_not_p : ∀ r : Fin (m + 1), pV r ≠ wb := fun r hr ↦ by
    rcases lt_trichotomy r.val j.val with hlt | heq | hgt
    · exact treeBranch_disjoint hTree hbu1 hwb_adj hwb_ne1.symm wb
        (hr ▸ path_mem_treeBranch_left pV hpV_inj hpV_step j hj0 r hlt)
        (mem_treeBranch_self hwb_adj)
    · have hpj : pV r = pV j := congrArg pV (Fin.ext heq)
      exact hwb_adj.ne (hpj.symm.trans hr)
    · exact treeBranch_disjoint hTree hbu2 hwb_adj hwb_ne2.symm wb
        (hr ▸ path_mem_treeBranch_right pV hpV_inj hpV_step j hjm r hgt)
        (mem_treeBranch_self hwb_adj)
  have hbr1_no_b : pV j ∉ treeBranch T (pV ⟨1, by omega⟩) (pV ⟨0, by omega⟩) := by
    intro hmem
    by_cases hj1' : j.val = 1
    · exact not_mem_treeBranch_root (pV ⟨1, by omega⟩) (pV ⟨0, by omega⟩)
        (by rwa [show pV j = pV ⟨1, by omega⟩ from congrArg pV (Fin.ext hj1')] at hmem)
    · exact treeBranch_adj_disjoint hTree (hpV_step ⟨0, by omega⟩) (pV j)
        (path_mem_treeBranch_right pV hpV_inj hpV_step ⟨0, by omega⟩ (by dsimp; omega) j
          (by dsimp; omega)) hmem
  obtain ⟨s₁, t1V, ht1_inj, ht1_br, ht1_rng, ht1_c0, ht1_adj, _⟩ :=
    extract_path_tail hTree (Fintype.card V) (pV ⟨1, by omega⟩) (pV ⟨0, by omega⟩)
      (hpV_step ⟨0, by omega⟩).symm (by rw [armCard_eq_card_filter]; exact Finset.card_le_univ _)
      (fun x hx ↦ hdeg_other x (fun heq ↦ hbr1_no_b (heq ▸ hx)))
  have hs1_pos : 0 < s₁ := by
    by_contra h0; push Not at h0
    have hs10 : s₁ = 0 := by omega
    have hdeg1 : T.degree (pV ⟨0, by omega⟩) = 1 := by
      have hnf : T.neighborFinset (pV ⟨0, by omega⟩) = {pV ⟨1, by omega⟩} := by
        ext x; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, ht1_c0]
        exact ⟨fun h ↦ h.elim id (fun ⟨hs, _⟩ ↦ by omega), fun h ↦ Or.inl h⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
    exact hp0_ne1 (by rw [← hdegT]; exact hdeg1)
  have ht1_in_a1 : ∀ r : Fin s₁, t1V r ∈ treeBranch T (pV j) (pV ⟨j.val - 1, by omega⟩) :=
    fun r ↦ by
      have h := path_treeBranch_sub_left hTree pV hpV_inj hpV_step j.val (by omega) hj0
        (t1V r) (ht1_br r).1
      rwa [show (⟨j.val, by omega⟩ : Fin (m + 1)) = j from Fin.ext rfl] at h
  have hp0_in_a1 : pV ⟨0, by omega⟩ ∈ treeBranch T (pV j) (pV ⟨j.val - 1, by omega⟩) :=
    path_mem_treeBranch_left pV hpV_inj hpV_step j hj0 ⟨0, by omega⟩ (by dsimp; omega)
  have ha1_eq : armCard T (pV j) (pV ⟨j.val - 1, by omega⟩) = 2 := ha1_two
  have hj1 : j.val = 1 := by
    by_contra hne
    have hge : 2 ≤ j.val := by omega
    have h3 : 3 ≤ armCard T (pV j) (pV ⟨j.val - 1, by omega⟩) := by
      rw [armCard_eq_card_filter]
      refine card_filter_ge_three hp0_in_a1 (mem_treeBranch_self hbu1) (ht1_in_a1 ⟨0, hs1_pos⟩)
        (hpV_inj.ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega))
        (ht1_br ⟨0, hs1_pos⟩).2.symm ?_
      intro heq
      have hjm1_mem : pV ⟨j.val - 1, by omega⟩ ∈
          treeBranch T (pV ⟨0, by omega⟩) (pV ⟨1, by omega⟩) := by
        by_cases hj2 : j.val = 2
        · have : pV ⟨j.val - 1, by omega⟩ = pV ⟨1, by omega⟩ :=
            congrArg pV (Fin.ext (by dsimp; omega))
          rw [this]; exact mem_treeBranch_self (hpV_step ⟨0, by omega⟩)
        · exact path_mem_treeBranch_right pV hpV_inj hpV_step ⟨0, by omega⟩ (by dsimp; omega)
            ⟨j.val - 1, by omega⟩ (by dsimp; omega)
      exact treeBranch_adj_disjoint hTree (hpV_step ⟨0, by omega⟩) (t1V ⟨0, hs1_pos⟩)
        (heq ▸ hjm1_mem) (ht1_br ⟨0, hs1_pos⟩).1
    omega
  have hs1_eq : s₁ = 1 := by
    by_contra hne
    have hge : 2 ≤ s₁ := by omega
    have h3 : 3 ≤ armCard T (pV j) (pV ⟨j.val - 1, by omega⟩) := by
      rw [armCard_eq_card_filter]
      exact card_filter_ge_three hp0_in_a1 (ht1_in_a1 ⟨0, hs1_pos⟩) (ht1_in_a1 ⟨1, by omega⟩)
        (ht1_br ⟨0, hs1_pos⟩).2.symm (ht1_br ⟨1, by omega⟩).2.symm
        (ht1_inj.ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega))
    omega
  have hstep_end : T.Adj (pV ⟨m - 1, by omega⟩) (pV ⟨m, by omega⟩) := by
    have h := hpV_step ⟨m - 1, by omega⟩
    rwa [show (⟨m - 1, by omega⟩ : Fin m).succ = ⟨m, by omega⟩ from Fin.ext (by dsimp; omega)] at h
  have hbr2_no_b : pV j ∉ treeBranch T (pV ⟨m - 1, by omega⟩) (pV ⟨m, by omega⟩) := by
    intro hmem
    by_cases hjm1 : j.val = m - 1
    · exact not_mem_treeBranch_root (pV ⟨m - 1, by omega⟩) (pV ⟨m, by omega⟩)
        (by rwa [show pV j = pV ⟨m - 1, by omega⟩ from congrArg pV (Fin.ext hjm1)] at hmem)
    · exact treeBranch_adj_disjoint hTree hstep_end (pV j) hmem
        (path_mem_treeBranch_left pV hpV_inj hpV_step ⟨m, by omega⟩ (by dsimp; omega) j
          (by dsimp; omega))
  obtain ⟨s₂, t2V, ht2_inj, ht2_br, ht2_rng, ht2_c0, ht2_adj, _⟩ :=
    extract_path_tail hTree (Fintype.card V) (pV ⟨m - 1, by omega⟩) (pV ⟨m, by omega⟩)
      hstep_end (by rw [armCard_eq_card_filter]; exact Finset.card_le_univ _)
      (fun x hx ↦ hdeg_other x (fun heq ↦ hbr2_no_b (heq ▸ hx)))
  have hs2_pos : 0 < s₂ := by
    by_contra h0; push Not at h0
    have hs20 : s₂ = 0 := by omega
    have hdeg1 : T.degree (pV ⟨m, by omega⟩) = 1 := by
      have hnf : T.neighborFinset (pV ⟨m, by omega⟩) = {pV ⟨m - 1, by omega⟩} := by
        ext x; rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, ht2_c0]
        exact ⟨fun h ↦ h.elim id (fun ⟨hs, _⟩ ↦ by omega), fun h ↦ Or.inl h⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
    exact hpm_ne1 (by rw [← hdegT]; exact hdeg1)
  have ht2_not_p : ∀ (r : Fin s₂) (q : Fin (m + 1)), pV q ≠ t2V r := fun r q hq ↦ by
    by_cases hqm : q.val = m
    · rw [show q = ⟨m, by omega⟩ from Fin.ext hqm] at hq; exact (ht2_br r).2 hq.symm
    · exact treeBranch_adj_disjoint hTree hstep_end (t2V r) (ht2_br r).1
        (hq ▸ path_mem_treeBranch_left pV hpV_inj hpV_step ⟨m, by omega⟩ (by dsimp; omega) q
          (by dsimp; omega))
  have ha2_lb : m - j.val + s₂ ≤ armCard T (pV j) (pV ⟨j.val + 1, by omega⟩) := by
    let f : Fin (m - j.val + s₂) → V := fun r ↦
      if h : r.val < m - j.val then pV ⟨j.val + 1 + r.val, by omega⟩
      else t2V ⟨r.val - (m - j.val), by omega⟩
    have hf_inj : Function.Injective f := by
      intro a b hab; dsimp [f] at hab; split_ifs at hab with ha hb
      · have := congrArg Fin.val (hpV_inj hab); dsimp at this; exact Fin.ext (by omega)
      · exact absurd hab (ht2_not_p _ _)
      · exact absurd hab.symm (ht2_not_p _ _)
      · have := congrArg Fin.val (ht2_inj hab); dsimp at this; exact Fin.ext (by omega)
    have hf_mem : ∀ r : Fin (m - j.val + s₂),
        f r ∈ treeBranch T (pV j) (pV ⟨j.val + 1, by omega⟩) := fun r ↦ by
      dsimp [f]; split_ifs with hr
      · exact path_mem_treeBranch_right pV hpV_inj hpV_step j hjm
          ⟨j.val + 1 + r.val, by omega⟩ (by dsimp; omega)
      · have h := path_treeBranch_sub_right hTree pV hpV_inj hpV_step j.val hjm
          (t2V ⟨r.val - (m - j.val), by omega⟩) (ht2_br ⟨r.val - (m - j.val), by omega⟩).1
        rwa [show (⟨j.val, by omega⟩ : Fin (m + 1)) = j from Fin.ext rfl] at h
    rw [armCard_eq_card_filter]
    have hsub : Finset.univ.image f ⊆
        Finset.univ.filter (fun x ↦ x ∈ treeBranch T (pV j) (pV ⟨j.val + 1, by omega⟩)) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_mem r⟩
    calc m - j.val + s₂ = (Finset.univ.image f).card := by
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      _ ≤ _ := Finset.card_le_card hsub
  have ha3_pos : 1 ≤ armCard T (pV j) wb := by
    rw [armCard_eq_card_filter]
    exact Finset.one_le_card.mpr ⟨wb, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mem_treeBranch_self hwb_adj⟩⟩
  have har := harms (pV j) (pV ⟨j.val - 1, by omega⟩) (pV ⟨j.val + 1, by omega⟩) wb
    hbu1 hbu2 hwb_adj hu12 hwb_ne1.symm hwb_ne2.symm
  dsimp only at har
  change ((armCard T (pV j) (pV ⟨j.val - 1, by omega⟩) = 1 ∧
      armCard T (pV j) (pV ⟨j.val + 1, by omega⟩) = 1) ∨
    (armCard T (pV j) (pV ⟨j.val - 1, by omega⟩) = 1 ∧ armCard T (pV j) wb = 1) ∨
    (armCard T (pV j) (pV ⟨j.val + 1, by omega⟩) = 1 ∧ armCard T (pV j) wb = 1)) ∨
    (armCard T (pV j) (pV ⟨j.val - 1, by omega⟩) +
      armCard T (pV j) (pV ⟨j.val + 1, by omega⟩) + armCard T (pV j) wb ≤ 7 ∧
      ((armCard T (pV j) (pV ⟨j.val - 1, by omega⟩) = 1 ∧
        (armCard T (pV j) (pV ⟨j.val + 1, by omega⟩) = 2 ∨ armCard T (pV j) wb = 2)) ∨
       (armCard T (pV j) (pV ⟨j.val + 1, by omega⟩) = 1 ∧
        (armCard T (pV j) (pV ⟨j.val - 1, by omega⟩) = 2 ∨ armCard T (pV j) wb = 2)) ∨
       (armCard T (pV j) wb = 1 ∧
        (armCard T (pV j) (pV ⟨j.val - 1, by omega⟩) = 2 ∨
         armCard T (pV j) (pV ⟨j.val + 1, by omega⟩) = 2)))) at har
  have ha3_eq : armCard T (pV j) wb = 1 := by omega
  have hm_s2 : m + s₂ ≤ 5 := by omega
  have hwb_only : ∀ x : V, T.Adj wb x ↔ x = pV j := fun x ↦ by
    refine ⟨fun hwx ↦ ?_, fun hx ↦ hx ▸ hwb_adj.symm⟩
    by_contra hne
    have hmem : x ∈ treeBranch T (pV j) wb :=
      mem_treeBranch_of_adj (mem_treeBranch_self hwb_adj) hwx hne
    have h2 : 2 ≤ armCard T (pV j) wb := by
      rw [armCard_eq_card_filter]
      exact card_filter_ge_two (mem_treeBranch_self hwb_adj) hmem hwx.ne
    omega
  let l₀V : V := t1V ⟨0, hs1_pos⟩
  have hl0_not_p : ∀ r : Fin (m + 1), pV r ≠ l₀V := fun r h ↦ by
    by_cases hr0 : r.val = 0
    · rw [show r = ⟨0, by omega⟩ from Fin.ext hr0] at h; exact (ht1_br ⟨0, hs1_pos⟩).2 h.symm
    · exact treeBranch_adj_disjoint hTree (hpV_step ⟨0, by omega⟩) l₀V
        (h ▸ path_mem_treeBranch_right pV hpV_inj hpV_step ⟨0, by omega⟩ (by dsimp; omega) r
          (by dsimp; omega)) (ht1_br ⟨0, hs1_pos⟩).1
  have hl0_ne_wb : l₀V ≠ wb := fun h ↦
    treeBranch_disjoint hTree hbu1 hwb_adj hwb_ne1.symm wb
      (h ▸ ht1_in_a1 ⟨0, hs1_pos⟩) (mem_treeBranch_self hwb_adj)
  have ht2_ne_wb : ∀ r : Fin s₂, t2V r ≠ wb := fun r h ↦ by
    have hsub := path_treeBranch_sub_right hTree pV hpV_inj hpV_step j.val hjm _ (ht2_br r).1
    rw [show (⟨j.val, by omega⟩ : Fin (m + 1)) = j from Fin.ext rfl] at hsub
    exact treeBranch_disjoint hTree hbu2 hwb_adj hwb_ne2.symm wb (h ▸ hsub)
      (mem_treeBranch_self hwb_adj)
  have ht2_ne_l0 : ∀ r : Fin s₂, t2V r ≠ l₀V := fun r h ↦ by
    have hsub := path_treeBranch_sub_right hTree pV hpV_inj hpV_step j.val hjm _ (ht2_br r).1
    rw [show (⟨j.val, by omega⟩ : Fin (m + 1)) = j from Fin.ext rfl] at hsub
    exact treeBranch_disjoint hTree hbu1 hbu2 hu12 l₀V (ht1_in_a1 ⟨0, hs1_pos⟩) (h ▸ hsub)
  have hB_v0_l0 : B v₀ l₀V.val = 0 := by
    by_contra hne; rcases (hv0_adj _).mp hne with h | h
    · exact hl0_not_p ⟨0, by omega⟩ (Subtype.ext h.symm)
    · exact hl0_not_p ⟨m, by omega⟩ (Subtype.ext h.symm)
  have hB_v0_wb : B v₀ wb.val = 0 := by
    by_contra hne; rcases (hv0_adj _).mp hne with h | h
    · exact hwb_not_p ⟨0, by omega⟩ (Subtype.ext h.symm)
    · exact hwb_not_p ⟨m, by omega⟩ (Subtype.ext h.symm)
  have hB_v0_t2 : ∀ r : Fin s₂, B v₀ (t2V r).val = 0 := fun r ↦ by
    by_contra hne; rcases (hv0_adj _).mp hne with h | h
    · exact ht2_not_p r ⟨0, by omega⟩ (Subtype.ext h.symm)
    · exact ht2_not_p r ⟨m, by omega⟩ (Subtype.ext h.symm)
  have hpj_eq_p1 : pV j = pV ⟨1, by omega⟩ := congrArg pV (Fin.ext hj1)
  have hpj_val : p j = p ⟨1, by omega⟩ := congrArg Subtype.val hpj_eq_p1
  have hl0_adj_K : ∀ x : K, B l₀V.val x ≠ 0 ↔ x = p ⟨0, by omega⟩ := fun x ↦ by
    by_cases hxv : x = v₀
    · subst x; rw [skew_symm_fm hSkew, hB_v0_l0]; simp [(hp_ne _).symm]
    · rw [← hT_adj l₀V ⟨x, hxv⟩, ht1_adj ⟨0, hs1_pos⟩ ⟨x, hxv⟩]
      simp only [lt_self_iff_false, ↓reduceDIte]
      exact ⟨fun h ↦ h.elim (fun h ↦ congrArg Subtype.val h) (fun ⟨hi, _⟩ ↦ by omega),
        fun h ↦ Or.inl (Subtype.ext h)⟩
  have hwb_adj_K : ∀ x : K, B wb.val x ≠ 0 ↔ x = p ⟨1, by omega⟩ := fun x ↦ by
    by_cases hxv : x = v₀
    · subst x; rw [skew_symm_fm hSkew, hB_v0_wb]; simp [(hp_ne _).symm]
    · rw [← hT_adj wb ⟨x, hxv⟩, hwb_only ⟨x, hxv⟩, hpj_eq_p1]
      exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
  have hp0_adj_K : ∀ x : K, B (p ⟨0, by omega⟩) x ≠ 0 ↔
      x = p ⟨1, by omega⟩ ∨ x = v₀ ∨ x = l₀V.val := fun x ↦ by
    by_cases hxv : x = v₀
    · subst x; simp only [true_or, or_true, iff_true]; rw [skew_symm_fm hSkew, hB_v0_p0]; decide
    · rw [← hT_adj (pV ⟨0, by omega⟩) ⟨x, hxv⟩, ht1_c0 ⟨x, hxv⟩]
      exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (congrArg Subtype.val h))
          (fun ⟨_, h⟩ ↦ Or.inr (Or.inr (congrArg Subtype.val h))),
        fun h ↦ h.elim (fun h ↦ Or.inl (Subtype.ext h))
          (fun h ↦ h.elim (fun h ↦ absurd h hxv) (fun h ↦ Or.inr ⟨hs1_pos, Subtype.ext h⟩))⟩
  have hp1_adj_K : ∀ x : K, B (p ⟨1, by omega⟩) x ≠ 0 ↔
      x = p ⟨0, by omega⟩ ∨ x = p ⟨2, by omega⟩ ∨ x = wb.val := fun x ↦ by
    by_cases hxv : x = v₀
    · subst x
      have h0 : B (p ⟨1, by omega⟩) v₀ = 0 := by
        rw [skew_symm_fm hSkew]; by_contra hne
        rcases (hv0_adj _).mp (by simpa using hne) with h | h
        · have := congrArg Fin.val (hp_inj h); dsimp at this; omega
        · have := congrArg Fin.val (hp_inj h); dsimp at this; omega
      simp only [h0, ne_eq, not_true_eq_false, false_iff, not_or]
      exact ⟨(hp_ne _).symm, (hp_ne _).symm, wb.2.symm⟩
    · rw [← hT_adj (pV ⟨1, by omega⟩) ⟨x, hxv⟩, ← hpj_eq_p1, hb_adj_iff ⟨x, hxv⟩,
        show pV ⟨j.val - 1, by omega⟩ = pV ⟨0, by omega⟩ from
          congrArg pV (Fin.ext (by dsimp; omega)),
        show pV ⟨j.val + 1, by omega⟩ = pV ⟨2, by omega⟩ from
          congrArg pV (Fin.ext (by dsimp; omega))]
      exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (congrArg Subtype.val h))
          (fun h ↦ h.elim (fun h ↦ Or.inr (Or.inl (congrArg Subtype.val h)))
            (fun h ↦ Or.inr (Or.inr (congrArg Subtype.val h)))),
        fun h ↦ h.elim (fun h ↦ Or.inl (Subtype.ext h))
          (fun h ↦ h.elim (fun h ↦ Or.inr (Or.inl (Subtype.ext h)))
            (fun h ↦ Or.inr (Or.inr (Subtype.ext h))))⟩
  have hpi_adj_K : ∀ (r : Fin (m + 1)), 2 ≤ r.val → (hr : r.val < m) → ∀ x : K,
      B (p r) x ≠ 0 ↔ x = p ⟨r.val - 1, by omega⟩ ∨ x = p ⟨r.val + 1, by omega⟩ := by
    intro r hr2 hrm x
    by_cases hxv : x = v₀
    · subst x
      have h0 : B (p r) v₀ = 0 := by
        rw [skew_symm_fm hSkew]; by_contra hne
        rcases (hv0_adj _).mp (by simpa using hne) with h | h
        · have := congrArg Fin.val (hp_inj h); dsimp at this; omega
        · have := congrArg Fin.val (hp_inj h); dsimp at this; omega
      simp only [h0, ne_eq, not_true_eq_false, false_iff, not_or]
      exact ⟨(hp_ne _).symm, (hp_ne _).symm⟩
    · have h1 : (⟨r.val - 1, by omega⟩ : Fin m).succ = r := Fin.ext (by dsimp; omega)
      have h2 : (⟨r.val - 1, by omega⟩ : Fin m).castSucc = ⟨r.val - 1, by omega⟩ := Fin.ext rfl
      have h3 : (⟨r.val, hrm⟩ : Fin m).castSucc = r := Fin.ext rfl
      have h4 : (⟨r.val, hrm⟩ : Fin m).succ = ⟨r.val + 1, by omega⟩ := Fin.ext rfl
      have hpr_l : T.Adj (pV r) (pV ⟨r.val - 1, by omega⟩) := by
        have h := (hpV_step ⟨r.val - 1, by omega⟩).symm; rwa [h1, h2] at h
      have hpr_r : T.Adj (pV r) (pV ⟨r.val + 1, by omega⟩) := by
        have h := hpV_step ⟨r.val, hrm⟩; rwa [h3, h4] at h
      have hadj := deg_le_two_adj_iff
        (hdeg_other (pV r) (hpV_inj.ne (fun h ↦ by have := congrArg Fin.val h; omega)))
        hpr_l hpr_r (hpV_inj.ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega))
        ⟨x, hxv⟩
      rw [← hT_adj (pV r) ⟨x, hxv⟩, hadj]
      exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (congrArg Subtype.val h))
          (fun h ↦ Or.inr (congrArg Subtype.val h)),
        fun h ↦ h.elim (fun h ↦ Or.inl (Subtype.ext h)) (fun h ↦ Or.inr (Subtype.ext h))⟩
  have hpne : ∀ a b : Fin (m + 1), a.val ≠ b.val → p a ≠ p b :=
    fun a b h ↦ hp_inj.ne (fun heq ↦ h (congrArg Fin.val heq))
  have hm_cases : m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hm_cases with hm2 | hm3 | hm4
  · -- m = 2: 4-cycle p0 -> p1 -> p2 -> v0 -> p0 with leaves l0 at p0, wb at p1, tail t2V at p2
    have hcard_G : (TauCeti.diagramGraph B).edgeFinset.card = Fintype.card K := by
      have hV_ne : Nonempty V := ⟨pV ⟨0, by omega⟩⟩
      have he := edgeCard_eq_induce_add_degree (TauCeti.diagramGraph B) v₀
      have ht := hTree.card_edgeFinset
      have hcongr : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).edgeFinset.card + 1 =
          Fintype.card V := by
        rw [edgeCard_congr_fm (G₂ := (TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}) rfl]
        exact ht
      have hcardV : Fintype.card V + 1 = Fintype.card K := by
        have h1 := Fintype.card_subtype_compl (fun x : K ↦ x = v₀)
        simp only [Fintype.card_unique] at h1
        have hpos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨v₀⟩
        change Fintype.card {x : K // ¬ x = v₀} + 1 = Fintype.card K; omega
      have hdeg_v0 : (TauCeti.diagramGraph B).degree v₀ = 2 := by
        have hnf : (TauCeti.diagramGraph B).neighborFinset v₀ =
            {p ⟨0, by omega⟩, p ⟨m, by omega⟩} := by
          ext z; rw [SimpleGraph.mem_neighborFinset, diagramGraph_adj_iff_ne_zero hSkew,
            hv0_adj, Finset.mem_insert, Finset.mem_singleton]
        have hp0m : p ⟨0, by omega⟩ ≠ p ⟨m, by omega⟩ := hpne _ _ (by dsimp; omega)
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
          Finset.card_insert_of_notMem (by rw [Finset.mem_singleton]; exact hp0m),
          Finset.card_singleton]
      have hcongr2 : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).edgeFinset.card +
          (TauCeti.diagramGraph B).degree v₀ = (TauCeti.diagramGraph B).edgeFinset.card := by
        rw [he, edgeCard_congr_fm rfl]
      omega
    let k := s₂ - 1
    let t : Fin (k + 2) → K := fun i ↦
      if h : i.val = k + 1 then p ⟨2, by omega⟩ else (t2V ⟨k - i.val, by omega⟩).val
    have ht_end : t ⟨k + 1, by omega⟩ = p ⟨2, by omega⟩ := by simp [t]
    have ht_lt : ∀ (i : Fin (k + 2)), i.val < k + 1 → t i = (t2V ⟨k - i.val, by omega⟩).val :=
      fun i hi ↦ by simp only [t, show i.val ≠ k + 1 by omega, ↓reduceDIte]
    have ht_inj : Function.Injective t := by
      intro a b hab; dsimp [t] at hab; split_ifs at hab with ha hb
      · exact Fin.ext (by omega)
      · exact absurd (Subtype.ext hab) (ht2_not_p _ ⟨2, by omega⟩)
      · exact absurd (Subtype.ext hab.symm) (ht2_not_p _ ⟨2, by omega⟩)
      · have := congrArg Fin.val (ht2_inj (Subtype.ext hab)); dsimp at this
        exact Fin.ext (by omega)
    have hpm : p ⟨m, by omega⟩ = p ⟨2, by omega⟩ := congrArg p (Fin.ext hm2)
    have hp2_adj_K : ∀ x : K, B (p ⟨2, by omega⟩) x ≠ 0 ↔
        x = p ⟨1, by omega⟩ ∨ x = v₀ ∨ x = (t2V ⟨0, hs2_pos⟩).val := fun x ↦ by
      by_cases hxv : x = v₀
      · subst x; simp only [true_or, or_true, iff_true]; rw [← hpm, hB_pm_v0]; decide
      · rw [← hT_adj (pV ⟨2, by omega⟩) ⟨x, hxv⟩,
          show pV ⟨2, by omega⟩ = pV ⟨m, by omega⟩ from Subtype.ext hpm.symm, ht2_c0 ⟨x, hxv⟩,
          show pV ⟨m - 1, by omega⟩ = pV ⟨1, by omega⟩ from
            congrArg pV (Fin.ext (by dsimp; omega))]
        exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (congrArg Subtype.val h))
            (fun ⟨_, h⟩ ↦ Or.inr (Or.inr (congrArg Subtype.val h))),
          fun h ↦ h.elim (fun h ↦ Or.inl (Subtype.ext h))
            (fun h ↦ h.elim (fun h ↦ absurd h hxv) (fun h ↦ Or.inr ⟨hs2_pos, Subtype.ext h⟩))⟩
    refine exists_tree_of_four_cycle_two_leaves_tail hSkew h1b hConn hcard_G
      (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) v₀ l₀V.val wb.val t ht_inj ?_ ?_ ?_ ?_ ?_
      (hpne _ _ (by dsimp; omega)) (hp_ne _) (fun h ↦ hl0_not_p ⟨0, by omega⟩ (Subtype.ext h))
      (fun h ↦ hwb_not_p ⟨0, by omega⟩ (Subtype.ext h)) (hp_ne _)
      (fun h ↦ hl0_not_p ⟨1, by omega⟩ (Subtype.ext h))
      (fun h ↦ hwb_not_p ⟨1, by omega⟩ (Subtype.ext h))
      l₀V.2.symm wb.2.symm (fun h ↦ hl0_ne_wb (Subtype.ext h))
      (hB_step ⟨0, by omega⟩) (by rw [ht_end]; exact hB_step ⟨1, by omega⟩)
      (by rw [ht_end, ← hpm]; exact hB_pm_v0) hB_v0_p0 hp0_adj_K
      (by intro x; rw [ht_end]; exact hp1_adj_K x)
      (by intro x; rw [ht_end, ht_lt ⟨k, by omega⟩ (by dsimp; omega)]
          have h0 : (⟨k - k, by omega⟩ : Fin s₂) = ⟨0, hs2_pos⟩ := Fin.ext (by dsimp; omega)
          rw [h0]; exact hp2_adj_K x)
      hl0_adj_K hwb_adj_K ?_
    · rintro ⟨i, hi⟩; dsimp [t] at hi; split_ifs at hi
      · exact hpne _ _ (by dsimp; omega) hi.symm
      · exact ht2_not_p _ ⟨0, by omega⟩ (Subtype.ext hi.symm)
    · rintro ⟨i, hi⟩; dsimp [t] at hi; split_ifs at hi
      · exact hpne _ _ (by dsimp; omega) hi.symm
      · exact ht2_not_p _ ⟨1, by omega⟩ (Subtype.ext hi.symm)
    · rintro ⟨i, hi⟩; dsimp [t] at hi; split_ifs at hi
      · exact hp_ne _ hi
      · exact (t2V _).2 hi
    · rintro ⟨i, hi⟩; dsimp [t] at hi; split_ifs at hi
      · exact hl0_not_p ⟨2, by omega⟩ (Subtype.ext hi)
      · exact ht2_ne_l0 _ (Subtype.ext hi)
    · rintro ⟨i, hi⟩; dsimp [t] at hi; split_ifs at hi
      · exact hwb_not_p ⟨2, by omega⟩ (Subtype.ext hi)
      · exact ht2_ne_wb _ (Subtype.ext hi)
    · intro i x
      rw [ht_lt i.castSucc (by dsimp; omega)]
      by_cases hxv : x = v₀
      · subst x; rw [skew_symm_fm hSkew, hB_v0_t2]
        simp only [neg_zero, ne_eq, not_true_eq_false, false_iff, not_or]
        refine ⟨?_, fun ⟨h, heq⟩ ↦ ?_⟩
        · dsimp [t]; split_ifs
          · exact (hp_ne _).symm
          · exact (t2V _).2.symm
        · rw [ht_lt ⟨i.val - 1, by omega⟩ (by dsimp; omega)] at heq
          exact (t2V _).2 heq.symm
      · dsimp only [Fin.val_castSucc]
        rw [← hT_adj (t2V ⟨k - i.val, by omega⟩) ⟨x, hxv⟩, ht2_adj ⟨k - i.val, by omega⟩ ⟨x, hxv⟩]
        by_cases hik : i.val = k
        · have h0 : ¬ 0 < k - i.val := by omega
          simp only [h0, ↓reduceDIte]
          have hsucc : t i.succ = p ⟨2, by omega⟩ := by
            have : i.succ = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [this, ht_end]
          rw [hsucc, show pV ⟨m, by omega⟩ = pV ⟨2, by omega⟩ from Subtype.ext hpm]
          constructor
          · rintro (h | ⟨hi', h⟩)
            · exact Or.inl (congrArg Subtype.val h)
            · right; refine ⟨by omega, ?_⟩
              rw [ht_lt ⟨i.val - 1, by omega⟩ (by dsimp; omega)]
              have hidx : (⟨k - i.val + 1, hi'⟩ : Fin s₂) = ⟨k - (i.val - 1), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at h; exact congrArg Subtype.val h
          · rintro (h | ⟨hi', h⟩)
            · exact Or.inl (Subtype.ext h)
            · right; refine ⟨by omega, ?_⟩
              rw [ht_lt ⟨i.val - 1, by omega⟩ (by dsimp; omega)] at h
              have hidx : (⟨k - i.val + 1, by omega⟩ : Fin s₂) = ⟨k - (i.val - 1), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx]; exact Subtype.ext h
        · have hpos : 0 < k - i.val := by omega
          simp only [hpos, ↓reduceDIte]
          have hsucc : t i.succ = (t2V ⟨k - i.val - 1, by omega⟩).val := by
            rw [ht_lt i.succ (by dsimp; omega)]
            exact congrArg (fun r ↦ (t2V r).val) (Fin.ext (by dsimp; omega))
          rw [hsucc]
          constructor
          · rintro (h | ⟨hi', h⟩)
            · exact Or.inl (congrArg Subtype.val h)
            · right; refine ⟨by omega, ?_⟩
              rw [ht_lt ⟨i.val - 1, by omega⟩ (by dsimp; omega)]
              have hidx : (⟨k - i.val + 1, hi'⟩ : Fin s₂) = ⟨k - (i.val - 1), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at h; exact congrArg Subtype.val h
          · rintro (h | ⟨hi', h⟩)
            · exact Or.inl (Subtype.ext h)
            · right; refine ⟨by omega, ?_⟩
              rw [ht_lt ⟨i.val - 1, by omega⟩ (by dsimp; omega)] at h
              have hidx : (⟨k - i.val + 1, by omega⟩ : Fin s₂) = ⟨k - (i.val - 1), by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx]; exact Subtype.ext h
  · -- m = 3: forbidden C5 with adjacent leaves at p0 and p1
    exfalso
    have hpm : p ⟨m, by omega⟩ = p ⟨3, by omega⟩ := congrArg p (Fin.ext hm3)
    let f : Fin 7 → K := ![p ⟨0, by omega⟩, p ⟨1, by omega⟩, p ⟨2, by omega⟩,
      p ⟨3, by omega⟩, v₀, l₀V.val, wb.val]
    have hf_inj : Function.Injective f := fin7_inj_of_ne_fm
      (hpne _ _ (by dsimp; omega)) (hpne _ _ (by dsimp; omega)) (hpne _ _ (by dsimp; omega))
      (hp_ne _) (fun h ↦ hl0_not_p ⟨0, by omega⟩ (Subtype.ext h))
      (fun h ↦ hwb_not_p ⟨0, by omega⟩ (Subtype.ext h))
      (hpne _ _ (by dsimp; omega)) (hpne _ _ (by dsimp; omega)) (hp_ne _)
      (fun h ↦ hl0_not_p ⟨1, by omega⟩ (Subtype.ext h))
      (fun h ↦ hwb_not_p ⟨1, by omega⟩ (Subtype.ext h))
      (hpne _ _ (by dsimp; omega)) (hp_ne _)
      (fun h ↦ hl0_not_p ⟨2, by omega⟩ (Subtype.ext h))
      (fun h ↦ hwb_not_p ⟨2, by omega⟩ (Subtype.ext h))
      (hp_ne _) (fun h ↦ hl0_not_p ⟨3, by omega⟩ (Subtype.ext h))
      (fun h ↦ hwb_not_p ⟨3, by omega⟩ (Subtype.ext h))
      l₀V.2.symm wb.2.symm (fun h ↦ hl0_ne_wb (Subtype.ext h))
    let emb : Fin 7 ↪ K := ⟨f, hf_inj⟩
    have hM_sk : (B.submatrix emb emb)ᵀ = -(B.submatrix emb emb) := by
      ext a b; exact skew_symm_fm hSkew (emb b) (emb a)
    have hM_1b := isMutationOneBounded_submatrix_emb emb h1b
    refine not_isMutationOneBounded_C5_adj_leaves hM_sk ?_ ?_ hM_1b
    · exact ⟨hB_step ⟨0, by omega⟩, hB_step ⟨1, by omega⟩, hB_step ⟨2, by omega⟩,
        by change B (p ⟨3, by omega⟩) v₀ = 1; rw [← hpm]; exact hB_pm_v0, hB_v0_p0⟩
    · intro a b
      change B (f a) (f b) ≠ 0 ↔ _
      fin_cases a
      · change B (p ⟨0, by omega⟩) (f b) ≠ 0 ↔ _
        rw [hp0_adj_K]; change f b = f 1 ∨ f b = f 4 ∨ f b = f 5 ↔ _
        simp only [hf_inj.eq_iff]; fin_cases b <;> decide
      · change B (p ⟨1, by omega⟩) (f b) ≠ 0 ↔ _
        rw [hp1_adj_K]; change f b = f 0 ∨ f b = f 2 ∨ f b = f 6 ↔ _
        simp only [hf_inj.eq_iff]; fin_cases b <;> decide
      · change B (p ⟨2, by omega⟩) (f b) ≠ 0 ↔ _
        rw [hpi_adj_K ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
        change f b = f 1 ∨ f b = f 3 ↔ _
        simp only [hf_inj.eq_iff]; fin_cases b <;> decide
      · fin_cases b
        · rw [skew_symm_fm hSkew, neg_ne_zero]; change B (p ⟨0, by omega⟩) (f 3) ≠ 0 ↔ _
          rw [hp0_adj_K]; change f 3 = f 1 ∨ f 3 = f 4 ∨ f 3 = f 5 ↔ _
          simp only [hf_inj.eq_iff]; decide
        · rw [skew_symm_fm hSkew, neg_ne_zero]; change B (p ⟨1, by omega⟩) (f 3) ≠ 0 ↔ _
          rw [hp1_adj_K]; change f 3 = f 0 ∨ f 3 = f 2 ∨ f 3 = f 6 ↔ _
          simp only [hf_inj.eq_iff]; decide
        · rw [skew_symm_fm hSkew, neg_ne_zero]; change B (p ⟨2, by omega⟩) (f 3) ≠ 0 ↔ _
          rw [hpi_adj_K ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
          change f 3 = f 1 ∨ f 3 = f 3 ↔ _
          simp only [hf_inj.eq_iff]; decide
        · simp only [skew_diag_fm hSkew, ne_eq, not_true_eq_false]; decide
        · rw [skew_symm_fm hSkew, neg_ne_zero]; change B v₀ (f 3) ≠ 0 ↔ _
          rw [hv0_adj, hpm]; change f 3 = f 0 ∨ f 3 = f 3 ↔ _
          simp only [hf_inj.eq_iff]; decide
        · rw [skew_symm_fm hSkew, neg_ne_zero]; change B l₀V.val (f 3) ≠ 0 ↔ _
          rw [hl0_adj_K]; change f 3 = f 0 ↔ _
          simp only [hf_inj.eq_iff]; decide
        · rw [skew_symm_fm hSkew, neg_ne_zero]; change B wb.val (f 3) ≠ 0 ↔ _
          rw [hwb_adj_K]; change f 3 = f 1 ↔ _
          simp only [hf_inj.eq_iff]; decide
      · change B v₀ (f b) ≠ 0 ↔ _
        rw [hv0_adj, hpm]; change f b = f 0 ∨ f b = f 3 ↔ _
        simp only [hf_inj.eq_iff]; fin_cases b <;> decide
      · change B l₀V.val (f b) ≠ 0 ↔ _
        rw [hl0_adj_K]; change f b = f 0 ↔ _
        simp only [hf_inj.eq_iff]; fin_cases b <;> decide
      · change B wb.val (f b) ≠ 0 ↔ _
        rw [hwb_adj_K]; change f b = f 1 ↔ _
        simp only [hf_inj.eq_iff]; fin_cases b <;> decide
  · -- m = 4: forbidden C6 with adjacent leaves at p0 and p1
    exfalso
    have hpm : p ⟨m, by omega⟩ = p ⟨4, by omega⟩ := congrArg p (Fin.ext hm4)
    let f : Fin 8 → K := ![p ⟨0, by omega⟩, p ⟨1, by omega⟩, p ⟨2, by omega⟩,
      p ⟨3, by omega⟩, p ⟨4, by omega⟩, v₀, l₀V.val, wb.val]
    have hf_inj : Function.Injective f := fin8_inj_of_ne
      (hpne _ _ (by dsimp; omega)) (hpne _ _ (by dsimp; omega)) (hpne _ _ (by dsimp; omega))
      (hpne _ _ (by dsimp; omega)) (hp_ne _)
      (fun h ↦ hl0_not_p ⟨0, by omega⟩ (Subtype.ext h))
      (fun h ↦ hwb_not_p ⟨0, by omega⟩ (Subtype.ext h))
      (hpne _ _ (by dsimp; omega)) (hpne _ _ (by dsimp; omega)) (hpne _ _ (by dsimp; omega))
      (hp_ne _) (fun h ↦ hl0_not_p ⟨1, by omega⟩ (Subtype.ext h))
      (fun h ↦ hwb_not_p ⟨1, by omega⟩ (Subtype.ext h))
      (hpne _ _ (by dsimp; omega)) (hpne _ _ (by dsimp; omega)) (hp_ne _)
      (fun h ↦ hl0_not_p ⟨2, by omega⟩ (Subtype.ext h))
      (fun h ↦ hwb_not_p ⟨2, by omega⟩ (Subtype.ext h))
      (hpne _ _ (by dsimp; omega)) (hp_ne _)
      (fun h ↦ hl0_not_p ⟨3, by omega⟩ (Subtype.ext h))
      (fun h ↦ hwb_not_p ⟨3, by omega⟩ (Subtype.ext h))
      (hp_ne _) (fun h ↦ hl0_not_p ⟨4, by omega⟩ (Subtype.ext h))
      (fun h ↦ hwb_not_p ⟨4, by omega⟩ (Subtype.ext h))
      l₀V.2.symm wb.2.symm (fun h ↦ hl0_ne_wb (Subtype.ext h))
    let emb : Fin 8 ↪ K := ⟨f, hf_inj⟩
    have hM_sk : (B.submatrix emb emb)ᵀ = -(B.submatrix emb emb) := by
      ext a b; exact skew_symm_fm hSkew (emb b) (emb a)
    have hM_1b := isMutationOneBounded_submatrix_emb emb h1b
    refine not_isMutationOneBounded_C6_adj_leaves hM_sk ?_ ?_ hM_1b
    · exact ⟨hB_step ⟨0, by omega⟩, hB_step ⟨1, by omega⟩, hB_step ⟨2, by omega⟩,
        hB_step ⟨3, by omega⟩,
        by change B (p ⟨4, by omega⟩) v₀ = 1; rw [← hpm]; exact hB_pm_v0, hB_v0_p0⟩
    · intro a b
      change B (f a) (f b) ≠ 0 ↔ _
      fin_cases a
      · change B (p ⟨0, by omega⟩) (f b) ≠ 0 ↔ _
        rw [hp0_adj_K]; change f b = f 1 ∨ f b = f 5 ∨ f b = f 6 ↔ _
        simp only [hf_inj.eq_iff]; fin_cases b <;> decide
      · change B (p ⟨1, by omega⟩) (f b) ≠ 0 ↔ _
        rw [hp1_adj_K]; change f b = f 0 ∨ f b = f 2 ∨ f b = f 7 ↔ _
        simp only [hf_inj.eq_iff]; fin_cases b <;> decide
      · change B (p ⟨2, by omega⟩) (f b) ≠ 0 ↔ _
        rw [hpi_adj_K ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
        change f b = f 1 ∨ f b = f 3 ↔ _
        simp only [hf_inj.eq_iff]; fin_cases b <;> decide
      · change B (p ⟨3, by omega⟩) (f b) ≠ 0 ↔ _
        rw [hpi_adj_K ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
        change f b = f 2 ∨ f b = f 4 ↔ _
        simp only [hf_inj.eq_iff]; fin_cases b <;> decide
      · fin_cases b
        · rw [skew_symm_fm hSkew, neg_ne_zero]; change B (p ⟨0, by omega⟩) (f 4) ≠ 0 ↔ _
          rw [hp0_adj_K]; change f 4 = f 1 ∨ f 4 = f 5 ∨ f 4 = f 6 ↔ _
          simp only [hf_inj.eq_iff]; decide
        · rw [skew_symm_fm hSkew, neg_ne_zero]; change B (p ⟨1, by omega⟩) (f 4) ≠ 0 ↔ _
          rw [hp1_adj_K]; change f 4 = f 0 ∨ f 4 = f 2 ∨ f 4 = f 7 ↔ _
          simp only [hf_inj.eq_iff]; decide
        · rw [skew_symm_fm hSkew, neg_ne_zero]; change B (p ⟨2, by omega⟩) (f 4) ≠ 0 ↔ _
          rw [hpi_adj_K ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
          change f 4 = f 1 ∨ f 4 = f 3 ↔ _
          simp only [hf_inj.eq_iff]; decide
        · rw [skew_symm_fm hSkew, neg_ne_zero]; change B (p ⟨3, by omega⟩) (f 4) ≠ 0 ↔ _
          rw [hpi_adj_K ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
          change f 4 = f 2 ∨ f 4 = f 4 ↔ _
          simp only [hf_inj.eq_iff]; decide
        · simp only [skew_diag_fm hSkew, ne_eq, not_true_eq_false]; decide
        · rw [skew_symm_fm hSkew, neg_ne_zero]; change B v₀ (f 4) ≠ 0 ↔ _
          rw [hv0_adj, hpm]; change f 4 = f 0 ∨ f 4 = f 4 ↔ _
          simp only [hf_inj.eq_iff]; decide
        · rw [skew_symm_fm hSkew, neg_ne_zero]; change B l₀V.val (f 4) ≠ 0 ↔ _
          rw [hl0_adj_K]; change f 4 = f 0 ↔ _
          simp only [hf_inj.eq_iff]; decide
        · rw [skew_symm_fm hSkew, neg_ne_zero]; change B wb.val (f 4) ≠ 0 ↔ _
          rw [hwb_adj_K]; change f 4 = f 1 ↔ _
          simp only [hf_inj.eq_iff]; decide
      · change B v₀ (f b) ≠ 0 ↔ _
        rw [hv0_adj, hpm]; change f b = f 0 ∨ f b = f 4 ↔ _
        simp only [hf_inj.eq_iff]; fin_cases b <;> decide
      · change B l₀V.val (f b) ≠ 0 ↔ _
        rw [hl0_adj_K]; change f b = f 0 ↔ _
        simp only [hf_inj.eq_iff]; fin_cases b <;> decide
      · change B wb.val (f b) ≠ 0 ↔ _
        rw [hwb_adj_K]; change f b = f 1 ↔ _
        simp only [hf_inj.eq_iff]; fin_cases b <;> decide

private lemma exists_tree_of_deg2_branch_pos {K : Type*} [Fintype K] [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    (hConn : (TauCeti.diagramGraph B).Connected)
    (v₀ : K)
    (hTree : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).IsTree)
    {m : ℕ} (hm : 2 ≤ m) (p : Fin (m + 1) → K) (hp_inj : Function.Injective p)
    (hp_ne : ∀ i : Fin (m + 1), p i ≠ v₀)
    (hB_v0_p0 : B v₀ (p ⟨0, by omega⟩) = 1)
    (hB_step : ∀ i : Fin m, B (p i.castSucc) (p i.succ) = 1)
    (hB_pm_v0 : B (p ⟨m, by omega⟩) v₀ = 1)
    (hv0_adj : ∀ z : K, B v₀ z ≠ 0 ↔ z = p ⟨0, by omega⟩ ∨ z = p ⟨m, by omega⟩)
    (hdeg_le : ∀ x : {x : K // x ≠ v₀},
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree x ≤ 3)
    (hdeg_uniq : ∀ x y : {x : K // x ≠ v₀},
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree x = 3 →
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree y = 3 → x = y)
    (harms : ∀ b u₁ u₂ u₃ : {x : K // x ≠ v₀},
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).Adj b u₁ →
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).Adj b u₂ →
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).Adj b u₃ →
      u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
      let T := (TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}
      let a₁ := armCard T b u₁
      let a₂ := armCard T b u₂
      let a₃ := armCard T b u₃
      ((a₁ = 1 ∧ a₂ = 1) ∨ (a₁ = 1 ∧ a₃ = 1) ∨ (a₂ = 1 ∧ a₃ = 1)) ∨
      (a₁ + a₂ + a₃ ≤ 7 ∧
        ((a₁ = 1 ∧ (a₂ = 2 ∨ a₃ = 2)) ∨
         (a₂ = 1 ∧ (a₁ = 2 ∨ a₃ = 2)) ∨
         (a₃ = 1 ∧ (a₁ = 2 ∨ a₂ = 2)))))
    (j : Fin (m + 1)) (hj0 : 0 < j.val) (hjm : j.val < m)
    (hb_deg : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree ⟨p j, hp_ne j⟩ = 3) :
    ∃ w : List K, (TauCeti.diagramGraph (matMutWord B w)).IsTree := by
  let V := ↥({x : K | x ≠ v₀} : Set K)
  let T : SimpleGraph V := (TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}
  let pV : Fin (m + 1) → V := fun i ↦ ⟨p i, hp_ne i⟩
  obtain ⟨hpV_inj, hT_adj, hpV_step⟩ :=
    inducedTree_path_setup hSkew v₀ p hp_inj hp_ne (fun i ↦ by rw [hB_step i]; decide)
  have hdegT : ∀ x : V, T.degree x =
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree x := fun _ ↦ rfl
  -- Helper for reversing (B, p) -> (-B, p_rev)
  let p_rev : Fin (m + 1) → K := fun i ↦ p ⟨m - i.val, by omega⟩
  have hp_rev_inj : Function.Injective p_rev := fun a b h ↦ by
    have := congrArg Fin.val (hp_inj h); dsimp at this; exact Fin.ext (by omega)
  have hp_rev_ne : ∀ i : Fin (m + 1), p_rev i ≠ v₀ := fun i ↦ hp_ne _
  have hSkN : (-B)ᵀ = -(-B) := by rw [Matrix.transpose_neg, hSkew]
  have h1bN := isMutationOneBounded_neg h1b
  have hG_neg : TauCeti.diagramGraph (-B) = TauCeti.diagramGraph B := diagramGraph_neg B
  have hConnN : (TauCeti.diagramGraph (-B)).Connected := by rwa [hG_neg]
  have hTreeN : ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).IsTree := by
    rwa [hG_neg]
  have hBn_v0_0 : (-B) v₀ (p_rev ⟨0, by omega⟩) = 1 := by
    simp only [Matrix.neg_apply, p_rev, Nat.sub_zero]
    rw [skew_symm_fm hSkew, neg_neg]; exact hB_pm_v0
  have hBn_step : ∀ i : Fin m, (-B) (p_rev i.castSucc) (p_rev i.succ) = 1 := fun i ↦ by
    simp only [Matrix.neg_apply, p_rev]
    rw [skew_symm_fm hSkew, neg_neg]
    have h1 : (⟨m - i.succ.val, by omega⟩ : Fin (m + 1)) =
        (⟨m - 1 - i.val, by omega⟩ : Fin m).castSucc := Fin.ext (by dsimp; omega)
    have h2 : (⟨m - i.castSucc.val, by omega⟩ : Fin (m + 1)) =
        (⟨m - 1 - i.val, by omega⟩ : Fin m).succ := Fin.ext (by dsimp; omega)
    rw [h1, h2]; exact hB_step ⟨m - 1 - i.val, by omega⟩
  have hBn_m_v0 : (-B) (p_rev ⟨m, by omega⟩) v₀ = 1 := by
    simp only [Matrix.neg_apply, p_rev, Nat.sub_self]
    rw [skew_symm_fm hSkew, neg_neg]; exact hB_v0_p0
  have hv0_adjN : ∀ z : K, (-B) v₀ z ≠ 0 ↔
      z = p_rev ⟨0, by omega⟩ ∨ z = p_rev ⟨m, by omega⟩ := fun z ↦ by
    simp only [Matrix.neg_apply, neg_ne_zero, hv0_adj, p_rev, Nat.sub_zero, Nat.sub_self]
    exact or_comm
  have hdeg_eqN : ∀ x : V, ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).degree x =
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree x :=
    fun x ↦ degree_congr_fm (congrArg (·.induce _) hG_neg) x
  have hdeg_leN : ∀ x : V, ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).degree x ≤ 3 :=
    fun x ↦ hdeg_eqN x ▸ hdeg_le x
  have hdeg_uniqN : ∀ x y : V,
      ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).degree x = 3 →
      ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).degree y = 3 → x = y :=
    fun x y hx hy ↦ hdeg_uniq x y (hdeg_eqN x ▸ hx) (hdeg_eqN y ▸ hy)
  have harmsN : ∀ b u₁ u₂ u₃ : V,
      ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).Adj b u₁ →
      ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).Adj b u₂ →
      ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).Adj b u₃ →
      u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
      let T' := (TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}
      let a₁ := armCard T' b u₁
      let a₂ := armCard T' b u₂
      let a₃ := armCard T' b u₃
      ((a₁ = 1 ∧ a₂ = 1) ∨ (a₁ = 1 ∧ a₃ = 1) ∨ (a₂ = 1 ∧ a₃ = 1)) ∨
      (a₁ + a₂ + a₃ ≤ 7 ∧
        ((a₁ = 1 ∧ (a₂ = 2 ∨ a₃ = 2)) ∨
         (a₂ = 1 ∧ (a₁ = 2 ∨ a₃ = 2)) ∨
         (a₃ = 1 ∧ (a₁ = 2 ∨ a₂ = 2)))) := by
    rw [hG_neg]; exact harms
  let j_rev : Fin (m + 1) := ⟨m - j.val, by omega⟩
  have hprev_j : p_rev j_rev = p j := congrArg p (Fin.ext (by dsimp [j_rev]; omega))
  have hb_degN : ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).degree
      ⟨p_rev j_rev, hp_rev_ne j_rev⟩ = 3 := by
    have hsub : (⟨p_rev j_rev, hp_rev_ne j_rev⟩ : V) = ⟨p j, hp_ne j⟩ := Subtype.ext hprev_j
    rw [hsub, hdeg_eqN]; exact hb_deg
  by_cases hp0 : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree
      ⟨p ⟨0, by omega⟩, hp_ne _⟩ = 1
  · exact exists_tree_of_deg2_branch_pos_left_zero hSkew h1b hConn v₀ hTree hm p hp_inj hp_ne
      hB_v0_p0 hB_step hB_pm_v0 hv0_adj hdeg_le hdeg_uniq harms j hj0 hjm hb_deg hp0
  · by_cases hpm : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree
        ⟨p ⟨m, by omega⟩, hp_ne _⟩ = 1
    · have hp0N : ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).degree
          ⟨p_rev ⟨0, by omega⟩, hp_rev_ne _⟩ = 1 := by
        have hsub : (⟨p_rev ⟨0, by omega⟩, hp_rev_ne _⟩ : V) = ⟨p ⟨m, by omega⟩, hp_ne _⟩ :=
          Subtype.ext (by simp [p_rev])
        rw [hsub, hdeg_eqN]; exact hpm
      obtain ⟨w, hw⟩ := exists_tree_of_deg2_branch_pos_left_zero hSkN h1bN hConnN v₀ hTreeN
        hm p_rev hp_rev_inj hp_rev_ne hBn_v0_0 hBn_step hBn_m_v0 hv0_adjN hdeg_leN hdeg_uniqN
        harmsN j_rev (by dsimp [j_rev]; omega) (by dsimp [j_rev]; omega) hb_degN hp0N
      rw [matMutWord_neg, diagramGraph_neg] at hw
      exact ⟨w, hw⟩
    · -- Both endpoints have degree >= 2 in T, so a1 >= 2 and a2 >= 2
      have hbu1 : T.Adj (pV j) (pV ⟨j.val - 1, by omega⟩) := by
        have h := (hpV_step ⟨j.val - 1, by omega⟩).symm
        rwa [show (⟨j.val - 1, by omega⟩ : Fin m).succ = j from Fin.ext (by dsimp; omega)] at h
      have hbu2 : T.Adj (pV j) (pV ⟨j.val + 1, by omega⟩) := hpV_step ⟨j.val, hjm⟩
      have hu12 : pV ⟨j.val - 1, by omega⟩ ≠ pV ⟨j.val + 1, by omega⟩ :=
        hpV_inj.ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
      obtain ⟨wb, hwb_adj, hwb_ne1, hwb_ne2, _⟩ :=
        deg_eq_three_exists_third (by rw [hdegT]; exact hb_deg) hbu1 hbu2 hu12
      have hstep_end : T.Adj (pV ⟨m - 1, by omega⟩) (pV ⟨m, by omega⟩) := by
        have h := hpV_step ⟨m - 1, by omega⟩
        rwa [show (⟨m - 1, by omega⟩ : Fin m).succ = ⟨m, by omega⟩ from
          Fin.ext (by dsimp; omega)] at h
      have ha1_ge2 : 2 ≤ armCard T (pV j) (pV ⟨j.val - 1, by omega⟩) := by
        have hdeg_ge2 : 2 ≤ T.degree (pV ⟨0, by omega⟩) := by
          have hpos : 1 ≤ T.degree (pV ⟨0, by omega⟩) := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.one_le_card.mpr ⟨pV ⟨1, by omega⟩,
              (T.mem_neighborFinset _ _).mpr (hpV_step ⟨0, by omega⟩)⟩
          have hne1 : T.degree (pV ⟨0, by omega⟩) ≠ 1 := by rwa [hdegT]
          omega
        have hgt : 1 < (T.neighborFinset (pV ⟨0, by omega⟩)).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
        have ⟨z, hz, hz1⟩ : ∃ z ∈ T.neighborFinset (pV ⟨0, by omega⟩), z ≠ pV ⟨1, by omega⟩ := by
          by_cases hu1 : u = pV ⟨1, by omega⟩
          · exact ⟨v, hv, fun h ↦ huv (hu1.trans h.symm)⟩
          · exact ⟨u, hu, hu1⟩
        have hz_adj : T.Adj (pV ⟨0, by omega⟩) z := (T.mem_neighborFinset _ _).mp hz
        have hz_br : z ∈ treeBranch T (pV ⟨1, by omega⟩) (pV ⟨0, by omega⟩) :=
          mem_treeBranch_of_adj (mem_treeBranch_self (hpV_step ⟨0, by omega⟩).symm) hz_adj hz1
        have hz_a1 : z ∈ treeBranch T (pV j) (pV ⟨j.val - 1, by omega⟩) := by
          have h := path_treeBranch_sub_left hTree pV hpV_inj hpV_step j.val (by omega) hj0 z hz_br
          rwa [show (⟨j.val, by omega⟩ : Fin (m + 1)) = j from Fin.ext rfl] at h
        classical
        rw [armCard_congr_fm (inst₂ := inferInstance) rfl, armCard_eq_card_filter]
        exact card_filter_ge_two
          (path_mem_treeBranch_left pV hpV_inj hpV_step j hj0 ⟨0, by omega⟩ (by dsimp; omega))
          hz_a1 hz_adj.ne
      have ha2_ge2 : 2 ≤ armCard T (pV j) (pV ⟨j.val + 1, by omega⟩) := by
        have hdeg_ge2 : 2 ≤ T.degree (pV ⟨m, by omega⟩) := by
          have hpos : 1 ≤ T.degree (pV ⟨m, by omega⟩) := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.one_le_card.mpr ⟨pV ⟨m - 1, by omega⟩,
              (T.mem_neighborFinset _ _).mpr hstep_end.symm⟩
          have hne1 : T.degree (pV ⟨m, by omega⟩) ≠ 1 := by rwa [hdegT]
          omega
        have hgt : 1 < (T.neighborFinset (pV ⟨m, by omega⟩)).card := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
        have ⟨z, hz, hzm1⟩ : ∃ z ∈ T.neighborFinset (pV ⟨m, by omega⟩),
            z ≠ pV ⟨m - 1, by omega⟩ := by
          by_cases hu1 : u = pV ⟨m - 1, by omega⟩
          · exact ⟨v, hv, fun h ↦ huv (hu1.trans h.symm)⟩
          · exact ⟨u, hu, hu1⟩
        have hz_adj : T.Adj (pV ⟨m, by omega⟩) z := (T.mem_neighborFinset _ _).mp hz
        have hz_br : z ∈ treeBranch T (pV ⟨m - 1, by omega⟩) (pV ⟨m, by omega⟩) :=
          mem_treeBranch_of_adj (mem_treeBranch_self hstep_end) hz_adj hzm1
        have hz_a2 : z ∈ treeBranch T (pV j) (pV ⟨j.val + 1, by omega⟩) := by
          have h := path_treeBranch_sub_right hTree pV hpV_inj hpV_step j.val hjm z hz_br
          rwa [show (⟨j.val, by omega⟩ : Fin (m + 1)) = j from Fin.ext rfl] at h
        classical
        rw [armCard_congr_fm (inst₂ := inferInstance) rfl, armCard_eq_card_filter]
        exact card_filter_ge_two
          (path_mem_treeBranch_right pV hpV_inj hpV_step j hjm ⟨m, by omega⟩ (by dsimp; omega))
          hz_a2 hz_adj.ne
      have har := harms (pV j) (pV ⟨j.val - 1, by omega⟩) (pV ⟨j.val + 1, by omega⟩) wb
        hbu1 hbu2 hwb_adj hu12 hwb_ne1.symm hwb_ne2.symm
      have h_arith : ∀ a₁ a₂ a₃ : ℕ, 2 ≤ a₁ → 2 ≤ a₂ →
          (((a₁ = 1 ∧ a₂ = 1) ∨ (a₁ = 1 ∧ a₃ = 1) ∨ (a₂ = 1 ∧ a₃ = 1)) ∨
           (a₁ + a₂ + a₃ ≤ 7 ∧
             ((a₁ = 1 ∧ (a₂ = 2 ∨ a₃ = 2)) ∨
              (a₂ = 1 ∧ (a₁ = 2 ∨ a₃ = 2)) ∨
              (a₃ = 1 ∧ (a₁ = 2 ∨ a₂ = 2))))) →
          a₁ = 2 ∨ a₂ = 2 := by
        intro a₁ a₂ a₃ _ _ _; omega
      have h12 : armCard T (pV j) (pV ⟨j.val - 1, by omega⟩) = 2 ∨
          armCard T (pV j) (pV ⟨j.val + 1, by omega⟩) = 2 :=
        h_arith _ _ _ ha1_ge2 ha2_ge2 har
      rcases h12 with ha1_2 | ha2_2
      · exact exists_tree_of_deg2_branch_pos_a1_two hSkew h1b hConn v₀ hTree hm p hp_inj hp_ne
          hB_v0_p0 hB_step hB_pm_v0 hv0_adj hdeg_le hdeg_uniq harms j hj0 hjm hb_deg hp0 hpm ha1_2
      · have hp0N : ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).degree
            ⟨p_rev ⟨0, by omega⟩, hp_rev_ne _⟩ ≠ 1 := by
          have hsub : (⟨p_rev ⟨0, by omega⟩, hp_rev_ne _⟩ : V) = ⟨p ⟨m, by omega⟩, hp_ne _⟩ :=
            Subtype.ext (by simp [p_rev])
          rw [hsub, hdeg_eqN]; exact hpm
        have hpmN : ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).degree
            ⟨p_rev ⟨m, by omega⟩, hp_rev_ne _⟩ ≠ 1 := by
          have hsub : (⟨p_rev ⟨m, by omega⟩, hp_rev_ne _⟩ : V) = ⟨p ⟨0, by omega⟩, hp_ne _⟩ :=
            Subtype.ext (by simp [p_rev])
          rw [hsub, hdeg_eqN]; exact hp0
        have ha1N : armCard ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀})
            ⟨p_rev j_rev, hp_rev_ne j_rev⟩
            ⟨p_rev ⟨j_rev.val - 1, by omega⟩, hp_rev_ne _⟩ = 2 := by
          rw [armCard_congr_fm (inst₂ := inferInstance)
            (congrArg (fun G ↦ G.induce {x : K | x ≠ v₀}) hG_neg)]
          have h1 : (⟨p_rev j_rev, hp_rev_ne j_rev⟩ : V) = pV j := Subtype.ext hprev_j
          have h2 : (⟨p_rev ⟨j_rev.val - 1, by omega⟩, hp_rev_ne _⟩ : V) =
              pV ⟨j.val + 1, by omega⟩ :=
            Subtype.ext (congrArg p (Fin.ext (by dsimp [j_rev]; omega)))
          rw [h1, h2]; exact ha2_2
        obtain ⟨w, hw⟩ := exists_tree_of_deg2_branch_pos_a1_two hSkN h1bN hConnN v₀ hTreeN
          hm p_rev hp_rev_inj hp_rev_ne hBn_v0_0 hBn_step hBn_m_v0 hv0_adjN hdeg_leN hdeg_uniqN
          harmsN j_rev (by dsimp [j_rev]; omega) (by dsimp [j_rev]; omega) hb_degN hp0N hpmN ha1N
        rw [matMutWord_neg, diagramGraph_neg] at hw
        exact ⟨w, hw⟩

/-- Tree reduction for degree-2 tree extensions whose unique branch vertex lies in the interior
of the cycle formed with `v₀`. -/
theorem exists_tree_of_deg2_branch {K : Type*} [Fintype K] [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    (hConn : (TauCeti.diagramGraph B).Connected)
    (v₀ : K)
    (hTree : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).IsTree)
    {m : ℕ} (hm : 2 ≤ m) (p : Fin (m + 1) → K) (hp_inj : Function.Injective p)
    (hp_ne : ∀ i : Fin (m + 1), p i ≠ v₀)
    (hp_step : ∀ i : Fin m, B (p i.castSucc) (p i.succ) ≠ 0)
    (hv0_adj : ∀ z : K, B v₀ z ≠ 0 ↔ z = p ⟨0, by omega⟩ ∨ z = p ⟨m, by omega⟩)
    (hdeg_le : ∀ x : {x : K // x ≠ v₀},
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree x ≤ 3)
    (hdeg_uniq : ∀ x y : {x : K // x ≠ v₀},
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree x = 3 →
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree y = 3 → x = y)
    (harms : ∀ b u₁ u₂ u₃ : {x : K // x ≠ v₀},
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).Adj b u₁ →
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).Adj b u₂ →
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).Adj b u₃ →
      u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
      let T := (TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}
      let a₁ := armCard T b u₁
      let a₂ := armCard T b u₂
      let a₃ := armCard T b u₃
      ((a₁ = 1 ∧ a₂ = 1) ∨ (a₁ = 1 ∧ a₃ = 1) ∨ (a₂ = 1 ∧ a₃ = 1)) ∨
      (a₁ + a₂ + a₃ ≤ 7 ∧
        ((a₁ = 1 ∧ (a₂ = 2 ∨ a₃ = 2)) ∨
         (a₂ = 1 ∧ (a₁ = 2 ∨ a₃ = 2)) ∨
         (a₃ = 1 ∧ (a₁ = 2 ∨ a₂ = 2)))))
    (j : Fin (m + 1)) (hj0 : 0 < j.val) (hjm : j.val < m)
    (hb_deg : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree ⟨p j, hp_ne j⟩ = 3) :
    ∃ w : List K, (TauCeti.diagramGraph (matMutWord B w)).IsTree := by
  classical
  let V := {x : K // x ≠ v₀}
  let T : SimpleGraph V := (TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}
  let pV : Fin (m + 1) → V := fun i ↦ ⟨p i, hp_ne i⟩
  obtain ⟨hpV_inj, hT_adj, hpV_step⟩ :=
    inducedTree_path_setup hSkew v₀ p hp_inj hp_ne hp_step
  have hB_symm : ∀ x y : K, B x y ≠ 0 ↔ B y x ≠ 0 := fun x y ↦ by
    rw [skew_symm_fm hSkew x y]; simp
  let L := m + 2
  let cyc : Fin L → K := fun r ↦ if r.val = 0 then v₀ else p ⟨r.val - 1, by omega⟩
  have hcyc_inj : Function.Injective cyc := by
    intro a b hab; dsimp [cyc] at hab; split_ifs at hab with ha hb
    · exact Fin.ext (by omega)
    · exact absurd hab.symm (hp_ne _)
    · exact absurd hab (hp_ne _)
    · have := congrArg Fin.val (hp_inj hab); dsimp at this; exact Fin.ext (by omega)
  have hcyc_val0 : ∀ r : Fin L, r.val = 0 → cyc r = v₀ := fun r hr ↦ by
    simp only [cyc, hr, ↓reduceIte]
  have hcyc_valp : ∀ (r : Fin L) (hr : r.val ≠ 0), cyc r = p ⟨r.val - 1, by omega⟩ := fun r hr ↦ by
    dsimp [cyc]; exact ite_eq_right (fun h ↦ absurd h hr)
  have hchord : ∀ a b : Fin L,
      B (cyc a) (cyc b) ≠ 0 ↔ (a.val + 1) % L = b.val ∨ (b.val + 1) % L = a.val := by
    have hdir : ∀ a b : Fin L, a.val < b.val →
        (B (cyc a) (cyc b) ≠ 0 ↔ a.val + 1 = b.val ∨ (a.val = 0 ∧ b.val = L - 1)) := by
      intro a b hab
      by_cases ha0 : a.val = 0
      · rw [hcyc_val0 a ha0, hcyc_valp b (by omega), hv0_adj]
        constructor
        · rintro (h | h)
          · have := congrArg Fin.val (hp_inj h); dsimp at this; left; omega
          · have := congrArg Fin.val (hp_inj h); dsimp at this; right; dsimp [L]; omega
        · rintro (h | ⟨_, h⟩)
          · left; exact congrArg p (Fin.ext (by dsimp; omega))
          · right; exact congrArg p (Fin.ext (by dsimp [L] at h ⊢; omega))
      · rw [hcyc_valp a ha0, hcyc_valp b (by omega)]
        constructor
        · intro hne
          have hch := path_no_chord hTree pV hpV_inj hpV_step ((hT_adj _ _).mpr hne)
          dsimp at hch; left; omega
        · rintro (h | ⟨h, _⟩)
          · have hst := hp_step ⟨a.val - 1, by dsimp [L] at *; omega⟩
            have h1 : (⟨a.val - 1, by omega⟩ : Fin (m + 1)) =
                (⟨a.val - 1, by dsimp [L] at *; omega⟩ : Fin m).castSucc := Fin.ext rfl
            have h2 : (⟨b.val - 1, by omega⟩ : Fin (m + 1)) =
                (⟨a.val - 1, by dsimp [L] at *; omega⟩ : Fin m).succ := Fin.ext (by dsimp; omega)
            rw [h1, h2]; exact hst
          · omega
    intro a b
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · rw [hdir a b hlt]; have haL := a.isLt; have hbL := b.isLt
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · right; rw [show b.val + 1 = L by omega, Nat.mod_self]; omega
      · rintro (h | h)
        · left; have : (a.val + 1) % L = a.val + 1 := Nat.mod_eq_of_lt (by omega); omega
        · by_cases hb' : b.val + 1 = L
          · rw [hb', Nat.mod_self] at h; right; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
    · have hab : a = b := Fin.ext heq; subst hab
      simp only [skew_diag_fm hSkew, ne_eq, not_true_eq_false, false_iff, not_or]
      have haL := a.isLt
      have hne : (a.val + 1) % L ≠ a.val := by
        by_cases h' : a.val + 1 = L
        · rw [h', Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      exact ⟨hne, hne⟩
    · rw [hB_symm, hdir b a hgt]; have haL := a.isLt; have hbL := b.isLt
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
        · left; rw [show a.val + 1 = L by omega, Nat.mod_self]; omega
      · rintro (h | h)
        · by_cases ha' : a.val + 1 = L
          · rw [ha', Nat.mod_self] at h; right; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
        · left; have : (b.val + 1) % L = b.val + 1 := Nat.mod_eq_of_lt (by omega); omega
  have hcyc_eq := chordless_cycle_cyclic hSkew h1b (by dsimp [L]; omega : 3 ≤ L) cyc hcyc_inj hchord
  let σ : ℤ := B (cyc ⟨0, by omega⟩) (cyc ⟨1 % L, Nat.mod_lt _ (by omega)⟩)
  have hσ_ne : σ ≠ 0 := (hchord ⟨0, by omega⟩ ⟨1 % L, Nat.mod_lt _ (by omega)⟩).mpr (Or.inl rfl)
  have hσ_le : |σ| ≤ 1 := h1b [] _ _
  have hσ : σ = 1 ∨ σ = -1 := by have := abs_le.mp hσ_le; omega
  have hB_v0_p0_σ : B v₀ (p ⟨0, by omega⟩) = σ := by
    have h := hcyc_eq ⟨0, by omega⟩
    have hmod : (0 + 1) % L = 1 := Nat.mod_eq_of_lt (by dsimp [L]; omega)
    rw [hcyc_val0 _ rfl, hcyc_valp _ (by dsimp; rw [hmod]; omega),
      show (⟨(0 + 1) % L - 1, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ from
        Fin.ext (by dsimp; rw [hmod])] at h
    exact h
  have hB_step_σ : ∀ i : Fin m, B (p i.castSucc) (p i.succ) = σ := fun i ↦ by
    have h := hcyc_eq ⟨i.val + 1, by dsimp [L]; omega⟩
    have hmod : (i.val + 1 + 1) % L = i.val + 2 := Nat.mod_eq_of_lt (by dsimp [L]; omega)
    rw [hcyc_valp _ (by dsimp; omega), hcyc_valp _ (by dsimp; rw [hmod]; omega),
      show (⟨i.val + 1 - 1, by omega⟩ : Fin (m + 1)) = i.castSucc from Fin.ext (by simp),
      show (⟨(i.val + 1 + 1) % L - 1, by omega⟩ : Fin (m + 1)) = i.succ from
        Fin.ext (by dsimp; rw [hmod]; omega)] at h
    exact h
  have hB_pm_v0_σ : B (p ⟨m, by omega⟩) v₀ = σ := by
    have h := hcyc_eq ⟨m + 1, by dsimp [L]; omega⟩
    have hmod : (m + 1 + 1) % L = 0 := by rw [show m + 1 + 1 = L from rfl, Nat.mod_self]
    rw [hcyc_valp _ (by dsimp; omega), hcyc_val0 _ (by dsimp; exact hmod),
      show (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ from Fin.ext (by simp)] at h
    exact h
  rcases hσ with hσ1 | hσm1
  · exact exists_tree_of_deg2_branch_pos hSkew h1b hConn v₀ hTree hm p hp_inj hp_ne
      (hB_v0_p0_σ.trans hσ1) (fun i ↦ (hB_step_σ i).trans hσ1) (hB_pm_v0_σ.trans hσ1)
      hv0_adj hdeg_le hdeg_uniq harms j hj0 hjm hb_deg
  · have hSkN : (-B)ᵀ = -(-B) := by rw [Matrix.transpose_neg, hSkew]
    have h1bN := isMutationOneBounded_neg h1b
    have hG_neg : TauCeti.diagramGraph (-B) = TauCeti.diagramGraph B := diagramGraph_neg B
    have hConnN : (TauCeti.diagramGraph (-B)).Connected := by rwa [hG_neg]
    have hTreeN : ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).IsTree := by
      rwa [hG_neg]
    have hdeg_eqN : ∀ x : V, ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).degree x =
        ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree x :=
      fun x ↦ degree_congr_fm (congrArg (fun G ↦ G.induce {x : K | x ≠ v₀}) hG_neg) x
    have hdeg_leN : ∀ x : V, ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).degree x ≤ 3 :=
      fun x ↦ hdeg_eqN x ▸ hdeg_le x
    have hdeg_uniqN : ∀ x y : V,
        ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).degree x = 3 →
        ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).degree y = 3 → x = y :=
      fun x y hx hy ↦ hdeg_uniq x y (hdeg_eqN x ▸ hx) (hdeg_eqN y ▸ hy)
    have harmsN : ∀ b u₁ u₂ u₃ : V,
        ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).Adj b u₁ →
        ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).Adj b u₂ →
        ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).Adj b u₃ →
        u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
        let T' := (TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}
        let a₁ := armCard T' b u₁
        let a₂ := armCard T' b u₂
        let a₃ := armCard T' b u₃
        ((a₁ = 1 ∧ a₂ = 1) ∨ (a₁ = 1 ∧ a₃ = 1) ∨ (a₂ = 1 ∧ a₃ = 1)) ∨
        (a₁ + a₂ + a₃ ≤ 7 ∧
          ((a₁ = 1 ∧ (a₂ = 2 ∨ a₃ = 2)) ∨
           (a₂ = 1 ∧ (a₁ = 2 ∨ a₃ = 2)) ∨
           (a₃ = 1 ∧ (a₁ = 2 ∨ a₂ = 2)))) := by
      rw [hG_neg]; exact harms
    have hb_degN : ((TauCeti.diagramGraph (-B)).induce {x : K | x ≠ v₀}).degree
        ⟨p j, hp_ne j⟩ = 3 := by
      rw [hdeg_eqN]; exact hb_deg
    obtain ⟨w, hw⟩ := exists_tree_of_deg2_branch_pos hSkN h1bN hConnN v₀ hTreeN hm p hp_inj hp_ne
      (by simp only [Matrix.neg_apply, hB_v0_p0_σ, hσm1]; decide)
      (fun i ↦ by simp only [Matrix.neg_apply, hB_step_σ i, hσm1]; decide)
      (by simp only [Matrix.neg_apply, hB_pm_v0_σ, hσm1]; decide)
      (fun z ↦ by simp only [Matrix.neg_apply, neg_ne_zero, hv0_adj])
      hdeg_leN hdeg_uniqN harmsN j hj0 hjm hb_degN
    rw [matMutWord_neg, diagramGraph_neg] at hw
    exact ⟨w, hw⟩

end Deg2BranchFull


end PaperLib.ClusterAlgebra
