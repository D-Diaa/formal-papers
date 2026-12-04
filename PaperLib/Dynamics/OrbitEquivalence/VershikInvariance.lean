/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import PaperLib.Dynamics.OrbitEquivalence.VershikSystem
import all PaperLib.Dynamics.OrbitEquivalence.GeneralizedBratteli
import all PaperLib.Dynamics.OrbitEquivalence.VershikSystem
import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Measure Preservation for Vershik Transformations under Cylinder Tail Invariance

This file proves the fundamental measure-preservation theorem for ordered generalized Bratteli
diagrams (Bezuglyi, Dooley, and Kwiatkowski 2006; Bezuglyi, Jorgensen, and Sanadhya 2024):
if `μ` is a Borel measure on `PathSpace B.diagram` that is finite on level-`0` edge cylinders,
gives zero measure to the extremal path sets `B.maxPaths` and `B.minPaths`, and is cylinder
tail-invariant (`B.IsCylinderTailInvariant μ`), then every global Borel Vershik map `φ` on `B`
preserves `μ` (`MeasurePreserving φ μ μ`).

We also record a finite-diagram sharpness counterexample showing that the zero-mass condition on
extremal paths cannot be dropped when `Y_max` and `Y_min` carry positive measure.

## Main declarations

- `Dynamics.OrderedGeneralizedBratteli.measurePreserving_vershik_of_isCylinderTailInvariant`: every
  global Borel Vershik transformation preserves any Borel measure that is finite on level-`0`
  edge cylinders, gives zero measure to `maxPaths` and `minPaths`, and is cylinder tail-invariant.
- `Dynamics.OrderedGeneralizedBratteli.not_measurePreserving_vershik_of_pos_extremal`:
  sharpness counterexample showing that zero extremal mass cannot be dropped.
-/

public section

open Filter Set Topology MeasureTheory
open scoped ENNReal

namespace Dynamics

namespace OrderedGeneralizedBratteli

universe u v

section MeasurePreserving

variable (B : OrderedGeneralizedBratteli.{u, v})

private noncomputable def predPrefixAt {n : ℕ} (p : B.diagram.PrefixPath (n + 1)) :
    ∀ (m₀ : ℕ), m₀ < n + 1 → B.diagram.PrefixPath (n + 1)
  | 0, hm₀ =>
    { edge := fun j ↦
        if hjm : j.1 = 0 then hjm ▸ B.edgePred 0 (p.edge ⟨0, hm₀⟩)
        else p.edge j
      range_eq_source' := fun j hj ↦ by
        by_cases hjm : j = 0
        · subst hjm
          have hne1 : (1 : ℕ) ≠ 0 := Nat.one_ne_zero
          simp only [hne1, ↓reduceDIte]
          exact (B.range_edgePred 0 (p.edge ⟨0, hm₀⟩)).trans (p.range_eq_source (j := 0) hj)
        · have hne1 : j + 1 ≠ 0 := Nat.succ_ne_zero j
          simp only [hjm, hne1, ↓reduceDIte]
          exact p.range_eq_source (j := j) hj }
  | k + 1, hm₀ =>
    { edge := fun j ↦
        if hj : j.1 < k + 1 then
          (B.maximalPrefixTo k (B.source (k + 1) (B.edgePred (k + 1)
            (p.edge ⟨k + 1, hm₀⟩)))).edge ⟨j.1, hj⟩
        else if hjm : j.1 = k + 1 then hjm ▸ B.edgePred (k + 1) (p.edge ⟨k + 1, hm₀⟩)
        else p.edge j
      range_eq_source' := fun j hj ↦ by
        by_cases hj1 : j + 1 < k + 1
        · have hj0 : j < k + 1 := Nat.lt_of_succ_lt hj1
          simp only [hj0, hj1, ↓reduceDIte]
          exact (B.maximalPrefixTo k (B.source (k + 1) (B.edgePred (k + 1)
            (p.edge ⟨k + 1, hm₀⟩)))).range_eq_source (j := j) hj1
        · by_cases hj0 : j < k + 1
          · have hjk : j = k := by omega
            subst hjk
            have hnot1 : ¬ (j + 1 < j + 1) := Nat.lt_irrefl (j + 1)
            simp only [hj0, hnot1, ↓reduceDIte]
            exact B.maximalPrefixTo_endVertex j
              (B.source (j + 1) (B.edgePred (j + 1) (p.edge ⟨j + 1, hm₀⟩)))
          · by_cases hjm : j = k + 1
            · subst hjm
              have hnot1 : ¬ (k + 1 + 1 < k + 1) := by omega
              have hne1 : k + 1 + 1 ≠ k + 1 := by omega
              simp only [hj0, hnot1, hne1, ↓reduceDIte]
              exact (B.range_edgePred (k + 1) (p.edge ⟨k + 1, hm₀⟩)).trans
                (p.range_eq_source (j := k + 1) hj)
            · have hne1 : j + 1 ≠ k + 1 := by omega
              simp only [hj0, hj1, hjm, hne1, ↓reduceDIte]
              exact p.range_eq_source (j := j) hj }

private lemma predPrefixAt_edge_of_lt {n k : ℕ} (p : B.diagram.PrefixPath (n + 1))
    (hm₀ : k + 1 < n + 1) {j : ℕ} (hj : j < k + 1) :
    (predPrefixAt B p (k + 1) hm₀).edge ⟨j, hj.trans hm₀⟩ =
      (B.maximalPrefixTo k (B.source (k + 1) (B.edgePred (k + 1)
        (p.edge ⟨k + 1, hm₀⟩)))).edge ⟨j, hj⟩ := by
  dsimp only [predPrefixAt]
  exact dite_eq_left_of_eq_true (eq_true hj)

private lemma predPrefixAt_edge_self {n : ℕ} (p : B.diagram.PrefixPath (n + 1))
    (m₀ : ℕ) (hm₀ : m₀ < n + 1) :
    (predPrefixAt B p m₀ hm₀).edge ⟨m₀, hm₀⟩ = B.edgePred m₀ (p.edge ⟨m₀, hm₀⟩) := by
  cases m₀ with
  | zero =>
    rfl
  | succ k =>
    dsimp only [predPrefixAt]
    have hnot : ¬ (k + 1 < k + 1) := Nat.lt_irrefl (k + 1)
    simp only [hnot, ↓reduceDIte]

private lemma predPrefixAt_edge_of_gt {n : ℕ} (p : B.diagram.PrefixPath (n + 1))
    (m₀ : ℕ) (hm₀ : m₀ < n + 1) {j : Fin (n + 1)} (hj : m₀ < j.1) :
    (predPrefixAt B p m₀ hm₀).edge j = p.edge j := by
  cases m₀ with
  | zero =>
    dsimp only [predPrefixAt]
    have hne : j.1 ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
  | succ k =>
    dsimp only [predPrefixAt]
    have hnot : ¬ (j.1 < k + 1) := by omega
    have hne : j.1 ≠ k + 1 := by omega
    simp only [hnot, hne, ↓reduceDIte]

private lemma predPrefixAt_endVertex {n : ℕ} (p : B.diagram.PrefixPath (n + 1))
    (m₀ : ℕ) (hm₀ : m₀ < n + 1) :
    (predPrefixAt B p m₀ hm₀).endVertex = p.endVertex := by
  change B.range n ((predPrefixAt B p m₀ hm₀).edge ⟨n, Nat.lt_succ_self n⟩) =
    B.range n (p.edge ⟨n, Nat.lt_succ_self n⟩)
  by_cases hnm : m₀ = n
  · subst hnm
    rw [predPrefixAt_edge_self]
    exact B.range_edgePred m₀ (p.edge ⟨m₀, hm₀⟩)
  · rw [predPrefixAt_edge_of_gt B p m₀ hm₀ (by change m₀ < n; omega)]

private lemma predPrefixAt_isMaxEdge_of_lt {n : ℕ} (p : B.diagram.PrefixPath (n + 1))
    (m₀ : ℕ) (hm₀ : m₀ < n + 1) {k : ℕ} (hk : k < m₀) :
    B.IsMaxEdge k ((predPrefixAt B p m₀ hm₀).edge ⟨k, hk.trans hm₀⟩) := by
  cases m₀ with
  | zero => exact (Nat.not_lt_zero k hk).elim
  | succ m' =>
    rw [predPrefixAt_edge_of_lt B p hm₀ hk]
    exact B.maximalPrefixTo_isMaxEdge m' _ ⟨k, hk⟩

private lemma predPrefixAt_not_isMaxEdge_self {n : ℕ} (p : B.diagram.PrefixPath (n + 1))
    (m₀ : ℕ) (hm₀ : m₀ < n + 1) (hmin : ¬ B.IsMinEdge m₀ (p.edge ⟨m₀, hm₀⟩)) :
    ¬ B.IsMaxEdge m₀ ((predPrefixAt B p m₀ hm₀).edge ⟨m₀, hm₀⟩) := by
  rw [predPrefixAt_edge_self]
  exact B.not_isMaxEdge_edgePred hmin

private noncomputable def succPrefixAt {n : ℕ} (q : B.diagram.PrefixPath (n + 1)) :
    ∀ (m₀ : ℕ), m₀ < n + 1 → B.diagram.PrefixPath (n + 1)
  | 0, hm₀ =>
    { edge := fun j ↦
        if hjm : j.1 = 0 then hjm ▸ B.edgeSucc 0 (q.edge ⟨0, hm₀⟩)
        else q.edge j
      range_eq_source' := fun j hj ↦ by
        by_cases hjm : j = 0
        · subst hjm
          have hne1 : (1 : ℕ) ≠ 0 := Nat.one_ne_zero
          simp only [hne1, ↓reduceDIte]
          exact (B.range_edgeSucc 0 (q.edge ⟨0, hm₀⟩)).trans (q.range_eq_source (j := 0) hj)
        · have hne1 : j + 1 ≠ 0 := Nat.succ_ne_zero j
          simp only [hjm, hne1, ↓reduceDIte]
          exact q.range_eq_source (j := j) hj }
  | k + 1, hm₀ =>
    { edge := fun j ↦
        if hj : j.1 < k + 1 then
          (B.minimalPrefixTo k (B.source (k + 1) (B.edgeSucc (k + 1)
            (q.edge ⟨k + 1, hm₀⟩)))).edge ⟨j.1, hj⟩
        else if hjm : j.1 = k + 1 then hjm ▸ B.edgeSucc (k + 1) (q.edge ⟨k + 1, hm₀⟩)
        else q.edge j
      range_eq_source' := fun j hj ↦ by
        by_cases hj1 : j + 1 < k + 1
        · have hj0 : j < k + 1 := Nat.lt_of_succ_lt hj1
          simp only [hj0, hj1, ↓reduceDIte]
          exact (B.minimalPrefixTo k (B.source (k + 1) (B.edgeSucc (k + 1)
            (q.edge ⟨k + 1, hm₀⟩)))).range_eq_source (j := j) hj1
        · by_cases hj0 : j < k + 1
          · have hjk : j = k := by omega
            subst hjk
            have hnot1 : ¬ (j + 1 < j + 1) := Nat.lt_irrefl (j + 1)
            simp only [hj0, hnot1, ↓reduceDIte]
            exact B.minimalPrefixTo_endVertex j
              (B.source (j + 1) (B.edgeSucc (j + 1) (q.edge ⟨j + 1, hm₀⟩)))
          · by_cases hjm : j = k + 1
            · subst hjm
              have hnot1 : ¬ (k + 1 + 1 < k + 1) := by omega
              have hne1 : k + 1 + 1 ≠ k + 1 := by omega
              simp only [hj0, hnot1, hne1, ↓reduceDIte]
              exact (B.range_edgeSucc (k + 1) (q.edge ⟨k + 1, hm₀⟩)).trans
                (q.range_eq_source (j := k + 1) hj)
            · have hne1 : j + 1 ≠ k + 1 := by omega
              simp only [hj0, hj1, hjm, hne1, ↓reduceDIte]
              exact q.range_eq_source (j := j) hj }

private lemma succPrefixAt_edge_of_lt {n k : ℕ} (q : B.diagram.PrefixPath (n + 1))
    (hm₀ : k + 1 < n + 1) {j : ℕ} (hj : j < k + 1) :
    (succPrefixAt B q (k + 1) hm₀).edge ⟨j, hj.trans hm₀⟩ =
      (B.minimalPrefixTo k (B.source (k + 1) (B.edgeSucc (k + 1)
        (q.edge ⟨k + 1, hm₀⟩)))).edge ⟨j, hj⟩ := by
  dsimp only [succPrefixAt]
  exact dite_eq_left_of_eq_true (eq_true hj)

private lemma succPrefixAt_edge_self {n : ℕ} (q : B.diagram.PrefixPath (n + 1))
    (m₀ : ℕ) (hm₀ : m₀ < n + 1) :
    (succPrefixAt B q m₀ hm₀).edge ⟨m₀, hm₀⟩ = B.edgeSucc m₀ (q.edge ⟨m₀, hm₀⟩) := by
  cases m₀ with
  | zero =>
    rfl
  | succ k =>
    dsimp only [succPrefixAt]
    have hnot : ¬ (k + 1 < k + 1) := Nat.lt_irrefl (k + 1)
    simp only [hnot, ↓reduceDIte]

private lemma succPrefixAt_edge_of_gt {n : ℕ} (q : B.diagram.PrefixPath (n + 1))
    (m₀ : ℕ) (hm₀ : m₀ < n + 1) {j : Fin (n + 1)} (hj : m₀ < j.1) :
    (succPrefixAt B q m₀ hm₀).edge j = q.edge j := by
  cases m₀ with
  | zero =>
    dsimp only [succPrefixAt]
    have hne : j.1 ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
  | succ k =>
    dsimp only [succPrefixAt]
    have hnot : ¬ (j.1 < k + 1) := by omega
    have hne : j.1 ≠ k + 1 := by omega
    simp only [hnot, hne, ↓reduceDIte]

private lemma succPrefixAt_isMinEdge_of_lt {n : ℕ} (q : B.diagram.PrefixPath (n + 1))
    (m₀ : ℕ) (hm₀ : m₀ < n + 1) {k : ℕ} (hk : k < m₀) :
    B.IsMinEdge k ((succPrefixAt B q m₀ hm₀).edge ⟨k, hk.trans hm₀⟩) := by
  cases m₀ with
  | zero => exact (Nat.not_lt_zero k hk).elim
  | succ m' =>
    rw [succPrefixAt_edge_of_lt B q hm₀ hk]
    exact B.minimalPrefixTo_isMinEdge m' _ ⟨k, hk⟩

private lemma succPrefixAt_not_isMinEdge_self {n : ℕ} (q : B.diagram.PrefixPath (n + 1))
    (m₀ : ℕ) (hm₀ : m₀ < n + 1) (hmax : ¬ B.IsMaxEdge m₀ (q.edge ⟨m₀, hm₀⟩)) :
    ¬ B.IsMinEdge m₀ ((succPrefixAt B q m₀ hm₀).edge ⟨m₀, hm₀⟩) := by
  rw [succPrefixAt_edge_self]
  exact B.not_isMinEdge_edgeSucc hmax

private lemma predPrefixAt_succPrefixAt {n : ℕ} (q : B.diagram.PrefixPath (n + 1))
    (m₀ : ℕ) (hm₀ : m₀ < n + 1)
    (hmax_lt : ∀ k (hk : k < m₀), B.IsMaxEdge k (q.edge ⟨k, hk.trans hm₀⟩))
    (hmax_m₀ : ¬ B.IsMaxEdge m₀ (q.edge ⟨m₀, hm₀⟩)) :
    predPrefixAt B (succPrefixAt B q m₀ hm₀) m₀ hm₀ = q := by
  ext ⟨jv, hjv⟩
  rcases lt_trichotomy jv m₀ with hj | hjm | hj
  · cases m₀ with
    | zero => exact (Nat.not_lt_zero jv hj).elim
    | succ m' =>
      rw [predPrefixAt_edge_of_lt B (succPrefixAt B q (m' + 1) hm₀) hm₀ hj,
        succPrefixAt_edge_self, B.edgePred_edgeSucc hmax_m₀]
      let q_init : B.diagram.PrefixPath (m' + 1) :=
        { edge := fun i ↦ q.edge ⟨i.1, i.isLt.trans hm₀⟩
          range_eq_source' := fun i hi ↦ q.range_eq_source (j := i) (hi.trans hm₀) }
      have hend : q_init.endVertex = B.source (m' + 1) (q.edge ⟨m' + 1, hm₀⟩) :=
        q.range_eq_source (j := m') hm₀
      have hmax_init : q_init =
          B.maximalPrefixTo m' (B.source (m' + 1) (q.edge ⟨m' + 1, hm₀⟩)) := by
        rw [← hend]
        exact B.eq_maximalPrefixTo_of_isMaxEdge m' q_init fun i ↦ hmax_lt i.1 i.isLt
      have hc := congrArg (fun r : B.diagram.PrefixPath (m' + 1) ↦ r.edge ⟨jv, hj⟩) hmax_init
      exact hc.symm
  · subst hjm
    rw [predPrefixAt_edge_self, succPrefixAt_edge_self]
    exact B.edgePred_edgeSucc hmax_m₀
  · rw [predPrefixAt_edge_of_gt B _ m₀ hm₀ hj, succPrefixAt_edge_of_gt B _ m₀ hm₀ hj]

private lemma succPrefixAt_predPrefixAt {n : ℕ} (p : B.diagram.PrefixPath (n + 1))
    (m₀ : ℕ) (hm₀ : m₀ < n + 1)
    (hmin_lt : ∀ k (hk : k < m₀), B.IsMinEdge k (p.edge ⟨k, hk.trans hm₀⟩))
    (hmin_m₀ : ¬ B.IsMinEdge m₀ (p.edge ⟨m₀, hm₀⟩)) :
    succPrefixAt B (predPrefixAt B p m₀ hm₀) m₀ hm₀ = p := by
  ext ⟨jv, hjv⟩
  rcases lt_trichotomy jv m₀ with hj | hjm | hj
  · cases m₀ with
    | zero => exact (Nat.not_lt_zero jv hj).elim
    | succ m' =>
      rw [succPrefixAt_edge_of_lt B (predPrefixAt B p (m' + 1) hm₀) hm₀ hj,
        predPrefixAt_edge_self, B.edgeSucc_edgePred hmin_m₀]
      let p_init : B.diagram.PrefixPath (m' + 1) :=
        { edge := fun i ↦ p.edge ⟨i.1, i.isLt.trans hm₀⟩
          range_eq_source' := fun i hi ↦ p.range_eq_source (j := i) (hi.trans hm₀) }
      have hend : p_init.endVertex = B.source (m' + 1) (p.edge ⟨m' + 1, hm₀⟩) :=
        p.range_eq_source (j := m') hm₀
      have hmin_init : p_init =
          B.minimalPrefixTo m' (B.source (m' + 1) (p.edge ⟨m' + 1, hm₀⟩)) := by
        rw [← hend]
        exact B.eq_minimalPrefixTo_of_isMinEdge m' p_init fun i ↦ hmin_lt i.1 i.isLt
      have hcongr := congrArg (fun r : B.diagram.PrefixPath (m' + 1) ↦ r.edge ⟨jv, hj⟩) hmin_init
      exact hcongr.symm
  · subst hjm
    rw [succPrefixAt_edge_self, predPrefixAt_edge_self]
    exact B.edgeSucc_edgePred hmin_m₀
  · rw [succPrefixAt_edge_of_gt B _ m₀ hm₀ hj, predPrefixAt_edge_of_gt B _ m₀ hm₀ hj]

private lemma mem_prefixCylinder_vershikPartial_iff_predPrefixAt {n : ℕ}
    (p : B.diagram.PrefixPath (n + 1)) (m₀ : ℕ) (hm₀ : m₀ < n + 1)
    (hmin_lt : ∀ k (hk : k < m₀), B.IsMinEdge k (p.edge ⟨k, hk.trans hm₀⟩))
    (hmin_m₀ : ¬ B.IsMinEdge m₀ (p.edge ⟨m₀, hm₀⟩))
    {y : PathSpace B.diagram} (hy : y ∉ B.maxPaths) :
    B.vershikPartial y ∈ B.diagram.prefixCylinder p ↔
      y ∈ B.diagram.prefixCylinder (predPrefixAt B p m₀ hm₀) := by
  constructor
  · intro hvp ⟨jv, hjv⟩
    have hy' : B.vershikPartial y ∉ B.minPaths := B.vershikPartial_not_mem_minPaths hy
    have hy_eq : y = B.vershikPartialInv (B.vershikPartial y) :=
      (B.vershikPartialInv_vershikPartial hy).symm
    rw [hy_eq]
    have hvp_lt : ∀ k (hk : k < m₀), B.IsMinEdge k ((B.vershikPartial y) k) := fun k hk ↦ by
      rw [hvp ⟨k, hk.trans hm₀⟩]
      exact hmin_lt k hk
    have hvp_m₀ : ¬ B.IsMinEdge m₀ ((B.vershikPartial y) m₀) := by
      rw [hvp ⟨m₀, hm₀⟩]
      exact hmin_m₀
    rw [vershikPartialInv_edge_eq_vershikInvStepAt B hy' hvp_lt hvp_m₀ jv]
    rcases lt_trichotomy jv m₀ with hj | hjm | hj
    · cases m₀ with
      | zero => exact (Nat.not_lt_zero jv hj).elim
      | succ k =>
        rw [vershikInvStepAt_of_lt B hj, predPrefixAt_edge_of_lt B p hm₀ hj, hvp ⟨k + 1, hm₀⟩]
    · subst hjm
      rw [vershikInvStepAt_self, predPrefixAt_edge_self, hvp ⟨jv, hm₀⟩]
    · rw [vershikInvStepAt_of_gt B hj, predPrefixAt_edge_of_gt B p m₀ hm₀ hj]
      exact hvp ⟨jv, hjv⟩
  · intro hy_pred ⟨jv, hjv⟩
    have hy_lt : ∀ k (hk : k < m₀), B.IsMaxEdge k (y k) := fun k hk ↦ by
      rw [hy_pred ⟨k, hk.trans hm₀⟩]
      exact predPrefixAt_isMaxEdge_of_lt B p m₀ hm₀ hk
    have hy_m₀ : ¬ B.IsMaxEdge m₀ (y m₀) := by
      rw [hy_pred ⟨m₀, hm₀⟩]
      exact predPrefixAt_not_isMaxEdge_self B p m₀ hm₀ hmin_m₀
    have hpred_y : y m₀ = B.edgePred m₀ (p.edge ⟨m₀, hm₀⟩) :=
      (hy_pred ⟨m₀, hm₀⟩).trans (predPrefixAt_edge_self B p m₀ hm₀)
    rw [vershikPartial_edge_eq_vershikStepAt B hy hy_lt hy_m₀ jv]
    rcases lt_trichotomy jv m₀ with hj | hjm | hj
    · cases m₀ with
      | zero => exact (Nat.not_lt_zero jv hj).elim
      | succ k =>
        rw [vershikStepAt_of_lt B hj]
        have hsucc_y : B.edgeSucc (k + 1) (y (k + 1)) = p.edge ⟨k + 1, hm₀⟩ := by
          rw [hpred_y]
          exact B.edgeSucc_edgePred hmin_m₀
        rw [hsucc_y]
        let p_init : B.diagram.PrefixPath (k + 1) :=
          { edge := fun i ↦ p.edge ⟨i.1, i.isLt.trans hm₀⟩
            range_eq_source' := fun i hi ↦ p.range_eq_source (j := i) (hi.trans hm₀) }
        have hend : p_init.endVertex = B.source (k + 1) (p.edge ⟨k + 1, hm₀⟩) :=
          p.range_eq_source (j := k) hm₀
        have hmin_init : p_init =
            B.minimalPrefixTo k (B.source (k + 1) (p.edge ⟨k + 1, hm₀⟩)) := by
          rw [← hend]
          exact B.eq_minimalPrefixTo_of_isMinEdge k p_init fun i ↦ hmin_lt i.1 i.isLt
        have hc := congrArg (fun r : B.diagram.PrefixPath (k + 1) ↦ r.edge ⟨jv, hj⟩) hmin_init
        exact hc.symm
    · subst hjm
      rw [vershikStepAt_self, hpred_y]
      exact B.edgeSucc_edgePred hmin_m₀
    · rw [vershikStepAt_of_gt B hj]
      exact (hy_pred ⟨jv, hjv⟩).trans (predPrefixAt_edge_of_gt B p m₀ hm₀ hj)

private lemma measure_preimage_prefixCylinder_of_not_isMinEdge
    {φ : PathSpace B.diagram → PathSpace B.diagram} (hφ : B.IsVershikMap φ)
    {μ : Measure (PathSpace B.diagram)} (hmax : μ B.maxPaths = 0)
    (htail : B.IsCylinderTailInvariant μ)
    {n : ℕ} (p : B.diagram.PrefixPath (n + 1))
    (hnotmin : ¬ ∀ j : Fin (n + 1), B.IsMinEdge j.1 (p.edge j)) :
    μ (φ ⁻¹' B.diagram.prefixCylinder p) = μ (B.diagram.prefixCylinder p) := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < n + 1, ¬ B.IsMinEdge m (p.edge ⟨m, hm⟩) := by
    push Not at hnotmin
    obtain ⟨j, hj⟩ := hnotmin
    exact ⟨j.1, j.isLt, hj⟩
  let m₀ := Nat.find hex
  obtain ⟨hm₀, hmin_m₀⟩ := Nat.find_spec hex
  have hmin_lt : ∀ k (hk : k < m₀), B.IsMinEdge k (p.edge ⟨k, hk.trans hm₀⟩) := by
    intro k hk
    by_contra hnot
    exact Nat.find_min hex hk ⟨hk.trans hm₀, hnot⟩
  let p' := predPrefixAt B p m₀ hm₀
  have hdiff : (φ ⁻¹' B.diagram.prefixCylinder p) \ B.maxPaths =
      (B.diagram.prefixCylinder p') \ B.maxPaths := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_preimage]
    refine ⟨fun ⟨hy1, hy2⟩ ↦ ⟨?_, hy2⟩, fun ⟨hy1, hy2⟩ ↦ ⟨?_, hy2⟩⟩
    · rw [hφ.2.2.1 y hy2] at hy1
      exact (mem_prefixCylinder_vershikPartial_iff_predPrefixAt
        B p m₀ hm₀ hmin_lt hmin_m₀ hy2).mp hy1
    · rw [hφ.2.2.1 y hy2]
      exact (mem_prefixCylinder_vershikPartial_iff_predPrefixAt
        B p m₀ hm₀ hmin_lt hmin_m₀ hy2).mpr hy1
  have h1 : μ (φ ⁻¹' B.diagram.prefixCylinder p) =
      μ ((φ ⁻¹' B.diagram.prefixCylinder p) \ B.maxPaths) := by
    rw [measure_sdiff_null hmax]
  have h2 : μ (B.diagram.prefixCylinder p') =
      μ ((B.diagram.prefixCylinder p') \ B.maxPaths) := by
    rw [measure_sdiff_null hmax]
  rw [h1, hdiff, ← h2]
  exact htail n p' p (predPrefixAt_endVertex B p m₀ hm₀)

private def ExtMin {n : ℕ} (p : B.diagram.PrefixPath (n + 1)) (d : ℕ) :
    Set (B.diagram.PrefixPath (n + d + 1 + 1)) :=
  {q | (∀ j : Fin (n + 1), q.edge ⟨j.1, by omega⟩ = p.edge j) ∧
       (∀ k (hk : k < n + d + 1), B.IsMinEdge k (q.edge ⟨k, by omega⟩)) ∧
       ¬ B.IsMinEdge (n + d + 1) (q.edge ⟨n + d + 1, Nat.lt_succ_self _⟩)}

private def ExtMax {n : ℕ} (p : B.diagram.PrefixPath (n + 1)) (d : ℕ) :
    Set (B.diagram.PrefixPath (n + d + 1 + 1)) :=
  {q' | (∀ j : Fin (n + 1),
          (succPrefixAt B q' (n + d + 1) (Nat.lt_succ_self _)).edge ⟨j.1, by omega⟩ = p.edge j) ∧
        (∀ k (hk : k < n + d + 1), B.IsMaxEdge k (q'.edge ⟨k, by omega⟩)) ∧
        ¬ B.IsMaxEdge (n + d + 1) (q'.edge ⟨n + d + 1, Nat.lt_succ_self _⟩)}

private lemma diff_minPaths_eq_iUnion_extMin {n : ℕ} (p : B.diagram.PrefixPath (n + 1))
    (hpmin : ∀ j : Fin (n + 1), B.IsMinEdge j.1 (p.edge j)) :
    (B.diagram.prefixCylinder p) \ B.minPaths =
      ⋃ (d : ℕ) (q : ExtMin B p d), B.diagram.prefixCylinder q.1 := by
  classical
  ext y
  simp only [Set.mem_sdiff, GeneralizedBratteliDiagram.mem_prefixCylinder_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨hyp, hymin⟩
    have hex : ∃ m : ℕ, ¬ B.IsMinEdge m (y m) := not_forall.mp hymin
    let N := Nat.find hex
    have hN_min : ∀ k < N, B.IsMinEdge k (y k) := fun k hk ↦ not_not.mp (Nat.find_min hex hk)
    have hN_spec : ¬ B.IsMinEdge N (y N) := Nat.find_spec hex
    have hN_ge : n + 1 ≤ N := by
      by_contra hlt
      have hlt' : N < n + 1 := Nat.lt_of_not_ge hlt
      have hyN := hyp ⟨N, hlt'⟩
      exact hN_spec (hyN ▸ hpmin ⟨N, hlt'⟩)
    let d := N - (n + 1)
    have hNd : n + d + 1 = N := by omega
    let q : B.diagram.PrefixPath (n + d + 1 + 1) :=
      GeneralizedBratteliDiagram.PathSpace.prefixOf y (n + d + 1 + 1)
    refine ⟨d, ⟨q, ?_, ?_, ?_⟩, fun j ↦ rfl⟩
    · intro j; exact hyp j
    · intro k hk; exact hN_min k (by omega)
    · change ¬ B.IsMinEdge (n + d + 1) (y (n + d + 1))
      rw [hNd]
      exact hN_spec
  · rintro ⟨d, ⟨q, hqp, hqmin, hqspec⟩, hyq⟩
    refine ⟨fun j ↦ ?_, fun hymin ↦ ?_⟩
    · exact (hyq ⟨j.1, by omega⟩).trans (hqp j)
    · have hyN := hyq ⟨n + d + 1, Nat.lt_succ_self (n + d + 1)⟩
      exact hqspec (hyN ▸ hymin (n + d + 1))

private lemma diff_maxPaths_eq_iUnion_extMax {n : ℕ} (p : B.diagram.PrefixPath (n + 1))
    (hpmin : ∀ j : Fin (n + 1), B.IsMinEdge j.1 (p.edge j))
    {φ : PathSpace B.diagram → PathSpace B.diagram} (hφ : B.IsVershikMap φ) :
    (φ ⁻¹' B.diagram.prefixCylinder p) \ B.maxPaths =
      ⋃ (d : ℕ) (q' : ExtMax B p d), B.diagram.prefixCylinder q'.1 := by
  classical
  ext y
  simp only [Set.mem_sdiff, Set.mem_preimage, GeneralizedBratteliDiagram.mem_prefixCylinder_iff,
    Set.mem_iUnion]
  constructor
  · rintro ⟨hφp, hymax⟩
    have hvp : ∀ j : Fin (n + 1), B.vershikPartial y j.1 = p.edge j := by
      intro j
      rw [← hφ.2.2.1 y hymax]
      exact hφp j
    let hex : ∃ m : ℕ, ¬ B.IsMaxEdge m (y m) := not_forall.mp hymax
    let N := Nat.find hex
    have hN_max : ∀ k < N, B.IsMaxEdge k (y k) := fun k hk ↦ not_not.mp (Nat.find_min hex hk)
    have hN_spec : ¬ B.IsMaxEdge N (y N) := Nat.find_spec hex
    have hN_ge : n + 1 ≤ N := by
      by_contra hlt
      have hlt' : N < n + 1 := Nat.lt_of_not_ge hlt
      have hvpN := hvp ⟨N, hlt'⟩
      rw [vershikPartial_edge_eq_vershikStepAt B hymax hN_max hN_spec N, vershikStepAt_self] at hvpN
      have hminN : B.IsMinEdge N (B.edgeSucc N (y N)) := hvpN ▸ hpmin ⟨N, hlt'⟩
      exact B.not_isMinEdge_edgeSucc hN_spec hminN
    let d := N - (n + 1)
    have hNd : n + d + 1 = N := by omega
    let q' : B.diagram.PrefixPath (n + d + 1 + 1) :=
      GeneralizedBratteliDiagram.PathSpace.prefixOf y (n + d + 1 + 1)
    have hq'_max : ∀ k (hk : k < n + d + 1), B.IsMaxEdge k (q'.edge ⟨k, by omega⟩) :=
      fun k hk ↦ hN_max k (by omega)
    have hq'_spec : ¬ B.IsMaxEdge (n + d + 1) (q'.edge ⟨n + d + 1, Nat.lt_succ_self _⟩) := by
      change ¬ B.IsMaxEdge (n + d + 1) (y (n + d + 1))
      rw [hNd]
      exact hN_spec
    have hq'_succ : ∀ j : Fin (n + 1),
        (succPrefixAt B q' (n + d + 1) (Nat.lt_succ_self _)).edge ⟨j.1, by omega⟩ = p.edge j := by
      intro ⟨jv, hjv⟩
      have hvpj := hvp ⟨jv, hjv⟩
      have hmax' : ∀ k < n + d + 1, B.IsMaxEdge k (y k) := fun k hk ↦ hN_max k (by omega)
      have hspec' : ¬ B.IsMaxEdge (n + d + 1) (y (n + d + 1)) := hNd.symm ▸ hN_spec
      rw [vershikPartial_edge_eq_vershikStepAt B hymax hmax' hspec' jv,
        vershikStepAt_of_lt B (by omega)] at hvpj
      rw [succPrefixAt_edge_of_lt B q' (Nat.lt_succ_self _) (by omega)]
      exact hvpj
    refine ⟨d, ⟨q', hq'_succ, hq'_max, hq'_spec⟩, fun j ↦ rfl⟩
  · rintro ⟨d, ⟨q', hq'_succ, hq'_max, hq'_spec⟩, hyq'⟩
    have hymax : y ∉ B.maxPaths := fun hymax ↦
      hq'_spec ((hyq' ⟨n + d + 1, Nat.lt_succ_self _⟩) ▸ hymax (n + d + 1))
    refine ⟨?_, hymax⟩
    intro ⟨jv, hjv⟩
    rw [hφ.2.2.1 y hymax]
    have hy_max : ∀ k < n + d + 1, B.IsMaxEdge k (y k) := fun k hk ↦ by
      rw [hyq' ⟨k, by omega⟩]
      exact hq'_max k hk
    have hy_spec : ¬ B.IsMaxEdge (n + d + 1) (y (n + d + 1)) := by
      rw [hyq' ⟨n + d + 1, Nat.lt_succ_self _⟩]
      exact hq'_spec
    rw [vershikPartial_edge_eq_vershikStepAt B hymax hy_max hy_spec jv,
      vershikStepAt_of_lt B (by omega)]
    have h0 := hq'_succ ⟨jv, hjv⟩
    rw [succPrefixAt_edge_of_lt B q' (Nat.lt_succ_self _) (by omega)] at h0
    rw [hyq' ⟨n + d + 1, Nat.lt_succ_self _⟩]
    exact h0

private noncomputable def extMinEquivExtMax {n : ℕ} (p : B.diagram.PrefixPath (n + 1)) (d : ℕ) :
    ExtMin B p d ≃ ExtMax B p d where
  toFun q :=
    ⟨predPrefixAt B q.1 (n + d + 1) (Nat.lt_succ_self _),
      fun j ↦ by
        rw [succPrefixAt_predPrefixAt B q.1 (n + d + 1) (Nat.lt_succ_self _) q.2.2.1 q.2.2.2]
        exact q.2.1 j,
      fun k hk ↦ predPrefixAt_isMaxEdge_of_lt B q.1 (n + d + 1) (Nat.lt_succ_self _) hk,
      predPrefixAt_not_isMaxEdge_self B q.1 (n + d + 1) (Nat.lt_succ_self _) q.2.2.2⟩
  invFun q' :=
    ⟨succPrefixAt B q'.1 (n + d + 1) (Nat.lt_succ_self _),
      q'.2.1,
      fun k hk ↦ succPrefixAt_isMinEdge_of_lt B q'.1 (n + d + 1) (Nat.lt_succ_self _) hk,
      succPrefixAt_not_isMinEdge_self B q'.1 (n + d + 1) (Nat.lt_succ_self _) q'.2.2.2⟩
  left_inv q := Subtype.ext
    (succPrefixAt_predPrefixAt B q.1 (n + d + 1) (Nat.lt_succ_self _) q.2.2.1 q.2.2.2)
  right_inv q' := Subtype.ext
    (predPrefixAt_succPrefixAt B q'.1 (n + d + 1) (Nat.lt_succ_self _) q'.2.2.1 q'.2.2.2)

private lemma pairwise_disjoint_extMin {n : ℕ} (p : B.diagram.PrefixPath (n + 1)) :
    Pairwise (fun x y : Σ d : ℕ, ExtMin B p d ↦
      Disjoint (B.diagram.prefixCylinder x.2.1) (B.diagram.prefixCylinder y.2.1)) := by
  rintro ⟨d₁, q₁⟩ ⟨d₂, q₂⟩ hne
  dsimp only
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  have hd : d₁ = d₂ := by
    by_contra hne_d
    rcases lt_or_gt_of_ne hne_d with hlt | hgt
    · have h1 := hy₁ ⟨n + d₁ + 1, Nat.lt_succ_self _⟩
      have h2 := hy₂ ⟨n + d₁ + 1, by omega⟩
      exact q₁.2.2.2 ((h1.symm.trans h2) ▸ q₂.2.2.1 (n + d₁ + 1) (by omega))
    · have h1 := hy₁ ⟨n + d₂ + 1, by omega⟩
      have h2 := hy₂ ⟨n + d₂ + 1, Nat.lt_succ_self _⟩
      exact q₂.2.2.2 ((h2.symm.trans h1) ▸ q₁.2.2.1 (n + d₂ + 1) (by omega))
  subst hd
  apply hne
  congr 1
  ext j
  exact (hy₁ j).symm.trans (hy₂ j)

private lemma pairwise_disjoint_extMax {n : ℕ} (p : B.diagram.PrefixPath (n + 1)) :
    Pairwise (fun x y : Σ d : ℕ, ExtMax B p d ↦
      Disjoint (B.diagram.prefixCylinder x.2.1) (B.diagram.prefixCylinder y.2.1)) := by
  rintro ⟨d₁, q₁⟩ ⟨d₂, q₂⟩ hne
  dsimp only
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  have hd : d₁ = d₂ := by
    by_contra hne_d
    rcases lt_or_gt_of_ne hne_d with hlt | hgt
    · have h1 := hy₁ ⟨n + d₁ + 1, Nat.lt_succ_self _⟩
      have h2 := hy₂ ⟨n + d₁ + 1, by omega⟩
      exact q₁.2.2.2 ((h1.symm.trans h2) ▸ q₂.2.2.1 (n + d₁ + 1) (by omega))
    · have h1 := hy₁ ⟨n + d₂ + 1, by omega⟩
      have h2 := hy₂ ⟨n + d₂ + 1, Nat.lt_succ_self _⟩
      exact q₂.2.2.2 ((h2.symm.trans h1) ▸ q₁.2.2.1 (n + d₂ + 1) (by omega))
  subst hd
  apply hne
  congr 1
  ext j
  exact (hy₁ j).symm.trans (hy₂ j)

private lemma measure_preimage_prefixCylinder_of_isMinEdge
    {φ : PathSpace B.diagram → PathSpace B.diagram} (hφ : B.IsVershikMap φ)
    {μ : Measure (PathSpace B.diagram)} (hmax : μ B.maxPaths = 0) (hmin : μ B.minPaths = 0)
    (htail : B.IsCylinderTailInvariant μ)
    {n : ℕ} (p : B.diagram.PrefixPath (n + 1))
    (hpmin : ∀ j : Fin (n + 1), B.IsMinEdge j.1 (p.edge j)) :
    μ (φ ⁻¹' B.diagram.prefixCylinder p) = μ (B.diagram.prefixCylinder p) := by
  classical
  have h1 : μ (φ ⁻¹' B.diagram.prefixCylinder p) =
      μ ((φ ⁻¹' B.diagram.prefixCylinder p) \ B.maxPaths) := by
    rw [measure_sdiff_null hmax]
  have h2 : μ (B.diagram.prefixCylinder p) =
      μ ((B.diagram.prefixCylinder p) \ B.minPaths) := by
    rw [measure_sdiff_null hmin]
  rw [h1, h2, diff_maxPaths_eq_iUnion_extMax B p hpmin hφ, diff_minPaths_eq_iUnion_extMin B p hpmin]
  have h_eq_max :
      (⋃ (d : ℕ) (q' : ExtMax B p d), B.diagram.prefixCylinder q'.1) =
        ⋃ (x : Σ d : ℕ, ExtMax B p d), B.diagram.prefixCylinder x.2.1 :=
    (Set.iUnion_sigma (s := fun x : Σ d : ℕ, ExtMax B p d ↦ B.diagram.prefixCylinder x.2.1)).symm
  have h_eq_min :
      (⋃ (d : ℕ) (q : ExtMin B p d), B.diagram.prefixCylinder q.1) =
        ⋃ (x : Σ d : ℕ, ExtMin B p d), B.diagram.prefixCylinder x.2.1 :=
    (Set.iUnion_sigma (s := fun x : Σ d : ℕ, ExtMin B p d ↦ B.diagram.prefixCylinder x.2.1)).symm
  rw [h_eq_max, h_eq_min,
    measure_iUnion (pairwise_disjoint_extMax B p)
      (fun x ↦ B.diagram.measurableSet_prefixCylinder x.2.1),
    measure_iUnion (pairwise_disjoint_extMin B p)
      (fun x ↦ B.diagram.measurableSet_prefixCylinder x.2.1)]
  let eSigma : (Σ d : ℕ, ExtMin B p d) ≃ (Σ d : ℕ, ExtMax B p d) :=
    Equiv.sigmaCongrRight (extMinEquivExtMax B p)
  rw [← eSigma.tsum_eq]
  refine tsum_congr fun ⟨d, q⟩ ↦ ?_
  exact htail (n + d + 1) (predPrefixAt B q.1 (n + d + 1) (Nat.lt_succ_self _)) q.1
    (predPrefixAt_endVertex B q.1 (n + d + 1) (Nat.lt_succ_self _))

private def prefixCylinders : Set (Set (PathSpace B.diagram)) :=
  {C | ∃ (n : ℕ) (p : B.diagram.PrefixPath (n + 1)), C = B.diagram.prefixCylinder p}

private def levelZeroCylinders : Set (Set (PathSpace B.diagram)) :=
  {C | ∃ e : B.Edge 0,
    C = B.diagram.prefixCylinder (GeneralizedBratteliDiagram.PrefixPath.single e)}

private lemma isPiSystem_prefixCylinders : IsPiSystem (prefixCylinders B) := by
  rintro _ ⟨m, p, rfl⟩ _ ⟨n, q, rfl⟩ ⟨y, hyp, hyq⟩
  by_cases hmn : m ≤ n
  · refine ⟨n, q, ?_⟩
    ext z
    simp only [mem_inter_iff, GeneralizedBratteliDiagram.mem_prefixCylinder_iff]
    refine ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨fun j ↦ ?_, hz⟩⟩
    exact (hz ⟨j.1, by omega⟩).trans ((hyq ⟨j.1, by omega⟩).symm.trans (hyp j))
  · refine ⟨m, p, ?_⟩
    ext z
    simp only [mem_inter_iff, GeneralizedBratteliDiagram.mem_prefixCylinder_iff]
    refine ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦ ⟨hz, fun j ↦ ?_⟩⟩
    exact (hz ⟨j.1, by omega⟩).trans ((hyp ⟨j.1, by omega⟩).symm.trans (hyq j))

private lemma measurableSpace_eq_generateFrom_prefixCylinders :
    PathSpace.instMeasurableSpace (B := B.diagram) =
      MeasurableSpace.generateFrom (prefixCylinders B) := by
  apply le_antisymm
  · rw [PathSpace.instMeasurableSpace, borel_eq_generateFrom_of_subbasis (s := prefixCylinders B)]
    ext U
    constructor
    · intro hU
      have heq : U = ⋃ (q : Σ n : ℕ, B.diagram.PrefixPath (n + 1))
          (_ : B.diagram.prefixCylinder q.2 ⊆ U), B.diagram.prefixCylinder q.2 := by
        ext y
        simp only [mem_iUnion, exists_prop]
        refine ⟨fun hy ↦ ?_, fun ⟨q, hsub, hyq⟩ ↦ hsub hyq⟩
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε one_half_lt_one
        refine ⟨⟨N, GeneralizedBratteliDiagram.PathSpace.prefixOf y (N + 1)⟩, ?_, fun j ↦ rfl⟩
        intro z hz
        apply hball
        rw [Metric.mem_ball]
        let _ : ∀ i, TopologicalSpace (B.Edge i) := fun _ ↦ ⊥
        let _ : ∀ i, DiscreteTopology (B.Edge i) := fun _ ↦ ⟨rfl⟩
        let _ : MetricSpace (∀ i : ℕ, B.Edge i) :=
          @PiNat.metricSpace B.Edge (fun _ ↦ ⊥) (fun _ ↦ ⟨rfl⟩)
        change dist z.edge y.edge < ε
        have hcyl : z.edge ∈ PiNat.cylinder y.edge (N + 1) := fun i hi ↦ hz ⟨i, hi⟩
        exact lt_of_le_of_lt (PiNat.mem_cylinder_iff_dist_le.mp hcyl)
          (lt_trans (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self N))
            hN)
      rw [heq]
      exact @isOpen_iUnion _ _ (TopologicalSpace.generateFrom (prefixCylinders B)) _ fun q ↦
        @isOpen_iUnion _ _ (TopologicalSpace.generateFrom (prefixCylinders B)) _ fun _ ↦
          TopologicalSpace.isOpen_generateFrom_of_mem ⟨q.1, q.2, rfl⟩
    · intro hU
      induction hU with
      | basic s hs =>
        rcases hs with ⟨n, p, rfl⟩
        exact (B.diagram.isClopen_prefixCylinder p).isOpen
      | univ => exact isOpen_univ
      | inter s t _ _ ihs iht => exact ihs.inter iht
      | sUnion S _ ih => exact isOpen_sUnion ih
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨n, p, rfl⟩
    exact B.diagram.measurableSet_prefixCylinder p

/-- Every global Borel Vershik transformation `φ` preserves every Borel measure `μ` on
`PathSpace B.diagram` that is finite on level-`0` edge cylinders, assigns zero measure to `maxPaths`
and `minPaths`, and is cylinder tail-invariant. -/
theorem measurePreserving_vershik_of_isCylinderTailInvariant
    {φ : PathSpace B.diagram → PathSpace B.diagram} (hφ : B.IsVershikMap φ)
    {μ : Measure (PathSpace B.diagram)}
    (hμ0 : ∀ e : B.Edge 0,
      μ (B.diagram.prefixCylinder (GeneralizedBratteliDiagram.PrefixPath.single e)) ≠ ∞)
    (hmax : μ B.maxPaths = 0) (hmin : μ B.minPaths = 0)
    (htail : B.IsCylinderTailInvariant μ) :
    MeasurePreserving φ μ μ := by
  refine ⟨hφ.2.1, ?_⟩
  symm
  refine Measure.ext_of_generateFrom_of_cover_subset
    (measurableSpace_eq_generateFrom_prefixCylinders B)
    (isPiSystem_prefixCylinders B)
    (T := levelZeroCylinders B)
    (by rintro _ ⟨e, rfl⟩; exact ⟨0, GeneralizedBratteliDiagram.PrefixPath.single e, rfl⟩)
    (?_)
    (?_)
    (by rintro _ ⟨e, rfl⟩; exact hμ0 e)
    (?_)
  · have heq : levelZeroCylinders B = Set.range fun e : B.Edge 0 ↦
        B.diagram.prefixCylinder (GeneralizedBratteliDiagram.PrefixPath.single e) := by
      ext C; simp [levelZeroCylinders, eq_comm]
    rw [heq]
    exact Set.countable_range _
  · ext y
    simp only [mem_sUnion, levelZeroCylinders, mem_ofPred_eq, mem_univ, iff_true]
    refine ⟨B.diagram.prefixCylinder (GeneralizedBratteliDiagram.PrefixPath.single (y 0)),
      ⟨y 0, rfl⟩, fun j ↦ ?_⟩
    fin_cases j
    rfl
  · rintro _ ⟨n, p, rfl⟩
    rw [Measure.map_apply hφ.2.1 (B.diagram.measurableSet_prefixCylinder p)]
    symm
    by_cases hpmin : ∀ j : Fin (n + 1), B.IsMinEdge j.1 (p.edge j)
    · exact measure_preimage_prefixCylinder_of_isMinEdge B hφ hmax hmin htail p hpmin
    · exact measure_preimage_prefixCylinder_of_not_isMinEdge B hφ hmax htail p hpmin

end MeasurePreserving

/-! ### Sharpness Counterexample when Extremal Paths Have Positive Measure -/

section Sharpness

/-- Sharpness: without the assumption `μ B.maxPaths = 0` and `μ B.minPaths = 0`, a cylinder
tail-invariant probability measure on an ordered generalized Bratteli diagram need not be
preserved by its Vershik map. -/
theorem not_measurePreserving_vershik_of_pos_extremal :
    ∃ (B : OrderedGeneralizedBratteli.{0, 0})
      (φ : PathSpace B.diagram → PathSpace B.diagram)
      (μ : Measure (PathSpace B.diagram)),
      B.IsVershikMap φ ∧
      IsProbabilityMeasure μ ∧
      B.IsCylinderTailInvariant μ ∧
      ¬ MeasurePreserving φ μ μ := by
  let B : OrderedGeneralizedBratteli.{0, 0} :=
    { Vertex := fun _ ↦ ℕ
      Edge := fun _ ↦ ℕ
      source := fun _ e ↦ e
      range := fun _ e ↦ e
      countable_vertex := fun _ ↦ inferInstance
      infinite_vertex := fun _ ↦ inferInstance
      countable_edge := fun _ ↦ inferInstance
      nonempty_outgoing := fun _ w ↦ ⟨w, rfl⟩
      nonempty_incoming := fun _ w ↦ ⟨w, rfl⟩
      finite_incoming := fun _ w ↦ (Set.finite_singleton w).subset fun _ he ↦ he
      edgeOrder := fun _ _ ↦ LinearOrder.lift' Subtype.val Subtype.val_injective }
  let ray : ℕ → PathSpace B.diagram := fun k ↦
    { edge := fun _ ↦ k
      range_eq_source' := fun _ ↦ rfl }
  have hray_edge : ∀ (y : PathSpace B.diagram) (n : ℕ), y n = y 0 := by
    intro y n
    induction n with
    | zero => rfl
    | succ k ih =>
      have hadj : y k = y (k + 1) := y.range_eq_source k
      exact hadj.symm.trans ih
  have hray_eq : ∀ y : PathSpace B.diagram, y = ray (y 0) := fun y ↦ by
    ext n
    exact hray_edge y n
  have hprefix_eq : ∀ {n : ℕ} (p q : B.diagram.PrefixPath (n + 1)),
      p.endVertex = q.endVertex → p = q := by
    intro n p q hpq
    have hconst : ∀ (r : B.diagram.PrefixPath (n + 1)) (i : ℕ) (hi : i < n + 1),
        r.edge ⟨i, hi⟩ = r.endVertex := by
      intro r i hi
      induction hi_rev : (n - i) generalizing i with
      | zero =>
        have hin : i = n := by omega
        subst hin; rfl
      | succ d ih =>
        have hadj : r.edge ⟨i, hi⟩ = r.edge ⟨i + 1, by omega⟩ :=
          r.range_eq_source (j := i) (by omega)
        exact hadj.trans (ih (i + 1) (by omega) (by omega))
    ext j
    exact (hconst p j.1 j.isLt).trans (hpq.trans (hconst q j.1 j.isLt).symm)
  let c0 : Set (PathSpace B.diagram) :=
    B.diagram.prefixCylinder (GeneralizedBratteliDiagram.PrefixPath.single (0 : ℕ))
  let c1 : Set (PathSpace B.diagram) :=
    B.diagram.prefixCylinder (GeneralizedBratteliDiagram.PrefixPath.single (1 : ℕ))
  have hc0_iff : ∀ y : PathSpace B.diagram, y ∈ c0 ↔ y 0 = (0 : ℕ) := by
    intro y
    simp only [c0, GeneralizedBratteliDiagram.mem_prefixCylinder_iff]
    exact ⟨fun h ↦ h ⟨0, Nat.zero_lt_one⟩, fun h j ↦ by fin_cases j; exact h⟩
  have hc1_iff : ∀ y : PathSpace B.diagram, y ∈ c1 ↔ y 0 = (1 : ℕ) := by
    intro y
    simp only [c1, GeneralizedBratteliDiagram.mem_prefixCylinder_iff]
    exact ⟨fun h ↦ h ⟨0, Nat.zero_lt_one⟩, fun h j ↦ by fin_cases j; exact h⟩
  classical
  let φ : PathSpace B.diagram → PathSpace B.diagram :=
    fun y ↦ if y ∈ c0 then ray 1 else if y ∈ c1 then ray 0 else y
  let μ : Measure (PathSpace B.diagram) := Measure.dirac (ray 0)
  have h01 : ray 0 ≠ ray 1 := by
    intro h
    have h0 : (ray 0) 0 = (ray 1) 0 := congrFun (congrArg PathSpace.edge h) 0
    exact Nat.zero_ne_one h0
  have hφ_invol : ∀ y, φ (φ y) = y := by
    intro y
    by_cases hy0 : y ∈ c0
    · have hφy : φ y = ray 1 := by simp [φ, hy0]
      rw [hφy]
      have h10 : ray 1 ∉ c0 := fun h ↦ Nat.one_ne_zero ((hc0_iff (ray 1)).mp h)
      have h11 : ray 1 ∈ c1 := (hc1_iff (ray 1)).mpr rfl
      simp only [φ, h10, ↓reduceIte, h11]
      exact (congrArg ray ((hc0_iff y).mp hy0)).symm.trans (hray_eq y).symm
    · by_cases hy1 : y ∈ c1
      · have hφy : φ y = ray 0 := by simp [φ, hy0, hy1]
        rw [hφy]
        have h00 : ray 0 ∈ c0 := (hc0_iff (ray 0)).mpr rfl
        simp only [φ, h00, ↓reduceIte]
        exact (congrArg ray ((hc1_iff y).mp hy1)).symm.trans (hray_eq y).symm
      · have hφy : φ y = y := by simp [φ, hy0, hy1]
        rw [hφy, hφy]
  have hφ_bij : Function.Bijective φ :=
    ⟨fun x y hxy ↦ by rw [← hφ_invol x, ← hφ_invol y, hxy],
     fun z ↦ ⟨φ z, hφ_invol z⟩⟩
  have hφ_meas : Measurable φ :=
    Measurable.ite (B.diagram.measurableSet_prefixCylinder _) measurable_const
      (Measurable.ite (B.diagram.measurableSet_prefixCylinder _) measurable_const measurable_id)
  have hmax_all : ∀ y : PathSpace B.diagram, y ∈ B.maxPaths := by
    intro y i e' he' hlt
    have he'_eq : e' = y i := he'
    subst he'_eq
    exact B.edgeLt_irrefl i _ hlt
  have hmin_all : ∀ y : PathSpace B.diagram, y ∈ B.minPaths := by
    intro y i e' he' hlt
    have he'_eq : e' = y i := he'
    subst he'_eq
    exact B.edgeLt_irrefl i _ hlt
  have hmax_eq : B.maxPaths = Set.univ := Set.eq_univ_of_forall hmax_all
  have hmin_eq : B.minPaths = Set.univ := Set.eq_univ_of_forall hmin_all
  have hprob : IsProbabilityMeasure μ :=
    ⟨by simp [μ, Measure.dirac_apply' _ MeasurableSet.univ]⟩
  refine ⟨B, φ, μ, ?_, hprob, ?_, ?_⟩
  · refine ⟨hφ_bij, hφ_meas, ?_, ?_⟩
    · intro y hy
      exact (hy (hmax_all y)).elim
    · rw [hmax_eq, hmin_eq]
      exact ⟨fun _ _ ↦ trivial, fun x _ y _ hxy ↦ hφ_bij.1 hxy,
        fun z _ ↦ ⟨φ z, trivial, hφ_invol z⟩⟩
  · intro n p q hpq
    rw [hprefix_eq p q hpq]
  · intro hmp
    have hsing : MeasurableSet ({ray 0} : Set (PathSpace B.diagram)) :=
      measurableSet_singleton (ray 0)
    have hval : (μ.map φ) {ray 0} = μ {ray 0} := by rw [hmp.map_eq]
    rw [Measure.map_apply hφ_meas hsing, Measure.dirac_apply' _ hsing,
      Measure.dirac_apply' _ (hφ_meas hsing)] at hval
    have hmem0 : ray 0 ∉ φ ⁻¹' {ray 0} := by
      have h00 : ray 0 ∈ c0 := (hc0_iff (ray 0)).mpr rfl
      simp only [Set.mem_preimage, Set.mem_singleton_iff, φ, h00, ↓reduceIte]
      exact h01.symm
    rw [Set.indicator_of_notMem hmem0, Set.indicator_of_mem (Set.mem_singleton _)] at hval
    exact one_ne_zero hval.symm

end Sharpness

end OrderedGeneralizedBratteli

end Dynamics
