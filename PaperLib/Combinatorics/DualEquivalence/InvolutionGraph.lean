/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DualEquivalence.Graph
public import PaperLib.Combinatorics.DualEquivalence.Involution
import Mathlib.Data.List.Count

/-!
# Dual Equivalence Involutions and Dual Equivalence Graphs

Bridges Assaf's involution axiomatization (`DualEquivalence.IsDualEquivalence` and
`DualEquivalence.IsWeakDualEquivalence`) with the graph-theoretic axiomatization
(`DualEquivalence.IsDualEquivalenceGraph`), establishing the forward construction from weak and
full dual equivalences, the reverse extraction of weak dual equivalences and mutual-inverse
identities, and the full classification-lifted equivalence (`thm:de-involution-graph-equiv`,
`rmk:de-minimal-two-cases`).

## Main declarations

- **Involution-to-graph construction**: `DualEquivalence.dualEquivToGraph`,
  `DualEquivalence.dualEquivToGraph_sig`, `DualEquivalence.dualEquivToGraph_sigDes`,
  `DualEquivalence.dualEquivToGraph_edge_adj`,
  `DualEquivalence.dualEquivToGraph_allEdges_reachable_iff`,
  `DualEquivalence.dualEquivToGraph_intervalEdges_reachable_iff`,
  `DualEquivalence.dualEquivToGraph_prefixEdges_reachable_iff`,
  `DualEquivalence.isDualEquivalenceGraph_dualEquivToGraph_of_weak`,
  `DualEquivalence.IsDualEquivalence.isDualEquivalenceGraph_toGraph`.
- **Graph-to-involution bridge and mutual-inverse identities**:
  `DualEquivalence.IsDualEquivalenceGraph.degInvolution_des_flip`,
  `DualEquivalence.IsDualEquivalenceGraph.degInvolution_des_far`,
  `DualEquivalence.IsDualEquivalenceGraph.degInvolution_des_pred_ne_iff`,
  `DualEquivalence.IsDualEquivalenceGraph.degInvolution_des_succ_ne_iff`,
  `DualEquivalence.IsDualEquivalenceGraph.degInvolution_comm_far`,
  `DualEquivalence.IsDualEquivalenceGraph.degInvolution_prefix_minimal`,
  `DualEquivalence.IsDualEquivalenceGraph.isWeakDualEquivalence_degInvolution`,
  `DualEquivalence.IsDualEquivalenceGraph.dualEquivToGraph_degInvolution`,
  `DualEquivalence.IsDualEquivalence.degInvolution_toGraph`,
  `DualEquivalence.IsDualEquivalenceGraph.allEdges_reachable_iff_dualEquivRel`,
  `DualEquivalence.IsDualEquivalenceGraph.isDualEquivalence_degInvolution_of_classified`,
  `DualEquivalence.IsWeakDualEquivalence.isDualEquivalence_of_classified`.
- **Witness**: `DualEquivalence.involutionGraph_nontrivial_witness`.
-/

public section

namespace DualEquivalence

open Finset SimpleGraph TauCeti

/-! ### Involution-to-graph construction and forward equivalence -/

section InvolutionToGraph

variable {n : ℕ} {V : Type*}

/-- Build the signed colored graph of degree `n` associated to a descent map `des` and a family of
involutions `φ`: vertex signatures are `desToSig n (des v)`, and `i`-colored edges join distinct
pairs `{u, v}` with `φ i u = v`. -/
def dualEquivToGraph (des : V → Finset (Fin (n - 1)))
    (φ : ∀ i : ℕ, 1 ≤ i → i + 1 < n → V → V)
    (hinv : ∀ i (hi1 : 1 ≤ i) (hi2 : i + 1 < n) v, φ i hi1 hi2 (φ i hi1 hi2 v) = v) :
    SignedColoredGraph n V where
  sig v := desToSig n (des v)
  edge i hi1 hi2 :=
    { Adj u v := u ≠ v ∧ φ i hi1 hi2 u = v
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by rw [← h, hinv]⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }

@[simp] theorem dualEquivToGraph_sig (des : V → Finset (Fin (n - 1)))
    (φ : ∀ i : ℕ, 1 ≤ i → i + 1 < n → V → V)
    (hinv : ∀ i (hi1 : 1 ≤ i) (hi2 : i + 1 < n) v, φ i hi1 hi2 (φ i hi1 hi2 v) = v)
    (v : V) (j : Fin (n - 1)) :
    (dualEquivToGraph des φ hinv).sig v j = desToSig n (des v) j := (rfl)

@[simp] theorem dualEquivToGraph_sigDes (des : V → Finset (Fin (n - 1)))
    (φ : ∀ i : ℕ, 1 ≤ i → i + 1 < n → V → V)
    (hinv : ∀ i (hi1 : 1 ≤ i) (hi2 : i + 1 < n) v, φ i hi1 hi2 (φ i hi1 hi2 v) = v) (v : V) :
    (dualEquivToGraph des φ hinv).sigDes v = des v := by
  ext j; simp

@[simp] theorem dualEquivToGraph_edge_adj (des : V → Finset (Fin (n - 1)))
    (φ : ∀ i : ℕ, 1 ≤ i → i + 1 < n → V → V)
    (hinv : ∀ i (hi1 : 1 ≤ i) (hi2 : i + 1 < n) v, φ i hi1 hi2 (φ i hi1 hi2 v) = v)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) (u v : V) :
    ((dualEquivToGraph des φ hinv).edge i hi1 hi2).Adj u v ↔ u ≠ v ∧ φ i hi1 hi2 u = v :=
  (Iff.rfl)

/-- Reachability in `allEdges` of `dualEquivToGraph` coincides with `dualEquivRel`. -/
theorem dualEquivToGraph_allEdges_reachable_iff (des : V → Finset (Fin (n - 1)))
    (φ : ∀ i : ℕ, 1 ≤ i → i + 1 < n → V → V)
    (hinv : ∀ i (hi1 : 1 ≤ i) (hi2 : i + 1 < n) v, φ i hi1 hi2 (φ i hi1 hi2 v) = v)
    {u v : V} :
    (dualEquivToGraph des φ hinv).allEdges.Reachable u v ↔ dualEquivRel φ u v := by
  rw [dualEquivRel_def]
  constructor
  · rintro ⟨w⟩; induction w with
    | nil => exact Relation.ReflTransGen.refl
    | @cons a b c hab _ ih =>
      obtain ⟨k, hk1, hk2, _, hEq⟩ := (SignedColoredGraph.allEdges_adj _).mp hab
      exact Relation.ReflTransGen.head ⟨k, hk1, hk2, hEq⟩ ih
  · intro huv; induction huv with
    | refl => exact SimpleGraph.Reachable.refl u
    | @tail b c _ hstep ih =>
      obtain ⟨k, hk1, hk2, rfl⟩ := hstep
      by_cases heq : b = φ k hk1 hk2 b
      · rwa [← heq]
      · exact ih.trans (SimpleGraph.Adj.reachable
          ((SignedColoredGraph.allEdges_adj _).mpr ⟨k, hk1, hk2, heq, rfl⟩))

/-- Reachability in `intervalEdges h i` of `dualEquivToGraph` coincides with `dualIntervalRel`. -/
theorem dualEquivToGraph_intervalEdges_reachable_iff (des : V → Finset (Fin (n - 1)))
    (φ : ∀ i : ℕ, 1 ≤ i → i + 1 < n → V → V)
    (hinv : ∀ i (hi1 : 1 ≤ i) (hi2 : i + 1 < n) v, φ i hi1 hi2 (φ i hi1 hi2 v) = v)
    {h i : ℕ} (hh : 1 ≤ h) (hi : i + 1 < n) {u v : V} :
    ((dualEquivToGraph des φ hinv).intervalEdges h i hh hi).Reachable u v ↔
      dualIntervalRel φ h i u v := by
  rw [dualIntervalRel_def]
  constructor
  · rintro ⟨w⟩; induction w with
    | nil => exact Relation.ReflTransGen.refl
    | @cons a b c hab _ ih =>
      obtain ⟨k, hk1, hk2, _, hEq⟩ := (SignedColoredGraph.intervalEdges_adj _ hh hi).mp hab
      exact Relation.ReflTransGen.head ⟨k, le_trans hh hk1, by omega, hk1, hk2, hEq⟩ ih
  · intro huv; induction huv with
    | refl => exact SimpleGraph.Reachable.refl u
    | @tail b c _ hstep ih =>
      obtain ⟨k, hk1, hk2, hhk, hki, rfl⟩ := hstep
      by_cases heq : b = φ k hk1 hk2 b
      · rwa [← heq]
      · exact ih.trans (SimpleGraph.Adj.reachable
          ((SignedColoredGraph.intervalEdges_adj _ hh hi).mpr ⟨k, hhk, hki, heq, rfl⟩))

/-- Reachability in `prefixEdges i` of `dualEquivToGraph` coincides with `dualIntervalRel φ 1 i`.
-/
theorem dualEquivToGraph_prefixEdges_reachable_iff (des : V → Finset (Fin (n - 1)))
    (φ : ∀ i : ℕ, 1 ≤ i → i + 1 < n → V → V)
    (hinv : ∀ i (hi1 : 1 ≤ i) (hi2 : i + 1 < n) v, φ i hi1 hi2 (φ i hi1 hi2 v) = v)
    {i : ℕ} (hi : i + 1 < n) {u v : V} :
    ((dualEquivToGraph des φ hinv).prefixEdges i hi).Reachable u v ↔
      dualIntervalRel φ 1 i u v := by
  have heq : (dualEquivToGraph des φ hinv).prefixEdges i hi =
      (dualEquivToGraph des φ hinv).intervalEdges 1 i le_rfl hi := by
    ext a b; simp only [SignedColoredGraph.prefixEdges_adj, SignedColoredGraph.intervalEdges_adj]
  rw [heq]; exact dualEquivToGraph_intervalEdges_reachable_iff des φ hinv le_rfl hi

private theorem lowerEdges_reachable_of_dualWord (des : V → Finset (Fin (n - 1)))
    (φ : ∀ i : ℕ, 1 ≤ i → i + 1 < n → V → V)
    (hinv : ∀ i (hi1 : 1 ≤ i) (hi2 : i + 1 < n) v, φ i hi1 hi2 (φ i hi1 hi2 v) = v)
    {i : ℕ} (hi2 : i + 1 < n) (ls : List ℕ) (hls : ∀ k ∈ ls, 1 ≤ k ∧ k < i) (u : V) :
    (lowerEdges (dualEquivToGraph des φ hinv) i hi2).Reachable u (dualWord φ ls u) := by
  induction ls generalizing u with
  | nil => rw [dualWord_nil]
  | cons k ls ih =>
    have ⟨hk1, hki⟩ := hls k List.mem_cons_self
    have hv : 1 ≤ k ∧ k + 1 < n := ⟨hk1, by omega⟩
    simp only [dualWord_cons, dite_eq_left hv]
    have htail := ih (fun m hm ↦ hls m (List.mem_cons_of_mem _ hm)) (φ k hv.1 hv.2 u)
    by_cases hfix : u = φ k hv.1 hv.2 u
    · conv_lhs => rw [hfix]
      exact htail
    · exact (SimpleGraph.Adj.reachable ((lowerEdges_adj _ hi2).mpr
        ⟨k, hk1, hki, (dualEquivToGraph_edge_adj des φ hinv k hk1 (by omega) _ _).mpr
          ⟨hfix, rfl⟩⟩)).trans htail

private theorem fin_induce_adj_iff {m : ℕ} {C : Set V}
    {des : V → Finset (Fin (n - 1))} {φ : ∀ i : ℕ, 1 ≤ i → i + 1 < n → V → V}
    {hinv : ∀ i (hi1 : 1 ≤ i) (hi2 : i + 1 < n) v, φ i hi1 hi2 (φ i hi1 hi2 v) = v}
    (e : Fin m ≃ C) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 1 < n) (f : Fin m → Fin m)
    (hf : ∀ a, φ k hk1 hk2 (e a).1 = (e (f a)).1)
    (P : Fin m → Fin m → Prop) (hP : ∀ a b, (a ≠ b ∧ f a = b) ↔ P a b) (a b : Fin m) :
    (((dualEquivToGraph des φ hinv).edge k hk1 hk2).induce C).Adj (e a) (e b) ↔ P a b := by
  change (e a).1 ≠ (e b).1 ∧ φ k hk1 hk2 (e a).1 = (e b).1 ↔ P a b
  rw [hf, ne_eq, Subtype.val_inj, Subtype.val_inj, e.injective.eq_iff, e.injective.eq_iff]
  exact hP a b

/-- **Remark `rmk:de-minimal-two-cases` / Forward Theorem `thm:de-involution-graph-equiv`**:
a weak dual equivalence (interval minimality only on 3-color intervals `{i - 2, i - 1, i}`)
together with far commutativity (`|i - j| ≥ 3`) and prefix minimality (`h = 1`) defines a dual
equivalence graph. -/
theorem isDualEquivalenceGraph_dualEquivToGraph_of_weak [Fintype V]
    {des : V → Finset (Fin (n - 1))} {φ : ∀ i : ℕ, 1 ≤ i → i + 1 < n → V → V}
    (W : IsWeakDualEquivalence des φ)
    (hcomm : ∀ i j (hi1 : 1 ≤ i) (hi2 : i + 1 < n) (hj1 : 1 ≤ j) (hj2 : j + 1 < n),
      (i + 3 ≤ j ∨ j + 3 ≤ i) → ∀ v, φ i hi1 hi2 (φ j hj1 hj2 v) = φ j hj1 hj2 (φ i hi1 hi2 v))
    (hpref : ∀ i (_ : 1 ≤ i) (_ : i + 1 < n) {u v : V},
      (∃ ls : List ℕ, (∀ k ∈ ls, 1 ≤ k ∧ k ≤ i) ∧ dualWord φ ls u = v) →
      ∃ ls' : List ℕ, (∀ k ∈ ls', 1 ≤ k ∧ k ≤ i) ∧ ls'.count i ≤ 1 ∧ dualWord φ ls' u = v) :
    IsDualEquivalenceGraph (dualEquivToGraph des φ W.involutive) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi1 hi2 v
    refine ⟨?_, fun w₁ w₂ h1 h2 ↦ h1.2.symm.trans h2.2⟩
    rw [SignedColoredGraph.sig_eq_neg_iff, dualEquivToGraph_sigDes]
    have hfix := W.fix_iff i hi1 hi2 v
    constructor
    · intro hne
      refine ⟨φ i hi1 hi2 v, fun h ↦ ?_, rfl⟩
      have heq := hfix.mp h.symm
      exact (hne.mp (heq.mpr (by tauto))) (by tauto)
    · rintro ⟨w, hne, rfl⟩
      have hnot : ¬ (⟨i - 1, by omega⟩ ∈ des v ↔ ⟨i, by omega⟩ ∈ des v) :=
        fun h ↦ hne (hfix.mpr h).symm
      tauto
  · intro i hi1 hi2 v w ⟨hne, rfl⟩
    have ⟨hf1, hf2⟩ := W.des_flip i hi1 hi2 hne.symm
    refine ⟨?_, ?_, fun h hh ↦ ?_⟩
    · rw [SignedColoredGraph.sig_eq_neg_iff, dualEquivToGraph_sigDes, dualEquivToGraph_sigDes]
      tauto
    · rw [SignedColoredGraph.sig_eq_neg_iff, dualEquivToGraph_sigDes, dualEquivToGraph_sigDes]
      tauto
    · rw [SignedColoredGraph.sig_eq_iff, dualEquivToGraph_sigDes, dualEquivToGraph_sigDes]
      exact (W.des_far i hi1 hi2 v h hh).symm
  · intro i hi1 hi2 v w ⟨hne, rfl⟩
    refine ⟨fun hi hflip ↦ ?_, fun hi hflip ↦ ?_⟩
    · rw [SignedColoredGraph.sig_eq_neg_iff, dualEquivToGraph_sigDes,
        dualEquivToGraph_sigDes] at hflip
      rw [SignedColoredGraph.sig_eq_neg_iff, dualEquivToGraph_sigDes]
      have hflip' : ⟨i - 2, by omega⟩ ∈ des (φ i hi1 hi2 v) ↔ ⟨i - 2, by omega⟩ ∉ des v := by tauto
      have heq := (W.des_pred_ne_iff i hi hi2 hne.symm).mp hflip'
      have hne' : φ (i - 1) (by omega) (by omega) v ≠ v := by rw [← heq]; exact hne.symm
      have hnot := (W.fix_iff (i - 1) (by omega) (by omega) v).not.mp hne'
      have hidx : (⟨i - 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨i - 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at hnot; tauto
    · rw [SignedColoredGraph.sig_eq_neg_iff, dualEquivToGraph_sigDes,
        dualEquivToGraph_sigDes] at hflip
      rw [SignedColoredGraph.sig_eq_neg_iff, dualEquivToGraph_sigDes]
      have hflip' : ⟨i + 1, by omega⟩ ∈ des (φ i hi1 hi2 v) ↔ ⟨i + 1, by omega⟩ ∉ des v := by tauto
      have heq := (W.des_succ_ne_iff i hi1 hi hne.symm).mp hflip'
      have hne' : φ (i + 1) (by omega) hi v ≠ v := by rw [← heq]; exact hne.symm
      have hnot := (W.fix_iff (i + 1) (by omega) hi v).not.mp hne'
      have hidx : (⟨i + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨i, by omega⟩ :=
        Fin.ext (by dsimp)
      rw [hidx] at hnot; tauto
  · intro i hi2 hin C ⟨u, v, huv⟩
    have hmem : ∀ k (hk1 : i - 1 ≤ k) (hk2 : k ≤ i) {x : V}, x ∈ C.supp →
        φ k (by omega) (by omega) x ∈ C.supp := fun k hk1 hk2 {x} hx ↦ by
      rw [ConnectedComponent.mem_supp_iff] at hx ⊢
      rw [← hx, ConnectedComponent.eq, dualEquivToGraph_intervalEdges_reachable_iff]
      exact (dualIntervalRel_equivalence W.involutive (i - 1) i).symm
        (dualIntervalRel_step (by omega) (by omega) hk1 hk2 x)
    have hconn : ∀ x ∈ C.supp, ∀ y ∈ C.supp, dualIntervalRel φ (i - 1) i x y := fun x hx y hy ↦ by
      rw [← dualEquivToGraph_intervalEdges_reachable_iff des φ W.involutive (by omega) hin,
        ← ConnectedComponent.eq]
      exact ((ConnectedComponent.mem_supp_iff C x).mp hx).trans
        ((ConnectedComponent.mem_supp_iff C y).mp hy).symm
    rcases W.twoColorOrbit_classified hi2 hin (hmem (i - 1) le_rfl (by omega))
        (hmem i (by omega) le_rfl) hconn ⟨u.1, u.2, v.1, v.2, fun h ↦ huv (Subtype.ext h)⟩ with
      ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
    · refine Or.inl ⟨e,
        fin_induce_adj_iff e _ _ _ h1 _ (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide),
        fin_induce_adj_iff e _ _ _ h2 _ (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)⟩
    · refine Or.inr ⟨e,
        fin_induce_adj_iff e _ _ _ h1 _ (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide),
        fin_induce_adj_iff e _ _ _ h2 _ (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)⟩
  · intro i hi3 hin C ⟨u, v, huv⟩
    have hmem : ∀ k (hk1 : i - 2 ≤ k) (hk2 : k ≤ i) {x : V}, x ∈ C.supp →
        φ k (by omega) (by omega) x ∈ C.supp := fun k hk1 hk2 {x} hx ↦ by
      rw [ConnectedComponent.mem_supp_iff] at hx ⊢
      rw [← hx, ConnectedComponent.eq, dualEquivToGraph_intervalEdges_reachable_iff]
      exact (dualIntervalRel_equivalence W.involutive (i - 2) i).symm
        (dualIntervalRel_step (by omega) (by omega) hk1 hk2 x)
    have hconn : ∀ x ∈ C.supp, ∀ y ∈ C.supp, dualIntervalRel φ (i - 2) i x y := fun x hx y hy ↦ by
      rw [← dualEquivToGraph_intervalEdges_reachable_iff des φ W.involutive (by omega) hin,
        ← ConnectedComponent.eq]
      exact ((ConnectedComponent.mem_supp_iff C x).mp hx).trans
        ((ConnectedComponent.mem_supp_iff C y).mp hy).symm
    rcases W.threeColorOrbit_classified hi3 hin (hmem (i - 2) le_rfl (by omega))
        (hmem (i - 1) (by omega) (by omega)) (hmem i (by omega) le_rfl) hconn
        ⟨u.1, u.2, v.1, v.2, fun h ↦ huv (Subtype.ext h)⟩ with
      ⟨e, h1, h2, h3⟩ | ⟨e, h1, h2, h3⟩ | ⟨e, h1, h2, h3⟩
    · refine Or.inl ⟨e,
        fin_induce_adj_iff e _ _ _ h1 _ (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide),
        fin_induce_adj_iff e _ _ _ h2 _ (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide),
        fin_induce_adj_iff e _ _ _ h3 _ (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)⟩
    · refine Or.inr (Or.inl ⟨e,
        fin_induce_adj_iff e _ _ _ h1 _ (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide),
        fin_induce_adj_iff e _ _ _ h2 _ (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide),
        fin_induce_adj_iff e _ _ _ h3 _ (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)⟩)
    · refine Or.inr (Or.inr ⟨e,
        fin_induce_adj_iff e _ _ _ h1 _ (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide),
        fin_induce_adj_iff e _ _ _ h2 _ (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide),
        fin_induce_adj_iff e _ _ _ h3 _ (fun a b ↦ by fin_cases a <;> fin_cases b <;> decide)⟩)
  · intro i j hi1 hi2 hj1 hj2 hfar v w u ⟨hvw, rfl⟩ ⟨hwu, rfl⟩
    refine ⟨φ j hj1 hj2 v, ⟨fun heq ↦ hwu ?_, rfl⟩, ⟨fun heq ↦ hvw ?_, ?_⟩⟩
    · rw [← hcomm i j hi1 hi2 hj1 hj2 hfar v, ← heq]
    · have h1 : φ j hj1 hj2 (φ j hj1 hj2 v) = φ j hj1 hj2 (φ j hj1 hj2 (φ i hi1 hi2 v)) :=
        congrArg (φ j hj1 hj2) heq
      rw [W.involutive, W.involutive] at h1; exact h1
    · exact hcomm i j hi1 hi2 hj1 hj2 hfar v
  · intro i hi1 hi2 u v huv
    rw [dualEquivToGraph_prefixEdges_reachable_iff,
      dualIntervalRel_iff_exists_dualWord φ le_rfl hi2] at huv
    obtain ⟨ls, hls, hcnt, hEq⟩ := hpref i hi1 hi2 huv
    by_cases hmem : i ∈ ls
    · obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
      have hcnt' : l₁.count i + (1 + l₂.count i) ≤ 1 := by
        simpa [List.count_append, List.count_cons_self, Nat.add_comm] using hcnt
      have hl1 : ∀ k ∈ l₁, 1 ≤ k ∧ k < i := fun k hk ↦ by
        have ⟨h1, h2⟩ := hls k (List.mem_append_left _ hk)
        exact ⟨h1, lt_of_le_of_ne h2 fun heq ↦ by
          have : 0 < l₁.count i := List.count_pos_iff.mpr (heq ▸ hk); omega⟩
      have hl2 : ∀ k ∈ l₂, 1 ≤ k ∧ k < i := fun k hk ↦ by
        have ⟨h1, h2⟩ := hls k (List.mem_append_right _ (List.mem_cons_of_mem _ hk))
        exact ⟨h1, lt_of_le_of_ne h2 fun heq ↦ by
          have : 0 < l₂.count i := List.count_pos_iff.mpr (heq ▸ hk); omega⟩
      set x := dualWord φ l₁ u
      have hvx : dualWord φ l₂ (φ i hi1 hi2 x) = v := by
        simpa only [dualWord_append, dualWord_cons, dite_eq_left (⟨hi1, hi2⟩ : 1 ≤ i ∧ i + 1 < n),
          x] using hEq
      have hux := lowerEdges_reachable_of_dualWord des φ W.involutive hi2 l₁ hl1 u
      have hyv :=
        hvx ▸ lowerEdges_reachable_of_dualWord des φ W.involutive hi2 l₂ hl2 (φ i hi1 hi2 x)
      by_cases hfix : x = φ i hi1 hi2 x
      · exact Or.inl (hux.trans (by rwa [← hfix] at hyv))
      · exact Or.inr ⟨x, φ i hi1 hi2 x, hux, ⟨hfix, rfl⟩, hyv⟩
    · refine Or.inl (hEq ▸ lowerEdges_reachable_of_dualWord des φ W.involutive hi2 ls
        (fun k hk ↦ ⟨(hls k hk).1, lt_of_le_of_ne (hls k hk).2 fun heq ↦ hmem (heq ▸ hk)⟩) u)

/-- Every abstract dual equivalence `(des, φ)` induces a dual equivalence graph
`dualEquivToGraph des φ hDE.involutive`. -/
theorem IsDualEquivalence.isDualEquivalenceGraph_toGraph [Fintype V]
    {des : V → Finset (Fin (n - 1))} {φ : ∀ i : ℕ, 1 ≤ i → i + 1 < n → V → V}
    (hDE : IsDualEquivalence des φ) :
    IsDualEquivalenceGraph (dualEquivToGraph des φ hDE.involutive) :=
  isDualEquivalenceGraph_dualEquivToGraph_of_weak hDE.toIsWeakDualEquivalence hDE.comm_far
    (fun i hi1 hi2 {_ _} h ↦ hDE.interval_minimal 1 i le_rfl hi1 hi2 h)

end InvolutionToGraph

/-! ### Graph-to-involution direction and mutual-inverse identities -/

section GraphToInvolution

variable {n : ℕ} {V : Type*} [Fintype V]

namespace IsDualEquivalenceGraph

/-- Local descent flip for `hG.degInvolution` (condition (ii) part 1). -/
theorem degInvolution_des_flip {G : SignedColoredGraph n V} (hG : IsDualEquivalenceGraph G)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) {v : V} (hne : hG.degInvolution i hi1 hi2 v ≠ v) :
    (⟨i - 1, by omega⟩ ∈ G.sigDes (hG.degInvolution i hi1 hi2 v) ↔
      ⟨i - 1, by omega⟩ ∉ G.sigDes v) ∧
    (⟨i, by omega⟩ ∈ G.sigDes (hG.degInvolution i hi1 hi2 v) ↔ ⟨i, by omega⟩ ∉ G.sigDes v) := by
  have he : (G.edge i hi1 hi2).Adj v (hG.degInvolution i hi1 hi2 v) :=
    (hG.edge_iff_ne_and_degInvolution_eq hi1 hi2 v _).mpr ⟨hne.symm, rfl⟩
  have ⟨h1, h2, _⟩ := hG.ax2 i hi1 hi2 he
  rw [SignedColoredGraph.sig_eq_neg_iff] at h1 h2
  exact ⟨by tauto, by tauto⟩

/-- Far descent preservation for `hG.degInvolution` (condition (ii) part 2). -/
theorem degInvolution_des_far {G : SignedColoredGraph n V} (hG : IsDualEquivalenceGraph G)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) (v : V) (k : Fin (n - 1))
    (hk : k.1 + 2 < i ∨ i + 1 < k.1) :
    k ∈ G.sigDes (hG.degInvolution i hi1 hi2 v) ↔ k ∈ G.sigDes v := by
  by_cases hfix : hG.degInvolution i hi1 hi2 v = v
  · rw [hfix]
  · have he : (G.edge i hi1 hi2).Adj v (hG.degInvolution i hi1 hi2 v) :=
      (hG.edge_iff_ne_and_degInvolution_eq hi1 hi2 v _).mpr ⟨Ne.symm hfix, rfl⟩
    have hfar := (hG.ax2 i hi1 hi2 he).2.2 k hk
    rw [SignedColoredGraph.sig_eq_iff] at hfar; exact hfar.symm

private theorem degInvolution_adj_double_edge {G : SignedColoredGraph n V}
    (hG : IsDualEquivalenceGraph G) {i : ℕ} (hi2 : 2 ≤ i) (hin : i + 1 < n) {v w : V}
    (h1 : (G.edge (i - 1) (by omega) (by omega)).Adj v w ∨ (G.edge i (by omega) hin).Adj v w)
    (hother_v : ∃ x, (G.edge (i - 1) (by omega) (by omega)).Adj v x)
    (hother_w : ∃ y, (G.edge (i - 1) (by omega) (by omega)).Adj w y)
    (hother_v' : ∃ x, (G.edge i (by omega) hin).Adj v x)
    (hother_w' : ∃ y, (G.edge i (by omega) hin).Adj w y) :
    (G.edge (i - 1) (by omega) (by omega)).Adj v w ∧ (G.edge i (by omega) hin).Adj v w := by
  have hvw_int : (G.intervalEdges (i - 1) i (by omega) hin).Adj v w :=
    (SignedColoredGraph.intervalEdges_adj G (by omega) hin).mpr
      (h1.elim (fun h ↦ ⟨i - 1, le_rfl, by omega, h⟩) (fun h ↦ ⟨i, by omega, le_rfl, h⟩))
  have hne : v ≠ w := (G.intervalEdges (i - 1) i (by omega) hin).ne_of_adj hvw_int
  set C := (G.intervalEdges (i - 1) i (by omega) hin).connectedComponentMk v
  have hvC : v ∈ C.supp := (ConnectedComponent.mem_supp_iff C v).mpr rfl
  have hwC : w ∈ C.supp :=
    (ConnectedComponent.mem_supp_iff C w).mpr (ConnectedComponent.eq.mpr hvw_int.reachable.symm)
  rcases hG.ax4_two i hi2 hin C ⟨⟨v, hvC⟩, ⟨w, hwC⟩, fun h ↦ hne (congrArg Subtype.val h)⟩ with
    ⟨e, he1, he2⟩ | ⟨e, he1, he2⟩
  · exfalso
    have hdeg : ∀ u (huC : u ∈ C.supp),
        (∃ x, (G.edge (i - 1) (by omega) (by omega)).Adj u x) →
        (∃ y, (G.edge i (by omega) hin).Adj u y) → e.symm ⟨u, huC⟩ = 1 :=
      fun u huC ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
        have hxC : x ∈ C.supp := (ConnectedComponent.mem_supp_iff C x).mpr
          ((ConnectedComponent.eq.mpr
            ((SignedColoredGraph.intervalEdges_adj G (by omega) hin).mpr
              ⟨i - 1, le_rfl, by omega, hx⟩).reachable).symm.trans
              ((ConnectedComponent.mem_supp_iff C u).mp huC))
        have hyC : y ∈ C.supp := (ConnectedComponent.mem_supp_iff C y).mpr
          ((ConnectedComponent.eq.mpr
            ((SignedColoredGraph.intervalEdges_adj G (by omega) hin).mpr
              ⟨i, by omega, le_rfl, hy⟩).reachable).symm.trans
              ((ConnectedComponent.mem_supp_iff C u).mp huC))
        have h1' := (he1 (e.symm ⟨u, huC⟩) (e.symm ⟨x, hxC⟩)).mp
          (by simpa [Equiv.apply_symm_apply] using hx)
        have h2' := (he2 (e.symm ⟨u, huC⟩) (e.symm ⟨y, hyC⟩)).mp
          (by simpa [Equiv.apply_symm_apply] using hy)
        rcases h1' with ⟨ha, _⟩ | ⟨ha, _⟩ <;> rcases h2' with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
          simp_all
    have hve := hdeg v hvC hother_v hother_v'
    have hwe := hdeg w hwC hother_w hother_w'
    exact hne (congrArg Subtype.val (e.symm.injective (hve.trans hwe.symm)))
  · obtain ⟨a, ha⟩ := e.surjective ⟨v, hvC⟩; obtain ⟨b, hb⟩ := e.surjective ⟨w, hwC⟩
    have hab : a ≠ b := fun h ↦ hne (congrArg Subtype.val (ha.symm.trans (h ▸ hb)))
    have hA : (G.edge (i - 1) (by omega) (by omega)).Adj v w := by
      have := (he1 a b).mpr hab
      change (G.edge (i - 1) (by omega) (by omega)).Adj (e a).1 (e b).1 at this
      rwa [ha, hb] at this
    have hB : (G.edge i (by omega) hin).Adj v w := by
      have := (he2 a b).mpr hab
      change (G.edge i (by omega) hin).Adj (e a).1 (e b).1 at this
      rwa [ha, hb] at this
    exact ⟨hA, hB⟩

/-- Lower adjacent descent flip equivalence for `hG.degInvolution` (condition (iii) lower). -/
theorem degInvolution_des_pred_ne_iff {G : SignedColoredGraph n V} (hG : IsDualEquivalenceGraph G)
    (i : ℕ) (hi2 : 2 ≤ i) (hin : i + 1 < n) {v : V}
    (hne : hG.degInvolution i (by omega) hin v ≠ v) :
    ((⟨i - 2, by omega⟩ ∈ G.sigDes (hG.degInvolution i (by omega) hin v) ↔
        ⟨i - 2, by omega⟩ ∉ G.sigDes v) ↔
      hG.degInvolution i (by omega) hin v = hG.degInvolution (i - 1) (by omega) (by omega) v) := by
  set w := hG.degInvolution i (by omega) hin v
  have hvw : (G.edge i (by omega) hin).Adj v w :=
    (hG.edge_iff_ne_and_degInvolution_eq (by omega) hin v w).mpr ⟨hne.symm, rfl⟩
  constructor
  · intro hflip
    have hneg : G.sig v ⟨i - 2, by omega⟩ = -G.sig w ⟨i - 2, by omega⟩ :=
      (SignedColoredGraph.sig_eq_neg_iff G v w _ _).mpr (by tauto)
    have hv3 := (hG.ax3 i (by omega) hin hvw).1 hi2 hneg
    have ⟨hw1, _, _⟩ := hG.ax2 i (by omega) hin hvw
    have hidx : (⟨i - 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨i - 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hv_adj : ∃ x, (G.edge (i - 1) (by omega) (by omega)).Adj v x := by
      have := (hG.ax1 (i - 1) (by omega) (by omega) v).1; rw [hidx] at this; exact this.mp hv3
    have hw_adj : ∃ y, (G.edge (i - 1) (by omega) (by omega)).Adj w y := by
      have := (hG.ax1 (i - 1) (by omega) (by omega) w).1; rw [hidx] at this
      exact this.mp (by rw [show G.sig w ⟨i - 2, by omega⟩ = -G.sig v ⟨i - 2, by omega⟩ by
        rw [hneg, neg_neg], hv3, hw1, neg_neg])
    have ⟨h1, _⟩ := hG.degInvolution_adj_double_edge hi2 hin (Or.inr hvw)
      hv_adj hw_adj ⟨w, hvw⟩ ⟨v, hvw.symm⟩
    exact (hG.degInvolution_eq_of_edge (by omega) (by omega) h1).symm
  · intro heq
    have h1 : (G.edge (i - 1) (by omega) (by omega)).Adj v w :=
      (hG.edge_iff_ne_and_degInvolution_eq (by omega) (by omega) v w).mpr ⟨hne.symm, heq.symm⟩
    have hflip := (hG.ax2 (i - 1) (by omega) (by omega) h1).1
    have hidx : (⟨i - 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨i - 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, SignedColoredGraph.sig_eq_neg_iff] at hflip; tauto

/-- Upper adjacent descent flip equivalence for `hG.degInvolution` (condition (iii) upper). -/
theorem degInvolution_des_succ_ne_iff {G : SignedColoredGraph n V} (hG : IsDualEquivalenceGraph G)
    (i : ℕ) (hi1 : 1 ≤ i) (hin : i + 2 < n) {v : V}
    (hne : hG.degInvolution i hi1 (by omega) v ≠ v) :
    ((⟨i + 1, by omega⟩ ∈ G.sigDes (hG.degInvolution i hi1 (by omega) v) ↔
        ⟨i + 1, by omega⟩ ∉ G.sigDes v) ↔
      hG.degInvolution i hi1 (by omega) v = hG.degInvolution (i + 1) (by omega) hin v) := by
  set w := hG.degInvolution i hi1 (by omega) v
  have hvw : (G.edge i hi1 (by omega)).Adj v w :=
    (hG.edge_iff_ne_and_degInvolution_eq hi1 (by omega) v w).mpr ⟨hne.symm, rfl⟩
  constructor
  · intro hflip
    have hneg : G.sig v ⟨i + 1, by omega⟩ = -G.sig w ⟨i + 1, by omega⟩ :=
      (SignedColoredGraph.sig_eq_neg_iff G v w _ _).mpr (by tauto)
    have hv3 := (hG.ax3 i hi1 (by omega) hvw).2 hin hneg
    have ⟨_, hw2, _⟩ := hG.ax2 i hi1 (by omega) hvw
    have hidx : (⟨i + 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨i, by omega⟩ := Fin.ext (by dsimp)
    have hv_adj : ∃ x, (G.edge (i + 1) (by omega) hin).Adj v x := by
      have := (hG.ax1 (i + 1) (by omega) hin v).1; rw [hidx] at this
      exact this.mp (by rw [hv3, neg_neg])
    have hw_adj : ∃ y, (G.edge (i + 1) (by omega) hin).Adj w y := by
      have := (hG.ax1 (i + 1) (by omega) hin w).1; rw [hidx] at this
      exact this.mp (by
        rw [show G.sig w ⟨i + 1, by omega⟩ = -G.sig v ⟨i + 1, by omega⟩ by rw [hneg, neg_neg],
          show G.sig w ⟨i, by omega⟩ = -G.sig v ⟨i, by omega⟩ by rw [hw2, neg_neg],
          hv3, neg_neg])
    have ⟨_, h2⟩ := hG.degInvolution_adj_double_edge (i := i + 1) (by omega) hin (Or.inl hvw)
      ⟨w, hvw⟩ ⟨v, hvw.symm⟩ hv_adj hw_adj
    exact (hG.degInvolution_eq_of_edge (by omega) hin h2).symm
  · intro heq
    have h2 : (G.edge (i + 1) (by omega) hin).Adj v w :=
      (hG.edge_iff_ne_and_degInvolution_eq (by omega) hin v w).mpr ⟨hne.symm, heq.symm⟩
    have hflip := (hG.ax2 (i + 1) (by omega) hin h2).2.1
    rw [SignedColoredGraph.sig_eq_neg_iff] at hflip; tauto

/-- Far commutativity for `hG.degInvolution` (condition (iv)). -/
theorem degInvolution_comm_far {G : SignedColoredGraph n V} (hG : IsDualEquivalenceGraph G)
    (i j : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) (hj1 : 1 ≤ j) (hj2 : j + 1 < n)
    (hfar : i + 3 ≤ j ∨ j + 3 ≤ i) (v : V) :
    hG.degInvolution i hi1 hi2 (hG.degInvolution j hj1 hj2 v) =
      hG.degInvolution j hj1 hj2 (hG.degInvolution i hi1 hi2 v) := by
  have hfix_pres : ∀ a b (ha1 : 1 ≤ a) (ha2 : a + 1 < n) (hb1 : 1 ≤ b) (hb2 : b + 1 < n),
      (a + 3 ≤ b ∨ b + 3 ≤ a) → ∀ x, hG.degInvolution a ha1 ha2 x = x →
        hG.degInvolution a ha1 ha2 (hG.degInvolution b hb1 hb2 x) =
          hG.degInvolution b hb1 hb2 x := fun a b ha1 ha2 hb1 hb2 hab x hx ↦ by
    rw [hG.degInvolution_eq_self_iff, SignedColoredGraph.sig_eq_iff] at hx ⊢
    rw [hG.degInvolution_des_far b hb1 hb2 x ⟨a - 1, by omega⟩ (by dsimp; omega),
      hG.degInvolution_des_far b hb1 hb2 x ⟨a, by omega⟩ (by dsimp; omega)]
    exact hx
  by_cases hi : hG.degInvolution i hi1 hi2 v = v
  · rw [hi, hfix_pres i j hi1 hi2 hj1 hj2 hfar v hi]
  · by_cases hj : hG.degInvolution j hj1 hj2 v = v
    · rw [hj, hfix_pres j i hj1 hj2 hi1 hi2 hfar.symm v hj]
    · have he1 : (G.edge i hi1 hi2).Adj v (hG.degInvolution i hi1 hi2 v) :=
        (hG.edge_iff_ne_and_degInvolution_eq hi1 hi2 v _).mpr ⟨Ne.symm hi, rfl⟩
      have hj' : hG.degInvolution j hj1 hj2 (hG.degInvolution i hi1 hi2 v) ≠
          hG.degInvolution i hi1 hi2 v := fun h ↦ hj (by
        have := hfix_pres j i hj1 hj2 hi1 hi2 hfar.symm (hG.degInvolution i hi1 hi2 v) h
        simpa only [hG.degInvolution_involutive] using this)
      have he2 : (G.edge j hj1 hj2).Adj (hG.degInvolution i hi1 hi2 v)
          (hG.degInvolution j hj1 hj2 (hG.degInvolution i hi1 hi2 v)) :=
        (hG.edge_iff_ne_and_degInvolution_eq hj1 hj2 _ _).mpr ⟨Ne.symm hj', rfl⟩
      obtain ⟨z, hvz, hzu⟩ := hG.ax5 i j hi1 hi2 hj1 hj2 hfar he1 he2
      rw [hG.degInvolution_eq_of_edge hj1 hj2 hvz, hG.degInvolution_eq_of_edge hi1 hi2 hzu]

/-- Reconstructing a graph from `hG.degInvolution` recovers `G` verbatim. -/
@[simp] theorem dualEquivToGraph_degInvolution {G : SignedColoredGraph n V}
    (hG : IsDualEquivalenceGraph G) :
    dualEquivToGraph G.sigDes hG.degInvolution hG.degInvolution_involutive = G := by
  refine SignedColoredGraph.ext (funext fun v ↦ ?_) (by
    funext i hi1 hi2; ext u w
    exact (hG.edge_iff_ne_and_degInvolution_eq hi1 hi2 u w).symm)
  exact SignedColoredGraph.desToSig_sigDes G v

/-- Reachability in `G.allEdges` coincides with `dualEquivRel hG.degInvolution`. -/
theorem allEdges_reachable_iff_dualEquivRel {G : SignedColoredGraph n V}
    (hG : IsDualEquivalenceGraph G) {u v : V} :
    G.allEdges.Reachable u v ↔ dualEquivRel hG.degInvolution u v := by
  conv_lhs => rw [← hG.dualEquivToGraph_degInvolution]
  exact dualEquivToGraph_allEdges_reachable_iff G.sigDes hG.degInvolution
    hG.degInvolution_involutive

/-- Prefix interval minimality (`h = 1`) for `hG.degInvolution`, directly from Axiom 6. -/
theorem degInvolution_prefix_minimal {G : SignedColoredGraph n V} (hG : IsDualEquivalenceGraph G)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) {u v : V}
    (hconn : ∃ ls : List ℕ, (∀ k ∈ ls, 1 ≤ k ∧ k ≤ i) ∧ dualWord hG.degInvolution ls u = v) :
    ∃ ls' : List ℕ, (∀ k ∈ ls', 1 ≤ k ∧ k ≤ i) ∧ ls'.count i ≤ 1 ∧
      dualWord hG.degInvolution ls' u = v := by
  have hlow_word : ∀ {a b : V}, (lowerEdges G i hi2).Reachable a b →
      ∃ ls : List ℕ, (∀ k ∈ ls, 1 ≤ k ∧ k < i) ∧ dualWord hG.degInvolution ls a = b := by
    intro a b ⟨w⟩; induction w with
    | nil => exact ⟨[], by simp, dualWord_nil _ _⟩
    | @cons x y z hxy _ ih =>
      obtain ⟨k, hk1, hki, hadj⟩ := (lowerEdges_adj G hi2).mp hxy
      obtain ⟨ls, hls, hyz⟩ := ih
      have hv : 1 ≤ k ∧ k + 1 < n := ⟨hk1, by omega⟩
      refine ⟨k :: ls, fun m hm ↦ (List.mem_cons.mp hm).elim (fun h ↦ h ▸ ⟨hk1, hki⟩) (hls m), ?_⟩
      simp only [dualWord_cons, dite_eq_left hv, hG.degInvolution_eq_of_edge hk1 (by omega) hadj,
        hyz]
  have hpre : (G.prefixEdges i hi2).Reachable u v := by
    rw [← hG.dualEquivToGraph_degInvolution,
      dualEquivToGraph_prefixEdges_reachable_iff,
      dualIntervalRel_iff_exists_dualWord hG.degInvolution le_rfl hi2]
    exact hconn
  rcases hG.ax6 i hi1 hi2 hpre with hlow | ⟨x, y, hx, hxy, hy⟩
  · obtain ⟨ls, hls, hEq⟩ := hlow_word hlow
    have hnot : i ∉ ls := fun hm ↦ Nat.lt_irrefl i (hls i hm).2
    exact ⟨ls, fun k hk ↦ ⟨(hls k hk).1, (hls k hk).2.le⟩,
      by simp [List.count_eq_zero.mpr hnot], hEq⟩
  · obtain ⟨l₁, hl1, hEq1⟩ := hlow_word hx
    obtain ⟨l₂, hl2, hEq2⟩ := hlow_word hy
    have hnot1 : i ∉ l₁ := fun hm ↦ Nat.lt_irrefl i (hl1 i hm).2
    have hnot2 : i ∉ l₂ := fun hm ↦ Nat.lt_irrefl i (hl2 i hm).2
    refine ⟨l₁ ++ i :: l₂, fun k hk ↦ ?_, ?_, ?_⟩
    · rcases List.mem_append.mp hk with hk | hk
      · exact ⟨(hl1 k hk).1, (hl1 k hk).2.le⟩
      · rcases List.mem_cons.mp hk with rfl | hk
        · exact ⟨hi1, le_rfl⟩
        · exact ⟨(hl2 k hk).1, (hl2 k hk).2.le⟩
    · simp [List.count_append, List.count_cons_self, List.count_eq_zero.mpr hnot1,
        List.count_eq_zero.mpr hnot2]
    · simp only [dualWord_append, hEq1, dualWord_cons,
        dite_eq_left (⟨hi1, hi2⟩ : 1 ≤ i ∧ i + 1 < n),
        hG.degInvolution_eq_of_edge hi1 hi2 hxy, hEq2]

private def threeModelWord : ∀ (m : ℕ), Fin m → Fin m → List (Fin 3)
  | 4, a, b => match a.1, b.1 with
    | 0, 0 => [] | 0, 1 => [0] | 0, 2 => [0, 1] | 0, 3 => [0, 1, 2]
    | 1, 0 => [0] | 1, 1 => [] | 1, 2 => [1] | 1, 3 => [1, 2]
    | 2, 0 => [1, 0] | 2, 1 => [1] | 2, 2 => [] | 2, 3 => [2]
    | 3, 0 => [2, 1, 0] | 3, 1 => [2, 1] | 3, 2 => [2] | _, _ => []
  | 5, a, b => match a.1, b.1 with
    | 0, 0 => [] | 0, 1 => [0] | 0, 2 => [0, 2] | 0, 3 => [0, 2, 0] | 0, 4 => [0, 2, 0, 1]
    | 1, 0 => [0] | 1, 1 => [] | 1, 2 => [2] | 1, 3 => [2, 0] | 1, 4 => [2, 0, 1]
    | 2, 0 => [2, 0] | 2, 1 => [2] | 2, 2 => [] | 2, 3 => [0] | 2, 4 => [0, 1]
    | 3, 0 => [0, 2, 0] | 3, 1 => [0, 2] | 3, 2 => [0] | 3, 3 => [] | 3, 4 => [1]
    | 4, 0 => [1, 0, 2, 0] | 4, 1 => [1, 0, 2] | 4, 2 => [1, 0] | 4, 3 => [1] | _, _ => []
  | 6, a, b => match a.1, b.1 with
    | 0, 0 => [] | 0, 1 => [1] | 0, 2 => [1, 0] | 0, 3 => [1, 2] | 0, 4 => [1, 2, 0]
    | 0, 5 => [1, 2, 0, 1]
    | 1, 0 => [1] | 1, 1 => [] | 1, 2 => [0] | 1, 3 => [2] | 1, 4 => [2, 0] | 1, 5 => [2, 0, 1]
    | 2, 0 => [0, 1] | 2, 1 => [0] | 2, 2 => [] | 2, 3 => [0, 2] | 2, 4 => [2] | 2, 5 => [2, 1]
    | 3, 0 => [2, 1] | 3, 1 => [2] | 3, 2 => [2, 0] | 3, 3 => [] | 3, 4 => [0] | 3, 5 => [0, 1]
    | 4, 0 => [0, 2, 1] | 4, 1 => [0, 2] | 4, 2 => [2] | 4, 3 => [0] | 4, 4 => [] | 4, 5 => [1]
    | 5, 0 => [1, 0, 2, 1] | 5, 1 => [1, 0, 2] | 5, 2 => [1, 2] | 5, 3 => [1, 0] | 5, 4 => [1]
    | _, _ => []
  | _, _, _ => []

private theorem degInvolution_interval_minimal_three {G : SignedColoredGraph n V}
    (hG : IsDualEquivalenceGraph G) (i : ℕ) (hi3 : 3 ≤ i) (hin : i + 1 < n) {u v : V}
    (hconn : ∃ ls : List ℕ, (∀ k ∈ ls, i - 2 ≤ k ∧ k ≤ i) ∧ dualWord hG.degInvolution ls u = v) :
    ∃ ls' : List ℕ, (∀ k ∈ ls', i - 2 ≤ k ∧ k ≤ i) ∧ ls'.count i ≤ 1 ∧
      dualWord hG.degInvolution ls' u = v := by
  have hreach : (G.intervalEdges (i - 2) i (by omega) hin).Reachable u v := by
    rw [← hG.dualEquivToGraph_degInvolution,
      dualEquivToGraph_intervalEdges_reachable_iff,
      dualIntervalRel_iff_exists_dualWord hG.degInvolution (by omega) hin]
    exact hconn
  by_cases huv : u = v
  · exact ⟨[], by simp, by simp, by rw [dualWord_nil, huv]⟩
  · set C := (G.intervalEdges (i - 2) i (by omega) hin).connectedComponentMk u
    have huC : u ∈ C.supp := (ConnectedComponent.mem_supp_iff C u).mpr rfl
    have hvC : v ∈ C.supp := (ConnectedComponent.mem_supp_iff C v).mpr
      (ConnectedComponent.eq.mpr hreach.symm)
    have hstep_list : ∀ (m : ℕ) (e : Fin m ≃ C.supp) (f1 f2 f3 : Fin m → Fin m),
        (∀ a, hG.degInvolution (i - 2) (by omega) (by omega) (e a).1 = (e (f1 a)).1) →
        (∀ a, hG.degInvolution (i - 1) (by omega) (by omega) (e a).1 = (e (f2 a)).1) →
        (∀ a, hG.degInvolution i (by omega) hin (e a).1 = (e (f3 a)).1) →
        ∀ (a b : Fin m) (w : List (Fin 3)),
          w.count 2 ≤ 1 →
          w.foldl (fun x c ↦ match c with | 0 => f1 x | 1 => f2 x | 2 => f3 x) a = b →
          ∃ ls' : List ℕ, (∀ k ∈ ls', i - 2 ≤ k ∧ k ≤ i) ∧ ls'.count i ≤ 1 ∧
            dualWord hG.degInvolution ls' (e a).1 = (e b).1 := by
      intro m e f1 f2 f3 h1 h2 h3 a b w hcw hfold
      let enc : Fin 3 → ℕ := fun c ↦ match c with | 0 => i - 2 | 1 => i - 1 | 2 => i
      refine ⟨w.map enc, ?_, ?_, ?_⟩
      · intro k hk; obtain ⟨c, _, rfl⟩ := List.mem_map.mp hk
        fin_cases c
        · dsimp [enc]; omega
        · dsimp [enc]; omega
        · dsimp [enc]; omega
      · have hcnt_eq : (w.map enc).count i = w.count 2 := by
          clear hfold hcw; induction w with
          | nil => rfl
          | cons c ws ih =>
            fin_cases c
            · simp only [List.map_cons, enc, List.count_cons, ih]
              rw [beq_eq_false_iff_ne.mpr (by omega), beq_eq_false_iff_ne.mpr (by decide)]
            · simp only [List.map_cons, enc, List.count_cons, ih]
              rw [beq_eq_false_iff_ne.mpr (by omega), beq_eq_false_iff_ne.mpr (by decide)]
            · simp only [List.map_cons, enc, List.count_cons, ih, beq_self_eq_true, ite_true]
              rfl
        omega
      · have heval : ∀ (ws : List (Fin 3)) (x : Fin m),
            dualWord hG.degInvolution (ws.map enc) (e x).1 =
              (e (ws.foldl (fun y c ↦ match c with | 0 => f1 y | 1 => f2 y | 2 => f3 y) x)).1 := by
          intro ws; induction ws with
          | nil => intro x; simp [dualWord_nil]
          | cons c ws ih =>
            intro x; fin_cases c
            · simp only [List.map_cons, enc, dualWord_cons,
                dite_eq_left (⟨by omega, by omega⟩ : 1 ≤ i - 2 ∧ (i - 2) + 1 < n), h1,
                List.foldl_cons]; exact ih (f1 x)
            · simp only [List.map_cons, enc, dualWord_cons,
                dite_eq_left (⟨by omega, by omega⟩ : 1 ≤ i - 1 ∧ (i - 1) + 1 < n), h2,
                List.foldl_cons]; exact ih (f2 x)
            · simp only [List.map_cons, enc, dualWord_cons,
                dite_eq_left (⟨by omega, hin⟩ : 1 ≤ i ∧ i + 1 < n), h3,
                List.foldl_cons]; exact ih (f3 x)
        rw [heval, hfold]
    have hdeg_of_adj : ∀ {m : ℕ} (e : Fin m ≃ C.supp) {k : ℕ} (hk1 : i - 2 ≤ k) (hk2 : k ≤ i)
        (f : Fin m → Fin m),
        (∀ a b, ((G.edge k (by omega) (by omega)).induce C.supp).Adj (e a) (e b) ↔
          a ≠ b ∧ f a = b) →
        ∀ a, hG.degInvolution k (by omega) (by omega) (e a).1 = (e (f a)).1 := by
      intro m e k hk1 hk2 f hadj a
      by_cases hfix : f a = a
      · rw [hfix]
        refine hG.degInvolution_eq_self_of_not_edge (by omega) (by omega) fun z hz ↦ ?_
        have hzC : z ∈ C.supp := (ConnectedComponent.mem_supp_iff C z).mpr
          (ConnectedComponent.eq.mpr
            (((ConnectedComponent.eq.mp ((ConnectedComponent.mem_supp_iff C (e a).1).mp (e a).2))
              |>.symm.trans (SimpleGraph.Adj.reachable
                ((SignedColoredGraph.intervalEdges_adj G (by omega) hin).mpr
                  ⟨k, hk1, hk2, hz⟩))).symm))
        obtain ⟨b, hb⟩ := e.surjective ⟨z, hzC⟩
        have h1 : ((G.edge k (by omega) (by omega)).induce C.supp).Adj (e a) (e b) := by
          change (G.edge k (by omega) (by omega)).Adj (e a).1 (e b).1; rw [hb]; exact hz
        have ⟨hne, hfab⟩ := (hadj a b).mp h1; exact hne (hfix.symm.trans hfab)
      · have h1 : ((G.edge k (by omega) (by omega)).induce C.supp).Adj (e a) (e (f a)) :=
          (hadj a (f a)).mpr ⟨Ne.symm hfix, rfl⟩
        exact hG.degInvolution_eq_of_edge (by omega) (by omega) h1
    rcases hG.ax4_three i hi3 hin C ⟨⟨u, huC⟩, ⟨v, hvC⟩, fun h ↦ huv (congrArg Subtype.val h)⟩
      with ⟨e, he1, he2, he3⟩ | ⟨e, he1, he2, he3⟩ | ⟨e, he1, he2, he3⟩
    · obtain ⟨a, ha⟩ := e.surjective ⟨u, huC⟩; obtain ⟨b, hb⟩ := e.surjective ⟨v, hvC⟩
      have hu' : (e a).1 = u := congrArg Subtype.val ha
      have hv' : (e b).1 = v := congrArg Subtype.val hb
      rw [← hu', ← hv']
      exact hstep_list 4 e ![1, 0, 2, 3] ![0, 2, 1, 3] ![0, 1, 3, 2]
        (hdeg_of_adj e le_rfl (by omega) _
          fun x y ↦ (he1 x y).trans (by fin_cases x <;> fin_cases y <;> decide))
        (hdeg_of_adj e (by omega) (by omega) _
          fun x y ↦ (he2 x y).trans (by fin_cases x <;> fin_cases y <;> decide))
        (hdeg_of_adj e (by omega) le_rfl _
          fun x y ↦ (he3 x y).trans (by fin_cases x <;> fin_cases y <;> decide))
        a b (threeModelWord 4 a b) (by fin_cases a <;> fin_cases b <;> decide)
        (by fin_cases a <;> fin_cases b <;> decide)
    · obtain ⟨a, ha⟩ := e.surjective ⟨u, huC⟩; obtain ⟨b, hb⟩ := e.surjective ⟨v, hvC⟩
      have hu' : (e a).1 = u := congrArg Subtype.val ha
      have hv' : (e b).1 = v := congrArg Subtype.val hb
      rw [← hu', ← hv']
      exact hstep_list 5 e ![1, 0, 3, 2, 4] ![1, 0, 2, 4, 3] ![0, 2, 1, 4, 3]
        (hdeg_of_adj e le_rfl (by omega) _
          fun x y ↦ (he1 x y).trans (by fin_cases x <;> fin_cases y <;> decide))
        (hdeg_of_adj e (by omega) (by omega) _
          fun x y ↦ (he2 x y).trans (by fin_cases x <;> fin_cases y <;> decide))
        (hdeg_of_adj e (by omega) le_rfl _
          fun x y ↦ (he3 x y).trans (by fin_cases x <;> fin_cases y <;> decide))
        a b (threeModelWord 5 a b) (by fin_cases a <;> fin_cases b <;> decide)
        (by fin_cases a <;> fin_cases b <;> decide)
    · obtain ⟨a, ha⟩ := e.surjective ⟨u, huC⟩; obtain ⟨b, hb⟩ := e.surjective ⟨v, hvC⟩
      have hu' : (e a).1 = u := congrArg Subtype.val ha
      have hv' : (e b).1 = v := congrArg Subtype.val hb
      rw [← hu', ← hv']
      exact hstep_list 6 e ![0, 2, 1, 4, 3, 5] ![1, 0, 2, 3, 5, 4] ![0, 3, 4, 1, 2, 5]
        (hdeg_of_adj e le_rfl (by omega) _
          fun x y ↦ (he1 x y).trans (by fin_cases x <;> fin_cases y <;> decide))
        (hdeg_of_adj e (by omega) (by omega) _
          fun x y ↦ (he2 x y).trans (by fin_cases x <;> fin_cases y <;> decide))
        (hdeg_of_adj e (by omega) le_rfl _
          fun x y ↦ (he3 x y).trans (by fin_cases x <;> fin_cases y <;> decide))
        a b (threeModelWord 6 a b) (by fin_cases a <;> fin_cases b <;> decide)
        (by fin_cases a <;> fin_cases b <;> decide)

/-- Every dual equivalence graph yields a weak dual equivalence via its induced involutions
`hG.degInvolution`. -/
theorem isWeakDualEquivalence_degInvolution {G : SignedColoredGraph n V}
    (hG : IsDualEquivalenceGraph G) :
    IsWeakDualEquivalence G.sigDes hG.degInvolution where
  involutive := hG.degInvolution_involutive
  fix_iff i hi1 hi2 v := by
    rw [hG.degInvolution_eq_self_iff, SignedColoredGraph.sig_eq_iff]
  des_flip := hG.degInvolution_des_flip
  des_far := hG.degInvolution_des_far
  des_pred_ne_iff := hG.degInvolution_des_pred_ne_iff
  des_succ_ne_iff := hG.degInvolution_des_succ_ne_iff
  interval_minimal_three := hG.degInvolution_interval_minimal_three

private theorem dualWord_eq_of_component {G : SignedColoredGraph n V}
    (hG : IsDualEquivalenceGraph G) (C : G.allEdges.ConnectedComponent)
    [DecidablePred (· ∈ C.supp)] (ls : List ℕ) (x : C.supp) :
    (dualWord (hG.restrictComponent C).degInvolution ls x).1 =
      dualWord hG.degInvolution ls x.1 := by
  induction ls generalizing x with
  | nil => simp [dualWord_nil]
  | cons k ls ih =>
    simp only [dualWord_cons]; split_ifs with h
    · rw [ih]; congr 1
      by_cases hfix : hG.degInvolution k h.1 h.2 x.1 = x.1
      · have hno : ∀ w : C.supp, ¬ ((G.restrictSubgraph (· ∈ C.supp)).edge k h.1 h.2).Adj x w :=
          fun w hw ↦ by
            have hw' : (G.edge k h.1 h.2).Adj x.1 w.1 :=
              (SignedColoredGraph.restrictSubgraph_edge_adj G _ k h.1 h.2 x w).mp hw
            have := hG.degInvolution_eq_of_edge h.1 h.2 hw'
            exact ((G.edge k h.1 h.2).ne_of_adj hw') (hfix.symm.trans this)
        rw [(hG.restrictComponent C).degInvolution_eq_self_of_not_edge h.1 h.2 hno, hfix]
      · have he : (G.edge k h.1 h.2).Adj x.1 (hG.degInvolution k h.1 h.2 x.1) :=
          (hG.edge_iff_ne_and_degInvolution_eq h.1 h.2 x.1 _).mpr ⟨Ne.symm hfix, rfl⟩
        have hyC : hG.degInvolution k h.1 h.2 x.1 ∈ C.supp := by
          rw [ConnectedComponent.mem_supp_iff]
          exact (ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable
            ((SignedColoredGraph.allEdges_adj G).mpr ⟨k, h.1, h.2, he⟩))).symm.trans
              ((ConnectedComponent.mem_supp_iff C x.1).mp x.2)
        have heC : ((G.restrictSubgraph (· ∈ C.supp)).edge k h.1 h.2).Adj x
            ⟨hG.degInvolution k h.1 h.2 x.1, hyC⟩ :=
          (SignedColoredGraph.restrictSubgraph_edge_adj G _ k h.1 h.2 x _).mpr he
        exact congrArg Subtype.val ((hG.restrictComponent C).degInvolution_eq_of_edge h.1 h.2 heC)
    · exact ih x

private theorem dualWord_std_eq_sytDualWord {μ : Nat.Partition n}
    (ls : List ℕ) (T : StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    dualWord (isDualEquivalenceGraph_stdDualEquivGraph μ).degInvolution ls T =
      sytDualWord ls T := by
  have hcard : (YoungDiagram.ofPartition μ).card = n := YoungDiagram.card_ofPartition μ
  have hdeg : ∀ k (hk1 : 1 ≤ k) (hk2 : k + 1 < n) (U),
      (isDualEquivalenceGraph_stdDualEquivGraph μ).degInvolution k hk1 hk2 U =
        sytDualEquiv k hk1 (by omega) U := fun k hk1 hk2 U ↦ by
    by_cases hfix : U = sytDualEquiv k hk1 (by omega) U
    · rw [← hfix]
      exact (isDualEquivalenceGraph_stdDualEquivGraph μ).degInvolution_eq_self_of_not_edge hk1 hk2
        fun W hW ↦ by
          obtain ⟨hne, hEq⟩ := (stdDualEquivGraph_edge_adj μ k hk1 hk2 U W).mp hW
          exact hne (hfix.trans hEq)
    · exact (isDualEquivalenceGraph_stdDualEquivGraph μ).degInvolution_eq_of_edge hk1 hk2
        ((stdDualEquivGraph_edge_adj μ k hk1 hk2 U _).mpr ⟨hfix, rfl⟩)
  induction ls generalizing T with
  | nil => rw [dualWord_nil, sytDualWord_nil]
  | cons k ls ih =>
    simp only [dualWord_cons, sytDualWord_cons]
    by_cases h : 1 ≤ k ∧ k + 1 < n
    · have h' : 1 ≤ k ∧ k + 1 < (YoungDiagram.ofPartition μ).card := ⟨h.1, by omega⟩
      simp only [dite_eq_left h, dite_eq_left h', hdeg k h.1 h.2 T]; exact ih _
    · have h' : ¬ (1 ≤ k ∧ k + 1 < (YoungDiagram.ofPartition μ).card) := by omega
      simp only [dite_eq_right h, dite_eq_right h']; exact ih T

/-- **Full reverse direction of `thm:de-involution-graph-equiv` (parameterized by componentwise
classification)**: once every connected component of `G` is isomorphic to some standard graph
`stdDualEquivGraph μ`, the induced involutions `hG.degInvolution` form a full
`IsDualEquivalence` (including arbitrary-interval minimality `(v)`). -/
theorem isDualEquivalence_degInvolution_of_classified {G : SignedColoredGraph n V}
    (hG : IsDualEquivalenceGraph G)
    (hclass : ∀ C : G.allEdges.ConnectedComponent,
      ∃ μ : Nat.Partition n,
        Nonempty (SignedColoredGraphIso (G.restrictSubgraph (· ∈ C.supp)) (stdDualEquivGraph μ))) :
    IsDualEquivalence G.sigDes hG.degInvolution where
  involutive := hG.degInvolution_involutive
  fix_iff i hi1 hi2 v := by rw [hG.degInvolution_eq_self_iff, SignedColoredGraph.sig_eq_iff]
  des_flip := hG.degInvolution_des_flip
  des_far := hG.degInvolution_des_far
  des_pred_ne_iff := hG.degInvolution_des_pred_ne_iff
  des_succ_ne_iff := hG.degInvolution_des_succ_ne_iff
  comm_far := hG.degInvolution_comm_far
  interval_minimal h i hh hhi hi {u v} hconn := by
    classical
    obtain ⟨ls, hls, hEq⟩ := hconn
    set C := G.allEdges.connectedComponentMk u
    have huC : u ∈ C.supp := (ConnectedComponent.mem_supp_iff C u).mpr rfl
    have hvC : v ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq,
        hG.allEdges_reachable_iff_dualEquivRel]
      exact (dualEquivRel_equivalence hG.degInvolution_involutive).symm
        ((dualEquivRel_iff_exists_dualWord hG.degInvolution).mpr ⟨ls, hEq⟩)
    obtain ⟨μ, ⟨φ⟩⟩ := hclass C
    have hC := hG.restrictComponent C
    have hS := isDualEquivalenceGraph_stdDualEquivGraph μ
    have hmap : ∀ ws (x : C.supp),
        φ (dualWord hC.degInvolution ws x) = dualWord hS.degInvolution ws (φ x) := by
      intro ws; induction ws with
      | nil => intro x; simp [dualWord_nil]
      | cons k ws ih =>
        intro x; simp only [dualWord_cons]; split_ifs with hk
        · rw [ih, hC.map_degInvolution hS φ k hk.1 hk.2 x]
        · exact ih x
    have hEqC : dualWord hC.degInvolution ls ⟨u, huC⟩ = ⟨v, hvC⟩ :=
      Subtype.ext ((dualWord_eq_of_component hG C ls ⟨u, huC⟩).trans hEq)
    have hEqS : sytDualWord ls (φ ⟨u, huC⟩) = φ ⟨v, hvC⟩ := by
      rw [← dualWord_std_eq_sytDualWord, ← hmap, hEqC]
    have hcard : (YoungDiagram.ofPartition μ).card = n := YoungDiagram.card_ofPartition μ
    obtain ⟨ls', hls', hcnt, hEqS'⟩ :=
      sytDualEquiv_interval_minimal hh hhi (by omega) ⟨ls, hls, hEqS⟩
    refine ⟨ls', hls', hcnt, ?_⟩
    rw [← dualWord_std_eq_sytDualWord, ← hmap] at hEqS'
    have hEqC' : dualWord hC.degInvolution ls' ⟨u, huC⟩ = ⟨v, hvC⟩ := φ.toEquiv.injective hEqS'
    exact (dualWord_eq_of_component hG C ls' ⟨u, huC⟩).symm.trans (congrArg Subtype.val hEqC')

end IsDualEquivalenceGraph

/-- Extracting `degInvolution` from `dualEquivToGraph` recovers the original involutions `φ`. -/
@[simp] theorem IsDualEquivalence.degInvolution_toGraph
    {des : V → Finset (Fin (n - 1))} {φ : ∀ i : ℕ, 1 ≤ i → i + 1 < n → V → V}
    (hDE : IsDualEquivalence des φ) (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n) (v : V) :
    hDE.isDualEquivalenceGraph_toGraph.degInvolution i hi1 hi2 v = φ i hi1 hi2 v := by
  by_cases hfix : v = φ i hi1 hi2 v
  · rw [← hfix]
    exact hDE.isDualEquivalenceGraph_toGraph.degInvolution_eq_self_of_not_edge hi1 hi2
      fun w ⟨hne, hEq⟩ ↦ hne (hfix.trans hEq)
  · exact hDE.isDualEquivalenceGraph_toGraph.degInvolution_eq_of_edge hi1 hi2 ⟨hfix, rfl⟩

/-- **Remark `rmk:de-minimal-two-cases` (reverse lift)**: once the associated dual equivalence graph
is componentwise classified, a weak dual equivalence with far commutativity and `h = 1` prefix
minimality automatically satisfies full interval minimality `IsDualEquivalence`. -/
theorem IsWeakDualEquivalence.isDualEquivalence_of_classified
    {des : V → Finset (Fin (n - 1))} {φ : ∀ i : ℕ, 1 ≤ i → i + 1 < n → V → V}
    (W : IsWeakDualEquivalence des φ)
    (hcomm : ∀ i j (hi1 : 1 ≤ i) (hi2 : i + 1 < n) (hj1 : 1 ≤ j) (hj2 : j + 1 < n),
      (i + 3 ≤ j ∨ j + 3 ≤ i) → ∀ v, φ i hi1 hi2 (φ j hj1 hj2 v) = φ j hj1 hj2 (φ i hi1 hi2 v))
    (hpref : ∀ i (_ : 1 ≤ i) (_ : i + 1 < n) {u v : V},
      (∃ ls : List ℕ, (∀ k ∈ ls, 1 ≤ k ∧ k ≤ i) ∧ dualWord φ ls u = v) →
      ∃ ls' : List ℕ, (∀ k ∈ ls', 1 ≤ k ∧ k ≤ i) ∧ ls'.count i ≤ 1 ∧ dualWord φ ls' u = v)
    (hclass : ∀ C : (dualEquivToGraph des φ W.involutive).allEdges.ConnectedComponent,
      ∃ μ : Nat.Partition n,
        Nonempty (SignedColoredGraphIso
          ((dualEquivToGraph des φ W.involutive).restrictSubgraph (· ∈ C.supp))
          (stdDualEquivGraph μ))) :
    IsDualEquivalence des φ := by
  have hG := isDualEquivalenceGraph_dualEquivToGraph_of_weak W hcomm hpref
  have hDE := hG.isDualEquivalence_degInvolution_of_classified hclass
  have hdeg : ∀ i (hi1 : 1 ≤ i) (hi2 : i + 1 < n) v, hG.degInvolution i hi1 hi2 v = φ i hi1 hi2 v :=
    fun i hi1 hi2 v ↦ by
      by_cases hfix : v = φ i hi1 hi2 v
      · rw [← hfix]
        exact hG.degInvolution_eq_self_of_not_edge hi1 hi2 fun w ⟨hne, hEq⟩ ↦ hne (hfix.trans hEq)
      · exact hG.degInvolution_eq_of_edge hi1 hi2 ⟨hfix, rfl⟩
  have hdes : (dualEquivToGraph des φ W.involutive).sigDes = des :=
    funext (dualEquivToGraph_sigDes des φ W.involutive)
  have hφ : hG.degInvolution = φ := by funext i hi1 hi2 v; exact hdeg i hi1 hi2 v
  rwa [hdes, hφ] at hDE

end GraphToInvolution

/-! ### Non-vacuity witness -/

section Witnesses

/-- Non-vacuity witness: Haiman's dual equivalence on the nontrivial group `Equiv.Perm (Fin 3)`
induces a dual equivalence graph via `IsDualEquivalence.isDualEquivalenceGraph_toGraph` whose
extracted involutions recover `permDualEquiv`. -/
theorem involutionGraph_nontrivial_witness :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      IsDualEquivalenceGraph
        (dualEquivToGraph (n := 3) (permInvDesFin (n := 3))
          (fun i hi1 hi2 ↦ permDualEquiv i hi1 hi2)
          (isDualEquivalence_permDualEquiv 3).involutive) ∧
      ∀ w : Equiv.Perm (Fin 3),
        (isDualEquivalence_permDualEquiv 3).isDualEquivalenceGraph_toGraph.degInvolution
          1 (by decide) (by decide) w = permDualEquiv 1 (by decide) (by decide) w :=
  ⟨inferInstance, (isDualEquivalence_permDualEquiv 3).isDualEquivalenceGraph_toGraph,
    fun w ↦ (isDualEquivalence_permDualEquiv 3).degInvolution_toGraph 1 (by decide) (by decide) w⟩

end Witnesses

end DualEquivalence
