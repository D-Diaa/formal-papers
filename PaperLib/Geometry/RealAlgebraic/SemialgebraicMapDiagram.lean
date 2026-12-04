/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RealAlgebraic.Dimension
public import PaperLib.Geometry.RealAlgebraic.SemialgebraicDiagram
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Semialgebraic Map Diagram Complexity, Dimension Links, and Geometric Witnesses

Extends `PaperLib.Geometry.RealAlgebraic.SemialgebraicDiagram` to graphs of semialgebraic
maps $(\mathbb{R}^n \to \mathbb{R}^m)$, lower bounds from topological dimension and frontiers,
and exact two-dimensional complexity witnesses:

- **Graph diagram complexity** (`RealAlgebraic.semialgebraicMapDiagram`,
  `RealAlgebraic.isSemialgebraic_appendEquiv_graphOn_iff`,
  `RealAlgebraic.exists_rep_graph_of_isSemialgebraicMap`): embeds the graph of
  $f : \mathbb{R}^n \to \mathbb{R}^m$ into $\mathbb{R}^{n + m}$ via `Fin.appendEquiv`, bridges
  with `TauCeti.IsSemialgebraicMap`, and bounds graph diagram complexity for polynomial maps,
  constant maps, the identity, and negation.
- **Zero-complexity classification and dimension lower bounds**
  (`RealAlgebraic.semialgebraicK1_eq_zero_iff`, `RealAlgebraic.semialgebraicK2_eq_zero_iff`,
  `RealAlgebraic.semialgebraicDiagram_eq_zero_iff`,
  `RealAlgebraic.two_le_semialgebraicDiagram_of_nonempty_of_semialgebraicDim_lt`,
  `RealAlgebraic.two_le_semialgebraicDiagram_frontier`,
  `RealAlgebraic.one_le_semialgebraicMapDiagram`, `RealAlgebraic.two_le_semialgebraicMapDiagram`):
  characterizes $k_1(S) = 0$ and $k_2(S) = 0$, deduces $\mathrm{diagram}(S) \ge 2$ for nonempty
  lower-dimensional sets and nonempty frontiers, and proves $\mathrm{diagram}(\Gamma_f) \ge 2$ for
  every semialgebraic map into $\mathbb{R}^m$ ($m \ge 1$).
- **Two-dimensional geometric witnesses** (`RealAlgebraic.semialgebraicDiagram_hyperplane_fin_two`,
  `RealAlgebraic.semialgebraicDiagram_halfSpace_fin_two`,
  `RealAlgebraic.semialgebraicDiagram_unitCircle_fin_two`): exact values of
  $(k_1, k_2, \mathrm{diagram})$ for a coordinate hyperplane $(1, 1, 2)$, an open half-space
  $(2, 1, 3)$, and the unit circle $(1, 2, 3)$ in $\mathbb{R}^2$.
-/

public section

open MvPolynomial Set

namespace RealAlgebraic

/-! ### 1. Graph Diagram Complexity of Semialgebraic Maps -/

/-- Semialgebraic diagram complexity of the graph of a map `f : (Fin n → ℝ) → Fin m → ℝ`,
embedded into `Fin (n + m) → ℝ` via `Fin.appendEquiv n m`. -/
@[expose]
noncomputable def semialgebraicMapDiagram {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ)) : ℕ :=
  semialgebraicDiagram (Fin.appendEquiv n m '' Set.univ.graphOn f)

theorem semialgebraicMapDiagram_def (n m : ℕ) :
    (semialgebraicMapDiagram (n := n) (m := m)) =
      fun f ↦ semialgebraicDiagram (Fin.appendEquiv n m '' Set.univ.graphOn f) :=
  rfl

@[simp]
theorem semialgebraicMapDiagram_apply {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ)) :
    semialgebraicMapDiagram f = semialgebraicDiagram (Fin.appendEquiv n m '' Set.univ.graphOn f) :=
  rfl

/-- Bridges the `Fin.appendEquiv` graph encoding in `Fin (n + m) → ℝ` with the `Sum` graph encoding
used by `TauCeti.IsSemialgebraicOn` and `TauCeti.IsSemialgebraicMap`. -/
theorem isSemialgebraic_appendEquiv_graphOn_iff {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ))
    (s : Set (Fin n → ℝ)) :
    TauCeti.IsSemialgebraic (Fin.appendEquiv n m '' s.graphOn f) ↔
      TauCeti.IsSemialgebraic (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) ℝ ⁻¹' s.graphOn f) := by
  have hset : Fin.appendEquiv n m '' s.graphOn f =
      (fun z : Fin (n + m) → ℝ ↦ z ∘ finSumFinEquiv) ⁻¹'
        (Equiv.sumArrowEquivProdArrow (Fin n) (Fin m) ℝ ⁻¹' s.graphOn f) := by
    ext z
    rw [Equiv.image_eq_preimage_symm, mem_preimage, mem_preimage, mem_preimage, mem_graphOn,
      mem_graphOn]
    rfl
  rw [hset]
  exact TauCeti.isSemialgebraic_preimage_comp_equiv (finSumFinEquiv : Fin n ⊕ Fin m ≃ Fin (n + m))

/-- Every semialgebraic map admits a `SemialgebraicRep (n + m)` realizing its graph. -/
theorem exists_rep_graph_of_isSemialgebraicMap {n m : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ)}
    (hf : TauCeti.IsSemialgebraicMap f) :
    ∃ r : SemialgebraicRep (n + m),
      SemialgebraicRep.toSet r = Fin.appendEquiv n m '' Set.univ.graphOn f :=
  exists_rep_of_isSemialgebraic
    ((isSemialgebraic_appendEquiv_graphOn_iff f univ).2 (TauCeti.isSemialgebraicMap_def.mp hf))

private lemma totalDegree_sum_fin_le {b : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin b) ℝ) (d : ℕ) (hg : ∀ i ∈ s, (g i).totalDegree ≤ d) :
    (∑ i ∈ s, g i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hg i (Finset.mem_insert_self i s))
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)))

theorem semialgebraicMapDiagram_eval_le {n m : ℕ} (p : Fin m → MvPolynomial (Fin n) ℝ) :
    semialgebraicMapDiagram (fun x j ↦ MvPolynomial.eval x (p j)) ≤
      1 + 2 * (Finset.univ.sup fun j ↦ max 1 (p j).totalDegree) := by
  let P : MvPolynomial (Fin (n + m)) ℝ :=
    ∑ j : Fin m, (X (Fin.natAdd n j) - rename (Fin.castAdd m) (p j)) ^ 2
  have hgraph : Fin.appendEquiv n m '' Set.univ.graphOn (fun x j ↦ MvPolynomial.eval x (p j)) =
      {z : Fin (n + m) → ℝ | MvPolynomial.eval z P = 0} := by
    ext z
    rw [Equiv.image_eq_preimage_symm, mem_preimage, mem_graphOn]
    simp only [P, mem_univ, true_and, mem_ofPred_eq, map_sum, map_pow, map_sub, eval_X,
      eval_rename]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
    simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, sub_eq_zero]
    constructor
    · intro h j
      exact congrFun h.symm j
    · intro h
      ext j
      exact (h j).symm
  have hPdeg : P.totalDegree ≤ 2 * (Finset.univ.sup fun j ↦ max 1 (p j).totalDegree) := by
    refine totalDegree_sum_fin_le Finset.univ _ _ fun j _ ↦ ?_
    have hsub : (X (Fin.natAdd n j) - rename (Fin.castAdd m) (p j) :
        MvPolynomial (Fin (n + m)) ℝ).totalDegree ≤ max 1 (p j).totalDegree :=
      (MvPolynomial.totalDegree_sub _ _).trans
        (max_le ((MvPolynomial.totalDegree_X (Fin.natAdd n j)).trans_le (le_max_left 1 _))
          ((MvPolynomial.totalDegree_rename_le _ _).trans (le_max_right 1 _)))
    have hsup : max 1 (p j).totalDegree ≤ Finset.univ.sup fun i ↦ max 1 (p i).totalDegree :=
      Finset.le_sup (f := fun i ↦ max 1 (p i).totalDegree) (Finset.mem_univ j)
    exact (MvPolynomial.totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 (hsub.trans hsup))
  rw [semialgebraicMapDiagram_apply, hgraph]
  exact (semialgebraicDiagram_zeroLocus_le P).trans (Nat.add_le_add_left hPdeg 1)

theorem semialgebraicMapDiagram_const_le {n m : ℕ} (c : Fin m → ℝ) :
    semialgebraicMapDiagram (fun _ : Fin n → ℝ ↦ c) ≤ 3 := by
  have h : (fun (_ : Fin n → ℝ) (j : Fin m) ↦ c j) =
      fun x j ↦ MvPolynomial.eval x (C (c j)) := by
    ext x j; simp
  rw [h]
  refine (semialgebraicMapDiagram_eval_le fun j ↦ C (c j)).trans ?_
  have hsup : (Finset.univ.sup fun j : Fin m ↦
      max 1 (C (c j) : MvPolynomial (Fin n) ℝ).totalDegree) ≤ 1 :=
    Finset.sup_le fun j _ ↦ by simp
  omega

theorem semialgebraicMapDiagram_id_le (n : ℕ) :
    semialgebraicMapDiagram (id : (Fin n → ℝ) → (Fin n → ℝ)) ≤ 3 := by
  have h : (id : (Fin n → ℝ) → (Fin n → ℝ)) = fun x j ↦ MvPolynomial.eval x (X j) := by
    ext x j; simp
  rw [h]
  refine (semialgebraicMapDiagram_eval_le fun j : Fin n ↦ X j).trans ?_
  have hsup : (Finset.univ.sup fun j : Fin n ↦
      max 1 (X j : MvPolynomial (Fin n) ℝ).totalDegree) ≤ 1 :=
    Finset.sup_le fun j _ ↦ by simp [MvPolynomial.totalDegree_X]
  omega

theorem semialgebraicMapDiagram_neg {n m : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ)}
    (hf : TauCeti.IsSemialgebraicMap f) :
    semialgebraicMapDiagram (-f) = semialgebraicMapDiagram f := by
  let g : Fin (n + m) → MvPolynomial (Fin (n + m)) ℝ := fun k ↦
    if k.val < n then X k else -X k
  have hg_deg : Finset.univ.sup (fun k ↦ (g k).totalDegree) ≤ 1 :=
    Finset.sup_le fun k _ ↦ by
      dsimp only [g]; split_ifs <;> simp [MvPolynomial.totalDegree_X]
  have hpre : ∀ h : (Fin n → ℝ) → (Fin m → ℝ),
      Fin.appendEquiv n m '' Set.univ.graphOn (-h) =
        (fun z k ↦ MvPolynomial.eval z (g k)) ⁻¹'
          (Fin.appendEquiv n m '' Set.univ.graphOn h) := by
    intro h
    ext z
    simp only [mem_image, mem_graphOn, mem_univ, true_and, mem_preimage, Prod.exists]
    constructor
    · rintro ⟨x, y, hy, rfl⟩
      subst hy
      refine ⟨x, h x, rfl, ?_⟩
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simp [g, i.isLt, Fin.appendEquiv_apply, Fin.append_left]
      · have hnot : ¬ (n + j.val < n) := by omega
        simp [g, hnot, Fin.appendEquiv_apply, Fin.append_right]
    · rintro ⟨x, y, hy, hxeq⟩
      subst hy
      refine ⟨x, -h x, rfl, ?_⟩
      ext k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · have hi := congrFun hxeq (Fin.castAdd m i)
        simpa [g, i.isLt, Fin.appendEquiv_apply, Fin.append_left] using hi
      · have hj := congrFun hxeq (Fin.natAdd n j)
        have hnot : ¬ (n + j.val < n) := by omega
        simp only [g, Fin.val_natAdd, hnot, ↓reduceIte, map_neg, eval_X,
          Fin.appendEquiv_apply, Fin.append_right] at hj
        simp only [Fin.appendEquiv_apply, Fin.append_right, Pi.neg_apply]
        linarith
  have hgraph_f : TauCeti.IsSemialgebraic (Fin.appendEquiv n m '' Set.univ.graphOn f) :=
    (isSemialgebraic_appendEquiv_graphOn_iff f univ).2 (TauCeti.isSemialgebraicMap_def.mp hf)
  have hgraph_neg : TauCeti.IsSemialgebraic (Fin.appendEquiv n m '' Set.univ.graphOn (-f)) :=
    (isSemialgebraic_appendEquiv_graphOn_iff (-f) univ).2
      (TauCeti.isSemialgebraicMap_def.mp hf.neg)
  have h1 : semialgebraicK1 (Fin.appendEquiv n m '' Set.univ.graphOn (-f)) ≤
      semialgebraicK1 (Fin.appendEquiv n m '' Set.univ.graphOn f) := by
    rw [hpre f]
    exact semialgebraicK1_preimage_eval_le hgraph_f g
  have h2 : semialgebraicK2 (Fin.appendEquiv n m '' Set.univ.graphOn (-f)) ≤
      semialgebraicK2 (Fin.appendEquiv n m '' Set.univ.graphOn f) := by
    rw [hpre f]
    exact (semialgebraicK2_preimage_eval_le hgraph_f g).trans
      ((Nat.mul_le_mul_left _ hg_deg).trans_eq (Nat.mul_one _))
  have h1' : semialgebraicK1 (Fin.appendEquiv n m '' Set.univ.graphOn f) ≤
      semialgebraicK1 (Fin.appendEquiv n m '' Set.univ.graphOn (-f)) := by
    have hnn := neg_neg f
    conv_lhs => rw [← hnn]
    rw [hpre (-f)]
    exact semialgebraicK1_preimage_eval_le hgraph_neg g
  have h2' : semialgebraicK2 (Fin.appendEquiv n m '' Set.univ.graphOn f) ≤
      semialgebraicK2 (Fin.appendEquiv n m '' Set.univ.graphOn (-f)) := by
    have hnn := neg_neg f
    conv_lhs => rw [← hnn]
    rw [hpre (-f)]
    exact (semialgebraicK2_preimage_eval_le hgraph_neg g).trans
      ((Nat.mul_le_mul_left _ hg_deg).trans_eq (Nat.mul_one _))
  simp only [semialgebraicMapDiagram_apply, semialgebraicDiagram_apply]
  omega

/-! ### 2. Zero-Complexity Classification and Dimension Lower Bounds -/

private lemma eval_eq_const_of_totalDegree_eq_zero {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree = 0) (x : Fin n → ℝ) :
    MvPolynomial.eval x p = MvPolynomial.eval 0 p := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp]
  simp

private lemma clause_toSet_const_of_degreeSum_eq_zero {n : ℕ} (c : SemialgebraicClause n)
    (hc0 : c.degreeSum = 0) (x : Fin n → ℝ) :
    x ∈ c.toSet ↔ (0 : Fin n → ℝ) ∈ c.toSet := by
  simp only [SemialgebraicClause.degreeSum_apply] at hc0
  have hp0 : c.eqPoly.totalDegree = 0 := by omega
  have hqs0 : ∀ q ∈ c.ltPolys, q.totalDegree = 0 := by
    have hsum0 : (c.ltPolys.map MvPolynomial.totalDegree).sum = 0 := by omega
    generalize hqs : c.ltPolys = qs at hsum0 ⊢
    clear hqs hc0 hp0
    induction qs with
    | nil => intro _ h; cases h
    | cons q qs ih =>
      intro q' hq'
      simp only [List.map_cons, List.sum_cons] at hsum0
      rcases List.mem_cons.mp hq' with rfl | hq''
      · omega
      · exact ih (by omega) q' hq''
  simp only [SemialgebraicClause.mem_toSet_iff]
  rw [eval_eq_const_of_totalDegree_eq_zero hp0 x]
  refine and_congr_right fun _ ↦ forall₂_congr fun q hq ↦ ?_
  rw [eval_eq_const_of_totalDegree_eq_zero (hqs0 q hq) x]

theorem semialgebraicK1_eq_zero_iff {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) :
    semialgebraicK1 s = 0 ↔ s = ∅ := by
  refine ⟨fun h0 ↦ ?_, fun he ↦ he ▸ semialgebraicK1_empty n⟩
  obtain ⟨r, hr, hk⟩ := exists_rep_polyCount_eq hs
  have hlen : r.length ≤ 0 := (r.length_le_polyCount).trans (hk.trans h0).le
  have hrnil : r = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
  rw [← hr, hrnil, SemialgebraicRep.toSet_nil]

theorem semialgebraicK2_eq_zero_iff {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) :
    semialgebraicK2 s = 0 ↔ s = ∅ ∨ s = Set.univ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨r, hr, hk⟩ := exists_rep_degreeSum_eq hs
    have hdeg0 : SemialgebraicRep.degreeSum r = 0 := hk.trans h0
    have hconst : ∀ c ∈ r, ∀ x : Fin n → ℝ, x ∈ c.toSet ↔ (0 : Fin n → ℝ) ∈ c.toSet := by
      intro c hc x
      have hc0 : c.degreeSum = 0 := by
        clear hr hk h0 hs
        induction r with
        | nil => cases hc
        | cons d r ih =>
          rw [SemialgebraicRep.degreeSum_cons] at hdeg0
          rcases List.mem_cons.mp hc with rfl | hc'
          · omega
          · exact ih (by omega) hc'
      exact clause_toSet_const_of_degreeSum_eq_zero c hc0 x
    have hsconst : ∀ x : Fin n → ℝ, x ∈ s ↔ (0 : Fin n → ℝ) ∈ s := fun x ↦ by
      rw [← hr]
      simp only [SemialgebraicRep.mem_toSet_iff_exists]
      exact exists_congr fun c ↦ and_congr_right fun hc ↦ hconst c hc x
    by_cases h0s : (0 : Fin n → ℝ) ∈ s
    · exact Or.inr (eq_univ_of_forall fun x ↦ (hsconst x).mpr h0s)
    · exact Or.inl (eq_empty_of_forall_notMem fun x hx ↦ h0s ((hsconst x).mp hx))
  · rcases h with rfl | rfl
    · exact semialgebraicK2_empty n
    · exact semialgebraicK2_univ n

theorem semialgebraicDiagram_eq_zero_iff {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) :
    semialgebraicDiagram s = 0 ↔ s = ∅ := by
  simp only [semialgebraicDiagram_apply, Nat.add_eq_zero_iff, semialgebraicK1_eq_zero_iff hs]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (semialgebraicK2_eq_zero_iff hs).mpr (Or.inl h)⟩⟩

theorem two_le_semialgebraicDiagram_of_nonempty_of_ne_univ {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) (hne : s.Nonempty) (hnu : s ≠ Set.univ) :
    2 ≤ semialgebraicDiagram s := by
  have hk1 : semialgebraicK1 s ≠ 0 := (semialgebraicK1_eq_zero_iff hs).not.2 hne.ne_empty
  have hk2 : semialgebraicK2 s ≠ 0 :=
    (semialgebraicK2_eq_zero_iff hs).not.2 (not_or.2 ⟨hne.ne_empty, hnu⟩)
  simp only [semialgebraicDiagram_apply]
  omega

theorem two_le_semialgebraicDiagram_of_nonempty_of_semialgebraicDim_lt {n : ℕ}
    {s : Set (Fin n → ℝ)} (hs : TauCeti.IsSemialgebraic s) (hne : s.Nonempty)
    (hdim : TauCeti.semialgebraicDim s < n) :
    2 ≤ semialgebraicDiagram s := by
  refine two_le_semialgebraicDiagram_of_nonempty_of_ne_univ hs hne fun h ↦ ?_
  rw [h, TauCeti.semialgebraicDim_univ] at hdim
  exact lt_irrefl _ hdim

theorem two_le_semialgebraicDiagram_frontier {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) (hne : (_root_.frontier s).Nonempty) :
    2 ≤ semialgebraicDiagram (_root_.frontier s) :=
  two_le_semialgebraicDiagram_of_nonempty_of_semialgebraicDim_lt hs.frontier hne
    hs.semialgebraicDim_frontier_lt_natCast

theorem one_le_semialgebraicMapDiagram {n m : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ)}
    (hf : TauCeti.IsSemialgebraicMap f) :
    1 ≤ semialgebraicMapDiagram f := by
  have h0 : ((0 : Fin n → ℝ), f 0) ∈ Set.univ.graphOn f :=
    Set.mem_graphOn.mpr ⟨mem_univ (0 : Fin n → ℝ), rfl⟩
  have hne : (Fin.appendEquiv n m '' Set.univ.graphOn f).Nonempty :=
    ⟨Fin.appendEquiv n m (0, f 0), mem_image_of_mem _ h0⟩
  have hgraph : TauCeti.IsSemialgebraic (Fin.appendEquiv n m '' Set.univ.graphOn f) :=
    (isSemialgebraic_appendEquiv_graphOn_iff f univ).2 (TauCeti.isSemialgebraicMap_def.mp hf)
  have hne0 : semialgebraicMapDiagram f ≠ 0 :=
    (semialgebraicDiagram_eq_zero_iff hgraph).not.2 hne.ne_empty
  omega

theorem two_le_semialgebraicMapDiagram {n m : ℕ} {f : (Fin n → ℝ) → (Fin m → ℝ)}
    (hf : TauCeti.IsSemialgebraicMap f) (hm : 1 ≤ m) :
    2 ≤ semialgebraicMapDiagram f := by
  let G := Fin.appendEquiv n m '' Set.univ.graphOn f
  have h0g : ((0 : Fin n → ℝ), f 0) ∈ Set.univ.graphOn f :=
    Set.mem_graphOn.mpr ⟨mem_univ (0 : Fin n → ℝ), rfl⟩
  have hne : G.Nonempty := ⟨Fin.appendEquiv n m (0, f 0), mem_image_of_mem _ h0g⟩
  have hnu : G ≠ Set.univ := fun h ↦ by
    let z : Fin (n + m) → ℝ := Fin.append 0 (fun _ ↦ f 0 ⟨0, hm⟩ + 1)
    have hz : z ∈ G := h ▸ mem_univ z
    obtain ⟨⟨x, y⟩, ⟨w, _, hw⟩, hzeq⟩ := hz
    have hwx : w = x := congrArg Prod.fst hw
    have hfy : f w = y := congrArg Prod.snd hw
    have hx0 : x = 0 := by
      ext i
      have hi := congrFun hzeq (Fin.castAdd m i)
      simpa [z, Fin.appendEquiv_apply, Fin.append_left] using hi
    have hj := congrFun hzeq (Fin.natAdd n ⟨0, hm⟩)
    rw [Fin.appendEquiv_apply, Fin.append_right] at hj
    simp only [z, Fin.append_right] at hj
    rw [← hfy, hwx, hx0] at hj
    linarith
  exact two_le_semialgebraicDiagram_of_nonempty_of_ne_univ
    ((isSemialgebraic_appendEquiv_graphOn_iff f univ).2 (TauCeti.isSemialgebraicMap_def.mp hf))
    hne hnu

/-! ### 3. Two-Dimensional Positive Witnesses -/

/-- Positive witness: the coordinate hyperplane `{x : Fin 2 → ℝ | x 0 = 0}` has `k₁ = 1`, `k₂ = 1`,
and `diagram = 2`. -/
theorem semialgebraicDiagram_hyperplane_fin_two :
    let H₀ : Set (Fin 2 → ℝ) := {x | x 0 = 0}
    semialgebraicK1 H₀ = 1 ∧ semialgebraicK2 H₀ = 1 ∧ semialgebraicDiagram H₀ = 2 := by
  intro H₀
  have hH₀ : TauCeti.IsSemialgebraic H₀ := by
    convert TauCeti.isSemialgebraic_eval_eq_zero (X 0 : MvPolynomial (Fin 2) ℝ) using 1
    ext x; simp [H₀]
  have hne : H₀.Nonempty := ⟨0, rfl⟩
  have hnu : H₀ ≠ Set.univ := fun h ↦ by
    have : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ H₀ := h ▸ mem_univ _
    simp [H₀] at this
  have hk1_lo : 1 ≤ semialgebraicK1 H₀ :=
    Nat.one_le_iff_ne_zero.mpr ((semialgebraicK1_eq_zero_iff hH₀).not.2 hne.ne_empty)
  have hk2_lo : 1 ≤ semialgebraicK2 H₀ :=
    Nat.one_le_iff_ne_zero.mpr
      ((semialgebraicK2_eq_zero_iff hH₀).not.2 (not_or.2 ⟨hne.ne_empty, hnu⟩))
  have hk1_hi : semialgebraicK1 H₀ ≤ 1 := by
    convert semialgebraicK1_zeroLocus_le (X 0 : MvPolynomial (Fin 2) ℝ) using 2
    ext x; simp [H₀]
  have hk2_hi : semialgebraicK2 H₀ ≤ 1 := by
    calc semialgebraicK2 H₀
        ≤ (X 0 : MvPolynomial (Fin 2) ℝ).totalDegree := by
          convert semialgebraicK2_zeroLocus_le (X 0 : MvPolynomial (Fin 2) ℝ) using 2
          ext x; simp [H₀]
      _ = 1 := MvPolynomial.totalDegree_X 0
  have hk1 : semialgebraicK1 H₀ = 1 := le_antisymm hk1_hi hk1_lo
  have hk2 : semialgebraicK2 H₀ = 1 := le_antisymm hk2_hi hk2_lo
  exact ⟨hk1, hk2, by simp [semialgebraicDiagram_apply, hk1, hk2]⟩

/-- Positive witness: the open half-space `{x : Fin 2 → ℝ | x 0 < 0}` has `k₁ = 2`, `k₂ = 1`, and
`diagram = 3`. -/
theorem semialgebraicDiagram_halfSpace_fin_two :
    let H : Set (Fin 2 → ℝ) := {x | x 0 < 0}
    semialgebraicK1 H = 2 ∧ semialgebraicK2 H = 1 ∧ semialgebraicDiagram H = 3 := by
  intro H
  have hH : TauCeti.IsSemialgebraic H := by
    convert TauCeti.isSemialgebraic_eval_neg (X 0 : MvPolynomial (Fin 2) ℝ) using 1
    ext x; simp [H]
  have hne : H.Nonempty := ⟨fun _ ↦ -1, by norm_num [H]⟩
  have hnu : H ≠ Set.univ := fun h ↦ by
    have : (0 : Fin 2 → ℝ) ∈ H := h ▸ mem_univ _
    simp [H] at this
  have hk1_hi : semialgebraicK1 H ≤ 2 := by
    convert semialgebraicK1_lt_le (X 0 : MvPolynomial (Fin 2) ℝ) using 2
    ext x; simp [H]
  have hk2_hi : semialgebraicK2 H ≤ 1 := by
    calc semialgebraicK2 H
        ≤ (X 0 : MvPolynomial (Fin 2) ℝ).totalDegree := by
          convert semialgebraicK2_lt_le (X 0 : MvPolynomial (Fin 2) ℝ) using 2
          ext x; simp [H]
      _ = 1 := MvPolynomial.totalDegree_X 0
  have hk2_lo : 1 ≤ semialgebraicK2 H :=
    Nat.one_le_iff_ne_zero.mpr
      ((semialgebraicK2_eq_zero_iff hH).not.2 (not_or.2 ⟨hne.ne_empty, hnu⟩))
  have hk1_lo : 2 ≤ semialgebraicK1 H := by
    by_contra! hlt
    obtain ⟨r, hr, hk⟩ := exists_rep_polyCount_eq hH
    have hrlen : r.length ≤ 1 := (r.length_le_polyCount).trans (by omega)
    rcases r with _ | ⟨c, r'⟩
    · have : (fun _ : Fin 2 ↦ (-1 : ℝ)) ∈ SemialgebraicRep.toSet ([] : SemialgebraicRep 2) := by
        rw [hr]; norm_num [H]
      simp at this
    · have hr'0 : r' = [] := List.eq_nil_of_length_eq_zero (by
        rw [List.length_cons] at hrlen
        omega)
      subst hr'0
      have hqs0 : c.ltPolys = [] := List.eq_nil_of_length_eq_zero (by
        simp [SemialgebraicClause.polyCount_apply] at hk
        omega)
      have hH_eq : H = {x : Fin 2 → ℝ | MvPolynomial.eval x c.eqPoly = 0} := by
        rw [← hr]
        ext x; simp [hqs0]
      have hcl : IsClosed H := by
        rw [hH_eq]
        exact isClosed_singleton.preimage (MvPolynomial.continuous_eval c.eqPoly)
      have h0cl : (0 : Fin 2 → ℝ) ∈ _root_.closure H := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        refine ⟨fun _ ↦ -(ε / 2), by norm_num [H]; linarith, ?_⟩
        rw [dist_pi_lt_iff hε]
        intro _
        rw [Real.dist_eq, Pi.zero_apply, zero_sub, abs_neg (-(ε / 2)), abs_neg (ε / 2),
          abs_of_pos (half_pos hε)]
        linarith
      rw [hcl.closure_eq] at h0cl
      simp [H] at h0cl
  have hk1 : semialgebraicK1 H = 2 := le_antisymm hk1_hi hk1_lo
  have hk2 : semialgebraicK2 H = 1 := le_antisymm hk2_hi hk2_lo
  exact ⟨hk1, hk2, by simp [semialgebraicDiagram_apply, hk1, hk2]⟩

private lemma eval_midpoint_of_totalDegree_le_one {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ 1) (x y : Fin n → ℝ) :
    MvPolynomial.eval (fun i ↦ (x i + y i) / 2) p =
      (MvPolynomial.eval x p + MvPolynomial.eval y p) / 2 := by
  have hmono : ∀ m ∈ p.support,
      MvPolynomial.eval (fun i ↦ (x i + y i) / 2) (MvPolynomial.monomial m (p.coeff m)) =
        (MvPolynomial.eval x (MvPolynomial.monomial m (p.coeff m)) +
          MvPolynomial.eval y (MvPolynomial.monomial m (p.coeff m))) / 2 := by
    intro m hm
    have hm1 : m.sum (fun _ k ↦ k) ≤ 1 := (MvPolynomial.le_totalDegree hm).trans hp
    by_cases hm0 : m = 0
    · subst hm0
      simp only [MvPolynomial.eval_monomial, Finsupp.prod_zero_index, mul_one]
      ring
    · obtain ⟨j, hj⟩ : ∃ j : Fin n, m j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hm0 (Finsupp.ext hall)
      have hmj : m j = 1 := by
        rw [Finsupp.sum] at hm1
        have hle := Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hj)
        have h1 : m j ≤ 1 := hle.trans hm1
        omega
      have hm_eq : m = Finsupp.single j 1 := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [hmj]
        · have hi0 : m i = 0 := by
            by_contra hne0
            have hsum2 : m j + m i ≤ m.sum fun _ k ↦ k := by
              have hs : ({j, i} : Finset (Fin n)) ⊆ m.support := by
                intro k hk
                rcases Finset.mem_insert.mp hk with rfl | hk'
                · exact Finsupp.mem_support_iff.mpr hj
                · rw [Finset.mem_singleton.mp hk']
                  exact Finsupp.mem_support_iff.mpr hne0
              calc m j + m i = ∑ k ∈ ({j, i} : Finset (Fin n)), m k :=
                    (Finset.sum_pair (Ne.symm hij)).symm
                _ ≤ ∑ k ∈ m.support, m k := Finset.sum_le_sum_of_subset hs
                _ = m.sum fun _ k ↦ k := rfl
            omega
          simp [hij, hi0]
      subst hm_eq
      simp only [MvPolynomial.eval_monomial]
      rw [Finsupp.prod_single_index (h := fun n e ↦ ((x n + y n) / 2) ^ e) (pow_zero _),
        Finsupp.prod_single_index (h := fun n e ↦ x n ^ e) (pow_zero _),
        Finsupp.prod_single_index (h := fun n e ↦ y n ^ e) (pow_zero _),
        pow_one, pow_one, pow_one]
      ring
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum]
  rw [div_eq_mul_inv, add_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ by
    rw [hmono m hm, div_eq_mul_inv]
    ring

/-- Positive witness: the unit circle `{x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 - 1 = 0}` has `k₁ = 1`,
`k₂ = 2`, and `diagram = 3`. -/
theorem semialgebraicDiagram_unitCircle_fin_two :
    let S : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 - 1 = 0}
    semialgebraicK1 S = 1 ∧ semialgebraicK2 S = 2 ∧ semialgebraicDiagram S = 3 := by
  intro S
  let p : MvPolynomial (Fin 2) ℝ := X 0 ^ 2 + X 1 ^ 2 - 1
  have hp_set : {x : Fin 2 → ℝ | MvPolynomial.eval x p = 0} = S := by
    ext x; simp [p, S]
  have hS : TauCeti.IsSemialgebraic S := by
    rw [← hp_set]
    exact TauCeti.isSemialgebraic_eval_eq_zero p
  have hp_deg : p.totalDegree ≤ 2 := by
    refine (MvPolynomial.totalDegree_sub_C_le _ 1).trans ?_
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_pow _ 2).trans (by simp [MvPolynomial.totalDegree_X]))
      ((MvPolynomial.totalDegree_pow _ 2).trans (by simp [MvPolynomial.totalDegree_X])))
  have hx_mem : ![1, 0] ∈ S := by norm_num [S]
  have hy_mem : ![-1, 0] ∈ S := by norm_num [S]
  have h0_nmem : (0 : Fin 2 → ℝ) ∉ S := by norm_num [S]
  have hk1_lo : 1 ≤ semialgebraicK1 S :=
    Nat.one_le_iff_ne_zero.mpr ((semialgebraicK1_eq_zero_iff hS).not.2
      (Set.nonempty_of_mem hx_mem).ne_empty)
  have hk1_hi : semialgebraicK1 S ≤ 1 := hp_set ▸ semialgebraicK1_zeroLocus_le p
  have hk2_hi : semialgebraicK2 S ≤ 2 :=
    (hp_set ▸ semialgebraicK2_zeroLocus_le p).trans hp_deg
  have hk2_lo : 2 ≤ semialgebraicK2 S := by
    obtain ⟨r, hr, hk⟩ := exists_rep_degreeSum_eq hS
    rw [← hk]
    clear hk
    have hclause_pos : ∀ c : SemialgebraicClause 2, c.toSet ⊆ S → c.toSet.Nonempty →
        1 ≤ c.degreeSum := by
      intro c hcS ⟨z, hz⟩
      by_contra! hzero
      have hc0 : c.degreeSum = 0 := by omega
      have h0c : (0 : Fin 2 → ℝ) ∈ c.toSet :=
        (clause_toSet_const_of_degreeSum_eq_zero c hc0 z).mp hz
      exact h0_nmem (hcS h0c)
    have hsingle_two : ∀ c : SemialgebraicClause 2, c.toSet = S → 2 ≤ c.degreeSum := by
      intro c hcS
      by_contra! hlt
      have hc_deg : c.degreeSum ≤ 1 := by omega
      have hc_eq_deg : c.eqPoly.totalDegree ≤ 1 := by
        have := SemialgebraicClause.degreeSum_apply c
        omega
      have hc_lt_deg : ∀ q ∈ c.ltPolys, q.totalDegree ≤ 1 := fun q hq ↦ by
        have hmem : q.totalDegree ≤ (c.ltPolys.map MvPolynomial.totalDegree).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hq)
        have := SemialgebraicClause.degreeSum_apply c
        omega
      have hx_c : ![1, 0] ∈ c.toSet := hcS ▸ hx_mem
      have hy_c : ![-1, 0] ∈ c.toSet := hcS ▸ hy_mem
      have hmid_eq : (fun i : Fin 2 ↦ ((![(1 : ℝ), 0] i + ![-1, 0] i) / 2)) = 0 := by
        ext i; fin_cases i <;> norm_num
      have hmid_c : (0 : Fin 2 → ℝ) ∈ c.toSet := by
        rw [← hmid_eq, SemialgebraicClause.mem_toSet_iff]
        refine ⟨?_, fun q hq ↦ ?_⟩
        · rw [eval_midpoint_of_totalDegree_le_one hc_eq_deg]
          rw [(SemialgebraicClause.mem_toSet_iff c _).mp hx_c |>.1,
            (SemialgebraicClause.mem_toSet_iff c _).mp hy_c |>.1]
          norm_num
        · rw [eval_midpoint_of_totalDegree_le_one (hc_lt_deg q hq)]
          have h1 := (SemialgebraicClause.mem_toSet_iff c _).mp hx_c |>.2 q hq
          have h2 := (SemialgebraicClause.mem_toSet_iff c _).mp hy_c |>.2 q hq
          linarith
      exact h0_nmem (hcS ▸ hmid_c)
    induction r with
    | nil =>
      have : ![1, 0] ∈ SemialgebraicRep.toSet ([] : SemialgebraicRep 2) := hr ▸ hx_mem
      simp at this
    | cons c r' ih =>
      rw [SemialgebraicRep.degreeSum_cons]
      have hsub_c : c.toSet ⊆ S := fun z hz ↦ hr ▸ (SemialgebraicRep.toSet_cons c r' ▸ Or.inl hz)
      have hsub_r' : SemialgebraicRep.toSet r' ⊆ S :=
        fun z hz ↦ hr ▸ (SemialgebraicRep.toSet_cons c r' ▸ Or.inr hz)
      by_cases hc_emp : c.toSet = ∅
      · have hr'S : SemialgebraicRep.toSet r' = S := by
          rw [← hr, SemialgebraicRep.toSet_cons, hc_emp, empty_union]
        exact (ih hr'S).trans (Nat.le_add_left _ _)
      · have hc1 : 1 ≤ c.degreeSum :=
          hclause_pos c hsub_c (nonempty_iff_ne_empty.mpr hc_emp)
        by_cases hr'_emp : SemialgebraicRep.toSet r' = ∅
        · have hcS : c.toSet = S := by
            rw [← hr, SemialgebraicRep.toSet_cons, hr'_emp, union_empty]
          exact (hsingle_two c hcS).trans (Nat.le_add_right _ _)
        · obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr hr'_emp
          obtain ⟨d, hd_mem, hzd⟩ := (SemialgebraicRep.mem_toSet_iff_exists r' z).mp hz
          have hd_sub : d.toSet ⊆ S := fun w hw ↦
            hsub_r' ((SemialgebraicRep.mem_toSet_iff_exists r' w).mpr ⟨d, hd_mem, hw⟩)
          have hd1 : 1 ≤ d.degreeSum := hclause_pos d hd_sub ⟨z, hzd⟩
          have hr'1 : 1 ≤ SemialgebraicRep.degreeSum r' :=
            hd1.trans (List.le_sum_of_mem (List.mem_map_of_mem hd_mem))
          omega
  have hk1 : semialgebraicK1 S = 1 := le_antisymm hk1_hi hk1_lo
  have hk2 : semialgebraicK2 S = 2 := le_antisymm hk2_hi hk2_lo
  exact ⟨hk1, hk2, by simp [semialgebraicDiagram_apply, hk1, hk2]⟩

end RealAlgebraic

end
