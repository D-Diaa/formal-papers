module

public import Mathlib.Combinatorics.SimpleGraph.Girth
public import PaperLib.InformationTheory.Coding.ApproximateMessagePassing.BeliefPropagation
public import PaperLib.InformationTheory.Coding.TannerGraph.PEG

import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Non-Backtracking Walk Jacobian Expansion and Codeword Sign-Flip Equivariance for BP

This module derives the exact non-backtracking walk chain-rule formula for the Fréchet Jacobian of
finite-round sum-product belief propagation (BP) denoisers on bipartite Tanner graphs
(`CodingTheory.TannerGraph`), together with sharp girth conditions for diagonal and off-diagonal
Jacobian entries and binary codeword sign-flip equivariance:

1. **Non-backtracking walks and exact BP Jacobian expansion**:
   - `PaperLib.InformationTheory.IsNonBacktracking`,
     `PaperLib.InformationTheory.instDecidableIsNonBacktracking`,
     `PaperLib.InformationTheory.nonBacktrackingWalks`,
     `PaperLib.InformationTheory.revWalkWeight`, `PaperLib.InformationTheory.walkWeight`,
     `PaperLib.InformationTheory.walkWeight_mem_Ioc`: non-backtracking walks in the induced
     simple bipartite graph `G.toSimpleGraph` on `V ⊕ C` and their variable-check-variable (VCV)
     chain-rule weights in `Set.Ioc (-1) 1`.
   - `PaperLib.InformationTheory.fderiv_bpPosteriorLLR_eq_sum_nonBacktrackingWalks` and
     `PaperLib.InformationTheory.fderiv_bpDenoiser_apply`: exact expansion of the BP Jacobian in
     terms of non-backtracking walks of length `≤ 2 * R`.
   - `PaperLib.InformationTheory.fderiv_bpDenoiser_diag`,
     `PaperLib.InformationTheory.fderiv_bpDenoiser_diag_zero`, and
     `PaperLib.InformationTheory.fderiv_bpDenoiser_offDiag`: exact diagonal Jacobian formula when
     `2 * R < egirth(G)` (and unconditionally at `R = 0`), and single-walk off-diagonal formula with
     weight `C ∈ Set.Ioc (-1) 1` when `4 * R < egirth(G)`.
2. **Binary codeword sign-flip equivariance**:
   - `PaperLib.InformationTheory.signFlip`, `PaperLib.InformationTheory.signFlip_apply`, and
     `PaperLib.InformationTheory.bpDenoiser_signFlip`: equivariance of `bpDenoiser` under
     coordinate sign flips indexed by codewords `b ∈ ker H`.

## Main definitions

- `PaperLib.InformationTheory.IsNonBacktracking`,
  `PaperLib.InformationTheory.nonBacktrackingWalks`, `PaperLib.InformationTheory.revWalkWeight`,
  `PaperLib.InformationTheory.walkWeight`: non-backtracking walks on bipartite Tanner graphs and
  their VCV chain-rule walk weights.
- `PaperLib.InformationTheory.signFlip`: coordinate sign-flip involution indexed by binary vectors.

## Main results

- `PaperLib.InformationTheory.instDecidableIsNonBacktracking`,
  `PaperLib.InformationTheory.isNonBacktracking_nil`,
  `PaperLib.InformationTheory.isNonBacktracking_reverse`,
  `PaperLib.InformationTheory.mem_nonBacktrackingWalks`,
  `PaperLib.InformationTheory.revWalkWeight_nil`, `PaperLib.InformationTheory.revWalkWeight_zero`,
  `PaperLib.InformationTheory.revWalkWeight_cons_inr`,
  `PaperLib.InformationTheory.revWalkWeight_cons_inl`,
  `PaperLib.InformationTheory.revWalkWeight_cons_nil`,
  `PaperLib.InformationTheory.revWalkWeight_cons_cons_inr`,
  `PaperLib.InformationTheory.revWalkWeight_cons_cons_inl`,
  `PaperLib.InformationTheory.walkWeight_def`, `PaperLib.InformationTheory.walkWeight_nil`,
  `PaperLib.InformationTheory.walkWeight_mem_Ioc`: combinatorics of non-backtracking walks and
  weight bounds in `Set.Ioc (-1) 1`.
- `PaperLib.InformationTheory.fderiv_bpPosteriorLLR_eq_sum_nonBacktrackingWalks`,
  `PaperLib.InformationTheory.fderiv_bpDenoiser_apply`,
  `PaperLib.InformationTheory.fderiv_bpDenoiser_diag`,
  `PaperLib.InformationTheory.fderiv_bpDenoiser_diag_zero`,
  `PaperLib.InformationTheory.fderiv_bpDenoiser_offDiag`: exact BP Jacobian walk expansion and
  girth-based diagonal/off-diagonal structure.
- `PaperLib.InformationTheory.signFlip_apply`, `PaperLib.InformationTheory.bpDenoiser_signFlip`:
  equivariance of the BP denoiser under binary codeword sign flips.

## References

- Joris M. Mooij and Hilbert J. Kappen, *Sufficient Conditions for Convergence of the Sum–Product
  Algorithm*, IEEE Transactions on Information Theory, 2007, DOI `10.1109/tit.2007.909166`.
- Oliver Y. Feng, Ramji Venkataramanan, Cynthia Rush, and Richard J. Samworth, *A Unifying Tutorial
  on Approximate Message Passing*, Foundations and Trends in Machine Learning, 2022,
  DOI `10.1561/2200000092`.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace PaperLib.InformationTheory

/-! ### Non-backtracking walks and exact BP Jacobian expansion -/

section NonBacktrackingWalks

/-- A walk in a simple graph is *non-backtracking* when no two consecutive edges are equal. -/
@[expose]
def IsNonBacktracking {α : Type*} {H : SimpleGraph α} {u v : α} (w : H.Walk u v) : Prop :=
  w.edges.IsChain (· ≠ ·)

/-- Decidable instance for `IsNonBacktracking` on walks in a graph with decidable vertex
equality. -/
instance instDecidableIsNonBacktracking {α : Type*} {H : SimpleGraph α} [DecidableEq α]
    {u v : α} (w : H.Walk u v) : Decidable (IsNonBacktracking w) :=
  let rec go : (l : List (Sym2 α)) → Decidable (l.IsChain (· ≠ ·))
    | [] => isTrue .nil
    | [_] => isTrue (.singleton _)
    | a :: b :: t =>
        if hab : a ≠ b then
          match go (b :: t) with
          | isTrue ht => isTrue (.cons_of_ne_nil (List.cons_ne_nil _ _) ht hab)
          | isFalse ht => isFalse fun h ↦ ht (List.isChain_cons.mp h).2
        else
          isFalse fun h ↦ hab ((List.isChain_cons.mp h).1 b rfl)
  go w.edges

@[simp]
theorem isNonBacktracking_nil {α : Type*} {H : SimpleGraph α} (u : α) :
    IsNonBacktracking (SimpleGraph.Walk.nil : H.Walk u u) :=
  List.isChain_nil

theorem isNonBacktracking_reverse {α : Type*} {H : SimpleGraph α} {u v : α}
    (w : H.Walk u v) : IsNonBacktracking w.reverse ↔ IsNonBacktracking w := by
  simp only [IsNonBacktracking, SimpleGraph.Walk.edges_reverse, List.isChain_reverse]
  exact List.IsChain.iff fun _ _ ↦ ne_comm

private lemma isPath_of_isNonBacktracking {α : Type*} {H : SimpleGraph α} {u v : α}
    (w : H.Walk u v) (hw : IsNonBacktracking w) (hlen : (w.length : ℕ∞) < H.egirth) :
    w.IsPath := by
  classical
  induction w with
  | nil => exact SimpleGraph.Walk.IsPath.nil
  | @cons u v' z head tail ih =>
      rw [IsNonBacktracking, SimpleGraph.Walk.edges_cons, List.isChain_cons] at hw
      have htail_len : (tail.length : ℕ∞) < H.egirth :=
        (Nat.cast_lt.mpr (Nat.lt_succ_self tail.length)).trans hlen
      have htail : tail.IsPath := ih hw.2 htail_len
      refine (SimpleGraph.Walk.cons_isPath_iff head tail).mpr ⟨htail, fun hu ↦ ?_⟩
      cases tail with
      | nil =>
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
          exact head.ne hu
      | @cons _ w₁ _ h_next tail' =>
          have hhead_ne : s(u, v') ≠ s(v', w₁) := hw.1 s(v', w₁) rfl
          have hv'_notMem : v' ∉ tail'.support :=
            (SimpleGraph.Walk.cons_isPath_iff h_next tail').mp htail |>.2
          have hu' : u ∈ tail'.support := by
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
            exact hu.resolve_left head.ne
          let c : H.Walk u u := SimpleGraph.Walk.cons head
            ((SimpleGraph.Walk.cons h_next tail').takeUntil u hu)
          have hc_take_eq : (SimpleGraph.Walk.cons h_next tail').takeUntil u hu =
              SimpleGraph.Walk.cons h_next (tail'.takeUntil u hu') :=
            SimpleGraph.Walk.takeUntil_cons hu' head.ne.symm h_next
          have hc_notMem_edges : s(u, v') ∉
              ((SimpleGraph.Walk.cons h_next tail').takeUntil u hu).edges := by
            rw [hc_take_eq, SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
            refine ⟨hhead_ne, fun hedge ↦ ?_⟩
            have hv'_in : v' ∈ (tail'.takeUntil u hu').support :=
              SimpleGraph.Walk.fst_mem_support_of_mem_edges _ (Sym2.eq_swap ▸ hedge)
            exact hv'_notMem (SimpleGraph.Walk.support_takeUntil_subset_support _ _ hv'_in)
          have hc_trail : c.IsTrail := by
            rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons]
            exact ⟨hc_notMem_edges, (htail.takeUntil hu).edges_nodup⟩
          have hc_cycle : c.IsCycle :=
            { hc_trail with
              ne_nil := fun h ↦ by
                have hlen0 := congrArg SimpleGraph.Walk.length h
                simp [c] at hlen0
              support_nodup := by simpa [c] using (htail.takeUntil hu).support_nodup }
          have hlen_le : c.length ≤ (SimpleGraph.Walk.cons head
              (SimpleGraph.Walk.cons h_next tail')).length := by
            simp only [c, SimpleGraph.Walk.length_cons, Nat.add_le_add_iff_right]
            exact SimpleGraph.Walk.length_takeUntil_le_length _ hu
          exact not_lt_of_ge
            (hc_cycle.egirth_le_length.trans (Nat.cast_le.mpr hlen_le)) hlen

private lemma eq_of_isNonBacktracking_of_add_length_lt_egirth
    {α : Type*} {H : SimpleGraph α} {u v : α} (p q : H.Walk u v)
    (hp : IsNonBacktracking p) (hq : IsNonBacktracking q)
    (hlen : (p.length + q.length : ℕ∞) < H.egirth) : p = q := by
  have hp_path : p.IsPath := isPath_of_isNonBacktracking p hp
    (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_add_right p.length q.length)) hlen)
  have hq_path : q.IsPath := isPath_of_isNonBacktracking q hq
    (lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_add_left q.length p.length)) hlen)
  by_contra hpq
  obtain ⟨_, _, p', q', hp', hq', hcyc⟩ := hp_path.exists_isCycle_of_ne hq_path hpq
  have hlen_le : (p'.append q'.reverse).length ≤ p.length + q.length := by
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    exact add_le_add (SimpleGraph.Walk.length_le_of_isSubwalk hp')
      (SimpleGraph.Walk.length_le_of_isSubwalk hq')
  exact not_lt_of_ge (hcyc.egirth_le_length.trans (Nat.cast_le.mpr hlen_le)) hlen

private lemma sym2_inl_inr_ne_inr_inl {V C : Type*} (j j' : V) (i : C) :
    s(Sum.inl j, Sum.inr i) ≠ s(Sum.inr i, Sum.inl j') ↔ j ≠ j' := by
  rw [ne_eq, Sym2.eq_iff]; simp [eq_comm]

private lemma sym2_inl_inr_ne_inl_inr {V C : Type*} (j : V) (i i' : C) :
    s(Sum.inl j, Sum.inr i) ≠ s(Sum.inl j, Sum.inr i') ↔ i ≠ i' := by
  rw [ne_eq, Sym2.eq_iff]; simp

/-- `Finset` of non-backtracking walks in `G.toSimpleGraph` from `u` to `v` of length `≤ L`. -/
def nonBacktrackingWalks {V C : Type*} [Fintype V] [Fintype C]
    (G : CodingTheory.TannerGraph V C) [DecidableEq V] [DecidableEq C]
    (L : ℕ) (u v : V ⊕ C) : Finset (G.toSimpleGraph.Walk u v) :=
  let _ : SimpleGraph.LocallyFinite G.toSimpleGraph := fun _ ↦ Fintype.ofFinite _
  (G.toSimpleGraph.finsetWalkLengthLT (L + 1) u v).filter IsNonBacktracking

section TannerWalks

variable {V C : Type*} [Fintype V] [Fintype C] (G : CodingTheory.TannerGraph V C)
  [DecidableEq V] [DecidableEq C]

@[simp]
theorem mem_nonBacktrackingWalks {L : ℕ} {u v : V ⊕ C} {w : G.toSimpleGraph.Walk u v} :
    w ∈ nonBacktrackingWalks G L u v ↔ w.length ≤ L ∧ IsNonBacktracking w := by
  rw [nonBacktrackingWalks, Finset.mem_filter]
  convert (SimpleGraph.mem_finsetWalkLengthLT_iff.trans Nat.lt_succ_iff).and Iff.rfl

/-- Reverse-oriented VCV walk weight along a walk in `G.toSimpleGraph`, decrementing the round
index `r` on each two-edge variable-check-variable segment starting at `Sum.inl j`. -/
def revWalkWeight : ℕ → (V → ℝ) → ∀ {u v : V ⊕ C}, G.toSimpleGraph.Walk u v → ℝ
  | _, _, _, _, .nil => 1
  | 0, _, _, _, .cons _ _ => 0
  | _ + 1, _, Sum.inr _, _, .cons _ _ => 0
  | _ + 1, _, Sum.inl _, _, .cons (v := Sum.inl _) _ _ => 0
  | r + 1, ℓ₀, Sum.inl j, _, .cons (v := Sum.inr i) _ w₁ =>
      match w₁ with
      | .nil => 0
      | .cons (v := Sum.inr _) _ _ => 0
      | .cons (v := Sum.inl j') _ w' =>
          vcvStepWeight G r ℓ₀ i j j' * revWalkWeight r ℓ₀ w'

/-- VCV chain-rule walk weight of a walk `w` in `G.toSimpleGraph` over `R` BP rounds. -/
def walkWeight (R : ℕ) (ℓ₀ : V → ℝ) {u v : V ⊕ C} (w : G.toSimpleGraph.Walk u v) : ℝ :=
  revWalkWeight G R ℓ₀ w.reverse

/-- Definitional expansion of `walkWeight`. -/
theorem walkWeight_def (R : ℕ) (ℓ₀ : V → ℝ) {u v : V ⊕ C} (w : G.toSimpleGraph.Walk u v) :
    walkWeight G R ℓ₀ w = revWalkWeight G R ℓ₀ w.reverse := by
  rw [walkWeight]

@[simp]
theorem revWalkWeight_nil (r : ℕ) (ℓ₀ : V → ℝ) (u : V ⊕ C) :
    revWalkWeight G r ℓ₀ (.nil : G.toSimpleGraph.Walk u u) = 1 := by
  cases r <;> rfl

@[simp]
theorem revWalkWeight_zero (ℓ₀ : V → ℝ) {u v w : V ⊕ C}
    (hadj : G.toSimpleGraph.Adj u v) (p : G.toSimpleGraph.Walk v w) :
    revWalkWeight G 0 ℓ₀ (.cons hadj p) = 0 := by
  rfl

@[simp]
theorem revWalkWeight_cons_inr (r : ℕ) (ℓ₀ : V → ℝ) {i : C} {v w : V ⊕ C}
    (hadj : G.toSimpleGraph.Adj (Sum.inr i) v) (p : G.toSimpleGraph.Walk v w) :
    revWalkWeight G (r + 1) ℓ₀ (.cons hadj p) = 0 := by
  rfl

@[simp]
theorem revWalkWeight_cons_inl (r : ℕ) (ℓ₀ : V → ℝ) {j j' : V} {w : V ⊕ C}
    (hadj : G.toSimpleGraph.Adj (Sum.inl j) (Sum.inl j'))
    (p : G.toSimpleGraph.Walk (Sum.inl j') w) :
    revWalkWeight G (r + 1) ℓ₀ (.cons hadj p) = 0 := by
  rfl

@[simp]
theorem revWalkWeight_cons_nil (r : ℕ) (ℓ₀ : V → ℝ) {j : V} {i : C}
    (hadj : G.toSimpleGraph.Adj (Sum.inl j) (Sum.inr i)) :
    revWalkWeight G (r + 1) ℓ₀ (.cons hadj .nil) = 0 := by
  rfl

@[simp]
theorem revWalkWeight_cons_cons_inr (r : ℕ) (ℓ₀ : V → ℝ) {j : V} {i i' : C} {w : V ⊕ C}
    (h1 : G.toSimpleGraph.Adj (Sum.inl j) (Sum.inr i))
    (h2 : G.toSimpleGraph.Adj (Sum.inr i) (Sum.inr i'))
    (p : G.toSimpleGraph.Walk (Sum.inr i') w) :
    revWalkWeight G (r + 1) ℓ₀ (.cons h1 (.cons h2 p)) = 0 := by
  rfl

@[simp]
theorem revWalkWeight_cons_cons_inl (r : ℕ) (ℓ₀ : V → ℝ) {j j' : V} {i : C} {w : V ⊕ C}
    (h1 : G.toSimpleGraph.Adj (Sum.inl j) (Sum.inr i))
    (h2 : G.toSimpleGraph.Adj (Sum.inr i) (Sum.inl j'))
    (p : G.toSimpleGraph.Walk (Sum.inl j') w) :
    revWalkWeight G (r + 1) ℓ₀ (.cons h1 (.cons h2 p)) =
      vcvStepWeight G r ℓ₀ i j j' * revWalkWeight G r ℓ₀ p := by
  rfl

@[simp]
theorem walkWeight_nil (R : ℕ) (ℓ₀ : V → ℝ) (u : V ⊕ C) :
    walkWeight G R ℓ₀ (.nil : G.toSimpleGraph.Walk u u) = 1 := by
  rw [walkWeight_def, SimpleGraph.Walk.reverse_nil, revWalkWeight_nil]

private lemma revWalkWeight_mem_Ioc :
    ∀ (r : ℕ) (ℓ₀ : V → ℝ) {u v : V ⊕ C} (w : G.toSimpleGraph.Walk u v),
      revWalkWeight G r ℓ₀ w ∈ Set.Ioc (-1 : ℝ) 1
  | _, _, _, _, .nil => by simp
  | 0, _, _, _, .cons _ _ => by simp [revWalkWeight]
  | _ + 1, _, Sum.inr _, _, .cons _ _ => by simp [revWalkWeight]
  | _ + 1, _, Sum.inl _, _, .cons (v := Sum.inl _) _ _ => by simp [revWalkWeight]
  | _ + 1, _, Sum.inl _, _, .cons (v := Sum.inr _) _ .nil => by simp [revWalkWeight]
  | _ + 1, _, Sum.inl _, _, .cons (v := Sum.inr _) _ (.cons (v := Sum.inr _) _ _) => by
      simp [revWalkWeight]
  | r + 1, ℓ₀, Sum.inl j, _, .cons (v := Sum.inr i) _ (.cons (v := Sum.inl j') _ w') => by
      simp only [revWalkWeight]
      have hw := vcvStepWeight_mem_Ioc G r ℓ₀ i j j'
      have hrest := revWalkWeight_mem_Ioc r ℓ₀ w'
      refine ⟨?_, ?_⟩ <;> nlinarith [hw.1, hw.2, hrest.1, hrest.2]

/-- Every walk weight `walkWeight G R ℓ₀ w` lies in `Set.Ioc (-1 : ℝ) 1`. -/
theorem walkWeight_mem_Ioc (R : ℕ) (ℓ₀ : V → ℝ) {u v : V ⊕ C} (w : G.toSimpleGraph.Walk u v) :
    walkWeight G R ℓ₀ w ∈ Set.Ioc (-1 : ℝ) 1 :=
  revWalkWeight_mem_Ioc G R ℓ₀ w.reverse

private def nbWalksFrom (r : ℕ) (j : V) (forbidden : Option C) (j₁ : V) :
    Finset (G.toSimpleGraph.Walk (Sum.inl j) (Sum.inl j₁)) :=
  (nonBacktrackingWalks G (2 * r) (Sum.inl j) (Sum.inl j₁)).filter
    fun w ↦ ∀ i₀, forbidden = some i₀ → w.edges.head? ≠ some s(Sum.inl j, Sum.inr i₀)

private lemma mem_nbWalksFrom {r : ℕ} {j : V} {forbidden : Option C} {j₁ : V}
    {w : G.toSimpleGraph.Walk (Sum.inl j) (Sum.inl j₁)} :
    w ∈ nbWalksFrom G r j forbidden j₁ ↔
      w.length ≤ 2 * r ∧ IsNonBacktracking w ∧
        ∀ i₀, forbidden = some i₀ → w.edges.head? ≠ some s(Sum.inl j, Sum.inr i₀) := by
  simp [nbWalksFrom, and_assoc]

private lemma nbWalksFrom_zero (ℓ₀ : V → ℝ) (j : V) (forbidden : Option C) (j₁ : V) :
    (∑ w ∈ nbWalksFrom G 0 j forbidden j₁, revWalkWeight G 0 ℓ₀ w) =
      if j = j₁ then 1 else 0 := by
  by_cases hj : j = j₁
  · subst hj
    have hsub : nbWalksFrom G 0 j forbidden j = {SimpleGraph.Walk.nil} := by
      ext w
      rw [Finset.mem_singleton, mem_nbWalksFrom]
      exact ⟨fun ⟨hlen, _⟩ ↦ by cases w with | nil => rfl | cons _ _ => simp at hlen,
        fun h ↦ by subst h; simp⟩
    rw [hsub, Finset.sum_singleton]
    simp [revWalkWeight]
  · have hempty : nbWalksFrom G 0 j forbidden j₁ = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
      have hlen0 : w.length = 0 := by
        have h := ((mem_nbWalksFrom G).mp hw).1
        omega
      exact hj (Sum.inl.inj (SimpleGraph.Walk.eq_of_length_eq_zero hlen0))
    simp [hj, hempty]

private def splitTwoSteps {j j₁ : V} :
    ∀ (w : G.toSimpleGraph.Walk (Sum.inl j) (Sum.inl j₁)),
      w.length ≠ 0 → Σ _ : C, Σ j' : V, G.toSimpleGraph.Walk (Sum.inl j') (Sum.inl j₁)
  | .nil, h => False.elim (h rfl)
  | .cons (v := Sum.inl j') h₁ _, _ => False.elim ((G.toSimpleGraph_adj_inl_inl j j').mp h₁)
  | .cons (v := Sum.inr _) _ (.cons (v := Sum.inr i') h₂ _), _ =>
      False.elim ((G.toSimpleGraph_adj_inr_inr _ i').mp h₂)
  | .cons (v := Sum.inr i) _ (.cons (v := Sum.inl j') _ w'), _ => ⟨i, j', w'⟩

private lemma nbWalksFrom_succ (r : ℕ) (ℓ₀ : V → ℝ) (j : V) (forbidden : Option C) (j₁ : V) :
    (∑ w ∈ nbWalksFrom G (r + 1) j forbidden j₁, revWalkWeight G (r + 1) ℓ₀ w) =
      (if j = j₁ then 1 else 0) +
        ∑ i ∈ (G.checkNeighbors j).filter (fun i ↦ forbidden ≠ some i),
          ∑ j' ∈ (G.vnNeighbors i).erase j,
            vcvStepWeight G r ℓ₀ i j j' *
              ∑ w' ∈ nbWalksFrom G r j' (some i) j₁, revWalkWeight G r ℓ₀ w' := by
  let S := nbWalksFrom G (r + 1) j forbidden j₁
  rw [← Finset.sum_filter_add_sum_filter_not S (fun w ↦ w.length = 0)]
  congr 1
  · by_cases hj : j = j₁
    · subst hj
      have hsub : S.filter (fun w ↦ w.length = 0) = {SimpleGraph.Walk.nil} := by
        ext w
        simp only [S, Finset.mem_filter, Finset.mem_singleton, mem_nbWalksFrom]
        exact ⟨fun ⟨_, hlen0⟩ ↦ by cases w with | nil => rfl | cons _ _ => simp at hlen0,
          fun h ↦ by subst h; simp⟩
      rw [hsub, Finset.sum_singleton]
      simp [revWalkWeight]
    · have hempty : S.filter (fun w ↦ w.length = 0) = ∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
        exact hj (Sum.inl.inj (SimpleGraph.Walk.eq_of_length_eq_zero (Finset.mem_filter.mp hw).2))
      rw [hempty, Finset.sum_empty, ite_eq_right_iff.mpr fun h ↦ False.elim (hj h)]
  · let T := ((G.checkNeighbors j).filter (fun i ↦ forbidden ≠ some i)).sigma
      (fun i ↦ ((G.vnNeighbors i).erase j).sigma (fun j' ↦ nbWalksFrom G r j' (some i) j₁))
    have hsigma : (∑ i ∈ (G.checkNeighbors j).filter (fun i ↦ forbidden ≠ some i),
        ∑ j' ∈ (G.vnNeighbors i).erase j,
          vcvStepWeight G r ℓ₀ i j j' *
            ∑ w' ∈ nbWalksFrom G r j' (some i) j₁, revWalkWeight G r ℓ₀ w') =
        ∑ x ∈ T, vcvStepWeight G r ℓ₀ x.1 j x.2.1 * revWalkWeight G r ℓ₀ x.2.2 := by
      simp only [T, Finset.sum_sigma, Finset.mul_sum]
    rw [hsigma]
    refine Finset.sum_bij'
      (fun w hw ↦ splitTwoSteps G w (Finset.mem_filter.mp hw).2)
      (fun x hx ↦
        have hx1 := Finset.mem_sigma.mp hx
        have hi : G.adj j x.1 := (G.mem_checkNeighbors j x.1).mp (Finset.mem_filter.mp hx1.1).1
        have hx2 := Finset.mem_sigma.mp hx1.2
        have hj' : G.adj x.2.1 x.1 := (G.mem_vnNeighbors x.1 x.2.1).mp (Finset.mem_erase.mp hx2.1).2
        SimpleGraph.Walk.cons ((G.toSimpleGraph_adj_inl_inr j x.1).mpr hi)
          (SimpleGraph.Walk.cons ((G.toSimpleGraph_adj_inr_inl x.1 x.2.1).mpr hj') x.2.2))
      ?_ ?_ ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter, mem_nbWalksFrom] at hw
      cases w with
      | nil => exact False.elim (hw.2 rfl)
      | @cons _ u₁ _ h₁ w₁ =>
          cases u₁ with
          | inl j' => exact False.elim ((G.toSimpleGraph_adj_inl_inl j j').mp h₁)
          | inr i =>
              cases w₁ with
              | @cons _ u₂ _ h₂ w' =>
                  cases u₂ with
                  | inl j' =>
                      rcases hw with ⟨⟨hlen, hnb, hforb⟩, _⟩
                      have hi_adj : G.adj j i := (G.toSimpleGraph_adj_inl_inr j i).mp h₁
                      have hj'_adj : G.adj j' i := (G.toSimpleGraph_adj_inr_inl i j').mp h₂
                      have hnb0 : (s(Sum.inl j, Sum.inr i) ::
                          s(Sum.inr i, Sum.inl j') :: w'.edges).IsChain (· ≠ ·) := by
                        simpa [IsNonBacktracking, SimpleGraph.Walk.edges_cons] using hnb
                      have hnb1 := List.isChain_cons.mp hnb0
                      have hj'_ne : j' ≠ j :=
                        ((sym2_inl_inr_ne_inr_inl j j' i).mp
                          (hnb1.1 s(Sum.inr i, Sum.inl j') rfl)).symm
                      have hforb' : forbidden ≠ some i := fun hfeq ↦
                        hforb i hfeq (by simp [SimpleGraph.Walk.edges_cons])
                      have hnb2 := List.isChain_cons.mp hnb1.2
                      have hw'_forb : ∀ i₀, some i = some i₀ →
                          w'.edges.head? ≠ some s(Sum.inl j', Sum.inr i₀) := by
                        intro i₀ hi₀; cases hi₀
                        cases hw'_edges : w'.edges with
                        | nil => simp
                        | cons e rest =>
                            have hne := hnb2.1 e (by simp [hw'_edges])
                            simp only [List.head?_cons, ne_eq, Option.some.injEq]
                            intro heq; rw [heq, Sym2.eq_swap] at hne; exact hne rfl
                      have hlen' : w'.length ≤ 2 * r := by
                        simp only [SimpleGraph.Walk.length_cons] at hlen; omega
                      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
                        ⟨(G.mem_checkNeighbors j i).mpr hi_adj, hforb'⟩,
                        Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr
                          ⟨hj'_ne, (G.mem_vnNeighbors i j').mpr hj'_adj⟩,
                          (mem_nbWalksFrom G).mpr ⟨hlen', hnb2.2, hw'_forb⟩⟩⟩
                  | inr i' => exact False.elim ((G.toSimpleGraph_adj_inr_inr i i').mp h₂)
    · intro x hx
      rcases x with ⟨i, ⟨j', w'⟩⟩
      simp only [T, Finset.mem_sigma, Finset.mem_filter, Finset.mem_erase,
        G.mem_checkNeighbors, G.mem_vnNeighbors, mem_nbWalksFrom] at hx
      rcases hx with ⟨⟨_, hforb'⟩, ⟨hj'_ne, _⟩, hlen', hnb', hw'_forb⟩
      refine Finset.mem_filter.mpr ⟨(mem_nbWalksFrom G).mpr ⟨?_, ?_, ?_⟩, by simp⟩
      · simp only [SimpleGraph.Walk.length_cons]; omega
      · simp only [IsNonBacktracking, SimpleGraph.Walk.edges_cons]
        refine List.IsChain.cons_of_ne_nil (List.cons_ne_nil _ _) ?_
          ((sym2_inl_inr_ne_inr_inl j j' i).mpr hj'_ne.symm)
        refine List.IsChain.cons hnb' fun e he ↦ ?_
        cases hw'_edges : w'.edges with
        | nil => simp [hw'_edges] at he
        | cons e' rest =>
            rw [hw'_edges, List.head?_cons, Option.mem_some_iff] at he
            subst e
            have hne := hw'_forb i rfl
            rw [hw'_edges, List.head?_cons, ne_eq, Option.some.injEq] at hne
            intro heq; rw [← heq, Sym2.eq_swap] at hne; exact hne rfl
      · intro i₀ hi₀
        simp only [SimpleGraph.Walk.edges_cons, List.head?_cons, ne_eq, Option.some.injEq]
        intro heq
        have hii₀ : i = i₀ :=
          not_not.mp ((sym2_inl_inr_ne_inl_inr j i i₀).not.mp (not_not.mpr heq))
        exact hforb' (hi₀.trans (congrArg some hii₀.symm))
    · intro w hw
      cases w with
      | nil => exact False.elim ((Finset.mem_filter.mp hw).2 rfl)
      | @cons _ u₁ _ h₁ w₁ =>
          cases u₁ with
          | inl j' => exact False.elim ((G.toSimpleGraph_adj_inl_inl j j').mp h₁)
          | inr i =>
              cases w₁ with
              | @cons _ u₂ _ h₂ w' =>
                  cases u₂ with
                  | inl j' => rfl
                  | inr i' => exact False.elim ((G.toSimpleGraph_adj_inr_inr i i').mp h₂)
    · intro x _; rcases x with ⟨i, ⟨j', w'⟩⟩; rfl
    · intro w hw
      cases w with
      | nil => exact False.elim ((Finset.mem_filter.mp hw).2 rfl)
      | @cons _ u₁ _ h₁ w₁ =>
          cases u₁ with
          | inl j' => exact False.elim ((G.toSimpleGraph_adj_inl_inl j j').mp h₁)
          | inr i =>
              cases w₁ with
              | @cons _ u₂ _ h₂ w' =>
                  cases u₂ with
                  | inl j' => rfl
                  | inr i' => exact False.elim ((G.toSimpleGraph_adj_inr_inr i i').mp h₂)

private lemma varToCheckFDeriv_single_eq_sum (r : ℕ) (ℓ₀ : V → ℝ) (j : V) (i : C) (j₁ : V) :
    varToCheckFDeriv G r ℓ₀ j i (Pi.single j₁ 1) =
      ∑ w ∈ nbWalksFrom G r j (some i) j₁, revWalkWeight G r ℓ₀ w := by
  induction r generalizing j i with
  | zero =>
      rw [nbWalksFrom_zero]
      simp [Pi.single_apply, eq_comm]
  | succ r ih =>
      rw [nbWalksFrom_succ]
      simp only [varToCheckFDeriv_succ, add_apply, ContinuousLinearMap.proj_apply,
        sum_apply, smul_apply, smul_eq_mul, Pi.single_apply, eq_comm (a := j) (b := j₁)]
      congr 1
      have hfilt : (G.checkNeighbors j).filter (fun i' ↦ (some i : Option C) ≠ some i') =
          (G.checkNeighbors j).erase i := by
        ext i'; simp [and_comm, eq_comm]
      rw [hfilt]
      refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [ih j' i']

/-- Exact non-backtracking walk chain-rule expansion of the directional derivative of
`bpPosteriorLLR G R · j` along `Pi.single j₁ 1` for ALL `R : ℕ`. -/
theorem fderiv_bpPosteriorLLR_eq_sum_nonBacktrackingWalks
    (hdeg : ∀ i : C, 2 ≤ (G.vnNeighbors i).card) (R : ℕ) (ℓ₀ : V → ℝ) (j j₁ : V) :
    fderiv ℝ (fun ℓ : V → ℝ ↦ bpPosteriorLLR G R ℓ j) ℓ₀ (Pi.single j₁ 1) =
      ∑ w ∈ nonBacktrackingWalks G (2 * R) (Sum.inl j₁) (Sum.inl j), walkWeight G R ℓ₀ w := by
  rw [(hasFDerivAt_bpPosteriorLLR G hdeg R ℓ₀ j).fderiv]
  have hsum_nb :
      (∑ w ∈ nbWalksFrom G R j none j₁, revWalkWeight G R ℓ₀ w) =
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j (Pi.single j₁ 1) +
        ∑ i ∈ G.checkNeighbors j, checkToVarFDeriv G R ℓ₀ i j (Pi.single j₁ 1) := by
    cases R with
    | zero =>
        rw [nbWalksFrom_zero]
        simp [Pi.single_apply]
    | succ r =>
        rw [nbWalksFrom_succ]
        have hfilt : (G.checkNeighbors j).filter (fun i ↦ (none : Option C) ≠ some i) =
            G.checkNeighbors j := by
          ext i; simp
        rw [hfilt]
        simp only [ContinuousLinearMap.proj_apply, Pi.single_apply, eq_comm (a := j) (b := j₁),
          checkToVarFDeriv_succ, sum_apply, smul_apply, smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [varToCheckFDeriv_single_eq_sum]
  simp only [add_apply, sum_apply]
  rw [← hsum_nb]
  refine Finset.sum_bij'
    (fun w _ ↦ w.reverse)
    (fun w _ ↦ w.reverse)
    (fun w hw ↦ ?_)
    (fun w hw ↦ ?_)
    (fun w _ ↦ SimpleGraph.Walk.reverse_reverse w)
    (fun w _ ↦ SimpleGraph.Walk.reverse_reverse w)
    (fun w _ ↦ by simp [walkWeight])
  · rw [mem_nbWalksFrom] at hw
    exact (mem_nonBacktrackingWalks G).mpr
      ⟨by simpa using hw.1, (isNonBacktracking_reverse w).mpr hw.2.1⟩
  · rw [mem_nonBacktrackingWalks] at hw
    exact (mem_nbWalksFrom G).mpr
      ⟨by simpa using hw.1, (isNonBacktracking_reverse w).mpr hw.2, fun _ h ↦ by cases h⟩

end TannerWalks

end NonBacktrackingWalks

section GirthJacobian

private noncomputable def scaleLLR {d : ℕ} (E : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  fun k ↦ 2 * Real.sqrt E * s k / M k k

private lemma hasFDerivAt_scaleLLR {d : ℕ} (E : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (scaleLLR E M)
      (ContinuousLinearMap.pi fun k ↦
        (2 * Real.sqrt E / M k k) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap)) s := by
  refine hasFDerivAt_pi.mpr fun k ↦ ?_
  have hproj : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin d) ↦ v k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap) s :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) k).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap).hasFDerivAt
  simpa [scaleLLR, div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using
    hproj.const_mul (2 * Real.sqrt E / M k k)

/-- Exact coordinate Jacobian entry `fderiv ℝ (bpDenoiser G R E M) s (EuclideanSpace.single j₁ 1) j`
expressed as `(M j₁ j₁)⁻¹ * (E - (bpDenoiser G R E M s j) ^ 2)` times the sum of non-backtracking
walk weights of length `≤ 2 * R` from `Sum.inl j₁` to `Sum.inl j`. -/
theorem fderiv_bpDenoiser_apply {m d : ℕ} (G : CodingTheory.TannerGraph (Fin d) (Fin m))
    (hdeg : ∀ i : Fin m, 2 ≤ (G.vnNeighbors i).card)
    (R : ℕ) {E : ℝ} (hE : 0 ≤ E) (M : Matrix (Fin d) (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (j j₁ : Fin d) (hM : M j₁ j₁ ≠ 0) :
    fderiv ℝ (bpDenoiser G R E M) s (EuclideanSpace.single j₁ 1) j =
      (M j₁ j₁)⁻¹ * (E - (bpDenoiser G R E M s j) ^ 2) *
        ∑ w ∈ nonBacktrackingWalks G (2 * R) (Sum.inl j₁) (Sum.inl j),
          walkWeight G R (fun k ↦ 2 * Real.sqrt E * s k / M k k) w := by
  have heq : bpDenoiser G R E M =
      fun s' ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm
        (fun j' ↦ bpDenoiseCoord G R E (scaleLLR E M s') j') := by
    ext s' j'; rw [bpDenoiser_apply]; rfl
  have hllr := (hasFDerivAt_bpPosteriorLLR G hdeg R (scaleLLR E M s) j).comp s
    (hasFDerivAt_scaleLLR E M s)
  have hhalf : HasFDerivAt (fun s' ↦ bpPosteriorLLR G R (scaleLLR E M s') j / 2)
      ((1 / 2 : ℝ) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j +
        ∑ i ∈ G.checkNeighbors j, checkToVarFDeriv G R (scaleLLR E M s) i j).comp
        (fderiv ℝ (scaleLLR E M) s))) s := by
    rw [(hasFDerivAt_scaleLLR E M s).fderiv]
    simpa [div_eq_inv_mul] using hllr.const_mul (1 / 2 : ℝ)
  have htanh := (hasDerivAt_tanh_one_sub_sq'
    (bpPosteriorLLR G R (scaleLLR E M s) j / 2)).comp_hasFDerivAt s hhalf
  have hcoord : HasFDerivAt (fun s' ↦ bpDenoiseCoord G R E (scaleLLR E M s') j)
      ((Real.sqrt E * ((1 - Real.tanh (bpPosteriorLLR G R (scaleLLR E M s) j / 2) ^ 2) *
        (1 / 2))) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j +
          ∑ i ∈ G.checkNeighbors j, checkToVarFDeriv G R (scaleLLR E M s) i j).comp
          (fderiv ℝ (scaleLLR E M) s))) s := by
    simpa [bpDenoiseCoord_def, smul_smul, mul_assoc] using htanh.const_mul (Real.sqrt E)
  have hfull : HasFDerivAt (bpDenoiser G R E M)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j' ↦ fderiv ℝ
          (fun s' ↦ bpDenoiseCoord G R E (scaleLLR E M s') j') s)) s := by
    rw [heq]
    refine (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp s
      (hasFDerivAt_pi.mpr fun j' ↦ ?_)
    have hj' := (hasFDerivAt_bpPosteriorLLR G hdeg R (scaleLLR E M s) j').comp s
      (hasFDerivAt_scaleLLR E M s)
    have hhalf' : HasFDerivAt (fun s' ↦ bpPosteriorLLR G R (scaleLLR E M s') j' / 2)
        ((1 / 2 : ℝ) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j' +
          ∑ i ∈ G.checkNeighbors j', checkToVarFDeriv G R (scaleLLR E M s) i j').comp
          (fderiv ℝ (scaleLLR E M) s))) s := by
      rw [(hasFDerivAt_scaleLLR E M s).fderiv]
      simpa [div_eq_inv_mul] using hj'.const_mul (1 / 2 : ℝ)
    have htanh' := (hasDerivAt_tanh_one_sub_sq'
      (bpPosteriorLLR G R (scaleLLR E M s) j' / 2)).comp_hasFDerivAt s hhalf'
    have hc' := htanh'.const_mul (Real.sqrt E)
    simp only [bpDenoiseCoord_def]
    exact hc'.differentiableAt.hasFDerivAt
  rw [hfull.fderiv, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ (fun s' ↦ bpDenoiseCoord G R E (scaleLLR E M s') j) s)
    (EuclideanSpace.single j₁ 1) = _
  rw [hcoord.fderiv]
  have hsingle : fderiv ℝ (scaleLLR E M) s (EuclideanSpace.single j₁ 1) =
      (2 * Real.sqrt E / M j₁ j₁) • Pi.single j₁ (1 : ℝ) := by
    rw [(hasFDerivAt_scaleLLR E M s).fderiv]
    ext k
    simp only [ContinuousLinearMap.pi_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hk : k = j₁
    · subst hk; simp
    · simp [hk]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    hsingle, ContinuousLinearMap.map_smul, smul_eq_mul]
  have hllr_eq :
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j +
        ∑ i ∈ G.checkNeighbors j, checkToVarFDeriv G R (scaleLLR E M s) i j)
          (Pi.single j₁ (1 : ℝ)) =
        fderiv ℝ (fun ℓ : Fin d → ℝ ↦ bpPosteriorLLR G R ℓ j)
          (scaleLLR E M s) (Pi.single j₁ 1) := by
    rw [(hasFDerivAt_bpPosteriorLLR G hdeg R (scaleLLR E M s) j).fderiv]
  rw [hllr_eq, fderiv_bpPosteriorLLR_eq_sum_nonBacktrackingWalks G hdeg R
    (scaleLLR E M s) j j₁]
  have hden_eq : bpDenoiser G R E M s j =
      Real.sqrt E * Real.tanh (bpPosteriorLLR G R (scaleLLR E M s) j / 2) := by
    rw [bpDenoiser_apply, bpDenoiseCoord_def]; rfl
  rw [hden_eq]
  set u := bpPosteriorLLR G R (scaleLLR E M s) j / 2
  have halg : Real.sqrt E * ((1 - Real.tanh u ^ 2) * (1 / 2)) * (2 * Real.sqrt E / M j₁ j₁) =
      (M j₁ j₁)⁻¹ * (E - (Real.sqrt E * Real.tanh u) ^ 2) := by
    calc Real.sqrt E * ((1 - Real.tanh u ^ 2) * (1 / 2)) * (2 * Real.sqrt E / M j₁ j₁)
        = (M j₁ j₁)⁻¹ * (Real.sqrt E * Real.sqrt E * (1 - Real.tanh u ^ 2)) := by ring
      _ = (M j₁ j₁)⁻¹ * (E * (1 - Real.tanh u ^ 2)) := by rw [Real.mul_self_sqrt hE]
      _ = (M j₁ j₁)⁻¹ * (E - (Real.sqrt E * Real.tanh u) ^ 2) := by
          rw [mul_pow, Real.sq_sqrt hE]; ring
  rw [← mul_assoc]
  calc
    Real.sqrt E * ((1 - Real.tanh u ^ 2) * (1 / 2)) * (2 * Real.sqrt E / M j₁ j₁) *
        ∑ w ∈ nonBacktrackingWalks G (2 * R) (Sum.inl j₁) (Sum.inl j),
          walkWeight G R (scaleLLR E M s) w
      = (M j₁ j₁)⁻¹ * (E - (Real.sqrt E * Real.tanh u) ^ 2) *
          ∑ w ∈ nonBacktrackingWalks G (2 * R) (Sum.inl j₁) (Sum.inl j),
            walkWeight G R (scaleLLR E M s) w := by rw [halg]
    _ = (M j₁ j₁)⁻¹ * (E - (Real.sqrt E * Real.tanh u) ^ 2) *
          ∑ w ∈ nonBacktrackingWalks G (2 * R) (Sum.inl j₁) (Sum.inl j),
            walkWeight G R (fun k ↦ 2 * Real.sqrt E * s k / M k k) w := rfl

/-- **Diagonal BP Jacobian Theorem**: When `(2 * R : ℕ∞) < G.toSimpleGraph.egirth`, every
diagonal entry of the Fréchet Jacobian of `bpDenoiser G R E M` equals
`(M j j)⁻¹ * (E - (bpDenoiser G R E M s j) ^ 2)`. -/
theorem fderiv_bpDenoiser_diag {m d : ℕ} (G : CodingTheory.TannerGraph (Fin d) (Fin m))
    (hdeg : ∀ i : Fin m, 2 ≤ (G.vnNeighbors i).card)
    {R : ℕ} (hR : (2 * R : ℕ∞) < G.toSimpleGraph.egirth)
    {E : ℝ} (hE : 0 ≤ E) (M : Matrix (Fin d) (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (j : Fin d) (hM : M j j ≠ 0) :
    fderiv ℝ (bpDenoiser G R E M) s (EuclideanSpace.single j 1) j =
      (M j j)⁻¹ * (E - (bpDenoiser G R E M s j) ^ 2) := by
  rw [fderiv_bpDenoiser_apply G hdeg R hE M s j j hM]
  have hset : nonBacktrackingWalks G (2 * R) (Sum.inl j) (Sum.inl j) =
      {SimpleGraph.Walk.nil} := by
    ext w
    rw [mem_nonBacktrackingWalks, Finset.mem_singleton]
    constructor
    · rintro ⟨hlen, hnb⟩
      have hlt : (w.length + (SimpleGraph.Walk.nil :
          G.toSimpleGraph.Walk (Sum.inl j) (Sum.inl j)).length : ℕ∞) <
          G.toSimpleGraph.egirth := by
        simpa using lt_of_le_of_lt (Nat.cast_le.mpr hlen) hR
      exact eq_of_isNonBacktracking_of_add_length_lt_egirth w SimpleGraph.Walk.nil hnb
        (isNonBacktracking_nil _) hlt
    · rintro rfl
      simp
  rw [hset, Finset.sum_singleton]
  simp [walkWeight]

/-- **Diagonal BP Jacobian at `R = 0`**: Unconditional diagonal Jacobian formula for zero-round
belief propagation without any explicit girth hypothesis. -/
theorem fderiv_bpDenoiser_diag_zero {m d : ℕ} (G : CodingTheory.TannerGraph (Fin d) (Fin m))
    (hdeg : ∀ i : Fin m, 2 ≤ (G.vnNeighbors i).card)
    {E : ℝ} (hE : 0 ≤ E) (M : Matrix (Fin d) (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) (j : Fin d) (hM : M j j ≠ 0) :
    fderiv ℝ (bpDenoiser G 0 E M) s (EuclideanSpace.single j 1) j =
      (M j j)⁻¹ * (E - (bpDenoiser G 0 E M s j) ^ 2) :=
  fderiv_bpDenoiser_diag G hdeg
    (lt_of_lt_of_le (by simp) (SimpleGraph.three_le_egirth (G := G.toSimpleGraph))) hE M s j hM

/-- **Off-Diagonal BP Jacobian Theorem**: When `(4 * R : ℕ∞) < G.toSimpleGraph.egirth` and
`j ≠ j₁`, there exists `C ∈ Set.Ioc (-1 : ℝ) 1` (with `C = 0` when no non-backtracking walk of
length `≤ 2 * R` connects `Sum.inl j₁` and `Sum.inl j`) such that
`fderiv ℝ (bpDenoiser G R E M) s (EuclideanSpace.single j₁ 1) j` equals
`(M j₁ j₁)⁻¹ * (E - (bpDenoiser G R E M s j) ^ 2) * C`. -/
theorem fderiv_bpDenoiser_offDiag {m d : ℕ} (G : CodingTheory.TannerGraph (Fin d) (Fin m))
    (hdeg : ∀ i : Fin m, 2 ≤ (G.vnNeighbors i).card)
    {R : ℕ} (hR : (4 * R : ℕ∞) < G.toSimpleGraph.egirth)
    {E : ℝ} (hE : 0 ≤ E) (M : Matrix (Fin d) (Fin d) ℝ)
    (s : EuclideanSpace ℝ (Fin d)) {j j₁ : Fin d} (_hne : j ≠ j₁) (hM : M j₁ j₁ ≠ 0) :
    ∃ C ∈ Set.Ioc (-1 : ℝ) 1,
      ((∀ w : G.toSimpleGraph.Walk (Sum.inl j₁) (Sum.inl j),
          IsNonBacktracking w → ¬ w.length ≤ 2 * R) → C = 0) ∧
        fderiv ℝ (bpDenoiser G R E M) s (EuclideanSpace.single j₁ 1) j =
          (M j₁ j₁)⁻¹ * (E - (bpDenoiser G R E M s j) ^ 2) * C := by
  let S := nonBacktrackingWalks G (2 * R) (Sum.inl j₁) (Sum.inl j)
  let C : ℝ := ∑ w ∈ S, walkWeight G R (fun k ↦ 2 * Real.sqrt E * s k / M k k) w
  have hcard : S.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun p hp q hq ↦ ?_
    rw [mem_nonBacktrackingWalks] at hp hq
    have hsum_le : p.length + q.length ≤ 4 * R := by omega
    exact eq_of_isNonBacktracking_of_add_length_lt_egirth p q hp.2 hq.2
      (lt_of_le_of_lt (Nat.cast_le.mpr hsum_le) hR)
  have hC_mem : C ∈ Set.Ioc (-1 : ℝ) 1 := by
    rcases S.eq_empty_or_nonempty with hS_eq | ⟨w₀, hw₀_mem⟩
    · simp [C, hS_eq]
    · have hS_eq : S = {w₀} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hw₀_mem, fun w hw ↦ Finset.card_le_one.mp hcard w hw w₀ hw₀_mem⟩
      simp only [C, hS_eq, Finset.sum_singleton]
      exact walkWeight_mem_Ioc G R _ w₀
  refine ⟨C, hC_mem, fun hnone ↦ ?_, fderiv_bpDenoiser_apply G hdeg R hE M s j j₁ hM⟩
  have hS_empty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
    hnone w ((mem_nonBacktrackingWalks G).mp hw).2 ((mem_nonBacktrackingWalks G).mp hw).1
  simp [C, hS_empty]

end GirthJacobian

/-! ### Binary codeword sign-flip equivariance -/

section SignFlipEquivariance

/-- Coordinate sign-flip involution on `EuclideanSpace ℝ (Fin d)` indexed by a binary vector
`b : Fin d → ZMod 2`, negating coordinate `j` when `b j ≠ 0`. -/
def signFlip {d : ℕ} (b : Fin d → ZMod 2) (s : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ if b j = 0 then s j else -s j

@[simp]
theorem signFlip_apply {d : ℕ} (b : Fin d → ZMod 2) (s : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    signFlip b s j = if b j = 0 then s j else -s j := by
  rfl

private def zmodSign (z : ZMod 2) : ℝ :=
  if z = 0 then 1 else -1

private lemma zmodSign_zero : zmodSign 0 = 1 := by
  rfl

private lemma zmodSign_one : zmodSign 1 = -1 := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  simp [zmodSign, h1]

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

private lemma zmodSign_mul_self (z : ZMod 2) : zmodSign z * zmodSign z = 1 := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl
  · simp [zmodSign_zero]
  · simp [zmodSign_one]

private lemma zmodSign_add (x y : ZMod 2) : zmodSign (x + y) = zmodSign x * zmodSign y := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one y with rfl | rfl
  · simp [zmodSign_zero]
  · simp [zmodSign_zero, zmodSign_one]
  · simp [zmodSign_zero, zmodSign_one]
  · have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h2, zmodSign_zero, zmodSign_one]
    norm_num

private lemma prod_zmodSign_eq {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (∏ i ∈ s, zmodSign (f i)) = zmodSign (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [zmodSign_zero]
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zmodSign_add]

private lemma tanh_zmodSign_mul (z : ZMod 2) (x : ℝ) :
    Real.tanh (zmodSign z * x) = zmodSign z * Real.tanh x := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl
  · simp [zmodSign_zero]
  · simp [zmodSign_one]

private lemma artanh_zmodSign_mul (z : ZMod 2) (x : ℝ) :
    Real.artanh (zmodSign z * x) = zmodSign z * Real.artanh x := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl
  · simp [zmodSign_zero]
  · simp [zmodSign_one, Real.artanh_neg_eq_neg_artanh]

private lemma prod_erase_zmodSign_of_codeword {m d : ℕ} (H : Matrix (Fin m) (Fin d) (ZMod 2))
    {b : Fin d → ZMod 2} (hb : H *ᵥ b = 0) {i : Fin m} {j : Fin d}
    (hj : j ∈ (CodingTheory.TannerGraph.ofMatrix H).vnNeighbors i) :
    (∏ j' ∈ ((CodingTheory.TannerGraph.ofMatrix H).vnNeighbors i).erase j,
      zmodSign (b j')) = zmodSign (b j) := by
  have hsum_all : (∑ j' ∈ (CodingTheory.TannerGraph.ofMatrix H).vnNeighbors i, b j') = 0 := by
    have hrow : (∑ j' : Fin d, H i j' * b j') = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hb i
    have hterm : ∀ j' : Fin d,
        H i j' * b j' =
          if j' ∈ (CodingTheory.TannerGraph.ofMatrix H).vnNeighbors i then b j'
          else 0 := by
      intro j'
      split_ifs with hj'
      · rw [CodingTheory.TannerGraph.mem_vnNeighbors,
          CodingTheory.TannerGraph.ofMatrix_adj] at hj'
        rcases zmod2_eq_zero_or_one (H i j') with h0 | h1
        · exact False.elim (hj' h0)
        · rw [h1, one_mul]
      · rw [CodingTheory.TannerGraph.mem_vnNeighbors, CodingTheory.TannerGraph.ofMatrix_adj,
          not_not] at hj'
        rw [hj', zero_mul]
    rw [← Finset.univ_inter ((CodingTheory.TannerGraph.ofMatrix H).vnNeighbors i),
      ← Finset.filter_mem_eq_inter, Finset.sum_filter,
      Finset.sum_congr rfl fun j' _ ↦ (hterm j').symm]
    exact hrow
  have hprod_all :
      (∏ j' ∈ (CodingTheory.TannerGraph.ofMatrix H).vnNeighbors i, zmodSign (b j')) = 1 := by
    rw [prod_zmodSign_eq, hsum_all, zmodSign_zero]
  rw [← Finset.mul_prod_erase _ _ hj] at hprod_all
  calc (∏ j' ∈ ((CodingTheory.TannerGraph.ofMatrix H).vnNeighbors i).erase j,
          zmodSign (b j'))
      = zmodSign (b j) * (zmodSign (b j) *
          ∏ j' ∈ ((CodingTheory.TannerGraph.ofMatrix H).vnNeighbors i).erase j,
            zmodSign (b j')) := by
          rw [← mul_assoc, zmodSign_mul_self, one_mul]
    _ = zmodSign (b j) := by rw [hprod_all, mul_one]

private lemma msg_signFlip_aux {m d : ℕ} (H : Matrix (Fin m) (Fin d) (ZMod 2))
    {b : Fin d → ZMod 2} (hb : H *ᵥ b = 0) (r : ℕ) (ℓ₀ : Fin d → ℝ) :
    let G := CodingTheory.TannerGraph.ofMatrix H
    (∀ j i, varToCheckMsg G r (fun k ↦ zmodSign (b k) * ℓ₀ k) j i =
      zmodSign (b j) * varToCheckMsg G r ℓ₀ j i) ∧
    (∀ i j, G.adj j i → checkToVarMsg G r (fun k ↦ zmodSign (b k) * ℓ₀ k) i j =
      zmodSign (b j) * checkToVarMsg G r ℓ₀ i j) := by
  intro G
  induction r with
  | zero => simp
  | succ r ih =>
      have hcheck : ∀ i j, G.adj j i →
          checkToVarMsg G (r + 1) (fun k ↦ zmodSign (b k) * ℓ₀ k) i j =
            zmodSign (b j) * checkToVarMsg G (r + 1) ℓ₀ i j := by
        intro i j hadj
        simp only [checkToVarMsg_succ]
        have hterm : ∀ j' ∈ (G.vnNeighbors i).erase j,
            Real.tanh (varToCheckMsg G r (fun k ↦ zmodSign (b k) * ℓ₀ k) j' i / 2) =
              zmodSign (b j') * Real.tanh (varToCheckMsg G r ℓ₀ j' i / 2) := by
          intro j' _; rw [ih.1 j' i, mul_div_assoc, tanh_zmodSign_mul]
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib,
          prod_erase_zmodSign_of_codeword H hb ((G.mem_vnNeighbors i j).mpr hadj),
          artanh_zmodSign_mul]
        ring
      refine ⟨fun j i ↦ ?_, hcheck⟩
      simp only [varToCheckMsg_succ]
      have hterm : ∀ i' ∈ (G.checkNeighbors j).erase i,
          checkToVarMsg G (r + 1) (fun k ↦ zmodSign (b k) * ℓ₀ k) i' j =
            zmodSign (b j) * checkToVarMsg G (r + 1) ℓ₀ i' j :=
        fun i' hi' ↦ hcheck i' j ((G.mem_checkNeighbors j i').mp (Finset.mem_erase.mp hi').2)
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← mul_add]

/-- **Binary Codeword Sign-Flip Equivariance**: When `G = CodingTheory.TannerGraph.ofMatrix H`
and `b` is a codeword (`H *ᵥ b = 0`), the BP denoiser commutes with `signFlip b`. -/
theorem bpDenoiser_signFlip {m d : ℕ} {G : CodingTheory.TannerGraph (Fin d) (Fin m)}
    {H : Matrix (Fin m) (Fin d) (ZMod 2)} (hG : G = CodingTheory.TannerGraph.ofMatrix H)
    {b : Fin d → ZMod 2} (hb : H *ᵥ b = 0)
    (R : ℕ) (E : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    bpDenoiser G R E M (signFlip b s) = signFlip b (bpDenoiser G R E M s) := by
  subst hG
  ext j
  simp only [bpDenoiser_apply, signFlip_apply]
  set ℓ₀ : Fin d → ℝ := fun k ↦ 2 * Real.sqrt E * s k / M k k
  have hℓ_eq : (fun k ↦ 2 * Real.sqrt E * (if b k = 0 then s k else -s k) / M k k) =
      fun k ↦ zmodSign (b k) * ℓ₀ k := by
    ext k
    by_cases hbk : b k = 0 <;> simp [zmodSign, hbk, ℓ₀]
    ring
  rw [hℓ_eq]
  simp only [bpDenoiseCoord_def, bpPosteriorLLR_def]
  have hsum : (∑ i ∈ (CodingTheory.TannerGraph.ofMatrix H).checkNeighbors j,
      checkToVarMsg (CodingTheory.TannerGraph.ofMatrix H) R
        (fun k ↦ zmodSign (b k) * ℓ₀ k) i j) =
      zmodSign (b j) * ∑ i ∈ (CodingTheory.TannerGraph.ofMatrix H).checkNeighbors j,
        checkToVarMsg (CodingTheory.TannerGraph.ofMatrix H) R ℓ₀ i j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦
      (msg_signFlip_aux H hb R ℓ₀).2 i j
        (((CodingTheory.TannerGraph.ofMatrix H).mem_checkNeighbors j i).mp hi)
  rw [hsum, ← mul_add, mul_div_assoc, tanh_zmodSign_mul]
  by_cases hbj : b j = 0 <;> simp [zmodSign, hbj]

end SignFlipEquivariance

/-! ### Concrete non-vacuity witness on a binary parity-check Tanner graph -/

section NonVacuityWitness

private def witnessParityMatrix : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
  Matrix.of fun i j ↦
    if (i.val = 0 ∧ j.val ≤ 2) ∨ (i.val = 1 ∧ 2 ≤ j.val) then 1 else 0

private def witnessCodeword : Fin 4 → ZMod 2 :=
  fun j ↦ if j.val ≤ 1 then 1 else 0

private lemma witness_adj_iff (x y : Fin 4 ⊕ Fin 2) :
    (CodingTheory.TannerGraph.ofMatrix witnessParityMatrix).toSimpleGraph.Adj x y ↔
      (x = Sum.inr 0 ∧ (y = Sum.inl 0 ∨ y = Sum.inl 1 ∨ y = Sum.inl 2)) ∨
      (x = Sum.inr 1 ∧ (y = Sum.inl 2 ∨ y = Sum.inl 3)) ∨
      (y = Sum.inr 0 ∧ (x = Sum.inl 0 ∨ x = Sum.inl 1 ∨ x = Sum.inl 2)) ∨
      (y = Sum.inr 1 ∧ (x = Sum.inl 2 ∨ x = Sum.inl 3)) := by
  revert x y; decide

private lemma witness_adj_deg_one {x y₁ y₂ : Fin 4 ⊕ Fin 2}
    (hx : x = Sum.inl 0 ∨ x = Sum.inl 1 ∨ x = Sum.inl 3)
    (h₁ : (CodingTheory.TannerGraph.ofMatrix witnessParityMatrix).toSimpleGraph.Adj x y₁)
    (h₂ : (CodingTheory.TannerGraph.ofMatrix witnessParityMatrix).toSimpleGraph.Adj x y₂) :
    y₁ = y₂ := by
  rw [witness_adj_iff] at h₁ h₂
  rcases hx with rfl | rfl | rfl <;> aesop

private lemma witness_adj_check1 {y : Fin 4 ⊕ Fin 2}
    (h : (CodingTheory.TannerGraph.ofMatrix witnessParityMatrix).toSimpleGraph.Adj
      (Sum.inr 1) y) :
    y = Sum.inl 2 ∨ y = Sum.inl 3 := by
  rw [witness_adj_iff] at h
  aesop

/-- Concrete intended-domain non-vacuity witness: a non-degenerate `(2, 4)` binary parity-check
Tanner graph whose check nodes all have degree `≥ 2`, whose girth exceeds `4 * 1` (in fact it is
acyclic), and which admits a nonzero codeword `b ≠ 0` satisfying `bpDenoiser_signFlip` as well as
the diagonal and off-diagonal Jacobian formulas. -/
private theorem exists_nontrivial_tanner_jacobian_and_signFlip_witness :
    ∃ (H : Matrix (Fin 2) (Fin 4) (ZMod 2)) (b : Fin 4 → ZMod 2),
      b ≠ 0 ∧ H *ᵥ b = 0 ∧
      (∀ i : Fin 2,
        2 ≤ ((CodingTheory.TannerGraph.ofMatrix H).vnNeighbors i).card) ∧
      ((4 * 1 : ℕ∞) <
        (CodingTheory.TannerGraph.ofMatrix H).toSimpleGraph.egirth) := by
  refine ⟨witnessParityMatrix, witnessCodeword, ?_, ?_, ?_, ?_⟩
  · intro hb
    have h0 := congrFun hb 0
    revert h0; decide
  · ext i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · have hacyc :
        (CodingTheory.TannerGraph.ofMatrix witnessParityMatrix).toSimpleGraph.IsAcyclic := by
      intro u c hc
      have hmem_core : ∀ x ∈ c.support, x = Sum.inr 0 ∨ x = Sum.inl 2 := by
        intro x hx
        let c' := c.rotate x hx
        have hc' : c'.IsCycle := hc.rotate hx
        have hnot_deg1 : ∀ z : Fin 4 ⊕ Fin 2,
            (z = Sum.inl 0 ∨ z = Sum.inl 1 ∨ z = Sum.inl 3) → z ∉ c'.support := by
          intro z hz hzc
          let cz := c'.rotate z hzc
          have hcz : cz.IsCycle := hc'.rotate hzc
          exact hcz.snd_ne_penultimate
            (witness_adj_deg_one hz (cz.adj_snd hcz.not_nil) (cz.adj_penultimate hcz.not_nil).symm)
        rcases x with j | i
        · fin_cases j <;> dsimp at hx ⊢
          · exact False.elim (hnot_deg1 (Sum.inl 0) (Or.inl rfl) (by simp [c']))
          · exact False.elim (hnot_deg1 (Sum.inl 1) (Or.inr (Or.inl rfl)) (by simp [c']))
          · exact Or.inr rfl
          · exact False.elim (hnot_deg1 (Sum.inl 3) (Or.inr (Or.inr rfl)) (by simp [c']))
        · fin_cases i <;> dsimp at hx ⊢
          · exact Or.inl rfl
          · have hsnd := witness_adj_check1 (c'.adj_snd hc'.not_nil)
            have hpen := witness_adj_check1 (c'.adj_penultimate hc'.not_nil).symm
            rcases hsnd with h1 | h1 <;> rcases hpen with h2 | h2
            · exact False.elim (hc'.snd_ne_penultimate (h1.trans h2.symm))
            · exact False.elim (hnot_deg1 (Sum.inl 3) (Or.inr (Or.inr rfl))
                (h2 ▸ c'.getVert_mem_support (c'.length - 1)))
            · exact False.elim (hnot_deg1 (Sum.inl 3) (Or.inr (Or.inr rfl))
                (h1 ▸ c'.getVert_mem_support 1))
            · exact False.elim (hc'.snd_ne_penultimate (h1.trans h2.symm))
      have hsub :
          c.support.tail.toFinset ⊆ ({Sum.inr 0, Sum.inl 2} : Finset (Fin 4 ⊕ Fin 2)) := by
        intro x hx
        rcases hmem_core x (List.mem_of_mem_tail (List.mem_toFinset.mp hx)) with rfl | rfl <;> simp
      have hcard_le : c.support.tail.toFinset.card ≤ 2 :=
        (Finset.card_le_card hsub).trans Finset.card_le_two
      rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail,
        SimpleGraph.Walk.length_support, Nat.add_sub_cancel] at hcard_le
      have h3 := hc.three_le_length
      omega
    rw [hacyc.egirth_eq_top]
    exact WithTop.coe_lt_top 4

end NonVacuityWitness

end PaperLib.InformationTheory

end
