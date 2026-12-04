module

public import PaperLib.Algebra.ClusterAlgebra.DynkinTreeStructure
public import PaperLib.Algebra.ClusterAlgebra.CycleObstructions
public import PaperLib.Algebra.ClusterAlgebra.DirectedContraction

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Path-Branch Helpers and Left-Leaf Branch Reduction for Degree-2 Extensions

Develops tree-path branch disjointness and arm-cardinality lemmas together with the left-leaf
subcase of the degree-2 branch-vertex reduction (`s₀ = 0`) in the Fomin--Zelevinsky finite-type
classification.

## Main results

* `PaperLib.ClusterAlgebra.exists_tree_of_deg2_branch_pos_left_zero`: reduces a positively
  oriented degree-2 extension whose unique degree-3 tree vertex lies on the interior of the
  connecting path and whose left endpoint is a leaf in the tree to a mutation-equivalent tree.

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

section PathAndBranchHelpers

/-- If a vertex `x` has degree at most `2` and two distinct neighbors `a, b`, then `a` and `b`
are its only neighbors. -/
theorem deg_le_two_adj_iff {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {x a b : V} (hdeg : T.degree x ≤ 2) (ha : T.Adj x a) (hb : T.Adj x b) (hab : a ≠ b) :
    ∀ y : V, T.Adj x y ↔ y = a ∨ y = b := by
  classical
  intro y
  constructor
  · intro hy
    by_contra hnor; push Not at hnor
    have hsub : ({a, b, y} : Finset V) ⊆ T.neighborFinset x := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl <;> assumption
    have hc3 : ({a, b, y} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hnor.2.symm]
      · simp [hab, hnor.1.symm]
    have hle := Finset.card_le_card hsub
    rw [hc3, SimpleGraph.card_neighborFinset_eq_degree] at hle
    omega
  · rintro (rfl | rfl) <;> assumption

/-- A degree-`3` vertex `b` with distinct neighbors `u₁, u₂` has a unique third neighbor `u₃`. -/
theorem deg_eq_three_exists_third {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {b u₁ u₂ : V} (hdeg : T.degree b = 3)
    (h1 : T.Adj b u₁) (h2 : T.Adj b u₂) (h12 : u₁ ≠ u₂) :
    ∃ u₃ : V, T.Adj b u₃ ∧ u₃ ≠ u₁ ∧ u₃ ≠ u₂ ∧
      ∀ y : V, T.Adj b y ↔ y = u₁ ∨ y = u₂ ∨ y = u₃ := by
  classical
  have hcard : (T.neighborFinset b).card = 3 := by
    rwa [SimpleGraph.card_neighborFinset_eq_degree]
  have hne : ((T.neighborFinset b) \ {u₁, u₂}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hem
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hem)
    rw [Finset.card_pair h12, hcard] at hle; omega
  obtain ⟨u₃, hu₃⟩ := hne
  rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hu₃
  refine ⟨u₃, hu₃.1, hu₃.2.1, hu₃.2.2, fun y ↦ ?_⟩
  constructor
  · intro hy
    have hsub3 : ({u₁, u₂, u₃} : Finset V) ⊆ T.neighborFinset b := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl <;> [exact h1; exact h2; exact hu₃.1]
    have hc3 : ({u₁, u₂, u₃} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [Ne.symm hu₃.2.2]
      · simp [h12, Ne.symm hu₃.2.1]
    have heq : ({u₁, u₂, u₃} : Finset V) = T.neighborFinset b :=
      Finset.eq_of_subset_of_card_le hsub3 (by omega)
    have hy' : y ∈ ({u₁, u₂, u₃} : Finset V) :=
      heq.symm ▸ (SimpleGraph.mem_neighborFinset T b y).mpr hy
    simpa [Finset.mem_insert, Finset.mem_singleton] using hy'
  · rintro (rfl | rfl | rfl) <;> [exact h1; exact h2; exact hu₃.1]

private lemma path_isPath_of_le {V : Type*} {T : SimpleGraph V} {m : ℕ}
    (p : Fin (m + 1) → V) (hp_inj : Function.Injective p)
    (hstep : ∀ i : Fin m, T.Adj (p i.castSucc) (p i.succ)) :
    ∀ (d : ℕ) (a : Fin (m + 1)) (had : a.val + d ≤ m),
      ∃ w : T.Walk (p a) (p ⟨a.val + d, by omega⟩),
        w.length = d ∧ w.IsPath ∧
        ∀ z ∈ w.support, ∃ r : Fin (m + 1), a.val ≤ r.val ∧ r.val ≤ a.val + d ∧ z = p r := by
  intro d
  induction d with
  | zero =>
    intro a _
    refine ⟨SimpleGraph.Walk.nil, rfl, SimpleGraph.Walk.IsPath.nil, fun z hz ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    exact ⟨a, le_refl _, le_refl _, hz⟩
  | succ d ihd =>
    intro a had
    obtain ⟨w0, h0len, h0path, h0sup⟩ := ihd ⟨a.val + 1, by omega⟩ (by dsimp; omega)
    have hst : T.Adj (p a) (p ⟨a.val + 1, by omega⟩) := hstep ⟨a.val, by omega⟩
    have hnot : p a ∉ w0.support := fun hmem ↦ by
      rcases h0sup (p a) hmem with ⟨r, hr1, _, heq⟩
      have := congrArg Fin.val (hp_inj heq); dsimp at hr1; omega
    refine ⟨(SimpleGraph.Walk.cons hst w0).copy rfl
      (congrArg p (Fin.ext (by dsimp; omega))), by simp [h0len],
      (SimpleGraph.Walk.isPath_copy _ _ _).mpr (SimpleGraph.Walk.IsPath.cons h0path hnot),
      fun z hz ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons,
      List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact ⟨a, le_refl _, by omega, rfl⟩
    · rcases h0sup z hz' with ⟨r, hr1, hr2, rfl⟩
      exact ⟨r, by dsimp at hr1; omega, by dsimp at hr2; omega, rfl⟩

/-- A simple path in a tree has no chords: any two adjacent vertices on the path are consecutive. -/
theorem path_no_chord {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree) {m : ℕ}
    (p : Fin (m + 1) → V) (hp_inj : Function.Injective p)
    (hstep : ∀ i : Fin m, T.Adj (p i.castSucc) (p i.succ))
    {i j : Fin (m + 1)} (hadj : T.Adj (p i) (p j)) :
    i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  have hdir : ∀ a b : Fin (m + 1), a.val < b.val → T.Adj (p a) (p b) → a.val + 1 = b.val := by
    intro a b hab h
    obtain ⟨w, hlen, hpath, _⟩ := path_isPath_of_le p hp_inj hstep (b.val - a.val) a (by omega)
    have hcopy : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (m + 1)) = b :=
      Fin.ext (by dsimp; omega)
    let w' : T.Walk (p a) (p b) := w.copy rfl (congrArg p hcopy)
    have h1 : (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil).IsPath := by
      rw [SimpleGraph.Walk.cons_isPath_iff]
      exact ⟨SimpleGraph.Walk.IsPath.nil, by simp [h.ne]⟩
    have heq : (⟨w', (SimpleGraph.Walk.isPath_copy _ _ _).mpr hpath⟩ : T.Path (p a) (p b)) =
        ⟨_, h1⟩ :=
      (SimpleGraph.isAcyclic_iff_subsingleton_path.mp hTree.isAcyclic (p a) (p b)).elim _ _
    have hle := congrArg (fun q : T.Path (p a) (p b) ↦ q.1.length) heq
    dsimp only [w'] at hle
    simp only [SimpleGraph.Walk.length_copy, hlen, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil] at hle
    omega
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact Or.inl (hdir i j hlt hadj)
  · exact absurd (congrArg p (Fin.ext heq)) hadj.ne
  · exact Or.inr (hdir j i hgt hadj.symm)

/-- Vertices to the right of `i` on a path lie in `treeBranch T (p i) (p (i + 1))`. -/
theorem path_mem_treeBranch_right {V : Type*} {T : SimpleGraph V} {m : ℕ}
    (p : Fin (m + 1) → V) (hp_inj : Function.Injective p)
    (hstep : ∀ i : Fin m, T.Adj (p i.castSucc) (p i.succ))
    (i : Fin (m + 1)) (hi : i.val < m) :
    ∀ j : Fin (m + 1), i.val < j.val → p j ∈ treeBranch T (p i) (p ⟨i.val + 1, by omega⟩) := by
  intro j hij
  obtain ⟨k, hk⟩ : ∃ k : ℕ, j.val = i.val + 1 + k := ⟨j.val - (i.val + 1), by omega⟩
  induction k generalizing j with
  | zero =>
    have hj : p j = p ⟨i.val + 1, by omega⟩ := congrArg p (Fin.ext (by omega))
    rw [hj]
    exact mem_treeBranch_self (hstep ⟨i.val, hi⟩)
  | succ k ih =>
    have hprev := ih ⟨i.val + 1 + k, by omega⟩ (by dsimp; omega) rfl
    have hadj : T.Adj (p ⟨i.val + 1 + k, by omega⟩) (p j) := by
      have hst := hstep ⟨i.val + 1 + k, by omega⟩
      have hj : p j = p (⟨i.val + 1 + k, by omega⟩ : Fin m).succ :=
        congrArg p (Fin.ext (by dsimp; omega))
      rw [hj]; exact hst
    exact mem_treeBranch_of_adj hprev hadj (hp_inj.ne (by intro h; simp [Fin.ext_iff] at h; omega))

/-- Vertices to the left of `i` on a path lie in `treeBranch T (p i) (p (i - 1))`. -/
theorem path_mem_treeBranch_left {V : Type*} {T : SimpleGraph V} {m : ℕ}
    (p : Fin (m + 1) → V) (hp_inj : Function.Injective p)
    (hstep : ∀ i : Fin m, T.Adj (p i.castSucc) (p i.succ))
    (i : Fin (m + 1)) (hi : 0 < i.val) :
    ∀ j : Fin (m + 1), j.val < i.val → p j ∈ treeBranch T (p i) (p ⟨i.val - 1, by omega⟩) := by
  let q : Fin (m + 1) → V := fun r ↦ p ⟨m - r.val, by omega⟩
  have hq_inj : Function.Injective q := fun a b hab ↦ Fin.ext (by
    have := congrArg Fin.val (hp_inj hab); dsimp at this; omega)
  have hq_step : ∀ r : Fin m, T.Adj (q r.castSucc) (q r.succ) := fun r ↦ by
    have := (hstep ⟨m - 1 - r.val, by omega⟩).symm
    convert this using 2 <;> exact Fin.ext (by dsimp; omega)
  intro j hji
  have h := path_mem_treeBranch_right q hq_inj hq_step ⟨m - i.val, by omega⟩ (by dsimp; omega)
    ⟨m - j.val, by omega⟩ (by dsimp; omega)
  have e1 : q ⟨m - j.val, by omega⟩ = p j := congrArg p (Fin.ext (by dsimp; omega))
  have e2 : q ⟨m - i.val, by omega⟩ = p i := congrArg p (Fin.ext (by dsimp; omega))
  have e3 : q ⟨m - i.val + 1, by omega⟩ = p ⟨i.val - 1, by omega⟩ :=
    congrArg p (Fin.ext (by dsimp; omega))
  rwa [e1, e2, e3] at h

/-- The left-endpoint branch lies in every leftward path branch `treeBranch T (p k) (p (k - 1))`. -/
theorem path_treeBranch_sub_left {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree) {m : ℕ}
    (p : Fin (m + 1) → V) (hp_inj : Function.Injective p)
    (hstep : ∀ i : Fin m, T.Adj (p i.castSucc) (p i.succ)) :
    ∀ (k : ℕ) (hk : k ≤ m) (hpos : 0 < k) (x : V),
      x ∈ treeBranch T (p ⟨1, by omega⟩) (p ⟨0, by omega⟩) →
      x ∈ treeBranch T (p ⟨k, by omega⟩) (p ⟨k - 1, by omega⟩) := by
  intro k
  induction k with
  | zero => intro _ hpos; omega
  | succ k ih =>
    intro hk _ x hx
    cases k with
    | zero => exact hx
    | succ k' =>
      have hx' := ih (by omega) (by omega) x hx
      have h1 : T.Adj (p ⟨k' + 2, by omega⟩) (p ⟨k' + 1, by omega⟩) :=
        (hstep ⟨k' + 1, by omega⟩).symm
      have h2 : T.Adj (p ⟨k' + 1, by omega⟩) (p ⟨k', by omega⟩) :=
        (hstep ⟨k', by omega⟩).symm
      have hne : p ⟨k', by omega⟩ ≠ p ⟨k' + 2, by omega⟩ :=
        hp_inj.ne (by intro h; simp [Fin.ext_iff] at h)
      exact (treeBranch_sub_strict hTree h1 h2 hne x hx').1

/-- Right-endpoint branch is contained in every rightward path branch. -/
theorem path_treeBranch_sub_right {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree) {m : ℕ}
    (p : Fin (m + 1) → V) (hp_inj : Function.Injective p)
    (hstep : ∀ i : Fin m, T.Adj (p i.castSucc) (p i.succ))
    (k : ℕ) (hk : k < m) (x : V)
    (hx : x ∈ treeBranch T (p ⟨m - 1, by omega⟩) (p ⟨m, by omega⟩)) :
    x ∈ treeBranch T (p ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) := by
  let q : Fin (m + 1) → V := fun r ↦ p ⟨m - r.val, by omega⟩
  have hq_inj : Function.Injective q := fun a b hab ↦ Fin.ext (by
    have := congrArg Fin.val (hp_inj hab); dsimp at this; omega)
  have hq_step : ∀ r : Fin m, T.Adj (q r.castSucc) (q r.succ) := fun r ↦ by
    have := (hstep ⟨m - 1 - r.val, by omega⟩).symm
    convert this using 2 <;> exact Fin.ext (by dsimp; omega)
  have e0 : q ⟨0, by omega⟩ = p ⟨m, by omega⟩ := congrArg p (Fin.ext (by simp))
  have e1 : q ⟨1, by omega⟩ = p ⟨m - 1, by omega⟩ := congrArg p (Fin.ext (by simp))
  have ek : q ⟨m - k, by omega⟩ = p ⟨k, by omega⟩ := congrArg p (Fin.ext (by dsimp; omega))
  have ek1 : q ⟨m - k - 1, by omega⟩ = p ⟨k + 1, by omega⟩ :=
    congrArg p (Fin.ext (by dsimp; omega))
  have hx' : x ∈ treeBranch T (q ⟨1, by omega⟩) (q ⟨0, by omega⟩) := by rwa [e0, e1]
  have hres := path_treeBranch_sub_left hTree q hq_inj hq_step (m - k) (by omega) (by omega) x hx'
  rwa [ek, ek1] at hres

private lemma path_treeBranch_mono_right {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree) {m : ℕ}
    (p : Fin (m + 1) → V) (hp_inj : Function.Injective p)
    (hstep : ∀ i : Fin m, T.Adj (p i.castSucc) (p i.succ)) :
    ∀ (d : ℕ) (a : ℕ) (had : a + d < m) (x : V),
      x ∈ treeBranch T (p ⟨a + d, by omega⟩) (p ⟨a + d + 1, by omega⟩) →
      x ∈ treeBranch T (p ⟨a, by omega⟩) (p ⟨a + 1, by omega⟩) := by
  intro d
  induction d with
  | zero => intro a _ x hx; simpa using hx
  | succ d ih =>
    intro a had x hx
    have h1 : T.Adj (p ⟨a + d, by omega⟩) (p ⟨a + d + 1, by omega⟩) := hstep ⟨a + d, by omega⟩
    have h2 : T.Adj (p ⟨a + d + 1, by omega⟩) (p ⟨a + d + 2, by omega⟩) :=
      hstep ⟨a + d + 1, by omega⟩
    have hne : p ⟨a + d + 2, by omega⟩ ≠ p ⟨a + d, by omega⟩ :=
      hp_inj.ne (by intro h; simp [Fin.ext_iff] at h)
    exact ih a (by omega) x (treeBranch_sub_strict hTree h1 h2 hne x hx).1

/-- For `0 < i₁ ≤ i₂ < m`, the leftward branch at `p i₁` and the rightward branch at `p i₂`
are disjoint. -/
theorem path_opposite_branches_disjoint {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {m : ℕ} (p : Fin (m + 1) → V) (hp_inj : Function.Injective p)
    (hstep : ∀ i : Fin m, T.Adj (p i.castSucc) (p i.succ))
    {i₁ i₂ : ℕ} (h1 : 0 < i₁) (h12 : i₁ ≤ i₂) (h2 : i₂ < m) (x : V)
    (hx₁ : x ∈ treeBranch T (p ⟨i₁, by omega⟩) (p ⟨i₁ - 1, by omega⟩))
    (hx₂ : x ∈ treeBranch T (p ⟨i₂, by omega⟩) (p ⟨i₂ + 1, by omega⟩)) : False := by
  have hx₂' : x ∈ treeBranch T (p ⟨i₁, by omega⟩) (p ⟨i₁ + 1, by omega⟩) := by
    have h := path_treeBranch_mono_right hTree p hp_inj hstep (i₂ - i₁) i₁ (by omega) x
    have e1 : (⟨i₁ + (i₂ - i₁), by omega⟩ : Fin (m + 1)) = ⟨i₂, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have e2 : (⟨i₁ + (i₂ - i₁) + 1, by omega⟩ : Fin (m + 1)) = ⟨i₂ + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [e1, e2] at h
    exact h hx₂
  have hadj1 : T.Adj (p ⟨i₁, by omega⟩) (p ⟨i₁ - 1, by omega⟩) := by
    have := (hstep ⟨i₁ - 1, by omega⟩).symm
    convert this using 2
    · exact Fin.ext (by dsimp; omega)
    · exact Fin.ext rfl
  have hadj2 : T.Adj (p ⟨i₁, by omega⟩) (p ⟨i₁ + 1, by omega⟩) := hstep ⟨i₁, by omega⟩
  exact treeBranch_disjoint hTree hadj1 hadj2
    (hp_inj.ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)) x hx₁ hx₂'

/-- The two endpoint branches of a path of length `m ≥ 1` in a tree are disjoint. -/
theorem path_end_branches_disjoint {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {m : ℕ} (hm : 1 ≤ m) (p : Fin (m + 1) → V) (hp_inj : Function.Injective p)
    (hstep : ∀ i : Fin m, T.Adj (p i.castSucc) (p i.succ)) (x : V)
    (hx₁ : x ∈ treeBranch T (p ⟨1, by omega⟩) (p ⟨0, by omega⟩))
    (hx₂ : x ∈ treeBranch T (p ⟨m - 1, by omega⟩) (p ⟨m, by omega⟩)) : False := by
  have hx₂' : x ∈ treeBranch T (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) :=
    path_treeBranch_sub_right hTree p hp_inj hstep 0 (by omega) x hx₂
  exact treeBranch_adj_disjoint hTree (hstep ⟨0, by omega⟩) x hx₂' hx₁

private lemma armCard_step_of_deg_le_two {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hTree : T.IsTree) {a b c : V}
    (hab : T.Adj a b) (hbc : T.Adj b c) (hca : c ≠ a) (hdeg : T.degree b ≤ 2) :
    armCard T a b = armCard T b c + 1 := by
  classical
  have hadj := deg_le_two_adj_iff hdeg hab.symm hbc hca.symm
  have hbr : ∀ x : V, x ∈ treeBranch T a b ↔ x = b ∨ x ∈ treeBranch T b c := fun x ↦ by
    constructor
    · intro hx
      by_cases hxb : x = b
      · exact Or.inl hxb
      · right
        obtain ⟨u, hbu, hxu⟩ := exists_neighbor_mem_treeBranch hTree hxb
        rcases (hadj u).mp hbu with rfl | rfl
        · exact (treeBranch_adj_disjoint hTree hab x hx hxu).elim
        · exact hxu
    · rintro (rfl | hx)
      · exact mem_treeBranch_self hab
      · exact (treeBranch_sub_strict hTree hab hbc hca x hx).1
  have hfilt : Finset.univ.filter (fun x : V ↦ x ∈ treeBranch T a b) =
      insert b (Finset.univ.filter (fun x : V ↦ x ∈ treeBranch T b c)) := by
    ext x; simp [hbr]
  have hbnot : b ∉ Finset.univ.filter (fun x : V ↦ x ∈ treeBranch T b c) := by
    simp [not_mem_treeBranch_root]
  rw [armCard_eq_card_filter, armCard_eq_card_filter, hfilt, Finset.card_insert_of_notMem hbnot]

/-- Along a path whose interior vertices strictly before `j` have degree at most `2`, the leftward
arm cardinality at `p j` equals `(j - 1) + armCard T (p 1) (p 0)`. -/
theorem armCard_path_left {V : Type*} [Fintype V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hTree : T.IsTree) {m : ℕ} (p : Fin (m + 1) → V) (hp_inj : Function.Injective p)
    (hstep : ∀ i : Fin m, T.Adj (p i.castSucc) (p i.succ)) :
    ∀ (j : ℕ) (hj : j ≤ m) (hpos : 0 < j),
      (∀ k : Fin (m + 1), 0 < k.val → k.val < j → T.degree (p k) ≤ 2) →
      armCard T (p ⟨j, by omega⟩) (p ⟨j - 1, by omega⟩) =
        (j - 1) + armCard T (p ⟨1, by omega⟩) (p ⟨0, by omega⟩) := by
  intro j
  induction j with
  | zero => intro _ hpos; omega
  | succ j ih =>
    intro hj _ hdeg
    cases j with
    | zero => simp
    | succ j' =>
      have hrec := ih (by omega) (by omega) (fun k hk1 hk2 ↦ hdeg k hk1 (by omega))
      have h1 : T.Adj (p ⟨j' + 1 + 1, by omega⟩) (p ⟨j' + 1, by omega⟩) :=
        (hstep ⟨j' + 1, by omega⟩).symm
      have h2 : T.Adj (p ⟨j' + 1, by omega⟩) (p ⟨j', by omega⟩) :=
        (hstep ⟨j', by omega⟩).symm
      have hst := armCard_step_of_deg_le_two hTree h1 h2
        (hp_inj.ne (by intro h; simp [Fin.ext_iff] at h; omega))
        (hdeg ⟨j' + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
      have e1 : (⟨j' + 1 + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨j' + 1, by omega⟩ := Fin.ext rfl
      have e2 : (⟨j' + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨j', by omega⟩ := Fin.ext rfl
      rw [e1]
      rw [e2] at hrec
      omega

end PathAndBranchHelpers

section Case2BReduction

/-- An interior vertex `p j` (`0 < j < m`) of a path lies outside both endpoint branches. -/
theorem mem_treeBranch_of_ne_deg2_path {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {m : ℕ} (p : Fin (m + 1) → V) (hp_inj : Function.Injective p)
    (hstep : ∀ i : Fin m, T.Adj (p i.castSucc) (p i.succ))
    {j : Fin (m + 1)} (hj0 : 0 < j.val) (hjm : j.val < m) :
    p j ∉ treeBranch T (p ⟨1, by omega⟩) (p ⟨0, by omega⟩) ∧
    p j ∉ treeBranch T (p ⟨m - 1, by omega⟩) (p ⟨m, by omega⟩) := by
  constructor
  · intro hmem
    have hr : p j ∈ treeBranch T (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) := by
      by_cases hj1 : j.val = 1
      · rw [show p j = p ⟨1, by omega⟩ from congrArg p (Fin.ext hj1)]
        exact mem_treeBranch_self (hstep ⟨0, by omega⟩)
      · exact path_mem_treeBranch_right p hp_inj hstep ⟨0, by omega⟩ (by dsimp; omega) j
          (by dsimp; omega)
    exact treeBranch_adj_disjoint hTree (hstep ⟨0, by omega⟩) (p j) hr hmem
  · intro hmem
    have hadj_end : T.Adj (p ⟨m, by omega⟩) (p ⟨m - 1, by omega⟩) := by
      have := (hstep ⟨m - 1, by omega⟩).symm
      convert this using 2
      · exact Fin.ext (by dsimp; omega)
      · exact Fin.ext rfl
    have hl : p j ∈ treeBranch T (p ⟨m, by omega⟩) (p ⟨m - 1, by omega⟩) := by
      by_cases hjm1 : j.val = m - 1
      · rw [show p j = p ⟨m - 1, by omega⟩ from congrArg p (Fin.ext hjm1)]
        exact mem_treeBranch_self hadj_end
      · exact path_mem_treeBranch_left p hp_inj hstep ⟨m, by omega⟩ (by dsimp; omega) j
          (by dsimp; omega)
    exact treeBranch_adj_disjoint hTree hadj_end (p j) hl hmem

private def finRot (L s : ℕ) (hL : 0 < L) (i : Fin L) : Fin L :=
  ⟨(s + i.val) % L, Nat.mod_lt _ hL⟩

private lemma finRot_inj (L s : ℕ) (hL : 0 < L) : Function.Injective (finRot L s hL) := by
  intro a b hab
  have h : (s + a.val) % L = (s + b.val) % L := congrArg Fin.val hab
  have ha := a.isLt; have hb := b.isLt; have hs : s % L < L := Nat.mod_lt s hL
  have h1 : (s % L + a.val) % L = (s % L + b.val) % L := by
    have hL1 : (s + a.val) % L = (s % L + a.val) % L := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt ha]
    have hL2 : (s + b.val) % L = (s % L + b.val) % L := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hb]
    omega
  have hmod : ∀ n : ℕ, n < L →
      (s % L + n) % L = if s % L + n < L then s % L + n else s % L + n - L := fun n hn ↦ by
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hsub : s % L + n = L + (s % L + n - L) := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hmod a.val ha, hmod b.val hb] at h1
  split_ifs at h1 <;> exact Fin.ext (by omega)

private lemma finRot_succ (L s : ℕ) (hL : 0 < L) (i : Fin L) :
    (⟨((finRot L s hL i).val + 1) % L, Nat.mod_lt _ hL⟩ : Fin L) =
      finRot L s hL ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩ := by
  apply Fin.ext; dsimp [finRot]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod s, Nat.mod_mod, ← Nat.add_mod,
    Nat.add_assoc]

private lemma finRot_pred (L s : ℕ) (hL : 0 < L) (i : Fin L) :
    (⟨((finRot L s hL i).val + L - 1) % L, Nat.mod_lt _ hL⟩ : Fin L) =
      finRot L s hL ⟨(i.val + L - 1) % L, Nat.mod_lt _ hL⟩ := by
  apply Fin.ext; dsimp [finRot]
  have heq1 : (s + i.val) % L + L - 1 = (s + i.val) % L + (L - 1) := by omega
  have heq2 : (i.val + L - 1) % L = (i.val + (L - 1)) % L := by congr 1; omega
  rw [heq1, heq2, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    Nat.add_mod s, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma finRot_ne_of_ne (L s : ℕ) (hL : 0 < L)
    (i : Fin L) (k : ℕ) (hk : k < L) (hne : i.val ≠ k) :
    (finRot L s hL i).val ≠ (s + k) % L := by
  intro heq
  exact hne (congrArg Fin.val
    (finRot_inj L s hL (Fin.ext heq : finRot L s hL i = finRot L s hL ⟨k, hk⟩)))

private lemma deg2_left_zero_case1 {K : Type*} [Fintype K] [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    {m s₂ : ℕ} (hm : 2 ≤ m) {j : Fin (m + 1)} (hjm : j.val < m)
    (cyc : Fin (m + 2) → K) (hcyc_inj : Function.Injective cyc)
    (hcyc_step : ∀ r : Fin (m + 2),
      B (cyc r) (cyc ⟨(r.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩) = 1)
    (hcyc_deg2 : ∀ r : Fin (m + 2), r.val ≠ j.val + 1 → (s₂ = 0 ∨ r.val ≠ m + 1) →
      ∀ x : K, B (cyc r) x ≠ 0 ↔
        x = cyc ⟨(r.val + (m + 2) - 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ ∨
        x = cyc ⟨(r.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩)
    (hcase1 : s₂ = 0 ∨ m - j.val = 1)
    (htree_of_drop : ∀ w : List K,
      (TauCeti.diagramGraph (matMutWord B w)).edgeFinset.card + 1 =
        (TauCeti.diagramGraph B).edgeFinset.card →
      (TauCeti.diagramGraph (matMutWord B w)).IsTree) :
    ∃ w : List K, (TauCeti.diagramGraph (matMutWord B w)).IsTree := by
  let L := m + 2
  have hLpos : 0 < L := by omega
  let rot := finRot L j.val hLpos
  let c : Fin L → K := fun i ↦ cyc (rot i)
  have hrot_ne1 : ∀ i : Fin L, i.val ≠ 1 → (rot i).val ≠ j.val + 1 := fun i hi ↦ by
    have h := finRot_ne_of_ne L j.val hLpos i 1 (by dsimp [L]; omega) hi
    rwa [Nat.mod_eq_of_lt (by dsimp [L]; omega)] at h
  have hrot_ne2 : ∀ i : Fin L, i.val ≠ 2 → s₂ = 0 ∨ (rot i).val ≠ m + 1 := fun i hi ↦ by
    rcases hcase1 with hs2 | hmj1
    · exact Or.inl hs2
    · right
      have h := finRot_ne_of_ne L j.val hLpos i 2 (by dsimp [L]; omega) hi
      rwa [show j.val + 2 = m + 1 by omega, Nat.mod_eq_of_lt (by dsimp [L]; omega)] at h
  have hrot_adj : ∀ i : Fin L, i.val ≠ 1 → i.val ≠ 2 →
      ∀ x : K, B (c i) x ≠ 0 ↔
        x = c ⟨(i.val + L - 1) % L, Nat.mod_lt _ hLpos⟩ ∨
        x = c ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩ := fun i h1 h2 x ↦ by
    rw [show c i = cyc (rot i) from rfl, hcyc_deg2 (rot i) (hrot_ne1 i h1) (hrot_ne2 i h2) x,
      finRot_pred L j.val hLpos i, finRot_succ L j.val hLpos i]
  obtain ⟨w, hdrop, _, _⟩ := cycle_arc_tail_reduce_pm hSkew h1b (by dsimp [L]; omega : 3 ≤ L)
    1 (Or.inl rfl) c (hcyc_inj.comp (finRot_inj L j.val hLpos))
    Fin.elim0 (Function.injective_of_subsingleton _) (fun _ j ↦ Fin.elim0 j)
    (fun i ↦ by
      have hst := hcyc_step (rot i)
      rwa [finRot_succ L j.val hLpos i] at hst)
    (fun hs ↦ by omega) (fun i ↦ Fin.elim0 i)
    (fun x ↦ by
      rw [hrot_adj ⟨0, hLpos⟩ (by dsimp; omega) (by dsimp; omega) x]
      have hm1 : (⟨(0 + L - 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = ⟨L - 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)])
      have hp1 : (⟨(0 + 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = ⟨1, by dsimp [L]; omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by dsimp [L]; omega))
      rw [hm1, hp1]
      exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inl h),
        fun h ↦ h.elim (fun h ↦ Or.inr h)
          (fun h ↦ h.elim (fun h ↦ Or.inl h) (fun ⟨hs, _⟩ ↦ by omega))⟩)
    (fun i hi x ↦ by
      rw [hrot_adj i (by omega) (by omega) x]
      have hm1 : (⟨(i.val + L - 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = ⟨i.val - 1, by omega⟩ :=
        Fin.ext (by
          dsimp; rw [show i.val + L - 1 = L + (i.val - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by have := i.isLt; omega)])
      rw [hm1])
    (fun i ↦ Fin.elim0 i)
  exact ⟨w, htree_of_drop w hdrop⟩

private lemma deg2_left_zero_case2 {K : Type*} [Fintype K] [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B) (v₀ : K)
    (hTree : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).IsTree)
    {m s₂ : ℕ} (hm : 2 ≤ m) (p : Fin (m + 1) → K) (hp_inj : Function.Injective p)
    (hp_ne : ∀ i : Fin (m + 1), p i ≠ v₀)
    (hv0_adj : ∀ z : K, B v₀ z ≠ 0 ↔ z = p ⟨0, by omega⟩ ∨ z = p ⟨m, by omega⟩)
    {j : Fin (m + 1)} (hj0 : 0 < j.val) (hjm : j.val < m) (hmj2 : m - j.val = 2)
    (cyc : Fin (m + 2) → K) (hcyc_def : ∀ r : Fin (m + 2),
      cyc r = if r.val = 0 then v₀ else p ⟨r.val - 1, by omega⟩)
    (hcyc_inj : Function.Injective cyc)
    (hcyc_step : ∀ r : Fin (m + 2),
      B (cyc r) (cyc ⟨(r.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩) = 1)
    (hcyc_deg2 : ∀ r : Fin (m + 2), r.val ≠ j.val + 1 → (s₂ = 0 ∨ r.val ≠ m + 1) →
      ∀ x : K, B (cyc r) x ≠ 0 ↔
        x = cyc ⟨(r.val + (m + 2) - 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ ∨
        x = cyc ⟨(r.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩)
    (wb : {x : K // x ≠ v₀})
    (hwb_adj : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).Adj ⟨p j, hp_ne j⟩ wb)
    (hwb_ne1 : wb ≠ ⟨p ⟨j.val - 1, by omega⟩, hp_ne _⟩)
    (hwb_ne2 : wb ≠ ⟨p ⟨j.val + 1, by omega⟩, hp_ne _⟩)
    (hb_adj_iff : ∀ y : {x : K // x ≠ v₀},
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).Adj ⟨p j, hp_ne j⟩ y ↔
        y = ⟨p ⟨j.val - 1, by omega⟩, hp_ne _⟩ ∨ y = ⟨p ⟨j.val + 1, by omega⟩, hp_ne _⟩ ∨ y = wb)
    {sb' : ℕ} (tbV' : Fin sb' → {x : K // x ≠ v₀}) (htb'_inj : Function.Injective tbV')
    (htb'_br : ∀ i : Fin sb',
      tbV' i ∈ treeBranch ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}) ⟨p j, hp_ne j⟩ wb ∧
      tbV' i ≠ wb)
    (htb'_c0 : ∀ x : {x : K // x ≠ v₀},
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).Adj wb x ↔
        x = ⟨p j, hp_ne j⟩ ∨ ∃ hs : 0 < sb', x = tbV' ⟨0, hs⟩)
    (htb'_adj : ∀ i : Fin sb', ∀ x : {x : K // x ≠ v₀},
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).Adj (tbV' i) x ↔
        (if h : 0 < i.val then x = tbV' ⟨i.val - 1, by omega⟩ else x = wb) ∨
        ∃ hi : i.val + 1 < sb', x = tbV' ⟨i.val + 1, hi⟩)
    (hpV_step : ∀ i : Fin m, ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).Adj
      ⟨p i.castSucc, hp_ne _⟩ ⟨p i.succ, hp_ne _⟩)
    (htree_of_drop : ∀ w : List K,
      (TauCeti.diagramGraph (matMutWord B w)).edgeFinset.card + 1 =
        (TauCeti.diagramGraph B).edgeFinset.card →
      (TauCeti.diagramGraph (matMutWord B w)).IsTree) :
    ∃ w : List K, (TauCeti.diagramGraph (matMutWord B w)).IsTree := by
  let V := {x : K // x ≠ v₀}
  let T : SimpleGraph V := (TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}
  let pV : Fin (m + 1) → V := fun i ↦ ⟨p i, hp_ne i⟩
  have hpV_inj : Function.Injective pV := fun a b h ↦ hp_inj (congrArg Subtype.val h)
  have hT_adj : ∀ x y : V, T.Adj x y ↔ B x.val y.val ≠ 0 :=
    fun x y ↦ diagramGraph_adj_iff_ne_zero hSkew
  have hbu1 : T.Adj (pV j) (pV ⟨j.val - 1, by omega⟩) := by
    have := (hpV_step ⟨j.val - 1, by omega⟩).symm
    convert this using 2
    · exact Fin.ext (by dsimp; omega)
    · exact Fin.ext rfl
  have hbu2 : T.Adj (pV j) (pV ⟨j.val + 1, by omega⟩) := hpV_step ⟨j.val, by omega⟩
  let L := m + 2
  have hLpos : 0 < L := by omega
  let rot := finRot L (j.val + 1) hLpos
  let c : Fin L → K := fun i ↦ cyc (rot i)
  let sb := sb' + 1
  let tbV : Fin sb → V := fun r ↦ if h : r.val = 0 then wb else tbV' ⟨r.val - 1, by omega⟩
  let tb : Fin sb → K := fun r ↦ (tbV r).val
  have htbV_br : ∀ r : Fin sb, tbV r ∈ treeBranch T (pV j) wb := fun r ↦ by
    dsimp [tbV]; split_ifs
    · exact mem_treeBranch_self hwb_adj
    · exact (htb'_br _).1
  have htb_inj : Function.Injective tb := by
    intro a b hab
    have hV : tbV a = tbV b := Subtype.ext hab
    dsimp [tbV] at hV; split_ifs at hV with ha hb
    · exact Fin.ext (by omega)
    · exact absurd hV.symm (htb'_br _).2
    · exact absurd hV (htb'_br _).2
    · have := congrArg Fin.val (htb'_inj hV); dsimp at this; exact Fin.ext (by omega)
  have htb_not_p : ∀ (r : Fin sb) (q : Fin (m + 1)), pV q ≠ tbV r := fun r q hq ↦ by
    rcases lt_trichotomy q.val j.val with hlt | heq | hgt
    · exact treeBranch_disjoint hTree hbu1 hwb_adj hwb_ne1.symm (tbV r)
        (hq ▸ path_mem_treeBranch_left pV hpV_inj hpV_step j hj0 q hlt) (htbV_br r)
    · rw [show q = j from Fin.ext heq] at hq
      have hbr := htbV_br r
      rw [← hq] at hbr
      exact not_mem_treeBranch_root (pV j) wb hbr
    · exact treeBranch_disjoint hTree hbu2 hwb_adj hwb_ne2.symm (tbV r)
        (hq ▸ path_mem_treeBranch_right pV hpV_inj hpV_step j hjm q hgt) (htbV_br r)
  have hdisj : ∀ i : Fin L, ∀ r : Fin sb, c i ≠ tb r := fun i r h ↦ by
    rw [show c i = cyc (rot i) from rfl, hcyc_def] at h
    split_ifs at h
    · exact (tbV r).2 h.symm
    · exact htb_not_p r _ (Subtype.ext h)
  have hc0_eq : c ⟨0, hLpos⟩ = p j := by
    rw [show c ⟨0, hLpos⟩ = cyc (rot ⟨0, hLpos⟩) from rfl, hcyc_def]
    have hval : (rot ⟨0, hLpos⟩).val = j.val + 1 := by
      dsimp [rot, finRot]; rw [Nat.add_zero, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
    rw [ite_eq_right (fun h ↦ by omega)]
    exact congrArg p (Fin.ext (by dsimp only; omega))
  have hc1_eq : c ⟨1, by dsimp [L]; omega⟩ = p ⟨j.val + 1, by omega⟩ := by
    rw [show c ⟨1, by dsimp [L]; omega⟩ = cyc (rot ⟨1, by dsimp [L]; omega⟩) from rfl, hcyc_def]
    have hval : (rot ⟨1, by dsimp [L]; omega⟩).val = j.val + 2 := by
      dsimp only [rot, finRot]; exact Nat.mod_eq_of_lt (by dsimp [L]; omega)
    rw [ite_eq_right (fun h ↦ by omega)]
    exact congrArg p (Fin.ext (by dsimp only; omega))
  have hcL1_eq : c ⟨L - 1, by omega⟩ = p ⟨j.val - 1, by omega⟩ := by
    rw [show c ⟨L - 1, by omega⟩ = cyc (rot ⟨L - 1, by omega⟩) from rfl, hcyc_def]
    have hval : (rot ⟨L - 1, by omega⟩).val = j.val := by
      dsimp [rot, finRot]
      rw [show j.val + 1 + (L - 1) = L + j.val by dsimp [L]; omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by dsimp [L]; omega)]
    rw [ite_eq_right (fun h ↦ by omega)]
    exact congrArg p (Fin.ext (by dsimp only; omega))
  have hc0_adj : ∀ x : K, B (c ⟨0, hLpos⟩) x ≠ 0 ↔
      x = c ⟨1, by dsimp [L]; omega⟩ ∨ x = c ⟨L - 1, by omega⟩ ∨
      ∃ hs : 0 < sb, x = tb ⟨0, hs⟩ := by
    intro x; rw [hc0_eq, hc1_eq, hcL1_eq]
    by_cases hxv : x = v₀
    · subst x
      have h0 : B (p j) v₀ = 0 := by
        rw [skew_symm_fm hSkew]; by_contra hne
        rcases (hv0_adj (p j)).mp (by omega) with h | h <;>
        · have := congrArg Fin.val (hp_inj h); dsimp at this; omega
      simp only [h0, ne_eq, not_true_eq_false, false_iff, not_or]
      exact ⟨(hp_ne _).symm, (hp_ne _).symm, fun ⟨hs, h⟩ ↦ (tbV ⟨0, hs⟩).2 h.symm⟩
    · rw [← hT_adj (pV j) ⟨x, hxv⟩, hb_adj_iff ⟨x, hxv⟩]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · exact Or.inl (congrArg Subtype.val h)
        · refine Or.inr (Or.inr ⟨by dsimp [sb]; omega, ?_⟩)
          dsimp [tb, tbV]; exact congrArg Subtype.val h
      · rintro (rfl | rfl | ⟨hs, rfl⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (by simp [tb, tbV]))
  have hcarc_adj : ∀ i : Fin L, 3 ≤ i.val → ∀ x : K, B (c i) x ≠ 0 ↔
      x = c ⟨i.val - 1, by omega⟩ ∨ x = c ⟨(i.val + 1) % L, Nat.mod_lt _ hLpos⟩ := by
    intro i hi x
    have hne1 : (rot i).val ≠ j.val + 1 := by
      have h := finRot_ne_of_ne L (j.val + 1) hLpos i 0 hLpos (by omega)
      rwa [Nat.add_zero, Nat.mod_eq_of_lt (by dsimp [L]; omega)] at h
    have hne2 : (rot i).val ≠ m + 1 := by
      have h := finRot_ne_of_ne L (j.val + 1) hLpos i 2 (by dsimp [L]; omega) (by omega)
      rwa [show j.val + 1 + 2 = m + 1 by omega, Nat.mod_eq_of_lt (by dsimp [L]; omega)] at h
    rw [show c i = cyc (rot i) from rfl, hcyc_deg2 (rot i) hne1 (Or.inr hne2) x,
      finRot_pred L (j.val + 1) hLpos i, finRot_succ L (j.val + 1) hLpos i]
    have hm1 : (⟨(i.val + L - 1) % L, Nat.mod_lt _ hLpos⟩ : Fin L) = ⟨i.val - 1, by omega⟩ :=
      Fin.ext (by
        dsimp; rw [show i.val + L - 1 = L + (i.val - 1) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt (by have := i.isLt; omega)])
    rw [hm1]
  have htb_adj : ∀ r : Fin sb, ∀ x : K, B (tb r) x ≠ 0 ↔
      (if h : 0 < r.val then x = tb ⟨r.val - 1, by omega⟩ else x = c ⟨0, hLpos⟩) ∨
      ∃ hr : r.val + 1 < sb, x = tb ⟨r.val + 1, hr⟩ := by
    intro r x; rw [hc0_eq]
    by_cases hxv : x = v₀
    · subst x
      have h0 : B (tb r) v₀ = 0 := by
        rw [skew_symm_fm hSkew]; by_contra hne
        rcases (hv0_adj (tb r)).mp (by omega) with h | h
        · exact htb_not_p r ⟨0, by omega⟩ (Subtype.ext h.symm)
        · exact htb_not_p r ⟨m, by omega⟩ (Subtype.ext h.symm)
      simp only [h0, ne_eq, not_true_eq_false, false_iff, not_or]
      refine ⟨?_, fun ⟨hr, h⟩ ↦ (tbV ⟨r.val + 1, hr⟩).2 h.symm⟩
      split_ifs
      · exact (tbV _).2.symm
      · exact (hp_ne _).symm
    · rw [← hT_adj (tbV r) ⟨x, hxv⟩]
      by_cases hr0 : r.val = 0
      · have h1 : tbV r = wb := by dsimp [tbV]; rw [dite_eq_left hr0]
        rw [h1, htb'_c0 ⟨x, hxv⟩, dite_eq_right (fun h ↦ by omega)]
        constructor
        · rintro (h | ⟨hs', h⟩)
          · exact Or.inl (congrArg Subtype.val h)
          · refine Or.inr ⟨by dsimp [sb]; omega, ?_⟩
            simpa [tb, tbV, hr0] using congrArg Subtype.val h
        · rintro (h | ⟨hr1, h⟩)
          · exact Or.inl (Subtype.ext h)
          · refine Or.inr ⟨by dsimp [sb] at hr1; omega, Subtype.ext ?_⟩
            simpa [tb, tbV, hr0] using h
      · have h1 : tbV r = tbV' ⟨r.val - 1, by omega⟩ := by
          dsimp [tbV]; rw [dite_eq_right hr0]
        rw [h1, htb'_adj ⟨r.val - 1, by omega⟩ ⟨x, hxv⟩,
          dite_eq_left (by omega : 0 < r.val)]
        have hprev_eq : (if h : 0 < r.val - 1 then (tbV' ⟨r.val - 1 - 1, by omega⟩).val
            else wb.val) = tb ⟨r.val - 1, by omega⟩ := by
          dsimp [tb, tbV]; split_ifs <;> first | rfl | omega
        have hnext_eq : ∀ hi : r.val - 1 + 1 < sb',
            (tbV' ⟨r.val - 1 + 1, hi⟩).val = tb ⟨r.val + 1, by dsimp [sb]; omega⟩ := fun hi ↦ by
          dsimp [tb, tbV]
          exact congrArg (fun idx ↦ (tbV' idx).val) (Fin.ext (by dsimp; omega))
        constructor
        · rintro (h | ⟨hi, h⟩)
          · left; dsimp only at h; rw [← hprev_eq]
            split_ifs at h ⊢ <;> exact congrArg Subtype.val h
          · right; dsimp only at hi h
            exact ⟨by dsimp [sb]; omega, (congrArg Subtype.val h).trans (hnext_eq hi)⟩
        · rintro (h | ⟨hr', h⟩)
          · left; dsimp only; rw [← hprev_eq] at h
            split_ifs at h ⊢ <;> exact Subtype.ext h
          · right; dsimp only
            have hi : r.val - 1 + 1 < sb' := by dsimp [sb] at hr'; omega
            exact ⟨hi, Subtype.ext (h.trans (hnext_eq hi).symm)⟩
  obtain ⟨w, hdrop, _, _⟩ := cycle_arc_tail_reduce_pm hSkew h1b (by dsimp [L]; omega : 3 ≤ L)
    1 (Or.inl rfl) c (hcyc_inj.comp (finRot_inj L (j.val + 1) hLpos)) tb htb_inj hdisj
    (fun i ↦ by
      have hst := hcyc_step (rot i)
      rwa [finRot_succ L (j.val + 1) hLpos i] at hst)
    (fun hs ↦ (hc0_adj (tb ⟨0, hs⟩)).mpr (Or.inr (Or.inr ⟨hs, rfl⟩)))
    (fun r hr ↦ (htb_adj r (tb ⟨r.val + 1, hr⟩)).mpr (Or.inr ⟨hr, rfl⟩))
    hc0_adj hcarc_adj htb_adj
  exact ⟨w, htree_of_drop w hdrop⟩

private lemma fin7_inj_of_ne {K : Type*} {x₀ x₁ x₂ x₃ x₄ x₅ x₆ : K}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃) (h04 : x₀ ≠ x₄)
    (h05 : x₀ ≠ x₅) (h06 : x₀ ≠ x₆) (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃)
    (h14 : x₁ ≠ x₄) (h15 : x₁ ≠ x₅) (h16 : x₁ ≠ x₆) (h23 : x₂ ≠ x₃)
    (h24 : x₂ ≠ x₄) (h25 : x₂ ≠ x₅) (h26 : x₂ ≠ x₆) (h34 : x₃ ≠ x₄)
    (h35 : x₃ ≠ x₅) (h36 : x₃ ≠ x₆) (h45 : x₄ ≠ x₅) (h46 : x₄ ≠ x₆)
    (h56 : x₅ ≠ x₆) :
    Function.Injective ![x₀, x₁, x₂, x₃, x₄, x₅, x₆] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> dsimp at hab
  all_goals first | rfl | exact absurd hab (by assumption) | exact absurd hab.symm (by assumption)

private lemma deg2_left_zero_cyc_ch {K : Type*}
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (v₀ : K)
    (hTree : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).IsTree)
    {m : ℕ} (hm : 2 ≤ m) (p : Fin (m + 1) → K) (hp_inj : Function.Injective p)
    (hp_ne : ∀ i : Fin (m + 1), p i ≠ v₀)
    (hv0_adj : ∀ z : K, B v₀ z ≠ 0 ↔ z = p ⟨0, by omega⟩ ∨ z = p ⟨m, by omega⟩)
    (hpV_step : ∀ i : Fin m, ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).Adj
      ⟨p i.castSucc, hp_ne _⟩ ⟨p i.succ, hp_ne _⟩)
    (cyc : Fin (m + 2) → K)
    (hcyc_def : ∀ r : Fin (m + 2),
      cyc r = if r.val = 0 then v₀ else p ⟨r.val - 1, by omega⟩) :
    ∀ u v : Fin (m + 2), B (cyc u) (cyc v) ≠ 0 →
      (u.val + 1) % (m + 2) = v.val ∨ (v.val + 1) % (m + 2) = u.val := by
  let V := {x : K // x ≠ v₀}
  let pV : Fin (m + 1) → V := fun i ↦ ⟨p i, hp_ne i⟩
  have hpV_inj : Function.Injective pV := fun a b h ↦ hp_inj (congrArg Subtype.val h)
  have hB_symm_ne : ∀ x y : K, B x y ≠ 0 ↔ B y x ≠ 0 := fun x y ↦ by
    rw [skew_symm_fm hSkew x y]; simp
  intro u v huv
  have huL := u.isLt; have hvL := v.isLt
  rw [hcyc_def u, hcyc_def v] at huv
  split_ifs at huv with hu hv1 hv2
  · exact absurd (skew_diag_fm hSkew v₀) huv
  · rcases (hv0_adj _).mp huv with h | h
    · have := congrArg Fin.val (hp_inj h); dsimp at this
      left; rw [hu, Nat.mod_eq_of_lt (by omega)]; omega
    · have := congrArg Fin.val (hp_inj h); dsimp at this
      right; rw [show v.val + 1 = m + 2 by omega, Nat.mod_self]; omega
  · rcases (hv0_adj _).mp ((hB_symm_ne _ _).mp huv) with h | h
    · have := congrArg Fin.val (hp_inj h); dsimp at this
      right; rw [hv2, Nat.mod_eq_of_lt (by omega)]; omega
    · have := congrArg Fin.val (hp_inj h); dsimp at this
      left; rw [show u.val + 1 = m + 2 by omega, Nat.mod_self]; omega
  · have hch := path_no_chord hTree pV hpV_inj hpV_step
      ((diagramGraph_adj_iff_ne_zero hSkew).mpr huv)
    dsimp at hch
    rcases hch with h | h
    · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · right; rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma deg2_left_zero_case3_b {K : Type*} [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B) (v₀ : K)
    {m : ℕ} (hm : 5 ≤ m) (p : Fin (m + 1) → K)
    (cyc : Fin (m + 2) → K) (hcyc_inj : Function.Injective cyc)
    (hcyc_def : ∀ r : Fin (m + 2),
      cyc r = if r.val = 0 then v₀ else p ⟨r.val - 1, by omega⟩)
    (hcyc_step : ∀ r : Fin (m + 2),
      B (cyc r) (cyc ⟨(r.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩) = 1)
    (hcyc_ch : ∀ u v : Fin (m + 2), B (cyc u) (cyc v) ≠ 0 →
      (u.val + 1) % (m + 2) = v.val ∨ (v.val + 1) % (m + 2) = u.val)
    (j : Fin (m + 1)) (hj1 : j.val = 1)
    (wb l2 : K) (hwb_ne_l2 : wb ≠ l2) (hwb_ne_v0 : wb ≠ v₀) (hl2_ne_v0 : l2 ≠ v₀)
    (hwb_not_p : ∀ r : Fin (m + 1), p r ≠ wb) (hl2_not_p : ∀ r : Fin (m + 1), p r ≠ l2)
    (hB_pj_wb : B (p j) wb ≠ 0) (hB_pm_l2 : B (p ⟨m, by omega⟩) l2 ≠ 0)
    (hno_p_wb : ∀ r : Fin (m + 1), r ≠ j → B (p r) wb = 0)
    (hno_p_l2 : ∀ r : Fin (m + 1), r.val ≠ m → B (p r) l2 = 0)
    (hB_v0_wb : B v₀ wb = 0) (hB_v0_l2 : B v₀ l2 = 0) (hB_wb_l2 : B wb l2 = 0) :
    False := by
  let L := m + 2
  have hL7 : 7 ≤ L := by dsimp [L]; omega
  have hSkN : (-B)ᵀ = -(-B) := by rw [Matrix.transpose_neg, hSkew]
  have h1bN : IsMutationOneBounded (-B) := isMutationOneBounded_neg h1b
  let c : Fin L → K := fun i ↦ cyc ⟨(2 + L - i.val) % L, Nat.mod_lt _ (by omega)⟩
  have hcyc_valp : ∀ (r : Fin L), r.val ≠ 0 → cyc r = p ⟨r.val - 1, by omega⟩ := fun r hr ↦ by
    rw [hcyc_def r]; split_ifs <;> first | rfl | contradiction
  have hc_inj : Function.Injective c := by
    intro a b hab
    have h := congrArg Fin.val (hcyc_inj hab); dsimp at h
    have haL := a.isLt; have hbL := b.isLt
    by_cases ha : a.val ≤ 2 <;> by_cases hb : b.val ≤ 2
    · rw [show 2 + L - a.val = L + (2 - a.val) by omega,
        show 2 + L - b.val = L + (2 - b.val) by omega,
        Nat.add_mod_left, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      exact Fin.ext (by omega)
    · rw [show 2 + L - a.val = L + (2 - a.val) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [show 2 + L - b.val = L + (2 - b.val) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      exact Fin.ext (by omega)
  have hc0 : c ⟨0, by omega⟩ = p j := by
    have hidx : (2 + L) % L = 2 := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    dsimp only [c]; rw [hcyc_valp _ (by dsimp; rw [hidx]; omega)]
    exact congrArg p (Fin.ext (by dsimp; rw [hidx]; omega))
  have hc3 : c ⟨3, by omega⟩ = p ⟨m, by omega⟩ := by
    have hidx : (2 + L - 3) % L = m + 1 := by
      rw [show 2 + L - 3 = m + 1 by dsimp [L]; omega, Nat.mod_eq_of_lt (by dsimp [L]; omega)]
    dsimp only [c]; rw [hcyc_valp _ (by dsimp; rw [hidx]; omega)]
    exact congrArg p (Fin.ext (by dsimp only; rw [hidx]; omega))
  have hcyc_neg : ∀ i : Fin L,
      (-B) (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = 1 := by
    intro i
    rw [Matrix.neg_apply, skew_symm_fm hSkew, neg_neg]
    let r : Fin L := ⟨(2 + L - (i.val + 1) % L) % L, Nat.mod_lt _ (by omega)⟩
    have hr1 : (⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
        ⟨(2 + L - i.val) % L, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp [r]
      have hiL := i.isLt
      have hsub : ((2 + L - (i.val + 1) % L) % L + 1) % L = (2 + L - (i.val + 1) % L + 1) % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [hsub]
      by_cases hi : i.val + 1 = L
      · rw [hi, Nat.mod_self, Nat.sub_zero, show 2 + L + 1 = L + 3 by omega, Nat.add_mod_left,
          show 2 + L - i.val = 3 by omega]
      · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < L),
          show 2 + L - (i.val + 1) + 1 = 2 + L - i.val by omega]
    have hst := hcyc_step r
    rw [hr1] at hst; exact hst
  have hno_cc : ∀ a b : Fin L, (-B) (c a) (c b) ≠ 0 →
      (a.val + 1) % L = b.val ∨ (b.val + 1) % L = a.val := by
    intro a b hne
    have huv := hcyc_ch _ _ (by simpa using hne)
    dsimp at huv
    have hstep_rev : ∀ x y : Fin L,
        ((2 + L - x.val) % L + 1) % L = (2 + L - y.val) % L → (y.val + 1) % L = x.val := by
      intro x y hxy
      have hxL := x.isLt; have hyL := y.isLt
      have h1 : (2 + L - x.val + 1) % L = (2 + L - y.val) % L := by
        rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hxy
      have h2 : (2 + L - x.val + 1 + x.val + y.val) % L =
          (2 + L - y.val + x.val + y.val) % L := by
        have hs1 : (2 + L - x.val + 1 + x.val) % L = (2 + L - y.val + x.val) % L := by
          rw [Nat.add_mod, h1, ← Nat.add_mod]
        rw [Nat.add_mod, hs1, ← Nat.add_mod]
      rw [show 2 + L - x.val + 1 + x.val + y.val = L + (3 + y.val) by omega,
        show 2 + L - y.val + x.val + y.val = L + (2 + x.val) by omega,
        Nat.add_mod_left, Nat.add_mod_left] at h2
      have h3 : ((y.val + 1) + 2) % L = (x.val + 2) % L := by
        rwa [show y.val + 1 + 2 = 3 + y.val by omega, show x.val + 2 = 2 + x.val by omega]
      by_cases hy : y.val + 1 = L
      · rw [hy, Nat.mod_self]; rw [hy, Nat.add_comm L 2, Nat.add_mod_right] at h3
        by_cases hx : x.val + 2 < L
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hx] at h3; omega
        · rw [Nat.mod_eq_of_lt (by omega), show x.val + 2 = L + (x.val + 2 - L) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h3; omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        by_cases hy' : y.val + 3 < L <;> by_cases hx' : x.val + 2 < L
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hx'] at h3; omega
        · rw [Nat.mod_eq_of_lt (by omega), show x.val + 2 = L + (x.val + 2 - L) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h3; omega
        · rw [show y.val + 1 + 2 = L + (y.val + 3 - L) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hx'] at h3; omega
        · rw [show y.val + 1 + 2 = L + (y.val + 3 - L) by omega,
            show x.val + 2 = L + (x.val + 2 - L) by omega, Nat.add_mod_left, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3; omega
    rcases huv with h | h
    · exact Or.inr (hstep_rev a b h)
    · exact Or.inl (hstep_rev b a h)
  exact not_isMutationOneBounded_C_ge7_leaves_0_3 hSkN h1bN hL7
    c hc_inj wb l2 hwb_ne_l2
    (fun i h ↦ by
      dsimp only [c] at h; rw [hcyc_def] at h; split_ifs at h
      · exact hwb_ne_v0 h
      · exact hwb_not_p _ h.symm)
    (fun i h ↦ by
      dsimp only [c] at h; rw [hcyc_def] at h; split_ifs at h
      · exact hl2_ne_v0 h
      · exact hl2_not_p _ h.symm)
    hcyc_neg
    (by rw [hc0, Matrix.neg_apply]; exact neg_ne_zero.mpr hB_pj_wb)
    (by rw [hc3, Matrix.neg_apply]; exact neg_ne_zero.mpr hB_pm_l2)
    hno_cc
    (fun i hi ↦ by
      rw [Matrix.neg_apply, neg_eq_zero]
      have hne0 : c i ≠ p j := fun h ↦ hi (congrArg Fin.val (hc_inj (h.trans hc0.symm)))
      dsimp only [c] at hne0 ⊢; rw [hcyc_def] at hne0 ⊢; split_ifs at hne0 ⊢
      · exact hB_v0_wb
      · exact hno_p_wb _ (fun h ↦ hne0 (congrArg p h)))
    (fun i hi ↦ by
      rw [Matrix.neg_apply, neg_eq_zero]
      have hne3 : c i ≠ p ⟨m, by omega⟩ :=
        fun h ↦ hi (congrArg Fin.val (hc_inj (h.trans hc3.symm)))
      dsimp only [c] at hne3 ⊢; rw [hcyc_def] at hne3 ⊢; split_ifs at hne3 ⊢
      · exact hB_v0_l2
      · exact hno_p_l2 _ (fun h ↦ hne3 (congrArg p (Fin.ext h))))
    (by rw [Matrix.neg_apply, hB_wb_l2, neg_zero])

private lemma deg2_left_zero_case3_d {K : Type*} [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B) (v₀ : K)
    {m : ℕ} (hm5 : m = 5) (p : Fin (m + 1) → K)
    (cyc : Fin (m + 2) → K) (hcyc_inj : Function.Injective cyc)
    (hcyc_def : ∀ r : Fin (m + 2),
      cyc r = if r.val = 0 then v₀ else p ⟨r.val - 1, by omega⟩)
    (hcyc_step : ∀ r : Fin (m + 2),
      B (cyc r) (cyc ⟨(r.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩) = 1)
    (hcyc_ch : ∀ u v : Fin (m + 2), B (cyc u) (cyc v) ≠ 0 →
      (u.val + 1) % (m + 2) = v.val ∨ (v.val + 1) % (m + 2) = u.val)
    (j : Fin (m + 1)) (hj2 : j.val = 2)
    (wb l2 : K) (hwb_ne_l2 : wb ≠ l2) (hwb_ne_v0 : wb ≠ v₀) (hl2_ne_v0 : l2 ≠ v₀)
    (hwb_not_p : ∀ r : Fin (m + 1), p r ≠ wb) (hl2_not_p : ∀ r : Fin (m + 1), p r ≠ l2)
    (hB_pj_wb : B (p j) wb ≠ 0) (hB_pm_l2 : B (p ⟨m, by omega⟩) l2 ≠ 0)
    (hno_p_wb : ∀ r : Fin (m + 1), r ≠ j → B (p r) wb = 0)
    (hno_p_l2 : ∀ r : Fin (m + 1), r.val ≠ m → B (p r) l2 = 0)
    (hB_v0_wb : B v₀ wb = 0) (hB_v0_l2 : B v₀ l2 = 0) (hB_wb_l2 : B wb l2 = 0) :
    False := by
  let L := m + 2
  have hLpos : 0 < L := by dsimp [L]; omega
  let rot := finRot L 3 hLpos
  let c : Fin L → K := fun i ↦ cyc (rot i)
  have hrot_inj : Function.Injective rot := finRot_inj L 3 hLpos
  have hcyc_valp : ∀ (r : Fin L), r.val ≠ 0 → cyc r = p ⟨r.val - 1, by omega⟩ := fun r hr ↦ by
    rw [hcyc_def r]; split_ifs <;> first | rfl | contradiction
  have hc0 : c ⟨0, by dsimp [L]; omega⟩ = p j := by
    have hval : (rot ⟨0, by dsimp [L]; omega⟩).val = 3 := by
      dsimp [rot, finRot]; exact Nat.mod_eq_of_lt (by dsimp [L]; omega)
    rw [show c ⟨0, by dsimp [L]; omega⟩ = cyc (rot ⟨0, by dsimp [L]; omega⟩) from rfl,
      hcyc_valp _ (by omega)]
    exact congrArg p (Fin.ext (by dsimp only; omega))
  have hc3 : c ⟨3, by dsimp [L]; omega⟩ = p ⟨m, by omega⟩ := by
    have hval : (rot ⟨3, by dsimp [L]; omega⟩).val = 6 := by
      dsimp [rot, finRot]; exact Nat.mod_eq_of_lt (by dsimp [L]; omega)
    rw [show c ⟨3, by dsimp [L]; omega⟩ = cyc (rot ⟨3, by dsimp [L]; omega⟩) from rfl,
      hcyc_valp _ (by omega)]
    exact congrArg p (Fin.ext (by dsimp only; omega))
  have hc_cyc : ∀ i : Fin L, B (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = 1 := by
    intro i; have hst := hcyc_step (rot i); rwa [finRot_succ L 3 hLpos i] at hst
  have hno_cc : ∀ a b : Fin L, B (c a) (c b) ≠ 0 →
      (a.val + 1) % L = b.val ∨ (b.val + 1) % L = a.val := by
    intro a b hne
    have huv := hcyc_ch (rot a) (rot b) hne
    have hrot_step : ∀ x y : Fin L, ((rot x).val + 1) % L = (rot y).val →
        (x.val + 1) % L = y.val := by
      intro x y hxy
      have h1 : rot ⟨(x.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = rot y := by
        dsimp only [rot]; rw [← finRot_succ L 3 hLpos x]; exact Fin.ext hxy
      exact congrArg Fin.val (hrot_inj h1)
    rcases huv with h | h
    · exact Or.inl (hrot_step a b h)
    · exact Or.inr (hrot_step b a h)
  exact not_isMutationOneBounded_C_ge7_leaves_0_3 hSkew h1b (by dsimp [L]; omega : 7 ≤ L)
    c (hcyc_inj.comp hrot_inj) wb l2 hwb_ne_l2
    (fun i h ↦ by
      dsimp only [c] at h; rw [hcyc_def] at h; split_ifs at h
      · exact hwb_ne_v0 h
      · exact hwb_not_p _ h.symm)
    (fun i h ↦ by
      dsimp only [c] at h; rw [hcyc_def] at h; split_ifs at h
      · exact hl2_ne_v0 h
      · exact hl2_not_p _ h.symm)
    hc_cyc (by rw [hc0]; exact hB_pj_wb) (by rw [hc3]; exact hB_pm_l2) hno_cc
    (fun i hi ↦ by
      have hne0 : c i ≠ p j :=
        fun h ↦ hi (congrArg Fin.val ((hcyc_inj.comp hrot_inj) (h.trans hc0.symm)))
      dsimp only [c] at hne0 ⊢; rw [hcyc_def] at hne0 ⊢; split_ifs at hne0 ⊢
      · exact hB_v0_wb
      · exact hno_p_wb _ (fun h ↦ hne0 (congrArg p h)))
    (fun i hi ↦ by
      have hne3 : c i ≠ p ⟨m, by omega⟩ :=
        fun h ↦ hi (congrArg Fin.val ((hcyc_inj.comp hrot_inj) (h.trans hc3.symm)))
      dsimp only [c] at hne3 ⊢; rw [hcyc_def] at hne3 ⊢; split_ifs at hne3 ⊢
      · exact hB_v0_l2
      · exact hno_p_l2 _ (fun h ↦ hne3 (congrArg p (Fin.ext h))))
    hB_wb_l2

private lemma deg2_left_zero_case3_six_a {K : Type*} [Fintype K] [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    (hConn : (TauCeti.diagramGraph B).Connected)
    (hcard_G : (TauCeti.diagramGraph B).edgeFinset.card = Fintype.card K)
    (v₀ : K) {m : ℕ} (hm4 : m = 4) (p : Fin (m + 1) → K)
    (hp_inj : Function.Injective p) (hp_ne : ∀ i : Fin (m + 1), p i ≠ v₀)
    (hB_v0_p0 : B v₀ (p ⟨0, by omega⟩) = 1) (hB_step : ∀ i : Fin m, B (p i.castSucc) (p i.succ) = 1)
    (hB_pm_v0 : B (p ⟨m, by omega⟩) v₀ = 1)
    (hv0_adj : ∀ x : K, B v₀ x ≠ 0 ↔ x = p ⟨0, by omega⟩ ∨ x = p ⟨m, by omega⟩)
    (hp0_adj : ∀ x : K, B (p ⟨0, by omega⟩) x ≠ 0 ↔ x = v₀ ∨ x = p ⟨1, by omega⟩)
    (hpi_adj : ∀ (r : Fin (m + 1)), 0 < r.val → (hr : r.val < m) → r.val ≠ 1 → ∀ x : K,
      B (p r) x ≠ 0 ↔ x = p ⟨r.val - 1, by omega⟩ ∨ x = p ⟨r.val + 1, by omega⟩)
    (wb : K) (hwb_ne_v0 : wb ≠ v₀) (hwb_p : ∀ r : Fin (m + 1), p r ≠ wb)
    (hp1_adj : ∀ x : K, B (p ⟨1, by omega⟩) x ≠ 0 ↔
      x = p ⟨2, by omega⟩ ∨ x = p ⟨0, by omega⟩ ∨ x = wb)
    (hwb_adj : ∀ x : K, B wb x ≠ 0 ↔ x = p ⟨1, by omega⟩) :
    ∃ w : List K, (TauCeti.diagramGraph (matMutWord B w)).IsTree := by
  have hpne : ∀ a b : Fin (m + 1), a.val ≠ b.val → p a ≠ p b :=
    fun a b h ↦ hp_inj.ne (fun heq ↦ h (congrArg Fin.val heq))
  have hpm : p ⟨m, by omega⟩ = p ⟨4, by omega⟩ := congrArg p (Fin.ext hm4)
  exact exists_tree_of_six_cycle_leaf hSkew h1b hConn hcard_G
    (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) (p ⟨3, by omega⟩) (p ⟨4, by omega⟩) v₀ (p ⟨0, by omega⟩) wb
    (fin7_inj_of_ne (hpne _ _ (by dsimp; omega)) (hpne _ _ (by dsimp; omega))
      (hpne _ _ (by dsimp; omega)) (hp_ne _) (hpne _ _ (by dsimp; omega)) (hwb_p _)
      (hpne _ _ (by dsimp; omega)) (hpne _ _ (by dsimp; omega)) (hp_ne _)
      (hpne _ _ (by dsimp; omega)) (hwb_p _) (hpne _ _ (by dsimp; omega)) (hp_ne _)
      (hpne _ _ (by dsimp; omega)) (hwb_p _) (hp_ne _) (hpne _ _ (by dsimp; omega)) (hwb_p _)
      (hp_ne _).symm hwb_ne_v0.symm (hwb_p _))
    (hB_step ⟨1, by omega⟩) (hB_step ⟨2, by omega⟩) (hB_step ⟨3, by omega⟩)
    (by rw [← hpm]; exact hB_pm_v0) hB_v0_p0 (hB_step ⟨0, by omega⟩) hp1_adj
    (hpi_adj ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
    (hpi_adj ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
    (fun x ↦ by rw [hv0_adj x, hpm, or_comm]) hp0_adj hwb_adj

private lemma deg2_left_zero_case3_six_c {K : Type*} [Fintype K] [DecidableEq K]
    {B : Matrix K K ℤ} (hSkew : Bᵀ = -B) (h1b : IsMutationOneBounded B)
    (hConn : (TauCeti.diagramGraph B).Connected)
    (hcard_G : (TauCeti.diagramGraph B).edgeFinset.card = Fintype.card K)
    (v₀ : K) {m : ℕ} (hm4 : m = 4) (p : Fin (m + 1) → K)
    (hp_inj : Function.Injective p) (hp_ne : ∀ i : Fin (m + 1), p i ≠ v₀)
    (hB_v0_p0 : B v₀ (p ⟨0, by omega⟩) = 1) (hB_step : ∀ i : Fin m, B (p i.castSucc) (p i.succ) = 1)
    (hB_pm_v0 : B (p ⟨m, by omega⟩) v₀ = 1)
    (hv0_adj : ∀ x : K, B v₀ x ≠ 0 ↔ x = p ⟨0, by omega⟩ ∨ x = p ⟨m, by omega⟩)
    (hp0_adj : ∀ x : K, B (p ⟨0, by omega⟩) x ≠ 0 ↔ x = v₀ ∨ x = p ⟨1, by omega⟩)
    (hpi_adj : ∀ (r : Fin (m + 1)), 0 < r.val → (hr : r.val < m) → r.val ≠ 1 → ∀ x : K,
      B (p r) x ≠ 0 ↔ x = p ⟨r.val - 1, by omega⟩ ∨ x = p ⟨r.val + 1, by omega⟩)
    (l2 : K) (hl2_ne_v0 : l2 ≠ v₀) (hl2_p : ∀ r : Fin (m + 1), p r ≠ l2)
    (hp4_adj : ∀ x : K, B (p ⟨4, by omega⟩) x ≠ 0 ↔ x = v₀ ∨ x = p ⟨3, by omega⟩ ∨ x = l2)
    (hl2_adj : ∀ x : K, B l2 x ≠ 0 ↔ x = p ⟨4, by omega⟩) :
    ∃ w : List K, (TauCeti.diagramGraph (matMutWord B w)).IsTree := by
  have hpne : ∀ a b : Fin (m + 1), a.val ≠ b.val → p a ≠ p b :=
    fun a b h ↦ hp_inj.ne (fun heq ↦ h (congrArg Fin.val heq))
  have hpm : p ⟨m, by omega⟩ = p ⟨4, by omega⟩ := congrArg p (Fin.ext hm4)
  exact exists_tree_of_six_cycle_leaf hSkew h1b hConn hcard_G
    (p ⟨4, by omega⟩) v₀ (p ⟨0, by omega⟩) (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) (p ⟨3, by omega⟩) l2
    (fin7_inj_of_ne (hp_ne _) (hpne _ _ (by dsimp; omega)) (hpne _ _ (by dsimp; omega))
      (hpne _ _ (by dsimp; omega)) (hpne _ _ (by dsimp; omega)) (hl2_p _)
      (hp_ne _).symm (hp_ne _).symm (hp_ne _).symm (hp_ne _).symm hl2_ne_v0.symm
      (hpne _ _ (by dsimp; omega)) (hpne _ _ (by dsimp; omega)) (hpne _ _ (by dsimp; omega))
      (hl2_p _) (hpne _ _ (by dsimp; omega)) (hpne _ _ (by dsimp; omega)) (hl2_p _)
      (hpne _ _ (by dsimp; omega)) (hl2_p _) (hl2_p _))
    (by rw [← hpm]; exact hB_pm_v0) hB_v0_p0 (hB_step ⟨0, by omega⟩) (hB_step ⟨1, by omega⟩)
    (hB_step ⟨2, by omega⟩) (hB_step ⟨3, by omega⟩) hp4_adj
    (fun x ↦ by rw [hv0_adj x, hpm, or_comm]) hp0_adj
    (hpi_adj ⟨2, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega))
    (hpi_adj ⟨3, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)) hl2_adj

/-- Positively oriented degree-`2` extension whose unique degree-`3` tree vertex lies strictly
inside the connecting path and whose left path endpoint has degree `1` in the tree is
mutation-equivalent to a tree. -/
theorem exists_tree_of_deg2_branch_pos_left_zero {K : Type*} [Fintype K] [DecidableEq K]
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
    (hp0_deg1 : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree
      ⟨p ⟨0, by omega⟩, hp_ne _⟩ = 1) :
    ∃ w : List K, (TauCeti.diagramGraph (matMutWord B w)).IsTree := by
  classical
  let V := {x : K // x ≠ v₀}
  let T : SimpleGraph V := (TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}
  let pV : Fin (m + 1) → V := fun i ↦ ⟨p i, hp_ne i⟩
  have hpV_inj : Function.Injective pV := fun a b h ↦ hp_inj (congrArg Subtype.val h)
  have hT_adj : ∀ x y : V, T.Adj x y ↔ B x.val y.val ≠ 0 :=
    fun x y ↦ diagramGraph_adj_iff_ne_zero hSkew
  have hpV_step : ∀ i : Fin m, T.Adj (pV i.castSucc) (pV i.succ) :=
    fun i ↦ (hT_adj _ _).mpr (by rw [hB_step i]; decide)
  have hdegT : ∀ x : V, T.degree x =
      ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).degree x := fun _ ↦ by convert rfl
  have hdeg_other : ∀ x : V, x ≠ pV j → T.degree x ≤ 2 := fun x hx ↦ by
    have hle := hdeg_le x; rw [← hdegT x] at hle; by_contra hgt
    exact hx (hdeg_uniq x (pV j) (by rw [← hdegT]; omega) hb_deg)
  have hcard_G : (TauCeti.diagramGraph B).edgeFinset.card = Fintype.card K := by
    have he := edgeCard_eq_induce_add_degree (TauCeti.diagramGraph B) v₀
    have hV_ne : Nonempty V := ⟨pV ⟨0, by omega⟩⟩
    have hTc : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}).edgeFinset.card + 1 =
        Fintype.card V := by
      have h := hTree.card_edgeFinset; have hpos : 0 < Fintype.card V := Fintype.card_pos
      have heq := edgeCard_congr_fm (rfl : ((TauCeti.diagramGraph B).induce {x : K | x ≠ v₀}) = _)
      omega
    have hVcard : Fintype.card V + 1 = Fintype.card K := by
      have hc := Fintype.card_subtype_compl (fun x : K ↦ x = v₀)
      have h1 : Fintype.card {x : K // x = v₀} = 1 := Fintype.card_unique
      have hpos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨v₀⟩
      change Fintype.card {x : K // ¬ x = v₀} + 1 = Fintype.card K; omega
    have hdeg_v0 : (TauCeti.diagramGraph B).degree v₀ = 2 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnf : (TauCeti.diagramGraph B).neighborFinset v₀ =
          {p ⟨0, by omega⟩, p ⟨m, by omega⟩} := by
        ext z; rw [SimpleGraph.mem_neighborFinset, diagramGraph_adj_iff_ne_zero hSkew,
          hv0_adj, Finset.mem_insert, Finset.mem_singleton]
      rw [hnf, Finset.card_pair (hp_inj.ne (by intro h; simp [Fin.ext_iff] at h; omega))]
    omega
  have htree_of_drop : ∀ w : List K,
      (TauCeti.diagramGraph (matMutWord B w)).edgeFinset.card + 1 =
        (TauCeti.diagramGraph B).edgeFinset.card →
      (TauCeti.diagramGraph (matMutWord B w)).IsTree := fun w hdrop ↦ by
    have : Nonempty K := ⟨v₀⟩
    exact isTree_of_connected_and_edgeCard
      (diagramGraph_matMutWord_connected hSkew hConn w) (by omega)
  have hp0_adj_K : ∀ x : K, B (p ⟨0, by omega⟩) x ≠ 0 ↔ x = v₀ ∨ x = p ⟨1, by omega⟩ := fun x ↦ by
    by_cases hxv : x = v₀
    · subst x; simp only [true_or, iff_true]; rw [skew_symm_fm hSkew, hB_v0_p0]; decide
    · have h1 : T.degree (pV ⟨0, by omega⟩) = 1 := by rw [hdegT]; exact hp0_deg1
      have hnf : T.neighborFinset (pV ⟨0, by omega⟩) = {pV ⟨1, by omega⟩} := by
        have hsub : ({pV ⟨1, by omega⟩} : Finset V) ⊆ T.neighborFinset (pV ⟨0, by omega⟩) := by
          intro z hz; rw [Finset.mem_singleton] at hz; subst hz
          exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (hpV_step ⟨0, by omega⟩)
        have hcard1 : (T.neighborFinset (pV ⟨0, by omega⟩)).card = 1 := by
          rwa [SimpleGraph.card_neighborFinset_eq_degree]
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_singleton]; omega)).symm
      rw [← hT_adj (pV ⟨0, by omega⟩) ⟨x, hxv⟩, ← SimpleGraph.mem_neighborFinset, hnf,
        Finset.mem_singleton, Subtype.ext_iff]
      simp [pV, hxv]
  have hpi_adj_K : ∀ (r : Fin (m + 1)) (_hr0 : 0 < r.val) (_hrm : r.val < m), r ≠ j →
      ∀ x : K, B (p r) x ≠ 0 ↔
        x = p ⟨r.val - 1, by omega⟩ ∨ x = p ⟨r.val + 1, by omega⟩ := fun r hr0 hrm hrj x ↦ by
    by_cases hxv : x = v₀
    · subst x
      have h0 : B (p r) v₀ = 0 := by
        rw [skew_symm_fm hSkew]; by_contra hne
        rcases (hv0_adj (p r)).mp (by omega) with h | h <;>
        · have := congrArg Fin.val (hp_inj h); dsimp at this; omega
      simp only [h0, ne_eq, not_true_eq_false, false_iff, not_or]
      exact ⟨(hp_ne _).symm, (hp_ne _).symm⟩
    · have hrm1 : T.Adj (pV r) (pV ⟨r.val - 1, by omega⟩) := by
        convert (hpV_step ⟨r.val - 1, by omega⟩).symm using 2
        · exact Fin.ext (by dsimp; omega)
        · exact Fin.ext rfl
      have hrp1 : T.Adj (pV r) (pV ⟨r.val + 1, by omega⟩) := hpV_step ⟨r.val, by omega⟩
      have hadj := deg_le_two_adj_iff (hdeg_other (pV r) (hpV_inj.ne hrj)) hrm1 hrp1
        (hpV_inj.ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)) ⟨x, hxv⟩
      rw [← hT_adj (pV r) ⟨x, hxv⟩, hadj]
      exact ⟨fun h ↦ h.imp (congrArg Subtype.val) (congrArg Subtype.val),
        fun h ↦ h.imp Subtype.ext Subtype.ext⟩
  have hv0_adj_K : ∀ x : K, B v₀ x ≠ 0 ↔ x = p ⟨0, by omega⟩ ∨ x = p ⟨m, by omega⟩ := hv0_adj
  have hbu1 : T.Adj (pV j) (pV ⟨j.val - 1, by omega⟩) := by
    convert (hpV_step ⟨j.val - 1, by omega⟩).symm using 2
    · exact Fin.ext (by dsimp; omega)
    · exact Fin.ext rfl
  have hbu2 : T.Adj (pV j) (pV ⟨j.val + 1, by omega⟩) := hpV_step ⟨j.val, by omega⟩
  have hu12 : pV ⟨j.val - 1, by omega⟩ ≠ pV ⟨j.val + 1, by omega⟩ :=
    hpV_inj.ne (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  obtain ⟨wb, hwb_adj, hwb_ne1, hwb_ne2, hb_adj_iff⟩ :=
    deg_eq_three_exists_third (by rw [hdegT]; exact hb_deg) hbu1 hbu2 hu12
  have hwb_not_p : ∀ r : Fin (m + 1), pV r ≠ wb := fun r hr ↦ by
    rcases path_no_chord hTree pV hpV_inj hpV_step (hr.symm ▸ hwb_adj) with h | h
    · exact hwb_ne2 (hr ▸ congrArg pV (Fin.ext (by dsimp; omega)))
    · exact hwb_ne1 (hr ▸ congrArg pV (Fin.ext (by dsimp; omega)))
  obtain ⟨sb', tbV', htb'_inj, htb'_br, htb'_rng, htb'_c0, htb'_adj, hcard_b⟩ :=
    extract_path_tail hTree (Fintype.card V) (pV j) wb hwb_adj
      (by rw [armCard_eq_card_filter]; exact Finset.card_le_univ _)
      (fun x hx ↦ hdeg_other x (fun h ↦ not_mem_treeBranch_root (pV j) wb (h ▸ hx)))
  have hbr2_no_b := (mem_treeBranch_of_ne_deg2_path hTree pV hpV_inj hpV_step hj0 hjm).2
  have hstep_end : T.Adj (pV ⟨m - 1, by omega⟩) (pV ⟨m, by omega⟩) := by
    convert hpV_step ⟨m - 1, by omega⟩ using 2
    · exact Fin.ext rfl
    · exact Fin.ext (by dsimp; omega)
  obtain ⟨s₂, t2V, ht2_inj, ht2_br, ht2_rng, ht2_c0, ht2_adj, hcard_2⟩ :=
    extract_path_tail hTree (Fintype.card V) (pV ⟨m - 1, by omega⟩) (pV ⟨m, by omega⟩)
      hstep_end (by rw [armCard_eq_card_filter]; exact Finset.card_le_univ _)
      (fun x hx ↦ hdeg_other x (fun h ↦ hbr2_no_b (h ▸ hx)))
  have ha1 : armCard T (pV j) (pV ⟨j.val - 1, by omega⟩) = j.val := by
    have hp := armCard_path_left hTree pV hpV_inj hpV_step j.val (by omega) hj0
      (fun k _ hkj ↦ hdeg_other (pV k) (hpV_inj.ne (by intro h; simp [Fin.ext_iff] at h; omega)))
    have h0 : armCard T (pV ⟨1, by omega⟩) (pV ⟨0, by omega⟩) = 1 :=
      armCard_eq_one_of_degree_one (hpV_step ⟨0, by omega⟩).symm (by rw [hdegT]; exact hp0_deg1)
    have hj_eq : (⟨j.val, by omega⟩ : Fin (m + 1)) = j := Fin.ext rfl
    have hcard_eq : armCard T (pV j) (pV ⟨j.val - 1, by omega⟩) =
        (j.val - 1) + armCard T (pV ⟨1, by omega⟩) (pV ⟨0, by omega⟩) := by
      simpa only [hj_eq] using hp
    omega
  have ha2 : armCard T (pV j) (pV ⟨j.val + 1, by omega⟩) = (m - j.val) + s₂ := by
    let qV : Fin (m + 1) → V := fun r ↦ pV ⟨m - r.val, by omega⟩
    have hqV_inj : Function.Injective qV := fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val (hpV_inj h); dsimp at this; omega)
    have hqV_step : ∀ r : Fin m, T.Adj (qV r.castSucc) (qV r.succ) := fun r ↦ by
      convert (hpV_step ⟨m - 1 - r.val, by omega⟩).symm using 2 <;> exact Fin.ext (by dsimp; omega)
    have hp := armCard_path_left hTree qV hqV_inj hqV_step (m - j.val) (by omega) (by omega)
      (fun k _ hkj ↦ hdeg_other (qV k) (hpV_inj.ne (by intro h; simp [Fin.ext_iff] at h; omega)))
    have hq0 : qV ⟨0, by omega⟩ = pV ⟨m, by omega⟩ := congrArg pV (Fin.ext (by simp))
    have hq1 : qV ⟨1, by omega⟩ = pV ⟨m - 1, by omega⟩ := congrArg pV (Fin.ext (by simp))
    have hqj : qV ⟨m - j.val, by omega⟩ = pV j := congrArg pV (Fin.ext (by dsimp; omega))
    have hqj1 : qV ⟨m - j.val - 1, by omega⟩ = pV ⟨j.val + 1, by omega⟩ :=
      congrArg pV (Fin.ext (by dsimp; omega))
    have hp' : armCard T (pV j) (pV ⟨j.val + 1, by omega⟩) =
        (m - j.val - 1) + armCard T (pV ⟨m - 1, by omega⟩) (pV ⟨m, by omega⟩) := by
      simpa only [hq0, hq1, hqj, hqj1] using hp
    have h2 : armCard T (pV ⟨m - 1, by omega⟩) (pV ⟨m, by omega⟩) = s₂ + 1 := by convert hcard_2
    omega
  have ha3 : armCard T (pV j) wb = sb' + 1 := by convert hcard_b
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
  have hcyc_step : ∀ r : Fin L,
      B (cyc r) (cyc ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = 1 := by
    intro r; have hrL := r.isLt
    by_cases hr0 : r.val = 0
    · have hmod1 : (r.val + 1) % L = 1 := by
        rw [hr0]; exact Nat.mod_eq_of_lt (by dsimp [L]; omega)
      rw [hcyc_val0 r hr0, hcyc_valp _ (by dsimp; omega),
        show (⟨(r.val + 1) % L - 1, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ from
          Fin.ext (by dsimp; omega)]
      exact hB_v0_p0
    · by_cases hrM : r.val + 1 = L
      · rw [hcyc_valp r hr0, hcyc_val0 _ (by dsimp; rw [hrM, Nat.mod_self]),
          show (⟨r.val - 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ from
            Fin.ext (by dsimp [L] at hrM; dsimp; omega)]
        exact hB_pm_v0
      · have hmod : (r.val + 1) % L = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hcyc_valp r hr0, hcyc_valp _ (by dsimp; omega)]
        have hp1 : p ⟨r.val - 1, by omega⟩ =
            p (⟨r.val - 1, by dsimp [L] at *; omega⟩ : Fin m).castSucc :=
          congrArg p (Fin.ext rfl)
        have hp2 : p ⟨(r.val + 1) % L - 1, by omega⟩ =
            p (⟨r.val - 1, by dsimp [L] at *; omega⟩ : Fin m).succ :=
          congrArg p (Fin.ext (by dsimp; rw [hmod]; omega))
        rw [hp1, hp2]; exact hB_step ⟨r.val - 1, by dsimp [L] at *; omega⟩
  have hcyc_deg2 : ∀ r : Fin L, r.val ≠ j.val + 1 → (s₂ = 0 ∨ r.val ≠ m + 1) →
      ∀ x : K, B (cyc r) x ≠ 0 ↔
        x = cyc ⟨(r.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩ ∨
        x = cyc ⟨(r.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
    intro r hrj hrm x; have hrL := r.isLt
    by_cases hr0 : r.val = 0
    · have hprev : (r.val + L - 1) % L = m + 1 := by
        rw [hr0]; dsimp [L]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hnext : (r.val + 1) % L = 1 := by rw [hr0]; exact Nat.mod_eq_of_lt (by dsimp [L]; omega)
      rw [hcyc_val0 r hr0, hcyc_valp _ (by dsimp; omega), hcyc_valp _ (by dsimp; omega),
        show (⟨(r.val + L - 1) % L - 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ from
          Fin.ext (by dsimp; omega),
        show (⟨(r.val + 1) % L - 1, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ from
          Fin.ext (by dsimp; omega), hv0_adj_K, or_comm]
    · by_cases hr1 : r.val = 1
      · have hprev : (r.val + L - 1) % L = 0 := by
          rw [hr1, show 1 + L - 1 = L by omega, Nat.mod_self]
        have hnext : (r.val + 1) % L = 2 := by
          rw [hr1]; exact Nat.mod_eq_of_lt (by dsimp [L]; omega)
        rw [hcyc_valp r hr0, hcyc_val0 _ (by dsimp; exact hprev), hcyc_valp _ (by dsimp; omega),
          show (⟨r.val - 1, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ from Fin.ext (by dsimp; omega),
          show (⟨(r.val + 1) % L - 1, by omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ from
            Fin.ext (by dsimp; omega)]
        exact hp0_adj_K x
      · by_cases hrm1 : r.val = m + 1
        · rcases hrm with hs20 | hne
          · have hprev : (r.val + L - 1) % L = m := by
              rw [hrm1, show m + 1 + L - 1 = L + m by dsimp [L]; omega, Nat.add_mod_left,
                Nat.mod_eq_of_lt (by dsimp [L]; omega)]
            have hnext : (r.val + 1) % L = 0 := by rw [hrm1]; dsimp [L]; exact Nat.mod_self _
            rw [hcyc_valp r hr0, hcyc_valp _ (by dsimp; omega), hcyc_val0 _ (by dsimp; exact hnext),
              show (⟨r.val - 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ from
                Fin.ext (by dsimp; omega),
              show (⟨(r.val + L - 1) % L - 1, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ from
                Fin.ext (by dsimp; omega)]
            by_cases hxv : x = v₀
            · subst x; simp only [or_true, iff_true]; rw [hB_pm_v0]; decide
            · rw [(hT_adj (pV ⟨m, by omega⟩) ⟨x, hxv⟩).symm.trans (ht2_c0 ⟨x, hxv⟩)]
              exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (congrArg Subtype.val h))
                  (fun ⟨hs, _⟩ ↦ by omega),
                fun h ↦ h.elim (fun h ↦ Or.inl (Subtype.ext h)) (fun h ↦ absurd h hxv)⟩
          · exact absurd hrm1 hne
        · have hprev : (r.val + L - 1) % L = r.val - 1 := by
            rw [show r.val + L - 1 = L + (r.val - 1) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          have hnext : (r.val + 1) % L = r.val + 1 := Nat.mod_eq_of_lt (by dsimp [L]; omega)
          rw [hcyc_valp r hr0, hcyc_valp _ (by dsimp; omega), hcyc_valp _ (by dsimp; omega)]
          let q : Fin (m + 1) := ⟨r.val - 1, by omega⟩
          have h := hpi_adj_K q (by dsimp [q]; omega) (by dsimp [q]; omega)
            (by intro heq; apply hrj; have := congrArg Fin.val heq; dsimp [q] at this; omega) x
          have e1 : (⟨(r.val + L - 1) % L - 1, by omega⟩ : Fin (m + 1)) =
              ⟨q.val - 1, by omega⟩ := Fin.ext (by dsimp only [q]; omega)
          have e2 : (⟨(r.val + 1) % L - 1, by omega⟩ : Fin (m + 1)) =
              ⟨q.val + 1, by dsimp [q]; omega⟩ := Fin.ext (by dsimp only [q]; omega)
          rw [e1, e2]; exact h
  by_cases hcase1 : s₂ = 0 ∨ m - j.val = 1
  · exact deg2_left_zero_case1 hSkew h1b hm hjm cyc hcyc_inj hcyc_step hcyc_deg2
      hcase1 htree_of_drop
  · push Not at hcase1; rcases hcase1 with ⟨hs2_ne, hmj_ne1⟩
    by_cases hmj2 : m - j.val = 2
    · exact deg2_left_zero_case2 hSkew h1b v₀ hTree hm p hp_inj hp_ne hv0_adj hj0 hjm hmj2
        cyc (fun _ ↦ rfl) hcyc_inj hcyc_step hcyc_deg2 wb hwb_adj hwb_ne1 hwb_ne2 hb_adj_iff
        tbV' htb'_inj htb'_br htb'_c0 htb'_adj hpV_step htree_of_drop
    · have hmj3 : 3 ≤ m - j.val := by omega
      have hs2_pos : 0 < s₂ := by omega
      have ha_spec := harms (pV j) (pV ⟨j.val - 1, by omega⟩) (pV ⟨j.val + 1, by omega⟩) wb
        hbu1 hbu2 hwb_adj hu12 hwb_ne1.symm hwb_ne2.symm
      dsimp only at ha_spec
      change ((armCard T _ _ = 1 ∧ armCard T _ _ = 1) ∨
          (armCard T _ _ = 1 ∧ armCard T _ _ = 1) ∨
          (armCard T _ _ = 1 ∧ armCard T _ _ = 1)) ∨
        (armCard T _ _ + armCard T _ _ + armCard T _ _ ≤ 7 ∧
          ((armCard T _ _ = 1 ∧ (armCard T _ _ = 2 ∨ armCard T _ _ = 2)) ∨
           (armCard T _ _ = 1 ∧ (armCard T _ _ = 2 ∨ armCard T _ _ = 2)) ∨
           (armCard T _ _ = 1 ∧ (armCard T _ _ = 2 ∨ armCard T _ _ = 2)))) at ha_spec
      rw [ha1, ha2, ha3] at ha_spec
      have ht2_not_p : ∀ r : Fin (m + 1), pV r ≠ t2V ⟨0, hs2_pos⟩ := fun r hr ↦ by
        by_cases hrm : r.val = m
        · rw [show r = ⟨m, by omega⟩ from Fin.ext hrm] at hr; exact (ht2_br ⟨0, hs2_pos⟩).2 hr.symm
        · have hmem : pV r ∈ treeBranch T (pV ⟨m, by omega⟩) (pV ⟨m - 1, by omega⟩) := by
            by_cases hrm1 : r.val = m - 1
            · rw [show r = ⟨m - 1, by omega⟩ from Fin.ext hrm1]
              exact mem_treeBranch_self hstep_end.symm
            · exact path_mem_treeBranch_left pV hpV_inj hpV_step ⟨m, by omega⟩
                (by dsimp; omega) r (by dsimp; omega)
          exact treeBranch_adj_disjoint hTree hstep_end.symm
            (t2V ⟨0, hs2_pos⟩) (hr ▸ hmem) (ht2_br ⟨0, hs2_pos⟩).1
      have hwb_ne_t2 : wb ≠ t2V ⟨0, hs2_pos⟩ := fun h ↦
        treeBranch_disjoint hTree hwb_adj hbu2 hwb_ne2 (t2V ⟨0, hs2_pos⟩)
          (h ▸ mem_treeBranch_self hwb_adj)
          (path_treeBranch_sub_right hTree pV hpV_inj hpV_step j.val hjm _ (ht2_br ⟨0, hs2_pos⟩).1)
      have hB_wb_t2 : B wb.val (t2V ⟨0, hs2_pos⟩).val = 0 := by
        by_contra hne
        exact treeBranch_disjoint hTree hwb_adj hbu2 hwb_ne2 (t2V ⟨0, hs2_pos⟩)
          (mem_treeBranch_of_adj (mem_treeBranch_self hwb_adj) ((hT_adj _ _).mpr hne)
            (fun h ↦ ht2_not_p j h.symm))
          (path_treeBranch_sub_right hTree pV hpV_inj hpV_step j.val hjm _ (ht2_br ⟨0, hs2_pos⟩).1)
      have hno_p_wb : ∀ r : Fin (m + 1), r ≠ j → B (p r) wb.val = 0 := fun r hr ↦ by
        by_contra hne
        have hmem : pV r ∈ treeBranch T (pV j) wb :=
          mem_treeBranch_of_adj (mem_treeBranch_self hwb_adj) ((hT_adj _ _).mpr hne).symm
            (hpV_inj.ne hr)
        rcases lt_trichotomy r.val j.val with hlt | heq | hgt
        · exact treeBranch_disjoint hTree hbu1 hwb_adj hwb_ne1.symm (pV r)
            (path_mem_treeBranch_left pV hpV_inj hpV_step j hj0 r hlt) hmem
        · exact hr (Fin.ext heq)
        · exact treeBranch_disjoint hTree hbu2 hwb_adj hwb_ne2.symm (pV r)
            (path_mem_treeBranch_right pV hpV_inj hpV_step j hjm r hgt) hmem
      have hno_p_t2 : ∀ r : Fin (m + 1), r.val ≠ m → B (p r) (t2V ⟨0, hs2_pos⟩).val = 0 := by
        intro r hr; by_contra hne
        have hadj : T.Adj (t2V ⟨0, hs2_pos⟩) (pV r) := ((hT_adj _ _).mpr hne).symm
        have hmem : pV r ∈ treeBranch T (pV ⟨m - 1, by omega⟩) (pV ⟨m, by omega⟩) :=
          mem_treeBranch_of_adj (ht2_br ⟨0, hs2_pos⟩).1 hadj (by
            intro h
            have h0 := (ht2_adj ⟨0, hs2_pos⟩ (pV ⟨m - 1, by omega⟩)).mp (h ▸ hadj)
            simp only [lt_self_iff_false, ↓reduceDIte] at h0
            rcases h0 with heq | ⟨hi, heq⟩
            · have := congrArg Fin.val (hpV_inj heq); dsimp at this; omega
            · exact absurd (heq.symm ▸ (ht2_br ⟨1, hi⟩).1)
                (treeBranch_adj_disjoint hTree hstep_end.symm (pV ⟨m - 1, by omega⟩)
                  (mem_treeBranch_self hstep_end.symm)))
        have hleft : pV r ∈ treeBranch T (pV ⟨m, by omega⟩) (pV ⟨m - 1, by omega⟩) := by
          by_cases hrm1 : r.val = m - 1
          · rw [show r = ⟨m - 1, by omega⟩ from Fin.ext hrm1]
            exact mem_treeBranch_self hstep_end.symm
          · exact path_mem_treeBranch_left pV hpV_inj hpV_step ⟨m, by omega⟩
              (by dsimp; omega) r (by dsimp; omega)
        exact treeBranch_adj_disjoint hTree hstep_end.symm (pV r) hleft hmem
      have hB_v0_wb : B v₀ wb.val = 0 := by
        by_contra hne; rcases (hv0_adj wb.val).mp hne with h | h <;>
        exact hwb_not_p _ (Subtype.ext h.symm)
      have hB_v0_t2 : B v₀ (t2V ⟨0, hs2_pos⟩).val = 0 := by
        by_contra hne; rcases (hv0_adj _).mp hne with h | h <;>
        exact ht2_not_p _ (Subtype.ext h.symm)
      have hcyc_ch := deg2_left_zero_cyc_ch hSkew v₀ hTree hm p hp_inj hp_ne hv0_adj
        hpV_step cyc (fun _ ↦ rfl)
      have hcases4 :
          (j.val = 1 ∧ sb' = 0 ∧ m - j.val = 3) ∨
          (j.val = 1 ∧ sb' = 0 ∧ 4 ≤ m - j.val) ∨
          (j.val = 1 ∧ sb' = 1 ∧ m - j.val = 3 ∧ s₂ = 1) ∨
          (j.val = 2 ∧ sb' = 0 ∧ m - j.val = 3 ∧ s₂ = 1) := by omega
      rcases hcases4 with ⟨hj1, hsb0, hmj3'⟩ | ⟨hj1, hsb0, hmj4⟩ |
          ⟨hj1, hsb1, hmj3', hs21⟩ | ⟨hj2, hsb0, hmj3', hs21⟩
      · have hm4 : m = 4 := by omega
        have hj_eq : j = ⟨1, by omega⟩ := Fin.ext hj1
        have hwb_adj_K : ∀ x : K, B wb.val x ≠ 0 ↔ x = p ⟨1, by omega⟩ := fun x ↦ by
          by_cases hxv : x = v₀
          · subst x; rw [skew_symm_fm hSkew, hB_v0_wb]; simp [(hp_ne _).symm]
          · rw [← hT_adj wb ⟨x, hxv⟩, htb'_c0 ⟨x, hxv⟩]
            exact ⟨fun h ↦ h.elim (fun h ↦ (congrArg Subtype.val h).trans (congrArg p hj_eq))
                (fun ⟨hs, _⟩ ↦ by omega),
              fun h ↦ Or.inl (Subtype.ext (h.trans (congrArg p hj_eq.symm)))⟩
        have hp1_adj_K : ∀ x : K, B (p ⟨1, by omega⟩) x ≠ 0 ↔
            x = p ⟨2, by omega⟩ ∨ x = p ⟨0, by omega⟩ ∨ x = wb.val := fun x ↦ by
          by_cases hxv : x = v₀
          · subst x
            have h0 : B (p ⟨1, by omega⟩) v₀ = 0 := by
              rw [skew_symm_fm hSkew]; by_contra hne
              rcases (hv0_adj (p ⟨1, by omega⟩)).mp (by omega) with h | h <;>
              · have := congrArg Fin.val (hp_inj h); dsimp at this; omega
            simp only [h0, ne_eq, not_true_eq_false, false_iff, not_or]
            exact ⟨(hp_ne _).symm, (hp_ne _).symm, wb.2.symm⟩
          · rw [← hT_adj (pV ⟨1, by omega⟩) ⟨x, hxv⟩,
              show pV ⟨1, by omega⟩ = pV j from congrArg pV hj_eq.symm, hb_adj_iff ⟨x, hxv⟩,
              show (⟨j.val - 1, by omega⟩ : Fin (m + 1)) = ⟨0, by omega⟩ from
                Fin.ext (by dsimp; omega),
              show (⟨j.val + 1, by omega⟩ : Fin (m + 1)) = ⟨2, by omega⟩ from
                Fin.ext (by dsimp; omega)]
            exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr (Or.inl (congrArg Subtype.val h)))
                (fun h ↦ h.elim (fun h ↦ Or.inl (congrArg Subtype.val h))
                  (fun h ↦ Or.inr (Or.inr (congrArg Subtype.val h)))),
              fun h ↦ h.elim (fun h ↦ Or.inr (Or.inl (Subtype.ext h)))
                (fun h ↦ h.elim (fun h ↦ Or.inl (Subtype.ext h))
                  (fun h ↦ Or.inr (Or.inr (Subtype.ext h))))⟩
        exact deg2_left_zero_case3_six_a hSkew h1b hConn hcard_G v₀ hm4 p hp_inj hp_ne
          hB_v0_p0 hB_step hB_pm_v0 hv0_adj_K hp0_adj_K
          (fun r hr0 hrm hr1 ↦ hpi_adj_K r hr0 hrm (fun h ↦ hr1 (by rw [h, hj1])))
          wb.val wb.2 (fun r h ↦ hwb_not_p r (Subtype.ext h)) hp1_adj_K hwb_adj_K
      · exact (deg2_left_zero_case3_b hSkew h1b v₀ (by omega) p cyc hcyc_inj (fun _ ↦ rfl)
          hcyc_step hcyc_ch j hj1 wb.val (t2V ⟨0, hs2_pos⟩).val
          (fun h ↦ hwb_ne_t2 (Subtype.ext h)) wb.2 (t2V ⟨0, hs2_pos⟩).2
          (fun r h ↦ hwb_not_p r (Subtype.ext h)) (fun r h ↦ ht2_not_p r (Subtype.ext h))
          ((hT_adj _ _).mp hwb_adj) ((hT_adj _ _).mp ((ht2_c0 _).mpr (Or.inr ⟨hs2_pos, rfl⟩)))
          hno_p_wb hno_p_t2 hB_v0_wb hB_v0_t2 hB_wb_t2).elim
      · have hm4 : m = 4 := by omega
        have hl2_adj_K : ∀ x : K, B (t2V ⟨0, hs2_pos⟩).val x ≠ 0 ↔ x = p ⟨4, by omega⟩ := fun x ↦ by
          by_cases hxv : x = v₀
          · subst x; rw [skew_symm_fm hSkew, hB_v0_t2]; simp [(hp_ne _).symm]
          · rw [← hT_adj (t2V ⟨0, hs2_pos⟩) ⟨x, hxv⟩, ht2_adj ⟨0, hs2_pos⟩ ⟨x, hxv⟩]
            simp only [lt_self_iff_false, ↓reduceDIte]
            exact ⟨fun h ↦ h.elim
                (fun h ↦ (congrArg Subtype.val h).trans (congrArg p (Fin.ext hm4)))
                (fun ⟨hi, _⟩ ↦ by omega),
              fun h ↦ Or.inl (Subtype.ext (h.trans (congrArg p (Fin.ext hm4.symm))))⟩
        have hp4_adj_K : ∀ x : K, B (p ⟨4, by omega⟩) x ≠ 0 ↔
            x = v₀ ∨ x = p ⟨3, by omega⟩ ∨ x = (t2V ⟨0, hs2_pos⟩).val := fun x ↦ by
          by_cases hxv : x = v₀
          · subst x; simp only [true_or, iff_true]
            rw [← congrArg p (Fin.ext hm4 : (⟨m, by omega⟩ : Fin (m + 1)) = ⟨4, by omega⟩),
              hB_pm_v0]; decide
          · rw [← hT_adj (pV ⟨4, by omega⟩) ⟨x, hxv⟩,
              ← congrArg pV (Fin.ext hm4 : (⟨m, by omega⟩ : Fin (m + 1)) = ⟨4, by omega⟩),
              ht2_c0 ⟨x, hxv⟩,
              congrArg pV (Fin.ext (by dsimp; omega) :
                (⟨m - 1, by omega⟩ : Fin (m + 1)) = ⟨3, by omega⟩)]
            exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr (Or.inl (congrArg Subtype.val h)))
                (fun ⟨_, h⟩ ↦ Or.inr (Or.inr (congrArg Subtype.val h))),
              fun h ↦ h.elim (fun h ↦ absurd h hxv)
                (fun h ↦ h.elim (fun h ↦ Or.inl (Subtype.ext h))
                  (fun h ↦ Or.inr ⟨hs2_pos, Subtype.ext h⟩))⟩
        exact deg2_left_zero_case3_six_c hSkew h1b hConn hcard_G v₀ hm4 p hp_inj hp_ne
          hB_v0_p0 hB_step hB_pm_v0 hv0_adj_K hp0_adj_K
          (fun r hr0 hrm hr1 ↦ hpi_adj_K r hr0 hrm (fun h ↦ hr1 (by rw [h, hj1])))
          (t2V ⟨0, hs2_pos⟩).val (t2V ⟨0, hs2_pos⟩).2 (fun r h ↦ ht2_not_p r (Subtype.ext h))
          hp4_adj_K hl2_adj_K
      · exact (deg2_left_zero_case3_d hSkew h1b v₀ (by omega) p cyc hcyc_inj (fun _ ↦ rfl)
          hcyc_step hcyc_ch j hj2 wb.val (t2V ⟨0, hs2_pos⟩).val
          (fun h ↦ hwb_ne_t2 (Subtype.ext h)) wb.2 (t2V ⟨0, hs2_pos⟩).2
          (fun r h ↦ hwb_not_p r (Subtype.ext h)) (fun r h ↦ ht2_not_p r (Subtype.ext h))
          ((hT_adj _ _).mp hwb_adj) ((hT_adj _ _).mp ((ht2_c0 _).mpr (Or.inr ⟨hs2_pos, rfl⟩)))
          hno_p_wb hno_p_t2 hB_v0_wb hB_v0_t2 hB_wb_t2).elim

end Case2BReduction

end PaperLib.ClusterAlgebra
