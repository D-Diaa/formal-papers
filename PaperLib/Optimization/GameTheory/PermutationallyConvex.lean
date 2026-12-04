module

public import PaperLib.Optimization.GameTheory.Cooperative

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Permutationally Convex Cooperative Games

This module develops Granot–Huberman's theory of permutationally convex cooperative cost games
and worth games over finite player sets:

* **Prefix coalitions and permutational convexity**: `GameTheory.prefixCoalition`,
  `GameTheory.IsPermutationallyConvexCostOn`, `GameTheory.IsPermutationallyConvexCost`,
  `GameTheory.IsPermutationallyConvexOn`, `GameTheory.IsPermutationallyConvex`, together with
  negation duality and modular-shift invariance.
* **Cost cores, marginal cost vectors, and savings games**: `GameTheory.costCore`,
  `GameTheory.marginalCostVector`, `GameTheory.CooperativeGame.ofCostSavings`, and the duality
  identities linking `costCore` to `CooperativeGame.core`.
* **Granot–Huberman Theorem 1**: for any grounded permutationally convex cost function, the
  marginal cost vector along an ordering witnessing permutational convexity lies in `costCore`
  (`GameTheory.IsPermutationallyConvexCostOn.marginalCostVector_mem_costCore`), giving
  nonemptiness of the cost core (`GameTheory.IsPermutationallyConvexCost.costCore_nonempty`), of
  the savings-game core (`GameTheory.IsPermutationallyConvexCost.ofCostSavings_core_nonempty`),
  and balancedness of the savings game
  (`GameTheory.IsPermutationallyConvexCost.ofCostSavings_isBalanced`).

## Main declarations

* `GameTheory.prefixCoalition`, `GameTheory.IsPermutationallyConvexCostOn`,
  `GameTheory.IsPermutationallyConvexCost`, `GameTheory.IsPermutationallyConvexOn`,
  `GameTheory.IsPermutationallyConvex`.
* `GameTheory.costCore`, `GameTheory.marginalCostVector`,
  `GameTheory.mem_costCore_iff_neg_mem_core`,
  `GameTheory.IsPermutationallyConvexCostOn.marginalCostVector_mem_costCore`,
  `GameTheory.IsPermutationallyConvexCost.costCore_nonempty`,
  `GameTheory.IsPermutationallyConvexOn.marginalVector_mem_core`.
* `GameTheory.CooperativeGame.ofCostSavings`,
  `GameTheory.mem_costCore_iff_sub_mem_ofCostSavings_core`,
  `GameTheory.IsPermutationallyConvexCostOn.ofCostSavings_isPermutationallyConvexOn`,
  `GameTheory.IsPermutationallyConvexCost.ofCostSavings_core_nonempty`,
  `GameTheory.IsPermutationallyConvexCost.ofCostSavings_isBalanced`.
-/

public section

open scoped BigOperators

namespace GameTheory

section PrefixCoalitions

variable {ι : Type*} [Fintype ι]

/-- The prefix coalition `P_k^σ = {i ∈ ι | σ i < k}` determined by an ordering
`σ : ι ≃ Fin (Fintype.card ι)` and cutoff `k : ℕ`. -/
def prefixCoalition (σ : ι ≃ Fin (Fintype.card ι)) (k : ℕ) : Finset ι :=
  Finset.univ.filter fun i ↦ (σ i : ℕ) < k

lemma prefixCoalition_def (σ : ι ≃ Fin (Fintype.card ι)) (k : ℕ) :
    prefixCoalition σ k = Finset.univ.filter fun i ↦ (σ i : ℕ) < k := by
  rfl

@[simp, grind =]
lemma mem_prefixCoalition_iff {σ : ι ≃ Fin (Fintype.card ι)} {k : ℕ} {i : ι} :
    i ∈ prefixCoalition σ k ↔ (σ i : ℕ) < k := by
  simp [prefixCoalition_def]

@[simp]
lemma prefixCoalition_zero (σ : ι ≃ Fin (Fintype.card ι)) :
    prefixCoalition σ 0 = ∅ := by
  ext i
  simp

lemma prefixCoalition_eq_univ_of_le {σ : ι ≃ Fin (Fintype.card ι)} {k : ℕ}
    (hk : Fintype.card ι ≤ k) : prefixCoalition σ k = Finset.univ := by
  ext i
  simp [Nat.lt_of_lt_of_le (σ i).isLt hk]

@[simp]
lemma prefixCoalition_card (σ : ι ≃ Fin (Fintype.card ι)) :
    prefixCoalition σ (Fintype.card ι) = Finset.univ :=
  prefixCoalition_eq_univ_of_le le_rfl

lemma prefixCoalition_mono (σ : ι ≃ Fin (Fintype.card ι)) {j k : ℕ} (hjk : j ≤ k) :
    prefixCoalition σ j ⊆ prefixCoalition σ k := by
  intro i hi
  rw [mem_prefixCoalition_iff] at hi ⊢
  exact lt_of_lt_of_le hi hjk

lemma notMem_prefixCoalition_of_le {σ : ι ≃ Fin (Fintype.card ι)} {k : ℕ} {i : ι}
    (hki : k ≤ (σ i : ℕ)) : i ∉ prefixCoalition σ k := by
  rw [mem_prefixCoalition_iff]
  omega

lemma prefixCoalition_succ_of_lt [DecidableEq ι] (σ : ι ≃ Fin (Fintype.card ι)) {k : ℕ}
    (hk : k < Fintype.card ι) :
    prefixCoalition σ (k + 1) = insert (σ.symm ⟨k, hk⟩) (prefixCoalition σ k) := by
  ext i
  simp only [mem_prefixCoalition_iff, Finset.mem_insert]
  constructor
  · intro hi
    by_cases heq : (σ i : ℕ) = k
    · left
      have hfin : σ i = ⟨k, hk⟩ := Fin.ext heq
      rw [← hfin, Equiv.symm_apply_apply]
    · right
      omega
  · rintro (rfl | hi)
    · simp
    · omega

end PrefixCoalitions

section PermutationallyConvexDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A cost function `c : Finset ι → ℝ` is *permutationally convex* with respect to ordering
`σ : ι ≃ Fin (Fintype.card ι)` if for all `j ≤ k ≤ |ι|` and every coalition `S` disjoint from
`prefixCoalition σ k`, the marginal cost satisfies `c(P_k ∪ S) - c(P_k) ≤ c(P_j ∪ S) - c(P_j)`. -/
def IsPermutationallyConvexCostOn (c : Finset ι → ℝ)
    (σ : ι ≃ Fin (Fintype.card ι)) : Prop :=
  ∀ ⦃j k : ℕ⦄, j ≤ k → k ≤ Fintype.card ι → ∀ S : Finset ι,
    Disjoint S (prefixCoalition σ k) →
    c (prefixCoalition σ k ∪ S) - c (prefixCoalition σ k) ≤
      c (prefixCoalition σ j ∪ S) - c (prefixCoalition σ j)

lemma isPermutationallyConvexCostOn_def (c : Finset ι → ℝ)
    (σ : ι ≃ Fin (Fintype.card ι)) :
    IsPermutationallyConvexCostOn c σ =
      (∀ ⦃j k : ℕ⦄, j ≤ k → k ≤ Fintype.card ι → ∀ S : Finset ι,
        Disjoint S (prefixCoalition σ k) →
        c (prefixCoalition σ k ∪ S) - c (prefixCoalition σ k) ≤
          c (prefixCoalition σ j ∪ S) - c (prefixCoalition σ j)) := by
  rfl

@[simp, grind =]
lemma isPermutationallyConvexCostOn_iff {c : Finset ι → ℝ}
    {σ : ι ≃ Fin (Fintype.card ι)} :
    IsPermutationallyConvexCostOn c σ ↔
      ∀ ⦃j k : ℕ⦄, j ≤ k → k ≤ Fintype.card ι → ∀ S : Finset ι,
        Disjoint S (prefixCoalition σ k) →
        c (prefixCoalition σ k ∪ S) - c (prefixCoalition σ k) ≤
          c (prefixCoalition σ j ∪ S) - c (prefixCoalition σ j) := by
  rfl

/-- A cost function `c : Finset ι → ℝ` is *permutationally convex* if there exists an ordering `σ`
for which `IsPermutationallyConvexCostOn c σ` holds. -/
def IsPermutationallyConvexCost (c : Finset ι → ℝ) : Prop :=
  ∃ σ : ι ≃ Fin (Fintype.card ι), IsPermutationallyConvexCostOn c σ

lemma isPermutationallyConvexCost_def (c : Finset ι → ℝ) :
    IsPermutationallyConvexCost c =
      (∃ σ : ι ≃ Fin (Fintype.card ι), IsPermutationallyConvexCostOn c σ) := by
  rfl

@[simp, grind =]
lemma isPermutationallyConvexCost_iff {c : Finset ι → ℝ} :
    IsPermutationallyConvexCost c ↔
      ∃ σ : ι ≃ Fin (Fintype.card ι), IsPermutationallyConvexCostOn c σ := by
  rfl

/-- A worth function `v : Finset ι → ℝ` is *permutationally convex* along `σ` if marginal
worth contributions along `prefixCoalition σ k` are nondecreasing in `k`. -/
def IsPermutationallyConvexOn (v : Finset ι → ℝ)
    (σ : ι ≃ Fin (Fintype.card ι)) : Prop :=
  ∀ ⦃j k : ℕ⦄, j ≤ k → k ≤ Fintype.card ι → ∀ S : Finset ι,
    Disjoint S (prefixCoalition σ k) →
    v (prefixCoalition σ j ∪ S) - v (prefixCoalition σ j) ≤
      v (prefixCoalition σ k ∪ S) - v (prefixCoalition σ k)

lemma isPermutationallyConvexOn_def (v : Finset ι → ℝ)
    (σ : ι ≃ Fin (Fintype.card ι)) :
    IsPermutationallyConvexOn v σ =
      (∀ ⦃j k : ℕ⦄, j ≤ k → k ≤ Fintype.card ι → ∀ S : Finset ι,
        Disjoint S (prefixCoalition σ k) →
        v (prefixCoalition σ j ∪ S) - v (prefixCoalition σ j) ≤
          v (prefixCoalition σ k ∪ S) - v (prefixCoalition σ k)) := by
  rfl

@[simp, grind =]
lemma isPermutationallyConvexOn_iff {v : Finset ι → ℝ}
    {σ : ι ≃ Fin (Fintype.card ι)} :
    IsPermutationallyConvexOn v σ ↔
      ∀ ⦃j k : ℕ⦄, j ≤ k → k ≤ Fintype.card ι → ∀ S : Finset ι,
        Disjoint S (prefixCoalition σ k) →
        v (prefixCoalition σ j ∪ S) - v (prefixCoalition σ j) ≤
          v (prefixCoalition σ k ∪ S) - v (prefixCoalition σ k) := by
  rfl

/-- A worth function `v : Finset ι → ℝ` is *permutationally convex* if there exists an ordering
`σ` for which `IsPermutationallyConvexOn v σ` holds. -/
def IsPermutationallyConvex (v : Finset ι → ℝ) : Prop :=
  ∃ σ : ι ≃ Fin (Fintype.card ι), IsPermutationallyConvexOn v σ

lemma isPermutationallyConvex_def (v : Finset ι → ℝ) :
    IsPermutationallyConvex v =
      (∃ σ : ι ≃ Fin (Fintype.card ι), IsPermutationallyConvexOn v σ) := by
  rfl

@[simp, grind =]
lemma isPermutationallyConvex_iff {v : Finset ι → ℝ} :
    IsPermutationallyConvex v ↔
      ∃ σ : ι ≃ Fin (Fintype.card ι), IsPermutationallyConvexOn v σ := by
  rfl

/-- Negation duality along a fixed ordering `σ`: `-c` is permutationally convex as a worth
function along `σ` iff `c` is permutationally convex as a cost function along `σ`. -/
theorem isPermutationallyConvexOn_neg_iff {c : Finset ι → ℝ}
    {σ : ι ≃ Fin (Fintype.card ι)} :
    IsPermutationallyConvexOn (fun S ↦ -c S) σ ↔ IsPermutationallyConvexCostOn c σ := by
  simp only [isPermutationallyConvexOn_iff, isPermutationallyConvexCostOn_iff]
  constructor <;> intro h j k hjk hk S hdisj <;> have h' := h hjk hk S hdisj <;> linarith

/-- Negation duality: `-c` is permutationally convex as a worth function iff `c` is
permutationally convex as a cost function. -/
theorem isPermutationallyConvex_neg_iff {c : Finset ι → ℝ} :
    IsPermutationallyConvex (fun S ↦ -c S) ↔ IsPermutationallyConvexCost c :=
  exists_congr fun _ ↦ isPermutationallyConvexOn_neg_iff

/-- Adding a modular term `∑ i ∈ S, d i` preserves permutational convexity along `σ`. -/
theorem isPermutationallyConvexOn_add_sum {v : Finset ι → ℝ}
    {σ : ι ≃ Fin (Fintype.card ι)} (hv : IsPermutationallyConvexOn v σ) (d : ι → ℝ) :
    IsPermutationallyConvexOn (fun S ↦ v S + ∑ i ∈ S, d i) σ := by
  intro j k hjk hk S hdisj
  have hdisj_j : Disjoint (prefixCoalition σ j) S :=
    hdisj.symm.mono_left (prefixCoalition_mono σ hjk)
  have hdisj_k : Disjoint (prefixCoalition σ k) S := hdisj.symm
  simp only [Finset.sum_union hdisj_j, Finset.sum_union hdisj_k]
  have hv' := hv hjk hk S hdisj
  linarith

end PermutationallyConvexDefs

section CostCore

variable {ι : Type*} [Fintype ι]

/-- The *cost core* of a cost function `c : Finset ι → ℝ`: efficient cost allocations `a` whose
coalitional sums satisfy `∑ i ∈ T, a i ≤ c T` for every coalition `T`. -/
def costCore (c : Finset ι → ℝ) : Set (ι → ℝ) :=
  {a | ∑ i : ι, a i = c Finset.univ ∧ ∀ T : Finset ι, ∑ i ∈ T, a i ≤ c T}

lemma costCore_def (c : Finset ι → ℝ) :
    costCore c =
      {a | ∑ i : ι, a i = c Finset.univ ∧ ∀ T : Finset ι, ∑ i ∈ T, a i ≤ c T} := by
  rfl

@[simp, grind =]
lemma mem_costCore_iff {c : Finset ι → ℝ} {a : ι → ℝ} :
    a ∈ costCore c ↔ ∑ i : ι, a i = c Finset.univ ∧ ∀ T : Finset ι, ∑ i ∈ T, a i ≤ c T := by
  rfl

/-- An allocation `a` lies in the cost core of `c` (with `c ∅ = 0`) iff `-a` lies in the
cooperative core of the negated worth game `-c`. -/
theorem mem_costCore_iff_neg_mem_core {c : Finset ι → ℝ} (hc0 : c ∅ = 0) {a : ι → ℝ} :
    a ∈ costCore c ↔
      (-a) ∈ (⟨fun S ↦ -c S, by simp [hc0]⟩ : CooperativeGame ι).core := by
  simp only [mem_costCore_iff, CooperativeGame.mem_core_iff,
    Pi.neg_apply, Finset.sum_neg_distrib]
  constructor
  · rintro ⟨heff, hcoal⟩
    exact ⟨by linarith, fun T ↦ by linarith [hcoal T]⟩
  · rintro ⟨heff, hcoal⟩
    exact ⟨by linarith, fun T ↦ by linarith [hcoal T]⟩

/-- The *marginal cost vector* along ordering `σ : ι ≃ Fin (Fintype.card ι)`, assigning player `i`
the incremental cost `c(P_{σ(i)+1}^σ) - c(P_{σ(i)}^σ)`. -/
def marginalCostVector (c : Finset ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) : ℝ :=
  c (prefixCoalition σ ((σ i : ℕ) + 1)) - c (prefixCoalition σ (σ i : ℕ))

lemma marginalCostVector_def (c : Finset ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι)) :
    marginalCostVector c σ =
      fun i ↦ c (prefixCoalition σ ((σ i : ℕ) + 1)) - c (prefixCoalition σ (σ i : ℕ)) := by
  rfl

@[simp]
lemma marginalCostVector_apply (c : Finset ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) :
    marginalCostVector c σ i =
      c (prefixCoalition σ ((σ i : ℕ) + 1)) - c (prefixCoalition σ (σ i : ℕ)) := by
  rfl

/-- The negation of the marginal cost vector of `c` along `σ` coincides with the marginal worth
vector of the negated game `-c` along `σ`. -/
theorem marginalCostVector_neg_eq (c : Finset ι → ℝ) (hc0 : c ∅ = 0)
    (σ : ι ≃ Fin (Fintype.card ι)) :
    -(marginalCostVector c σ) =
      (⟨fun S ↦ -c S, by simp [hc0]⟩ : CooperativeGame ι).marginalVector σ := by
  classical
  ext i
  rw [Pi.neg_apply, marginalCostVector_apply, CooperativeGame.marginalVector_apply,
    CooperativeGame.coe_mk]
  have h1 : Finset.univ.filter (fun j ↦ σ j ≤ σ i) = prefixCoalition σ ((σ i : ℕ) + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_prefixCoalition_iff,
      Fin.le_def]
    omega
  have h2 : Finset.univ.filter (fun j ↦ σ j < σ i) = prefixCoalition σ (σ i : ℕ) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_prefixCoalition_iff,
      Fin.lt_def]
  rw [h1, h2]
  ring

/-- Telescoping sum of `marginalCostVector c σ` over any prefix coalition `prefixCoalition σ m`. -/
theorem sum_prefixCoalition_marginalCostVector (c : Finset ι → ℝ)
    (σ : ι ≃ Fin (Fintype.card ι)) {m : ℕ} (hm : m ≤ Fintype.card ι) :
    ∑ i ∈ prefixCoalition σ m, marginalCostVector c σ i = c (prefixCoalition σ m) - c ∅ := by
  classical
  induction m with
  | zero =>
    simp
  | succ k ih =>
    have hk : k < Fintype.card ι := Nat.lt_of_succ_le hm
    have hih := ih hk.le
    rw [prefixCoalition_succ_of_lt σ hk]
    have hnot : σ.symm ⟨k, hk⟩ ∉ prefixCoalition σ k := by
      simp
    rw [Finset.sum_insert hnot, hih, marginalCostVector_apply]
    simp only [Equiv.apply_symm_apply, Fin.val_mk]
    rw [← prefixCoalition_succ_of_lt σ hk]
    ring

/-- Efficiency identity: the total marginal cost vector sums to `c(univ) - c(∅)`. -/
theorem sum_marginalCostVector (c : Finset ι → ℝ) (σ : ι ≃ Fin (Fintype.card ι)) :
    ∑ i : ι, marginalCostVector c σ i = c Finset.univ - c ∅ := by
  simpa using sum_prefixCoalition_marginalCostVector c σ le_rfl

end CostCore

section GranotHubermanTheorem1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Granot–Huberman Theorem 1**: if `c` is grounded (`c ∅ = 0`) and permutationally convex
along ordering `σ`, then `marginalCostVector c σ` belongs to `costCore c`. -/
theorem IsPermutationallyConvexCostOn.marginalCostVector_mem_costCore
    {c : Finset ι → ℝ} (hc0 : c ∅ = 0) {σ : ι ≃ Fin (Fintype.card ι)}
    (hpc : IsPermutationallyConvexCostOn c σ) :
    marginalCostVector c σ ∈ costCore c := by
  refine ⟨by rw [sum_marginalCostVector c σ, hc0, sub_zero], fun T ↦ ?_⟩
  have hinv : ∀ d : ℕ, ∀ m : ℕ, m ≤ Fintype.card ι → m + d = Fintype.card ι →
      ∑ i ∈ T \ prefixCoalition σ m, marginalCostVector c σ i ≤
        c (prefixCoalition σ m ∪ (T \ prefixCoalition σ m)) - c (prefixCoalition σ m) := by
    intro d
    induction d with
    | zero =>
      intro m hm hmd
      have hm_eq : m = Fintype.card ι := by omega
      subst hm_eq
      have hsdiff_empty : T \ Finset.univ = ∅ :=
        Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ T)
      rw [prefixCoalition_card, hsdiff_empty, Finset.sum_empty, Finset.union_empty, sub_self]
    | succ d' ih =>
      intro m hm hmd
      have hm_lt : m < Fintype.card ι := by omega
      let x : ι := σ.symm ⟨m, hm_lt⟩
      have hsucc : prefixCoalition σ (m + 1) = insert x (prefixCoalition σ m) :=
        prefixCoalition_succ_of_lt σ hm_lt
      have hx_not : x ∉ prefixCoalition σ m := by simp [x]
      have ih_step := ih (m + 1) hm_lt (by omega)
      by_cases hxT : x ∈ T
      · have hsdiff : T \ prefixCoalition σ m =
            insert x (T \ prefixCoalition σ (m + 1)) := by
          ext y
          rw [hsucc]
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨hyT, hym⟩
            by_cases hyx : y = x
            · exact Or.inl hyx
            · exact Or.inr ⟨hyT, fun h ↦ h.elim hyx hym⟩
          · rintro (rfl | ⟨hyT, hyn⟩)
            · exact ⟨hxT, hx_not⟩
            · exact ⟨hyT, fun h ↦ hyn (Or.inr h)⟩
        have hx_not_sdiff : x ∉ T \ prefixCoalition σ (m + 1) := by
          rw [Finset.mem_sdiff, hsucc]
          intro h
          exact h.2 (Finset.mem_insert_self x _)
        have hunion : prefixCoalition σ m ∪ (T \ prefixCoalition σ m) =
            prefixCoalition σ (m + 1) ∪ (T \ prefixCoalition σ (m + 1)) := by
          rw [hsdiff, hsucc]
          ext y
          simp only [Finset.mem_union, Finset.mem_insert]
          tauto
        have hx_marg : marginalCostVector c σ x =
            c (prefixCoalition σ (m + 1)) - c (prefixCoalition σ m) := by
          rw [marginalCostVector_apply]
          simp [x]
        rw [hunion, hsdiff, Finset.sum_insert hx_not_sdiff]
        linarith
      · have hsdiff : T \ prefixCoalition σ m = T \ prefixCoalition σ (m + 1) := by
          ext y
          rw [hsucc]
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨hyT, hym⟩
            refine ⟨hyT, fun h ↦ ?_⟩
            rcases h with rfl | h
            · exact hxT hyT
            · exact hym h
          · rintro ⟨hyT, hyn⟩
            exact ⟨hyT, fun h ↦ hyn (Or.inr h)⟩
        have hdisj : Disjoint (T \ prefixCoalition σ (m + 1)) (prefixCoalition σ (m + 1)) :=
          disjoint_sdiff_self_left
        have hpc := hpc (Nat.le_succ m) hm_lt (T \ prefixCoalition σ (m + 1)) hdisj
        rw [hsdiff]
        exact ih_step.trans hpc
  have h0 := hinv (Fintype.card ι) 0 (Nat.zero_le _) (zero_add _)
  simpa [hc0] using h0

/-- **Granot–Huberman Corollary**: every grounded permutationally convex cost game has a nonempty
cost core. -/
theorem IsPermutationallyConvexCost.costCore_nonempty
    {c : Finset ι → ℝ} (hc0 : c ∅ = 0) (hpc : IsPermutationallyConvexCost c) :
    (costCore c).Nonempty := by
  obtain ⟨σ, hσ⟩ := hpc
  exact ⟨marginalCostVector c σ, hσ.marginalCostVector_mem_costCore hc0⟩

/-- Worth-game counterpart of Granot–Huberman Theorem 1: if `v` is grounded and permutationally
convex along `σ`, then the marginal worth vector along `σ` lies in `v.core`. -/
theorem IsPermutationallyConvexOn.marginalVector_mem_core
    (v : CooperativeGame ι) {σ : ι ≃ Fin (Fintype.card ι)}
    (hpv : IsPermutationallyConvexOn v σ) : v.marginalVector σ ∈ v.core := by
  let c : Finset ι → ℝ := fun S ↦ -v S
  have hc0 : c ∅ = 0 := by simp [c]
  have hpc : IsPermutationallyConvexCostOn c σ := by
    rw [← isPermutationallyConvexOn_neg_iff]
    simpa [c] using hpv
  have hmem := hpc.marginalCostVector_mem_costCore hc0
  rw [mem_costCore_iff_neg_mem_core hc0, marginalCostVector_neg_eq c hc0 σ] at hmem
  simpa [c, CooperativeGame.ext_iff] using hmem

end GranotHubermanTheorem1

namespace CooperativeGame

section SavingsDef

variable {ι : Type*}

/-- The TU *savings cooperative game* associated with a grounded cost function `c : Finset ι → ℝ`
and standalone costs `d : ι → ℝ`, defined by `v(S) = ∑ i ∈ S, d i - c(S)`. -/
def ofCostSavings (c : Finset ι → ℝ) (hc0 : c ∅ = 0) (d : ι → ℝ) : CooperativeGame ι where
  val S := (∑ i ∈ S, d i) - c S
  val_empty := by simp [hc0]

lemma ofCostSavings_def (c : Finset ι → ℝ) (hc0 : c ∅ = 0) (d : ι → ℝ) :
    ofCostSavings c hc0 d = ⟨fun S ↦ (∑ i ∈ S, d i) - c S, by simp [hc0]⟩ := by
  rfl

@[simp, grind =]
lemma ofCostSavings_apply (c : Finset ι → ℝ) (hc0 : c ∅ = 0) (d : ι → ℝ) (S : Finset ι) :
    ofCostSavings c hc0 d S = (∑ i ∈ S, d i) - c S := by
  rfl

end SavingsDef

end CooperativeGame

section SavingsCore

variable {ι : Type*} [Fintype ι]

/-- A cost allocation `a` belongs to `costCore c` iff the savings allocation `d - a` belongs to
the core of `CooperativeGame.ofCostSavings c hc0 d`. -/
theorem mem_costCore_iff_sub_mem_ofCostSavings_core {c : Finset ι → ℝ} (hc0 : c ∅ = 0)
    (d a : ι → ℝ) :
    a ∈ costCore c ↔ (d - a) ∈ (CooperativeGame.ofCostSavings c hc0 d).core := by
  simp only [mem_costCore_iff, CooperativeGame.mem_core_iff, CooperativeGame.ofCostSavings_apply,
    Pi.sub_apply, Finset.sum_sub_distrib]
  constructor
  · rintro ⟨heff, hcoal⟩
    exact ⟨by rw [heff], fun T ↦ by linarith [hcoal T]⟩
  · rintro ⟨heff, hcoal⟩
    exact ⟨by linarith, fun T ↦ by linarith [hcoal T]⟩

end SavingsCore

section SavingsPC

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The savings game `CooperativeGame.ofCostSavings c hc0 d` is permutationally convex along `σ`
whenever `c` is permutationally convex along `σ`. -/
theorem IsPermutationallyConvexCostOn.ofCostSavings_isPermutationallyConvexOn
    {c : Finset ι → ℝ} (hc0 : c ∅ = 0) {σ : ι ≃ Fin (Fintype.card ι)}
    (hpc : IsPermutationallyConvexCostOn c σ) (d : ι → ℝ) :
    IsPermutationallyConvexOn (CooperativeGame.ofCostSavings c hc0 d) σ := by
  have hneg : IsPermutationallyConvexOn (fun S ↦ -c S) σ :=
    isPermutationallyConvexOn_neg_iff.mpr hpc
  simpa [sub_eq_add_neg, add_comm] using isPermutationallyConvexOn_add_sum hneg d

/-- The savings game of any grounded permutationally convex cost function has a nonempty core. -/
theorem IsPermutationallyConvexCost.ofCostSavings_core_nonempty
    {c : Finset ι → ℝ} (hc0 : c ∅ = 0) (hpc : IsPermutationallyConvexCost c) (d : ι → ℝ) :
    (CooperativeGame.ofCostSavings c hc0 d).core.Nonempty := by
  obtain ⟨a, ha⟩ := hpc.costCore_nonempty hc0
  exact ⟨d - a, (mem_costCore_iff_sub_mem_ofCostSavings_core hc0 d a).mp ha⟩

/-- The savings game of any grounded permutationally convex cost function is balanced. -/
theorem IsPermutationallyConvexCost.ofCostSavings_isBalanced
    {c : Finset ι → ℝ} (hc0 : c ∅ = 0) (hpc : IsPermutationallyConvexCost c) (d : ι → ℝ) :
    (CooperativeGame.ofCostSavings c hc0 d).IsBalanced :=
  ((CooperativeGame.ofCostSavings c hc0 d).core_nonempty_iff_isBalanced).mp
    (hpc.ofCostSavings_core_nonempty hc0 d)

end SavingsPC

end GameTheory
