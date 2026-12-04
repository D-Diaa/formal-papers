module

public import PaperLib.Data.Nat.BinaryProduct
public import PaperLib.InformationTheory.Coding.PolarCode.Basic
public import PaperLib.InformationTheory.Coding.TannerGraph.Basic

import Mathlib.Tactic.FinCases

/-!
# Polar Code Factor Graphs, Consistent Assignments, and Stopping Trees

This module formalizes the bipartite Tanner factor graph $\mathcal{G}_{2^n}$ of Arıkan's polar
transform $G_{2^n} = F^{\otimes n}$, the algebraic equivalence between factor-graph consistency
and membership in `InformationTheory.polarCode`, the explicit construction and uniqueness of polar
stopping trees $ST_r^{2^n}$, and the minimum unfrozen stopping-set leaf-size theorem of Eslami
and Pishro-Nik (2013), proved under standard Lean axioms.

## Main declarations

* `InformationTheory.polarCheckHasSlanted` and `InformationTheory.polarTannerGraph`:
  The bipartite polar factor graph $\mathcal{G}_{2^n}$ on variable nodes
  $\mathrm{Fin}(n + 1) \times \mathrm{Fin}(2^n)$ and check nodes
  $\mathrm{Fin}\,n \times \mathrm{Fin}(2^n)$, as a canonical `CodingTheory.TannerGraph`.
* `InformationTheory.checkDegree_polarTannerGraph_eq_two_or_three`,
  `InformationTheory.card_edgeFinset_polarTannerGraph_ge`, and
  `InformationTheory.card_edgeFinset_polarTannerGraph_le`:
  Exact degree characterization ($\in \{2, 3\}$) and $O(2^n n)$ edge-count bounds.
* `InformationTheory.IsPolarFGConsistent`,
  `InformationTheory.isPolarFGConsistent_iff_mem_checkedBy`,
  `InformationTheory.last_eq_vecMul_polarTransformMatrix_of_isPolarFGConsistent`, and
  `InformationTheory.mem_polarCode_iff_exists_isPolarFGConsistent`:
  Factor-graph parity-check consistency and its equivalence with Arıkan's polar transform
  $G_{2^n}$ and binary polar codes `InformationTheory.polarCode`.
* `InformationTheory.InPolarStoppingTreeCol`, `InformationTheory.polarStoppingTree`,
  `InformationTheory.isStoppingSet_polarStoppingTree`,
  `InformationTheory.eq_polarStoppingTree_of_polarFGRootSet_eq_singleton`, and
  `InformationTheory.card_polarFGLeafSet_polarStoppingTree`:
  Existence, uniqueness, and exact leaf-set size $2^{\mathrm{popcount}(r)} =
  \mathrm{wt}(g_r)$ of the stopping tree $ST_r^{2^n}$ rooted at $(0, r)$.
* `InformationTheory.IsUnfrozenPolarStoppingSet` and
  `InformationTheory.min_card_polarFGLeafSet_eq`:
  Eslami–Pishro-Nik minimum leaf-set theorem
  $\min_{\psi \in \Psi^{\mathcal{I}}} |\mathrm{Leaf\text{-}Set}(\psi)| =
  \min_{i \in \mathcal{I}} 2^{\mathrm{popcount}(i)}$.
-/

public section

open Finset Matrix
open scoped BigOperators

namespace InformationTheory

/-! ### 1. Bitwise addition helpers and Polar Tanner Graph $\mathcal{G}_{2^n}$ -/

private lemma add_two_pow_eq_symm_insert {n : ℕ} (x : Fin (2 ^ n)) {m : ℕ} (hmn : m < n)
    (hfalse : x.1.testBit m = false) :
    x.1 + 2 ^ m =
      ((Nat.finTwoPowEquivFinset n).symm
        (insert ⟨m, hmn⟩ (Nat.finTwoPowEquivFinset n x))).1 := by
  have hm_not : (⟨m, hmn⟩ : Fin n) ∉ Nat.finTwoPowEquivFinset n x := by
    rw [Nat.mem_finTwoPowEquivFinset_iff, hfalse]
    exact Bool.false_ne_true
  rw [Nat.val_finTwoPowEquivFinset_symm, Finset.sum_insert hm_not, add_comm]
  congr 1
  rw [← Nat.val_finTwoPowEquivFinset_symm, (Nat.finTwoPowEquivFinset n).symm_apply_apply]

private lemma add_two_pow_lt_two_pow {n : ℕ} (x : Fin (2 ^ n)) {m : ℕ} (hmn : m < n)
    (hfalse : x.1.testBit m = false) :
    x.1 + 2 ^ m < 2 ^ n := by
  rw [add_two_pow_eq_symm_insert x hmn hfalse]
  exact ((Nat.finTwoPowEquivFinset n).symm
    (insert ⟨m, hmn⟩ (Nat.finTwoPowEquivFinset n x))).2

private lemma testBit_add_two_pow_of_lt {n : ℕ} (x : Fin (2 ^ n)) {m : ℕ} (hmn : m < n)
    (hfalse : x.1.testBit m = false) {b : ℕ} (hbn : b < n) :
    (x.1 + 2 ^ m).testBit b = (if b = m then true else x.1.testBit b) := by
  rw [add_two_pow_eq_symm_insert x hmn hfalse,
    Nat.testBit_finTwoPowEquivFinset_symm
      (insert ⟨m, hmn⟩ (Nat.finTwoPowEquivFinset n x)) ⟨b, hbn⟩]
  by_cases hbm : b = m
  · subst hbm; simp
  · have hne : (⟨b, hbn⟩ : Fin n) ≠ ⟨m, hmn⟩ := fun h ↦ hbm (congrArg Fin.val h)
    simp [hne, hbm]

/-- Predicate asserting that check node `c = (k, i)` in $\mathcal{G}_{2^n}$ has a slanted edge to
variable node `(k, i + 2 ^ (n - 1 - k))`, which holds iff bit `n - 1 - k` of `i` is `false`. -/
def polarCheckHasSlanted (n : ℕ) (c : Fin n × Fin (2 ^ n)) : Prop :=
  c.2.1.testBit (n - 1 - c.1.1) = false

/-- Definitional expansion of `InformationTheory.polarCheckHasSlanted`. -/
theorem polarCheckHasSlanted_def (n : ℕ) (c : Fin n × Fin (2 ^ n)) :
    polarCheckHasSlanted n c = (c.2.1.testBit (n - 1 - c.1.1) = false) := by
  rfl

/-- Decidability of `InformationTheory.polarCheckHasSlanted`. -/
instance instDecidablePredPolarCheckHasSlanted (n : ℕ) :
    DecidablePred (polarCheckHasSlanted n) :=
  fun c ↦ inferInstanceAs (Decidable (c.2.1.testBit (n - 1 - c.1.1) = false))

/-- When `polarCheckHasSlanted n c` holds, the shifted row index `c.2.1 + 2 ^ (n - 1 - c.1.1)`
lies strictly below `2 ^ n`. -/
theorem polarCheckHasSlanted_add_lt_two_pow {n : ℕ} {c : Fin n × Fin (2 ^ n)}
    (hc : polarCheckHasSlanted n c) :
    c.2.1 + 2 ^ (n - 1 - c.1.1) < 2 ^ n :=
  add_two_pow_lt_two_pow c.2 (by omega) hc

private def slantedVar (n : ℕ) (c : Fin n × Fin (2 ^ n)) (hc : polarCheckHasSlanted n c) :
    Fin (n + 1) × Fin (2 ^ n) :=
  (c.1.castSucc, ⟨c.2.1 + 2 ^ (n - 1 - c.1.1), polarCheckHasSlanted_add_lt_two_pow hc⟩)

/-- The bipartite polar factor graph $\mathcal{G}_{2^n}$ of Arıkan's polar transform $G_{2^n}$,
with variable nodes `Fin (n + 1) × Fin (2 ^ n)` and check nodes `Fin n × Fin (2 ^ n)`,
represented as a canonical `CodingTheory.TannerGraph`. -/
def polarTannerGraph (n : ℕ) :
    CodingTheory.TannerGraph (Fin (n + 1) × Fin (2 ^ n)) (Fin n × Fin (2 ^ n)) where
  adj v c :=
    v = (c.1.castSucc, c.2) ∨
    v = (c.1.succ, c.2) ∨
    ∃ h : polarCheckHasSlanted n c, v = slantedVar n c h
  decAdj v c :=
    inferInstanceAs (Decidable
      (v = (c.1.castSucc, c.2) ∨ v = (c.1.succ, c.2) ∨
        ∃ h : polarCheckHasSlanted n c, v = slantedVar n c h))

/-- Definitional characterization of adjacency in `InformationTheory.polarTannerGraph`. -/
@[simp]
theorem polarTannerGraph_adj (n : ℕ) (v : Fin (n + 1) × Fin (2 ^ n))
    (c : Fin n × Fin (2 ^ n)) :
    (polarTannerGraph n).adj v c ↔
      v = (c.1.castSucc, c.2) ∨ v = (c.1.succ, c.2) ∨
      ∃ h : polarCheckHasSlanted n c,
        v = (c.1.castSucc, ⟨c.2.1 + 2 ^ (n - 1 - c.1.1),
          polarCheckHasSlanted_add_lt_two_pow h⟩) := by
  rfl

/-- Variable neighborhood of check node `c` in `InformationTheory.polarTannerGraph n`. -/
theorem vnNeighbors_polarTannerGraph_eq (n : ℕ) (c : Fin n × Fin (2 ^ n)) :
    (polarTannerGraph n).vnNeighbors c =
      if h : polarCheckHasSlanted n c then
        {(c.1.castSucc, c.2), (c.1.succ, c.2),
          (c.1.castSucc, ⟨c.2.1 + 2 ^ (n - 1 - c.1.1),
            polarCheckHasSlanted_add_lt_two_pow h⟩)}
      else
        {(c.1.castSucc, c.2), (c.1.succ, c.2)} := by
  ext v
  rw [CodingTheory.TannerGraph.mem_vnNeighbors, polarTannerGraph_adj]
  split_ifs with h
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | ⟨_, rfl⟩) <;> tauto
    · rintro (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨h, rfl⟩)
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | ⟨h', _⟩)
      · left; rfl
      · right; rfl
      · exact (h h').elim
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)

/-- Every check node in $\mathcal{G}_{2^n}$ has degree either $2$ or $3$. -/
theorem checkDegree_polarTannerGraph_eq_two_or_three (n : ℕ) (c : Fin n × Fin (2 ^ n)) :
    (polarTannerGraph n).checkDegree c = 2 ∨ (polarTannerGraph n).checkDegree c = 3 := by
  rw [CodingTheory.TannerGraph.checkDegree_def, vnNeighbors_polarTannerGraph_eq]
  have hne12 : ((c.1.castSucc, c.2) : Fin (n + 1) × Fin (2 ^ n)) ≠ (c.1.succ, c.2) := by
    intro h
    have hv := congrArg (fun p : Fin (n + 1) × Fin (2 ^ n) ↦ p.1.1) h
    dsimp at hv
    omega
  split_ifs with h
  · right
    have hpos : 0 < 2 ^ (n - 1 - c.1.1) := Nat.two_pow_pos _
    have hne13 : ((c.1.castSucc, c.2) : Fin (n + 1) × Fin (2 ^ n)) ≠
        (c.1.castSucc, ⟨c.2.1 + 2 ^ (n - 1 - c.1.1),
          polarCheckHasSlanted_add_lt_two_pow h⟩) := by
      intro hEq
      have hv := congrArg (fun p : Fin (n + 1) × Fin (2 ^ n) ↦ p.2.1) hEq
      dsimp at hv
      omega
    have hne23 : ((c.1.succ, c.2) : Fin (n + 1) × Fin (2 ^ n)) ≠
        (c.1.castSucc, ⟨c.2.1 + 2 ^ (n - 1 - c.1.1),
          polarCheckHasSlanted_add_lt_two_pow h⟩) := by
      intro hEq
      have hv := congrArg (fun p : Fin (n + 1) × Fin (2 ^ n) ↦ p.1.1) hEq
      dsimp at hv
      omega
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne23]
    · simp [hne12, hne13]
  · left
    exact Finset.card_pair hne12

/-- Every check node in $\mathcal{G}_{2^n}$ has degree at most $3$. -/
theorem checkDegree_polarTannerGraph_le_three (n : ℕ) (c : Fin n × Fin (2 ^ n)) :
    (polarTannerGraph n).checkDegree c ≤ 3 := by
  rcases checkDegree_polarTannerGraph_eq_two_or_three n c with h2 | h3 <;> omega

/-- Every check node in $\mathcal{G}_{2^n}$ has degree at least $2$. -/
theorem two_le_checkDegree_polarTannerGraph (n : ℕ) (c : Fin n × Fin (2 ^ n)) :
    2 ≤ (polarTannerGraph n).checkDegree c := by
  rcases checkDegree_polarTannerGraph_eq_two_or_three n c with h2 | h3 <;> omega

/-- Lower bound on the total number of edges in $\mathcal{G}_{2^n}$: $2 n \cdot 2^n \le |E|$. -/
theorem card_edgeFinset_polarTannerGraph_ge (n : ℕ) :
    2 * n * 2 ^ n ≤ (polarTannerGraph n).edgeFinset.card := by
  rw [← CodingTheory.TannerGraph.sum_checkDegree_eq_card_edgeFinset]
  calc
    2 * n * 2 ^ n = ∑ _c : Fin n × Fin (2 ^ n), 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, smul_eq_mul]
      ring
    _ ≤ ∑ c : Fin n × Fin (2 ^ n), (polarTannerGraph n).checkDegree c :=
      Finset.sum_le_sum fun c _ ↦ two_le_checkDegree_polarTannerGraph n c

/-- Upper bound on the total number of edges in $\mathcal{G}_{2^n}$: $|E| \le 3 n \cdot 2^n$. -/
theorem card_edgeFinset_polarTannerGraph_le (n : ℕ) :
    (polarTannerGraph n).edgeFinset.card ≤ 3 * n * 2 ^ n := by
  rw [← CodingTheory.TannerGraph.sum_checkDegree_eq_card_edgeFinset]
  calc
    ∑ c : Fin n × Fin (2 ^ n), (polarTannerGraph n).checkDegree c
      ≤ ∑ _c : Fin n × Fin (2 ^ n), 3 :=
        Finset.sum_le_sum fun c _ ↦ checkDegree_polarTannerGraph_le_three n c
    _ = 3 * n * 2 ^ n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, smul_eq_mul]
      ring

/-! ### 2. Factor-Graph Consistency and Equivalence with `InformationTheory.polarCode` -/

/-- Parity-check consistency of a variable-node assignment on $\mathcal{G}_{2^n}$ over an
additive commutative monoid `M`: at every check node `c = (k, i)`, `val (k + 1, i)` equals
`val (k, i) + val (k, i + 2 ^ (n - 1 - k))` when `c` has a slanted neighbor and `val (k, i)`
otherwise. -/
def IsPolarFGConsistent {M : Type*} [AddCommMonoid M] (n : ℕ)
    (val : Fin (n + 1) × Fin (2 ^ n) → M) : Prop :=
  ∀ c : Fin n × Fin (2 ^ n),
    val (c.1.succ, c.2) =
      if h : polarCheckHasSlanted n c then
        val (c.1.castSucc, c.2) +
          val (c.1.castSucc, ⟨c.2.1 + 2 ^ (n - 1 - c.1.1),
            polarCheckHasSlanted_add_lt_two_pow h⟩)
      else
        val (c.1.castSucc, c.2)

/-- Definitional expansion of `InformationTheory.IsPolarFGConsistent`. -/
theorem isPolarFGConsistent_def {M : Type*} [AddCommMonoid M] (n : ℕ)
    (val : Fin (n + 1) × Fin (2 ^ n) → M) :
    IsPolarFGConsistent n val ↔
      ∀ c : Fin n × Fin (2 ^ n),
        val (c.1.succ, c.2) =
          if h : polarCheckHasSlanted n c then
            val (c.1.castSucc, c.2) +
              val (c.1.castSucc, ⟨c.2.1 + 2 ^ (n - 1 - c.1.1),
                polarCheckHasSlanted_add_lt_two_pow h⟩)
          else
            val (c.1.castSucc, c.2) := by
  rfl

/-- Over any exponent-2 additive commutative group `M` ($\forall x, x + x = 0$), factor-graph
consistency on $\mathcal{G}_{2^n}$ is equivalent to every check-node neighborhood sum vanishing. -/
theorem isPolarFGConsistent_iff_sum_vnNeighbors_eq_zero {M : Type*} [AddCommGroup M]
    (hchar : ∀ x : M, x + x = 0) (n : ℕ) (val : Fin (n + 1) × Fin (2 ^ n) → M) :
    IsPolarFGConsistent n val ↔
      ∀ c : Fin n × Fin (2 ^ n),
        ∑ v ∈ (polarTannerGraph n).vnNeighbors c, val v = 0 := by
  have hcancel : ∀ a b : M, a + b = 0 ↔ b = a := fun a b ↦ by
    constructor
    · intro h
      calc b = 0 + b := (zero_add b).symm
        _ = (a + a) + b := by rw [hchar a]
        _ = a + (a + b) := add_assoc a a b
        _ = a := by rw [h, add_zero]
    · rintro rfl; exact hchar _
  rw [isPolarFGConsistent_def]
  refine forall_congr' fun c ↦ ?_
  rw [vnNeighbors_polarTannerGraph_eq]
  have hne12 : ((c.1.castSucc, c.2) : Fin (n + 1) × Fin (2 ^ n)) ≠ (c.1.succ, c.2) := by
    intro hEq
    have hv := congrArg (fun p : Fin (n + 1) × Fin (2 ^ n) ↦ p.1.1) hEq
    dsimp at hv
    omega
  split_ifs with h
  · have hpos : 0 < 2 ^ (n - 1 - c.1.1) := Nat.two_pow_pos _
    let vs : Fin (n + 1) × Fin (2 ^ n) :=
      (c.1.castSucc, ⟨c.2.1 + 2 ^ (n - 1 - c.1.1), polarCheckHasSlanted_add_lt_two_pow h⟩)
    have hne13 : ((c.1.castSucc, c.2) : Fin (n + 1) × Fin (2 ^ n)) ≠ vs := by
      intro hEq
      have hv := congrArg (fun p : Fin (n + 1) × Fin (2 ^ n) ↦ p.2.1) hEq
      dsimp [vs] at hv
      omega
    have hne23 : ((c.1.succ, c.2) : Fin (n + 1) × Fin (2 ^ n)) ≠ vs := by
      intro hEq
      have hv := congrArg (fun p : Fin (n + 1) × Fin (2 ^ n) ↦ p.1.1) hEq
      dsimp [vs] at hv
      omega
    change val (c.1.succ, c.2) = val (c.1.castSucc, c.2) + val vs ↔
      ∑ v ∈ ({(c.1.castSucc, c.2), (c.1.succ, c.2), vs} :
        Finset (Fin (n + 1) × Fin (2 ^ n))), val v = 0
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · have hsum : val (c.1.castSucc, c.2) + (val (c.1.succ, c.2) + val vs) =
          (val (c.1.castSucc, c.2) + val vs) + val (c.1.succ, c.2) := by abel
      rw [hsum, hcancel]
    · simp [hne23]
    · simp [hne12, hne13]
  · change val (c.1.succ, c.2) = val (c.1.castSucc, c.2) ↔
      ∑ v ∈ ({(c.1.castSucc, c.2), (c.1.succ, c.2)} : Finset (Fin (n + 1) × Fin (2 ^ n))),
        val v = 0
    rw [Finset.sum_pair hne12, hcancel, eq_comm]

/-- A binary variable-node assignment `val : Fin (n + 1) × Fin (2 ^ n) → ZMod 2` is factor-graph
consistent if and only if it lies in `(polarTannerGraph n).toBinaryMatrix.checkedBy`. -/
theorem isPolarFGConsistent_iff_mem_checkedBy (n : ℕ)
    (val : Fin (n + 1) × Fin (2 ^ n) → ZMod 2) :
    IsPolarFGConsistent n val ↔ val ∈ (polarTannerGraph n).toBinaryMatrix.checkedBy := by
  rw [CodingTheory.TannerGraph.mem_checkedBy_toBinaryMatrix_iff,
    isPolarFGConsistent_iff_sum_vnNeighbors_eq_zero CharTwo.add_self_eq_zero]

/-! ### 3. Stopping Trees $ST_r^{2^n}$, Uniqueness, and Transform Correspondence -/

/-- Column-by-column membership predicate for the stopping tree $ST_r^{2^n}$ rooted at `(0, r)`:
row `i` lies in column `k` iff on upper bits `b ∈ [n - k, n)`, `i` is a bitwise submask of `r`,
and on lower bits `b ∈ [0, n - k)`, `i` agrees with `r`. -/
def InPolarStoppingTreeCol (n : ℕ) (r : Fin (2 ^ n)) (k : Fin (n + 1))
    (i : Fin (2 ^ n)) : Prop :=
  (∀ b < n, n - k.1 ≤ b → (i.1.testBit b = true → r.1.testBit b = true)) ∧
  (∀ b < n - k.1, i.1.testBit b = r.1.testBit b)

/-- Definitional expansion of `InformationTheory.InPolarStoppingTreeCol`. -/
theorem inPolarStoppingTreeCol_def (n : ℕ) (r : Fin (2 ^ n)) (k : Fin (n + 1))
    (i : Fin (2 ^ n)) :
    InPolarStoppingTreeCol n r k i ↔
      (∀ b < n, n - k.1 ≤ b → (i.1.testBit b = true → r.1.testBit b = true)) ∧
      (∀ b < n - k.1, i.1.testBit b = r.1.testBit b) := by
  rfl

/-- Decidability of `InformationTheory.InPolarStoppingTreeCol`. -/
instance instDecidableInPolarStoppingTreeCol (n : ℕ) (r : Fin (2 ^ n)) (k : Fin (n + 1))
    (i : Fin (2 ^ n)) : Decidable (InPolarStoppingTreeCol n r k i) :=
  decidable_of_iff
    ((∀ b ∈ Finset.range n, n - k.1 ≤ b → (i.1.testBit b = true → r.1.testBit b = true)) ∧
     (∀ b ∈ Finset.range (n - k.1), i.1.testBit b = r.1.testBit b))
    ⟨fun ⟨h1, h2⟩ ↦ by
      rw [inPolarStoppingTreeCol_def]
      exact ⟨fun b hb ↦ h1 b (Finset.mem_range.mpr hb),
        fun b hb ↦ h2 b (Finset.mem_range.mpr hb)⟩,
     fun h ↦ by
      rw [inPolarStoppingTreeCol_def] at h
      exact ⟨fun b hb ↦ h.1 b (Finset.mem_range.mp hb),
        fun b hb ↦ h.2 b (Finset.mem_range.mp hb)⟩⟩

private lemma inPolarStoppingTreeCol_zero_iff (n : ℕ) (r i : Fin (2 ^ n)) :
    InPolarStoppingTreeCol n r 0 i ↔ i = r := by
  rw [inPolarStoppingTreeCol_def]
  constructor
  · rintro ⟨_, hlow⟩
    ext
    refine Nat.eq_of_testBit_eq fun b ↦ ?_
    by_cases hbn : b < n
    · exact hlow b (by simp [hbn])
    · have hi : i.1.testBit b = false :=
        Nat.testBit_lt_two_pow (i.2.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      have hr : r.1.testBit b = false :=
        Nat.testBit_lt_two_pow (r.2.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [hi, hr]
  · rintro rfl
    exact ⟨fun _ _ _ h ↦ h, fun _ _ ↦ rfl⟩

private lemma inPolarStoppingTreeCol_last_iff (n : ℕ) (r i : Fin (2 ^ n)) :
    InPolarStoppingTreeCol n r (Fin.last n) i ↔ polarTransformMatrix n r i = 1 := by
  rw [inPolarStoppingTreeCol_def, polarTransformMatrix_eq_one_iff_testBit]
  constructor
  · rintro ⟨hhigh, _⟩ b hb
    by_cases hbn : b < n
    · exact hhigh b hbn (by simp) hb
    · have hi : i.1.testBit b = false :=
        Nat.testBit_lt_two_pow (i.2.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [hi] at hb
      exact absurd hb Bool.false_ne_true
  · intro hsub
    exact ⟨fun b _ _ hb ↦ hsub b hb, fun b hb ↦ by simp at hb⟩

private lemma inPolarStoppingTreeCol_succ_of_not_slanted {n : ℕ} (r : Fin (2 ^ n))
    {c : Fin n × Fin (2 ^ n)} (hno : ¬ polarCheckHasSlanted n c) :
    InPolarStoppingTreeCol n r c.1.succ c.2 ↔
      InPolarStoppingTreeCol n r c.1.castSucc c.2 := by
  rw [inPolarStoppingTreeCol_def, inPolarStoppingTreeCol_def]
  have htrue : c.2.1.testBit (n - 1 - c.1.1) = true := by
    cases h : c.2.1.testBit (n - 1 - c.1.1)
    · rw [polarCheckHasSlanted_def] at hno; exact False.elim (hno h)
    · rfl
  let m := n - 1 - c.1.1
  constructor
  · rintro ⟨hhigh, hlow⟩
    refine ⟨fun b hbn hb ↦
      hhigh b hbn (by simp only [Fin.val_succ, Fin.val_castSucc] at hb ⊢; omega),
      fun b hb ↦ ?_⟩
    by_cases hbm : b = m
    · subst hbm
      rw [htrue]
      exact (hhigh m (by omega) (by simp only [Fin.val_succ]; omega) htrue).symm
    · exact hlow b (by simp only [Fin.val_succ, Fin.val_castSucc] at hb ⊢; omega)
  · rintro ⟨hhigh, hlow⟩
    refine ⟨fun b hbn hb ↦ ?_,
      fun b hb ↦ hlow b (by simp only [Fin.val_succ, Fin.val_castSucc] at hb ⊢; omega)⟩
    by_cases hbm : b = m
    · subst hbm
      rw [← hlow m (by simp only [Fin.val_castSucc]; omega)]
      exact fun h ↦ h
    · exact hhigh b hbn (by simp only [Fin.val_succ, Fin.val_castSucc] at hb ⊢; omega)

private lemma inPolarStoppingTreeCol_succ_of_slanted {n : ℕ} (r : Fin (2 ^ n))
    {c : Fin n × Fin (2 ^ n)} (hsl : polarCheckHasSlanted n c) :
    (InPolarStoppingTreeCol n r c.1.succ c.2 ↔
      InPolarStoppingTreeCol n r c.1.castSucc c.2 ∨
      InPolarStoppingTreeCol n r c.1.castSucc
        ⟨c.2.1 + 2 ^ (n - 1 - c.1.1), polarCheckHasSlanted_add_lt_two_pow hsl⟩) ∧
    ¬ (InPolarStoppingTreeCol n r c.1.castSucc c.2 ∧
      InPolarStoppingTreeCol n r c.1.castSucc
        ⟨c.2.1 + 2 ^ (n - 1 - c.1.1), polarCheckHasSlanted_add_lt_two_pow hsl⟩) := by
  let m := n - 1 - c.1.1
  have hmn : m < n := by omega
  have hm_lt : m < n - c.1.castSucc.1 := by simp only [Fin.val_castSucc]; omega
  rw [polarCheckHasSlanted_def] at hsl
  have hdisj : ¬ (InPolarStoppingTreeCol n r c.1.castSucc c.2 ∧
      InPolarStoppingTreeCol n r c.1.castSucc
        ⟨c.2.1 + 2 ^ m, polarCheckHasSlanted_add_lt_two_pow hsl⟩) := by
    rw [inPolarStoppingTreeCol_def, inPolarStoppingTreeCol_def]
    rintro ⟨⟨_, hl1⟩, ⟨_, hl2⟩⟩
    have h1 := hl1 m hm_lt
    have h2 := hl2 m hm_lt
    dsimp only at h2
    rw [testBit_add_two_pow_of_lt c.2 hmn hsl hmn] at h2
    simp only [↓reduceIte] at h2
    rw [hsl] at h1
    exact Bool.false_ne_true (h1.trans h2.symm)
  refine ⟨?_, hdisj⟩
  rw [inPolarStoppingTreeCol_def, inPolarStoppingTreeCol_def, inPolarStoppingTreeCol_def]
  constructor
  · rintro ⟨hhigh, hlow⟩
    cases hr : r.1.testBit m
    · left
      refine ⟨fun b hbn hb ↦
        hhigh b hbn (by simp only [Fin.val_succ, Fin.val_castSucc] at hb ⊢; omega),
        fun b hb ↦ ?_⟩
      by_cases hbm : b = m
      · subst hbm; rw [hsl, hr]
      · exact hlow b (by simp only [Fin.val_succ, Fin.val_castSucc] at hb ⊢; omega)
    · right
      refine ⟨fun b hbn hb ↦ ?_, fun b hb ↦ ?_⟩
      · dsimp only at hb ⊢
        rw [testBit_add_two_pow_of_lt c.2 hmn hsl hbn]
        have hbm : b ≠ m := by simp only [Fin.val_castSucc] at hb; omega
        simp only [hbm, ↓reduceIte]
        exact hhigh b hbn (by simp only [Fin.val_succ, Fin.val_castSucc] at hb ⊢; omega)
      · dsimp only
        have hblt : b < n := by simp only [Fin.val_castSucc] at hb; omega
        rw [testBit_add_two_pow_of_lt c.2 hmn hsl hblt]
        by_cases hbm : b = m
        · subst hbm; simp [hr]
        · simp only [hbm, ↓reduceIte]
          exact hlow b (by simp only [Fin.val_succ, Fin.val_castSucc] at hb ⊢; omega)
  · rintro (⟨hhigh, hlow⟩ | ⟨hhigh, hlow⟩)
    · refine ⟨fun b hbn hb ↦ ?_,
        fun b hb ↦ hlow b (by simp only [Fin.val_succ, Fin.val_castSucc] at hb ⊢; omega)⟩
      by_cases hbm : b = m
      · subst hbm; intro hcb; exfalso; rw [hsl] at hcb; exact Bool.false_ne_true hcb
      · exact hhigh b hbn (by simp only [Fin.val_succ, Fin.val_castSucc] at hb ⊢; omega)
    · refine ⟨fun b hbn hb ↦ ?_, fun b hb ↦ ?_⟩
      · by_cases hbm : b = m
        · subst hbm; intro hcb; exfalso; rw [hsl] at hcb; exact Bool.false_ne_true hcb
        · intro hcb
          have hsub :=
            hhigh b hbn (by simp only [Fin.val_succ, Fin.val_castSucc] at hb ⊢; omega)
          dsimp only at hsub
          rw [testBit_add_two_pow_of_lt c.2 hmn hsl hbn] at hsub
          simp only [hbm, ↓reduceIte] at hsub
          exact hsub hcb
      · have hbm : b ≠ m := by simp only [Fin.val_succ] at hb; omega
        have hl := hlow b (by simp only [Fin.val_succ, Fin.val_castSucc] at hb ⊢; omega)
        dsimp only at hl
        have hblt : b < n := by simp only [Fin.val_succ] at hb; omega
        rw [testBit_add_two_pow_of_lt c.2 hmn hsl hblt] at hl
        simp only [hbm, ↓reduceIte] at hl
        exact hl

/-- Every factor-graph consistent assignment `val` on $\mathcal{G}_{2^n}$ satisfies at every node
`(k, i)` the exact expansion `val (k, i) = ∑ r with InPolarStoppingTreeCol n r k i, val (0, r)`. -/
theorem isPolarFGConsistent_eq_sum_inPolarStoppingTree {M : Type*} [AddCommMonoid M] (n : ℕ)
    {val : Fin (n + 1) × Fin (2 ^ n) → M} (hcons : IsPolarFGConsistent n val) :
    ∀ (k : Fin (n + 1)) (i : Fin (2 ^ n)),
      val (k, i) =
        ∑ r ∈ Finset.univ.filter (fun r ↦ InPolarStoppingTreeCol n r k i), val (0, r) := by
  intro ⟨kval, hklt⟩
  induction kval with
  | zero =>
    intro i
    have hfilt :
        Finset.univ.filter (fun r : Fin (2 ^ n) ↦
          InPolarStoppingTreeCol n r ⟨0, hklt⟩ i) = {i} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact (inPolarStoppingTreeCol_zero_iff n r i).trans eq_comm
    change val (0, i) = _
    rw [hfilt, Finset.sum_singleton]
  | succ m ih =>
    intro i
    let km : Fin n := ⟨m, Nat.lt_of_succ_lt_succ hklt⟩
    have hsucc_eq : (⟨m + 1, hklt⟩ : Fin (n + 1)) = km.succ := rfl
    rw [hsucc_eq]
    rw [isPolarFGConsistent_def] at hcons
    have hc := hcons (km, i)
    dsimp only at hc
    rw [hc]
    split_ifs with hsl
    · have ih1 := ih (Nat.lt_succ_of_lt km.2) i
      have ih2 := ih (Nat.lt_succ_of_lt km.2)
        ⟨i.1 + 2 ^ (n - 1 - km.1), polarCheckHasSlanted_add_lt_two_pow hsl⟩
      have hcast : (⟨m, Nat.lt_succ_of_lt km.2⟩ : Fin (n + 1)) = km.castSucc := rfl
      rw [hcast] at ih1 ih2
      rw [ih1, ih2]
      have hpart := fun r ↦ inPolarStoppingTreeCol_succ_of_slanted (c := (km, i)) r hsl
      have hunion :
          Finset.univ.filter (fun r ↦ InPolarStoppingTreeCol n r km.succ i) =
            Finset.univ.filter (fun r ↦ InPolarStoppingTreeCol n r km.castSucc i) ∪
            Finset.univ.filter (fun r ↦
              InPolarStoppingTreeCol n r km.castSucc
                ⟨i.1 + 2 ^ (n - 1 - km.1), polarCheckHasSlanted_add_lt_two_pow hsl⟩) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact (hpart r).1
      have hdisj :
          Disjoint
            (Finset.univ.filter (fun r ↦ InPolarStoppingTreeCol n r km.castSucc i))
            (Finset.univ.filter (fun r ↦
              InPolarStoppingTreeCol n r km.castSucc
                ⟨i.1 + 2 ^ (n - 1 - km.1), polarCheckHasSlanted_add_lt_two_pow hsl⟩)) := by
        rw [Finset.disjoint_left]
        intro r h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact (hpart r).2 ⟨h1, h2⟩
      rw [hunion, Finset.sum_union hdisj]
    · have ih1 := ih (Nat.lt_succ_of_lt km.2) i
      have hcast : (⟨m, Nat.lt_succ_of_lt km.2⟩ : Fin (n + 1)) = km.castSucc := rfl
      rw [hcast] at ih1
      rw [ih1]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (inPolarStoppingTreeCol_succ_of_not_slanted r hsl).symm

/-- For any factor-graph consistent binary assignment `val` on $\mathcal{G}_{2^n}$, the rightmost
column vector equals `(fun i ↦ val (0, i)) ᵥ* polarTransformMatrix n`. -/
theorem last_eq_vecMul_polarTransformMatrix_of_isPolarFGConsistent (n : ℕ)
    {val : Fin (n + 1) × Fin (2 ^ n) → ZMod 2} (hcons : IsPolarFGConsistent n val) :
    (fun j ↦ val (Fin.last n, j)) = (fun i ↦ val (0, i)) ᵥ* polarTransformMatrix n := by
  ext j
  rw [isPolarFGConsistent_eq_sum_inPolarStoppingTree n hcons (Fin.last n) j,
    vecMul, dotProduct]
  have hfilt :
      Finset.univ.filter (fun r ↦ InPolarStoppingTreeCol n r (Fin.last n) j) =
        Finset.univ.filter (fun r ↦ polarTransformMatrix n r j = 1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact inPolarStoppingTreeCol_last_iff n r j
  rw [hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hrj : polarTransformMatrix n r j = 1
  · simp [hrj]
  · have hrj0 : polarTransformMatrix n r j = 0 := by
      rw [polarTransformMatrix_eq_zero_iff]
      rwa [← polarTransformMatrix_eq_one_iff]
    simp [hrj0]

/-- Constructing a canonical factor-graph consistent assignment on $\mathcal{G}_{2^n}$ from any
leftmost input vector `u : Fin (2 ^ n) → M`. -/
private def canonicalPolarFGVal {M : Type*} [AddCommMonoid M] (n : ℕ)
    (u : Fin (2 ^ n) → M) (v : Fin (n + 1) × Fin (2 ^ n)) : M :=
  ∑ r ∈ Finset.univ.filter (fun r ↦ InPolarStoppingTreeCol n r v.1 v.2), u r

private lemma isPolarFGConsistent_canonicalPolarFGVal {M : Type*} [AddCommMonoid M] (n : ℕ)
    (u : Fin (2 ^ n) → M) : IsPolarFGConsistent n (canonicalPolarFGVal n u) := by
  rw [isPolarFGConsistent_def]
  intro c
  dsimp [canonicalPolarFGVal]
  split_ifs with hsl
  · have hunion :
        Finset.univ.filter (fun r ↦ InPolarStoppingTreeCol n r c.1.succ c.2) =
          Finset.univ.filter (fun r ↦ InPolarStoppingTreeCol n r c.1.castSucc c.2) ∪
          Finset.univ.filter (fun r ↦
            InPolarStoppingTreeCol n r c.1.castSucc
              ⟨c.2.1 + 2 ^ (n - 1 - c.1.1), polarCheckHasSlanted_add_lt_two_pow hsl⟩) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact (inPolarStoppingTreeCol_succ_of_slanted r hsl).1
    have hdisj :
        Disjoint
          (Finset.univ.filter (fun r ↦ InPolarStoppingTreeCol n r c.1.castSucc c.2))
          (Finset.univ.filter (fun r ↦
            InPolarStoppingTreeCol n r c.1.castSucc
              ⟨c.2.1 + 2 ^ (n - 1 - c.1.1), polarCheckHasSlanted_add_lt_two_pow hsl⟩)) := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact (inPolarStoppingTreeCol_succ_of_slanted r hsl).2 ⟨h1, h2⟩
    rw [hunion, Finset.sum_union hdisj]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact inPolarStoppingTreeCol_succ_of_not_slanted r hsl

/-- Any factor-graph consistent binary assignment on $\mathcal{G}_{2^n}$ whose frozen coordinates
(`i ∉ I`) vanish at column `0` yields a codeword in `InformationTheory.polarCode n I` in column
`Fin.last n`, and conversely every codeword in `polarCode n I` arises this way. -/
theorem mem_polarCode_iff_exists_isPolarFGConsistent (n : ℕ) (I : Finset (Fin (2 ^ n)))
    (x : Fin (2 ^ n) → ZMod 2) :
    x ∈ polarCode n I ↔
      ∃ val : Fin (n + 1) × Fin (2 ^ n) → ZMod 2,
        IsPolarFGConsistent n val ∧ (∀ i ∉ I, val (0, i) = 0) ∧
          (fun j ↦ val (Fin.last n, j)) = x := by
  rw [mem_polarCode_iff_exists_vecMul]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨canonicalPolarFGVal n u, isPolarFGConsistent_canonicalPolarFGVal n u, ?_, ?_⟩
    · intro i hi
      have hfilt : Finset.univ.filter (fun r ↦ InPolarStoppingTreeCol n r 0 i) = {i} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact (inPolarStoppingTreeCol_zero_iff n r i).trans eq_comm
      dsimp [canonicalPolarFGVal]
      rw [hfilt, Finset.sum_singleton]
      exact hu i hi
    · have hvec := last_eq_vecMul_polarTransformMatrix_of_isPolarFGConsistent n
        (isPolarFGConsistent_canonicalPolarFGVal n u)
      rw [hvec]
      congr 1
      ext i
      have hfilt : Finset.univ.filter (fun r ↦ InPolarStoppingTreeCol n r 0 i) = {i} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact (inPolarStoppingTreeCol_zero_iff n r i).trans eq_comm
      dsimp [canonicalPolarFGVal]
      rw [hfilt, Finset.sum_singleton]
  · rintro ⟨val, hcons, hfrozen, rfl⟩
    exact ⟨fun i ↦ val (0, i), hfrozen,
      (last_eq_vecMul_polarTransformMatrix_of_isPolarFGConsistent n hcons).symm⟩

/-- Leaf set of a variable-node subset `ψ` in $\mathcal{G}_{2^n}$: row indices in the rightmost
column `Fin.last n`. -/
def polarFGLeafSet (n : ℕ) (ψ : Finset (Fin (n + 1) × Fin (2 ^ n))) :
    Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun i : Fin (2 ^ n) ↦ (Fin.last n, i) ∈ ψ

/-- Definitional expansion of `InformationTheory.polarFGLeafSet`. -/
theorem polarFGLeafSet_def (n : ℕ) (ψ : Finset (Fin (n + 1) × Fin (2 ^ n))) :
    polarFGLeafSet n ψ = Finset.univ.filter fun i : Fin (2 ^ n) ↦ (Fin.last n, i) ∈ ψ := by
  rfl

@[simp]
theorem mem_polarFGLeafSet (n : ℕ) (ψ : Finset (Fin (n + 1) × Fin (2 ^ n)))
    (i : Fin (2 ^ n)) :
    i ∈ polarFGLeafSet n ψ ↔ (Fin.last n, i) ∈ ψ := by
  simp [polarFGLeafSet]

/-- Root set of a variable-node subset `ψ` in $\mathcal{G}_{2^n}$: row indices in the leftmost
column `0`. -/
def polarFGRootSet (n : ℕ) (ψ : Finset (Fin (n + 1) × Fin (2 ^ n))) :
    Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun i : Fin (2 ^ n) ↦ ((0 : Fin (n + 1)), i) ∈ ψ

/-- Definitional expansion of `InformationTheory.polarFGRootSet`. -/
theorem polarFGRootSet_def (n : ℕ) (ψ : Finset (Fin (n + 1) × Fin (2 ^ n))) :
    polarFGRootSet n ψ = Finset.univ.filter fun i : Fin (2 ^ n) ↦ ((0 : Fin (n + 1)), i) ∈ ψ := by
  rfl

@[simp]
theorem mem_polarFGRootSet (n : ℕ) (ψ : Finset (Fin (n + 1) × Fin (2 ^ n)))
    (i : Fin (2 ^ n)) :
    i ∈ polarFGRootSet n ψ ↔ ((0 : Fin (n + 1)), i) ∈ ψ := by
  simp [polarFGRootSet]

/-- The unique stopping tree $ST_r^{2^n}$ in $\mathcal{G}_{2^n}$ rooted at `(0, r)`. -/
def polarStoppingTree (n : ℕ) (r : Fin (2 ^ n)) : Finset (Fin (n + 1) × Fin (2 ^ n)) :=
  Finset.univ.filter fun v ↦ InPolarStoppingTreeCol n r v.1 v.2

/-- Definitional expansion of `InformationTheory.polarStoppingTree`. -/
theorem polarStoppingTree_def (n : ℕ) (r : Fin (2 ^ n)) :
    polarStoppingTree n r = Finset.univ.filter fun v ↦ InPolarStoppingTreeCol n r v.1 v.2 := by
  rfl

@[simp]
theorem mem_polarStoppingTree (n : ℕ) (r : Fin (2 ^ n)) (v : Fin (n + 1) × Fin (2 ^ n)) :
    v ∈ polarStoppingTree n r ↔ InPolarStoppingTreeCol n r v.1 v.2 := by
  simp [polarStoppingTree]

/-- Every `polarStoppingTree n r` contains its root `(0, r)` and is therefore nonempty. -/
theorem polarStoppingTree_nonempty (n : ℕ) (r : Fin (2 ^ n)) :
    (polarStoppingTree n r).Nonempty :=
  ⟨(0, r),
    (mem_polarStoppingTree n r (0, r)).mpr ((inPolarStoppingTreeCol_zero_iff n r r).mpr rfl)⟩

@[simp]
theorem polarFGRootSet_polarStoppingTree (n : ℕ) (r : Fin (2 ^ n)) :
    polarFGRootSet n (polarStoppingTree n r) = {r} := by
  ext i
  simp [inPolarStoppingTreeCol_zero_iff]

/-- Row `i` lies in the leaf set of `polarStoppingTree n r` iff entry `(r, i)` of Arıkan's
polar transform $G_{2^n}$ is `1`. -/
theorem mem_polarFGLeafSet_polarStoppingTree_iff (n : ℕ) (r i : Fin (2 ^ n)) :
    i ∈ polarFGLeafSet n (polarStoppingTree n r) ↔ polarTransformMatrix n r i = 1 := by
  rw [mem_polarFGLeafSet, mem_polarStoppingTree, inPolarStoppingTreeCol_last_iff]

/-- Every `polarStoppingTree n r` is a stopping set of `polarTannerGraph n`. -/
theorem isStoppingSet_polarStoppingTree (n : ℕ) (r : Fin (2 ^ n)) :
    (polarTannerGraph n).IsStoppingSet (polarStoppingTree n r) := by
  rw [CodingTheory.TannerGraph.isStoppingSet_def]
  intro c hcard
  rw [vnNeighbors_polarTannerGraph_eq] at hcard
  split_ifs at hcard with h
  · have hsucc_iff := (inPolarStoppingTreeCol_succ_of_slanted r h).1
    let vs : Fin (n + 1) × Fin (2 ^ n) :=
      (c.1.castSucc, ⟨c.2.1 + 2 ^ (n - 1 - c.1.1), polarCheckHasSlanted_add_lt_two_pow h⟩)
    have hdisj_lr : ¬ ((c.1.castSucc, c.2) ∈ polarStoppingTree n r ∧
        vs ∈ polarStoppingTree n r) := by
      rintro ⟨h1, h2⟩
      rw [mem_polarStoppingTree] at h1 h2
      exact (inPolarStoppingTreeCol_succ_of_slanted r h).2 ⟨h1, h2⟩
    by_cases hl : (c.1.castSucc, c.2) ∈ polarStoppingTree n r <;>
      by_cases hs : vs ∈ polarStoppingTree n r
    · exact hdisj_lr ⟨hl, hs⟩
    · have hr : (c.1.succ, c.2) ∈ polarStoppingTree n r := by
        rw [mem_polarStoppingTree] at hl ⊢
        exact hsucc_iff.mpr (Or.inl hl)
      have hge :
          2 ≤ ({(c.1.castSucc, c.2), (c.1.succ, c.2), vs} ∩ polarStoppingTree n r).card := by
        refine Finset.one_lt_card.mpr ⟨(c.1.castSucc, c.2), ?_, (c.1.succ, c.2), ?_, ?_⟩
        · simp [hl]
        · simp [hr]
        · intro hEq
          have hv := congrArg (fun p : Fin (n + 1) × Fin (2 ^ n) ↦ p.1.1) hEq
          dsimp at hv; omega
      change ({(c.1.castSucc, c.2), (c.1.succ, c.2), vs} ∩ polarStoppingTree n r).card = 1
        at hcard
      omega
    · have hr : (c.1.succ, c.2) ∈ polarStoppingTree n r := by
        rw [mem_polarStoppingTree] at hs ⊢
        exact hsucc_iff.mpr (Or.inr hs)
      have hge :
          2 ≤ ({(c.1.castSucc, c.2), (c.1.succ, c.2), vs} ∩ polarStoppingTree n r).card := by
        refine Finset.one_lt_card.mpr ⟨vs, ?_, (c.1.succ, c.2), ?_, ?_⟩
        · simp [hs]
        · simp [hr]
        · intro hEq
          have hv := congrArg (fun p : Fin (n + 1) × Fin (2 ^ n) ↦ p.1.1) hEq
          dsimp [vs] at hv; omega
      change ({(c.1.castSucc, c.2), (c.1.succ, c.2), vs} ∩ polarStoppingTree n r).card = 1
        at hcard
      omega
    · have hr : (c.1.succ, c.2) ∉ polarStoppingTree n r := by
        rw [mem_polarStoppingTree] at hl hs ⊢
        rw [hsucc_iff]
        rintro (h1 | h2) <;> [exact hl h1; exact hs h2]
      have hempty :
          ({(c.1.castSucc, c.2), (c.1.succ, c.2), vs} ∩ polarStoppingTree n r) = ∅ := by
        ext v
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl | rfl) hv <;> [exact hl hv; exact hr hv; exact hs hv]
      change ({(c.1.castSucc, c.2), (c.1.succ, c.2), vs} ∩ polarStoppingTree n r).card = 1
        at hcard
      rw [hempty, Finset.card_empty] at hcard
      omega
  · have hiff := inPolarStoppingTreeCol_succ_of_not_slanted r h
    by_cases hl : (c.1.castSucc, c.2) ∈ polarStoppingTree n r
    · have hr : (c.1.succ, c.2) ∈ polarStoppingTree n r := by
        rw [mem_polarStoppingTree] at hl ⊢; exact hiff.mpr hl
      have hge :
          2 ≤ ({(c.1.castSucc, c.2), (c.1.succ, c.2)} ∩ polarStoppingTree n r).card := by
        refine Finset.one_lt_card.mpr ⟨(c.1.castSucc, c.2), ?_, (c.1.succ, c.2), ?_, ?_⟩
        · simp [hl]
        · simp [hr]
        · intro hEq
          have hv := congrArg (fun p : Fin (n + 1) × Fin (2 ^ n) ↦ p.1.1) hEq
          dsimp at hv; omega
      omega
    · have hr : (c.1.succ, c.2) ∉ polarStoppingTree n r := by
        rw [mem_polarStoppingTree] at hl ⊢; exact fun h' ↦ hl (hiff.mp h')
      have hempty :
          ({(c.1.castSucc, c.2), (c.1.succ, c.2)} ∩ polarStoppingTree n r) = ∅ := by
        ext v
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) hv <;> [exact hl hv; exact hr hv]
      rw [hempty, Finset.card_empty] at hcard
      omega

/-- **Uniqueness of the polar stopping tree**: any stopping set `ψ` in $\mathcal{G}_{2^n}$ whose
leftmost-column root set `polarFGRootSet n ψ` equals `{r}` is literally equal to
`polarStoppingTree n r`. -/
theorem eq_polarStoppingTree_of_polarFGRootSet_eq_singleton {n : ℕ}
    {ψ : Finset (Fin (n + 1) × Fin (2 ^ n))} (hψ : (polarTannerGraph n).IsStoppingSet ψ)
    {r : Fin (2 ^ n)} (hroot : polarFGRootSet n ψ = {r}) :
    ψ = polarStoppingTree n r := by
  have hcol : ∀ (m : ℕ) (hm : m < n + 1) (i : Fin (2 ^ n)),
      ((⟨m, hm⟩ : Fin (n + 1)), i) ∈ ψ ↔
        ((⟨m, hm⟩ : Fin (n + 1)), i) ∈ polarStoppingTree n r := by
    intro m
    induction m with
    | zero =>
      intro hm i
      have hL : ((0 : Fin (n + 1)), i) ∈ ψ ↔ i = r := by
        rw [← mem_polarFGRootSet, hroot, Finset.mem_singleton]
      have hR : ((0 : Fin (n + 1)), i) ∈ polarStoppingTree n r ↔ i = r := by
        rw [mem_polarStoppingTree]; exact inPolarStoppingTreeCol_zero_iff n r i
      exact hL.trans hR.symm
    | succ m ih =>
      intro hm i
      let km : Fin n := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
      have ih_cast : ∀ j : Fin (2 ^ n),
          (km.castSucc, j) ∈ ψ ↔ (km.castSucc, j) ∈ polarStoppingTree n r :=
        fun j ↦ ih (Nat.lt_succ_of_lt km.2) j
      have hsucc_eq : (⟨m + 1, hm⟩ : Fin (n + 1)) = km.succ := rfl
      rw [hsucc_eq]
      rw [CodingTheory.TannerGraph.isStoppingSet_def] at hψ
      have hcn := hψ (km, i)
      rw [vnNeighbors_polarTannerGraph_eq] at hcn
      by_cases hsl : polarCheckHasSlanted n (km, i)
      · simp only [hsl, ↓reduceDIte] at hcn
        have hdisj := (inPolarStoppingTreeCol_succ_of_slanted (c := (km, i)) r hsl).2
        have hiff := (inPolarStoppingTreeCol_succ_of_slanted (c := (km, i)) r hsl).1
        let vs : Fin (n + 1) × Fin (2 ^ n) :=
          (km.castSucc, ⟨i.1 + 2 ^ (n - 1 - km.1), polarCheckHasSlanted_add_lt_two_pow hsl⟩)
        have h_vs_not_both : ¬ ((km.castSucc, i) ∈ ψ ∧ vs ∈ ψ) := by
          rintro ⟨h1, h2⟩
          rw [ih_cast i, mem_polarStoppingTree] at h1
          have h2' := (ih_cast vs.2).mp h2
          rw [mem_polarStoppingTree] at h2'
          exact hdisj ⟨h1, h2'⟩
        change ({(km.castSucc, i), (km.succ, i), vs} ∩ ψ).card ≠ 1 at hcn
        by_cases h1 : (km.castSucc, i) ∈ ψ <;> by_cases h2 : vs ∈ ψ
        · exact (h_vs_not_both ⟨h1, h2⟩).elim
        · have hsucc_ψ : (km.succ, i) ∈ ψ := by
            by_contra hnot
            have hset :
                ({(km.castSucc, i), (km.succ, i), vs} ∩ ψ) = {(km.castSucc, i)} := by
              ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨(rfl | rfl | rfl), hv⟩
                · rfl
                · exact (hnot hv).elim
                · exact (h2 hv).elim
              · rintro rfl; exact ⟨Or.inl rfl, h1⟩
            rw [hset, Finset.card_singleton] at hcn
            exact hcn rfl
          rw [ih_cast i, mem_polarStoppingTree] at h1
          exact iff_of_true hsucc_ψ ((mem_polarStoppingTree n r _).mpr (hiff.mpr (Or.inl h1)))
        · have hsucc_ψ : (km.succ, i) ∈ ψ := by
            by_contra hnot
            have hset : ({(km.castSucc, i), (km.succ, i), vs} ∩ ψ) = {vs} := by
              ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨(rfl | rfl | rfl), hv⟩
                · exact (h1 hv).elim
                · exact (hnot hv).elim
                · rfl
              · rintro rfl; exact ⟨Or.inr (Or.inr rfl), h2⟩
            rw [hset, Finset.card_singleton] at hcn
            exact hcn rfl
          have h2' := (ih_cast vs.2).mp h2
          rw [mem_polarStoppingTree] at h2'
          exact iff_of_true hsucc_ψ
            ((mem_polarStoppingTree n r _).mpr (hiff.mpr (Or.inr h2')))
        · have hsucc_not_ψ : (km.succ, i) ∉ ψ := by
            intro hmem
            have hset : ({(km.castSucc, i), (km.succ, i), vs} ∩ ψ) = {(km.succ, i)} := by
              ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨(rfl | rfl | rfl), hv⟩
                · exact (h1 hv).elim
                · rfl
                · exact (h2 hv).elim
              · rintro rfl; exact ⟨Or.inr (Or.inl rfl), hmem⟩
            rw [hset, Finset.card_singleton] at hcn
            exact hcn rfl
          have hsucc_not_tree : (km.succ, i) ∉ polarStoppingTree n r := by
            rw [mem_polarStoppingTree, hiff]
            rintro (ha | hb)
            · exact h1 ((ih_cast i).mpr ((mem_polarStoppingTree n r _).mpr ha))
            · exact h2 ((ih_cast vs.2).mpr ((mem_polarStoppingTree n r _).mpr hb))
          exact iff_of_false hsucc_not_ψ hsucc_not_tree
      · simp only [hsl, ↓reduceDIte] at hcn
        have hiff := inPolarStoppingTreeCol_succ_of_not_slanted r hsl
        have hsucc_iff_ψ : (km.succ, i) ∈ ψ ↔ (km.castSucc, i) ∈ ψ := by
          constructor <;> intro hmem
          · by_contra hnot
            have hset : ({(km.castSucc, i), (km.succ, i)} ∩ ψ) = {(km.succ, i)} := by
              ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨(rfl | rfl), hv⟩
                · exact (hnot hv).elim
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, hmem⟩
            rw [hset, Finset.card_singleton] at hcn; exact hcn rfl
          · by_contra hnot
            have hset : ({(km.castSucc, i), (km.succ, i)} ∩ ψ) = {(km.castSucc, i)} := by
              ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨(rfl | rfl), hv⟩
                · rfl
                · exact (hnot hv).elim
              · rintro rfl; exact ⟨Or.inl rfl, hmem⟩
            rw [hset, Finset.card_singleton] at hcn; exact hcn rfl
        exact hsucc_iff_ψ.trans ((ih_cast i).trans
          ((mem_polarStoppingTree n r (km.castSucc, i)).trans
            (hiff.symm.trans (mem_polarStoppingTree n r (km.succ, i)).symm)))
  ext ⟨k, i⟩
  exact hcol k.1 k.2 i

/-- Exact leaf-set cardinality of the stopping tree $ST_r^{2^n}$:
$|\mathrm{Leaf\text{-}Set}(ST_r^{2^n})| = 2^{\mathrm{popcount}(r)}$. -/
theorem card_polarFGLeafSet_polarStoppingTree (n : ℕ) (r : Fin (2 ^ n)) :
    (polarFGLeafSet n (polarStoppingTree n r)).card = 2 ^ r.1.popcount := by
  rw [← hammingNorm_polarTransformRow n r, hammingNorm]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_polarFGLeafSet_polarStoppingTree_iff,
    polarTransformRow_apply]
  constructor
  · intro hi
    rw [hi]
    decide
  · intro hne
    by_contra h
    have h0 : polarTransformMatrix n r i = 0 := by
      rw [polarTransformMatrix_eq_zero_iff]
      rwa [← polarTransformMatrix_eq_one_iff]
    exact hne h0

/-- The leaf-set size of $ST_r^{2^n}$ equals the Hamming weight $\mathrm{wt}(g_r)$ of the $r$-th
row of Arıkan's polar transform $G_{2^n}$. -/
theorem card_polarFGLeafSet_polarStoppingTree_eq_hammingNorm (n : ℕ) (r : Fin (2 ^ n)) :
    (polarFGLeafSet n (polarStoppingTree n r)).card = hammingNorm (polarTransformRow n r) := by
  rw [card_polarFGLeafSet_polarStoppingTree, hammingNorm_polarTransformRow]

/-! ### 4. Eslami–Pishro-Nik Minimum Unfrozen Stopping-Set Leaf Size Theorem -/

/-- A subset `ψ` of variable nodes in $\mathcal{G}_{2^n}$ is an *unfrozen stopping set* with
respect to frozen coordinate set `F` iff `ψ` is nonempty, is a stopping set of
`polarTannerGraph n`, and contains no leftmost-column variable node `(0, i)` with `i ∈ F`. -/
def IsUnfrozenPolarStoppingSet (n : ℕ) (F : Finset (Fin (2 ^ n)))
    (ψ : Finset (Fin (n + 1) × Fin (2 ^ n))) : Prop :=
  ψ.Nonempty ∧ (polarTannerGraph n).IsStoppingSet ψ ∧
    ∀ i ∈ F, ((0 : Fin (n + 1)), i) ∉ ψ

/-- Definitional expansion of `InformationTheory.IsUnfrozenPolarStoppingSet`. -/
theorem isUnfrozenPolarStoppingSet_def (n : ℕ) (F : Finset (Fin (2 ^ n)))
    (ψ : Finset (Fin (n + 1) × Fin (2 ^ n))) :
    IsUnfrozenPolarStoppingSet n F ψ ↔
      ψ.Nonempty ∧ (polarTannerGraph n).IsStoppingSet ψ ∧
        ∀ i ∈ F, ((0 : Fin (n + 1)), i) ∉ ψ := by
  rfl

/-- Every stopping tree $ST_r^{2^n}$ whose root index `r` is unfrozen (`r ∉ F`) belongs to
`IsUnfrozenPolarStoppingSet n F`. -/
theorem isUnfrozenPolarStoppingSet_polarStoppingTree {n : ℕ} {F : Finset (Fin (2 ^ n))}
    {r : Fin (2 ^ n)} (hr : r ∉ F) :
    IsUnfrozenPolarStoppingSet n F (polarStoppingTree n r) := by
  refine ⟨polarStoppingTree_nonempty n r, isStoppingSet_polarStoppingTree n r, ?_⟩
  intro i hi hmem
  rw [← mem_polarFGRootSet, polarFGRootSet_polarStoppingTree, Finset.mem_singleton] at hmem
  exact hr (hmem ▸ hi)

private lemma polar_exists_other_neighbor {n : ℕ}
    {ψ : Finset (Fin (n + 1) × Fin (2 ^ n))} (hψ : (polarTannerGraph n).IsStoppingSet ψ)
    {c : Fin n × Fin (2 ^ n)} {v : Fin (n + 1) × Fin (2 ^ n)}
    (hvc : v ∈ (polarTannerGraph n).vnNeighbors c) (hvψ : v ∈ ψ) :
    ∃ v' ∈ (polarTannerGraph n).vnNeighbors c, v' ∈ ψ ∧ v' ≠ v := by
  have hmem : v ∈ (polarTannerGraph n).vnNeighbors c ∩ ψ := Finset.mem_inter.mpr ⟨hvc, hvψ⟩
  have hcard1 : ((polarTannerGraph n).vnNeighbors c ∩ ψ).card ≠ 1 := by
    rw [CodingTheory.TannerGraph.isStoppingSet_def] at hψ
    exact hψ c
  have hpos : 0 < ((polarTannerGraph n).vnNeighbors c ∩ ψ).card := Finset.card_pos.mpr ⟨v, hmem⟩
  have hgt : 1 < ((polarTannerGraph n).vnNeighbors c ∩ ψ).card := by omega
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hgt
  by_cases hav : a = v
  · subst hav
    rw [Finset.mem_inter] at hb
    exact ⟨b, hb.1, hb.2, hab.symm⟩
  · rw [Finset.mem_inter] at ha
    exact ⟨a, ha.1, ha.2, hav⟩

private lemma exists_root_row_ge_aux {n : ℕ}
    {ψ : Finset (Fin (n + 1) × Fin (2 ^ n))} (hψ : (polarTannerGraph n).IsStoppingSet ψ) :
    ∀ (m : ℕ) {k : Fin (n + 1)} {i : Fin (2 ^ n)}, k.1 = m → (k, i) ∈ ψ →
      ∃ i₀ : Fin (2 ^ n), ((0 : Fin (n + 1)), i₀) ∈ ψ ∧ i.1 ≤ i₀.1
  | 0, k, i, hcol, hv => by
    have hk0 : k = 0 := Fin.ext hcol
    rw [hk0] at hv
    exact ⟨i, hv, le_rfl⟩
  | m + 1, k, i, hcol, hv => by
    let kPrev : Fin n := ⟨m, by omega⟩
    have hk_succ : k = kPrev.succ := Fin.ext (by dsimp [kPrev]; omega)
    rw [hk_succ] at hv
    let c : Fin n × Fin (2 ^ n) := (kPrev, i)
    have hright : (c.1.succ, c.2) ∈ (polarTannerGraph n).vnNeighbors c := by
      rw [CodingTheory.TannerGraph.mem_vnNeighbors, polarTannerGraph_adj]
      exact Or.inr (Or.inl rfl)
    obtain ⟨v', hv'c, hv'ψ, hv'ne⟩ := polar_exists_other_neighbor hψ hright hv
    rw [CodingTheory.TannerGraph.mem_vnNeighbors, polarTannerGraph_adj] at hv'c
    rcases hv'c with rfl | hsame | ⟨_, rfl⟩
    · exact exists_root_row_ge_aux hψ m rfl hv'ψ
    · exact (hv'ne hsame).elim
    · obtain ⟨i₀, hi₀ψ, hi₀ge⟩ := exists_root_row_ge_aux hψ m rfl hv'ψ
      exact ⟨i₀, hi₀ψ, le_trans (Nat.le_add_right _ _) hi₀ge⟩

/-- Leftward row-monotonic propagation in $\mathcal{G}_{2^n}$: if `(k, i)` belongs to a
stopping set `ψ`, then the leftmost column contains some root `(0, i₀) ∈ ψ` with `i ≤ i₀`. -/
theorem exists_root_row_ge_of_isStoppingSet {n : ℕ}
    {ψ : Finset (Fin (n + 1) × Fin (2 ^ n))} (hψ : (polarTannerGraph n).IsStoppingSet ψ)
    {v : Fin (n + 1) × Fin (2 ^ n)} (hv : v ∈ ψ) :
    ∃ i₀ : Fin (2 ^ n), ((0 : Fin (n + 1)), i₀) ∈ ψ ∧ v.2.1 ≤ i₀.1 :=
  exists_root_row_ge_aux hψ v.1.1 rfl hv

private def halfPolarVN (n : ℕ) (b : Fin 2) (v : Fin (n + 1) × Fin (2 ^ n)) :
    Fin (n + 2) × Fin (2 ^ (n + 1)) :=
  (v.1.succ, twoProdFinEquiv n (b, v.2))

private def restrictPolarSS (n : ℕ) (b : Fin 2)
    (ψ : Finset (Fin (n + 2) × Fin (2 ^ (n + 1)))) : Finset (Fin (n + 1) × Fin (2 ^ n)) :=
  Finset.univ.filter fun v ↦ halfPolarVN n b v ∈ ψ

private lemma mem_restrictPolarSS (n : ℕ) (b : Fin 2)
    (ψ : Finset (Fin (n + 2) × Fin (2 ^ (n + 1)))) (v : Fin (n + 1) × Fin (2 ^ n)) :
    v ∈ restrictPolarSS n b ψ ↔ halfPolarVN n b v ∈ ψ := by
  simp [restrictPolarSS]

private lemma twoProdFinEquiv_add_two_pow {n : ℕ} (b : Fin 2) (r : Fin (2 ^ n))
    {m : ℕ} (hmn : m < n) (hfalse : r.1.testBit m = false) :
    (twoProdFinEquiv n (b, r)).1 + 2 ^ m =
      (twoProdFinEquiv n (b, ⟨r.1 + 2 ^ m, add_two_pow_lt_two_pow r hmn hfalse⟩)).1 := by
  simp only [twoProdFinEquiv_apply]
  omega

private lemma polarCheckHasSlanted_half (n : ℕ) (b : Fin 2) (c : Fin n × Fin (2 ^ n)) :
    polarCheckHasSlanted (n + 1) (c.1.succ, twoProdFinEquiv n (b, c.2)) ↔
      polarCheckHasSlanted n c := by
  rw [polarCheckHasSlanted_def, polarCheckHasSlanted_def]
  dsimp only [Fin.val_succ]
  have hm : n + 1 - 1 - (c.1.1 + 1) = n - 1 - c.1.1 := by omega
  rw [hm]
  have hmn : n - 1 - c.1.1 < n := by omega
  have hb01 : b.1 = 0 ∨ b.1 = 1 := by omega
  rcases hb01 with h0 | h1
  · simp [twoProdFinEquiv_apply, h0]
  · simp only [twoProdFinEquiv_apply, h1, mul_one]
    let c2Cast : Fin (2 ^ (n + 1)) :=
      ⟨c.2.1, lt_trans c.2.2 (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))⟩
    have hc2_false : c2Cast.1.testBit n = false := Nat.testBit_lt_two_pow c.2.2
    have h := testBit_add_two_pow_of_lt c2Cast (Nat.lt_succ_self n) hc2_false
      (lt_trans hmn (Nat.lt_succ_self n))
    have hne : n - 1 - c.1.1 ≠ n := ne_of_lt hmn
    dsimp [c2Cast] at h
    rw [add_comm (2 ^ n), h]
    simp [hne]

private lemma isStoppingSet_restrictPolarSS (n : ℕ) (b : Fin 2)
    {ψ : Finset (Fin (n + 2) × Fin (2 ^ (n + 1)))}
    (hψ : (polarTannerGraph (n + 1)).IsStoppingSet ψ) :
    (polarTannerGraph n).IsStoppingSet (restrictPolarSS n b ψ) := by
  rw [CodingTheory.TannerGraph.isStoppingSet_def]
  intro c hcard
  have hc_ne : ((polarTannerGraph n).vnNeighbors c ∩ restrictPolarSS n b ψ).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨v, hv⟩ := hc_ne
  rw [Finset.mem_inter, mem_restrictPolarSS] at hv
  let cHalf : Fin (n + 1) × Fin (2 ^ (n + 1)) := (c.1.succ, twoProdFinEquiv n (b, c.2))
  have hm : n - (c.1.1 + 1) = n - 1 - c.1.1 := by omega
  have hmn : n - 1 - c.1.1 < n := by omega
  have hmap_mem : ∀ u ∈ (polarTannerGraph n).vnNeighbors c,
      halfPolarVN n b u ∈ (polarTannerGraph (n + 1)).vnNeighbors cHalf := by
    intro u hu
    rw [CodingTheory.TannerGraph.mem_vnNeighbors, polarTannerGraph_adj] at hu ⊢
    rcases hu with rfl | rfl | ⟨hsl, rfl⟩
    · left; rfl
    · right; left; rfl
    · right; right
      have hslHalf : polarCheckHasSlanted (n + 1) cHalf :=
        (polarCheckHasSlanted_half n b c).mpr hsl
      refine ⟨hslHalf, ?_⟩
      ext
      · rfl
      · dsimp [halfPolarVN, cHalf]
        rw [hm]
        exact (twoProdFinEquiv_add_two_pow b c.2 hmn hsl).symm
  obtain ⟨w, hwc, hwψ, hwne⟩ := polar_exists_other_neighbor hψ (hmap_mem v hv.1) hv.2
  rw [CodingTheory.TannerGraph.mem_vnNeighbors, polarTannerGraph_adj] at hwc
  have hex : ∃ u ∈ (polarTannerGraph n).vnNeighbors c, halfPolarVN n b u = w := by
    rcases hwc with rfl | rfl | ⟨hslHalf, rfl⟩
    · refine ⟨(c.1.castSucc, c.2), ?_, rfl⟩
      rw [CodingTheory.TannerGraph.mem_vnNeighbors, polarTannerGraph_adj]; exact Or.inl rfl
    · refine ⟨(c.1.succ, c.2), ?_, rfl⟩
      rw [CodingTheory.TannerGraph.mem_vnNeighbors, polarTannerGraph_adj]; exact Or.inr (Or.inl rfl)
    · have hsl : polarCheckHasSlanted n c := (polarCheckHasSlanted_half n b c).mp hslHalf
      refine ⟨(c.1.castSucc, ⟨c.2.1 + 2 ^ (n - 1 - c.1.1),
          polarCheckHasSlanted_add_lt_two_pow hsl⟩), ?_, ?_⟩
      · rw [CodingTheory.TannerGraph.mem_vnNeighbors, polarTannerGraph_adj]
        exact Or.inr (Or.inr ⟨hsl, rfl⟩)
      · ext
        · rfl
        · dsimp [halfPolarVN, cHalf]
          rw [hm]
          exact (twoProdFinEquiv_add_two_pow b c.2 hmn hsl).symm
  obtain ⟨u, huc, huw⟩ := hex
  subst huw
  have hmem1 : v ∈ (polarTannerGraph n).vnNeighbors c ∩ restrictPolarSS n b ψ :=
    Finset.mem_inter.mpr ⟨hv.1, (mem_restrictPolarSS n b ψ v).mpr hv.2⟩
  have hmem2 : u ∈ (polarTannerGraph n).vnNeighbors c ∩ restrictPolarSS n b ψ :=
    Finset.mem_inter.mpr ⟨huc, (mem_restrictPolarSS n b ψ u).mpr hwψ⟩
  have hne : u ≠ v := fun h ↦ hwne (congrArg (halfPolarVN n b) h)
  have hge : 2 ≤ ((polarTannerGraph n).vnNeighbors c ∩ restrictPolarSS n b ψ).card :=
    Finset.one_lt_card.mpr ⟨u, hmem2, v, hmem1, hne⟩
  omega

private lemma card_polarFGLeafSet_succ_eq_add (n : ℕ)
    (ψ : Finset (Fin (n + 2) × Fin (2 ^ (n + 1)))) :
    (polarFGLeafSet (n + 1) ψ).card =
      (polarFGLeafSet n (restrictPolarSS n 0 ψ)).card +
      (polarFGLeafSet n (restrictPolarSS n 1 ψ)).card := by
  let S (b : Fin 2) : Finset (Fin (2 ^ (n + 1))) :=
    (polarFGLeafSet n (restrictPolarSS n b ψ)).map
      ⟨fun r ↦ twoProdFinEquiv n (b, r), fun r₁ r₂ h ↦
        congrArg Prod.snd ((twoProdFinEquiv n).injective h)⟩
  have hdisj : Disjoint (S 0) (S 1) := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    rw [Finset.mem_map] at hx0 hx1
    obtain ⟨r₀, _, hr₀⟩ := hx0
    obtain ⟨r₁, _, hr₁⟩ := hx1
    have h01 := (twoProdFinEquiv n).injective (hr₀.trans hr₁.symm)
    have : (0 : Fin 2) = 1 := congrArg Prod.fst h01
    revert this; decide
  have hunion : polarFGLeafSet (n + 1) ψ = S 0 ∪ S 1 := by
    ext x
    rw [Finset.mem_union, mem_polarFGLeafSet]
    constructor
    · intro hx
      obtain ⟨⟨⟨bv, hbv⟩, r⟩, rfl⟩ := (twoProdFinEquiv n).surjective x
      rcases (by omega : bv = 0 ∨ bv = 1) with rfl | rfl
      · exact Or.inl (Finset.mem_map.mpr ⟨r, (mem_polarFGLeafSet _ _ _).mpr
          ((mem_restrictPolarSS n 0 ψ _).mpr hx), rfl⟩)
      · exact Or.inr (Finset.mem_map.mpr ⟨r, (mem_polarFGLeafSet _ _ _).mpr
          ((mem_restrictPolarSS n 1 ψ _).mpr hx), rfl⟩)
    · rintro (hx0 | hx1)
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hx0
        exact (mem_restrictPolarSS n 0 ψ _).mp ((mem_polarFGLeafSet _ _ _).mp hr)
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hx1
        exact (mem_restrictPolarSS n 1 ψ _).mp ((mem_polarFGLeafSet _ _ _).mp hr)
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private lemma not_polarCheckHasSlanted_bot_col0 (n : ℕ) (r : Fin (2 ^ n)) :
    ¬ polarCheckHasSlanted (n + 1) (0, twoProdFinEquiv n (1, r)) := by
  rw [polarCheckHasSlanted_def]
  dsimp only [twoProdFinEquiv_apply, Fin.val_zero, Fin.val_one, mul_one]
  have hexp : n + 1 - 1 - 0 = n := by omega
  rw [hexp]
  let rCast : Fin (2 ^ (n + 1)) :=
    ⟨r.1, lt_trans r.2 (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))⟩
  have hfalse : rCast.1.testBit n = false := Nat.testBit_lt_two_pow r.2
  have h := testBit_add_two_pow_of_lt rCast (Nat.lt_succ_self n) hfalse (Nat.lt_succ_self n)
  dsimp [rCast] at h
  rw [twoProdFinEquiv_apply, Fin.val_one, mul_one, add_comm (2 ^ n), h]
  simp

private lemma bot_root_mem_of_mem_restrictBot (n : ℕ)
    {ψ : Finset (Fin (n + 2) × Fin (2 ^ (n + 1)))}
    (hψ : (polarTannerGraph (n + 1)).IsStoppingSet ψ) {r : Fin (2 ^ n)}
    (hr : ((0 : Fin (n + 1)), r) ∈ restrictPolarSS n 1 ψ) :
    ((0 : Fin (n + 2)), twoProdFinEquiv n (1, r)) ∈ ψ := by
  rw [mem_restrictPolarSS] at hr
  let c : Fin (n + 1) × Fin (2 ^ (n + 1)) := (0, twoProdFinEquiv n (1, r))
  have hright : (c.1.succ, c.2) ∈ (polarTannerGraph (n + 1)).vnNeighbors c := by
    rw [CodingTheory.TannerGraph.mem_vnNeighbors, polarTannerGraph_adj]
    exact Or.inr (Or.inl rfl)
  obtain ⟨v', hv'c, hv'ψ, hv'ne⟩ := polar_exists_other_neighbor hψ hright hr
  rw [CodingTheory.TannerGraph.mem_vnNeighbors, polarTannerGraph_adj] at hv'c
  rcases hv'c with rfl | hsame | ⟨hsl, _⟩
  · exact hv'ψ
  · exact (hv'ne hsame).elim
  · exact (not_polarCheckHasSlanted_bot_col0 n r hsl).elim

private lemma mem_restrictBot_of_bot_root_mem (n : ℕ)
    {ψ : Finset (Fin (n + 2) × Fin (2 ^ (n + 1)))}
    (hψ : (polarTannerGraph (n + 1)).IsStoppingSet ψ) {r : Fin (2 ^ n)}
    (hr : ((0 : Fin (n + 2)), twoProdFinEquiv n (1, r)) ∈ ψ) :
    ((0 : Fin (n + 1)), r) ∈ restrictPolarSS n 1 ψ := by
  rw [mem_restrictPolarSS]
  let c : Fin (n + 1) × Fin (2 ^ (n + 1)) := (0, twoProdFinEquiv n (1, r))
  have hleft : (c.1.castSucc, c.2) ∈ (polarTannerGraph (n + 1)).vnNeighbors c := by
    rw [CodingTheory.TannerGraph.mem_vnNeighbors, polarTannerGraph_adj]
    exact Or.inl rfl
  obtain ⟨v', hv'c, hv'ψ, hv'ne⟩ := polar_exists_other_neighbor hψ hleft hr
  rw [CodingTheory.TannerGraph.mem_vnNeighbors, polarTannerGraph_adj] at hv'c
  rcases hv'c with hsame | rfl | ⟨hsl, _⟩
  · exact (hv'ne hsame).elim
  · exact hv'ψ
  · exact (not_polarCheckHasSlanted_bot_col0 n r hsl).elim

private lemma top_or_bot_root_mem_of_mem_restrictTop (n : ℕ)
    {ψ : Finset (Fin (n + 2) × Fin (2 ^ (n + 1)))}
    (hψ : (polarTannerGraph (n + 1)).IsStoppingSet ψ) {r : Fin (2 ^ n)}
    (hr : ((0 : Fin (n + 1)), r) ∈ restrictPolarSS n 0 ψ) :
    ((0 : Fin (n + 2)), twoProdFinEquiv n (0, r)) ∈ ψ ∨
    ((0 : Fin (n + 2)), twoProdFinEquiv n (1, r)) ∈ ψ := by
  rw [mem_restrictPolarSS] at hr
  let c : Fin (n + 1) × Fin (2 ^ (n + 1)) := (0, twoProdFinEquiv n (0, r))
  have hright : (c.1.succ, c.2) ∈ (polarTannerGraph (n + 1)).vnNeighbors c := by
    rw [CodingTheory.TannerGraph.mem_vnNeighbors, polarTannerGraph_adj]
    exact Or.inr (Or.inl rfl)
  obtain ⟨v', hv'c, hv'ψ, hv'ne⟩ := polar_exists_other_neighbor hψ hright hr
  rw [CodingTheory.TannerGraph.mem_vnNeighbors, polarTannerGraph_adj] at hv'c
  rcases hv'c with rfl | hsame | ⟨hsl, rfl⟩
  · exact Or.inl hv'ψ
  · exact (hv'ne hsame).elim
  · right
    have heq : (c.1.castSucc, ⟨c.2.1 + 2 ^ (n + 1 - 1 - c.1.1),
          polarCheckHasSlanted_add_lt_two_pow hsl⟩) =
        ((0 : Fin (n + 2)), twoProdFinEquiv n (1, r)) := by
      ext
      · rfl
      · dsimp [c]; simp only [twoProdFinEquiv_apply, Fin.val_zero, Fin.val_one]; ring
    exact heq ▸ hv'ψ

private lemma top_root_mem_of_bot_root_of_not_restrictTop (n : ℕ)
    {ψ : Finset (Fin (n + 2) × Fin (2 ^ (n + 1)))}
    (hψ : (polarTannerGraph (n + 1)).IsStoppingSet ψ) {r : Fin (2 ^ n)}
    (hbot : ((0 : Fin (n + 2)), twoProdFinEquiv n (1, r)) ∈ ψ)
    (hnot_top : ((0 : Fin (n + 1)), r) ∉ restrictPolarSS n 0 ψ) :
    ((0 : Fin (n + 2)), twoProdFinEquiv n (0, r)) ∈ ψ := by
  rw [mem_restrictPolarSS] at hnot_top
  let c : Fin (n + 1) × Fin (2 ^ (n + 1)) := (0, twoProdFinEquiv n (0, r))
  have hsl : polarCheckHasSlanted (n + 1) c := by
    rw [polarCheckHasSlanted_def]
    dsimp [c]
    simp only [twoProdFinEquiv_apply, Fin.val_zero, mul_zero, zero_add]
    exact Nat.testBit_lt_two_pow r.2
  have heq : (c.1.castSucc, ⟨c.2.1 + 2 ^ (n + 1 - 1 - c.1.1),
        polarCheckHasSlanted_add_lt_two_pow hsl⟩) =
      ((0 : Fin (n + 2)), twoProdFinEquiv n (1, r)) := by
    ext
    · rfl
    · dsimp [c]; simp only [twoProdFinEquiv_apply, Fin.val_zero, Fin.val_one]; ring
  have hsl_mem : ((0 : Fin (n + 2)), twoProdFinEquiv n (1, r)) ∈
      (polarTannerGraph (n + 1)).vnNeighbors c := by
    rw [CodingTheory.TannerGraph.mem_vnNeighbors, polarTannerGraph_adj]
    exact Or.inr (Or.inr ⟨hsl, heq.symm⟩)
  obtain ⟨v', hv'c, hv'ψ, hv'ne⟩ := polar_exists_other_neighbor hψ hsl_mem hbot
  rw [CodingTheory.TannerGraph.mem_vnNeighbors, polarTannerGraph_adj] at hv'c
  rcases hv'c with rfl | rfl | ⟨_, rfl⟩
  · exact hv'ψ
  · exact (hnot_top hv'ψ).elim
  · exact (hv'ne heq).elim

private lemma two_pow_popcount_twoProdFinEquiv (n : ℕ) (b : Fin 2) (r : Fin (2 ^ n)) :
    2 ^ (twoProdFinEquiv n (b, r)).1.popcount =
      (if b = 0 then 1 else 2) * 2 ^ r.1.popcount := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · simp [twoProdFinEquiv_apply]
  · have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [hne, ↓reduceIte, twoProdFinEquiv_apply, Fin.val_one, mul_one]
    have hland : (2 ^ n) &&& r.1 = 0 := by
      refine Nat.eq_of_testBit_eq fun k ↦ ?_
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hnk : n = k
      · subst hnk; simp [Nat.testBit_lt_two_pow r.2]
      · simp [hnk]
    have hpop : (2 ^ n + r.1).popcount = (2 ^ n).popcount + r.1.popcount :=
      (Nat.popcount_add_eq_iff_land_eq_zero (m := 2 ^ n) (n := r.1)).mpr hland
    rw [hpop, Nat.popcount_two_pow, pow_add, pow_one]

/-- Every nonempty stopping set `ψ` in $\mathcal{G}_{2^n}$ contains at least one leftmost-column
root `(0, i) ∈ ψ` whose stopping-tree leaf count $2^{\mathrm{popcount}(i)}$ is at most
$|\mathrm{Leaf\text{-}Set}(\psi)|$. -/
theorem exists_root_two_pow_popcount_le_card_polarFGLeafSet (n : ℕ)
    {ψ : Finset (Fin (n + 1) × Fin (2 ^ n))} (hne : ψ.Nonempty)
    (hψ : (polarTannerGraph n).IsStoppingSet ψ) :
    ∃ i : Fin (2 ^ n), ((0 : Fin (n + 1)), i) ∈ ψ ∧
      2 ^ i.1.popcount ≤ (polarFGLeafSet n ψ).card := by
  induction n with
  | zero =>
    obtain ⟨⟨k, i⟩, hki⟩ := hne
    have hk0 : k = 0 := Fin.ext (by omega)
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hk0 hi0
    refine ⟨0, hki, ?_⟩
    simp only [Fin.val_zero, Nat.popcount_zero, pow_zero]
    exact Finset.card_pos.mpr ⟨0, (mem_polarFGLeafSet 0 ψ 0).mpr hki⟩
  | succ n ih =>
    let ψTop := restrictPolarSS n 0 ψ
    let ψBot := restrictPolarSS n 1 ψ
    have hψTop : (polarTannerGraph n).IsStoppingSet ψTop := isStoppingSet_restrictPolarSS n 0 hψ
    have hψBot : (polarTannerGraph n).IsStoppingSet ψBot := isStoppingSet_restrictPolarSS n 1 hψ
    have hcard := card_polarFGLeafSet_succ_eq_add n ψ
    change (polarFGLeafSet (n + 1) ψ).card =
      (polarFGLeafSet n ψTop).card + (polarFGLeafSet n ψBot).card at hcard
    have hnot_both_empty : ψTop.Nonempty ∨ ψBot.Nonempty := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨hTopEmpty, hBotEmpty⟩
      obtain ⟨v, hv⟩ := hne
      obtain ⟨i₀, hi₀ψ, _⟩ := exists_root_row_ge_of_isStoppingSet hψ hv
      obtain ⟨⟨⟨bv, hbv⟩, r⟩, rfl⟩ := (twoProdFinEquiv n).surjective i₀
      rcases (by omega : bv = 0 ∨ bv = 1) with rfl | rfl
      · have hnot_top : ((0 : Fin (n + 1)), r) ∉ ψTop := by simp [hTopEmpty]
        let c : Fin (n + 1) × Fin (2 ^ (n + 1)) := (0, twoProdFinEquiv n (0, r))
        have hleft : (c.1.castSucc, c.2) ∈ (polarTannerGraph (n + 1)).vnNeighbors c := by
          rw [CodingTheory.TannerGraph.mem_vnNeighbors, polarTannerGraph_adj]; exact Or.inl rfl
        obtain ⟨v', hv'c, hv'ψ, hv'ne⟩ := polar_exists_other_neighbor hψ hleft hi₀ψ
        rw [CodingTheory.TannerGraph.mem_vnNeighbors, polarTannerGraph_adj] at hv'c
        rcases hv'c with hsame | rfl | ⟨hsl, rfl⟩
        · exact hv'ne hsame
        · exact hnot_top ((mem_restrictPolarSS n 0 ψ (0, r)).mpr hv'ψ)
        · have heq : (c.1.castSucc, ⟨c.2.1 + 2 ^ (n + 1 - 1 - c.1.1),
                polarCheckHasSlanted_add_lt_two_pow hsl⟩) =
              ((0 : Fin (n + 2)), twoProdFinEquiv n (1, r)) := by
            ext
            · rfl
            · dsimp [c]; simp only [twoProdFinEquiv_apply, Fin.val_zero, Fin.val_one]; ring
          have hmem_bot := mem_restrictBot_of_bot_root_mem n hψ (heq ▸ hv'ψ)
          have hnot_bot : ((0 : Fin (n + 1)), r) ∉ ψBot := by simp [hBotEmpty]
          exact hnot_bot hmem_bot
      · have hmem_bot := mem_restrictBot_of_bot_root_mem n hψ hi₀ψ
        have hnot_bot : ((0 : Fin (n + 1)), r) ∉ ψBot := by simp [hBotEmpty]
        exact hnot_bot hmem_bot
    by_cases hTop : ψTop.Nonempty <;> by_cases hBot : ψBot.Nonempty
    · obtain ⟨r₁, hr₁ψ, hr₁le⟩ := ih hTop hψTop
      obtain ⟨r₂, hr₂ψ, hr₂le⟩ := ih hBot hψBot
      have hr₂_bot : ((0 : Fin (n + 2)), twoProdFinEquiv n (1, r₂)) ∈ ψ :=
        bot_root_mem_of_mem_restrictBot n hψ hr₂ψ
      rcases top_or_bot_root_mem_of_mem_restrictTop n hψ hr₁ψ with hr₁_top | hr₁_bot
      · refine ⟨twoProdFinEquiv n (0, r₁), hr₁_top, ?_⟩
        rw [two_pow_popcount_twoProdFinEquiv, hcard]; dsimp; omega
      · by_cases hcmp : 2 ^ r₁.1.popcount ≤ 2 ^ r₂.1.popcount
        · refine ⟨twoProdFinEquiv n (1, r₁), hr₁_bot, ?_⟩
          rw [two_pow_popcount_twoProdFinEquiv, hcard]; dsimp; omega
        · refine ⟨twoProdFinEquiv n (1, r₂), hr₂_bot, ?_⟩
          rw [two_pow_popcount_twoProdFinEquiv, hcard]; dsimp; omega
    · obtain ⟨r₁, hr₁ψ, hr₁le⟩ := ih hTop hψTop
      rcases top_or_bot_root_mem_of_mem_restrictTop n hψ hr₁ψ with hr₁_top | hr₁_bot
      · refine ⟨twoProdFinEquiv n (0, r₁), hr₁_top, ?_⟩
        rw [two_pow_popcount_twoProdFinEquiv, hcard]; dsimp; omega
      · have hBotEmpty : ψBot = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBot
        have hnot_bot : ((0 : Fin (n + 1)), r₁) ∉ ψBot := by simp [hBotEmpty]
        exact (hnot_bot (mem_restrictBot_of_bot_root_mem n hψ hr₁_bot)).elim
    · obtain ⟨r₂, hr₂ψ, hr₂le⟩ := ih hBot hψBot
      have hr₂_bot : ((0 : Fin (n + 2)), twoProdFinEquiv n (1, r₂)) ∈ ψ :=
        bot_root_mem_of_mem_restrictBot n hψ hr₂ψ
      have hTopEmpty : ψTop = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTop
      have hnot_top : ((0 : Fin (n + 1)), r₂) ∉ ψTop := by simp [hTopEmpty]
      have hr₂_top : ((0 : Fin (n + 2)), twoProdFinEquiv n (0, r₂)) ∈ ψ :=
        top_root_mem_of_bot_root_of_not_restrictTop n hψ hr₂_bot hnot_top
      refine ⟨twoProdFinEquiv n (0, r₂), hr₂_top, ?_⟩
      rw [two_pow_popcount_twoProdFinEquiv, hcard]; dsimp; omega
    · exact (hnot_both_empty.elim hTop hBot).elim

/-- **Eslami–Pishro-Nik Minimum Unfrozen Stopping-Set Leaf-Size Theorem**:
for any nonempty information index set `I ⊆ Fin (2 ^ n)`, every unfrozen stopping set `ψ` in
$\mathcal{G}_{2^n}$ (containing no frozen root `(0, f)` for `f ∉ I`) satisfies
$|\mathrm{Leaf\text{-}Set}(\psi)| \ge \min_{i \in I} 2^{\mathrm{popcount}(i)}$, and this minimum
is attained by the stopping tree $ST_i^{2^n}$ for some `i ∈ I`. -/
theorem min_card_polarFGLeafSet_eq (n : ℕ) (I : Finset (Fin (2 ^ n))) (hI : I.Nonempty) :
    (∀ ψ : Finset (Fin (n + 1) × Fin (2 ^ n)),
      IsUnfrozenPolarStoppingSet n (Finset.univ \ I) ψ →
        I.inf' hI (fun i ↦ 2 ^ i.1.popcount) ≤ (polarFGLeafSet n ψ).card) ∧
    (∃ i ∈ I,
      IsUnfrozenPolarStoppingSet n (Finset.univ \ I) (polarStoppingTree n i) ∧
      (polarFGLeafSet n (polarStoppingTree n i)).card =
        I.inf' hI (fun i ↦ 2 ^ i.1.popcount)) := by
  constructor
  · intro ψ hψ
    obtain ⟨i, hiψ, hile⟩ :=
      exists_root_two_pow_popcount_le_card_polarFGLeafSet n hψ.1 hψ.2.1
    have hiI : i ∈ I := by
      by_contra hi
      exact hψ.2.2 i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩) hiψ
    exact (Finset.inf'_le (fun r : Fin (2 ^ n) ↦ 2 ^ r.1.popcount) hiI).trans hile
  · obtain ⟨i, hiI, hi_eq⟩ :=
      Finset.exists_mem_eq_inf' hI (fun r : Fin (2 ^ n) ↦ 2 ^ r.1.popcount)
    have hi_not : i ∉ Finset.univ \ I := by simp [hiI]
    refine ⟨i, hiI, isUnfrozenPolarStoppingSet_polarStoppingTree hi_not, ?_⟩
    rw [card_polarFGLeafSet_polarStoppingTree, hi_eq]

/-- Concrete $n = 3$ witness: in $\mathcal{G}_8$, the stopping tree $ST_6^8$ (rooted at row `6`,
`1`-indexed row `7`) has leaf set `{0, 2, 4, 6}` of cardinality $4 = 2^{\mathrm{popcount}(6)}$. -/
theorem polarStoppingTree_three_six_leafSet :
    polarFGLeafSet 3 (polarStoppingTree 3 ⟨6, by decide⟩) =
      ({0, 2, 4, 6} : Finset (Fin (2 ^ 3))) := by
  decide

/-- Cardinality witness for the $n = 3$ stopping tree $ST_6^8$. -/
theorem card_polarStoppingTree_three_six_leafSet :
    (polarFGLeafSet 3 (polarStoppingTree 3 ⟨6, by decide⟩)).card = 4 := by
  rw [polarStoppingTree_three_six_leafSet]
  decide

end InformationTheory

