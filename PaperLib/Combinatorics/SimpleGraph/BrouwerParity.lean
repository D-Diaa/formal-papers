module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.DominatingGraph

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Sum

/-!
# Ore's Domination Bound, Brouwer's Parity Theorem, and the Heinrich–Tittmann Formula

Foundational combinatorial results on dominating sets and domination polynomials of finite simple
graphs, proved from standard Lean axioms:

- **Detached pairs**: `SimpleGraph.IsDetachedPair` and `SimpleGraph.detachedFinsetPairs`.
- **Ore's domination partition and half-order bound (Ore 1962)**:
  `SimpleGraph.exists_isDominatingSet_partition_of_forall_exists_adj`,
  `SimpleGraph.exists_isDominatingSet_card_le_half_of_forall_exists_adj`, and
  `SimpleGraph.dominationNumber_le_half_of_forall_exists_adj`.
- **Heinrich–Tittmann polynomial and numerical formulas (Heinrich–Tittmann 2017/2018)**:
  `SimpleGraph.dominationPolynomial_eq_detachedPair_sum`,
  `SimpleGraph.even_card_detachedEvenPairs`, `SimpleGraph.even_card_detachedOddPairs`, and
  `SimpleGraph.card_dominatingFinsets_eq_heinrich_tittmann`.
- **Brouwer's dominating set parity theorem (Brouwer 2009)**:
  `SimpleGraph.brouwer_odd_card_dominatingFinsets` (complementing
  `SimpleGraph.odd_card_dominatingFinsets`).
-/

namespace SimpleGraph

/-! ### 1. Detached Pairs of Vertex Subsets -/

section DetachedPairs

variable {V : Type*}

/-- Two vertex subsets `A` and `B` of a graph `G` form a **detached pair** if they are disjoint
and no edge of `G` joins a vertex in `A` to a vertex in `B`. -/
@[expose] public def IsDetachedPair (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b

public lemma isDetachedPair_def (G : SimpleGraph V) (A B : Set V) :
    G.IsDetachedPair A B = (Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) := rfl

public lemma isDetachedPair_iff (G : SimpleGraph V) (A B : Set V) :
    G.IsDetachedPair A B ↔ Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := Iff.rfl

public lemma IsDetachedPair.symm {G : SimpleGraph V} {A B : Set V} (h : G.IsDetachedPair A B) :
    G.IsDetachedPair B A :=
  ⟨h.1.symm, fun b hb a ha hadj ↦ h.2 a ha b hb hadj.symm⟩

public lemma isDetachedPair_comm (G : SimpleGraph V) (A B : Set V) :
    G.IsDetachedPair A B ↔ G.IsDetachedPair B A :=
  ⟨IsDetachedPair.symm, IsDetachedPair.symm⟩

@[simp]
public lemma isDetachedPair_empty_left (G : SimpleGraph V) (B : Set V) : G.IsDetachedPair ∅ B :=
  ⟨Set.empty_disjoint B, fun _ h ↦ False.elim h⟩

@[simp]
public lemma isDetachedPair_empty_right (G : SimpleGraph V) (A : Set V) : G.IsDetachedPair A ∅ :=
  ⟨Set.disjoint_empty A, fun _ _ _ h ↦ False.elim h⟩

/-- The finset of all detached pairs `(A, B)` of vertex subsets in a finite graph `G`. -/
@[expose] public noncomputable def detachedFinsetPairs [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V × Finset V) := by
  classical
  exact (Finset.univ ×ˢ Finset.univ).filter fun p ↦ G.IsDetachedPair (p.1 : Set V) (p.2 : Set V)

public lemma detachedFinsetPairs_def [Fintype V] (G : SimpleGraph V) :
    G.detachedFinsetPairs = by
      classical
      exact (Finset.univ ×ˢ Finset.univ).filter
        fun p ↦ G.IsDetachedPair (p.1 : Set V) (p.2 : Set V) := rfl

@[simp, grind =]
public lemma mem_detachedFinsetPairs [Fintype V] (G : SimpleGraph V) (p : Finset V × Finset V) :
    p ∈ G.detachedFinsetPairs ↔ G.IsDetachedPair (p.1 : Set V) (p.2 : Set V) := by
  classical simp [detachedFinsetPairs]

end DetachedPairs

/-! ### 2. Ore's Domination Partition and Half-Order Bound -/

section OreBound

variable {V : Type*}

/-- **Ore's domination partition theorem (1962)**: in any finite graph without isolated vertices,
the vertex set partitions into two disjoint dominating sets. -/
public theorem exists_isDominatingSet_partition_of_forall_exists_adj [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = Finset.univ ∧
      G.IsDominatingSet (A : Set V) ∧ G.IsDominatingSet (B : Set V) := by
  classical
  let indepFamily : Finset (Finset V) :=
    Finset.univ.filter fun A : Finset V ↦ G.IsIndepSet (A : Set V)
  have hempty : (∅ : Finset V) ∈ indepFamily := by
    simp [indepFamily, SimpleGraph.IsIndepSet]
  obtain ⟨A, hA_max⟩ := Finset.exists_maximal ⟨∅, hempty⟩
  have hA_indep : G.IsIndepSet (A : Set V) := (Finset.mem_filter.mp hA_max.1).2
  refine ⟨A, Finset.univ \ A, disjoint_sdiff_self_right,
    Finset.union_sdiff_of_subset (Finset.subset_univ A), ?_, ?_⟩
  · intro u hu
    by_contra! hno
    have hins : G.IsIndepSet ((insert u A : Finset V) : Set V) := by
      rw [Finset.coe_insert, SimpleGraph.IsIndepSet, Set.pairwise_insert]
      exact ⟨hA_indep, fun v hv _ ↦ ⟨fun hadj ↦ hno v hv hadj, fun hadj ↦ hno v hv hadj.symm⟩⟩
    have hsub : insert u A ⊆ A :=
      hA_max.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins⟩) (Finset.subset_insert u A)
    exact hu (hsub (Finset.mem_insert_self u A))
  · intro v hv
    have hvA : v ∈ A := by
      by_contra hnot
      exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩)
    obtain ⟨w, hadj⟩ := hiso v
    refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwA ↦ ?_⟩, hadj⟩
    exact hA_indep hvA hwA (G.ne_of_adj hadj) hadj

/-- **Ore's half-order domination bound (1962)**: every finite graph without isolated vertices
admits a dominating set `S` with `2 * S.card ≤ Fintype.card V`. -/
public theorem exists_isDominatingSet_card_le_half_of_forall_exists_adj [Fintype V]
    (G : SimpleGraph V) (hiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∃ S : Finset V, G.IsDominatingSet (S : Set V) ∧ 2 * S.card ≤ Fintype.card V := by
  classical
  obtain ⟨A, B, hdisj, hunion, hA, hB⟩ :=
    G.exists_isDominatingSet_partition_of_forall_exists_adj hiso
  have hsum : A.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  rcases le_total A.card B.card with hAB | hBA
  · exact ⟨A, hA, by omega⟩
  · exact ⟨B, hB, by omega⟩

/-- **Ore's half-order domination bound (division form)**: every finite graph without isolated
vertices admits a dominating set `S` with `S.card ≤ Fintype.card V / 2`. -/
public theorem exists_isDominatingSet_card_le_div_two_of_forall_exists_adj [Fintype V]
    (G : SimpleGraph V) (hiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    ∃ S : Finset V, G.IsDominatingSet (S : Set V) ∧ S.card ≤ Fintype.card V / 2 := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_le_half_of_forall_exists_adj hiso
  exact ⟨S, hS, by omega⟩

/-- In any finite graph without isolated vertices, `2 * G.dominationNumber ≤ Fintype.card V`. -/
public theorem dominationNumber_le_half_of_forall_exists_adj [Fintype V]
    (G : SimpleGraph V) (hiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    2 * G.dominationNumber ≤ Fintype.card V := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_le_half_of_forall_exists_adj hiso
  exact (Nat.mul_le_mul_left 2 (G.dominationNumber_le_of_isDominatingSet hS)).trans hcard

end OreBound

/-! ### 3. Heinrich–Tittmann Formulas and Brouwer's Parity Theorem -/

section HeinrichTittmannAndBrouwer

variable {V : Type*}

private lemma sum_powerset_nonempty_neg_one_pow [Fintype V] (hn : 0 < Fintype.card V) :
    ∑ A ∈ (Finset.univ : Finset V).powerset.filter Finset.Nonempty,
      (-1 : Polynomial ℤ) ^ A.card = -1 := by
  classical
  have hfull :
      ∑ A ∈ (Finset.univ : Finset V).powerset, (-1 : Polynomial ℤ) ^ A.card = 0 := by
    have hZ := Finset.sum_powerset_neg_one_pow_card (x := (Finset.univ : Finset V))
    have hne : (Finset.univ : Finset V) ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp hn)
    simp only [hne, ↓reduceIte] at hZ
    have hC := congr_arg Polynomial.C hZ
    simpa [map_sum] using hC
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset V).powerset
    (fun A ↦ (-1 : Polynomial ℤ) ^ A.card) (Finset.empty_mem_powerset _)
  have herase :
      (Finset.univ : Finset V).powerset.erase ∅ =
        (Finset.univ : Finset V).powerset.filter Finset.Nonempty := by
    ext A
    simp [Finset.nonempty_iff_ne_empty, and_comm]
  rw [herase, Finset.card_empty, pow_zero] at hsplit
  rw [← hsplit] at hfull
  exact (add_eq_zero_iff_neg_eq.mp hfull).symm

private lemma sum_powerset_undominated_of_isDominatingSet [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} (hS : G.IsDominatingSet (S : Set V)) :
    ∑ A ∈ (Finset.univ.filter fun v : V ↦ v ∉ S ∧ ∀ u ∈ S, ¬ G.Adj v u).powerset,
      (-1 : Polynomial ℤ) ^ A.card = 1 := by
  have hU : (Finset.univ.filter fun v : V ↦ v ∉ S ∧ ∀ u ∈ S, ¬ G.Adj v u) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨u, hu, hadj⟩ := hS v hv.1
    exact hv.2 u hu hadj
  rw [hU]
  simp

private lemma sum_powerset_undominated_of_not_isDominatingSet [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (hS : ¬ G.IsDominatingSet (S : Set V)) :
    ∑ A ∈ (Finset.univ.filter fun v : V ↦ v ∉ S ∧ ∀ u ∈ S, ¬ G.Adj v u).powerset,
      (-1 : Polynomial ℤ) ^ A.card = 0 := by
  let U : Finset V := Finset.univ.filter fun v : V ↦ v ∉ S ∧ ∀ u ∈ S, ¬ G.Adj v u
  have hU : U ≠ ∅ := by
    intro hemp
    apply hS
    intro v hv
    by_contra! hno
    have hvU : v ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hno⟩
    rw [hemp] at hvU
    exact Finset.notMem_empty v hvU
  have hZ := Finset.sum_powerset_neg_one_pow_card (x := U)
  simp only [hU, ↓reduceIte] at hZ
  have hC := congr_arg Polynomial.C hZ
  rw [map_sum] at hC
  simpa using hC

private lemma sum_univ_X_pow_card [Fintype V] :
    ∑ S : Finset V, (Polynomial.X : Polynomial ℤ) ^ S.card =
      (1 + Polynomial.X) ^ Fintype.card V := by
  have hprod := Finset.prod_one_add (s := (Finset.univ : Finset V))
    (f := fun _ ↦ (Polynomial.X : Polynomial ℤ))
  simpa [Finset.prod_const, Finset.card_univ, Finset.powerset_univ] using hprod.symm

private lemma dominationPolynomial_eq_sum_detachedFinsetPairs [Fintype V] (G : SimpleGraph V) :
    G.dominationPolynomial =
      ∑ p ∈ G.detachedFinsetPairs,
        (-1 : Polynomial ℤ) ^ p.1.card * Polynomial.X ^ p.2.card := by
  classical
  rw [G.dominationPolynomial_eq_sum_dominatingFinsets]
  let U : Finset V → Finset V :=
    fun S ↦ Finset.univ.filter fun v : V ↦ v ∉ S ∧ ∀ u ∈ S, ¬ G.Adj v u
  have hsplit_dom := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset V))
    (fun S : Finset V ↦ G.IsDominatingSet (S : Set V))
    (fun S : Finset V ↦
      ∑ A ∈ (U S).powerset, (-1 : Polynomial ℤ) ^ A.card * Polynomial.X ^ S.card)).symm
  have hdom_part :
      ∑ S ∈ (Finset.univ : Finset (Finset V)).filter
          (fun S : Finset V ↦ G.IsDominatingSet (S : Set V)),
        ∑ A ∈ (U S).powerset, (-1 : Polynomial ℤ) ^ A.card * Polynomial.X ^ S.card =
        ∑ S ∈ G.dominatingFinsets, Polynomial.X ^ S.card := by
    have hf : (Finset.univ : Finset (Finset V)).filter
        (fun S : Finset V ↦ G.IsDominatingSet (S : Set V)) = G.dominatingFinsets := by
      ext S; simp
    rw [hf]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [← Finset.sum_mul, sum_powerset_undominated_of_isDominatingSet G
      (G.mem_dominatingFinsets S |>.mp hS), one_mul]
  have hndom_part :
      ∑ S ∈ (Finset.univ : Finset (Finset V)).filter
          (fun S : Finset V ↦ ¬ G.IsDominatingSet (S : Set V)),
        ∑ A ∈ (U S).powerset, (-1 : Polynomial ℤ) ^ A.card * Polynomial.X ^ S.card = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    rw [← Finset.sum_mul, sum_powerset_undominated_of_not_isDominatingSet G
      (Finset.mem_filter.mp hS).2, zero_mul]
  have hmem : ∀ A S : Finset V,
      A ∈ (U S).powerset ↔ (A, S) ∈ G.detachedFinsetPairs := by
    intro A S
    rw [Finset.mem_powerset, mem_detachedFinsetPairs, isDetachedPair_iff,
      Finset.disjoint_coe, Finset.disjoint_left]
    simp only [U, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe]
    exact ⟨fun h ↦ ⟨fun a ha ↦ (h ha).1, fun a ha b hb ↦ (h ha).2 b hb⟩,
      fun ⟨hd, hadj⟩ a ha ↦ ⟨hd ha, fun b hb ↦ hadj a ha b hb⟩⟩
  have hprod_sum :
      (∑ S : Finset V,
        ∑ A ∈ (U S).powerset, (-1 : Polynomial ℤ) ^ A.card * Polynomial.X ^ S.card) =
        ∑ p ∈ G.detachedFinsetPairs,
          (-1 : Polynomial ℤ) ^ p.1.card * Polynomial.X ^ p.2.card := by
    have hdet : Finset.univ.filter (fun p : Finset V × Finset V ↦
        G.IsDetachedPair (p.1 : Set V) (p.2 : Set V)) = G.detachedFinsetPairs := by ext p; simp
    rw [← hdet, Finset.sum_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun A ↦ by simp [hmem A S]) fun _ _ ↦ rfl
  rw [← hdom_part, ← add_zero (∑ S ∈ _, _), ← hndom_part, ← hsplit_dom, hprod_sum]

/-- **Heinrich–Tittmann domination polynomial identity (2017/2018)**: for any nonempty finite
graph `G`, `G.dominationPolynomial` equals `(1 + X)^|V| - 1` plus the signed sum of `X^|B|` over
detached pairs `(A, B)` of nonempty subsets. -/
public theorem dominationPolynomial_eq_detachedPair_sum [Fintype V]
    (G : SimpleGraph V) (hn : 0 < Fintype.card V) :
    G.dominationPolynomial = (1 + Polynomial.X) ^ Fintype.card V - 1 +
      ∑ p ∈ G.detachedFinsetPairs.filter (fun p ↦ p.1.Nonempty ∧ p.2.Nonempty),
        (-1 : Polynomial ℤ) ^ p.1.card * Polynomial.X ^ p.2.card := by
  classical
  rw [G.dominationPolynomial_eq_sum_detachedFinsetPairs]
  have hsplit1 := (Finset.sum_filter_add_sum_filter_not G.detachedFinsetPairs
    (fun p ↦ p.1.Nonempty)
    (fun p ↦ (-1 : Polynomial ℤ) ^ p.1.card * Polynomial.X ^ p.2.card)).symm
  have hempty1 :
      ∑ p ∈ G.detachedFinsetPairs.filter (fun p ↦ ¬ p.1.Nonempty),
        (-1 : Polynomial ℤ) ^ p.1.card * Polynomial.X ^ p.2.card =
          (1 + Polynomial.X) ^ Fintype.card V := by
    rw [← sum_univ_X_pow_card]
    refine Finset.sum_bij (fun p _ ↦ p.2) (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        rw [Finset.mem_filter, Finset.not_nonempty_iff_eq_empty] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) h)
      (fun S _ ↦ ⟨(∅, S), Finset.mem_filter.mpr ⟨by simp, Finset.not_nonempty_empty⟩, rfl⟩)
      (fun p hp ↦ by
        rw [Finset.mem_filter, Finset.not_nonempty_iff_eq_empty] at hp
        simp only [hp.2, Finset.card_empty, pow_zero, one_mul])
  have hsplit2 := (Finset.sum_filter_add_sum_filter_not
    (G.detachedFinsetPairs.filter fun p ↦ p.1.Nonempty)
    (fun p ↦ p.2.Nonempty)
    (fun p ↦ (-1 : Polynomial ℤ) ^ p.1.card * Polynomial.X ^ p.2.card)).symm
  have hempty2 :
      ∑ p ∈ (G.detachedFinsetPairs.filter fun p ↦ p.1.Nonempty).filter (fun p ↦ ¬ p.2.Nonempty),
        (-1 : Polynomial ℤ) ^ p.1.card * Polynomial.X ^ p.2.card = -1 := by
    have hbij :
        ∑ p ∈ (G.detachedFinsetPairs.filter fun p ↦ p.1.Nonempty).filter
            (fun p ↦ ¬ p.2.Nonempty),
          (-1 : Polynomial ℤ) ^ p.1.card * Polynomial.X ^ p.2.card =
          ∑ A ∈ (Finset.univ : Finset V).powerset.filter Finset.Nonempty,
            (-1 : Polynomial ℤ) ^ A.card := by
      refine Finset.sum_bij (fun p _ ↦ p.1)
        (fun p hp ↦ by
          rw [Finset.mem_filter, Finset.mem_filter] at hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hp.1.2⟩)
        (fun p₁ hp₁ p₂ hp₂ h ↦ by
          rw [Finset.mem_filter, Finset.not_nonempty_iff_eq_empty] at hp₁ hp₂
          exact Prod.ext h (hp₁.2.trans hp₂.2.symm))
        (fun A hA ↦ by
          rw [Finset.mem_filter] at hA
          exact ⟨(A, ∅), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨by simp, hA.2⟩, Finset.not_nonempty_empty⟩, rfl⟩)
        (fun p hp ↦ by
          rw [Finset.mem_filter, Finset.not_nonempty_iff_eq_empty] at hp
          simp only [hp.2, Finset.card_empty, pow_zero, mul_one])
    exact hbij.trans (sum_powerset_nonempty_neg_one_pow hn)
  have hfilter_eq :
      (G.detachedFinsetPairs.filter fun p ↦ p.1.Nonempty).filter (fun p ↦ p.2.Nonempty) =
        G.detachedFinsetPairs.filter (fun p ↦ p.1.Nonempty ∧ p.2.Nonempty) := by
    ext p; simp [and_assoc]
  rw [hsplit1, hempty1, hsplit2, hempty2, hfilter_eq]
  ring

/-- Detached pairs `(A, B)` of nonempty vertex subsets where both `|A|` and `|B|` are even. -/
@[expose] public noncomputable def detachedEvenPairs [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V × Finset V) := by
  classical
  exact G.detachedFinsetPairs.filter
    fun p ↦ p.1.Nonempty ∧ p.2.Nonempty ∧ Even p.1.card ∧ Even p.2.card

public lemma detachedEvenPairs_def [Fintype V] (G : SimpleGraph V) :
    G.detachedEvenPairs = by
      classical
      exact G.detachedFinsetPairs.filter
        fun p ↦ p.1.Nonempty ∧ p.2.Nonempty ∧ Even p.1.card ∧ Even p.2.card := rfl

@[simp, grind =]
public lemma mem_detachedEvenPairs [Fintype V] (G : SimpleGraph V) (p : Finset V × Finset V) :
    p ∈ G.detachedEvenPairs ↔ G.IsDetachedPair (p.1 : Set V) (p.2 : Set V) ∧
      p.1.Nonempty ∧ p.2.Nonempty ∧ Even p.1.card ∧ Even p.2.card := by
  classical simp [detachedEvenPairs]

/-- Detached pairs `(A, B)` of vertex subsets where both `|A|` and `|B|` are odd. -/
@[expose] public noncomputable def detachedOddPairs [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V × Finset V) := by
  classical
  exact G.detachedFinsetPairs.filter fun p ↦ Odd p.1.card ∧ Odd p.2.card

public lemma detachedOddPairs_def [Fintype V] (G : SimpleGraph V) :
    G.detachedOddPairs = by
      classical
      exact G.detachedFinsetPairs.filter fun p ↦ Odd p.1.card ∧ Odd p.2.card := rfl

@[simp, grind =]
public lemma mem_detachedOddPairs [Fintype V] (G : SimpleGraph V) (p : Finset V × Finset V) :
    p ∈ G.detachedOddPairs ↔
      G.IsDetachedPair (p.1 : Set V) (p.2 : Set V) ∧ Odd p.1.card ∧ Odd p.2.card := by
  classical simp [detachedOddPairs]

private lemma even_card_of_swap_closed {α : Type*} (S : Finset (α × α))
    (hswap : ∀ p ∈ S, p.swap ∈ S) (hne : ∀ p ∈ S, p.swap ≠ p) : Even S.card := by
  classical
  let r : {p // p ∈ S} → {p // p ∈ S} → Prop := fun p q ↦ q.1 = p.1.swap
  let G : SimpleGraph {p // p ∈ S} :=
    { Adj := r
      symm := ⟨fun p q h ↦ by simp only [r] at h ⊢; rw [h, Prod.swap_swap]⟩
      loopless := ⟨fun p h ↦ hne p.1 p.2 h.symm⟩ }
  have hdeg : ∀ p : {p // p ∈ S}, Odd (G.degree p) := fun p ↦ by
    have hnbr : G.neighborFinset p = {⟨p.1.swap, hswap p.1 p.2⟩} := by
      ext q; simp [G, r, Subtype.ext_iff]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_singleton]
    exact odd_one
  have heven := G.even_card_odd_degree_vertices
  have huniv : (Finset.univ.filter fun p ↦ Odd (G.degree p)) = Finset.univ :=
    Finset.filter_true_of_mem fun p _ ↦ hdeg p
  rw [huniv, Finset.card_univ, Fintype.card_coe] at heven
  exact heven

/-- The number of detached pairs of nonempty even-sized vertex subsets is even. -/
public theorem even_card_detachedEvenPairs [Fintype V] (G : SimpleGraph V) :
    Even G.detachedEvenPairs.card := by
  classical
  refine even_card_of_swap_closed G.detachedEvenPairs (fun p hp ↦ ?_) (fun p hp h ↦ ?_)
  · rw [mem_detachedEvenPairs] at hp ⊢
    exact ⟨hp.1.symm, hp.2.2.1, hp.2.1, hp.2.2.2.2, hp.2.2.2.1⟩
  · rw [mem_detachedEvenPairs] at hp
    have h21 : p.2 = p.1 := congr_arg Prod.fst h
    have hdisj : Disjoint p.1 p.1 := by rw [← Finset.disjoint_coe]; simpa [h21] using hp.1.1
    exact hp.2.1.ne_empty (disjoint_self.mp hdisj)

/-- The number of detached pairs of odd-sized vertex subsets is even. -/
public theorem even_card_detachedOddPairs [Fintype V] (G : SimpleGraph V) :
    Even G.detachedOddPairs.card := by
  classical
  refine even_card_of_swap_closed G.detachedOddPairs (fun p hp ↦ ?_) (fun p hp h ↦ ?_)
  · rw [mem_detachedOddPairs] at hp ⊢
    exact ⟨hp.1.symm, hp.2.2, hp.2.1⟩
  · rw [mem_detachedOddPairs] at hp
    have h21 : p.2 = p.1 := congr_arg Prod.fst h
    have hdisj : Disjoint p.1 p.1 := by rw [← Finset.disjoint_coe]; simpa [h21] using hp.1.1
    have hne : p.1.Nonempty := Finset.card_pos.mp hp.2.1.pos
    exact hne.ne_empty (disjoint_self.mp hdisj)

/-- **Heinrich–Tittmann counting formula (2017/2018)**: for any nonempty finite graph `G`, the
number of dominating sets equals `2^|V| - 1 + |detachedEvenPairs(G)| - |detachedOddPairs(G)|`. -/
public theorem card_dominatingFinsets_eq_heinrich_tittmann [Fintype V]
    (G : SimpleGraph V) (hn : 0 < Fintype.card V) :
    (G.dominatingFinsets.card : ℤ) =
      2 ^ Fintype.card V - 1 + (G.detachedEvenPairs.card : ℤ) -
        (G.detachedOddPairs.card : ℤ) := by
  classical
  let P := G.detachedFinsetPairs.filter (fun p ↦ p.1.Nonempty ∧ p.2.Nonempty)
  have heval := congr_arg (Polynomial.eval 1) (G.dominationPolynomial_eq_detachedPair_sum hn)
  rw [G.eval_one_dominationPolynomial] at heval
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_neg, one_pow, mul_one] at heval
  norm_num at heval
  have hPswap : ∀ p ∈ P, p.swap ∈ P := fun p hp ↦ by
    simp only [P, Finset.mem_filter, mem_detachedFinsetPairs, Prod.fst_swap, Prod.snd_swap]
      at hp ⊢
    exact ⟨hp.1.symm, hp.2.2, hp.2.1⟩
  have hswap : ∑ p ∈ P, (-1 : ℤ) ^ p.2.card = ∑ p ∈ P, (-1 : ℤ) ^ p.1.card :=
    Finset.sum_bij (fun p _ ↦ p.swap) hPswap (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap, hPswap p hp, Prod.swap_swap p⟩) (fun _ _ ↦ rfl)
  have hpair : ∀ a b : ℕ, (-1 : ℤ) ^ a + (-1 : ℤ) ^ b =
      (if Even a ∧ Even b then 2 else 0) - (if Odd a ∧ Odd b then 2 else 0) := by
    intro a b
    rcases Nat.even_or_odd a with ha | ha <;> rcases Nat.even_or_odd b with hb | hb
    · simp [ha.neg_one_pow, hb.neg_one_pow, ha, hb, Nat.not_odd_iff_even.mpr ha]
    · simp [ha.neg_one_pow, hb.neg_one_pow, Nat.not_even_iff_odd.mpr hb,
        Nat.not_odd_iff_even.mpr ha]
    · simp [ha.neg_one_pow, hb.neg_one_pow, Nat.not_even_iff_odd.mpr ha,
        Nat.not_odd_iff_even.mpr hb]
    · simp [ha.neg_one_pow, hb.neg_one_pow, ha, hb, Nat.not_even_iff_odd.mpr ha]
  have heven_eq : G.detachedEvenPairs = P.filter fun p ↦ Even p.1.card ∧ Even p.2.card := by
    ext p; simp [P, and_assoc]
  have hodd_eq : G.detachedOddPairs = P.filter fun p ↦ Odd p.1.card ∧ Odd p.2.card := by
    ext p
    simp only [mem_detachedOddPairs, P, Finset.mem_filter, mem_detachedFinsetPairs]
    exact ⟨fun ⟨hd, ho1, ho2⟩ ↦
      ⟨⟨hd, Finset.card_pos.mp ho1.pos, Finset.card_pos.mp ho2.pos⟩, ho1, ho2⟩,
      fun ⟨⟨hd, _, _⟩, ho1, ho2⟩ ↦ ⟨hd, ho1, ho2⟩⟩
  have hdouble : 2 * (∑ p ∈ P, (-1 : ℤ) ^ p.1.card) =
      2 * (G.detachedEvenPairs.card : ℤ) - 2 * (G.detachedOddPairs.card : ℤ) := by
    calc
      2 * (∑ p ∈ P, (-1 : ℤ) ^ p.1.card)
          = ∑ p ∈ P, ((-1 : ℤ) ^ p.1.card + (-1 : ℤ) ^ p.2.card) := by
            rw [two_mul]; nth_rw 2 [← hswap]; rw [← Finset.sum_add_distrib]
      _ = ∑ p ∈ P, ((if Even p.1.card ∧ Even p.2.card then (2 : ℤ) else 0) -
            (if Odd p.1.card ∧ Odd p.2.card then (2 : ℤ) else 0)) :=
            Finset.sum_congr rfl fun p _ ↦ hpair p.1.card p.2.card
      _ = 2 * (G.detachedEvenPairs.card : ℤ) - 2 * (G.detachedOddPairs.card : ℤ) := by
            rw [Finset.sum_sub_distrib, heven_eq, hodd_eq, ← Finset.sum_filter,
              ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
              nsmul_eq_mul, mul_comm _ (2 : ℤ), mul_comm _ (2 : ℤ)]
  have hsum_eq : ∑ p ∈ P, (-1 : ℤ) ^ p.1.card =
      (G.detachedEvenPairs.card : ℤ) - (G.detachedOddPairs.card : ℤ) := by omega
  change (G.dominatingFinsets.card : ℤ) =
    2 ^ Fintype.card V - 1 + ∑ p ∈ P, (-1 : ℤ) ^ p.1.card at heval
  omega

/-- **Brouwer's dominating set theorem (2009)** via the Heinrich–Tittmann formula: every finite
graph has an odd number of dominating sets. -/
theorem brouwer_odd_card_dominatingFinsets [Fintype V] (G : SimpleGraph V) :
    Odd G.dominatingFinsets.card := by
  classical
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · have hV : IsEmpty V := Fintype.card_eq_zero_iff.mp h0
    have huniv : G.dominatingFinsets = {∅} := by
      ext S
      simp [Finset.eq_empty_of_isEmpty S, hV]
    rw [huniv, Finset.card_singleton]
    exact odd_one
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hht := G.card_dominatingFinsets_eq_heinrich_tittmann hpos
    obtain ⟨k, hk⟩ := G.even_card_detachedEvenPairs
    obtain ⟨m, hm⟩ := G.even_card_detachedOddPairs
    rw [hn, pow_succ', hk, hm] at hht
    rw [Nat.odd_iff]
    omega

end HeinrichTittmannAndBrouwer

/-! ### 4. Concrete Non-Degenerate Witnesses -/

section Witnesses

/-- Every vertex in the 5-cycle `cycleGraph 5` has a neighbor. -/
private lemma cycleGraph_five_forall_exists_adj :
    ∀ v : Fin 5, ∃ w : Fin 5, (cycleGraph 5).Adj v w := by decide

/-- Explicit dominating partition of the 5-cycle `cycleGraph 5` into `{0, 2}` and `{1, 3, 4}`. -/
theorem cycleGraph_five_dominating_partition :
    Disjoint ({0, 2} : Finset (Fin 5)) {1, 3, 4} ∧
      ({0, 2} : Finset (Fin 5)) ∪ {1, 3, 4} = Finset.univ ∧
      (cycleGraph 5).IsDominatingSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) ∧
      (cycleGraph 5).IsDominatingSet (({1, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro u hu; fin_cases u <;> revert hu <;> decide
  · intro u hu; fin_cases u <;> revert hu <;> decide

/-- Non-empty detached pairs of both even and odd cardinalities exist in the 6-cycle
`cycleGraph 6`: `({0, 1}, {3, 4}) ∈ detachedEvenPairs` and `({0}, {3}) ∈ detachedOddPairs`. -/
theorem cycleGraph_six_detached_witnesses :
    (({0, 1}, {3, 4}) : Finset (Fin 6) × Finset (Fin 6)) ∈ (cycleGraph 6).detachedEvenPairs ∧
      (({0}, {3}) : Finset (Fin 6) × Finset (Fin 6)) ∈ (cycleGraph 6).detachedOddPairs := by
  refine ⟨?_, ?_⟩
  · rw [mem_detachedEvenPairs, isDetachedPair_iff, Set.disjoint_left]
    refine ⟨⟨fun x hx ↦ ?_, fun a ha b hb hadj ↦ ?_⟩, by decide, by decide, by decide, by decide⟩
    · fin_cases x <;> revert hx <;> decide
    · fin_cases a <;> fin_cases b <;> revert ha hb hadj <;> decide
  · rw [mem_detachedOddPairs, isDetachedPair_iff, Set.disjoint_left]
    refine ⟨⟨fun x hx ↦ ?_, fun a ha b hb hadj ↦ ?_⟩, by decide, by decide⟩
    · fin_cases x <;> revert hx <;> decide
    · fin_cases a <;> fin_cases b <;> revert ha hb hadj <;> decide

/-- Heinrich–Tittmann counting identity and Brouwer parity instantiated on `cycleGraph 5`. -/
theorem cycleGraph_five_heinrich_tittmann_and_brouwer :
    ((cycleGraph 5).dominatingFinsets.card : ℤ) =
      2 ^ 5 - 1 + ((cycleGraph 5).detachedEvenPairs.card : ℤ) -
        ((cycleGraph 5).detachedOddPairs.card : ℤ) ∧
      Odd (cycleGraph 5).dominatingFinsets.card :=
  ⟨by simpa using (cycleGraph 5).card_dominatingFinsets_eq_heinrich_tittmann (by decide),
    (cycleGraph 5).brouwer_odd_card_dominatingFinsets⟩

end Witnesses

end SimpleGraph
