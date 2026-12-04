/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Positive

/-!
# Spectral Asymptotics of Bounded-Exception Multipartite Templates

This module defines the canonical bounded-template graph carrier
`PaperLib.SimpleGraph.templateGraph` on `Fin s ⊕ Σ i : Fin r, Fin (q i)`, combining a small
exceptional graph `S : SimpleGraph (Fin s)` with a complete `r`-partite core on parts
`Q i = Fin (q i)` and complete/anticomplete bipartite attachment pattern
`R : Fin s → Fin r → Bool`, and establishes the uniform first-order asymptotic expansion of its
adjacency spectral radius as `N = ∑ i, q i → ∞` while `s ≤ C` and `|q i - N / r| ≤ C`.

## Main declarations

- **Bounded-template carrier and degree/edge API**:
  `PaperLib.SimpleGraph.templateGraph`, `PaperLib.SimpleGraph.templateGraph_def`,
  `PaperLib.SimpleGraph.templateGraph_adj`, `PaperLib.SimpleGraph.templateGraph_adj_inl_inl`,
  `PaperLib.SimpleGraph.templateGraph_adj_inl_inr`,
  `PaperLib.SimpleGraph.templateGraph_adj_inr_inl`,
  `PaperLib.SimpleGraph.templateGraph_adj_inr_inr`,
  `PaperLib.SimpleGraph.instDecidableRelTemplateGraphAdj`, `PaperLib.SimpleGraph.templateDeg`,
  `PaperLib.SimpleGraph.templateDeg_def`, `PaperLib.SimpleGraph.templateDeg_le`,
  `PaperLib.SimpleGraph.degree_templateGraph_inl`,
  `PaperLib.SimpleGraph.degree_templateGraph_inr`,
  `PaperLib.SimpleGraph.card_edgeFinset_templateGraph`,
  `PaperLib.SimpleGraph.two_mul_card_edgeFinset_templateGraph`.
- **Uniform first-order spectral expansion**:
  `PaperLib.SimpleGraph.adjSpectralRadius_templateGraph_asymptotic`,
  `PaperLib.SimpleGraph.adjSpectralRadius_templateGraph_asymptotic_total`.
- **Concrete witnesses**:
  `PaperLib.SimpleGraph.card_edgeFinset_templateGraph_triangle`,
  `PaperLib.SimpleGraph.adjSpectralRadius_templateGraph_triangle`,
  `PaperLib.SimpleGraph.adjSpectralRadius_templateGraph_cycle_four`.

## References

* V. Nikiforov, *Some Inequalities for the Largest Eigenvalue of a Graph*, Combin. Probab.
  Comput. **11** (2002), 179–189, `doi:10.1017/s0963548301004928`.
* V. Nikiforov, *Stability for large forbidden subgraphs*, J. Graph Theory **62** (2009),
  362–368, `doi:10.1002/jgt.20399`.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, New York, 2011,
  `doi:10.1007/978-1-4614-1939-6`.
* R. Diestel, *Graph Theory*, Springer, Berlin, 2017, `doi:10.1007/978-3-662-53622-3`.
-/

public section

open SimpleGraph

open scoped Matrix

namespace PaperLib.SimpleGraph

/-! ### 1. Bounded-Template Graph Carrier, Degrees, and Edge Count -/

section TemplateGraph

/-- The bounded-template graph on `Fin s ⊕ Σ i : Fin r, Fin (q i)` combining an internal graph
`S : SimpleGraph (Fin s)` on the exceptional set `Fin s`, a complete `r`-partite core on
`Σ i : Fin r, Fin (q i)`, and bipartite adjacency `R : Fin s → Fin r → Bool` between exceptional
vertices and core parts. -/
@[expose] def templateGraph {r s : ℕ} (S : SimpleGraph (Fin s)) (R : Fin s → Fin r → Bool)
    (q : Fin r → ℕ) : SimpleGraph (Fin s ⊕ Σ i : Fin r, Fin (q i)) where
  Adj x y := match x, y with
    | .inl u, .inl v => S.Adj u v
    | .inl u, .inr a => R u a.1 = true
    | .inr a, .inl u => R u a.1 = true
    | .inr a, .inr b => a.1 ≠ b.1
  symm := ⟨by
    rintro (u | ⟨i, a⟩) (v | ⟨j, b⟩) h
    · exact S.adj_symm h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (u | ⟨i, a⟩) h
    · exact S.loopless.irrefl u h
    · exact h rfl⟩

/-- Definitional unfolding of `PaperLib.SimpleGraph.templateGraph`. -/
theorem templateGraph_def {r s : ℕ} (S : SimpleGraph (Fin s)) (R : Fin s → Fin r → Bool)
    (q : Fin r → ℕ) :
    (templateGraph S R q).Adj = fun x y ↦
      match x, y with
      | .inl u, .inl v => S.Adj u v
      | .inl u, .inr a => R u a.1 = true
      | .inr a, .inl u => R u a.1 = true
      | .inr a, .inr b => a.1 ≠ b.1 :=
  rfl

/-- Characterization of adjacency in `PaperLib.SimpleGraph.templateGraph`. -/
theorem templateGraph_adj {r s : ℕ} (S : SimpleGraph (Fin s)) (R : Fin s → Fin r → Bool)
    (q : Fin r → ℕ) (x y : Fin s ⊕ Σ i : Fin r, Fin (q i)) :
    (templateGraph S R q).Adj x y ↔
      match x, y with
      | .inl u, .inl v => S.Adj u v
      | .inl u, .inr a => R u a.1 = true
      | .inr a, .inl u => R u a.1 = true
      | .inr a, .inr b => a.1 ≠ b.1 :=
  Iff.rfl

/-- Adjacency between two exceptional vertices in `PaperLib.SimpleGraph.templateGraph`. -/
@[simp, grind =]
theorem templateGraph_adj_inl_inl {r s : ℕ} (S : SimpleGraph (Fin s)) (R : Fin s → Fin r → Bool)
    (q : Fin r → ℕ) (u v : Fin s) :
    (templateGraph S R q).Adj (.inl u) (.inl v) ↔ S.Adj u v :=
  Iff.rfl

/-- Adjacency between an exceptional vertex and a core vertex in
`PaperLib.SimpleGraph.templateGraph`. -/
@[simp, grind =]
theorem templateGraph_adj_inl_inr {r s : ℕ} (S : SimpleGraph (Fin s)) (R : Fin s → Fin r → Bool)
    (q : Fin r → ℕ) (u : Fin s) (a : Σ i : Fin r, Fin (q i)) :
    (templateGraph S R q).Adj (.inl u) (.inr a) ↔ R u a.1 = true :=
  Iff.rfl

/-- Adjacency between a core vertex and an exceptional vertex in
`PaperLib.SimpleGraph.templateGraph`. -/
@[simp, grind =]
theorem templateGraph_adj_inr_inl {r s : ℕ} (S : SimpleGraph (Fin s)) (R : Fin s → Fin r → Bool)
    (q : Fin r → ℕ) (a : Σ i : Fin r, Fin (q i)) (u : Fin s) :
    (templateGraph S R q).Adj (.inr a) (.inl u) ↔ R u a.1 = true :=
  Iff.rfl

/-- Adjacency between two core vertices in `PaperLib.SimpleGraph.templateGraph`. -/
@[simp, grind =]
theorem templateGraph_adj_inr_inr {r s : ℕ} (S : SimpleGraph (Fin s)) (R : Fin s → Fin r → Bool)
    (q : Fin r → ℕ) (a b : Σ i : Fin r, Fin (q i)) :
    (templateGraph S R q).Adj (.inr a) (.inr b) ↔ a.1 ≠ b.1 :=
  Iff.rfl

/-- Decidable adjacency instance for `PaperLib.SimpleGraph.templateGraph`. -/
instance instDecidableRelTemplateGraphAdj {r s : ℕ} (S : SimpleGraph (Fin s)) [DecidableRel S.Adj]
    (R : Fin s → Fin r → Bool) (q : Fin r → ℕ) :
    DecidableRel (templateGraph S R q).Adj
  | .inl u, .inl v => decidable_of_iff (S.Adj u v) (templateGraph_adj_inl_inl S R q u v).symm
  | .inl u, .inr a =>
      decidable_of_iff (R u a.1 = true) (templateGraph_adj_inl_inr S R q u a).symm
  | .inr a, .inl u =>
      decidable_of_iff (R u a.1 = true) (templateGraph_adj_inr_inl S R q a u).symm
  | .inr a, .inr b => decidable_of_iff (a.1 ≠ b.1) (templateGraph_adj_inr_inr S R q a b).symm

/-- Number of core parts `i : Fin r` complete to an exceptional vertex `v : Fin s`. -/
@[expose] def templateDeg {r s : ℕ} (R : Fin s → Fin r → Bool) (v : Fin s) : ℕ :=
  (Finset.univ.filter fun i ↦ R v i = true).card

/-- Definitional unfolding of `PaperLib.SimpleGraph.templateDeg`. -/
theorem templateDeg_def {r s : ℕ} (R : Fin s → Fin r → Bool) (v : Fin s) :
    templateDeg R v = (Finset.univ.filter fun i ↦ R v i = true).card :=
  rfl

/-- Every exceptional vertex has template degree at most the number of core parts `r`. -/
theorem templateDeg_le {r s : ℕ} (R : Fin s → Fin r → Bool) (v : Fin s) :
    templateDeg R v ≤ r := by
  simpa [templateDeg_def] using (Finset.card_filter_le (Finset.univ : Finset (Fin r)) _)

/-- Degree of an exceptional vertex `.inl u` in
`PaperLib.SimpleGraph.templateGraph S R q`. -/
theorem degree_templateGraph_inl {r s : ℕ} (S : SimpleGraph (Fin s)) [DecidableRel S.Adj]
    (R : Fin s → Fin r → Bool) (q : Fin r → ℕ) (u : Fin s) :
    (templateGraph S R q).degree (.inl u) =
      S.degree u + ∑ i : Fin r, if R u i = true then q i else 0 := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter,
    Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [templateGraph_adj_inl_inl, templateGraph_adj_inl_inr]
  rw [← Finset.card_filter, ← neighborFinset_eq_filter, card_neighborFinset_eq_degree]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.sum_const, smul_eq_mul]

/-- Degree of a core vertex `.inr a` in `PaperLib.SimpleGraph.templateGraph S R q`. -/
theorem degree_templateGraph_inr {r s : ℕ} (S : SimpleGraph (Fin s)) [DecidableRel S.Adj]
    (R : Fin s → Fin r → Bool) (q : Fin r → ℕ) (a : Σ i : Fin r, Fin (q i)) :
    (templateGraph S R q).degree (.inr a) =
      (Finset.univ.filter fun u : Fin s ↦ R u a.1 = true).card +
        ∑ j : Fin r, if a.1 ≠ j then q j else 0 := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter,
    Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [templateGraph_adj_inr_inl, templateGraph_adj_inr_inr, Finset.card_filter]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Finset.sum_const, smul_eq_mul]

private lemma sum_ite_ne_eq_two_mul_sum_Ioi {r : ℕ} (q : Fin r → ℕ) :
    (∑ i : Fin r, ∑ j : Fin r, if i ≠ j then q i * q j else 0) =
      2 * ∑ i : Fin r, ∑ j ∈ Finset.Ioi i, q i * q j := by
  have hsplit : ∀ i j : Fin r, (if i ≠ j then q i * q j else 0) =
      (if i < j then q i * q j else 0) + (if j < i then q i * q j else 0) := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij.ne, hij, hij.not_gt]
    · simp
    · simp [hij.ne.symm, hij, hij.not_gt]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin r, ∑ j : Fin r, if j < i then q i * q j else 0) =
      ∑ i : Fin r, ∑ j : Fin r, if i < j then q i * q j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp [mul_comm]
  rw [hswap, ← two_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl

private lemma sq_sum_eq_sum_sq_add_two_mul_sum_Ioi {r : ℕ} (q : Fin r → ℕ) :
    (∑ i : Fin r, q i) ^ 2 =
      (∑ i : Fin r, q i ^ 2) + 2 * ∑ i : Fin r, ∑ j ∈ Finset.Ioi i, q i * q j := by
  have hprod : (∑ i : Fin r, q i) ^ 2 = ∑ i : Fin r, ∑ j : Fin r, q i * q j := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
  have hsplit : ∀ i j : Fin r,
      q i * q j = (if i = j then q i * q j else 0) + (if i ≠ j then q i * q j else 0) :=
    fun i j ↦ by by_cases hij : i = j <;> simp [hij]
  calc
    (∑ i : Fin r, q i) ^ 2 = ∑ i : Fin r, ∑ j : Fin r, q i * q j := hprod
    _ = ∑ i : Fin r, ∑ j : Fin r,
          ((if i = j then q i * q j else 0) + (if i ≠ j then q i * q j else 0)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
    _ = (∑ i : Fin r, ∑ j : Fin r, if i = j then q i * q j else 0) +
          ∑ i : Fin r, ∑ j : Fin r, if i ≠ j then q i * q j else 0 := by
        simp only [Finset.sum_add_distrib]
    _ = (∑ i : Fin r, q i ^ 2) + 2 * ∑ i : Fin r, ∑ j ∈ Finset.Ioi i, q i * q j := by
        rw [sum_ite_ne_eq_two_mul_sum_Ioi]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]

/-- Exact edge count of `PaperLib.SimpleGraph.templateGraph S R q`. -/
theorem card_edgeFinset_templateGraph {r s : ℕ} (S : SimpleGraph (Fin s)) [DecidableRel S.Adj]
    (R : Fin s → Fin r → Bool) (q : Fin r → ℕ) :
    (templateGraph S R q).edgeFinset.card =
      S.edgeFinset.card +
        (∑ u : Fin s, ∑ i : Fin r, if R u i = true then q i else 0) +
        ∑ i : Fin r, ∑ j ∈ Finset.Ioi i, q i * q j := by
  apply Nat.eq_of_mul_eq_mul_left zero_lt_two
  rw [← sum_degrees_eq_twice_card_edges, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp_rw [degree_templateGraph_inl, degree_templateGraph_inr, Finset.sum_add_distrib]
  have hsigma1 : (∑ x : Fin r, ∑ _a : Fin (q x),
      (Finset.univ.filter fun u : Fin s ↦ R u x = true).card) =
      ∑ x : Fin r, q x * (Finset.univ.filter fun u : Fin s ↦ R u x = true).card :=
    Finset.sum_congr rfl fun x _ ↦ by simp [Finset.sum_const, smul_eq_mul]
  have hsigma2 : (∑ x : Fin r, ∑ _a : Fin (q x), ∑ j : Fin r, if x ≠ j then q j else 0) =
      ∑ x : Fin r, q x * ∑ j : Fin r, if x ≠ j then q j else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by simp [Finset.sum_const, smul_eq_mul]
  rw [hsigma1, hsigma2, sum_degrees_eq_twice_card_edges]
  have hcross : (∑ i : Fin r, q i * (Finset.univ.filter fun u : Fin s ↦ R u i = true).card) =
      ∑ u : Fin s, ∑ i : Fin r, if R u i = true then q i else 0 := by
    simp_rw [Finset.card_filter, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have hcore : (∑ i : Fin r, q i * ∑ j : Fin r, if i ≠ j then q j else 0) =
      2 * ∑ i : Fin r, ∑ j ∈ Finset.Ioi i, q i * q j := by
    rw [← sum_ite_ne_eq_two_mul_sum_Ioi]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  rw [hcross, hcore]
  ring

/-- Doubled exact edge count of `PaperLib.SimpleGraph.templateGraph S R q`, expressing the core
contribution as `(∑ i, q i) ^ 2 - ∑ i, q i ^ 2`. -/
theorem two_mul_card_edgeFinset_templateGraph {r s : ℕ} (S : SimpleGraph (Fin s))
    [DecidableRel S.Adj] (R : Fin s → Fin r → Bool) (q : Fin r → ℕ) :
    2 * (templateGraph S R q).edgeFinset.card =
      2 * S.edgeFinset.card +
        2 * (∑ u : Fin s, ∑ i : Fin r, if R u i = true then q i else 0) +
        ((∑ i : Fin r, q i) ^ 2 - ∑ i : Fin r, q i ^ 2) := by
  have hcard := congrArg (2 * ·) (card_edgeFinset_templateGraph S R q)
  have hsq := sq_sum_eq_sum_sq_add_two_mul_sum_Ioi q
  omega

end TemplateGraph

/-! ### 2. Matrix Action and Rough Spectral Bounds -/

section SpectralBounds

private lemma mulVec_templateGraph_inl {r s : ℕ} (S : SimpleGraph (Fin s)) [DecidableRel S.Adj]
    (R : Fin s → Fin r → Bool) (q : Fin r → ℕ)
    (w : (Fin s ⊕ Σ i : Fin r, Fin (q i)) → ℝ) (u : Fin s) :
    ((templateGraph S R q).adjMatrix ℝ *ᵥ w) (.inl u) =
      (S.adjMatrix ℝ *ᵥ fun v ↦ w (.inl v)) u +
        ∑ i : Fin r, if R u i = true then ∑ a : Fin (q i), w (.inr ⟨i, a⟩) else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma,
    adjMatrix_apply, templateGraph_adj_inl_inl, templateGraph_adj_inl_inr]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

private lemma mulVec_templateGraph_inr {r s : ℕ} (S : SimpleGraph (Fin s)) [DecidableRel S.Adj]
    (R : Fin s → Fin r → Bool) (q : Fin r → ℕ)
    (w : (Fin s ⊕ Σ i : Fin r, Fin (q i)) → ℝ) (i : Fin r) (a : Fin (q i)) :
    ((templateGraph S R q).adjMatrix ℝ *ᵥ w) (.inr ⟨i, a⟩) =
      (∑ u : Fin s, if R u i = true then w (.inl u) else 0) +
        ∑ j : Fin r, if i ≠ j then ∑ b : Fin (q j), w (.inr ⟨j, b⟩) else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma,
    adjMatrix_apply, templateGraph_adj_inr_inl, templateGraph_adj_inr_inr]
  congr 1
  · exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp
  · exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

private lemma sum_eq_single_add_sum_ite_ne {r : ℕ} (f : Fin r → ℝ) (i : Fin r) :
    (∑ j : Fin r, f j) = f i + ∑ j : Fin r, if i ≠ j then f j else 0 := by
  have hsplit : (∑ j : Fin r, f j) =
      ∑ j : Fin r, ((if i = j then f j else 0) + if i ≠ j then f j else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by by_cases hij : i = j <;> simp [hij]
  rw [hsplit, Finset.sum_add_distrib]; simp

private lemma sum_sq_eq_div_add_sum_sub_sq {r : ℕ} (hr : 1 ≤ r) (q : Fin r → ℕ) :
    (∑ i : Fin r, (q i : ℝ) ^ 2) =
      (∑ i : Fin r, (q i : ℝ)) ^ 2 / r +
        ∑ i : Fin r, ((q i : ℝ) - (∑ j : Fin r, (q j : ℝ)) / r) ^ 2 := by
  set N : ℝ := ∑ i : Fin r, (q i : ℝ)
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hexp : ∀ i : Fin r,
      ((q i : ℝ) - N / r) ^ 2 = (q i : ℝ) ^ 2 - 2 * (N / r) * (q i : ℝ) + (N / r) ^ 2 :=
    fun i ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change ∑ i : Fin r, (q i : ℝ) ^ 2 =
    N ^ 2 / r + (∑ i : Fin r, (q i : ℝ) ^ 2 - 2 * (N / r) * N + r * (N / r) ^ 2)
  field_simp; ring

private lemma sum_sub_div_sq_le {r C : ℕ} {q : Fin r → ℕ} {N : ℝ}
    (hbal : ∀ i : Fin r, |(q i : ℝ) - N / r| ≤ C) :
    ∑ i : Fin r, ((q i : ℝ) - N / r) ^ 2 ≤ r * (C : ℝ) ^ 2 := by
  calc
    ∑ i : Fin r, ((q i : ℝ) - N / r) ^ 2 ≤ ∑ _i : Fin r, (C : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg ((q i : ℝ) - N / r)]) (hbal i)
    _ = r * (C : ℝ) ^ 2 := by simp

private lemma templateDeg_eq_sum_ite {r s : ℕ} (R : Fin s → Fin r → Bool) (v : Fin s) :
    (templateDeg R v : ℝ) = ∑ i : Fin r, if R v i = true then (1 : ℝ) else 0 := by
  simp only [templateDeg_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

private lemma templateDeg_div_le_two {r s : ℕ} (hr : 2 ≤ r) (R : Fin s → Fin r → Bool)
    (v : Fin s) : (templateDeg R v : ℝ) / ((r : ℝ) - 1) ≤ 2 := by
  have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hle : (templateDeg R v : ℝ) ≤ r := by exact_mod_cast templateDeg_le R v
  rw [div_le_iff₀ hr1_pos]; linarith

private lemma sum_ite_sub_div_abs_le {r s C : ℕ} (R : Fin s → Fin r → Bool) {q : Fin r → ℕ}
    {N : ℝ} (hbal : ∀ i : Fin r, |(q i : ℝ) - N / r| ≤ C) (v : Fin s) :
    |∑ i : Fin r, if R v i = true then (q i : ℝ) - N / r else 0| ≤ r * C := by
  calc
    |∑ i : Fin r, if R v i = true then (q i : ℝ) - N / r else 0|
      ≤ ∑ i : Fin r, |if R v i = true then (q i : ℝ) - N / r else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin r, (C : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact hbal i; simp]
    _ = r * C := by simp

private lemma sub_le_adjSpectralRadius_templateGraph {r s : ℕ} (hr : 2 ≤ r)
    (S : SimpleGraph (Fin s)) [DecidableRel S.Adj] (R : Fin s → Fin r → Bool)
    (q : Fin r → ℕ) (hN : 0 < ∑ i : Fin r, q i) :
    (1 - 1 / (r : ℝ)) * (∑ i : Fin r, (q i : ℝ)) -
        (∑ i : Fin r, ((q i : ℝ) - (∑ j : Fin r, (q j : ℝ)) / r) ^ 2) /
          (∑ i : Fin r, (q i : ℝ)) ≤
      (templateGraph S R q).adjSpectralRadius := by
  set N : ℝ := ∑ i : Fin r, (q i : ℝ)
  have hN_pos : 0 < N := by simpa [N] using (Nat.cast_pos (α := ℝ)).mpr hN
  have hi0 : ∃ i₀ : Fin r, 0 < q i₀ := by
    by_contra hno; push Not at hno
    have h0 : ∑ i : Fin r, q i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hno i)
    omega
  obtain ⟨i₀, hi₀⟩ := hi0
  let c : (Fin s ⊕ Σ i : Fin r, Fin (q i)) → ℝ := Sum.elim 0 (fun _ ↦ 1)
  have hc_ne : c ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 (Sum.inr ⟨i₀, ⟨0, hi₀⟩⟩); simp [c] at hval
  have hcc : c ⬝ᵥ c = N := by simp [c, dotProduct, Fintype.sum_sum_type, N]
  have hcAc : c ⬝ᵥ ((templateGraph S R q).adjMatrix ℝ *ᵥ c) =
      N ^ 2 - ∑ i : Fin r, (q i : ℝ) ^ 2 := by
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, c, Sum.elim_inl,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Sum.elim_inr, one_mul]
    have hterm : ∀ i : Fin r, ∀ a : Fin (q i),
        ((templateGraph S R q).adjMatrix ℝ *ᵥ c) (.inr ⟨i, a⟩) = N - (q i : ℝ) := fun i a ↦ by
      rw [mulVec_templateGraph_inr]
      simp only [c, Sum.elim_inl, Pi.zero_apply, ite_self, Finset.sum_const_zero, zero_add,
        Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      linarith [sum_eq_single_add_sum_ite_ne (fun j : Fin r ↦ (q j : ℝ)) i,
        show N = ∑ j : Fin r, (q j : ℝ) from rfl]
    calc
      ∑ i : Fin r, ∑ a : Fin (q i), ((templateGraph S R q).adjMatrix ℝ *ᵥ c) (.inr ⟨i, a⟩)
        = ∑ i : Fin r, ∑ _a : Fin (q i), (N - (q i : ℝ)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ hterm i a
      _ = ∑ i : Fin r, ((q i : ℝ) * N - (q i : ℝ) ^ 2) := Finset.sum_congr rfl fun i _ ↦ by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ = N ^ 2 - ∑ i : Fin r, (q i : ℝ) ^ 2 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]; simp [N, sq]
  refine (templateGraph S R q).le_adjSpectralRadius_of_dotProduct_mulVec hc_ne ?_
  rw [hcc, hcAc, sum_sq_eq_div_add_sum_sub_sq (by omega : 1 ≤ r) q]
  change ((1 - 1 / (r : ℝ)) * N - (∑ i : Fin r, ((q i : ℝ) - N / r) ^ 2) / N) * N ≤
    N ^ 2 - (N ^ 2 / r + ∑ i : Fin r, ((q i : ℝ) - N / r) ^ 2)
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  field_simp [hN_pos.ne', hr0]; linarith

private lemma adjSpectralRadius_templateGraph_le {r s C : ℕ} (hr : 2 ≤ r) (hs : s ≤ C)
    (S : SimpleGraph (Fin s)) [DecidableRel S.Adj] (R : Fin s → Fin r → Bool)
    (q : Fin r → ℕ) (hN : 0 < ∑ i : Fin r, q i)
    (hbal : ∀ i : Fin r, |(q i : ℝ) - (∑ j : Fin r, (q j : ℝ)) / r| ≤ C) :
    (templateGraph S R q).adjSpectralRadius ≤
      (1 - 1 / (r : ℝ)) * (∑ i : Fin r, (q i : ℝ)) + 3 * C := by
  have hi0 : ∃ i₀ : Fin r, 0 < q i₀ := by
    by_contra hno; push Not at hno
    have h0 : ∑ i : Fin r, q i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hno i)
    omega
  obtain ⟨i₀, hi₀⟩ := hi0
  have hne_V : Nonempty (Fin s ⊕ Σ i : Fin r, Fin (q i)) := ⟨.inr ⟨i₀, ⟨0, hi₀⟩⟩⟩
  obtain ⟨x, hx_nn, hx_unit, hx_eig⟩ :=
    (templateGraph S R q).exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx_unit
  set α : ℝ := 1 - 1 / (r : ℝ)
  have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hα_ge : (1 : ℝ) / 2 ≤ α := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hr_ge; linarith
  have hα_pos : 0 < α := by linarith
  have hα_inv_le : α⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hα_pos).mpr (by linarith)
  set N : ℝ := ∑ i : Fin r, (q i : ℝ)
  set M : ℝ := α * N + C + C * α⁻¹
  let v : (Fin s ⊕ Σ i : Fin r, Fin (q i)) → ℝ := Sum.elim (fun _ ↦ α⁻¹) (fun _ ↦ 1)
  have hv_pos : ∀ w, 0 < v w := by
    rintro (_ | ⟨_, _⟩); exacts [inv_pos.mpr hα_pos, zero_lt_one]
  have hs_le : (s : ℝ) ≤ C := by exact_mod_cast hs
  have hAv_le : (templateGraph S R q).adjMatrix ℝ *ᵥ v ≤ M • v := by
    rintro (u | ⟨i, a⟩)
    · rw [mulVec_templateGraph_inl]
      have hS_le : (S.adjMatrix ℝ *ᵥ fun _ ↦ α⁻¹) u ≤ C * α⁻¹ := by
        change (S.adjMatrix ℝ *ᵥ Function.const _ α⁻¹) u ≤ C * α⁻¹
        rw [adjMatrix_mulVec_const_apply]
        have hdeg : (S.degree u : ℝ) ≤ C := by
          exact_mod_cast (S.degree_lt_card_verts u).le.trans (by simpa using hs)
        exact mul_le_mul_of_nonneg_right hdeg (inv_nonneg.mpr hα_pos.le)
      have hR_le : (∑ i : Fin r, if R u i = true then ∑ _a : Fin (q i), (1 : ℝ) else 0) ≤ N :=
        Finset.sum_le_sum fun i _ ↦ by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _]
      have hM_eq : (M • v) (.inl u) = N + C * α⁻¹ + C * α⁻¹ * α⁻¹ := by
        simp only [Pi.smul_apply, smul_eq_mul, v, Sum.elim_inl, M]
        have hα0 : α ≠ 0 := hα_pos.ne'; field_simp
      have hsq_nn : 0 ≤ C * α⁻¹ * α⁻¹ := by positivity
      simp only [v, Sum.elim_inl, Sum.elim_inr]; linarith
    · rw [mulVec_templateGraph_inr]
      have hS_le : (∑ u : Fin s, if R u i = true then α⁻¹ else 0) ≤ C * α⁻¹ := by
        calc
          ∑ u : Fin s, (if R u i = true then α⁻¹ else 0) ≤ ∑ _u : Fin s, α⁻¹ :=
            Finset.sum_le_sum fun u _ ↦ by
              split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr hα_pos.le]
          _ = (s : ℝ) * α⁻¹ := by simp
          _ ≤ C * α⁻¹ := mul_le_mul_of_nonneg_right hs_le (inv_nonneg.mpr hα_pos.le)
      have hcore_eq : (∑ j : Fin r, if i ≠ j then ∑ _b : Fin (q j), (1 : ℝ) else 0) =
          N - (q i : ℝ) := by
        have hsum_split := sum_eq_single_add_sum_ite_ne (fun j : Fin r ↦ (q j : ℝ)) i
        have hinner : ∀ j : Fin r,
            (if i ≠ j then ∑ _b : Fin (q j), (1 : ℝ) else 0) =
              if i ≠ j then (q j : ℝ) else 0 := fun j ↦ by split_ifs <;> simp
        simp_rw [hinner]; linarith [show N = ∑ j : Fin r, (q j : ℝ) from rfl]
      have hqi_ge : N / r - C ≤ (q i : ℝ) := by linarith [(abs_le.mp (hbal i)).1]
      have hN_sub_qi : N - (q i : ℝ) ≤ α * N + C := by
        have hαN : α * N = N - N / r := by dsimp [α]; ring
        linarith
      simp only [v, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, mul_one, M]; linarith
  have hA_nn : ∀ w₁ w₂, 0 ≤ (templateGraph S R q).adjMatrix ℝ w₁ w₂ := fun w₁ w₂ ↦ by
    simp only [adjMatrix_apply]; split_ifs <;> norm_num
  have hle_M := Matrix.le_of_smul_le_mulVec hA_nn hv_pos hAv_le hx_nn hx_ne hx_eig.ge
  have hC_inv_le : (C : ℝ) * α⁻¹ ≤ 2 * C := by
    calc
      (C : ℝ) * α⁻¹ ≤ (C : ℝ) * 2 := mul_le_mul_of_nonneg_left hα_inv_le (Nat.cast_nonneg C)
      _ = 2 * (C : ℝ) := mul_comm _ _
  linarith

end SpectralBounds

/-! ### 3. Perron Eigenvector Reduction and First-Order Expansion -/

section AsymptoticExpansion

private lemma templateGraph_core_weight_pos {r s C : ℕ} (hs : s ≤ C)
    (S : SimpleGraph (Fin s)) [DecidableRel S.Adj] (R : Fin s → Fin r → Bool)
    (q : Fin r → ℕ) (hq_pos : ∀ i : Fin r, 0 < q i) {lam : ℝ} (hlam_gt_C : (C : ℝ) < lam)
    {x : (Fin s ⊕ Σ i : Fin r, Fin (q i)) → ℝ} (hx_nn : ∀ w, 0 ≤ x w) (hx_unit : x ⬝ᵥ x = 1)
    (hx_eig : (templateGraph S R q).adjMatrix ℝ *ᵥ x = lam • x)
    (hx_const : ∀ (i : Fin r) (a : Fin (q i)),
      x (.inr ⟨i, a⟩) = x (.inr ⟨i, ⟨0, hq_pos i⟩⟩)) :
    0 < ∑ i : Fin r, (q i : ℝ) * x (.inr ⟨i, ⟨0, hq_pos i⟩⟩) := by
  let y0 : Fin r → ℝ := fun i ↦ x (.inr ⟨i, ⟨0, hq_pos i⟩⟩)
  have hy0_nn : ∀ i : Fin r, 0 ≤ y0 i := fun i ↦ hx_nn (.inr ⟨i, ⟨0, hq_pos i⟩⟩)
  have hT_nn : 0 ≤ ∑ i : Fin r, (q i : ℝ) * y0 i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hy0_nn i)
  by_contra hle
  have hterm0 : ∀ i ∈ (Finset.univ : Finset (Fin r)), (q i : ℝ) * y0 i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hy0_nn i)).mp (le_antisymm (not_lt.mp hle) hT_nn)
  have hxinr_zero : ∀ i : Fin r, ∀ a : Fin (q i), x (.inr ⟨i, a⟩) = 0 := fun i a ↦ by
    have hy0_zero : x (.inr ⟨i, ⟨0, hq_pos i⟩⟩) = 0 :=
      (mul_eq_zero.mp (hterm0 i (Finset.mem_univ i))).resolve_left
        (Nat.cast_ne_zero.mpr (hq_pos i).ne')
    rw [hx_const i a, hy0_zero]
  let z0 : Fin s → ℝ := fun u ↦ x (.inl u)
  have hz0_dot : z0 ⬝ᵥ z0 = 1 := by
    have hdot := hx_unit
    simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma] at hdot
    have h0 : ∑ i : Fin r, ∑ a : Fin (q i), x (.inr ⟨i, a⟩) * x (.inr ⟨i, a⟩) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hxinr_zero i a]
    rw [h0, add_zero] at hdot; exact hdot
  have hz0_ne : z0 ≠ 0 := fun h0 ↦ by simp [h0] at hz0_dot
  have hs_pos : 0 < s := by
    by_contra hs0
    have hs_eq0 : s = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hs0)
    subst hs_eq0; exact hz0_ne (funext fun u ↦ Fin.elim0 u)
  have : Nonempty (Fin s) := ⟨⟨0, hs_pos⟩⟩
  obtain ⟨u₀, -, hu₀_max⟩ := Finset.exists_max_image Finset.univ z0 Finset.univ_nonempty
  have hu₀_pos : 0 < z0 u₀ := by
    by_contra hle0
    exact hz0_ne (funext fun u ↦ le_antisymm
      ((hu₀_max u (Finset.mem_univ u)).trans (not_lt.mp hle0)) (hx_nn (.inl u)))
  have heig_u₀ := congrFun hx_eig (.inl u₀)
  simp only [Pi.smul_apply, smul_eq_mul] at heig_u₀
  rw [mulVec_templateGraph_inl] at heig_u₀
  have hzero_inr : (∑ i : Fin r, if R u₀ i = true then
      ∑ a : Fin (q i), x (.inr ⟨i, a⟩) else 0) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      split_ifs <;> [exact Finset.sum_eq_zero fun a _ ↦ hxinr_zero i a; rfl]
  rw [hzero_inr, add_zero] at heig_u₀
  have hS_le : (S.adjMatrix ℝ *ᵥ z0) u₀ ≤ (C : ℝ) * z0 u₀ := by
    rw [adjMatrix_mulVec_apply]
    calc
      ∑ v ∈ S.neighborFinset u₀, z0 v ≤ ∑ _v ∈ S.neighborFinset u₀, z0 u₀ :=
        Finset.sum_le_sum fun v _ ↦ hu₀_max v (Finset.mem_univ v)
      _ = (S.degree u₀ : ℝ) * z0 u₀ := by
        rw [Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree]
      _ ≤ (C : ℝ) * z0 u₀ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (S.degree_lt_card_verts u₀).le.trans (by simpa using hs))
        hu₀_pos.le
  linarith [le_of_mul_le_mul_right (heig_u₀.symm ▸ hS_le) hu₀_pos]

private lemma exists_rescaled_template_eigenvector {r s C : ℕ} (hr : 2 ≤ r) (hs : s ≤ C)
    (S : SimpleGraph (Fin s)) [DecidableRel S.Adj] (R : Fin s → Fin r → Bool)
    (q : Fin r → ℕ)
    (hN_ge : 2 * r * (C + 1) + r * C ^ 2 + 8 * C + 4 ≤ ∑ i : Fin r, q i)
    (hbal : ∀ i : Fin r, |(q i : ℝ) - (∑ j : Fin r, (q j : ℝ)) / r| ≤ C) :
    let lam := (templateGraph S R q).adjSpectralRadius
    let N : ℝ := ∑ i : Fin r, (q i : ℝ)
    ∃ (y : Fin r → ℝ) (z : Fin s → ℝ),
      (∀ i : Fin r, 0 ≤ y i) ∧ (∀ v : Fin s, 0 ≤ z v) ∧
      (∑ i : Fin r, (q i : ℝ) * y i = N) ∧
      (∀ i : Fin r, (lam + (q i : ℝ)) * y i =
        N + ∑ v : Fin s, if R v i = true then z v else 0) ∧
      (∀ v : Fin s, lam * z v =
        (S.adjMatrix ℝ *ᵥ z) v + ∑ i : Fin r, if R v i = true then (q i : ℝ) * y i else 0) := by
  intro lam N
  have hN_nat_pos : 0 < ∑ i : Fin r, q i := by omega
  have hN_pos : 0 < N := by simpa [N] using (Nat.cast_pos (α := ℝ)).mpr hN_nat_pos
  have hN_ge_real : (2 * r * (C + 1) + r * C ^ 2 + 8 * C + 4 : ℝ) ≤ N := by
    have hcast : ((2 * r * (C + 1) + r * C ^ 2 + 8 * C + 4 : ℕ) : ℝ) ≤
        ((∑ i : Fin r, q i : ℕ) : ℝ) := Nat.cast_le.mpr hN_ge
    push_cast at hcast; exact hcast
  have hr_pos : (0 : ℝ) < r := by positivity
  have hq_pos : ∀ i : Fin r, 0 < q i := fun i ↦ by
    have hb := (abs_le.mp (hbal i)).1
    have hNr : (C : ℝ) + 1 ≤ N / r := (le_div_iff₀ hr_pos).mpr <| by
      have h0 : (0 : ℝ) ≤ (r : ℝ) * (C : ℝ) ^ 2 + 8 * C + 4 := by positivity
      linarith [show (r : ℝ) * ((C : ℝ) + 1) ≤ N by nlinarith]
    exact_mod_cast show (0 : ℝ) < (q i : ℝ) by linarith
  have hne_V : Nonempty (Fin s ⊕ Σ i : Fin r, Fin (q i)) :=
    ⟨.inr ⟨⟨0, by omega⟩, ⟨0, hq_pos ⟨0, by omega⟩⟩⟩⟩
  obtain ⟨x, hx_nn, hx_unit, hx_eig⟩ :=
    (templateGraph S R q).exists_unit_nonneg_eigenvector_adjSpectralRadius
  have hlam_lo : (1 - 1 / (r : ℝ)) * N - 1 ≤ lam := by
    have hlow := sub_le_adjSpectralRadius_templateGraph hr S R q hN_nat_pos
    have hdiv_le : (∑ i : Fin r, ((q i : ℝ) - N / r) ^ 2) / N ≤ 1 := by
      rw [div_le_one hN_pos]
      have h0 : (0 : ℝ) ≤ 2 * (r : ℝ) * (C + 1) + 8 * C + 4 := by positivity
      exact (sum_sub_div_sq_le hbal).trans (by linarith)
    dsimp only [lam, N] at *; linarith
  have hα_ge : (1 : ℝ) / 2 ≤ 1 - 1 / (r : ℝ) := by
    have hr_ge : (2 : ℝ) ≤ r := by exact_mod_cast hr
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hr_ge; linarith
  have hlam_gt_C : (C : ℝ) < lam := by
    have hN_half := mul_le_mul_of_nonneg_right hα_ge hN_pos.le
    have h0 : (0 : ℝ) ≤ 2 * (r : ℝ) * (C + 1) + r * C ^ 2 := by positivity
    linarith
  have hlam_pos : 0 < lam := lt_of_le_of_lt (Nat.cast_nonneg C) hlam_gt_C
  let y0 : Fin r → ℝ := fun i ↦ x (.inr ⟨i, ⟨0, hq_pos i⟩⟩)
  have hx_const : ∀ (i : Fin r) (a : Fin (q i)), x (.inr ⟨i, a⟩) = y0 i := fun i a ↦ by
    have h1 := congrFun hx_eig (.inr ⟨i, a⟩)
    have h2 := congrFun hx_eig (.inr ⟨i, ⟨0, hq_pos i⟩⟩)
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [mulVec_templateGraph_inr] at h1 h2
    exact mul_left_cancel₀ hlam_pos.ne' (by dsimp only [y0]; linarith)
  set T : ℝ := ∑ i : Fin r, (q i : ℝ) * y0 i
  have hy0_nn : ∀ i : Fin r, 0 ≤ y0 i := fun i ↦ hx_nn (.inr ⟨i, ⟨0, hq_pos i⟩⟩)
  have hT_pos : 0 < T :=
    templateGraph_core_weight_pos hs S R q hq_pos hlam_gt_C hx_nn hx_unit hx_eig hx_const
  let scale : ℝ := N / T
  have hscale_nn : 0 ≤ scale := div_nonneg hN_pos.le hT_pos.le
  let y : Fin r → ℝ := fun i ↦ scale * y0 i
  let z : Fin s → ℝ := fun v ↦ scale * x (.inl v)
  refine ⟨y, z, fun i ↦ mul_nonneg hscale_nn (hy0_nn i),
    fun v ↦ mul_nonneg hscale_nn (hx_nn (.inl v)), ?_, ?_, ?_⟩
  · have hsum : (∑ i : Fin r, (q i : ℝ) * (scale * y0 i)) = scale * T := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    change ∑ i : Fin r, (q i : ℝ) * (scale * y0 i) = N
    rw [hsum]; exact div_mul_cancel₀ N hT_pos.ne'
  · intro i
    have heig_i := congrFun hx_eig (.inr ⟨i, ⟨0, hq_pos i⟩⟩)
    simp only [Pi.smul_apply, smul_eq_mul] at heig_i
    rw [mulVec_templateGraph_inr] at heig_i
    have hinner : ∀ j : Fin r, (if i ≠ j then ∑ b : Fin (q j), x (.inr ⟨j, b⟩) else 0) =
        if i ≠ j then (q j : ℝ) * y0 j else 0 := fun j ↦ by
      split_ifs <;> [simp [hx_const j, Finset.sum_const, nsmul_eq_mul]; rfl]
    simp_rw [hinner] at heig_i
    have hsum_erase : (∑ j : Fin r, if i ≠ j then (q j : ℝ) * y0 j else 0) =
        T - (q i : ℝ) * y0 i := by
      linarith [sum_eq_single_add_sum_ite_ne (fun j : Fin r ↦ (q j : ℝ) * y0 j) i,
        show T = ∑ j : Fin r, (q j : ℝ) * y0 j from rfl]
    rw [hsum_erase] at heig_i
    have hsum_z : (scale * ∑ u : Fin s, if R u i = true then x (.inl u) else 0) =
        ∑ v : Fin s, if R v i = true then z v else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp [z]
    have hscale_T : scale * T = N := div_mul_cancel₀ N hT_pos.ne'
    have h1 : (lam + (q i : ℝ)) * y0 i = T + ∑ u : Fin s, if R u i = true then x (.inl u) else 0 :=
      by dsimp only [y0] at *; linarith
    calc
      (lam + (q i : ℝ)) * y i = scale * ((lam + (q i : ℝ)) * y0 i) := by dsimp [y]; ring
      _ = scale * (T + ∑ u : Fin s, if R u i = true then x (.inl u) else 0) := by rw [h1]
      _ = N + ∑ v : Fin s, if R v i = true then z v else 0 := by rw [mul_add, hscale_T, hsum_z]
  · intro v
    have heig_v := congrFun hx_eig (.inl v)
    simp only [Pi.smul_apply, smul_eq_mul] at heig_v
    rw [mulVec_templateGraph_inl] at heig_v
    have hinner : ∀ i : Fin r, (if R v i = true then ∑ a : Fin (q i), x (.inr ⟨i, a⟩) else 0) =
        if R v i = true then (q i : ℝ) * y0 i else 0 := fun i ↦ by
      split_ifs <;> [simp [hx_const i, Finset.sum_const, nsmul_eq_mul]; rfl]
    simp_rw [hinner] at heig_v
    have hS_scale : (S.adjMatrix ℝ *ᵥ z) v =
        scale * (S.adjMatrix ℝ *ᵥ fun u ↦ x (.inl u)) v := by
      have : z = scale • fun u ↦ x (.inl u) := rfl
      rw [this, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hR_scale : (∑ i : Fin r, if R v i = true then (q i : ℝ) * y i else 0) =
        scale * ∑ i : Fin r, if R v i = true then (q i : ℝ) * y0 i else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp [y, mul_left_comm]
    calc
      lam * z v = scale * (lam * x (.inl v)) := by dsimp [z]; ring
      _ = scale * ((S.adjMatrix ℝ *ᵥ fun u ↦ x (.inl u)) v +
            ∑ i : Fin r, if R v i = true then (q i : ℝ) * y0 i else 0) := by rw [← heig_v]
      _ = (S.adjMatrix ℝ *ᵥ z) v + ∑ i : Fin r, if R v i = true then (q i : ℝ) * y i else 0 := by
          rw [mul_add, hS_scale, hR_scale]

private lemma sum_z_le_of_template_eigenvector {r s C : ℕ} (hs : s ≤ C)
    (S : SimpleGraph (Fin s)) [DecidableRel S.Adj] (R : Fin s → Fin r → Bool)
    (q : Fin r → ℕ) {lam : ℝ} (hlam_sub : (∑ i : Fin r, (q i : ℝ)) / 4 ≤ lam - C)
    {y : Fin r → ℝ} {z : Fin s → ℝ} (hy_nn : ∀ i, 0 ≤ y i) (hz_nn : ∀ v, 0 ≤ z v)
    (hy_norm : ∑ i : Fin r, (q i : ℝ) * y i = ∑ i : Fin r, (q i : ℝ))
    (hN_pos : 0 < ∑ i : Fin r, (q i : ℝ))
    (hP2 : ∀ v : Fin s, lam * z v =
      (S.adjMatrix ℝ *ᵥ z) v + ∑ i : Fin r, if R v i = true then (q i : ℝ) * y i else 0) :
    ∑ v : Fin s, z v ≤ 4 * C := by
  set N : ℝ := ∑ i : Fin r, (q i : ℝ)
  set Z : ℝ := ∑ v : Fin s, z v
  have hsum_P2 : lam * Z = (∑ v : Fin s, (S.adjMatrix ℝ *ᵥ z) v) +
      ∑ v : Fin s, ∑ i : Fin r, if R v i = true then (q i : ℝ) * y i else 0 := by
    rw [Finset.mul_sum]; simp_rw [hP2, Finset.sum_add_distrib]
  have hS_le : (∑ v : Fin s, (S.adjMatrix ℝ *ᵥ z) v) ≤ C * Z := by
    have hrow : ∑ v : Fin s, (S.adjMatrix ℝ *ᵥ z) v = ∑ u : Fin s, (S.degree u : ℝ) * z u := by
      simp only [Matrix.mulVec, dotProduct, adjMatrix_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hterm : ∀ v : Fin s, (if S.Adj v u then (1 : ℝ) else 0) * z u =
          if S.Adj u v then z u else 0 := fun v ↦ by
        by_cases h : S.Adj u v
        · simp [h, S.adj_symm h]
        · have h' : ¬ S.Adj v u := fun hvu ↦ h (S.adj_symm hvu)
          simp [h, h']
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        ← neighborFinset_eq_filter, card_neighborFinset_eq_degree]
    rw [hrow, Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right
      (by exact_mod_cast (S.degree_lt_card_verts u).le.trans (by simpa using hs)) (hz_nn u)
  have hR_le :
      (∑ v : Fin s, ∑ i : Fin r, if R v i = true then (q i : ℝ) * y i else 0) ≤ C * N := by
    have hle_N : ∀ v : Fin s, (∑ i : Fin r, if R v i = true then (q i : ℝ) * y i else 0) ≤ N :=
      fun v ↦ hy_norm ▸ Finset.sum_le_sum fun i _ ↦ by
        split_ifs <;> [exact le_rfl; exact mul_nonneg (Nat.cast_nonneg _) (hy_nn i)]
    calc
      ∑ v : Fin s, ∑ i : Fin r, (if R v i = true then (q i : ℝ) * y i else 0)
        ≤ ∑ _v : Fin s, N := Finset.sum_le_sum fun v _ ↦ hle_N v
      _ = (s : ℝ) * N := by simp
      _ ≤ (C : ℝ) * N := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hN_pos.le
  have hZ_nn : 0 ≤ Z := Finset.sum_nonneg fun v _ ↦ hz_nn v
  have hmul := mul_le_mul_of_nonneg_right hlam_sub hZ_nn
  nlinarith

private lemma abs_y_sub_one_le_of_template_eigenvector {r s C : ℕ}
    (R : Fin s → Fin r → Bool) (q : Fin r → ℕ) {lam : ℝ} {y : Fin r → ℝ} {z : Fin s → ℝ}
    (hz_nn : ∀ v, 0 ≤ z v) (hZ_le : ∑ v : Fin s, z v ≤ 4 * C) (i : Fin r)
    (hlam_q_lo : (∑ j : Fin r, (q j : ℝ)) / 2 ≤ lam + (q i : ℝ))
    (hlam_q_diff : |lam + (q i : ℝ) - ∑ j : Fin r, (q j : ℝ)| ≤ 4 * C + 1)
    (hN_pos : 0 < ∑ j : Fin r, (q j : ℝ))
    (hP1 : (lam + (q i : ℝ)) * y i =
      (∑ j : Fin r, (q j : ℝ)) + ∑ v : Fin s, if R v i = true then z v else 0) :
    |y i - 1| ≤ (16 * C + 2) / ∑ j : Fin r, (q j : ℝ) := by
  set N : ℝ := ∑ j : Fin r, (q j : ℝ)
  have hden_pos : 0 < lam + (q i : ℝ) := lt_of_lt_of_le (by linarith) hlam_q_lo
  have hnum_eq : (lam + (q i : ℝ)) * (y i - 1) =
      (∑ v : Fin s, if R v i = true then z v else 0) - (lam + (q i : ℝ) - N) := by
    linear_combination hP1
  have hsum_z_le : |∑ v : Fin s, if R v i = true then z v else 0| ≤ 4 * C := by
    have hnn : 0 ≤ ∑ v : Fin s, if R v i = true then z v else 0 :=
      Finset.sum_nonneg fun v _ ↦ by split_ifs <;> [exact hz_nn v; exact le_rfl]
    rw [abs_of_nonneg hnn]
    exact (Finset.sum_le_sum fun v _ ↦ by split_ifs <;> [exact le_rfl; exact hz_nn v]).trans hZ_le
  have hnum_abs : |(lam + (q i : ℝ)) * (y i - 1)| ≤ 8 * C + 1 := by
    rw [hnum_eq]
    exact (abs_sub _ _).trans (by linarith [add_le_add hsum_z_le hlam_q_diff])
  rw [abs_mul, abs_of_pos hden_pos] at hnum_abs
  have h1 := mul_le_mul_of_nonneg_right hlam_q_lo (abs_nonneg (y i - 1))
  rw [le_div_iff₀ hN_pos]; linarith

private lemma abs_z_sub_deg_div_le_of_template_eigenvector {r s C : ℕ} (hr : 2 ≤ r)
    (S : SimpleGraph (Fin s)) [DecidableRel S.Adj] (R : Fin s → Fin r → Bool)
    (q : Fin r → ℕ) {lam : ℝ} {y : Fin r → ℝ} {z : Fin s → ℝ}
    (hz_nn : ∀ v, 0 ≤ z v) (hZ_le : ∑ v : Fin s, z v ≤ 4 * C)
    (hy_close : ∀ i : Fin r, |y i - 1| ≤ (16 * C + 2) / ∑ j : Fin r, (q j : ℝ))
    (hbal : ∀ i : Fin r, |(q i : ℝ) - (∑ j : Fin r, (q j : ℝ)) / r| ≤ C)
    (hlam_lo : (∑ j : Fin r, (q j : ℝ)) / 4 ≤ lam)
    (hlam_diff : |lam - (1 - 1 / (r : ℝ)) * ∑ j : Fin r, (q j : ℝ)| ≤ 3 * C + 1)
    (hN_pos : 0 < ∑ j : Fin r, (q j : ℝ))
    (hP2 : ∀ v : Fin s, lam * z v =
      (S.adjMatrix ℝ *ᵥ z) v + ∑ i : Fin r, if R v i = true then (q i : ℝ) * y i else 0)
    (v : Fin s) :
    |z v - (templateDeg R v : ℝ) / ((r : ℝ) - 1)| ≤
      (4 * ((r + 26 : ℝ) * C + 4)) / ∑ j : Fin r, (q j : ℝ) := by
  set N : ℝ := ∑ j : Fin r, (q j : ℝ)
  set kv : ℝ := (templateDeg R v : ℝ)
  have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by linarith) hlam_lo
  have hkv_div_le : kv / ((r : ℝ) - 1) ≤ 2 := templateDeg_div_le_two hr R v
  have hkv_div_nn : 0 ≤ kv / ((r : ℝ) - 1) := div_nonneg (Nat.cast_nonneg _) hr1_pos.le
  have hmul_id : (1 - 1 / (r : ℝ)) * N * (kv / ((r : ℝ) - 1)) =
      ∑ i : Fin r, if R v i = true then N / r else 0 := by
    have hsum_c : (∑ i : Fin r, if R v i = true then N / r else 0) = (N / r) * kv := by
      dsimp only [kv]; rw [templateDeg_eq_sum_ite, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [hsum_c]; field_simp [hr0, hr1_pos.ne']
  have hsum_break :
      ((∑ i : Fin r, if R v i = true then (q i : ℝ) * y i else 0) -
          ∑ i : Fin r, if R v i = true then N / r else 0) =
        (∑ i : Fin r, if R v i = true then (q i : ℝ) * (y i - 1) else 0) +
          ∑ i : Fin r, if R v i = true then (q i : ℝ) - N / r else 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  have hnum_eq : lam * (z v - kv / ((r : ℝ) - 1)) =
      (S.adjMatrix ℝ *ᵥ z) v +
        (∑ i : Fin r, if R v i = true then (q i : ℝ) * (y i - 1) else 0) +
        (∑ i : Fin r, if R v i = true then (q i : ℝ) - N / r else 0) -
        (lam - (1 - 1 / (r : ℝ)) * N) * (kv / ((r : ℝ) - 1)) := by
    linear_combination hP2 v + hsum_break - hmul_id
  have hS_abs : |(S.adjMatrix ℝ *ᵥ z) v| ≤ 4 * C := by
    rw [adjMatrix_mulVec_apply,
      abs_of_nonneg (Finset.sum_nonneg fun u _ ↦ hz_nn u)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun u _ _ ↦ hz_nn u).trans hZ_le
  have hqy_abs : |∑ i : Fin r, if R v i = true then (q i : ℝ) * (y i - 1) else 0| ≤
      16 * C + 2 := by
    calc
      |∑ i : Fin r, if R v i = true then (q i : ℝ) * (y i - 1) else 0|
        ≤ ∑ i : Fin r, |if R v i = true then (q i : ℝ) * (y i - 1) else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin r, (q i : ℝ) * ((16 * C + 2) / N) := Finset.sum_le_sum fun i _ ↦ by
          split_ifs
          · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hy_close i) (Nat.cast_nonneg _)
          · simp only [abs_zero]
            exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by positivity) hN_pos.le)
      _ = N * ((16 * C + 2) / N) := by rw [← Finset.sum_mul]
      _ = 16 * C + 2 := mul_div_cancel₀ _ hN_pos.ne'
  have hd_abs := sum_ite_sub_div_abs_le R hbal v
  have hlam_term_abs :
      |(lam - (1 - 1 / (r : ℝ)) * N) * (kv / ((r : ℝ) - 1))| ≤ 6 * C + 2 := by
    rw [abs_mul, abs_of_nonneg hkv_div_nn]
    exact (mul_le_mul hlam_diff hkv_div_le hkv_div_nn (by positivity)).trans (by linarith)
  have hnum_abs : |lam * (z v - kv / ((r : ℝ) - 1))| ≤ (r + 26 : ℝ) * C + 4 := by
    rw [hnum_eq]
    have ha := abs_add_le ((S.adjMatrix ℝ *ᵥ z) v)
      (∑ i : Fin r, if R v i = true then (q i : ℝ) * (y i - 1) else 0)
    have hb := abs_add_le
      ((S.adjMatrix ℝ *ᵥ z) v + ∑ i : Fin r, if R v i = true then (q i : ℝ) * (y i - 1) else 0)
      (∑ i : Fin r, if R v i = true then (q i : ℝ) - N / r else 0)
    have hc := abs_sub
      ((S.adjMatrix ℝ *ᵥ z) v +
        (∑ i : Fin r, if R v i = true then (q i : ℝ) * (y i - 1) else 0) +
        (∑ i : Fin r, if R v i = true then (q i : ℝ) - N / r else 0))
      ((lam - (1 - 1 / (r : ℝ)) * N) * (kv / ((r : ℝ) - 1)))
    linarith
  rw [abs_mul, abs_of_pos hlam_pos] at hnum_abs
  have h1 := mul_le_mul_of_nonneg_right hlam_lo (abs_nonneg (z v - kv / ((r : ℝ) - 1)))
  rw [le_div_iff₀ hN_pos]; linarith

private lemma adjSpectralRadius_templateGraph_eq_identity {r s : ℕ}
    (R : Fin s → Fin r → Bool) (q : Fin r → ℕ) {lam : ℝ} {y : Fin r → ℝ} {z : Fin s → ℝ}
    (hN_pos : 0 < ∑ i : Fin r, (q i : ℝ))
    (hy_norm : ∑ i : Fin r, (q i : ℝ) * y i = ∑ i : Fin r, (q i : ℝ))
    (hP1 : ∀ i : Fin r, (lam + (q i : ℝ)) * y i =
      (∑ j : Fin r, (q j : ℝ)) + ∑ v : Fin s, if R v i = true then z v else 0) :
    lam = (∑ i : Fin r, (q i : ℝ)) -
        (1 / ∑ i : Fin r, (q i : ℝ)) * ∑ i : Fin r, (q i : ℝ) ^ 2 * y i +
        (1 / ∑ i : Fin r, (q i : ℝ)) *
          ∑ v : Fin s, z v * ∑ i : Fin r, if R v i = true then (q i : ℝ) else 0 := by
  set N : ℝ := ∑ i : Fin r, (q i : ℝ)
  have hmul_sum :
      ∑ i : Fin r, (q i : ℝ) * ((lam + (q i : ℝ)) * y i) =
        ∑ i : Fin r, (q i : ℝ) * (N + ∑ v : Fin s, if R v i = true then z v else 0) :=
    Finset.sum_congr rfl fun i _ ↦ congrArg ((q i : ℝ) * ·) (hP1 i)
  have hlhs : ∑ i : Fin r, (q i : ℝ) * ((lam + (q i : ℝ)) * y i) =
      lam * N + ∑ i : Fin r, (q i : ℝ) ^ 2 * y i := by
    have h1 : ∀ i : Fin r, (q i : ℝ) * ((lam + (q i : ℝ)) * y i) =
        lam * ((q i : ℝ) * y i) + (q i : ℝ) ^ 2 * y i := fun i ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hy_norm]
  have hcross : (∑ i : Fin r, (q i : ℝ) * ∑ v : Fin s, if R v i = true then z v else 0) =
      ∑ v : Fin s, z v * ∑ i : Fin r, if R v i = true then (q i : ℝ) else 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  have hrhs : (∑ i : Fin r, (q i : ℝ) * (N + ∑ v : Fin s, if R v i = true then z v else 0)) =
      N ^ 2 + ∑ v : Fin s, z v * ∑ i : Fin r, if R v i = true then (q i : ℝ) else 0 := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; rw [hcross, sq]
  rw [hlhs, hrhs] at hmul_sum
  field_simp [hN_pos.ne']; linarith

private lemma templateGraph_core_error_le {r C : ℕ} (hr : 2 ≤ r) (q : Fin r → ℕ)
    {y : Fin r → ℝ} {Ky : ℝ} (hN_pos : 0 < ∑ i : Fin r, (q i : ℝ))
    (hy_norm : ∑ i : Fin r, (q i : ℝ) * y i = ∑ i : Fin r, (q i : ℝ))
    (hbal : ∀ i : Fin r, |(q i : ℝ) - (∑ j : Fin r, (q j : ℝ)) / r| ≤ C)
    (hy_close : ∀ i : Fin r, |y i - 1| ≤ Ky / ∑ j : Fin r, (q j : ℝ)) :
    |(∑ i : Fin r, (q i : ℝ)) - (1 / ∑ i : Fin r, (q i : ℝ)) * ∑ i : Fin r, (q i : ℝ) ^ 2 * y i -
        (1 - 1 / (r : ℝ)) * ∑ i : Fin r, (q i : ℝ)| ≤
      (r * C ^ 2 + C * Ky) / ∑ i : Fin r, (q i : ℝ) := by
  set Nr : ℝ := ∑ i : Fin r, (q i : ℝ)
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  have hsum_d2 : ∑ i : Fin r, ((q i : ℝ) - Nr / r) ^ 2 ≤ (r : ℝ) * (C : ℝ) ^ 2 :=
    sum_sub_div_sq_le hbal
  have hsum_q_eps : (∑ i : Fin r, (q i : ℝ) * (y i - 1)) = 0 := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, hy_norm, sub_self]
  have hsum_q2_eps : (∑ i : Fin r, (q i : ℝ) ^ 2 * (y i - 1)) =
      ∑ i : Fin r, ((q i : ℝ) - Nr / r) * (q i : ℝ) * (y i - 1) := by
    have hsub : (∑ i : Fin r, ((q i : ℝ) - Nr / r) * (q i : ℝ) * (y i - 1)) =
        (∑ i : Fin r, (q i : ℝ) ^ 2 * (y i - 1)) -
          (Nr / r) * ∑ i : Fin r, (q i : ℝ) * (y i - 1) := by
      have hterm : ∀ i : Fin r, ((q i : ℝ) - Nr / r) * (q i : ℝ) * (y i - 1) =
          (q i : ℝ) ^ 2 * (y i - 1) - (Nr / r) * ((q i : ℝ) * (y i - 1)) := fun i ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsub, hsum_q_eps, mul_zero, sub_zero]
  have hcore_eq :
      Nr - (1 / Nr) * ∑ i : Fin r, (q i : ℝ) ^ 2 * y i - (1 - 1 / (r : ℝ)) * Nr =
        -(1 / Nr) * ∑ i : Fin r, ((q i : ℝ) - Nr / r) ^ 2 -
          (1 / Nr) * ∑ i : Fin r, ((q i : ℝ) - Nr / r) * (q i : ℝ) * (y i - 1) := by
    have hsplit_y : ∑ i : Fin r, (q i : ℝ) ^ 2 * y i =
        (∑ i : Fin r, (q i : ℝ) ^ 2) + ∑ i : Fin r, (q i : ℝ) ^ 2 * (y i - 1) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit_y, hsum_q2_eps, sum_sq_eq_div_add_sum_sub_sq (by omega : 1 ≤ r) q]
    change Nr - (1 / Nr) * (Nr ^ 2 / r + ∑ i : Fin r, ((q i : ℝ) - Nr / r) ^ 2 +
        ∑ i : Fin r, ((q i : ℝ) - Nr / r) * (q i : ℝ) * (y i - 1)) - (1 - 1 / (r : ℝ)) * Nr = _
    field_simp [hN_pos.ne', hr0]; ring
  have h1 : |(1 / Nr) * ∑ i : Fin r, ((q i : ℝ) - Nr / r) ^ 2| ≤ (r * C ^ 2) / Nr := by
    rw [abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hsum_d2 hN_pos.le
  have h2 : |(1 / Nr) * ∑ i : Fin r, ((q i : ℝ) - Nr / r) * (q i : ℝ) * (y i - 1)| ≤
      (C * Ky) / Nr := by
    rw [abs_mul, abs_of_nonneg (by positivity), one_div_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    calc
      |∑ i : Fin r, ((q i : ℝ) - Nr / r) * (q i : ℝ) * (y i - 1)|
        ≤ ∑ i : Fin r, |((q i : ℝ) - Nr / r) * (q i : ℝ) * (y i - 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin r, (C : ℝ) * ((q i : ℝ) * (Ky / Nr)) := Finset.sum_le_sum fun i _ ↦ by
          have hq_abs : |(q i : ℝ)| = (q i : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
          rw [mul_assoc, abs_mul, abs_mul, hq_abs]
          exact mul_le_mul (hbal i)
            (mul_le_mul_of_nonneg_left (hy_close i) (Nat.cast_nonneg _))
            (by positivity) (Nat.cast_nonneg _)
      _ = (C : ℝ) * (Nr * (Ky / Nr)) := by rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = C * Ky := by rw [mul_div_cancel₀ _ hN_pos.ne']
  rw [hcore_eq]
  calc
    |-(1 / Nr) * ∑ i : Fin r, ((q i : ℝ) - Nr / r) ^ 2 -
        (1 / Nr) * ∑ i : Fin r, ((q i : ℝ) - Nr / r) * (q i : ℝ) * (y i - 1)|
      ≤ |-(1 / Nr) * ∑ i : Fin r, ((q i : ℝ) - Nr / r) ^ 2| +
          |(1 / Nr) * ∑ i : Fin r, ((q i : ℝ) - Nr / r) * (q i : ℝ) * (y i - 1)| := abs_sub _ _
    _ = |(1 / Nr) * ∑ i : Fin r, ((q i : ℝ) - Nr / r) ^ 2| +
          |(1 / Nr) * ∑ i : Fin r, ((q i : ℝ) - Nr / r) * (q i : ℝ) * (y i - 1)| := by
        rw [neg_mul, abs_neg]
    _ ≤ (r * C ^ 2) / Nr + (C * Ky) / Nr := add_le_add h1 h2
    _ = (r * C ^ 2 + C * Ky) / Nr := by ring

private lemma templateGraph_cross_error_le {r s C : ℕ} (hr : 2 ≤ r) (hs : s ≤ C)
    (R : Fin s → Fin r → Bool) (q : Fin r → ℕ) {z : Fin s → ℝ} {Kz : ℝ} (hKz_nn : 0 ≤ Kz)
    (hN_pos : 0 < ∑ i : Fin r, (q i : ℝ))
    (hbal : ∀ i : Fin r, |(q i : ℝ) - (∑ j : Fin r, (q j : ℝ)) / r| ≤ C)
    (hz_close : ∀ v : Fin s,
      |z v - (templateDeg R v : ℝ) / ((r : ℝ) - 1)| ≤ Kz / ∑ i : Fin r, (q i : ℝ)) :
    |(1 / ∑ i : Fin r, (q i : ℝ)) *
          (∑ v : Fin s, z v * ∑ i : Fin r, if R v i = true then (q i : ℝ) else 0) -
        (1 / ((r : ℝ) * (r - 1))) * ∑ v : Fin s, (templateDeg R v : ℝ) ^ 2| ≤
      (C * (2 * r * C + Kz)) / ∑ i : Fin r, (q i : ℝ) := by
  set Nr : ℝ := ∑ i : Fin r, (q i : ℝ)
  have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr0 : (r : ℝ) ≠ 0 := by linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hcross_term_abs : ∀ v : Fin s,
      |z v * (∑ i : Fin r, if R v i = true then (q i : ℝ) else 0) -
          (Nr / ((r : ℝ) * (r - 1))) * (templateDeg R v : ℝ) ^ 2| ≤
        2 * r * C + Kz := fun v ↦ by
    set Sqv : ℝ := ∑ i : Fin r, if R v i = true then (q i : ℝ) else 0
    set kv : ℝ := (templateDeg R v : ℝ)
    have hkv_div_le : kv / ((r : ℝ) - 1) ≤ 2 := templateDeg_div_le_two hr R v
    have hSqv_nn : 0 ≤ Sqv :=
      Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
    have hSqv_le : Sqv ≤ Nr := Finset.sum_le_sum fun i _ ↦ by
      split_ifs <;> [exact le_rfl; exact Nat.cast_nonneg _]
    have hdq_eq : Sqv - (Nr / r) * kv =
        ∑ i : Fin r, if R v i = true then (q i : ℝ) - Nr / r else 0 := by
      have h1 : (Nr / r) * kv = ∑ i : Fin r, if R v i = true then Nr / r else 0 := by
        dsimp only [kv]; rw [templateDeg_eq_sum_ite, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      rw [h1, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    have hdq_abs : |Sqv - (Nr / r) * kv| ≤ r * C :=
      hdq_eq ▸ sum_ite_sub_div_abs_le R hbal v
    have hdecomp : z v * Sqv - (Nr / ((r : ℝ) * (r - 1))) * kv ^ 2 =
        (kv / ((r : ℝ) - 1)) * (Sqv - (Nr / r) * kv) +
          (z v - kv / ((r : ℝ) - 1)) * Sqv := by
      field_simp [hr0, hr1_pos.ne']; ring
    rw [hdecomp]
    have ha := abs_add_le
      ((kv / ((r : ℝ) - 1)) * (Sqv - (Nr / r) * kv))
      ((z v - kv / ((r : ℝ) - 1)) * Sqv)
    rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hr1_pos.le),
      abs_of_nonneg hSqv_nn] at ha
    have hb1 := mul_le_mul hkv_div_le hdq_abs (abs_nonneg _) (by norm_num)
    have hb2 := mul_le_mul (hz_close v) hSqv_le hSqv_nn (by positivity)
    have hb3 : (Kz / Nr) * Nr = Kz := div_mul_cancel₀ _ hN_pos.ne'
    linarith
  have hfactor :
      (1 / Nr) * (∑ v : Fin s, z v * ∑ i : Fin r, if R v i = true then (q i : ℝ) else 0) -
          (1 / ((r : ℝ) * (r - 1))) * ∑ v : Fin s, (templateDeg R v : ℝ) ^ 2 =
        (1 / Nr) * ∑ v : Fin s,
          (z v * (∑ i : Fin r, if R v i = true then (q i : ℝ) else 0) -
            (Nr / ((r : ℝ) * (r - 1))) * (templateDeg R v : ℝ) ^ 2) := by
    have hmul : ∀ v : Fin s,
        (1 / Nr) * ((Nr / ((r : ℝ) * (r - 1))) * (templateDeg R v : ℝ) ^ 2) =
          (1 / ((r : ℝ) * (r - 1))) * (templateDeg R v : ℝ) ^ 2 := fun v ↦ by
      field_simp [hN_pos.ne', hr0, hr1_pos.ne']
    have hrw : (1 / Nr) * ∑ v : Fin s,
          (z v * (∑ i : Fin r, if R v i = true then (q i : ℝ) else 0) -
            (Nr / ((r : ℝ) * (r - 1))) * (templateDeg R v : ℝ) ^ 2) =
        ∑ v : Fin s,
          ((1 / Nr) * (z v * (∑ i : Fin r, if R v i = true then (q i : ℝ) else 0)) -
            (1 / ((r : ℝ) * (r - 1))) * (templateDeg R v : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [mul_sub, hmul v]
    rw [hrw, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hfactor, abs_mul, abs_of_nonneg (by positivity), one_div_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ hN_pos.le
  calc
    |∑ v : Fin s, (z v * (∑ i : Fin r, if R v i = true then (q i : ℝ) else 0) -
          (Nr / ((r : ℝ) * (r - 1))) * (templateDeg R v : ℝ) ^ 2)|
      ≤ ∑ v : Fin s, |z v * (∑ i : Fin r, if R v i = true then (q i : ℝ) else 0) -
            (Nr / ((r : ℝ) * (r - 1))) * (templateDeg R v : ℝ) ^ 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : Fin s, (2 * r * C + Kz) := Finset.sum_le_sum fun v _ ↦ hcross_term_abs v
    _ = (s : ℝ) * (2 * r * C + Kz) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (C : ℝ) * (2 * r * C + Kz) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

/-- **Uniform first-order spectral expansion for bounded-template graphs**:
for any fixed `r ≥ 2` and `C : ℕ`, uniformly across all exceptional sizes `s ≤ C`, graphs
`S : SimpleGraph (Fin s)`, attachment patterns `R : Fin s → Fin r → Bool`, and core part sizes
`q : Fin r → ℕ` with `N := ∑ i, q i ≥ N₀` and `|q i - N / r| ≤ C`,
`|(templateGraph S R q).adjSpectralRadius -
((1 - 1 / r) * N + (1 / (r * (r - 1))) * ∑ v, (templateDeg R v)^2)| ≤ K / N`. -/
theorem adjSpectralRadius_templateGraph_asymptotic {r : ℕ} (hr : 2 ≤ r) (C : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {s : ℕ} (_hs : s ≤ C) (S : SimpleGraph (Fin s)) [DecidableRel S.Adj]
        (R : Fin s → Fin r → Bool) (q : Fin r → ℕ),
        let N := ∑ i : Fin r, q i
        N₀ ≤ N → (∀ i : Fin r, |(q i : ℝ) - (N : ℝ) / r| ≤ C) →
        |(templateGraph S R q).adjSpectralRadius -
            ((1 - 1 / (r : ℝ)) * N +
              (1 / ((r : ℝ) * (r - 1))) * ∑ v : Fin s, (templateDeg R v : ℝ) ^ 2)| ≤
          K / N := by
  let N₀ : ℕ := 2 * r * (C + 1) + r * C ^ 2 + 8 * C + 4
  let Kz : ℝ := 4 * ((r + 26 : ℝ) * C + 4)
  let Ky : ℝ := 16 * C + 2
  let K : ℝ := r * C ^ 2 + C * Ky + C * (2 * r * C + Kz)
  refine ⟨K, by positivity, N₀, by omega, ?_⟩
  intro s hs S _ R q N hN_ge hbal
  set Nr : ℝ := ∑ i : Fin r, (q i : ℝ)
  have hNr_eq : Nr = (N : ℝ) := by simp [Nr, N]
  have hN_nat_pos : 0 < ∑ i : Fin r, q i := by omega
  have hNr_pos : 0 < Nr := by simpa [Nr] using (Nat.cast_pos (α := ℝ)).mpr hN_nat_pos
  have hNr_ge : (2 * r * (C + 1) + r * C ^ 2 + 8 * C + 4 : ℝ) ≤ Nr := by
    have hcast : ((2 * r * (C + 1) + r * C ^ 2 + 8 * C + 4 : ℕ) : ℝ) ≤
        ((∑ i : Fin r, q i : ℕ) : ℝ) := Nat.cast_le.mpr hN_ge
    push_cast at hcast; exact hcast
  have hNr_ge8 : 8 * (C : ℝ) + 4 ≤ Nr := by
    have h0 : (0 : ℝ) ≤ 2 * (r : ℝ) * (C + 1) + r * C ^ 2 := by positivity
    linarith
  have hbal' : ∀ i : Fin r, |(q i : ℝ) - Nr / r| ≤ C := fun i ↦ by
    simpa [hNr_eq] using hbal i
  obtain ⟨y, z, hy_nn, hz_nn, hy_norm, hP1, hP2⟩ :=
    exists_rescaled_template_eigenvector hr hs S R q hN_ge hbal'
  set lam := (templateGraph S R q).adjSpectralRadius
  have hr_ge : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hα_ge : (1 : ℝ) / 2 ≤ 1 - 1 / (r : ℝ) := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hr_ge; linarith
  have hlam_lo1 : (1 - 1 / (r : ℝ)) * Nr - 1 ≤ lam := by
    have hlow := sub_le_adjSpectralRadius_templateGraph hr S R q hN_nat_pos
    have hdiv_le : (∑ i : Fin r, ((q i : ℝ) - Nr / r) ^ 2) / Nr ≤ 1 := by
      rw [div_le_one hNr_pos]
      have h0 : (0 : ℝ) ≤ 2 * (r : ℝ) * (C + 1) + 8 * C + 4 := by positivity
      exact (sum_sub_div_sq_le hbal').trans (by linarith)
    change (1 - 1 / (r : ℝ)) * Nr - (∑ i : Fin r, ((q i : ℝ) - Nr / r) ^ 2) / Nr ≤ lam at hlow
    linarith
  have hlam_up1 : lam ≤ (1 - 1 / (r : ℝ)) * Nr + 3 * C :=
    adjSpectralRadius_templateGraph_le hr hs S R q hN_nat_pos hbal'
  have hlam_diff : |lam - (1 - 1 / (r : ℝ)) * Nr| ≤ 3 * C + 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hNr_half_le : Nr / 2 ≤ (1 - 1 / (r : ℝ)) * Nr := by
    have := mul_le_mul_of_nonneg_right hα_ge hNr_pos.le; linarith
  have hlam_lo_div4 : Nr / 4 ≤ lam := by linarith
  have hlam_sub : Nr / 4 ≤ lam - C := by linarith
  have hZ_le : ∑ v : Fin s, z v ≤ 4 * C :=
    sum_z_le_of_template_eigenvector hs S R q hlam_sub hy_nn hz_nn hy_norm hNr_pos hP2
  have hy_close : ∀ i : Fin r, |y i - 1| ≤ Ky / Nr := fun i ↦ by
    have hqi_lo : Nr / r - C ≤ (q i : ℝ) := by linarith [(abs_le.mp (hbal' i)).1]
    have hqi_hi : (q i : ℝ) ≤ Nr / r + C := by linarith [(abs_le.mp (hbal' i)).2]
    have hαN : (1 - 1 / (r : ℝ)) * Nr + Nr / r = Nr := by ring
    exact abs_y_sub_one_le_of_template_eigenvector R q hz_nn hZ_le i (by linarith)
      (abs_le.mpr ⟨by linarith, by linarith⟩) hNr_pos (hP1 i)
  have hz_close : ∀ v : Fin s, |z v - (templateDeg R v : ℝ) / ((r : ℝ) - 1)| ≤ Kz / Nr :=
    fun v ↦ abs_z_sub_deg_div_le_of_template_eigenvector hr S R q hz_nn hZ_le hy_close hbal'
      hlam_lo_div4 hlam_diff hNr_pos hP2 v
  have hid := adjSpectralRadius_templateGraph_eq_identity R q hNr_pos hy_norm hP1
  change lam = Nr - (1 / Nr) * ∑ i : Fin r, (q i : ℝ) ^ 2 * y i +
      (1 / Nr) * ∑ v : Fin s, z v * ∑ i : Fin r, if R v i = true then (q i : ℝ) else 0 at hid
  have hcore_abs := templateGraph_core_error_le hr q hNr_pos hy_norm hbal' hy_close
  have hcross_abs := templateGraph_cross_error_le hr hs R q (by positivity) hNr_pos hbal' hz_close
  have htotal :
      lam - ((1 - 1 / (r : ℝ)) * Nr +
          (1 / ((r : ℝ) * (r - 1))) * ∑ v : Fin s, (templateDeg R v : ℝ) ^ 2) =
        (Nr - (1 / Nr) * ∑ i : Fin r, (q i : ℝ) ^ 2 * y i - (1 - 1 / (r : ℝ)) * Nr) +
          ((1 / Nr) * (∑ v : Fin s, z v * ∑ i : Fin r, if R v i = true then (q i : ℝ) else 0) -
            (1 / ((r : ℝ) * (r - 1))) * ∑ v : Fin s, (templateDeg R v : ℝ) ^ 2) := by
    linear_combination hid
  rw [← hNr_eq]
  change |lam - ((1 - 1 / (r : ℝ)) * Nr +
      (1 / ((r : ℝ) * (r - 1))) * ∑ v : Fin s, (templateDeg R v : ℝ) ^ 2)| ≤ K / Nr
  rw [htotal]
  have htri := (abs_add_le _ _).trans (add_le_add hcore_abs hcross_abs)
  have hK_eq : (r * C ^ 2 + C * Ky) / Nr + (C * (2 * r * C + Kz)) / Nr = K / Nr := by
    dsimp [K, Ky, Kz]; ring
  exact htri.trans_eq hK_eq

/-- **Total-order `n = N + s` form of the uniform first-order spectral expansion**:
for any fixed `r ≥ 2` and `C : ℕ`, uniformly across all exceptional sizes `s ≤ C`, graphs
`S : SimpleGraph (Fin s)`, attachment patterns `R : Fin s → Fin r → Bool`, and core part sizes
`q : Fin r → ℕ` with `N := ∑ i, q i ≥ N₀` and `|q i - N / r| ≤ C`,
`|(templateGraph S R q).adjSpectralRadius - ((1 - 1 / r) * (N + s) - (1 - 1 / r) * s +
(1 / (r * (r - 1))) * ∑ v, (templateDeg R v)^2)| ≤ K' / (N + s)`. -/
theorem adjSpectralRadius_templateGraph_asymptotic_total {r : ℕ} (hr : 2 ≤ r) (C : ℕ) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {s : ℕ} (_hs : s ≤ C) (S : SimpleGraph (Fin s)) [DecidableRel S.Adj]
        (R : Fin s → Fin r → Bool) (q : Fin r → ℕ),
        let N := ∑ i : Fin r, q i
        N₀ ≤ N → (∀ i : Fin r, |(q i : ℝ) - (N : ℝ) / r| ≤ C) →
        |(templateGraph S R q).adjSpectralRadius -
            ((1 - 1 / (r : ℝ)) * ((N + s : ℕ) : ℝ) - (1 - 1 / (r : ℝ)) * s +
              (1 / ((r : ℝ) * (r - 1))) * ∑ v : Fin s, (templateDeg R v : ℝ) ^ 2)| ≤
          K' / ((N + s : ℕ) : ℝ) := by
  obtain ⟨K, hK_nn, N₀, hN₀, hbound⟩ := adjSpectralRadius_templateGraph_asymptotic hr C
  refine ⟨(1 + (C : ℝ)) * K, by positivity, N₀, hN₀, ?_⟩
  intro s hs S _ R q N hN_ge hbal
  have h1 := hbound hs S R q hN_ge hbal
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN₀.trans hN_ge
  have hs_le : (s : ℝ) ≤ C := by exact_mod_cast hs
  have hNs_pos : (0 : ℝ) < ((N + s : ℕ) : ℝ) := by
    have : 0 < N + s := by omega
    exact_mod_cast this
  have hcenter :
      (1 - 1 / (r : ℝ)) * ((N + s : ℕ) : ℝ) - (1 - 1 / (r : ℝ)) * s +
          (1 / ((r : ℝ) * (r - 1))) * ∑ v : Fin s, (templateDeg R v : ℝ) ^ 2 =
        (1 - 1 / (r : ℝ)) * N +
          (1 / ((r : ℝ) * (r - 1))) * ∑ v : Fin s, (templateDeg R v : ℝ) ^ 2 := by
    push_cast; ring
  have hrhs : K / N ≤ ((1 + (C : ℝ)) * K) / ((N + s : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hN_pos hNs_pos]; push_cast
    have hmul : (N + (s : ℝ)) ≤ (1 + (C : ℝ)) * N := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN₀.trans hN_ge
      nlinarith
    linarith [mul_le_mul_of_nonneg_right hmul hK_nn]
  rw [hcenter]
  exact h1.trans hrhs

end AsymptoticExpansion

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Concrete witness 1a: joining a single universal exceptional vertex (`s = 1`) to `K_{1, 1}`
(`r = 2`, `q = ![1, 1]`) produces a template graph with `3` edges and template degree `2`. -/
theorem card_edgeFinset_templateGraph_triangle :
    let R : Fin 1 → Fin 2 → Bool := fun _ _ ↦ true
    let q : Fin 2 → ℕ := ![1, 1]
    templateDeg R 0 = 2 ∧
      (templateGraph (⊥ : SimpleGraph (Fin 1)) R q).edgeFinset.card = 3 := by
  refine ⟨by decide, ?_⟩
  rw [card_edgeFinset_templateGraph]
  decide

/-- Concrete witness 1b: the `K_3` template graph has adjacency spectral radius `2`. -/
theorem adjSpectralRadius_templateGraph_triangle :
    (templateGraph (⊥ : SimpleGraph (Fin 1)) (fun _ _ ↦ true) ![1, 1]).adjSpectralRadius =
      2 := by
  let R : Fin 1 → Fin 2 → Bool := fun _ _ ↦ true
  let q : Fin 2 → ℕ := ![1, 1]
  let e : templateGraph (⊥ : SimpleGraph (Fin 1)) R q ≃g (completeGraph (Fin 3)) :=
    { toFun := fun
        | .inl _ => 0
        | .inr ⟨0, _⟩ => 1
        | .inr ⟨1, _⟩ => 2
      invFun := fun
        | 0 => .inl 0
        | 1 => .inr ⟨0, ⟨0, by decide⟩⟩
        | 2 => .inr ⟨1, ⟨0, by decide⟩⟩
      left_inv := by
        rintro (u | ⟨i, a⟩)
        · fin_cases u; rfl
        · fin_cases i <;> fin_cases a <;> rfl
      right_inv := fun x ↦ by fin_cases x <;> rfl
      map_rel_iff' := by
        rintro (u | ⟨i, a⟩) (v | ⟨j, b⟩)
        · fin_cases u; fin_cases v; decide
        · fin_cases u; fin_cases j <;> fin_cases b <;> decide
        · fin_cases v; fin_cases i <;> fin_cases a <;> decide
        · fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> decide }
  exact (e.adjSpectralRadius_eq).trans adjSpectralRadius_completeGraph_fin_three

/-- Concrete witness 2a: the `4`-cycle realized as `templateGraph` with `r = 2`, `s = 2`,
`S = ⊤ : SimpleGraph (Fin 2)`, `R u i = decide (u.1 = i.1)`, and `q = ![1, 1]` has `4` edges
and adjacency spectral radius `2`. -/
theorem adjSpectralRadius_templateGraph_cycle_four :
    let S : SimpleGraph (Fin 2) := ⊤
    let R : Fin 2 → Fin 2 → Bool := fun u i ↦ decide (u.1 = i.1)
    let q : Fin 2 → ℕ := ![1, 1]
    (templateGraph S R q).edgeFinset.card = 4 ∧
      (templateGraph S R q).adjSpectralRadius = 2 := by
  intro S R q
  refine ⟨by rw [card_edgeFinset_templateGraph]; decide, ?_⟩
  let G := templateGraph S R q
  have hconn : G.Connected := by
    refine Connected.mk fun x y ↦ ?_
    have h0_to : ∀ z : Fin 2 ⊕ Σ i : Fin 2, Fin (q i), G.Reachable (.inl 0) z := by
      rintro (u | ⟨i, a⟩)
      · fin_cases u
        · exact Reachable.refl _
        · exact Adj.reachable (by simp [G, S])
      · fin_cases i <;> fin_cases a
        · exact Adj.reachable (by simp [G, R])
        · exact (Adj.reachable
              (by simp [G, R] : G.Adj (.inl 0) (.inr ⟨0, ⟨0, by decide⟩⟩))).trans
            (Adj.reachable
              (by simp [G] : G.Adj (.inr ⟨0, ⟨0, by decide⟩⟩) (.inr ⟨1, ⟨0, by decide⟩⟩)))
    exact (h0_to x).symm.trans (h0_to y)
  let v : (Fin 2 ⊕ Σ i : Fin 2, Fin (q i)) → ℝ := fun _ ↦ 1
  have hv_nn : ∀ x, 0 ≤ v x := fun _ ↦ zero_le_one
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hval := congrFun h0 (.inl 0); simp [v] at hval
  have heig : G.adjMatrix ℝ *ᵥ v = (2 : ℝ) • v := by
    ext (u | ⟨i, a⟩)
    · rw [mulVec_templateGraph_inl]
      fin_cases u <;>
        simp [S, R, q, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    · rw [mulVec_templateGraph_inr]
      fin_cases i <;> fin_cases a <;>
        rw [Fin.sum_univ_two, Fin.sum_univ_two] <;>
        simp [v] <;>
        simp [R, q] <;>
        norm_num
  exact (hconn.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul hv_nn hv_ne heig).symm

/- Concrete witness 2b: two templates on `r = 3, s = 2` with `S = ⊥` and `q = ![1, 1, 1]` can have
equal edge counts (`7`) while differing strictly in their second-order spectral degree-square sum
(`8 < 10`), separating degree-balanced `(2, 2)` from concentrated `(1, 3)` attachment patterns. -/
example :
    let R₁ : Fin 2 → Fin 3 → Bool := ![
      ![true, true, false],
      ![true, true, false]
    ]
    let R₂ : Fin 2 → Fin 3 → Bool := ![
      ![true, false, false],
      ![true, true, true]
    ]
    let q : Fin 3 → ℕ := ![1, 1, 1]
    (templateGraph (⊥ : SimpleGraph (Fin 2)) R₁ q).edgeFinset.card = 7 ∧
      (templateGraph (⊥ : SimpleGraph (Fin 2)) R₂ q).edgeFinset.card = 7 ∧
      (∑ v : Fin 2, (templateDeg R₁ v : ℝ) ^ 2) <
        ∑ v : Fin 2, (templateDeg R₂ v : ℝ) ^ 2 := by
  intro R₁ R₂ q
  refine ⟨?_, ?_, ?_⟩
  · rw [card_edgeFinset_templateGraph]; decide
  · rw [card_edgeFinset_templateGraph]; decide
  · have h1nat : ∑ v : Fin 2, templateDeg R₁ v ^ 2 = 8 := by decide
    have h2nat : ∑ v : Fin 2, templateDeg R₂ v ^ 2 = 10 := by decide
    have h1 : (∑ v : Fin 2, (templateDeg R₁ v : ℝ) ^ 2) = 8 := by exact_mod_cast h1nat
    have h2 : (∑ v : Fin 2, (templateDeg R₂ v : ℝ) ^ 2) = 10 := by exact_mod_cast h2nat
    linarith

end Witnesses

end PaperLib.SimpleGraph
