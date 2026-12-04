/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Algebra.Polynomial.BivariateShift
public import PaperLib.Combinatorics.SimpleGraph.MPolynomial.EdgeDegree
public import PaperLib.Combinatorics.TopologicalIndex.VertexFunction

import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Degree Polynomials, Grouped Vertex Sums, and Ordered Non-Adjacency Counts

This module develops (under standard Lean axioms) the grouped vertex-degree sum identity on
`SimpleGraph.degreeCount`, the univariate degree polynomial
$D_R(G; X) = \sum_{v \in V} X^{\deg_G(v)} \in R[X]$, the ordered nonadjacent degree-type counts
$\bar{m}^{\mathrm{ord}}_{i, j}(G)$, and bivariate algebra-evaluation identities for the
$M$-polynomial `PaperLib.SimpleGraph.mPolynomial` of a finite simple graph $G$.

## Main declarations

- `PaperLib.SimpleGraph.sum_univ_degree_eq_sum_degreeCount`.
- `PaperLib.SimpleGraph.degreePoly`, `PaperLib.SimpleGraph.degreePoly_def`,
  `PaperLib.SimpleGraph.coeff_degreePoly`, `PaperLib.SimpleGraph.degreePoly_eq_sum_univ`,
  `PaperLib.SimpleGraph.degreePoly_bot`, `PaperLib.SimpleGraph.Iso.degreePoly_eq`,
  `PaperLib.SimpleGraph.eval_degreePoly`, `PaperLib.SimpleGraph.eval_degreePoly_eq_sum_univ`,
  `PaperLib.SimpleGraph.eval_degreePoly_one`, `PaperLib.SimpleGraph.eval_degreePoly_zero`,
  `PaperLib.SimpleGraph.aeval_degreePoly`, `PaperLib.SimpleGraph.aeval_degreePoly_eq_sum_univ`.
- `PaperLib.SimpleGraph.orderedNonAdjDegreeCount`,
  `PaperLib.SimpleGraph.orderedNonAdjDegreeCount_def`,
  `PaperLib.SimpleGraph.orderedNonAdjDegreeCount_comm`,
  `PaperLib.SimpleGraph.orderedNonAdjDegreeCount_eq_zero_of_card_le_left`,
  `PaperLib.SimpleGraph.orderedNonAdjDegreeCount_eq_zero_of_card_le_right`,
  `PaperLib.SimpleGraph.Iso.orderedNonAdjDegreeCount_eq`,
  `PaperLib.SimpleGraph.sum_nonAdj_eq_sum_orderedNonAdjDegreeCount`,
  `PaperLib.SimpleGraph.orderedNonAdjDegreeCount_add_orderedAdj_eq_mul`.
- `PaperLib.SimpleGraph.mPolynomial_eq_sum_range`,
  `PaperLib.SimpleGraph.aevalAeval_mPolynomial`,
  `PaperLib.SimpleGraph.aevalAeval_mPolynomial_eq_sum_edgeFinset`,
  `PaperLib.SimpleGraph.aevalAeval_bivarX_Y_mPolynomial`,
  `PaperLib.SimpleGraph.aevalAeval_Y_bivarX_mPolynomial`,
  `PaperLib.SimpleGraph.aeval_bivarX_degreePoly`, `PaperLib.SimpleGraph.aeval_Y_degreePoly`.
- Non-vacuity witnesses on `SimpleGraph.pathGraph 3`, `⊤ : SimpleGraph (Fin 3)`, and
  `⊥ : SimpleGraph (Fin 3)`.

## References

- B. Furtula and I. Gutman, *A forgotten topological index*, Journal of Mathematical Chemistry
  (2015), doi:10.1007/s10910-015-0480-z.
- I. Gutman and O. E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986,
  doi:10.1007/978-3-642-70982-1.
- I. Gutman and N. Trinajstić, *Graph theory and molecular orbitals. Total pi-electron energy of
  alternant hydrocarbons*, Chemical Physics Letters (1972), doi:10.1016/0009-2614(72)85099-1.
- M. Randić, *Characterization of molecular branching*, Journal of the American Chemical Society
  (1975), doi:10.1021/ja00856a001.
- S. Wagner and H. Wang, *Introduction to Chemical Graph Theory*, Chapman and Hall/CRC, 2018,
  doi:10.1201/9780429450532.
-/

public section

open scoped Polynomial Polynomial.Bivariate

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### Grouped vertex-degree sums -/

section DegreeCount

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Grouping a vertex-degree weight `g : ℕ → M` over all vertices of `G` by degree yields the
weighted multiplicity sum over `Finset.range (Fintype.card V + 1)`. -/
theorem sum_univ_degree_eq_sum_degreeCount {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    (∑ v : V, g (G.degree v)) =
      ∑ i ∈ Finset.range (Fintype.card V + 1), G.degreeCount i • g i := by
  have hmaps : ∀ v ∈ (Finset.univ : Finset V), G.degree v ∈ Finset.range (Fintype.card V + 1) := by
    intro v _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (G.degree_lt_card_verts v))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst :
      (∑ v ∈ Finset.univ.filter (fun v : V ↦ G.degree v = i), g (G.degree v)) =
        ∑ _v ∈ Finset.univ.filter (fun v : V ↦ G.degree v = i), g i :=
    Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
  rw [hconst, Finset.sum_const, degreeCount_def]

end DegreeCount

/-! ### The univariate degree polynomial -/

section DegreePoly

variable {V W : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The univariate degree polynomial `D_R(G; X) = ∑_i n_i(G) X^i` in `R[X]`. -/
noncomputable def degreePoly (R : Type*) [Semiring R] : R[X] :=
  ∑ i ∈ Finset.range (Fintype.card V + 1), Polynomial.monomial i (G.degreeCount i : R)

/-- Definitional unfolding of `PaperLib.SimpleGraph.degreePoly`. -/
theorem degreePoly_def (R : Type*) [Semiring R] :
    degreePoly G R =
      ∑ i ∈ Finset.range (Fintype.card V + 1), Polynomial.monomial i (G.degreeCount i : R) := by
  with_unfolding_all rfl

/-- The `i`-th coefficient of `degreePoly G R` is the vertex-degree multiplicity
`(G.degreeCount i : R)`. -/
@[simp, grind =]
theorem coeff_degreePoly (R : Type*) [Semiring R] (i : ℕ) :
    (degreePoly G R).coeff i = (G.degreeCount i : R) := by
  rw [degreePoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hi : i < Fintype.card V + 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro a _ hai
      simp [hai]
    · intro himem
      exact absurd (Finset.mem_range.mpr hi) himem
  · have hzero : G.degreeCount i = 0 := G.degreeCount_eq_zero_of_card_le (by omega)
    rw [hzero, Nat.cast_zero]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hai : a ≠ i := by
      have ha' := Finset.mem_range.mp ha
      omega
    simp [hai]

/-- Vertex-by-vertex expansion `D_R(G; X) = ∑_{v : V} X^{\deg_G(v)}` over any semiring `R`. -/
theorem degreePoly_eq_sum_univ (R : Type*) [Semiring R] :
    degreePoly G R = ∑ v : V, (Polynomial.X : R[X]) ^ G.degree v := by
  rw [sum_univ_degree_eq_sum_degreeCount G (fun i ↦ (Polynomial.X : R[X]) ^ i), degreePoly_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_eq_natCast, nsmul_eq_mul]

/-- The degree polynomial of the empty graph `⊥` is the constant polynomial `|V|`. -/
@[simp, grind =]
theorem degreePoly_bot (R : Type*) [Semiring R] [DecidableRel (⊥ : SimpleGraph V).Adj] :
    degreePoly (⊥ : SimpleGraph V) R = Polynomial.C (Fintype.card V : R) := by
  ext i
  rw [coeff_degreePoly, Polynomial.coeff_C]
  have hdc : (⊥ : SimpleGraph V).degreeCount i = if i = 0 then Fintype.card V else 0 := by
    convert _root_.SimpleGraph.degreeCount_bot (V := V) i
  rw [hdc]
  split_ifs <;> simp

/-- Graph isomorphisms preserve the degree polynomial over any semiring `R`. -/
theorem Iso.degreePoly_eq [Fintype W] {G₁ : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel H.Adj] (e : G₁ ≃g H) (R : Type*) [Semiring R] :
    degreePoly G₁ R = degreePoly H R := by
  ext i
  rw [coeff_degreePoly, coeff_degreePoly, e.degreeCount_eq]

/-- Pointwise evaluation of `degreePoly G R` as a grouped sum over `Finset.range (|V| + 1)`. -/
theorem eval_degreePoly {R : Type*} [Semiring R] (t : R) :
    (degreePoly G R).eval t =
      ∑ i ∈ Finset.range (Fintype.card V + 1), (G.degreeCount i : R) * t ^ i := by
  rw [degreePoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.eval_monomial]

/-- Pointwise evaluation of `degreePoly G R` as the vertex sum `∑ v : V, t ^ G.degree v`. -/
theorem eval_degreePoly_eq_sum_univ {R : Type*} [Semiring R] (t : R) :
    (degreePoly G R).eval t = ∑ v : V, t ^ G.degree v := by
  rw [eval_degreePoly G t, sum_univ_degree_eq_sum_degreeCount G (fun i ↦ t ^ i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nsmul_eq_mul]

/-- Evaluating `degreePoly G R` at `1` recovers the number of vertices `Fintype.card V`. -/
@[simp, grind =]
theorem eval_degreePoly_one {R : Type*} [Semiring R] :
    (degreePoly G R).eval 1 = (Fintype.card V : R) := by
  rw [eval_degreePoly_eq_sum_univ G 1]
  simp

/-- Evaluating `degreePoly G R` at `0` counts the isolated vertices `G.degreeCount 0`. -/
@[simp, grind =]
theorem eval_degreePoly_zero {R : Type*} [Semiring R] :
    (degreePoly G R).eval 0 = (G.degreeCount 0 : R) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_degreePoly G R 0]

/-- Algebra evaluation `Polynomial.aeval a (degreePoly G R)` as a grouped sum over
`Finset.range (Fintype.card V + 1)`. -/
theorem aeval_degreePoly {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (a : A) :
    Polynomial.aeval a (degreePoly G R) =
      ∑ i ∈ Finset.range (Fintype.card V + 1), (G.degreeCount i : A) * a ^ i := by
  rw [degreePoly_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.aeval_monomial, map_natCast]

/-- Algebra evaluation `Polynomial.aeval a (degreePoly G R)` as the vertex sum
`∑ v : V, a ^ G.degree v`. -/
theorem aeval_degreePoly_eq_sum_univ {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (a : A) :
    Polynomial.aeval a (degreePoly G R) = ∑ v : V, a ^ G.degree v := by
  rw [aeval_degreePoly G a, sum_univ_degree_eq_sum_degreeCount G (fun i ↦ a ^ i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nsmul_eq_mul]

end DegreePoly

/-! ### Ordered nonadjacent degree-type multiplicities -/

section OrderedNonAdjDegreeCount

variable {V W : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of ordered nonadjacent vertex pairs `(u, v) : V × V` (including diagonal pairs
`(u, u)`) whose degrees satisfy `G.degree u = i` and `G.degree v = j`. -/
def orderedNonAdjDegreeCount (i j : ℕ) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
    ¬ G.Adj p.1 p.2 ∧ G.degree p.1 = i ∧ G.degree p.2 = j).card

/-- Definitional unfolding of `PaperLib.SimpleGraph.orderedNonAdjDegreeCount`. -/
theorem orderedNonAdjDegreeCount_def (i j : ℕ) :
    orderedNonAdjDegreeCount G i j =
      ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
        ¬ G.Adj p.1 p.2 ∧ G.degree p.1 = i ∧ G.degree p.2 = j).card := by
  with_unfolding_all rfl

/-- Symmetry of ordered nonadjacent degree-type multiplicities under swapping `(i, j)`. -/
theorem orderedNonAdjDegreeCount_comm (i j : ℕ) :
    orderedNonAdjDegreeCount G i j = orderedNonAdjDegreeCount G j i := by
  rw [orderedNonAdjDegreeCount_def, orderedNonAdjDegreeCount_def]
  refine Finset.card_bij (fun p _ ↦ Prod.swap p)
    (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun q hq ↦ ?_)
  · rcases Finset.mem_filter.mp hp with ⟨_, hna, h1, h2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      fun hadj ↦ hna hadj.symm, h2, h1⟩
  · rcases Finset.mem_filter.mp hq with ⟨_, hna, h1, h2⟩
    refine ⟨Prod.swap q,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        fun hadj ↦ hna hadj.symm, h2, h1⟩,
      Prod.swap_swap q⟩

/-- Every vertex degree is strictly less than `|V|`, so `orderedNonAdjDegreeCount G i j = 0` when
`Fintype.card V ≤ i`. -/
theorem orderedNonAdjDegreeCount_eq_zero_of_card_le_left {i : ℕ} (hi : Fintype.card V ≤ i)
    (j : ℕ) : orderedNonAdjDegreeCount G i j = 0 := by
  rw [orderedNonAdjDegreeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ hp
  have hlt : G.degree p.1 < Fintype.card V := G.degree_lt_card_verts p.1
  omega

/-- Every vertex degree is strictly less than `|V|`, so `orderedNonAdjDegreeCount G i j = 0` when
`Fintype.card V ≤ j`. -/
theorem orderedNonAdjDegreeCount_eq_zero_of_card_le_right (i : ℕ) {j : ℕ}
    (hj : Fintype.card V ≤ j) : orderedNonAdjDegreeCount G i j = 0 := by
  rw [orderedNonAdjDegreeCount_comm]
  exact orderedNonAdjDegreeCount_eq_zero_of_card_le_left G hj i

/-- Graph isomorphisms preserve all ordered nonadjacent degree-type multiplicities. -/
theorem Iso.orderedNonAdjDegreeCount_eq [Fintype W] {G₁ : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel H.Adj] (e : G₁ ≃g H) (i j : ℕ) :
    orderedNonAdjDegreeCount G₁ i j = orderedNonAdjDegreeCount H i j := by
  rw [orderedNonAdjDegreeCount_def, orderedNonAdjDegreeCount_def]
  refine Finset.card_bij (fun p _ ↦ (e p.1, e p.2))
    (fun p hp ↦ ?_)
    (fun p₁ _ p₂ _ h ↦ Prod.ext (e.injective (Prod.mk.inj h).1) (e.injective (Prod.mk.inj h).2))
    (fun q hq ↦ ?_)
  · rcases Finset.mem_filter.mp hp with ⟨_, hna, h1, h2⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      fun hadj ↦ hna (e.map_adj_iff.mp hadj), ?_, ?_⟩
    · rwa [e.degree_eq]
    · rwa [e.degree_eq]
  · rcases Finset.mem_filter.mp hq with ⟨_, hna, h1, h2⟩
    refine ⟨(e.symm q.1, e.symm q.2),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        fun hadj ↦ hna (e.symm.map_adj_iff.mp hadj), ?_, ?_⟩,
      Prod.ext (e.apply_symm_apply q.1) (e.apply_symm_apply q.2)⟩
    · rwa [← e.degree_eq (e.symm q.1), e.apply_symm_apply]
    · rwa [← e.degree_eq (e.symm q.2), e.apply_symm_apply]

/-- Grouping a weight `g : ℕ → ℕ → M` over all ordered nonadjacent pairs `(u, v) : V × V` by
endpoint degrees yields the double sum weighted by `orderedNonAdjDegreeCount G i j`. -/
theorem sum_nonAdj_eq_sum_orderedNonAdjDegreeCount {M : Type*} [AddCommMonoid M]
    (g : ℕ → ℕ → M) :
    (∑ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ ¬ G.Adj p.1 p.2),
      g (G.degree p.1) (G.degree p.2)) =
      ∑ i ∈ Finset.range (Fintype.card V + 1),
        ∑ j ∈ Finset.range (Fintype.card V + 1),
          orderedNonAdjDegreeCount G i j • g i j := by
  let S : Finset (V × V) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ ¬ G.Adj p.1 p.2
  let Rng : Finset (ℕ × ℕ) :=
    Finset.range (Fintype.card V + 1) ×ˢ Finset.range (Fintype.card V + 1)
  have hmaps : ∀ p ∈ S, (G.degree p.1, G.degree p.2) ∈ Rng := by
    intro p _
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (G.degree_lt_card_verts p.1)),
       Finset.mem_range.mpr (Nat.lt_succ_of_lt (G.degree_lt_card_verts p.2))⟩
  change (∑ p ∈ S, g (G.degree p.1) (G.degree p.2)) = _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ q ∈ Rng,
      (∑ p ∈ S.filter (fun p ↦ (G.degree p.1, G.degree p.2) = q),
        g (G.degree p.1) (G.degree p.2)) =
        orderedNonAdjDegreeCount G q.1 q.2 • g q.1 q.2 := by
    rintro ⟨i, j⟩ _
    have hconst :
        (∑ p ∈ S.filter (fun p ↦ (G.degree p.1, G.degree p.2) = (i, j)),
          g (G.degree p.1) (G.degree p.2)) =
          ∑ _p ∈ S.filter (fun p ↦ (G.degree p.1, G.degree p.2) = (i, j)), g i j :=
      Finset.sum_congr rfl fun p hp ↦ by
        rcases Prod.mk.inj (Finset.mem_filter.mp hp).2 with ⟨h1, h2⟩
        rw [h1, h2]
    have hfilt :
        S.filter (fun p ↦ (G.degree p.1, G.degree p.2) = (i, j)) =
          (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
            ¬ G.Adj p.1 p.2 ∧ G.degree p.1 = i ∧ G.degree p.2 = j := by
      ext p
      simp [S, Prod.mk.injEq]
    rw [hconst, Finset.sum_const, hfilt, orderedNonAdjDegreeCount_def]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_product]

/-- Counting identity partitioning all ordered pairs `(u, v)` of degrees `(i, j)` into nonadjacent
and adjacent pairs. -/
theorem orderedNonAdjDegreeCount_add_orderedAdj_eq_mul (i j : ℕ) :
    orderedNonAdjDegreeCount G i j +
      ((Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
        G.Adj p.1 p.2 ∧ G.degree p.1 = i ∧ G.degree p.2 = j).card =
      G.degreeCount i * G.degreeCount j := by
  let A : Finset (V × V) :=
    (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
      G.degree p.1 = i ∧ G.degree p.2 = j
  have hprod : A = (Finset.univ.filter fun u : V ↦ G.degree u = i) ×ˢ
      (Finset.univ.filter fun v : V ↦ G.degree v = j) := by
    ext ⟨u, v⟩
    simp [A]
  have hpart := A.card_filter_add_card_filter_not (fun p : V × V ↦ G.Adj p.1 p.2)
  have h1 : (A.filter fun p : V × V ↦ ¬ G.Adj p.1 p.2) =
      (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
        ¬ G.Adj p.1 p.2 ∧ G.degree p.1 = i ∧ G.degree p.2 = j := by
    ext p
    simp [A, and_comm]
  have h2 : (A.filter fun p : V × V ↦ G.Adj p.1 p.2) =
      (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦
        G.Adj p.1 p.2 ∧ G.degree p.1 = i ∧ G.degree p.2 = j := by
    ext p
    simp [A, and_comm]
  rw [orderedNonAdjDegreeCount_def, ← h1, ← h2, add_comm, hpart, hprod, Finset.card_product,
    degreeCount_def, degreeCount_def]

end OrderedNonAdjDegreeCount

/-! ### Bivariate substitution and range-sum API for `PaperLib.SimpleGraph.mPolynomial` -/

section BivariateSubstitution

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Representation of `mPolynomial G R` over `Finset.range (|V| + 1)` and
`Finset.Ico i (|V| + 1)` using `Polynomial.CC`, `Polynomial.Bivariate.bivarX`, and `Y`. -/
theorem mPolynomial_eq_sum_range (R : Type*) [CommSemiring R] :
    mPolynomial G R =
      ∑ i ∈ Finset.range (Fintype.card V + 1),
        ∑ j ∈ Finset.Ico i (Fintype.card V + 1),
          Polynomial.CC (edgeDegreeCount G i j : R) *
            (Polynomial.Bivariate.bivarX : R[X][Y]) ^ i * (Y : R[X][Y]) ^ j := by
  rw [mPolynomial_def G R]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.Bivariate.bivarX_def, ← Polynomial.C_pow, ← Polynomial.C_mul,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial]

/-- Bivariate algebra evaluation `(mPolynomial G R).aevalAeval a b` as a grouped sum over
`Finset.range (Fintype.card V + 1)` and `Finset.Ico i (Fintype.card V + 1)`. -/
theorem aevalAeval_mPolynomial {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (a b : A) :
    (mPolynomial G R).aevalAeval a b =
      ∑ i ∈ Finset.range (Fintype.card V + 1),
        ∑ j ∈ Finset.Ico i (Fintype.card V + 1),
          (edgeDegreeCount G i j : A) * a ^ i * b ^ j := by
  rw [mPolynomial_eq_sum_range G R, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_pow, Polynomial.Bivariate.aevalAeval_bivarX,
    Polynomial.aevalAeval_Y, Polynomial.aevalAeval_C, Polynomial.aeval_C, map_natCast]

/-- Bivariate algebra evaluation `(mPolynomial G R).aevalAeval a b` as an edge sum over
`G.edgeFinset`. -/
theorem aevalAeval_mPolynomial_eq_sum_edgeFinset {R A : Type*} [CommSemiring R] [CommSemiring A]
    [Algebra R A] (a b : A) :
    (mPolynomial G R).aevalAeval a b =
      ∑ e ∈ G.edgeFinset,
        a ^ (edgeOrderedDegrees G e).1 * b ^ (edgeOrderedDegrees G e).2 := by
  rw [aevalAeval_mPolynomial G a b,
    sum_edgeFinset_min_max_degree_eq_sum_edgeDegreeCount G (fun i j ↦ a ^ i * b ^ j)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nsmul_eq_mul, mul_assoc]

/-- Evaluating `degreePoly G R` at the inner bivariate indeterminate `bivarX : R[X][Y]` embeds
`degreePoly G R` via `Polynomial.C`. -/
theorem aeval_bivarX_degreePoly (R : Type*) [CommSemiring R] :
    Polynomial.aeval (Polynomial.Bivariate.bivarX : R[X][Y]) (degreePoly G R) =
      Polynomial.C (degreePoly G R) := by
  rw [aeval_degreePoly_eq_sum_univ G, degreePoly_eq_sum_univ G R, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Polynomial.Bivariate.bivarX_def, map_pow]

/-- Evaluating `degreePoly G R` at the outer bivariate indeterminate `Y : R[X][Y]` embeds
`degreePoly G R` via `Polynomial.Bivariate.embedY`. -/
theorem aeval_Y_degreePoly (R : Type*) [CommSemiring R] :
    Polynomial.aeval (Y : R[X][Y]) (degreePoly G R) =
      Polynomial.Bivariate.embedY (degreePoly G R) := by
  rw [aeval_degreePoly_eq_sum_univ G, degreePoly_eq_sum_univ G R, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_pow, Polynomial.Bivariate.embedY_X]

/-- Substituting `(bivarX, Y)` back into `mPolynomial G R` via `aevalAeval` recovers
`mPolynomial G R` itself (confirming the canonical `Algebra R R[X][Y]` structure). -/
@[grind =]
theorem aevalAeval_bivarX_Y_mPolynomial (R : Type*) [CommSemiring R] :
    (mPolynomial G R).aevalAeval (Polynomial.Bivariate.bivarX : R[X][Y]) (Y : R[X][Y]) =
      mPolynomial G R := by
  rw [aevalAeval_mPolynomial_eq_sum_edgeFinset G, mPolynomial_eq_sum_edgeFinset G R]

/-- Swapping `(bivarX, Y)` via `aevalAeval` evaluates `mPolynomial G R` to
`Polynomial.Bivariate.swap (mPolynomial G R)`. -/
theorem aevalAeval_Y_bivarX_mPolynomial (R : Type*) [CommSemiring R] :
    (mPolynomial G R).aevalAeval (Y : R[X][Y]) (Polynomial.Bivariate.bivarX : R[X][Y]) =
      Polynomial.Bivariate.swap (mPolynomial G R) := by
  rw [Polynomial.Bivariate.swap_apply, Polynomial.Bivariate.bivarX_def]

end BivariateSubstitution

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-- On the 3-vertex path `pathGraph 3`, there are two vertices of degree `1`, one vertex of
degree `2`, and no vertices of degree `0`. -/
theorem degreeCount_pathGraph_three :
    (pathGraph 3).degreeCount 0 = 0 ∧
      (pathGraph 3).degreeCount 1 = 2 ∧
      (pathGraph 3).degreeCount 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [degreeCount_def] <;> decide

/-- Explicit degree polynomial of `pathGraph 3` over any semiring `R`:
`D_R(P_3; X) = 2 X + X ^ 2`. -/
theorem degreePoly_pathGraph_three (R : Type*) [Semiring R] :
    degreePoly (pathGraph 3) R =
      Polynomial.monomial 1 (2 : R) + Polynomial.monomial 2 (1 : R) := by
  rw [degreePoly_def, Fintype.card_fin]
  have h0 : (pathGraph 3).degreeCount 0 = 0 := degreeCount_pathGraph_three.1
  have h1 : (pathGraph 3).degreeCount 1 = 2 := degreeCount_pathGraph_three.2.1
  have h2 : (pathGraph 3).degreeCount 2 = 1 := degreeCount_pathGraph_three.2.2
  have h3 : (pathGraph 3).degreeCount 3 = 0 :=
    (pathGraph 3).degreeCount_eq_zero_of_card_le (by simp)
  simp [Finset.sum_range_succ, h0, h1, h2, h3]

/-- On `pathGraph 3`, there are `4` ordered nonadjacent pairs of `(1, 1)`-type vertices (the two
endpoints with themselves and with each other), `1` of `(2, 2)`-type (the center with itself), and
`0` of `(1, 2)`-type (every endpoint is adjacent to the center). -/
theorem orderedNonAdjDegreeCount_pathGraph_three :
    orderedNonAdjDegreeCount (pathGraph 3) 1 1 = 4 ∧
      orderedNonAdjDegreeCount (pathGraph 3) 2 2 = 1 ∧
      orderedNonAdjDegreeCount (pathGraph 3) 1 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [orderedNonAdjDegreeCount_def] <;> decide

/-- On the triangle `⊤ : SimpleGraph (Fin 3)`, all three vertices have degree `2`. -/
theorem degreeCount_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).degreeCount 2 = 3 ∧
      (⊤ : SimpleGraph (Fin 3)).degreeCount 0 = 0 := by
  refine ⟨?_, ?_⟩ <;> rw [degreeCount_def] <;> decide

/-- Explicit degree polynomial of the triangle `⊤ : SimpleGraph (Fin 3)`:
`D_R(K_3; X) = 3 X ^ 2`. -/
theorem degreePoly_top_fin_three (R : Type*) [Semiring R] :
    degreePoly (⊤ : SimpleGraph (Fin 3)) R = Polynomial.monomial 2 (3 : R) := by
  rw [degreePoly_def, Fintype.card_fin]
  simp [Finset.sum_range_succ]

/-- On the triangle `⊤ : SimpleGraph (Fin 3)`, only the `3` diagonal pairs `(v, v)` are
nonadjacent, all of degree type `(2, 2)`. -/
theorem orderedNonAdjDegreeCount_top_fin_three :
    orderedNonAdjDegreeCount (⊤ : SimpleGraph (Fin 3)) 2 2 = 3 := by
  rw [orderedNonAdjDegreeCount_def]
  decide

/-- Explicit degree polynomial of the 3-vertex empty graph `⊥ : SimpleGraph (Fin 3)`:
`D_R(E_3; X) = C 3`. -/
theorem degreePoly_bot_fin_three (R : Type*) [Semiring R] :
    degreePoly (⊥ : SimpleGraph (Fin 3)) R = Polynomial.C (3 : R) := by
  rw [degreePoly_bot, Fintype.card_fin]
  norm_cast

/-- On the 3-vertex empty graph `⊥ : SimpleGraph (Fin 3)`, all `9` ordered vertex pairs are
nonadjacent of degree type `(0, 0)`. -/
theorem orderedNonAdjDegreeCount_bot_fin_three :
    orderedNonAdjDegreeCount (⊥ : SimpleGraph (Fin 3)) 0 0 = 9 := by
  rw [orderedNonAdjDegreeCount_def]
  decide

end Witnesses

end PaperLib.SimpleGraph
