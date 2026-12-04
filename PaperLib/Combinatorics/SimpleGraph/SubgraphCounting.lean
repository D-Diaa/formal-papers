module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite

import PaperLib.Analysis.Complex.GraceWalshSzego.AsanoProduct
import PaperLib.Analysis.Complex.GraceWalshSzego.SymmetricDiag
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Subgraph Counting Polynomials and Wagner's Zero-Locus Theorem

This module formalizes vertex-degree subgraph counting evaluations `SimpleGraph.subgraphCountEval`,
generating polynomials `SimpleGraph.subgraphCountPoly`, and local key polynomials
`SimpleGraph.keyPoly` on finite simple graphs, together with Wagner's zero-locus theorem
(`SimpleGraph.subgraphCountPoly_ne_zero_of_ball`,
`SimpleGraph.subgraphCountPoly_ne_zero_of_outer`, and
`SimpleGraph.norm_eq_of_subgraphCountPoly_eq_zero`), connecting the open-disk Grace--Walsh--Szegő
and Asano--Ruelle theory from `PaperLib.Analysis.Complex.GraceWalshSzego.SymmetricDiag` and
`PaperLib.Analysis.Complex.GraceWalshSzego.AsanoProduct` to edge-subset sums compatible with
`SimpleGraph.NormalFactorGraph`.

We also include a positive unit-circle witness on `SimpleGraph.cycleGraph 3` and a sharpness
counterexample on `⊤ : SimpleGraph (Fin 4)` (`K₄`) showing that the top-coefficient hypothesis
`∀ v, x v (G.degree v) ≠ 0` is strictly necessary for the exterior and circle statements of
Wagner's theorem.

## Main declarations

* `SimpleGraph.keyPoly`, `SimpleGraph.keyPoly_def`, `SimpleGraph.keyPoly_bot`,
  `SimpleGraph.eval_keyPoly`, `SimpleGraph.coeff_keyPoly`, `SimpleGraph.coeff_keyPoly_zero`,
  `SimpleGraph.coeff_keyPoly_degree`, `SimpleGraph.natDegree_keyPoly_le`,
  `SimpleGraph.eval_keyPoly_dual`, `SimpleGraph.eval_keyPoly_dual_zero`.
* `SimpleGraph.subgraphCountEval`, `SimpleGraph.subgraphCountEval_def`,
  `SimpleGraph.subgraphCountEval_bot`.
* `SimpleGraph.subgraphCountPoly`, `SimpleGraph.subgraphCountPoly_def`,
  `SimpleGraph.subgraphCountPoly_bot`, `SimpleGraph.eval_subgraphCountPoly_one`,
  `SimpleGraph.sum_card_filter_mem_eq_two_mul_card`,
  `SimpleGraph.eval_subgraphCountPoly_eq_subgraphCountEval_pow`,
  `SimpleGraph.natDegree_subgraphCountPoly_le`, `SimpleGraph.coeff_subgraphCountPoly`,
  `SimpleGraph.coeff_subgraphCountPoly_zero`,
  `SimpleGraph.coeff_subgraphCountPoly_two_mul_edges`,
  `SimpleGraph.natDegree_subgraphCountPoly_eq_two_mul_edges`,
  `SimpleGraph.leadingCoeff_subgraphCountPoly`,
  `SimpleGraph.coeff_subgraphCountPoly_dual`, `SimpleGraph.coeff_subgraphCountPoly_symm`,
  `SimpleGraph.eval_subgraphCountPoly_dual`.
* `SimpleGraph.subgraphCountPoly_ne_zero_of_ball`,
  `SimpleGraph.subgraphCountPoly_ne_zero_of_outer`,
  `SimpleGraph.norm_eq_of_subgraphCountPoly_eq_zero`,
  `SimpleGraph.norm_eq_one_of_subgraphCountPoly_eq_zero`,
  `SimpleGraph.norm_eq_one_of_subgraphCountPoly_eq_zero_of_symm`.
* Witnesses: `SimpleGraph.subgraphCountPoly_cycleGraph_three_even`,
  `SimpleGraph.subgraphCountPoly_cycleGraph_three_witness`,
  `SimpleGraph.subgraphCountPoly_top_finFour_witness`,
  `SimpleGraph.not_wagner_outer_circle_without_top_nonzero`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

private lemma eval_finset_sum {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → Polynomial R) (z : R) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z :=
  map_sum (Polynomial.evalRingHom z) f s

section KeyPoly

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertex key polynomial
`∑ k ∈ Finset.range (G.degree v + 1), (G.degree v).choose k * x v k * X ^ k` at vertex `v` in
`G`. -/
noncomputable def keyPoly {R : Type*} [CommSemiring R] (x : V → ℕ → R) (v : V) :
    Polynomial R :=
  ∑ k ∈ Finset.range (G.degree v + 1),
    Polynomial.C (((G.degree v).choose k : R) * x v k) * Polynomial.X ^ k

/-- Definitional equality for `SimpleGraph.keyPoly`. -/
theorem keyPoly_def {R : Type*} [CommSemiring R] (x : V → ℕ → R) (v : V) :
    G.keyPoly x v =
      ∑ k ∈ Finset.range (G.degree v + 1),
        Polynomial.C (((G.degree v).choose k : R) * x v k) * Polynomial.X ^ k := rfl

/-- On the edgeless graph `⊥`, the vertex key polynomial simplifies to the constant `x v 0`. -/
@[simp]
theorem keyPoly_bot {R : Type*} [CommSemiring R] (x : V → ℕ → R) (v : V) :
    (⊥ : SimpleGraph V).keyPoly x v = Polynomial.C (x v 0) := by
  simp [keyPoly_def]

/-- Evaluation formula for the vertex key polynomial `G.keyPoly x v`. -/
@[simp, grind =]
theorem eval_keyPoly {R : Type*} [CommSemiring R] (x : V → ℕ → R) (v : V) (z : R) :
    (G.keyPoly x v).eval z =
      ∑ k ∈ Finset.range (G.degree v + 1), ((G.degree v).choose k : R) * x v k * z ^ k := by
  rw [keyPoly_def, eval_finset_sum]
  simp

/-- Coefficient formula for `G.keyPoly x v`. -/
theorem coeff_keyPoly {R : Type*} [CommSemiring R] (x : V → ℕ → R) (v : V) (k : ℕ) :
    (G.keyPoly x v).coeff k =
      if k ≤ G.degree v then ((G.degree v).choose k : R) * x v k else 0 := by
  rw [keyPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hk : k ≤ G.degree v
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ G.degree v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [show k ≠ j from fun h ↦ hk (h ▸ hj_le)]

/-- Constant term of `G.keyPoly x v` equals `x v 0`. -/
theorem coeff_keyPoly_zero {R : Type*} [CommSemiring R] (x : V → ℕ → R) (v : V) :
    (G.keyPoly x v).coeff 0 = x v 0 := by
  simp [coeff_keyPoly]

/-- Top-degree coefficient (`G.degree v`) of `G.keyPoly x v` equals `x v (G.degree v)`. -/
theorem coeff_keyPoly_degree {R : Type*} [CommSemiring R] (x : V → ℕ → R) (v : V) :
    (G.keyPoly x v).coeff (G.degree v) = x v (G.degree v) := by
  simp [coeff_keyPoly]

/-- Degree bound `(G.keyPoly x v).natDegree ≤ G.degree v`. -/
theorem natDegree_keyPoly_le {R : Type*} [CommSemiring R] (x : V → ℕ → R) (v : V) :
    (G.keyPoly x v).natDegree ≤ G.degree v := by
  rw [keyPoly_def]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
  dsimp only [Function.comp_apply]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Reciprocal evaluation identity for `G.keyPoly`. -/
theorem eval_keyPoly_dual {R : Type*} [Field R] (x : V → ℕ → R) (v : V)
    {z : R} (hz : z ≠ 0) :
    z ^ G.degree v * (G.keyPoly (fun v k ↦ x v (G.degree v - k)) v).eval z⁻¹ =
      (G.keyPoly x v).eval z := by
  rw [eval_keyPoly, eval_keyPoly, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ G.degree v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : G.degree v + 1 - 1 - k = G.degree v - k := by omega
  rw [hsub, Nat.choose_symm hk_le, Nat.sub_sub_self hk_le]
  have hpow : z ^ G.degree v * (z⁻¹) ^ (G.degree v - k) = z ^ k := by
    have hsplit : G.degree v = k + (G.degree v - k) := by omega
    conv_lhs =>
      lhs
      rw [hsplit]
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
  linear_combination (((G.degree v).choose k : R) * x v k) * hpow

/-- Evaluation at `0` of the dual key polynomial equals `x v (G.degree v)`. -/
theorem eval_keyPoly_dual_zero {R : Type*} [CommSemiring R] (x : V → ℕ → R) (v : V) :
    (G.keyPoly (fun v k ↦ x v (G.degree v - k)) v).eval 0 = x v (G.degree v) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_keyPoly_zero]
  simp

end KeyPoly

section SubgraphCount

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertex-degree weighted subgraph sum `∑ A ⊆ E(G), ∏ v, x v (deg_A(v))` over all edge
subsets `A ∈ G.edgeFinset.powerset`. -/
def subgraphCountEval {R : Type*} [CommSemiring R] (x : V → ℕ → R) : R :=
  ∑ A ∈ G.edgeFinset.powerset, ∏ v : V, x v #{e ∈ A | v ∈ e}

/-- Definitional equality for `SimpleGraph.subgraphCountEval`. -/
theorem subgraphCountEval_def {R : Type*} [CommSemiring R] (x : V → ℕ → R) :
    G.subgraphCountEval x =
      ∑ A ∈ G.edgeFinset.powerset, ∏ v : V, x v #{e ∈ A | v ∈ e} := rfl

/-- The subgraph counting polynomial `∑ A ⊆ E(G), (∏ v, x v (deg_A(v))) * X ^ (2 * #A)`. -/
noncomputable def subgraphCountPoly {R : Type*} [CommSemiring R] (x : V → ℕ → R) :
    Polynomial R :=
  ∑ A ∈ G.edgeFinset.powerset,
    Polynomial.C (∏ v : V, x v #{e ∈ A | v ∈ e}) * Polynomial.X ^ (2 * #A)

/-- Definitional equality for `SimpleGraph.subgraphCountPoly`. -/
theorem subgraphCountPoly_def {R : Type*} [CommSemiring R] (x : V → ℕ → R) :
    G.subgraphCountPoly x =
      ∑ A ∈ G.edgeFinset.powerset,
        Polynomial.C (∏ v : V, x v #{e ∈ A | v ∈ e}) * Polynomial.X ^ (2 * #A) := rfl

/-- On the edgeless graph `⊥`, `subgraphCountEval` reduces to `∏ v, x v 0`. -/
@[simp]
theorem subgraphCountEval_bot {R : Type*} [CommSemiring R] (x : V → ℕ → R) :
    (⊥ : SimpleGraph V).subgraphCountEval x = ∏ v : V, x v 0 := by
  rw [subgraphCountEval_def, Finset.sum_eq_single ∅]
  · simp
  · intro A hA hAne
    exfalso
    rcases Finset.nonempty_iff_ne_empty.mpr hAne with ⟨e, he⟩
    have heG := Finset.mem_powerset.mp hA he
    simp at heG
  · intro hnot
    exact absurd (Finset.empty_mem_powerset _) hnot

/-- On the edgeless graph `⊥`, `subgraphCountPoly` reduces to the constant `C (∏ v, x v 0)`. -/
@[simp]
theorem subgraphCountPoly_bot {R : Type*} [CommSemiring R] (x : V → ℕ → R) :
    (⊥ : SimpleGraph V).subgraphCountPoly x = Polynomial.C (∏ v : V, x v 0) := by
  rw [subgraphCountPoly_def, Finset.sum_eq_single ∅]
  · simp
  · intro A hA hAne
    exfalso
    rcases Finset.nonempty_iff_ne_empty.mpr hAne with ⟨e, he⟩
    have heG := Finset.mem_powerset.mp hA he
    simp at heG
  · intro hnot
    exact absurd (Finset.empty_mem_powerset _) hnot

private lemma card_filter_edgeFinset_mem_eq_degree (v : V) :
    #{e ∈ G.edgeFinset | v ∈ e} = G.degree v := by
  rw [← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree]

private lemma card_filter_sdiff_mem_eq_degree_sub {A : Finset (Sym2 V)}
    (hA : A ⊆ G.edgeFinset) (v : V) :
    #{e ∈ G.edgeFinset \ A | v ∈ e} = G.degree v - #{e ∈ A | v ∈ e} := by
  have hdisj : Disjoint {e ∈ G.edgeFinset \ A | v ∈ e} {e ∈ A | v ∈ e} := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he1).1).2 (Finset.mem_filter.mp he2).1
  have hunion :
      {e ∈ G.edgeFinset \ A | v ∈ e} ∪ {e ∈ A | v ∈ e} = {e ∈ G.edgeFinset | v ∈ e} := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨⟨heG, _⟩, hv⟩ | ⟨heA, hv⟩)
      · exact ⟨heG, hv⟩
      · exact ⟨hA heA, hv⟩
    · rintro ⟨heG, hv⟩
      by_cases heA : e ∈ A
      · exact Or.inr ⟨heA, hv⟩
      · exact Or.inl ⟨⟨heG, heA⟩, hv⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, card_filter_edgeFinset_mem_eq_degree] at hcard
  omega

private lemma card_filter_mem_le_degree {A : Finset (Sym2 V)}
    (hA : A ⊆ G.edgeFinset) (v : V) :
    #{e ∈ A | v ∈ e} ≤ G.degree v := by
  rw [← card_filter_edgeFinset_mem_eq_degree G v]
  exact Finset.card_le_card (Finset.filter_subset_filter _ hA)

/-- Handshaking identity on any edge subset `A ⊆ G.edgeFinset`: the sum of subgraph degrees
`#{e ∈ A | v ∈ e}` over `v : V` equals `2 * #A`. -/
theorem sum_card_filter_mem_eq_two_mul_card {A : Finset (Sym2 V)}
    (hA : A ∈ G.edgeFinset.powerset) :
    ∑ v : V, #{e ∈ A | v ∈ e} = 2 * #A := by
  have hsub : A ⊆ G.edgeFinset := Finset.mem_powerset.mp hA
  have h1 : ∀ v : V, #{e ∈ A | v ∈ e} = ∑ e ∈ A, if v ∈ e then 1 else 0 := fun v ↦ by
    rw [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ e ∈ A, (∑ v : V, if v ∈ e then 1 else 0) = 2 := fun e he ↦ by
    rw [← Finset.card_filter]
    have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ e) = e.toFinset := by
      ext v; simp
    rw [hfilt]
    exact Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeFinset (hsub he))
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Evaluating `G.subgraphCountPoly x` at `1` recovers `G.subgraphCountEval x`. -/
@[simp, grind =]
theorem eval_subgraphCountPoly_one {R : Type*} [CommSemiring R] (x : V → ℕ → R) :
    (G.subgraphCountPoly x).eval 1 = G.subgraphCountEval x := by
  rw [subgraphCountPoly_def, subgraphCountEval_def, eval_finset_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one]

/-- Evaluating `G.subgraphCountPoly x` at `z` equals `G.subgraphCountEval` with twisted weights
`v ↦ k ↦ x v k * z ^ k`. -/
theorem eval_subgraphCountPoly_eq_subgraphCountEval_pow {R : Type*} [CommSemiring R]
    (x : V → ℕ → R) (z : R) :
    (G.subgraphCountPoly x).eval z = G.subgraphCountEval (fun v k ↦ x v k * z ^ k) := by
  rw [subgraphCountPoly_def, subgraphCountEval_def, eval_finset_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← G.sum_card_filter_mem_eq_two_mul_card hA, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]

/-- Upper degree bound: `(G.subgraphCountPoly x).natDegree ≤ 2 * #G.edgeFinset`. -/
theorem natDegree_subgraphCountPoly_le {R : Type*} [CommSemiring R] (x : V → ℕ → R) :
    (G.subgraphCountPoly x).natDegree ≤ 2 * #G.edgeFinset := by
  rw [subgraphCountPoly_def]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun A hA ↦ ?_⟩
  dsimp only [Function.comp_apply]
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  exact Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.mem_powerset.mp hA))

/-- Coefficient formula for `G.subgraphCountPoly x` at degree `j`. -/
theorem coeff_subgraphCountPoly {R : Type*} [CommSemiring R] (x : V → ℕ → R) (j : ℕ) :
    (G.subgraphCountPoly x).coeff j =
      ∑ A ∈ G.edgeFinset.powerset with 2 * #A = j, ∏ v : V, x v #{e ∈ A | v ∈ e} := by
  rw [subgraphCountPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow, Finset.sum_filter, eq_comm (a := j)]

/-- Constant term of `G.subgraphCountPoly x`: coefficient at `0` equals `∏ v, x v 0`. -/
@[simp, grind =]
theorem coeff_subgraphCountPoly_zero {R : Type*} [CommSemiring R] (x : V → ℕ → R) :
    (G.subgraphCountPoly x).coeff 0 = ∏ v : V, x v 0 := by
  rw [coeff_subgraphCountPoly]
  have hfilt : (G.edgeFinset.powerset.filter fun A ↦ 2 * #A = 0) = {∅} := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨_, h0⟩; exact Finset.card_eq_zero.mp (by omega)
    · rintro rfl; exact ⟨Finset.empty_subset _, by simp⟩
  rw [hfilt, Finset.sum_singleton]
  simp

/-- Top coefficient of `G.subgraphCountPoly x`: coefficient at `2 * #G.edgeFinset` equals
`∏ v, x v (G.degree v)`. -/
@[simp, grind =]
theorem coeff_subgraphCountPoly_two_mul_edges {R : Type*} [CommSemiring R] (x : V → ℕ → R) :
    (G.subgraphCountPoly x).coeff (2 * #G.edgeFinset) = ∏ v : V, x v (G.degree v) := by
  rw [coeff_subgraphCountPoly]
  have hfilt :
      (G.edgeFinset.powerset.filter fun A ↦ 2 * #A = 2 * #G.edgeFinset) = {G.edgeFinset} := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hcard⟩; exact Finset.eq_of_subset_of_card_le hsub (by omega)
    · rintro rfl; exact ⟨Subset.rfl, rfl⟩
  rw [hfilt, Finset.sum_singleton]
  refine Finset.prod_congr rfl fun v _ ↦ congrArg (x v) (card_filter_edgeFinset_mem_eq_degree G v)

/-- Exact degree of `G.subgraphCountPoly x` when `∀ v, x v (G.degree v) ≠ 0` over a commutative
semiring with no zero divisors. -/
theorem natDegree_subgraphCountPoly_eq_two_mul_edges {R : Type*} [CommSemiring R]
    [NoZeroDivisors R] {x : V → ℕ → R} (hx : ∀ v : V, x v (G.degree v) ≠ 0) :
    (G.subgraphCountPoly x).natDegree = 2 * #G.edgeFinset := by
  refine le_antisymm (G.natDegree_subgraphCountPoly_le x) ?_
  rcases isEmpty_or_nonempty V with _ | hNe
  · have hedge : G.edgeFinset = ∅ := by
      rw [edgeFinset_eq_empty]
      exact Subsingleton.elim _ _
    simp [hedge]
  · obtain ⟨v₀⟩ := hNe
    have : Nontrivial R := ⟨⟨x v₀ (G.degree v₀), 0, hx v₀⟩⟩
    have hnz : (G.subgraphCountPoly x).coeff (2 * #G.edgeFinset) ≠ 0 := by
      rw [coeff_subgraphCountPoly_two_mul_edges]
      exact Finset.prod_ne_zero_iff.mpr fun v _ ↦ hx v
    exact Polynomial.le_natDegree_of_ne_zero hnz

/-- Leading coefficient of `G.subgraphCountPoly x` when `∀ v, x v (G.degree v) ≠ 0`. -/
theorem leadingCoeff_subgraphCountPoly {R : Type*} [CommSemiring R] [NoZeroDivisors R]
    {x : V → ℕ → R} (hx : ∀ v : V, x v (G.degree v) ≠ 0) :
    (G.subgraphCountPoly x).leadingCoeff = ∏ v : V, x v (G.degree v) := by
  rw [Polynomial.leadingCoeff, G.natDegree_subgraphCountPoly_eq_two_mul_edges hx,
    G.coeff_subgraphCountPoly_two_mul_edges]

/-- Coefficient duality under complementing edge subsets `A ↦ G.edgeFinset \ A`. -/
theorem coeff_subgraphCountPoly_dual {R : Type*} [CommSemiring R] (x : V → ℕ → R)
    {j : ℕ} (hj : j ≤ 2 * #G.edgeFinset) :
    (G.subgraphCountPoly (fun v k ↦ x v (G.degree v - k))).coeff (2 * #G.edgeFinset - j) =
      (G.subgraphCountPoly x).coeff j := by
  rw [coeff_subgraphCountPoly, coeff_subgraphCountPoly]
  refine Finset.sum_bij (fun A _ ↦ G.edgeFinset \ A) ?_ ?_ ?_ ?_
  · intro A hA
    have hsub : A ⊆ G.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    have hcard_eq : 2 * #A = 2 * #G.edgeFinset - j := (Finset.mem_filter.mp hA).2
    have hA_le : #A ≤ #G.edgeFinset := Finset.card_le_card hsub
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  · intro A₁ hA₁ A₂ hA₂ heq
    have hsub₁ : A₁ ⊆ G.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₁).1
    have hsub₂ : A₂ ⊆ G.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hA₂).1
    have hcomp := congrArg (G.edgeFinset \ ·) heq
    rwa [Finset.sdiff_sdiff_eq_self hsub₁, Finset.sdiff_sdiff_eq_self hsub₂] at hcomp
  · intro B hB
    have hsub : B ⊆ G.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
    have hcard_eq : 2 * #B = j := (Finset.mem_filter.mp hB).2
    refine ⟨G.edgeFinset \ B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
      ?_⟩, Finset.sdiff_sdiff_eq_self hsub⟩
    rw [Finset.card_sdiff_of_subset hsub]
    have hB_le : #B ≤ #G.edgeFinset := Finset.card_le_card hsub
    omega
  · intro A hA
    have hsub : A ⊆ G.edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    refine Finset.prod_congr rfl fun v _ ↦ congrArg (x v) ?_
    rw [card_filter_sdiff_mem_eq_degree_sub G hsub v]

/-- Coefficient palindrome symmetry of `G.subgraphCountPoly x` when every vertex weight satisfies
`x v (G.degree v - k) = x v k` for `k ≤ G.degree v`. -/
theorem coeff_subgraphCountPoly_symm {R : Type*} [CommSemiring R] {x : V → ℕ → R}
    (hsym : ∀ v : V, ∀ k ≤ G.degree v, x v (G.degree v - k) = x v k)
    {j : ℕ} (hj : j ≤ 2 * #G.edgeFinset) :
    (G.subgraphCountPoly x).coeff (2 * #G.edgeFinset - j) = (G.subgraphCountPoly x).coeff j := by
  have heq : G.subgraphCountPoly (fun v k ↦ x v (G.degree v - k)) = G.subgraphCountPoly x := by
    rw [subgraphCountPoly_def, subgraphCountPoly_def]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    congr 2
    refine Finset.prod_congr rfl fun v _ ↦ hsym v _
      (card_filter_mem_le_degree G (Finset.mem_powerset.mp hA) v)
  have hdual := G.coeff_subgraphCountPoly_dual x hj
  rwa [heq] at hdual

/-- Reciprocal evaluation identity for `G.subgraphCountPoly` under edge-subset complementation. -/
theorem eval_subgraphCountPoly_dual {R : Type*} [Field R] (x : V → ℕ → R)
    {z : R} (hz : z ≠ 0) :
    z ^ (2 * #G.edgeFinset) *
        (G.subgraphCountPoly (fun v k ↦ x v (G.degree v - k))).eval z⁻¹ =
      (G.subgraphCountPoly x).eval z := by
  rw [subgraphCountPoly_def, subgraphCountPoly_def, eval_finset_sum, eval_finset_sum,
    Finset.mul_sum]
  refine Finset.sum_bij (fun A _ ↦ G.edgeFinset \ A) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro A₁ hA₁ A₂ hA₂ heq
    have hsub₁ : A₁ ⊆ G.edgeFinset := Finset.mem_powerset.mp hA₁
    have hsub₂ : A₂ ⊆ G.edgeFinset := Finset.mem_powerset.mp hA₂
    have hcomp := congrArg (G.edgeFinset \ ·) heq
    rwa [Finset.sdiff_sdiff_eq_self hsub₁, Finset.sdiff_sdiff_eq_self hsub₂] at hcomp
  · intro B hB
    have hsub : B ⊆ G.edgeFinset := Finset.mem_powerset.mp hB
    exact ⟨G.edgeFinset \ B, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self hsub⟩
  · intro A hA
    have hsub : A ⊆ G.edgeFinset := Finset.mem_powerset.mp hA
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hprod :
        (∏ v : V, x v (G.degree v - #{e ∈ A | v ∈ e})) =
          ∏ v : V, x v #{e ∈ G.edgeFinset \ A | v ∈ e} := by
      refine Finset.prod_congr rfl fun v _ ↦ congrArg (x v) ?_
      rw [card_filter_sdiff_mem_eq_degree_sub G hsub v]
    have hpow :
        z ^ (2 * #G.edgeFinset) * (z⁻¹) ^ (2 * #A) = z ^ (2 * #(G.edgeFinset \ A)) := by
      have hA_le : #A ≤ #G.edgeFinset := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hsub]
      have hsplit : 2 * #G.edgeFinset = 2 * (#G.edgeFinset - #A) + 2 * #A := by omega
      rw [hsplit, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz, one_pow, mul_one]
    rw [hprod]
    linear_combination (∏ v : V, x v #{e ∈ G.edgeFinset \ A | v ∈ e}) * hpow

end SubgraphCount

section WagnerTheorem

private lemma sum_single_one_apply {ι : Type*} [DecidableEq ι] (S : Finset ι) (j : ι) :
    (∑ i ∈ S, Finsupp.single i (1 : ℕ)) j = if j ∈ S then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply, ih]
    by_cases hja : j = a
    · subst hja; simp [ha]
    · simp [hja]

private lemma sum_single_one_inj {ι : Type*} :
    Function.Injective (fun S : Finset ι ↦ ∑ i ∈ S, Finsupp.single i (1 : ℕ)) := by
  classical
  intro S₁ S₂ h
  ext j
  have hj := congrArg (fun f : ι →₀ ℕ ↦ f j) h
  rw [sum_single_one_apply, sum_single_one_apply] at hj
  by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂ <;> simp_all

private lemma prod_X_eq_monomial {ι R : Type*} [CommSemiring R] (S : Finset ι) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial ι R)) =
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma coeff_prod_X_sum_single {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (S T : Finset ι) :
    (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial ι R)).coeff (∑ i ∈ T, Finsupp.single i 1) =
      if S = T then 1 else 0 := by
  simp [prod_X_eq_monomial, MvPolynomial.coeff_monomial, sum_single_one_inj.eq_iff]

private lemma isMultiaffine_powerset_sum {ι : Type*} (U : Finset ι) (c : Finset ι → ℂ) :
    (∑ B ∈ U.powerset, MvPolynomial.C (c B) * ∏ i ∈ B, MvPolynomial.X i).IsMultiaffine := by
  classical
  rw [MvPolynomial.isMultiaffine_iff]
  intro j
  refine (MvPolynomial.degreeOf_sum_le j _ _).trans (Finset.sup_le fun B _ ↦ ?_)
  refine (MvPolynomial.degreeOf_C_mul_le _ j _).trans ?_
  rw [prod_X_eq_monomial]
  refine MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm), sum_single_one_apply]
  split_ifs <;> simp

private lemma vars_powerset_sum_subset {ι : Type*} (U : Finset ι) (c : Finset ι → ℂ) :
    (∑ B ∈ U.powerset, MvPolynomial.C (c B) * ∏ i ∈ B, MvPolynomial.X i).vars ⊆ U := by
  classical
  intro j hj
  by_contra hjU
  have hdeg0 :
      (∑ B ∈ U.powerset, MvPolynomial.C (c B) * ∏ i ∈ B, MvPolynomial.X i).degreeOf j = 0 := by
    refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sum_le j _ _).trans
      (Finset.sup_le fun B hB ↦ ?_))
    refine (MvPolynomial.degreeOf_C_mul_le _ j _).trans ?_
    rw [prod_X_eq_monomial]
    refine MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm), sum_single_one_apply]
    have hjB : j ∉ B := fun h ↦ hjU (Finset.mem_powerset.mp hB h)
    simp [hjB]
  exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj) hdeg0

private lemma isSymmetric_univ_powerset_card {n : ℕ} (c : ℕ → ℂ) :
    (∑ B : Finset (Fin n), MvPolynomial.C (c #B) * ∏ i ∈ B, MvPolynomial.X i).IsSymmetric := by
  intro π
  rw [map_sum]
  refine Finset.sum_bij (fun B _ ↦ B.image π) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro B₁ _ B₂ _ h; exact Finset.image_injective π.injective h
  · intro B _
    refine ⟨B.image π.symm, Finset.mem_univ _, ?_⟩
    ext i; simp [Finset.mem_image]
  · intro B _
    rw [map_mul, MvPolynomial.rename_C, map_prod, Finset.card_image_of_injective _ π.injective,
      Finset.prod_image (fun a _ b _ h ↦ π.injective h)]
    simp

private lemma diagPoly_univ_powerset_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℕ → ℂ) (v : V) :
    (∑ B : Finset (Fin (G.degree v)),
        MvPolynomial.C (x v #B) * ∏ i ∈ B, MvPolynomial.X i).diagPoly =
      G.keyPoly x v := by
  rw [MvPolynomial.diagPoly_def, map_sum, keyPoly_def]
  have hterm : ∀ B : Finset (Fin (G.degree v)),
      MvPolynomial.aeval (fun _ : Fin (G.degree v) ↦ (Polynomial.X : Polynomial ℂ))
        (MvPolynomial.C (x v #B) * ∏ i ∈ B, MvPolynomial.X i) =
        Polynomial.C (x v #B) * Polynomial.X ^ #B := fun B ↦ by
    simp [Finset.prod_const]
  simp_rw [hterm]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Finset (Fin (G.degree v)))))
    (t := Finset.range (G.degree v + 1)) (g := Finset.card)
    (fun B _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ B)))
    (fun B ↦ Polynomial.C (x v #B) * Polynomial.X ^ #B)
  rw [← hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfilt :
      (Finset.univ.filter fun B : Finset (Fin (G.degree v)) ↦ #B = k) =
        (Finset.univ : Finset (Fin (G.degree v))).powersetCard k := by
    ext B; simp
  have hcon :
      (∑ B ∈ (Finset.univ : Finset (Finset (Fin (G.degree v)))) with #B = k,
          Polynomial.C (x v #B) * Polynomial.X ^ #B) =
        #(Finset.univ.filter fun B : Finset (Fin (G.degree v)) ↦ #B = k) •
          (Polynomial.C (x v k) * Polynomial.X ^ k) := by
    rw [← Finset.sum_const]
    refine Finset.sum_congr rfl fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2]
  rw [hcon, hfilt, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, map_mul, Polynomial.C_eq_natCast, mul_assoc]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Wagner's Subgraph Counting Theorem, Part 1 (Interior Open Disk)**:
for any finite simple graph `G`, vertex weights `x : V → ℕ → ℂ`, and radius `κ : ℝ`, if every
vertex key polynomial `G.keyPoly x v` has no roots in the open disk `‖z‖ < κ`, then
`G.subgraphCountPoly x` has no roots in `‖z‖ < κ`. -/
theorem subgraphCountPoly_ne_zero_of_ball {x : V → ℕ → ℂ} {κ : ℝ}
    (hK : ∀ v : V, ∀ z : ℂ, ‖z‖ < κ → (G.keyPoly x v).eval z ≠ 0)
    {z : ℂ} (hz : ‖z‖ < κ) :
    (G.subgraphCountPoly x).eval z ≠ 0 := by
  have hκ : 0 < κ := lt_of_le_of_lt (norm_nonneg z) hz
  let S : V → Finset ↥G.edgeFinset := fun v ↦ Finset.univ.filter fun e : ↥G.edgeFinset ↦ v ∈ e.1
  let P : V → MvPolynomial ↥G.edgeFinset ℂ := fun v ↦
    ∑ B ∈ (S v).powerset, MvPolynomial.C (x v #B) * ∏ e ∈ B, MvPolynomial.X e
  have hS_card : ∀ v : V, #(S v) = G.degree v := fun v ↦ by
    rw [← card_filter_edgeFinset_mem_eq_degree G v]
    refine Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_
    · intro e he; exact Finset.mem_filter.mpr ⟨e.2, (Finset.mem_filter.mp he).2⟩
    · intro e₁ _ e₂ _ heq; exact Subtype.ext heq
    · intro e he
      exact ⟨⟨e, (Finset.mem_filter.mp he).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩, rfl⟩
  have hP_ma : ∀ v ∈ (Finset.univ : Finset V), (P v).IsMultiaffine := fun v _ ↦
    isMultiaffine_powerset_sum (S v) (fun B ↦ x v #B)
  have hP_vars : ∀ v ∈ (Finset.univ : Finset V), (P v).vars ⊆ S v := fun v _ ↦
    vars_powerset_sum_subset (S v) (fun B ↦ x v #B)
  have hP_ball : ∀ v ∈ (Finset.univ : Finset V),
      ∀ w : ↥G.edgeFinset → ℂ, (∀ e ∈ S v, ‖w e‖ < κ) → (P v).eval w ≠ 0 := by
    intro v _ w hw
    let φ : Fin (G.degree v) ≃ ↥(S v) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, hS_card v])
    let Q : MvPolynomial (Fin (G.degree v)) ℂ :=
      ∑ B : Finset (Fin (G.degree v)), MvPolynomial.C (x v #B) * ∏ i ∈ B, MvPolynomial.X i
    have hQ_ma : Q.IsMultiaffine := by
      simpa [Q, Finset.powerset_univ] using
        isMultiaffine_powerset_sum (Finset.univ : Finset (Fin (G.degree v))) (fun B ↦ x v #B)
    have hQ_sym : Q.IsSymmetric := isSymmetric_univ_powerset_card (x v)
    have hQ_diag : ∀ u : ℂ, ‖u‖ < κ → Q.eval (fun _ ↦ u) ≠ 0 := fun u hu ↦ by
      rw [← MvPolynomial.eval_diagPoly, diagPoly_univ_powerset_card]
      exact hK v u hu
    have hQ_ne := MvPolynomial.eval_ne_zero_of_diag_ne_zero_ball hκ hQ_ma hQ_sym hQ_diag
      (z := fun i ↦ w (φ i).1) (fun i ↦ hw (φ i).1 (φ i).2)
    have hev_eq : (P v).eval w = Q.eval (fun i ↦ w (φ i).1) := by
      simp only [P, Q, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X]
      symm
      let emb : Fin (G.degree v) ↪ ↥G.edgeFinset :=
        ⟨fun i ↦ (φ i).1, fun a b hab ↦ φ.injective (Subtype.ext hab)⟩
      refine Finset.sum_bij (fun B₀ _ ↦ B₀.map emb) ?_ ?_ ?_ ?_
      · intro B₀ _
        rw [Finset.mem_powerset]
        intro e he
        rcases Finset.mem_map.mp he with ⟨i, _, rfl⟩
        exact (φ i).2
      · intro B₁ _ B₂ _ heq; exact Finset.map_injective emb heq
      · intro B hB
        refine ⟨Finset.univ.filter (fun i ↦ (φ i).1 ∈ B), Finset.mem_univ _, ?_⟩
        ext e
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro heB
          have heS : e ∈ S v := Finset.mem_powerset.mp hB heB
          refine ⟨φ.symm ⟨e, heS⟩, by simpa using heB, ?_⟩
          change (φ (φ.symm ⟨e, heS⟩)).1 = e
          simp
      · intro B₀ _
        rw [Finset.card_map, Finset.prod_map]
        rfl
    rwa [hev_eq]
  have hz_prod : ∀ e : ↥G.edgeFinset,
      ‖z ^ 2‖ < ∏ _v ∈ Finset.univ.filter (fun v : V ↦ e ∈ S v), κ := by
    intro e
    have hfilt : (Finset.univ.filter fun v : V ↦ e ∈ S v) = e.1.toFinset := by
      ext v; simp [S]
    rw [hfilt, Finset.prod_const, G.card_toFinset_mem_edgeFinset e, norm_pow, sq, sq]
    exact mul_self_lt_mul_self (norm_nonneg z) hz
  have hprod_ne := MvPolynomial.asanoLocalProd_ne_zero_ball Finset.univ S P (fun _ ↦ κ)
    hP_ma hP_vars (fun _ _ ↦ hκ) hP_ball hz_prod
  have hident :
      (MvPolynomial.asanoLocalProd Finset.univ S P).eval (fun _ ↦ z ^ 2) =
        (G.subgraphCountPoly x).eval z := by
    rw [MvPolynomial.asanoLocalProd_def, MvPolynomial.asanoProd_def, map_sum,
      subgraphCountPoly_def, eval_finset_sum]
    refine Finset.sum_bij (fun T _ ↦ T.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_ ?_
    · intro T _
      rw [Finset.mem_powerset]
      intro e he
      rcases Finset.mem_map.mp he with ⟨e', _, rfl⟩
      exact e'.2
    · intro T₁ _ T₂ _ heq
      exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ heq
    · intro A hA
      refine ⟨Finset.univ.filter (fun e : ↥G.edgeFinset ↦ e.1 ∈ A), Finset.mem_univ _, ?_⟩
      ext e
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨e', he', rfl⟩; exact he'
      · intro heA; exact ⟨⟨e, Finset.mem_powerset.mp hA heA⟩, heA, rfl⟩
    · intro T _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X, Finset.prod_const]
      congr 1
      · refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [MvPolynomial.coeff_asanoLocalPad_unitVec (hP_ma v (Finset.mem_univ v))
          (hP_vars v (Finset.mem_univ v)) T]
        have hP_coeff : (P v).coeff (∑ e ∈ T ∩ S v, Finsupp.single e 1) = x v #(T ∩ S v) := by
          dsimp only [P]
          rw [MvPolynomial.coeff_sum]
          simp_rw [MvPolynomial.coeff_C_mul, coeff_prod_X_sum_single, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_eq_single (T ∩ S v)]
          · simp
          · intro B _ hBne; simp [hBne]
          · intro hnot
            exact absurd (Finset.mem_powerset.mpr Finset.inter_subset_right) hnot
        rw [hP_coeff]
        refine congrArg (x v) (Finset.card_bij (fun e _ ↦ e.1) ?_ ?_ ?_)
        · intro e he
          have he' := Finset.mem_inter.mp he
          refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨e, he'.1, rfl⟩,
            (Finset.mem_filter.mp he'.2).2⟩
        · intro e₁ _ e₂ _ heq; exact Subtype.ext heq
        · intro e he
          rcases Finset.mem_filter.mp he with ⟨hemap, hv⟩
          rcases Finset.mem_map.mp hemap with ⟨e', he'T, rfl⟩
          exact ⟨e', Finset.mem_inter.mpr ⟨he'T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩,
            rfl⟩
      · rw [Finset.card_map, ← pow_mul]
  rwa [hident] at hprod_ne

/-- **Wagner's Subgraph Counting Theorem, Part 2 (Exterior Open Domain)**:
for any finite simple graph `G`, vertex weights `x : V → ℕ → ℂ` with `∀ v, x v (G.degree v) ≠ 0`,
and radius `κ : ℝ`, if every vertex key polynomial `G.keyPoly x v` has no roots in `κ < ‖z‖`,
then `G.subgraphCountPoly x` has no roots in `κ < ‖z‖`. -/
theorem subgraphCountPoly_ne_zero_of_outer {x : V → ℕ → ℂ} {κ : ℝ}
    (hx : ∀ v : V, x v (G.degree v) ≠ 0)
    (hK : ∀ v : V, ∀ z : ℂ, κ < ‖z‖ → (G.keyPoly x v).eval z ≠ 0)
    {z : ℂ} (hz : κ < ‖z‖) :
    (G.subgraphCountPoly x).eval z ≠ 0 := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [norm_zero] at hz
    have hdeg_zero : ∀ v : V, G.degree v = 0 := fun v ↦ by
      have hnat : (G.keyPoly x v).natDegree = 0 := by
        by_contra hpos
        have hdeg_ne : (G.keyPoly x v).degree ≠ 0 := fun h0 ↦
          hpos (Polynomial.natDegree_eq_of_degree_eq_some (by rw [h0]; rfl))
        obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (G.keyPoly x v) hdeg_ne
        exact hK v w (lt_of_lt_of_le hz (norm_nonneg w)) hw
      have hle := Polynomial.le_natDegree_of_ne_zero (p := G.keyPoly x v) (n := G.degree v)
        (by rw [coeff_keyPoly_degree]; exact hx v)
      omega
    rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_subgraphCountPoly_zero]
    rcases isEmpty_or_nonempty V with _ | _
    · simp
    · refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_
      have hv0 := hx v
      rwa [hdeg_zero v] at hv0
  · let y : V → ℕ → ℂ := fun v k ↦ x v (G.degree v - k)
    let R : ℝ := if 0 < κ then κ⁻¹ else ‖z⁻¹‖ + 1
    have hz_inv : ‖z⁻¹‖ < R := by
      dsimp only [R]
      split_ifs with hκ
      · rw [norm_inv]
        exact inv_strictAnti₀ hκ hz
      · linarith
    have hKy : ∀ v : V, ∀ w : ℂ, ‖w‖ < R → (G.keyPoly y v).eval w ≠ 0 := fun v w hw ↦ by
      by_cases hw0 : w = 0
      · subst hw0
        rw [eval_keyPoly_dual_zero]
        exact hx v
      · have hw_inv : κ < ‖w⁻¹‖ := by
          dsimp only [R] at hw
          split_ifs at hw with hκ
          · rw [norm_inv]
            have h := inv_strictAnti₀ (norm_pos_iff.mpr hw0) hw
            simpa [inv_inv] using h
          · exact lt_of_le_of_lt (not_lt.mp hκ) (norm_pos_iff.mpr (inv_ne_zero hw0))
        have hdual := eval_keyPoly_dual G x v (inv_ne_zero hw0)
        rw [inv_inv] at hdual
        intro hzero
        have hzero' : (G.keyPoly x v).eval w⁻¹ = 0 := by
          rw [← hdual, hzero, mul_zero]
        exact hK v w⁻¹ hw_inv hzero'
    have hy_ne := G.subgraphCountPoly_ne_zero_of_ball hKy hz_inv
    rw [← G.eval_subgraphCountPoly_dual x hz0]
    exact mul_ne_zero (pow_ne_zero _ hz0) hy_ne

/-- **Wagner's Subgraph Counting Theorem, Part 3 (Circle Localization)**:
if `∀ v, x v (G.degree v) ≠ 0` and every root of every vertex key polynomial `G.keyPoly x v`
has modulus `κ`, then every root `z` of `G.subgraphCountPoly x` satisfies `‖z‖ = κ`. -/
theorem norm_eq_of_subgraphCountPoly_eq_zero {x : V → ℕ → ℂ} {κ : ℝ}
    (hx : ∀ v : V, x v (G.degree v) ≠ 0)
    (hK : ∀ v : V, ∀ z : ℂ, (G.keyPoly x v).eval z = 0 → ‖z‖ = κ)
    {z : ℂ} (hz : (G.subgraphCountPoly x).eval z = 0) :
    ‖z‖ = κ := by
  rcases lt_trichotomy ‖z‖ κ with hlt | heq | hgt
  · exfalso
    exact G.subgraphCountPoly_ne_zero_of_ball
      (fun v w hw h0 ↦ absurd (hK v w h0) (ne_of_lt hw)) hlt hz
  · exact heq
  · exfalso
    exact G.subgraphCountPoly_ne_zero_of_outer hx
      (fun v w hw h0 ↦ absurd (hK v w h0) (ne_of_gt hw)) hgt hz

/-- Unit-circle corollary of Wagner's subgraph counting theorem (`κ = 1`). -/
theorem norm_eq_one_of_subgraphCountPoly_eq_zero {x : V → ℕ → ℂ}
    (hx : ∀ v : V, x v (G.degree v) ≠ 0)
    (hK : ∀ v : V, ∀ z : ℂ, (G.keyPoly x v).eval z = 0 → ‖z‖ = 1)
    {z : ℂ} (hz : (G.subgraphCountPoly x).eval z = 0) :
    ‖z‖ = 1 :=
  G.norm_eq_of_subgraphCountPoly_eq_zero hx hK hz

/-- Symmetric unit-circle specialization: if `x` is symmetric at each vertex, `x v 0 ≠ 0`, and
every vertex key polynomial `G.keyPoly x v` is zero-free on the open unit disk `‖z‖ < 1`, then
every root of `G.subgraphCountPoly x` lies on the unit circle `‖z‖ = 1`. -/
theorem norm_eq_one_of_subgraphCountPoly_eq_zero_of_symm {x : V → ℕ → ℂ}
    (hx0 : ∀ v : V, x v 0 ≠ 0)
    (hsym : ∀ v : V, ∀ k ≤ G.degree v, x v (G.degree v - k) = x v k)
    (hK : ∀ v : V, ∀ z : ℂ, ‖z‖ < 1 → (G.keyPoly x v).eval z ≠ 0)
    {z : ℂ} (hz : (G.subgraphCountPoly x).eval z = 0) :
    ‖z‖ = 1 := by
  have hxdeg : ∀ v : V, x v (G.degree v) ≠ 0 := fun v ↦ by
    have h := hsym v (G.degree v) le_rfl
    rw [Nat.sub_self] at h
    rw [← h]
    exact hx0 v
  have hcircle : ∀ v : V, ∀ w : ℂ, (G.keyPoly x v).eval w = 0 → ‖w‖ = 1 := fun v w hw ↦ by
    rcases lt_trichotomy ‖w‖ 1 with hlt | heq | hgt
    · exact absurd hw (hK v w hlt)
    · exact heq
    · exfalso
      have hw0 : w ≠ 0 := fun h ↦ by subst h; norm_num at hgt
      have hw_inv : ‖w⁻¹‖ < 1 := by
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ hgt
      have hkey_eq : G.keyPoly (fun u k ↦ x u (G.degree u - k)) v = G.keyPoly x v := by
        rw [keyPoly_def, keyPoly_def]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hsym v k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      have hdual := eval_keyPoly_dual G x v hw0
      rw [hkey_eq, hw] at hdual
      rcases mul_eq_zero.mp hdual with hpow | hev
      · exact pow_ne_zero _ hw0 hpow
      · exact hK v w⁻¹ hw_inv hev
  exact G.norm_eq_one_of_subgraphCountPoly_eq_zero hxdeg hcircle hz

end WagnerTheorem

section Witnesses

private lemma edgeFinset_cycleGraph_three :
    (cycleGraph 3).edgeFinset = {s(0, 1), s(1, 2), s(2, 0)} := by
  ext e
  rcases e with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

private def edgesFour : Fin 6 → Sym2 (Fin 4) :=
  ![s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)]

private lemma edgeFinset_top_finFour :
    (⊤ : SimpleGraph (Fin 4)).edgeFinset =
      {s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)} := by
  ext e
  rcases e with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

private def finSixEquivBoolTuple :
    Finset (Fin 6) ≃ Bool × Bool × Bool × Bool × Bool × Bool where
  toFun S := (0 ∈ S, 1 ∈ S, 2 ∈ S, 3 ∈ S, 4 ∈ S, 5 ∈ S)
  invFun b := Finset.univ.filter fun i : Fin 6 ↦
    (![b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, b.2.2.2.2.2] i = true)
  left_inv S := by
    ext i
    fin_cases i <;> simp
  right_inv b := by
    rcases b with ⟨b₀, b₁, b₂, b₃, b₄, b₅⟩
    ext <;> simp

private def boolTupleCard (b : Bool × Bool × Bool × Bool × Bool × Bool) : ℕ :=
  (if b.1 then 1 else 0) + (if b.2.1 then 1 else 0) + (if b.2.2.1 then 1 else 0) +
    (if b.2.2.2.1 then 1 else 0) + (if b.2.2.2.2.1 then 1 else 0) +
    (if b.2.2.2.2.2 then 1 else 0)

private def boolTupleDeg (v : Fin 4) (b : Bool × Bool × Bool × Bool × Bool × Bool) : ℕ :=
  match v with
  | 0 => (if b.1 then 1 else 0) + (if b.2.1 then 1 else 0) + (if b.2.2.1 then 1 else 0)
  | 1 => (if b.1 then 1 else 0) + (if b.2.2.2.1 then 1 else 0) + (if b.2.2.2.2.1 then 1 else 0)
  | 2 => (if b.2.1 then 1 else 0) + (if b.2.2.2.1 then 1 else 0) + (if b.2.2.2.2.2 then 1 else 0)
  | 3 =>
    (if b.2.2.1 then 1 else 0) + (if b.2.2.2.2.1 then 1 else 0) + (if b.2.2.2.2.2 then 1 else 0)

private lemma card_finSixEquivBoolTuple (S : Finset (Fin 6)) :
    #S = boolTupleCard (finSixEquivBoolTuple S) := by
  have hsum : #S = ∑ i : Fin 6, if i ∈ S then 1 else 0 := by
    simp [Finset.sum_ite_mem]
  rw [hsum, Fin.sum_univ_six]
  simp [boolTupleCard, finSixEquivBoolTuple, add_assoc]

private lemma deg_finSixEquivBoolTuple (v : Fin 4) (S : Finset (Fin 6)) :
    #{i ∈ S | v ∈ edgesFour i} = boolTupleDeg v (finSixEquivBoolTuple S) := by
  have hsum : #{i ∈ S | v ∈ edgesFour i} =
      ∑ i : Fin 6, if i ∈ S ∧ v ∈ edgesFour i then 1 else 0 := by
    rw [Finset.card_filter]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    congr 1
    ext i
    simp
  rw [hsum, Fin.sum_univ_six]
  fin_cases v <;>
    simp [edgesFour, boolTupleDeg, finSixEquivBoolTuple, add_assoc]

private lemma topFinFour_coeff_match :
    ∀ j : Fin 13,
      (∑ b : Bool × Bool × Bool × Bool × Bool × Bool,
          if 2 * boolTupleCard b = j.val then
            ∏ v : Fin 4, (if boolTupleDeg v b = 0 then (3 : ℤ)
              else if boolTupleDeg v b = 2 then 1 else 0)
          else 0) =
        (if j.val = 0 then (81 : ℤ) else if j.val = 6 then 12 else if j.val = 8 then 3 else 0) := by
  decide

/-- Positive witness on `cycleGraph 3` (`K₃`): with Eulerian-parity vertex weights `x 0 = 1`,
`x 2 = 1`, `x 1 = 0`, the subgraph counting polynomial is `1 + X ^ 6`. -/
theorem subgraphCountPoly_cycleGraph_three_even :
    (cycleGraph 3).subgraphCountPoly
        (fun (_ : Fin 3) (k : ℕ) ↦ if k = 0 ∨ k = 2 then (1 : ℂ) else 0) =
      1 + Polynomial.X ^ 6 := by
  have hpow :
      (cycleGraph 3).edgeFinset.powerset =
        {∅, {s(0, 1)}, {s(1, 2)}, {s(2, 0)},
          {s(0, 1), s(1, 2)}, {s(0, 1), s(2, 0)}, {s(1, 2), s(2, 0)},
          {s(0, 1), s(1, 2), s(2, 0)}} := by
    rw [edgeFinset_cycleGraph_three]
    decide
  rw [subgraphCountPoly_def, hpow]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.prod_univ_three]
  have hc :
      (#{e ∈ (∅ : Finset (Sym2 (Fin 3))) | (0 : Fin 3) ∈ e} = 0) ∧
      (#{e ∈ (∅ : Finset (Sym2 (Fin 3))) | (1 : Fin 3) ∈ e} = 0) ∧
      (#{e ∈ (∅ : Finset (Sym2 (Fin 3))) | (2 : Fin 3) ∈ e} = 0) ∧
      (#{e ∈ ({s(0, 1)} : Finset (Sym2 (Fin 3))) | (0 : Fin 3) ∈ e} = 1) ∧
      (#{e ∈ ({s(1, 2)} : Finset (Sym2 (Fin 3))) | (1 : Fin 3) ∈ e} = 1) ∧
      (#{e ∈ ({s(2, 0)} : Finset (Sym2 (Fin 3))) | (0 : Fin 3) ∈ e} = 1) ∧
      (#{e ∈ ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 3))) | (0 : Fin 3) ∈ e} = 1) ∧
      (#{e ∈ ({s(0, 1), s(2, 0)} : Finset (Sym2 (Fin 3))) | (1 : Fin 3) ∈ e} = 1) ∧
      (#{e ∈ ({s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 3))) | (0 : Fin 3) ∈ e} = 1) ∧
      (#{e ∈ ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 3))) | (0 : Fin 3) ∈ e} = 2) ∧
      (#{e ∈ ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 3))) | (1 : Fin 3) ∈ e} = 2) ∧
      (#{e ∈ ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 3))) | (2 : Fin 3) ∈ e} = 2) := by
    decide
  rcases hc with ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩
  have hcards :
      (#(∅ : Finset (Sym2 (Fin 3))) = 0) ∧
      (#({s(0, 1)} : Finset (Sym2 (Fin 3))) = 1) ∧
      (#({s(1, 2)} : Finset (Sym2 (Fin 3))) = 1) ∧
      (#({s(2, 0)} : Finset (Sym2 (Fin 3))) = 1) ∧
      (#({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 3))) = 2) ∧
      (#({s(0, 1), s(2, 0)} : Finset (Sym2 (Fin 3))) = 2) ∧
      (#({s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 3))) = 2) ∧
      (#({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 3))) = 3) := by
    decide
  rcases hcards with ⟨k0, k1, k2, k3, k4, k5, k6, k7⟩
  rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, k0, k1, k2, k3, k4, k5, k6, k7]
  simp

/-- Complete positive witness on `cycleGraph 3`: every key polynomial has roots exclusively on
`‖z‖ = 1`, Wagner's theorem forces every root of `subgraphCountPoly` onto `‖z‖ = 1`, `Complex.I`
is an explicit root, and `subgraphCountEval` equals `2`. -/
theorem subgraphCountPoly_cycleGraph_three_witness :
    let G := cycleGraph 3
    let x : Fin 3 → ℕ → ℂ := fun _ k ↦ if k = 0 ∨ k = 2 then 1 else 0
    (∀ v : Fin 3, x v (G.degree v) ≠ 0) ∧
      (∀ v : Fin 3, ∀ z : ℂ, (G.keyPoly x v).eval z = 0 → ‖z‖ = 1) ∧
      (∀ z : ℂ, (G.subgraphCountPoly x).eval z = 0 → ‖z‖ = 1) ∧
      (G.subgraphCountPoly x).eval Complex.I = 0 ∧
      G.subgraphCountEval x = 2 := by
  intro G x
  have hdeg : ∀ v : Fin 3, G.degree v = 2 := fun _ ↦ cycleGraph_degree_three_le
  have hx : ∀ v : Fin 3, x v (G.degree v) ≠ 0 := fun v ↦ by simp [x, hdeg v]
  have hkey : ∀ v : Fin 3, ∀ z : ℂ, (G.keyPoly x v).eval z = 0 → ‖z‖ = 1 := fun v z hz ↦ by
    rw [eval_keyPoly, hdeg v, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hz
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, pow_one, mul_one] at hz
    have hx0 : x v 0 = 1 := by simp [x]
    have hx1 : x v 1 = 0 := by simp [x]
    have hx2 : x v 2 = 1 := by simp [x]
    rw [hx0, hx1, hx2] at hz
    have hzsq : z ^ 2 = -1 := by linear_combination hz
    have hnormsq : ‖z‖ ^ 2 = 1 := by
      calc
        ‖z‖ ^ 2 = ‖z ^ 2‖ := (norm_pow z 2).symm
        _ = ‖(-1 : ℂ)‖ := by rw [hzsq]
        _ = 1 := by simp
    nlinarith [norm_nonneg z]
  have hwag : ∀ z : ℂ, (G.subgraphCountPoly x).eval z = 0 → ‖z‖ = 1 :=
    fun z hz ↦ G.norm_eq_one_of_subgraphCountPoly_eq_zero hx hkey hz
  have hrootI : (G.subgraphCountPoly x).eval Complex.I = 0 := by
    rw [subgraphCountPoly_cycleGraph_three_even]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
    have hi6 : Complex.I ^ 6 = -1 := by
      calc
        Complex.I ^ 6 = (Complex.I ^ 2) ^ 3 := by ring
        _ = (-1 : ℂ) ^ 3 := by rw [Complex.I_sq]
        _ = -1 := by norm_num
    rw [hi6]
    norm_num
  have heval : G.subgraphCountEval x = 2 := by
    rw [← G.eval_subgraphCountPoly_one, subgraphCountPoly_cycleGraph_three_even]
    norm_num
  exact ⟨hx, hkey, hwag, hrootI, heval⟩

/-- Explicit formula on `K₄ = ⊤ : SimpleGraph (Fin 4)` for the even-degree weight
`x 0 = 1`, `x 2 = 1 / 3`, `x 1 = x 3 = 0`:
`Z_{K₄}(X) = 1 + (4 / 27) X ^ 6 + (1 / 27) X ^ 8`. -/
theorem subgraphCountPoly_top_finFour_witness :
    (⊤ : SimpleGraph (Fin 4)).subgraphCountPoly
        (fun (_ : Fin 4) (k : ℕ) ↦ if k = 0 then (1 : ℂ) else if k = 2 then 1 / 3 else 0) =
      1 + Polynomial.C (4 / 27 : ℂ) * Polynomial.X ^ 6 +
        Polynomial.C (1 / 27 : ℂ) * Polynomial.X ^ 8 := by
  let x : Fin 4 → ℕ → ℂ := fun _ k ↦ if k = 0 then 1 else if k = 2 then 1 / 3 else 0
  let xℤ : Fin 4 → ℕ → ℤ := fun _ k ↦ if k = 0 then 3 else if k = 2 then 1 else 0
  have hx_eq : ∀ v k, x v k = (xℤ v k : ℂ) / 3 := fun v k ↦ by
    dsimp only [x, xℤ]
    split_ifs <;> norm_num
  have hpoly_scale :
      (⊤ : SimpleGraph (Fin 4)).subgraphCountPoly x =
        Polynomial.C (1 / 81 : ℂ) *
          ((⊤ : SimpleGraph (Fin 4)).subgraphCountPoly xℤ).map (Int.castRingHom ℂ) := by
    rw [subgraphCountPoly_def, subgraphCountPoly_def, Polynomial.map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    simp only [Int.coe_castRingHom]
    have hprod : (∏ v : Fin 4, x v #{e ∈ A | v ∈ e}) =
        (1 / 81 : ℂ) * ((∏ v : Fin 4, xℤ v #{e ∈ A | v ∈ e} : ℤ) : ℂ) := by
      simp_rw [hx_eq, Int.cast_prod, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
      ring
    exact hprod
  have hedge_eq :
      (⊤ : SimpleGraph (Fin 4)).edgeFinset = Finset.univ.image edgesFour := by
    rw [edgeFinset_top_finFour]
    ext e
    rcases e with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide
  have hedges_inj : Function.Injective edgesFour := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [edgesFour]
  have him_eq : ∀ {A : Finset (Sym2 (Fin 4))}, A ∈ (Finset.univ.image edgesFour).powerset →
      (A.preimage edgesFour hedges_inj.injOn).image edgesFour = A := fun hA ↦ by
    ext e
    simp only [Finset.mem_image, Finset.mem_preimage]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro he
      rcases Finset.mem_image.mp (Finset.mem_powerset.mp hA he) with ⟨i, _, rfl⟩
      exact ⟨i, he, rfl⟩
  have hpolyℤ :
      (⊤ : SimpleGraph (Fin 4)).subgraphCountPoly xℤ =
        Polynomial.C (81 : ℤ) + Polynomial.C (12 : ℤ) * Polynomial.X ^ 6 +
          Polynomial.C (3 : ℤ) * Polynomial.X ^ 8 := by
    have hdeg_lhs : ((⊤ : SimpleGraph (Fin 4)).subgraphCountPoly xℤ).natDegree ≤ 12 := by
      refine ((⊤ : SimpleGraph (Fin 4)).natDegree_subgraphCountPoly_le xℤ).trans ?_
      rw [hedge_eq, Finset.card_image_of_injective _ hedges_inj, Finset.card_univ,
        Fintype.card_fin]
    have hdeg_rhs :
        (Polynomial.C (81 : ℤ) + Polynomial.C (12 : ℤ) * Polynomial.X ^ 6 +
          Polynomial.C (3 : ℤ) * Polynomial.X ^ 8).natDegree ≤ 12 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
      · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    ext j
    by_cases hj : j < 13
    · have hc_lhs :
          ((⊤ : SimpleGraph (Fin 4)).subgraphCountPoly xℤ).coeff j =
            ∑ b : Bool × Bool × Bool × Bool × Bool × Bool,
              if 2 * boolTupleCard b = j then
                ∏ v : Fin 4, (if boolTupleDeg v b = 0 then (3 : ℤ)
                  else if boolTupleDeg v b = 2 then 1 else 0)
              else 0 := by
        rw [coeff_subgraphCountPoly, hedge_eq, Finset.sum_filter]
        refine Finset.sum_bij (fun A _ ↦ finSixEquivBoolTuple (A.preimage edgesFour
          hedges_inj.injOn)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro A₁ hA₁ A₂ hA₂ heq
          have hS : A₁.preimage edgesFour hedges_inj.injOn =
              A₂.preimage edgesFour hedges_inj.injOn := finSixEquivBoolTuple.injective heq
          rw [← him_eq hA₁, ← him_eq hA₂, hS]
        · intro b _
          let S := finSixEquivBoolTuple.symm b
          refine ⟨S.image edgesFour, Finset.mem_powerset.mpr (Finset.image_subset_image
            (Finset.subset_univ S)), ?_⟩
          have hpre : (S.image edgesFour).preimage edgesFour hedges_inj.injOn = S := by
            ext i; simp [hedges_inj.eq_iff]
          rw [hpre]
          exact finSixEquivBoolTuple.apply_symm_apply b
        · intro A hA
          let S := A.preimage edgesFour hedges_inj.injOn
          have hcardA : #A = boolTupleCard (finSixEquivBoolTuple S) := by
            rw [← him_eq hA, Finset.card_image_of_injective _ hedges_inj, card_finSixEquivBoolTuple]
          have hdegA : ∀ v : Fin 4,
              #{e ∈ A | v ∈ e} = boolTupleDeg v (finSixEquivBoolTuple S) := fun v ↦ by
            rw [← deg_finSixEquivBoolTuple v S]
            symm
            refine Finset.card_bij (fun i _ ↦ edgesFour i) ?_ ?_ ?_
            · intro i hi
              have hi' := Finset.mem_filter.mp hi
              exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp hi'.1, hi'.2⟩
            · intro i _ j _ h; exact hedges_inj h
            · intro e he
              have he' := Finset.mem_filter.mp he
              have he_img : e ∈ S.image edgesFour := by rw [him_eq hA]; exact he'.1
              rcases Finset.mem_image.mp he_img with ⟨i, hiS, rfl⟩
              exact ⟨i, Finset.mem_filter.mpr ⟨hiS, he'.2⟩, rfl⟩
          rw [hcardA]
          simp_rw [hdegA]
          rfl
      rw [hc_lhs, topFinFour_coeff_match ⟨j, hj⟩]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X_pow]
      rcases Nat.lt_succ_iff.mp hj with hle
      interval_cases j <;> norm_num
    · have hj_gt : 12 < j := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_lhs hj_gt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_rhs hj_gt)]
  rw [hpoly_scale, hpolyℤ, Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X]
  simp only [Int.coe_castRingHom, Int.cast_ofNat]
  rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul,
    ← Polynomial.C_mul]
  norm_num

/-- **Sharpness Counterexample on `K₄` (`⊤ : SimpleGraph (Fin 4)`)**:
Even for a connected `3`-regular graph where every vertex key polynomial has all its roots on the
unit circle `‖z‖ = 1` (so the open-outer hypothesis `1 < ‖z‖ → keyPoly ≠ 0` holds), omitting the
top-coefficient hypothesis `∀ v, x v (G.degree v) ≠ 0` allows `G.subgraphCountPoly x` to vanish
strictly outside the unit disk at `z₀ = √3 * I` (`‖z₀‖ = √3 > 1`). -/
theorem not_wagner_outer_circle_without_top_nonzero :
    let G : SimpleGraph (Fin 4) := ⊤
    let x : Fin 4 → ℕ → ℂ :=
      fun _ k ↦ if k = 0 then 1 else if k = 2 then (1 / 3 : ℂ) else 0
    let z₀ : ℂ := (Real.sqrt 3 : ℂ) * Complex.I
    (∀ v : Fin 4, G.degree v = 3) ∧ G.Connected ∧
      (∀ v : Fin 4, ∀ z : ℂ, (G.keyPoly x v).eval z = 0 → ‖z‖ = 1) ∧
      (∀ v : Fin 4, ∀ z : ℂ, 1 < ‖z‖ → (G.keyPoly x v).eval z ≠ 0) ∧
      ((G.subgraphCountPoly x).eval z₀ = 0 ∧ 1 < ‖z₀‖ ∧ ‖z₀‖ ≠ 1) := by
  intro G x z₀
  have hdeg : ∀ v : Fin 4, G.degree v = 3 := fun v ↦ by simp [G, complete_graph_degree]
  have hconn : G.Connected := SimpleGraph.connected_top
  have hkey : ∀ v : Fin 4, ∀ z : ℂ, (G.keyPoly x v).eval z = 0 → ‖z‖ = 1 := fun v z hz ↦ by
    rw [eval_keyPoly, hdeg v, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at hz
    have hx0 : x v 0 = 1 := by simp [x]
    have hx1 : x v 1 = 0 := by simp [x]
    have hx2 : x v 2 = 1 / 3 := by simp [x]
    have hx3 : x v 3 = 0 := by simp [x]
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, pow_one, mul_one, hx0, hx1, hx2, hx3] at hz
    have hchoose : (3 : ℕ).choose 2 = 3 := by decide
    rw [hchoose] at hz
    have hzsq : z ^ 2 = -1 := by linear_combination hz
    have hnormsq : ‖z‖ ^ 2 = 1 := by
      calc
        ‖z‖ ^ 2 = ‖z ^ 2‖ := (norm_pow z 2).symm
        _ = ‖(-1 : ℂ)‖ := by rw [hzsq]
        _ = 1 := by simp
    nlinarith [norm_nonneg z]
  have houter : ∀ v : Fin 4, ∀ z : ℂ, 1 < ‖z‖ → (G.keyPoly x v).eval z ≠ 0 :=
    fun v z hz h0 ↦ absurd (hkey v z h0) (ne_of_gt hz)
  have hz0_sq : z₀ ^ 2 = -3 := by
    dsimp only [z₀]
    calc
      ((Real.sqrt 3 : ℂ) * Complex.I) ^ 2 =
          ((Real.sqrt 3 : ℂ) ^ 2) * (Complex.I ^ 2) := by ring
      _ = ((Real.sqrt 3 ^ 2 : ℝ) : ℂ) * (-1) := by rw [Complex.I_sq]; push_cast; rfl
      _ = (3 : ℂ) * (-1) := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      _ = -3 := by norm_num
  have heval0 : (G.subgraphCountPoly x).eval z₀ = 0 := by
    rw [subgraphCountPoly_top_finFour_witness]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have h6 : z₀ ^ 6 = -27 := by
      calc
        z₀ ^ 6 = (z₀ ^ 2) ^ 3 := by ring
        _ = (-3 : ℂ) ^ 3 := by rw [hz0_sq]
        _ = -27 := by norm_num
    have h8 : z₀ ^ 8 = 81 := by
      calc
        z₀ ^ 8 = (z₀ ^ 2) ^ 4 := by ring
        _ = (-3 : ℂ) ^ 4 := by rw [hz0_sq]
        _ = 81 := by norm_num
    rw [h6, h8]
    norm_num
  have hnorm0 : 1 < ‖z₀‖ := by
    dsimp only [z₀]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3), Complex.norm_I,
      mul_one]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  exact ⟨hdeg, hconn, hkey, houter, heval0, hnorm0, ne_of_gt hnorm0⟩

end Witnesses

end SimpleGraph
