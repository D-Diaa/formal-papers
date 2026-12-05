module

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Algebra.Lie.Nilpotent

/-!
# Two-Step Nilpotent Lie Algebras of Labeled and Weighted Directed Graphs

This module constructs the canonical two-step nilpotent Lie algebra
`PaperLib.LieAlgebra.GraphLie R D c` associated with a directed graph `D : Digraph V` and an
edge-labeling map `c : V → V → C` over an arbitrary commutative ring `R`, together with its
weighted generalization `PaperLib.LieAlgebra.WeightedGraphLie R D w c` carrying arbitrary edge
weights `w : V → V → R`:

1. **Unconditional alternating edge bracket**:
   `PaperLib.LieAlgebra.weightedEdgeBracket` and `PaperLib.LieAlgebra.edgeBracket` assign to any
   vertex pair `(u, v)` the signed label generator corresponding to `u → v` when
   `D.Adj u v ∧ ¬ D.Adj v u`, the negated reverse generator when `D.Adj v u ∧ ¬ D.Adj u v`, and `0`
   on symmetric pairs, non-edges, and self-loops (`D` need not satisfy `Digraph.IsOriented`).
2. **Graph Lie algebra `GraphLie R D c`**:
   modeled on `(V →₀ R) × (C →₀ R)` (`vertexPart` and `labelPart`), with componentwise module
   structure (`GraphLie.equivProd`), bilinear extension of `edgeBracket` on `vertexPart` (zero on
   `labelPart`), unconditional `LieRing` and `LieAlgebra R` instances over any `[CommRing R]`
   (including characteristic `2`, via a well-ordering symmetry split without division by `2`),
   generators `genVertex` and `genLabel`, two-step nilpotency (`lowerCentralSeries_two_eq_bot`,
   `instIsNilpotent`), canonical `V ⊕ C` basis `GraphLie.basis`, rank formula `finrank_graphLie`,
   structure constants in `{-1, 0, 1}` (`structureConstant_mem_negOne_zero_one`), and the Carnot
   stratification `stratumNegOne ⊕ stratumNegTwo` (`isCompl_stratum`, `stratumNegTwo_le_center`,
   `bracket_stratumNegOne_le_stratumNegTwo`, `bracket_stratumNegOne_eq_stratumNegTwo`).
3. **Weighted generalization `WeightedGraphLie R D w c`**:
   equipping the same underlying free `R`-module with `weightedEdgeBracket`, establishing the full
   `LieAlgebra R`, generator, basis, rank, and two-step nilpotency API, and the canonical Lie
   algebra isomorphism `PaperLib.LieAlgebra.weightedGraphLieOneEquiv` for unit weights `w = 1`.

## Main definitions

* `PaperLib.LieAlgebra.weightedEdgeBracket`, `PaperLib.LieAlgebra.edgeBracket`: unconditional
  alternating edge brackets on any `Digraph V`.
* `PaperLib.LieAlgebra.GraphLie`, `PaperLib.LieAlgebra.GraphLie.equivProd`,
  `PaperLib.LieAlgebra.GraphLie.vertex`, `PaperLib.LieAlgebra.GraphLie.label`,
  `PaperLib.LieAlgebra.GraphLie.genVertex`, `PaperLib.LieAlgebra.GraphLie.genLabel`:
  carrier, coordinate equivalence, and vertex/label embeddings and generators.
* `PaperLib.LieAlgebra.GraphLie.basis`, `PaperLib.LieAlgebra.GraphLie.stratumNegOne`,
  `PaperLib.LieAlgebra.GraphLie.stratumNegTwo`: canonical `(V ⊕ C)`-basis and two-step
  stratification.
* `PaperLib.LieAlgebra.WeightedGraphLie`, `PaperLib.LieAlgebra.WeightedGraphLie.basis`,
  `PaperLib.LieAlgebra.weightedGraphLieOneEquiv`: weighted graph Lie algebras and their
  unit-weight specialization.

## Main results

* `PaperLib.LieAlgebra.GraphLie.instLieRing`, `PaperLib.LieAlgebra.GraphLie.instLieAlgebra`,
  `PaperLib.LieAlgebra.GraphLie.bracket_genVertex_genVertex`,
  `PaperLib.LieAlgebra.GraphLie.lie_lie_eq_zero`,
  `PaperLib.LieAlgebra.GraphLie.lowerCentralSeries_two_eq_bot`,
  `PaperLib.LieAlgebra.GraphLie.instIsNilpotent`: two-step nilpotent Lie algebra structure over
  any commutative ring `R`.
* `PaperLib.LieAlgebra.GraphLie.finrank_graphLie`,
  `PaperLib.LieAlgebra.GraphLie.structureConstant_mem_negOne_zero_one`: rank `|V| + |C|` and
  `{-1, 0, 1}` structure constants.
* `PaperLib.LieAlgebra.GraphLie.isCompl_stratum`,
  `PaperLib.LieAlgebra.GraphLie.stratumNegTwo_le_center`,
  `PaperLib.LieAlgebra.GraphLie.bracket_stratumNegOne_le_stratumNegTwo`,
  `PaperLib.LieAlgebra.GraphLie.bracket_stratumNegOne_eq_stratumNegTwo`: Carnot stratification
  properties.
* `PaperLib.LieAlgebra.WeightedGraphLie.finrank_weightedGraphLie`,
  `PaperLib.LieAlgebra.WeightedGraphLie.lowerCentralSeries_two_eq_bot`,
  `PaperLib.LieAlgebra.WeightedGraphLie.instIsNilpotent`: weighted rank and two-step nilpotency.

## References

* S. G. Dani and M. G. Mainkar, *Anosov automorphisms on compact nilmanifolds associated with
  graphs*, Trans. Amer. Math. Soc. **357** (2005), 2235–2251,
  doi:10.1090/S0002-9947-04-03518-4.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer-Verlag,
  New York, 1972, doi:10.1007/978-1-4612-6398-2.
* C. Reutenauer, *Free Lie Algebras*, Clarendon Press, Oxford, 1993,
  doi:10.1093/oso/9780198536796.001.0001.
-/

public section

noncomputable section

namespace PaperLib.LieAlgebra

section PrivateHelpers

private lemma sum_sum_alternating {V M : Type*} [AddCommGroup M] (s : Finset V) (f : V → V → M)
    (hdiag : ∀ u, f u u = 0) (hskew : ∀ u v, f v u = -f u v) : ∑ u ∈ s, ∑ v ∈ s, f u v = 0 := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  have hsplit : (∑ u ∈ s, ∑ v ∈ s, f u v) =
      (∑ u ∈ s, ∑ v ∈ s, if u < v then f u v else 0) +
        (∑ u ∈ s, ∑ v ∈ s, if v < u then f u v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rcases lt_trichotomy u v with huv | rfl | hvu
    · simp [huv, lt_asymm huv]
    · simp [hdiag u]
    · simp [hvu, lt_asymm hvu]
  have hswap : (∑ u ∈ s, ∑ v ∈ s, if v < u then f u v else 0) =
      -(∑ u ∈ s, ∑ v ∈ s, if u < v then f u v else 0) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u < v <;> simp [huv, hskew u v]
  rw [hsplit, hswap, add_neg_cancel]

private lemma finsuppSum_bracket_add_left {R V M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (K : V → V → M) (x₁ x₂ y : V →₀ R) :
    ((x₁ + x₂).sum fun u a ↦ y.sum fun v b ↦ (a * b) • K u v) =
      (x₁.sum fun u a ↦ y.sum fun v b ↦ (a * b) • K u v) +
        (x₂.sum fun u a ↦ y.sum fun v b ↦ (a * b) • K u v) :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by simp [add_mul, add_smul, Finsupp.sum_add]

private lemma finsuppSum_bracket_add_right {R V M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (K : V → V → M) (x y₁ y₂ : V →₀ R) :
    (x.sum fun u a ↦ (y₁ + y₂).sum fun v b ↦ (a * b) • K u v) =
      (x.sum fun u a ↦ y₁.sum fun v b ↦ (a * b) • K u v) +
        (x.sum fun u a ↦ y₂.sum fun v b ↦ (a * b) • K u v) := by
  rw [← Finsupp.sum_add]
  exact Finsupp.sum_congr fun _ _ ↦
    Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by simp [mul_add, add_smul]

private lemma finsuppSum_bracket_smul_right {R V M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (K : V → V → M) (r : R) (x y : V →₀ R) :
    (x.sum fun u a ↦ (r • y).sum fun v b ↦ (a * b) • K u v) =
      r • (x.sum fun u a ↦ y.sum fun v b ↦ (a * b) • K u v) := by
  simp [Finsupp.sum_smul_index', Finsupp.smul_sum, mul_left_comm, smul_smul]

private lemma finsuppSum_bracket_self {R V M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (K : V → V → M) (hdiag : ∀ u, K u u = 0) (hskew : ∀ u v, K v u = -K u v)
    (x : V →₀ R) : (x.sum fun u a ↦ x.sum fun v b ↦ (a * b) • K u v) = 0 :=
  sum_sum_alternating x.support (fun u v ↦ (x u * x v) • K u v)
    (fun u ↦ by rw [hdiag u, smul_zero])
    (fun u v ↦ by rw [mul_comm (x v) (x u), hskew u v, smul_neg])

private lemma twoStep_lowerCentralSeries_two_eq_bot (R L : Type*) [CommRing R] [LieRing L]
    [LieAlgebra R L] (h : ∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) :
    LieModule.lowerCentralSeries R L L 2 = ⊥ := by
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_eq_bot_iff]
  intro x _ m hm
  rw [← LieSubmodule.mem_toSubmodule, LieModule.lowerCentralSeries_succ,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hm
  induction hm using Submodule.span_induction with
  | mem _ hmem => obtain ⟨a, -, b, -, rfl⟩ := hmem; exact h x a b
  | zero => exact lie_zero x
  | add _ _ _ _ ha hb => rw [lie_add, ha, hb, add_zero]
  | smul _ _ _ ha => rw [lie_smul, ha, smul_zero]

private lemma prodEquiv_basis_inl {R V C L : Type*} [Semiring R] [AddCommGroup L] [Module R L]
    (e : L ≃ₗ[R] (V →₀ R) × (C →₀ R)) (v : V) :
    Module.Basis.ofRepr (e.trans (Finsupp.sumFinsuppLEquivProdFinsupp R).symm) (Sum.inl v) =
      e.symm (Finsupp.single v 1, 0) := by
  dsimp only [Module.Basis.coe_ofRepr]
  rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]; congr 1; ext x <;> simp

private lemma prodEquiv_basis_inr {R V C L : Type*} [Semiring R] [AddCommGroup L] [Module R L]
    (e : L ≃ₗ[R] (V →₀ R) × (C →₀ R)) (k : C) :
    Module.Basis.ofRepr (e.trans (Finsupp.sumFinsuppLEquivProdFinsupp R).symm) (Sum.inr k) =
      e.symm (0, Finsupp.single k 1) := by
  dsimp only [Module.Basis.coe_ofRepr]
  rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]; congr 1; ext x <;> simp

end PrivateHelpers

/-! ### 1. Unconditional alternating edge brackets -/

section EdgeBracket

/-- Unconditional weighted alternating edge bracket associated with `D : Digraph V`, weights
`w : V → V → R`, and edge-labeling map `c : V → V → C`. Assigns `Finsupp.single (c u v) (w u v)`
if `D.Adj u v ∧ ¬ D.Adj v u`, `-Finsupp.single (c v u) (w v u)` if `D.Adj v u ∧ ¬ D.Adj u v`,
and `0` otherwise. -/
def weightedEdgeBracket (R : Type*) {V C : Type*} [AddCommGroup R]
    (D : Digraph V) (w : V → V → R) (c : V → V → C) (u v : V) : C →₀ R :=
  let _ := Classical.propDecidable
  if D.Adj u v ∧ ¬ D.Adj v u then Finsupp.single (c u v) (w u v)
  else if D.Adj v u ∧ ¬ D.Adj u v then -Finsupp.single (c v u) (w v u)
  else 0

section WeightedEdgeBracketLemmas

variable {R V C : Type*} [AddCommGroup R] {D : Digraph V} {w : V → V → R} {c : V → V → C}

/-- Definitional `if`-expansion of `LieAlgebra.weightedEdgeBracket` given decidable adjacency. -/
theorem weightedEdgeBracket_def [DecidableRel D.Adj] (u v : V) :
    weightedEdgeBracket R D w c u v =
      if D.Adj u v ∧ ¬ D.Adj v u then Finsupp.single (c u v) (w u v)
      else if D.Adj v u ∧ ¬ D.Adj u v then -Finsupp.single (c v u) (w v u)
      else 0 := by classical simp only [weightedEdgeBracket]; split_ifs <;> rfl

/-- On an asymmetric forward arc `u → v`, `weightedEdgeBracket` returns
`Finsupp.single (c u v) (w u v)`. -/
theorem weightedEdgeBracket_of_adj {u v : V} (huv : D.Adj u v) (hvu : ¬ D.Adj v u) :
    weightedEdgeBracket R D w c u v = Finsupp.single (c u v) (w u v) := by
  classical simp [weightedEdgeBracket_def, huv, hvu]

/-- On an asymmetric reverse arc `v → u`, `weightedEdgeBracket` returns
`-Finsupp.single (c v u) (w v u)`. -/
theorem weightedEdgeBracket_of_rev {u v : V} (hvu : D.Adj v u) (huv : ¬ D.Adj u v) :
    weightedEdgeBracket R D w c u v = -Finsupp.single (c v u) (w v u) := by
  classical simp [weightedEdgeBracket_def, huv, hvu]

/-- On a symmetric pair of arcs, `weightedEdgeBracket` vanishes. -/
theorem weightedEdgeBracket_of_symm {u v : V} (huv : D.Adj u v) (hvu : D.Adj v u) :
    weightedEdgeBracket R D w c u v = 0 := by classical simp [weightedEdgeBracket_def, huv, hvu]

/-- On a non-adjacent vertex pair, `weightedEdgeBracket` vanishes. -/
theorem weightedEdgeBracket_of_not_adj {u v : V} (huv : ¬ D.Adj u v) (hvu : ¬ D.Adj v u) :
    weightedEdgeBracket R D w c u v = 0 := by classical simp [weightedEdgeBracket_def, huv, hvu]

/-- `weightedEdgeBracket` vanishes unconditionally on the diagonal `(u, u)`. -/
@[simp, grind =]
theorem weightedEdgeBracket_self (u : V) : weightedEdgeBracket R D w c u u = 0 := by
  by_cases hu : D.Adj u u
  · exact weightedEdgeBracket_of_symm hu hu
  · exact weightedEdgeBracket_of_not_adj hu hu

/-- `weightedEdgeBracket` is unconditionally skew-symmetric in `(u, v)`. -/
theorem weightedEdgeBracket_swap (u v : V) :
    weightedEdgeBracket R D w c v u = -weightedEdgeBracket R D w c u v := by
  classical rw [weightedEdgeBracket_def, weightedEdgeBracket_def]; split_ifs <;> simp_all

/-- In an oriented digraph, `weightedEdgeBracket` on `u → v` equals
`Finsupp.single (c u v) (w u v)`. -/
theorem weightedEdgeBracket_of_isOriented_adj (hD : D.IsOriented) {u v : V} (huv : D.Adj u v) :
    weightedEdgeBracket R D w c u v = Finsupp.single (c u v) (w u v) :=
  weightedEdgeBracket_of_adj huv (hD.not_adj_symm huv)

/-- In an oriented digraph, `weightedEdgeBracket` on `v → u` equals
`-Finsupp.single (c v u) (w v u)`. -/
theorem weightedEdgeBracket_of_isOriented_rev (hD : D.IsOriented) {u v : V} (hvu : D.Adj v u) :
    weightedEdgeBracket R D w c u v = -Finsupp.single (c v u) (w v u) :=
  weightedEdgeBracket_of_rev hvu (hD.not_adj_symm hvu)

/-- Every coordinate of `weightedEdgeBracket R D w c u v` lies in `{-w v u, 0, w u v}`. -/
theorem weightedEdgeBracket_apply_mem (u v : V) (k : C) :
    weightedEdgeBracket R D w c u v k ∈ ({-w v u, 0, w u v} : Set R) := by
  classical
  rw [weightedEdgeBracket_def]; split_ifs with h1 h2
  · by_cases hk : c u v = k <;> simp [hk]
  · by_cases hk : c v u = k <;> simp [hk]
  · simp

end WeightedEdgeBracketLemmas

/-- Unconditional alternating edge bracket associated with `D : Digraph V` and edge-labeling map
`c : V → V → C`. Assigns `Finsupp.single (c u v) (1 : R)` if `D.Adj u v ∧ ¬ D.Adj v u`,
`-Finsupp.single (c v u) (1 : R)` if `D.Adj v u ∧ ¬ D.Adj u v`, and `0` otherwise. -/
def edgeBracket (R : Type*) {V C : Type*} [Ring R]
    (D : Digraph V) (c : V → V → C) (u v : V) : C →₀ R :=
  weightedEdgeBracket R D (fun _ _ ↦ (1 : R)) c u v

section EdgeBracketLemmas

variable {R V C : Type*} [Ring R] {D : Digraph V} {c : V → V → C}

/-- Definitional identification of `edgeBracket` with unit-weighted `weightedEdgeBracket`. -/
theorem edgeBracket_eq_weightedEdgeBracket (u v : V) :
    edgeBracket R D c u v = weightedEdgeBracket R D (fun _ _ ↦ (1 : R)) c u v := by rfl

/-- Definitional `if`-expansion of `LieAlgebra.edgeBracket` given decidable adjacency. -/
theorem edgeBracket_def [DecidableRel D.Adj] (u v : V) :
    edgeBracket R D c u v =
      if D.Adj u v ∧ ¬ D.Adj v u then Finsupp.single (c u v) (1 : R)
      else if D.Adj v u ∧ ¬ D.Adj u v then -Finsupp.single (c v u) (1 : R)
      else 0 := weightedEdgeBracket_def u v

/-- On an asymmetric forward arc `u → v`, `edgeBracket` returns `Finsupp.single (c u v) 1`. -/
theorem edgeBracket_of_adj {u v : V} (huv : D.Adj u v) (hvu : ¬ D.Adj v u) :
    edgeBracket R D c u v = Finsupp.single (c u v) (1 : R) := weightedEdgeBracket_of_adj huv hvu

/-- On an asymmetric reverse arc `v → u`, `edgeBracket` returns `-Finsupp.single (c v u) 1`. -/
theorem edgeBracket_of_rev {u v : V} (hvu : D.Adj v u) (huv : ¬ D.Adj u v) :
    edgeBracket R D c u v = -Finsupp.single (c v u) (1 : R) := weightedEdgeBracket_of_rev hvu huv

/-- On a symmetric pair of arcs, `edgeBracket` vanishes. -/
theorem edgeBracket_of_symm {u v : V} (huv : D.Adj u v) (hvu : D.Adj v u) :
    edgeBracket R D c u v = 0 := weightedEdgeBracket_of_symm huv hvu

/-- On a non-adjacent vertex pair, `edgeBracket` vanishes. -/
theorem edgeBracket_of_not_adj {u v : V} (huv : ¬ D.Adj u v) (hvu : ¬ D.Adj v u) :
    edgeBracket R D c u v = 0 := weightedEdgeBracket_of_not_adj huv hvu

/-- `edgeBracket` vanishes unconditionally on the diagonal `(u, u)`. -/
@[simp, grind =] theorem edgeBracket_self (u : V) : edgeBracket R D c u u = 0 :=
  weightedEdgeBracket_self u

/-- `edgeBracket` is unconditionally skew-symmetric in `(u, v)`. -/
theorem edgeBracket_swap (u v : V) : edgeBracket R D c v u = -edgeBracket R D c u v :=
  weightedEdgeBracket_swap u v

/-- In an oriented digraph, `edgeBracket` on `u → v` equals `Finsupp.single (c u v) 1`. -/
theorem edgeBracket_of_isOriented_adj (hD : D.IsOriented) {u v : V} (huv : D.Adj u v) :
    edgeBracket R D c u v = Finsupp.single (c u v) (1 : R) :=
  weightedEdgeBracket_of_isOriented_adj hD huv

/-- In an oriented digraph, `edgeBracket` on `v → u` equals `-Finsupp.single (c v u) 1`. -/
theorem edgeBracket_of_isOriented_rev (hD : D.IsOriented) {u v : V} (hvu : D.Adj v u) :
    edgeBracket R D c u v = -Finsupp.single (c v u) (1 : R) :=
  weightedEdgeBracket_of_isOriented_rev hD hvu

/-- Every coordinate of `edgeBracket R D c u v` lies in `{-1, 0, 1}`. -/
theorem edgeBracket_apply_mem (u v : V) (k : C) :
    edgeBracket R D c u v k ∈ ({-1, 0, 1} : Set R) := weightedEdgeBracket_apply_mem u v k

end EdgeBracketLemmas

end EdgeBracket

/-! ### 2. The two-step nilpotent graph Lie algebra `GraphLie` -/

/-- The canonical two-step nilpotent Lie algebra over `R` associated with a directed graph
`D : Digraph V` and edge labeling `c : V → V → C`, realized on `(V →₀ R) × (C →₀ R)` with
vertex coordinate `vertexPart` and central label coordinate `labelPart`. -/
@[ext] structure GraphLie (R : Type*) {V C : Type*} [Zero R] (D : Digraph V)
    (c : V → V → C) where
  /-- The vertex-space coordinate in `V →₀ R`. -/
  vertexPart : V →₀ R
  /-- The label-space coordinate in `C →₀ R`. -/
  labelPart : C →₀ R

namespace GraphLie

section ModuleInstances

variable {R V C : Type*} {D : Digraph V} {c : V → V → C}

/-- Zero element of `GraphLie R D c`. -/
instance [Zero R] : Zero (GraphLie R D c) := ⟨⟨0, 0⟩⟩

/-- Inhabited instance for `GraphLie R D c`. -/
instance [Zero R] : Inhabited (GraphLie R D c) := ⟨0⟩

/-- Componentwise addition on `GraphLie R D c`. -/
instance [AddZeroClass R] : Add (GraphLie R D c) :=
  ⟨fun x y ↦ ⟨x.vertexPart + y.vertexPart, x.labelPart + y.labelPart⟩⟩

/-- Componentwise negation on `GraphLie R D c`. -/
instance [SubNegZeroMonoid R] : Neg (GraphLie R D c) :=
  ⟨fun x ↦ ⟨-x.vertexPart, -x.labelPart⟩⟩

/-- Componentwise subtraction on `GraphLie R D c`. -/
instance [SubNegZeroMonoid R] : Sub (GraphLie R D c) :=
  ⟨fun x y ↦ ⟨x.vertexPart - y.vertexPart, x.labelPart - y.labelPart⟩⟩

/-- Componentwise scalar multiplication on `GraphLie R D c`. -/
instance {S : Type*} [Zero R] [SMulZeroClass S R] : SMul S (GraphLie R D c) :=
  ⟨fun s x ↦ ⟨s • x.vertexPart, s • x.labelPart⟩⟩

@[simp, grind =] theorem zero_vertexPart [Zero R] : (0 : GraphLie R D c).vertexPart = 0 := rfl

@[simp, grind =] theorem zero_labelPart [Zero R] : (0 : GraphLie R D c).labelPart = 0 := rfl

@[simp, grind =] theorem add_vertexPart [AddZeroClass R] (x y : GraphLie R D c) :
    (x + y).vertexPart = x.vertexPart + y.vertexPart := rfl

@[simp, grind =] theorem add_labelPart [AddZeroClass R] (x y : GraphLie R D c) :
    (x + y).labelPart = x.labelPart + y.labelPart := rfl

@[simp, grind =] theorem neg_vertexPart [SubNegZeroMonoid R] (x : GraphLie R D c) :
    (-x).vertexPart = -x.vertexPart := rfl

@[simp, grind =] theorem neg_labelPart [SubNegZeroMonoid R] (x : GraphLie R D c) :
    (-x).labelPart = -x.labelPart := rfl

@[simp, grind =] theorem sub_vertexPart [SubNegZeroMonoid R] (x y : GraphLie R D c) :
    (x - y).vertexPart = x.vertexPart - y.vertexPart := rfl

@[simp, grind =] theorem sub_labelPart [SubNegZeroMonoid R] (x y : GraphLie R D c) :
    (x - y).labelPart = x.labelPart - y.labelPart := rfl

@[simp, grind =] theorem smul_vertexPart {S : Type*} [Zero R] [SMulZeroClass S R] (s : S)
    (x : GraphLie R D c) : (s • x).vertexPart = s • x.vertexPart := rfl

@[simp, grind =] theorem smul_labelPart {S : Type*} [Zero R] [SMulZeroClass S R] (s : S)
    (x : GraphLie R D c) : (s • x).labelPart = s • x.labelPart := rfl

/-- Componentwise additive commutative group structure on `GraphLie R D c`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (GraphLie R D c) :=
  Function.Injective.addCommGroup (fun x : GraphLie R D c ↦ (x.vertexPart, x.labelPart))
    (fun _ _ h ↦ GraphLie.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp)

/-- Componentwise `S`-module structure on `GraphLie R D c`. -/
instance instModule {S : Type*} [Semiring S] [AddCommGroup R] [Module S R] :
    Module S (GraphLie R D c) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add]
  add_smul _ _ _ := by ext <;> simp [add_smul]
  zero_smul _ := by ext <;> simp

variable (R) in
/-- Coordinate `R`-linear equivalence `GraphLie R D c ≃ₗ[R] (V →₀ R) × (C →₀ R)`. -/
def equivProd [Ring R] (D : Digraph V) (c : V → V → C) :
    GraphLie R D c ≃ₗ[R] (V →₀ R) × (C →₀ R) :=
  ⟨⟨⟨fun x ↦ (x.vertexPart, x.labelPart), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equivProd_apply [Ring R] (x : GraphLie R D c) :
    equivProd R D c x = (x.vertexPart, x.labelPart) := by rfl

@[simp, grind =] theorem equivProd_symm_apply [Ring R] (p : (V →₀ R) × (C →₀ R)) :
    (equivProd R D c).symm p = ⟨p.1, p.2⟩ := by rfl

/-- Linear projection onto the vertex coordinate `V →₀ R`. -/
def vertexProj (R : Type*) {V C : Type*} [Ring R] (D : Digraph V) (c : V → V → C) :
    GraphLie R D c →ₗ[R] (V →₀ R) :=
  (LinearMap.fst R (V →₀ R) (C →₀ R)).comp (equivProd R D c).toLinearMap

/-- Linear projection onto the label coordinate `C →₀ R`. -/
def labelProj (R : Type*) {V C : Type*} [Ring R] (D : Digraph V) (c : V → V → C) :
    GraphLie R D c →ₗ[R] (C →₀ R) :=
  (LinearMap.snd R (V →₀ R) (C →₀ R)).comp (equivProd R D c).toLinearMap

@[simp, grind =] theorem vertexProj_apply [Ring R] (x : GraphLie R D c) :
    vertexProj R D c x = x.vertexPart := by rfl

@[simp, grind =] theorem labelProj_apply [Ring R] (x : GraphLie R D c) :
    labelProj R D c x = x.labelPart := by rfl

end ModuleInstances

section Generators

variable (R : Type*) {V C : Type*} (D : Digraph V) (c : V → V → C)

/-- Canonical embedding of `x : V →₀ R` into the vertex stratum of `GraphLie R D c`. -/
def vertex [Zero R] (x : V →₀ R) : GraphLie R D c := ⟨x, 0⟩

/-- Canonical embedding of `z : C →₀ R` into the central label stratum of `GraphLie R D c`. -/
def label [Zero R] (z : C →₀ R) : GraphLie R D c := ⟨0, z⟩

/-- Vertex generator `e_v` associated with `v : V`. -/
def genVertex [Zero R] [One R] (v : V) : GraphLie R D c := vertex R D c (Finsupp.single v 1)

/-- Central label generator `z_k` associated with `k : C`. -/
def genLabel [Zero R] [One R] (k : C) : GraphLie R D c := label R D c (Finsupp.single k 1)

variable {R D c}

theorem vertex_def [Zero R] (x : V →₀ R) : vertex R D c x = ⟨x, 0⟩ := by rfl

theorem label_def [Zero R] (z : C →₀ R) : label R D c z = ⟨0, z⟩ := by rfl

theorem genVertex_def [Zero R] [One R] (v : V) :
    genVertex R D c v = vertex R D c (Finsupp.single v 1) := by rfl

theorem genLabel_def [Zero R] [One R] (k : C) :
    genLabel R D c k = label R D c (Finsupp.single k 1) := by rfl

@[simp, grind =] theorem vertex_vertexPart [Zero R] (x : V →₀ R) :
    (vertex R D c x).vertexPart = x := by rfl

@[simp, grind =] theorem vertex_labelPart [Zero R] (x : V →₀ R) :
    (vertex R D c x).labelPart = 0 := by rfl

@[simp, grind =] theorem label_vertexPart [Zero R] (z : C →₀ R) :
    (label R D c z).vertexPart = 0 := by rfl

@[simp, grind =] theorem label_labelPart [Zero R] (z : C →₀ R) :
    (label R D c z).labelPart = z := by rfl

@[simp, grind =] theorem genVertex_vertexPart [Zero R] [One R] (v : V) :
    (genVertex R D c v).vertexPart = Finsupp.single v 1 := by rfl

@[simp, grind =] theorem genVertex_labelPart [Zero R] [One R] (v : V) :
    (genVertex R D c v).labelPart = 0 := by rfl

@[simp, grind =] theorem genLabel_vertexPart [Zero R] [One R] (k : C) :
    (genLabel R D c k).vertexPart = 0 := by rfl

@[simp, grind =] theorem genLabel_labelPart [Zero R] [One R] (k : C) :
    (genLabel R D c k).labelPart = Finsupp.single k 1 := by rfl

@[simp] theorem vertex_zero [Zero R] : vertex R D c 0 = 0 := by rfl

@[simp] theorem vertex_add [AddZeroClass R] (x y : V →₀ R) :
    vertex R D c (x + y) = vertex R D c x + vertex R D c y := by ext <;> simp

@[simp] theorem vertex_neg [SubNegZeroMonoid R] (x : V →₀ R) :
    vertex R D c (-x) = -vertex R D c x := by ext <;> simp

@[simp] theorem vertex_sub [SubNegZeroMonoid R] (x y : V →₀ R) :
    vertex R D c (x - y) = vertex R D c x - vertex R D c y := by ext <;> simp

@[simp] theorem vertex_smul {S : Type*} [Zero R] [SMulZeroClass S R] (s : S) (x : V →₀ R) :
    vertex R D c (s • x) = s • vertex R D c x := by ext <;> simp

@[simp] theorem label_zero [Zero R] : label R D c 0 = 0 := by rfl

@[simp] theorem label_add [AddZeroClass R] (z₁ z₂ : C →₀ R) :
    label R D c (z₁ + z₂) = label R D c z₁ + label R D c z₂ := by ext <;> simp

@[simp] theorem label_neg [SubNegZeroMonoid R] (z : C →₀ R) :
    label R D c (-z) = -label R D c z := by ext <;> simp

@[simp] theorem label_sub [SubNegZeroMonoid R] (z₁ z₂ : C →₀ R) :
    label R D c (z₁ - z₂) = label R D c z₁ - label R D c z₂ := by ext <;> simp

@[simp] theorem label_smul {S : Type*} [Zero R] [SMulZeroClass S R] (s : S) (z : C →₀ R) :
    label R D c (s • z) = s • label R D c z := by ext <;> simp

/-- `GraphLie.vertex` is injective. -/
theorem vertex_injective [Zero R] : Function.Injective (vertex R D c) :=
  fun _ _ h ↦ congrArg vertexPart h

/-- `GraphLie.label` is injective. -/
theorem label_injective [Zero R] : Function.Injective (label R D c) :=
  fun _ _ h ↦ congrArg labelPart h

@[simp] theorem vertex_inj [Zero R] {x y : V →₀ R} :
    vertex R D c x = vertex R D c y ↔ x = y := vertex_injective.eq_iff

@[simp] theorem label_inj [Zero R] {z₁ z₂ : C →₀ R} :
    label R D c z₁ = label R D c z₂ ↔ z₁ = z₂ := label_injective.eq_iff

@[simp] theorem vertex_eq_zero_iff [Zero R] {x : V →₀ R} : vertex R D c x = 0 ↔ x = 0 := vertex_inj

@[simp] theorem label_eq_zero_iff [Zero R] {z : C →₀ R} : label R D c z = 0 ↔ z = 0 := label_inj

@[simp, grind =] theorem vertex_single [Semiring R] (v : V) (r : R) :
    vertex R D c (Finsupp.single v r) = r • genVertex R D c v := by
  rw [genVertex_def, ← vertex_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

@[simp, grind =] theorem label_single [Semiring R] (k : C) (r : R) :
    label R D c (Finsupp.single k r) = r • genLabel R D c k := by
  rw [genLabel_def, ← label_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Every element of `GraphLie R D c` splits as `vertex x.vertexPart + label x.labelPart`. -/
theorem eq_vertex_add_label [AddZeroClass R] (x : GraphLie R D c) :
    x = vertex R D c x.vertexPart + label R D c x.labelPart := by ext <;> simp

/-- Over a nontrivial ring, distinct vertices give distinct vertex generators. -/
theorem genVertex_injective [Ring R] [Nontrivial R] : Function.Injective (genVertex R D c) :=
  fun _ _ h ↦ (Finsupp.single_left_inj (one_ne_zero : (1 : R) ≠ 0)).mp (vertex_injective h)

/-- Over a nontrivial ring, distinct labels give distinct label generators. -/
theorem genLabel_injective [Ring R] [Nontrivial R] : Function.Injective (genLabel R D c) :=
  fun _ _ h ↦ (Finsupp.single_left_inj (one_ne_zero : (1 : R) ≠ 0)).mp (label_injective h)

/-- Over a nontrivial ring, every vertex generator is nonzero. -/
theorem genVertex_ne_zero [Ring R] [Nontrivial R] (v : V) : genVertex R D c v ≠ 0 := by
  intro h; have h1 := congrArg (fun x : GraphLie R D c ↦ x.vertexPart v) h; simp at h1

/-- Over a nontrivial ring, every label generator is nonzero. -/
theorem genLabel_ne_zero [Ring R] [Nontrivial R] (k : C) : genLabel R D c k ≠ 0 := by
  intro h; have h1 := congrArg (fun x : GraphLie R D c ↦ x.labelPart k) h; simp at h1

variable (R D c) in
/-- Linear embedding `(V →₀ R) →ₗ[R] GraphLie R D c` onto the vertex stratum. -/
def vertexLinearMap [Ring R] : (V →₀ R) →ₗ[R] GraphLie R D c :=
  ⟨⟨vertex R D c, vertex_add⟩, vertex_smul⟩

variable (R D c) in
/-- Linear embedding `(C →₀ R) →ₗ[R] GraphLie R D c` onto the central label stratum. -/
def labelLinearMap [Ring R] : (C →₀ R) →ₗ[R] GraphLie R D c :=
  ⟨⟨label R D c, label_add⟩, label_smul⟩

@[simp] theorem vertexLinearMap_apply [Ring R] (x : V →₀ R) :
    vertexLinearMap R D c x = vertex R D c x := by rfl

@[simp] theorem labelLinearMap_apply [Ring R] (z : C →₀ R) :
    labelLinearMap R D c z = label R D c z := by rfl

end Generators

section LieStructure

variable {R V C : Type*} [CommRing R] {D : Digraph V} {c : V → V → C}

/-- Lie bracket on `GraphLie R D c` given by bilinear extension of `edgeBracket`. -/
instance instBracket : Bracket (GraphLie R D c) (GraphLie R D c) where
  bracket x y :=
    ⟨0, x.vertexPart.sum fun u a ↦ y.vertexPart.sum fun v b ↦ (a * b) • edgeBracket R D c u v⟩

@[simp, grind =] theorem lie_vertexPart (x y : GraphLie R D c) : ⁅x, y⁆.vertexPart = 0 := rfl

/-- Label coordinate of the Lie bracket `⁅x, y⁆` in `GraphLie R D c`. -/
theorem lie_labelPart (x y : GraphLie R D c) :
    ⁅x, y⁆.labelPart =
      x.vertexPart.sum fun u a ↦ y.vertexPart.sum fun v b ↦ (a * b) • edgeBracket R D c u v := rfl

/-- `GraphLie R D c` is unconditionally a Lie ring for any digraph `D`, edge labeling `c`, and
commutative ring `R` (including characteristic `2`). -/
instance instLieRing : LieRing (GraphLie R D c) where
  add_lie _ _ _ := by ext <;> simp [lie_labelPart, finsuppSum_bracket_add_left]
  lie_add _ _ _ := by ext <;> simp [lie_labelPart, finsuppSum_bracket_add_right]
  lie_self x := by
    ext <;> simp [lie_labelPart, finsuppSum_bracket_self (edgeBracket R D c)
      edgeBracket_self edgeBracket_swap]
  leibniz_lie _ _ _ := by ext <;> simp [lie_labelPart]

/-- `GraphLie R D c` is unconditionally an `R`-Lie algebra over any commutative ring `R`. -/
instance instLieAlgebra : _root_.LieAlgebra R (GraphLie R D c) where
  lie_smul _ _ _ := by ext <;> simp [lie_labelPart, finsuppSum_bracket_smul_right]

/-- Any Lie bracket in `GraphLie R D c` lands in the label stratum. -/
theorem bracket_eq_label (x y : GraphLie R D c) :
    ⁅x, y⁆ = label R D c (x.vertexPart.sum fun u a ↦ y.vertexPart.sum fun v b ↦
      (a * b) • edgeBracket R D c u v) := by rfl

/-- Bracket of two vertex generators equals `label R D c (edgeBracket R D c u v)`. -/
@[simp, grind =] theorem bracket_genVertex_genVertex (u v : V) :
    ⁅genVertex R D c u, genVertex R D c v⁆ = label R D c (edgeBracket R D c u v) := by
  rw [bracket_eq_label]; simp

/-- On an asymmetric forward arc `u → v`, `⁅e_u, e_v⁆ = z_{c(u, v)}`. -/
theorem bracket_genVertex_genVertex_of_adj {u v : V} (huv : D.Adj u v) (hvu : ¬ D.Adj v u) :
    ⁅genVertex R D c u, genVertex R D c v⁆ = genLabel R D c (c u v) := by
  rw [bracket_genVertex_genVertex, edgeBracket_of_adj huv hvu, label_single, one_smul]

/-- On an asymmetric reverse arc `v → u`, `⁅e_u, e_v⁆ = -z_{c(v, u)}`. -/
theorem bracket_genVertex_genVertex_of_rev {u v : V} (hvu : D.Adj v u) (huv : ¬ D.Adj u v) :
    ⁅genVertex R D c u, genVertex R D c v⁆ = -genLabel R D c (c v u) := by
  rw [bracket_genVertex_genVertex, edgeBracket_of_rev hvu huv, label_neg, label_single, one_smul]

/-- On a symmetric pair of arcs, `⁅e_u, e_v⁆ = 0`. -/
theorem bracket_genVertex_genVertex_of_symm {u v : V} (huv : D.Adj u v) (hvu : D.Adj v u) :
    ⁅genVertex R D c u, genVertex R D c v⁆ = 0 := by
  rw [bracket_genVertex_genVertex, edgeBracket_of_symm huv hvu, label_zero]

/-- On a non-adjacent pair of vertices, `⁅e_u, e_v⁆ = 0`. -/
theorem bracket_genVertex_genVertex_of_not_adj {u v : V} (huv : ¬ D.Adj u v) (hvu : ¬ D.Adj v u) :
    ⁅genVertex R D c u, genVertex R D c v⁆ = 0 := by
  rw [bracket_genVertex_genVertex, edgeBracket_of_not_adj huv hvu, label_zero]

/-- In an oriented digraph, `D.Adj u v` gives `⁅e_u, e_v⁆ = z_{c(u, v)}`. -/
theorem bracket_genVertex_genVertex_of_isOriented_adj (hD : D.IsOriented) {u v : V}
    (huv : D.Adj u v) : ⁅genVertex R D c u, genVertex R D c v⁆ = genLabel R D c (c u v) :=
  bracket_genVertex_genVertex_of_adj huv (hD.not_adj_symm huv)

/-- In an oriented digraph, `D.Adj v u` gives `⁅e_u, e_v⁆ = -z_{c(v, u)}`. -/
theorem bracket_genVertex_genVertex_of_isOriented_rev (hD : D.IsOriented) {u v : V}
    (hvu : D.Adj v u) : ⁅genVertex R D c u, genVertex R D c v⁆ = -genLabel R D c (c v u) :=
  bracket_genVertex_genVertex_of_rev hvu (hD.not_adj_symm hvu)

/-- Elements of the label stratum are central on the left. -/
@[simp, grind =] theorem label_bracket (z : C →₀ R) (x : GraphLie R D c) :
    ⁅label R D c z, x⁆ = 0 := by ext <;> simp [lie_labelPart]

/-- Elements of the label stratum are central on the right. -/
@[simp, grind =] theorem bracket_label (x : GraphLie R D c) (z : C →₀ R) :
    ⁅x, label R D c z⁆ = 0 := by ext <;> simp [lie_labelPart]

/-- Central label generators commute with every element on the left. -/
@[simp, grind =] theorem genLabel_bracket (k : C) (x : GraphLie R D c) :
    ⁅genLabel R D c k, x⁆ = 0 := label_bracket _ x

/-- Central label generators commute with every element on the right. -/
@[simp, grind =] theorem bracket_genLabel (x : GraphLie R D c) (k : C) :
    ⁅x, genLabel R D c k⁆ = 0 := bracket_label x _

/-- Every left-nested triple bracket vanishes in `GraphLie R D c`. -/
theorem lie_lie_eq_zero (x y z : GraphLie R D c) : ⁅⁅x, y⁆, z⁆ = 0 := by
  ext <;> simp [lie_labelPart]

/-- Every right-nested triple bracket vanishes in `GraphLie R D c` (simp-normal form). -/
@[simp, grind =] theorem lie_lie_eq_zero' (x y z : GraphLie R D c) : ⁅x, ⁅y, z⁆⁆ = 0 := by
  ext <;> simp [lie_labelPart]

variable (R D c) in
/-- The second term of the lower central series of `GraphLie R D c` vanishes, so `GraphLie R D c`
is nilpotent of step at most `2`. -/
theorem lowerCentralSeries_two_eq_bot :
    LieModule.lowerCentralSeries R (GraphLie R D c) (GraphLie R D c) 2 = ⊥ :=
  twoStep_lowerCentralSeries_two_eq_bot R (GraphLie R D c) lie_lie_eq_zero'

/-- Every `GraphLie R D c` is nilpotent as a Lie ring. -/
instance instIsNilpotent : LieRing.IsNilpotent (GraphLie R D c) :=
  (LieModule.isNilpotent_iff R _ _).mpr ⟨2, lowerCentralSeries_two_eq_bot R D c⟩

end LieStructure

section BasisAndFinrank

variable (R : Type*) {V C : Type*} (D : Digraph V) (c : V → V → C)

/-- Canonical `(V ⊕ C)`-indexed `R`-basis of `GraphLie R D c` sending `Sum.inl v` to
`genVertex R D c v` and `Sum.inr k` to `genLabel R D c k`. -/
def basis [Ring R] : Module.Basis (V ⊕ C) R (GraphLie R D c) :=
  Module.Basis.ofRepr ((equivProd R D c).trans (Finsupp.sumFinsuppLEquivProdFinsupp R).symm)

variable {R D c}

@[simp, grind =] theorem basis_inl [Ring R] (v : V) :
    basis R D c (Sum.inl v) = genVertex R D c v := prodEquiv_basis_inl (equivProd R D c) v

@[simp, grind =] theorem basis_inr [Ring R] (k : C) :
    basis R D c (Sum.inr k) = genLabel R D c k := prodEquiv_basis_inr (equivProd R D c) k

@[simp, grind =] theorem repr_inl [Ring R] (x : GraphLie R D c) (v : V) :
    (basis R D c).repr x (Sum.inl v) = x.vertexPart v := by rfl

@[simp, grind =] theorem repr_inr [Ring R] (x : GraphLie R D c) (k : C) :
    (basis R D c).repr x (Sum.inr k) = x.labelPart k := by rfl

/-- `GraphLie R D c` is a free `R`-module for arbitrary index types `V` and `C`. -/
instance instModuleFree [Ring R] : Module.Free R (GraphLie R D c) :=
  Module.Free.of_basis (basis R D c)

/-- `GraphLie R D c` is finitely generated over `R` whenever `V` and `C` are finite. -/
instance instModuleFinite [Ring R] [Finite V] [Finite C] : Module.Finite R (GraphLie R D c) :=
  Module.Finite.of_basis (basis R D c)

variable (R D c) in
/-- Over any ring satisfying the strong rank condition and finite index types `V, C`, the rank of
`GraphLie R D c` equals `Fintype.card V + Fintype.card C`. -/
@[simp] theorem finrank_graphLie [Ring R] [Fintype V] [Fintype C] [StrongRankCondition R] :
    Module.finrank R (GraphLie R D c) = Fintype.card V + Fintype.card C := by
  rw [Module.finrank_eq_card_basis (basis R D c), Fintype.card_sum]

variable (R D c) in
/-- All structure constants of `GraphLie R D c` in the canonical basis lie in `{-1, 0, 1}`. -/
theorem structureConstant_mem_negOne_zero_one [CommRing R] (i j k : V ⊕ C) :
    (basis R D c).repr ⁅basis R D c i, basis R D c j⁆ k ∈ ({-1, 0, 1} : Set R) := by
  rcases i with u | a <;> rcases j with v | b <;> rcases k with w | l
  · simp
  · simpa only [basis_inl, bracket_genVertex_genVertex, repr_inr, label_labelPart] using
      edgeBracket_apply_mem (R := R) (D := D) (c := c) u v l
  all_goals simp

end BasisAndFinrank

section Stratification

variable (R : Type*) {V C : Type*} [CommRing R] (D : Digraph V) (c : V → V → C)

/-- First stratum `V₋₁ = ker labelProj` of `GraphLie R D c` (`labelPart = 0`). -/
def stratumNegOne : Submodule R (GraphLie R D c) := LinearMap.ker (labelProj R D c)

/-- Second stratum `V₋₂ = ker vertexProj` of `GraphLie R D c` (`vertexPart = 0`). -/
def stratumNegTwo : Submodule R (GraphLie R D c) := LinearMap.ker (vertexProj R D c)

variable {R D c}

@[simp, grind =] theorem mem_stratumNegOne_iff (x : GraphLie R D c) :
    x ∈ stratumNegOne R D c ↔ x.labelPart = 0 := by rfl

@[simp, grind =] theorem mem_stratumNegTwo_iff (x : GraphLie R D c) :
    x ∈ stratumNegTwo R D c ↔ x.vertexPart = 0 := by rfl

/-- Every vertex-supported element lies in `stratumNegOne R D c`. -/
theorem vertex_mem_stratumNegOne (x : V →₀ R) : vertex R D c x ∈ stratumNegOne R D c := by
  simp

/-- Every vertex generator lies in `stratumNegOne R D c`. -/
theorem genVertex_mem_stratumNegOne (v : V) : genVertex R D c v ∈ stratumNegOne R D c := by
  simp

/-- Every label-supported element lies in `stratumNegTwo R D c`. -/
theorem label_mem_stratumNegTwo (z : C →₀ R) : label R D c z ∈ stratumNegTwo R D c := by
  simp

/-- Every label generator lies in `stratumNegTwo R D c`. -/
theorem genLabel_mem_stratumNegTwo (k : C) : genLabel R D c k ∈ stratumNegTwo R D c := by
  simp

/-- Every Lie bracket in `GraphLie R D c` lies in the second stratum `stratumNegTwo R D c`. -/
theorem lie_mem_stratumNegTwo (x y : GraphLie R D c) :
    ⁅x, y⁆ ∈ stratumNegTwo R D c := by simp

variable (R D c) in
/-- The first stratum `stratumNegOne R D c` is the `R`-linear span of the vertex generators. -/
theorem stratumNegOne_eq_span :
    stratumNegOne R D c = Submodule.span R (Set.range (genVertex R D c)) := by
  refine le_antisymm (fun x hx ↦ ?_)
    (Submodule.span_le.mpr fun _ ⟨v, hv⟩ ↦ hv ▸ genVertex_mem_stratumNegOne v)
  have hx' : x = vertexLinearMap R D c x.vertexPart := by
    ext <;> simp [(mem_stratumNegOne_iff x).mp hx]
  rw [hx', ← Finsupp.sum_single x.vertexPart, map_finsuppSum]
  refine Submodule.sum_mem _ fun v _ ↦ ?_
  simp only [vertexLinearMap_apply, vertex_single]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

variable (R D c) in
/-- The second stratum `stratumNegTwo R D c` is the `R`-linear span of the label generators. -/
theorem stratumNegTwo_eq_span :
    stratumNegTwo R D c = Submodule.span R (Set.range (genLabel R D c)) := by
  refine le_antisymm (fun x hx ↦ ?_)
    (Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ genLabel_mem_stratumNegTwo k)
  have hx' : x = labelLinearMap R D c x.labelPart := by
    ext <;> simp [(mem_stratumNegTwo_iff x).mp hx]
  rw [hx', ← Finsupp.sum_single x.labelPart, map_finsuppSum]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  simp only [labelLinearMap_apply, label_single]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

variable (R D c) in
/-- Direct-sum decomposition `GraphLie R D c = V₋₁ ⊕ V₋₂`. -/
theorem isCompl_stratum : IsCompl (stratumNegOne R D c) (stratumNegTwo R D c) := by
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro x hx; rw [Submodule.mem_inf, mem_stratumNegOne_iff, mem_stratumNegTwo_iff] at hx
    ext <;> simp [hx.1, hx.2]
  · rw [codisjoint_iff, eq_top_iff]
    exact fun x _ ↦ Submodule.mem_sup.mpr ⟨vertex R D c x.vertexPart, vertex_mem_stratumNegOne _,
      label R D c x.labelPart, label_mem_stratumNegTwo _, (eq_vertex_add_label x).symm⟩

variable (R D c) in
/-- The second stratum `stratumNegTwo R D c` is contained in the center of `GraphLie R D c`. -/
theorem stratumNegTwo_le_center :
    (stratumNegTwo R D c : Set (GraphLie R D c)) ⊆ _root_.LieAlgebra.center R (GraphLie R D c) := by
  intro x hx; rw [SetLike.mem_coe, LieModule.mem_maxTrivSubmodule]; intro y
  have hx' : x = label R D c x.labelPart := by ext <;> simp [(mem_stratumNegTwo_iff x).mp hx]
  rw [hx', bracket_label]

variable (R D c) in
/-- The bracket of `stratumNegOne R D c` with itself is contained in `stratumNegTwo R D c`. -/
theorem bracket_stratumNegOne_le_stratumNegTwo :
    Submodule.span R { ⁅x, y⁆ | (x ∈ stratumNegOne R D c) (y ∈ stratumNegOne R D c) } ≤
      stratumNegTwo R D c :=
  Submodule.span_le.mpr fun _ ⟨x, _, y, _, h⟩ ↦ h ▸ lie_mem_stratumNegTwo x y

variable (R D c) in
/-- When `D` is oriented and every label `k : C` appears on at least one directed edge of `D`,
`[V₋₁, V₋₁] = V₋₂`. -/
theorem bracket_stratumNegOne_eq_stratumNegTwo (hD : D.IsOriented)
    (hc : ∀ k : C, ∃ u v : V, D.Adj u v ∧ c u v = k) :
    Submodule.span R { ⁅x, y⁆ | (x ∈ stratumNegOne R D c) (y ∈ stratumNegOne R D c) } =
      stratumNegTwo R D c := by
  apply le_antisymm (bracket_stratumNegOne_le_stratumNegTwo R D c)
  rw [stratumNegTwo_eq_span, Submodule.span_le]; rintro _ ⟨k, rfl⟩
  obtain ⟨u, v, huv, rfl⟩ := hc k
  exact Submodule.subset_span ⟨genVertex R D c u, genVertex_mem_stratumNegOne u,
    genVertex R D c v, genVertex_mem_stratumNegOne v,
    bracket_genVertex_genVertex_of_isOriented_adj hD huv⟩

variable (R D c) in
/-- The first term of the lower central series is contained in `stratumNegTwo R D c`. -/
theorem lowerCentralSeries_one_le_stratumNegTwo :
    (LieModule.lowerCentralSeries R (GraphLie R D c) (GraphLie R D c) 1).toSubmodule ≤
      stratumNegTwo R D c := by
  rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span']
  exact Submodule.span_le.mpr fun _ ⟨x, _, y, _, h⟩ ↦ h ▸ lie_mem_stratumNegTwo x y

variable (R D c) in
/-- When `D` is oriented and every label appears on an edge, the first term of the lower central
series equals `stratumNegTwo R D c`. -/
theorem lowerCentralSeries_one_eq_stratumNegTwo (hD : D.IsOriented)
    (hc : ∀ k : C, ∃ u v : V, D.Adj u v ∧ c u v = k) :
    (LieModule.lowerCentralSeries R (GraphLie R D c) (GraphLie R D c) 1).toSubmodule =
      stratumNegTwo R D c := by
  apply le_antisymm (lowerCentralSeries_one_le_stratumNegTwo R D c)
  rw [← bracket_stratumNegOne_eq_stratumNegTwo R D c hD hc, LieModule.lowerCentralSeries_succ,
    LieSubmodule.lieIdeal_oper_eq_linear_span']
  exact Submodule.span_mono fun _ ⟨x, _, y, _, hxy⟩ ↦
    ⟨x, LieSubmodule.mem_top x, y, LieSubmodule.mem_top y, hxy⟩

end Stratification

end GraphLie

/-! ### 3. Weighted generalization `WeightedGraphLie` -/

/-- Weighted two-step nilpotent Lie algebra over `R` associated with a directed graph
`D : Digraph V`, edge weights `w : V → V → R`, and edge labeling `c : V → V → C`. -/
@[ext] structure WeightedGraphLie (R : Type*) {V C : Type*} [Zero R] (D : Digraph V)
    (w : V → V → R) (c : V → V → C) where
  /-- The vertex-space coordinate in `V →₀ R`. -/
  vertexPart : V →₀ R
  /-- The label-space coordinate in `C →₀ R`. -/
  labelPart : C →₀ R

namespace WeightedGraphLie

section ModuleInstances

variable {R V C : Type*} {D : Digraph V} {w : V → V → R} {c : V → V → C}

/-- Zero element of `WeightedGraphLie R D w c`. -/
instance [Zero R] : Zero (WeightedGraphLie R D w c) := ⟨⟨0, 0⟩⟩

/-- Inhabited instance for `WeightedGraphLie R D w c`. -/
instance [Zero R] : Inhabited (WeightedGraphLie R D w c) := ⟨0⟩

/-- Componentwise addition on `WeightedGraphLie R D w c`. -/
instance [AddZeroClass R] : Add (WeightedGraphLie R D w c) :=
  ⟨fun x y ↦ ⟨x.vertexPart + y.vertexPart, x.labelPart + y.labelPart⟩⟩

/-- Componentwise negation on `WeightedGraphLie R D w c`. -/
instance [SubNegZeroMonoid R] : Neg (WeightedGraphLie R D w c) :=
  ⟨fun x ↦ ⟨-x.vertexPart, -x.labelPart⟩⟩

/-- Componentwise subtraction on `WeightedGraphLie R D w c`. -/
instance [SubNegZeroMonoid R] : Sub (WeightedGraphLie R D w c) :=
  ⟨fun x y ↦ ⟨x.vertexPart - y.vertexPart, x.labelPart - y.labelPart⟩⟩

/-- Componentwise scalar multiplication on `WeightedGraphLie R D w c`. -/
instance {S : Type*} [Zero R] [SMulZeroClass S R] : SMul S (WeightedGraphLie R D w c) :=
  ⟨fun s x ↦ ⟨s • x.vertexPart, s • x.labelPart⟩⟩

@[simp, grind =] theorem zero_vertexPart [Zero R] :
    (0 : WeightedGraphLie R D w c).vertexPart = 0 := rfl

@[simp, grind =] theorem zero_labelPart [Zero R] :
    (0 : WeightedGraphLie R D w c).labelPart = 0 := rfl

@[simp, grind =] theorem add_vertexPart [AddZeroClass R] (x y : WeightedGraphLie R D w c) :
    (x + y).vertexPart = x.vertexPart + y.vertexPart := rfl

@[simp, grind =] theorem add_labelPart [AddZeroClass R] (x y : WeightedGraphLie R D w c) :
    (x + y).labelPart = x.labelPart + y.labelPart := rfl

@[simp, grind =] theorem neg_vertexPart [SubNegZeroMonoid R] (x : WeightedGraphLie R D w c) :
    (-x).vertexPart = -x.vertexPart := rfl

@[simp, grind =] theorem neg_labelPart [SubNegZeroMonoid R] (x : WeightedGraphLie R D w c) :
    (-x).labelPart = -x.labelPart := rfl

@[simp, grind =] theorem sub_vertexPart [SubNegZeroMonoid R] (x y : WeightedGraphLie R D w c) :
    (x - y).vertexPart = x.vertexPart - y.vertexPart := rfl

@[simp, grind =] theorem sub_labelPart [SubNegZeroMonoid R] (x y : WeightedGraphLie R D w c) :
    (x - y).labelPart = x.labelPart - y.labelPart := rfl

@[simp, grind =] theorem smul_vertexPart {S : Type*} [Zero R] [SMulZeroClass S R] (s : S)
    (x : WeightedGraphLie R D w c) : (s • x).vertexPart = s • x.vertexPart := rfl

@[simp, grind =] theorem smul_labelPart {S : Type*} [Zero R] [SMulZeroClass S R] (s : S)
    (x : WeightedGraphLie R D w c) : (s • x).labelPart = s • x.labelPart := rfl

/-- Componentwise additive commutative group structure on `WeightedGraphLie R D w c`. -/
instance instAddCommGroup [AddCommGroup R] : AddCommGroup (WeightedGraphLie R D w c) :=
  Function.Injective.addCommGroup (fun x : WeightedGraphLie R D w c ↦ (x.vertexPart, x.labelPart))
    (fun _ _ h ↦ WeightedGraphLie.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp)

/-- Componentwise `S`-module structure on `WeightedGraphLie R D w c`. -/
instance instModule {S : Type*} [Semiring S] [AddCommGroup R] [Module S R] :
    Module S (WeightedGraphLie R D w c) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_smul]
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add]
  add_smul _ _ _ := by ext <;> simp [add_smul]
  zero_smul _ := by ext <;> simp

variable (R) in
/-- Coordinate `R`-linear equivalence `WeightedGraphLie R D w c ≃ₗ[R] (V →₀ R) × (C →₀ R)`. -/
def equivProd [Ring R] (D : Digraph V) (w : V → V → R) (c : V → V → C) :
    WeightedGraphLie R D w c ≃ₗ[R] (V →₀ R) × (C →₀ R) :=
  ⟨⟨⟨fun x ↦ (x.vertexPart, x.labelPart), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equivProd_apply [Ring R] (x : WeightedGraphLie R D w c) :
    equivProd R D w c x = (x.vertexPart, x.labelPart) := by rfl

@[simp, grind =] theorem equivProd_symm_apply [Ring R] (p : (V →₀ R) × (C →₀ R)) :
    (equivProd R D w c).symm p = ⟨p.1, p.2⟩ := by rfl

end ModuleInstances

section Generators

variable (R : Type*) {V C : Type*} (D : Digraph V) (w : V → V → R) (c : V → V → C)

/-- Canonical embedding of `x : V →₀ R` into the vertex stratum of `WeightedGraphLie R D w c`. -/
def vertex [Zero R] (x : V →₀ R) : WeightedGraphLie R D w c := ⟨x, 0⟩

/-- Canonical embedding of `z : C →₀ R` into the label stratum of `WeightedGraphLie R D w c`. -/
def label [Zero R] (z : C →₀ R) : WeightedGraphLie R D w c := ⟨0, z⟩

/-- Vertex generator `e_v` associated with `v : V` in `WeightedGraphLie R D w c`. -/
def genVertex [Zero R] [One R] (v : V) : WeightedGraphLie R D w c :=
  vertex R D w c (Finsupp.single v 1)

/-- Central label generator `z_k` associated with `k : C` in `WeightedGraphLie R D w c`. -/
def genLabel [Zero R] [One R] (k : C) : WeightedGraphLie R D w c :=
  label R D w c (Finsupp.single k 1)

variable {R D w c}

theorem vertex_def [Zero R] (x : V →₀ R) : vertex R D w c x = ⟨x, 0⟩ := by rfl

theorem label_def [Zero R] (z : C →₀ R) : label R D w c z = ⟨0, z⟩ := by rfl

theorem genVertex_def [Zero R] [One R] (v : V) :
    genVertex R D w c v = vertex R D w c (Finsupp.single v 1) := by rfl

theorem genLabel_def [Zero R] [One R] (k : C) :
    genLabel R D w c k = label R D w c (Finsupp.single k 1) := by rfl

@[simp, grind =] theorem vertex_vertexPart [Zero R] (x : V →₀ R) :
    (vertex R D w c x).vertexPart = x := by rfl

@[simp, grind =] theorem vertex_labelPart [Zero R] (x : V →₀ R) :
    (vertex R D w c x).labelPart = 0 := by rfl

@[simp, grind =] theorem label_vertexPart [Zero R] (z : C →₀ R) :
    (label R D w c z).vertexPart = 0 := by rfl

@[simp, grind =] theorem label_labelPart [Zero R] (z : C →₀ R) :
    (label R D w c z).labelPart = z := by rfl

@[simp, grind =] theorem genVertex_vertexPart [Zero R] [One R] (v : V) :
    (genVertex R D w c v).vertexPart = Finsupp.single v 1 := by rfl

@[simp, grind =] theorem genVertex_labelPart [Zero R] [One R] (v : V) :
    (genVertex R D w c v).labelPart = 0 := by rfl

@[simp, grind =] theorem genLabel_vertexPart [Zero R] [One R] (k : C) :
    (genLabel R D w c k).vertexPart = 0 := by rfl

@[simp, grind =] theorem genLabel_labelPart [Zero R] [One R] (k : C) :
    (genLabel R D w c k).labelPart = Finsupp.single k 1 := by rfl

@[simp] theorem vertex_zero [Zero R] : vertex R D w c 0 = 0 := by rfl

@[simp] theorem label_zero [Zero R] : label R D w c 0 = 0 := by rfl

@[simp] theorem label_neg [SubNegZeroMonoid R] (z : C →₀ R) :
    label R D w c (-z) = -label R D w c z := by ext <;> simp

@[simp] theorem label_smul {S : Type*} [Zero R] [SMulZeroClass S R] (s : S) (z : C →₀ R) :
    label R D w c (s • z) = s • label R D w c z := by ext <;> simp

@[simp, grind =] theorem label_single [Semiring R] (k : C) (r : R) :
    label R D w c (Finsupp.single k r) = r • genLabel R D w c k := by
  rw [genLabel_def, ← label_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

end Generators

section LieStructure

variable {R V C : Type*} [CommRing R] {D : Digraph V} {w : V → V → R} {c : V → V → C}

/-- Lie bracket on `WeightedGraphLie R D w c` via bilinear extension of `weightedEdgeBracket`. -/
instance instBracket : Bracket (WeightedGraphLie R D w c) (WeightedGraphLie R D w c) where
  bracket x y :=
    ⟨0, x.vertexPart.sum fun u a ↦ y.vertexPart.sum fun v b ↦
      (a * b) • weightedEdgeBracket R D w c u v⟩

@[simp, grind =] theorem lie_vertexPart (x y : WeightedGraphLie R D w c) :
    ⁅x, y⁆.vertexPart = 0 := rfl

/-- Label coordinate of the Lie bracket `⁅x, y⁆` in `WeightedGraphLie R D w c`. -/
theorem lie_labelPart (x y : WeightedGraphLie R D w c) :
    ⁅x, y⁆.labelPart =
      x.vertexPart.sum fun u a ↦ y.vertexPart.sum fun v b ↦
        (a * b) • weightedEdgeBracket R D w c u v := rfl

/-- `WeightedGraphLie R D w c` is unconditionally a Lie ring over any commutative ring `R`. -/
instance instLieRing : LieRing (WeightedGraphLie R D w c) where
  add_lie _ _ _ := by ext <;> simp [lie_labelPart, finsuppSum_bracket_add_left]
  lie_add _ _ _ := by ext <;> simp [lie_labelPart, finsuppSum_bracket_add_right]
  lie_self x := by
    ext <;> simp [lie_labelPart, finsuppSum_bracket_self (weightedEdgeBracket R D w c)
      weightedEdgeBracket_self weightedEdgeBracket_swap]
  leibniz_lie _ _ _ := by ext <;> simp [lie_labelPart]

/-- `WeightedGraphLie R D w c` is unconditionally an `R`-Lie algebra over any commutative ring
`R`. -/
instance instLieAlgebra : _root_.LieAlgebra R (WeightedGraphLie R D w c) where
  lie_smul _ _ _ := by ext <;> simp [lie_labelPart, finsuppSum_bracket_smul_right]

/-- Bracket of two vertex generators in `WeightedGraphLie R D w c`. -/
@[simp, grind =] theorem bracket_genVertex_genVertex (u v : V) :
    ⁅genVertex R D w c u, genVertex R D w c v⁆ =
      label R D w c (weightedEdgeBracket R D w c u v) := by ext <;> simp [lie_labelPart]

/-- On an asymmetric forward arc `u → v`, `⁅e_u, e_v⁆ = w u v • z_{c(u, v)}`. -/
theorem bracket_genVertex_genVertex_of_adj {u v : V} (huv : D.Adj u v) (hvu : ¬ D.Adj v u) :
    ⁅genVertex R D w c u, genVertex R D w c v⁆ = w u v • genLabel R D w c (c u v) := by
  rw [bracket_genVertex_genVertex, weightedEdgeBracket_of_adj huv hvu, label_single]

/-- On an asymmetric reverse arc `v → u`, `⁅e_u, e_v⁆ = -(w v u • z_{c(v, u)})`. -/
theorem bracket_genVertex_genVertex_of_rev {u v : V} (hvu : D.Adj v u) (huv : ¬ D.Adj u v) :
    ⁅genVertex R D w c u, genVertex R D w c v⁆ = -(w v u • genLabel R D w c (c v u)) := by
  rw [bracket_genVertex_genVertex, weightedEdgeBracket_of_rev hvu huv, label_neg, label_single]

/-- On a symmetric pair of arcs, `⁅e_u, e_v⁆ = 0`. -/
theorem bracket_genVertex_genVertex_of_symm {u v : V} (huv : D.Adj u v) (hvu : D.Adj v u) :
    ⁅genVertex R D w c u, genVertex R D w c v⁆ = 0 := by
  rw [bracket_genVertex_genVertex, weightedEdgeBracket_of_symm huv hvu, label_zero]

/-- On a non-adjacent pair of vertices, `⁅e_u, e_v⁆ = 0`. -/
theorem bracket_genVertex_genVertex_of_not_adj {u v : V} (huv : ¬ D.Adj u v) (hvu : ¬ D.Adj v u) :
    ⁅genVertex R D w c u, genVertex R D w c v⁆ = 0 := by
  rw [bracket_genVertex_genVertex, weightedEdgeBracket_of_not_adj huv hvu, label_zero]

/-- In an oriented digraph, `D.Adj u v` gives `⁅e_u, e_v⁆ = w u v • z_{c(u, v)}`. -/
theorem bracket_genVertex_genVertex_of_isOriented_adj (hD : D.IsOriented) {u v : V}
    (huv : D.Adj u v) :
    ⁅genVertex R D w c u, genVertex R D w c v⁆ = w u v • genLabel R D w c (c u v) :=
  bracket_genVertex_genVertex_of_adj huv (hD.not_adj_symm huv)

/-- In an oriented digraph, `D.Adj v u` gives `⁅e_u, e_v⁆ = -(w v u • z_{c(v, u)})`. -/
theorem bracket_genVertex_genVertex_of_isOriented_rev (hD : D.IsOriented) {u v : V}
    (hvu : D.Adj v u) :
    ⁅genVertex R D w c u, genVertex R D w c v⁆ = -(w v u • genLabel R D w c (c v u)) :=
  bracket_genVertex_genVertex_of_rev hvu (hD.not_adj_symm hvu)

/-- Elements of the label stratum are central on the left in `WeightedGraphLie R D w c`. -/
@[simp, grind =] theorem label_bracket (z : C →₀ R) (x : WeightedGraphLie R D w c) :
    ⁅label R D w c z, x⁆ = 0 := by ext <;> simp [lie_labelPart]

/-- Elements of the label stratum are central on the right in `WeightedGraphLie R D w c`. -/
@[simp, grind =] theorem bracket_label (x : WeightedGraphLie R D w c) (z : C →₀ R) :
    ⁅x, label R D w c z⁆ = 0 := by ext <;> simp [lie_labelPart]

/-- Central label generators commute with every element on the left. -/
@[simp, grind =] theorem genLabel_bracket (k : C) (x : WeightedGraphLie R D w c) :
    ⁅genLabel R D w c k, x⁆ = 0 := label_bracket _ x

/-- Central label generators commute with every element on the right. -/
@[simp, grind =] theorem bracket_genLabel (x : WeightedGraphLie R D w c) (k : C) :
    ⁅x, genLabel R D w c k⁆ = 0 := bracket_label x _

/-- Every left-nested triple bracket vanishes in `WeightedGraphLie R D w c`. -/
theorem lie_lie_eq_zero (x y z : WeightedGraphLie R D w c) : ⁅⁅x, y⁆, z⁆ = 0 := by
  ext <;> simp [lie_labelPart]

/-- Every right-nested triple bracket vanishes in `WeightedGraphLie R D w c`. -/
@[simp, grind =] theorem lie_lie_eq_zero' (x y z : WeightedGraphLie R D w c) : ⁅x, ⁅y, z⁆⁆ = 0 := by
  ext <;> simp [lie_labelPart]

variable (R D w c) in
/-- The second term of the lower central series of `WeightedGraphLie R D w c` vanishes. -/
theorem lowerCentralSeries_two_eq_bot :
    LieModule.lowerCentralSeries R (WeightedGraphLie R D w c) (WeightedGraphLie R D w c) 2 = ⊥ :=
  twoStep_lowerCentralSeries_two_eq_bot R (WeightedGraphLie R D w c) lie_lie_eq_zero'

/-- Every `WeightedGraphLie R D w c` is nilpotent as a Lie ring. -/
instance instIsNilpotent : LieRing.IsNilpotent (WeightedGraphLie R D w c) :=
  (LieModule.isNilpotent_iff R _ _).mpr ⟨2, lowerCentralSeries_two_eq_bot R D w c⟩

end LieStructure

section BasisAndFinrank

variable (R : Type*) {V C : Type*} (D : Digraph V) (w : V → V → R) (c : V → V → C)

/-- Canonical `(V ⊕ C)`-indexed `R`-basis of `WeightedGraphLie R D w c` sending `Sum.inl v` to
`genVertex R D w c v` and `Sum.inr k` to `genLabel R D w c k`. -/
def basis [Ring R] : Module.Basis (V ⊕ C) R (WeightedGraphLie R D w c) :=
  Module.Basis.ofRepr ((equivProd R D w c).trans (Finsupp.sumFinsuppLEquivProdFinsupp R).symm)

variable {R D w c}

@[simp, grind =] theorem basis_inl [Ring R] (v : V) :
    basis R D w c (Sum.inl v) = genVertex R D w c v := prodEquiv_basis_inl (equivProd R D w c) v

@[simp, grind =] theorem basis_inr [Ring R] (k : C) :
    basis R D w c (Sum.inr k) = genLabel R D w c k := prodEquiv_basis_inr (equivProd R D w c) k

@[simp, grind =] theorem repr_inl [Ring R] (x : WeightedGraphLie R D w c) (v : V) :
    (basis R D w c).repr x (Sum.inl v) = x.vertexPart v := by rfl

@[simp, grind =] theorem repr_inr [Ring R] (x : WeightedGraphLie R D w c) (k : C) :
    (basis R D w c).repr x (Sum.inr k) = x.labelPart k := by rfl

/-- `WeightedGraphLie R D w c` is a free `R`-module for arbitrary index types `V` and `C`. -/
instance instModuleFree [Ring R] : Module.Free R (WeightedGraphLie R D w c) :=
  Module.Free.of_basis (basis R D w c)

/-- `WeightedGraphLie R D w c` is finitely generated over `R` whenever `V` and `C` are finite. -/
instance instModuleFinite [Ring R] [Finite V] [Finite C] :
    Module.Finite R (WeightedGraphLie R D w c) :=
  Module.Finite.of_basis (basis R D w c)

variable (R D w c) in
/-- Over any ring satisfying the strong rank condition and finite index types `V, C`, the rank of
`WeightedGraphLie R D w c` equals `Fintype.card V + Fintype.card C`. -/
@[simp] theorem finrank_weightedGraphLie [Ring R] [Fintype V] [Fintype C] [StrongRankCondition R] :
    Module.finrank R (WeightedGraphLie R D w c) = Fintype.card V + Fintype.card C := by
  rw [Module.finrank_eq_card_basis (basis R D w c), Fintype.card_sum]

end BasisAndFinrank

end WeightedGraphLie

/-- Canonical `R`-Lie algebra isomorphism between the unit-weight `WeightedGraphLie` and
`GraphLie R D c`. -/
def weightedGraphLieOneEquiv (R : Type*) {V C : Type*} [CommRing R]
    (D : Digraph V) (c : V → V → C) :
    WeightedGraphLie R D (fun _ _ ↦ (1 : R)) c ≃ₗ⁅R⁆ GraphLie R D c where
  toFun x := ⟨x.vertexPart, x.labelPart⟩
  invFun x := ⟨x.vertexPart, x.labelPart⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := rfl

section WeightedGraphLieOneEquivLemmas

variable {R V C : Type*} [CommRing R] {D : Digraph V} {c : V → V → C}

@[simp, grind =] theorem weightedGraphLieOneEquiv_vertexPart
    (x : WeightedGraphLie R D (fun _ _ ↦ (1 : R)) c) :
    (weightedGraphLieOneEquiv R D c x).vertexPart = x.vertexPart := by rfl

@[simp, grind =] theorem weightedGraphLieOneEquiv_labelPart
    (x : WeightedGraphLie R D (fun _ _ ↦ (1 : R)) c) :
    (weightedGraphLieOneEquiv R D c x).labelPart = x.labelPart := by rfl

@[simp, grind =] theorem weightedGraphLieOneEquiv_symm_vertexPart (x : GraphLie R D c) :
    ((weightedGraphLieOneEquiv R D c).symm x).vertexPart = x.vertexPart := by rfl

@[simp, grind =] theorem weightedGraphLieOneEquiv_symm_labelPart (x : GraphLie R D c) :
    ((weightedGraphLieOneEquiv R D c).symm x).labelPart = x.labelPart := by rfl

@[simp] theorem weightedGraphLieOneEquiv_genVertex (v : V) :
    weightedGraphLieOneEquiv R D c (WeightedGraphLie.genVertex R D (fun _ _ ↦ (1 : R)) c v) =
      GraphLie.genVertex R D c v := by rfl

@[simp] theorem weightedGraphLieOneEquiv_genLabel (k : C) :
    weightedGraphLieOneEquiv R D c (WeightedGraphLie.genLabel R D (fun _ _ ↦ (1 : R)) c k) =
      GraphLie.genLabel R D c k := by rfl

@[simp] theorem weightedGraphLieOneEquiv_symm_genVertex (v : V) :
    (weightedGraphLieOneEquiv R D c).symm (GraphLie.genVertex R D c v) =
      WeightedGraphLie.genVertex R D (fun _ _ ↦ (1 : R)) c v := by rfl

@[simp] theorem weightedGraphLieOneEquiv_symm_genLabel (k : C) :
    (weightedGraphLieOneEquiv R D c).symm (GraphLie.genLabel R D c k) =
      WeightedGraphLie.genLabel R D (fun _ _ ↦ (1 : R)) c k := by rfl

end WeightedGraphLieOneEquivLemmas

/-! ### 4. Concrete intended-domain non-vacuity witness -/

section Witness

/-- Concrete two-vertex directed edge `0 → 1` on `Fin 2`. -/
private def directedEdgeFin2 : Digraph (Fin 2) where Adj u v := u = 0 ∧ v = 1

/-- Over any nontrivial commutative ring `R` (including characteristic `2`), `GraphLie` on the
single directed edge `0 → 1` with a single label in `Unit` is non-abelian (`⁅e_0, e_1⁆ = z_() ≠ 0`)
while nilpotent of step `2` with `[V₋₁, V₋₁] = V₋₂`. -/
theorem exists_oriented_nonAbelian_graphLie (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (D : Digraph (Fin 2)) (c : Fin 2 → Fin 2 → Unit),
      D.IsOriented ∧ (∀ k : Unit, ∃ u v : Fin 2, D.Adj u v ∧ c u v = k) ∧
        ⁅GraphLie.genVertex R D c 0, GraphLie.genVertex R D c 1⁆ = GraphLie.genLabel R D c () ∧
        ⁅GraphLie.genVertex R D c 0, GraphLie.genVertex R D c 1⁆ ≠ 0 := by
  have hadj : directedEdgeFin2.Adj 0 1 := ⟨rfl, rfl⟩
  have hnrev : ¬ directedEdgeFin2.Adj 1 0 := fun ⟨h, _⟩ ↦ absurd h (by decide)
  refine ⟨directedEdgeFin2, fun _ _ ↦ (), ?_, ?_,
    GraphLie.bracket_genVertex_genVertex_of_adj hadj hnrev, ?_⟩
  · rintro u v ⟨rfl, rfl⟩ ⟨h, -⟩; exact absurd h (by decide)
  · intro ⟨⟩; exact ⟨0, 1, hadj, rfl⟩
  · rw [GraphLie.bracket_genVertex_genVertex_of_adj hadj hnrev]; exact GraphLie.genLabel_ne_zero ()

end Witness

end PaperLib.LieAlgebra
