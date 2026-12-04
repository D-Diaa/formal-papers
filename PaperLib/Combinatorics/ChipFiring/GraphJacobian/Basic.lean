/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import PaperLib.LinearAlgebra.Matrix.CofactorCriticalGroup
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Combinatorics.Graph.Serre.Multigraph

import PaperLib.Combinatorics.Graph.ArithmeticalStructure

/-!
# Divisors, Laplacians, Jacobian Groups, and Jacobian Polynomials on Serre Graphs

Divisor theory, loop-aware valency and adjacency matrices, graph Laplacians, the Jacobian
(critical) group, Kirchhoff's matrix--tree theorem, and the Jacobian polynomial on finite
`TauCeti.SerreGraph`s.

Because each geometric loop edge contributes two distinct mutually reverse darts `d ≠ Γ.rev d` with
`src = tgt = v`, loops contribute `2` to both the diagonal valency `Q_{vv}` and the diagonal
adjacency entry `A_{vv}`, canceling in the Laplacian `L = Q - A`.

## Main declarations

* `PaperLib.SerreGraph.divisorDeg`, `PaperLib.SerreGraph.degZeroDivisor`: integer divisor degree
  and degree-zero divisors on finite Serre graphs.
* `PaperLib.SerreGraph.valencyMatrixInt`, `PaperLib.SerreGraph.adjMatrixInt`,
  `PaperLib.SerreGraph.laplacianMatrix`, `PaperLib.SerreGraph.toGraphVertexEquiv`,
  `PaperLib.SerreGraph.laplacianMatrix_eq_weightedLaplacian_toGraph`: valency, adjacency, and
  Laplacian matrices and identification with `Γ.toGraph.weightedLaplacian (fun _ ↦ (1 : ℤ))`.
* `PaperLib.SerreGraph.laplacianMap`, `PaperLib.SerreGraph.divisorDeg_laplacianMap`,
  `PaperLib.SerreGraph.principalDivisors`, `PaperLib.SerreGraph.JacobianGroup`: chip-firing
  principal divisors and the Jacobian group `degZeroDivisor Γ ⧸ principalDivisors Γ`.
* `PaperLib.SerreGraph.jacobianGroupEquivIntCriticalGroup`,
  `PaperLib.SerreGraph.finite_jacobianGroup`,
  `PaperLib.SerreGraph.natCard_jacobianGroup_eq_spanningTreeCount`: isomorphism with
  `Matrix.intCriticalGroup (laplacianMatrix Γ)`, finiteness, and Kirchhoff's matrix--tree theorem.
* `PaperLib.SerreGraph.jacobianPoly`, `PaperLib.SerreGraph.eval_one_jacobianPoly`,
  `PaperLib.SerreGraph.isHomogeneous_jacobianPoly`: the Jacobian polynomial over `Γ.Edge`,
  unit-evaluation specialization, and homogeneity of genus degree.
* Concrete examples: `PaperLib.SerreGraph.rose_unit_valency_adj_laplacian`,
  `PaperLib.SerreGraph.natCard_rose_unit_jacobianGroup`,
  `PaperLib.SerreGraph.jacobianPoly_rose_unit`, `PaperLib.SerreGraph.thetaGraph`,
  `PaperLib.SerreGraph.thetaGraph_valency_adj_laplacian`,
  `PaperLib.SerreGraph.natCard_thetaGraph_jacobianGroup`,
  `PaperLib.SerreGraph.jacobianPoly_thetaGraph`.

## References

Standard theory of chip-firing, graph Jacobians, and Jacobian polynomials on Serre graphs
(Baker--Norine, Corry--Perkinson, and Serre's *Trees*, Ch. I, §2).
-/

public section

open scoped Graph Matrix

universe u v

namespace PaperLib.SerreGraph

open TauCeti (SerreGraph)
open TauCeti.SerreGraph

private lemma finite_edge (Γ : SerreGraph.{u, v}) [Finite Γ.E] : Finite Γ.Edge :=
  Finite.of_surjective Γ.edge Γ.edge_surjective

private lemma finite_edgeSet_toGraph (Γ : SerreGraph.{u, v}) [Finite Γ.E] :
    Finite E(Γ.toGraph) := by
  have _ := finite_edge Γ; rw [edgeSet_toGraph]; exact Set.finite_univ.to_subtype

private lemma finite_vertexSet_toGraph (Γ : SerreGraph.{u, v}) [Finite Γ.V] :
    Finite V(Γ.toGraph) := by
  rw [vertexSet_toGraph]; exact Set.finite_univ.to_subtype

/-! ### Divisors and Degree-Zero Divisors -/

section Divisors

variable (Γ : SerreGraph.{u, v}) [Finite Γ.V]

/-- The total degree of an integer divisor `d : Γ.V → ℤ` on a Serre graph with finitely many
vertices. -/
noncomputable def divisorDeg : (Γ.V → ℤ) →+ ℤ where
  toFun d := ∑ᶠ v : Γ.V, d v
  map_zero' := by simp
  map_add' d₁ d₂ := finsum_add_distrib (Set.toFinite _) (Set.toFinite _)

/-- Definitional unfolding of `PaperLib.SerreGraph.divisorDeg`. -/
theorem divisorDeg_def : (divisorDeg Γ : (Γ.V → ℤ) → ℤ) = fun d ↦ ∑ᶠ v : Γ.V, d v := (rfl)

/-- Evaluation formula for `PaperLib.SerreGraph.divisorDeg`. -/
@[grind =]
theorem divisorDeg_apply (d : Γ.V → ℤ) : divisorDeg Γ d = ∑ᶠ v : Γ.V, d v := (rfl)

/-- The degree of a single-vertex divisor `Pi.single v k` is `k`. -/
@[simp, grind =]
theorem divisorDeg_single [DecidableEq Γ.V] (v : Γ.V) (k : ℤ) :
    divisorDeg Γ (Pi.single v k) = k := by
  classical
  have _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  rw [divisorDeg_apply, finsum_eq_sum_of_fintype]; simp

/-- The subgroup of degree-zero integer divisors on a finite-vertex Serre graph. -/
noncomputable def degZeroDivisor : AddSubgroup (Γ.V → ℤ) := (divisorDeg Γ).ker

/-- Definitional unfolding of `PaperLib.SerreGraph.degZeroDivisor`. -/
theorem degZeroDivisor_def : degZeroDivisor Γ = (divisorDeg Γ).ker := (rfl)

/-- Membership characterization for `PaperLib.SerreGraph.degZeroDivisor`. -/
@[simp, grind =]
theorem mem_degZeroDivisor_iff (d : Γ.V → ℤ) :
    d ∈ degZeroDivisor Γ ↔ divisorDeg Γ d = 0 := Iff.rfl

/-- A degree-zero divisor has `divisorDeg` equal to zero. -/
theorem divisorDeg_eq_zero_of_mem_degZeroDivisor {d : Γ.V → ℤ} (hd : d ∈ degZeroDivisor Γ) :
    divisorDeg Γ d = 0 := hd

end Divisors

/-- On a `Fintype` vertex set, `divisorDeg` equals the finite sum over `Finset.univ`. -/
theorem divisorDeg_eq_sum (Γ : SerreGraph.{u, v}) [Fintype Γ.V] (d : Γ.V → ℤ) :
    divisorDeg Γ d = ∑ v : Γ.V, d v := by
  rw [divisorDeg_apply, finsum_eq_sum_of_fintype]

/-! ### Valency, Adjacency, and Laplacian Matrices -/

section Matrices

variable (Γ : SerreGraph.{u, v}) [Finite Γ.E]

/-- The diagonal valency matrix `Q` of a finite-dart Serre graph: `Q_{vv}` counts darts with
source `v` (so each loop contributes `2` to `Q_{vv}`), and off-diagonal entries are `0`. -/
noncomputable def valencyMatrixInt : Matrix Γ.V Γ.V ℤ := fun u v ↦ by
  classical
  let _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  exact if u = v then (Fintype.card {e : Γ.E // Γ.src e = u} : ℤ) else 0

/-- Diagonal entry of `PaperLib.SerreGraph.valencyMatrixInt`. -/
@[simp, grind =]
theorem valencyMatrixInt_apply_self (v : Γ.V) :
    valencyMatrixInt Γ v v = (Nat.card {e : Γ.E // Γ.src e = v} : ℤ) := by
  classical
  let _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  dsimp only [valencyMatrixInt]; simp only [↓reduceIte]
  exact congrArg Int.ofNat ((Fintype.card_congr (Equiv.refl _)).trans Nat.card_eq_fintype_card.symm)

/-- Off-diagonal entry of `PaperLib.SerreGraph.valencyMatrixInt`. -/
@[simp, grind =]
theorem valencyMatrixInt_apply_of_ne {u v : Γ.V} (h : u ≠ v) : valencyMatrixInt Γ u v = 0 := by
  classical
  dsimp only [valencyMatrixInt]; simp [h]

/-- Definitional unfolding of `PaperLib.SerreGraph.valencyMatrixInt`. -/
theorem valencyMatrixInt_def :
    valencyMatrixInt Γ = fun u v ↦
      @ite ℤ (u = v) (Classical.propDecidable _) (Nat.card {e : Γ.E // Γ.src e = u} : ℤ) 0 := by
  ext u v; by_cases huv : u = v <;> [ (subst huv; simp); simp [huv] ]

/-- `PaperLib.SerreGraph.valencyMatrixInt` is symmetric. -/
theorem isSymm_valencyMatrixInt : (valencyMatrixInt Γ).IsSymm := by
  ext u v; by_cases huv : u = v <;> [ (subst huv; rfl);
    rw [Matrix.transpose_apply, valencyMatrixInt_apply_of_ne Γ (Ne.symm huv),
      valencyMatrixInt_apply_of_ne Γ huv] ]

/-- Entries of `PaperLib.SerreGraph.valencyMatrixInt` are nonnegative. -/
theorem valencyMatrixInt_nonneg (u v : Γ.V) : 0 ≤ valencyMatrixInt Γ u v := by
  by_cases huv : u = v <;>
    [ (subst huv; rw [valencyMatrixInt_apply_self]; exact Nat.cast_nonneg _);
      rw [valencyMatrixInt_apply_of_ne Γ huv] ]

/-- The integer adjacency matrix `A` of a finite-dart Serre graph: `A_{uv}` counts darts from `u`
to `v`, so each loop at `v` contributes `2` to `A_{vv}`. -/
noncomputable def adjMatrixInt : Matrix Γ.V Γ.V ℤ := fun u v ↦ by
  classical
  let _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  exact (Fintype.card {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = v} : ℤ)

/-- Entry formula for `PaperLib.SerreGraph.adjMatrixInt`. -/
@[simp, grind =]
theorem adjMatrixInt_apply (u v : Γ.V) :
    adjMatrixInt Γ u v = (Nat.card {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = v} : ℤ) := by
  classical
  let _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  dsimp only [adjMatrixInt]
  exact congrArg Int.ofNat ((Fintype.card_congr (Equiv.refl _)).trans Nat.card_eq_fintype_card.symm)

/-- Definitional unfolding of `PaperLib.SerreGraph.adjMatrixInt`. -/
theorem adjMatrixInt_def :
    adjMatrixInt Γ = fun u v ↦ (Nat.card {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = v} : ℤ) := by
  ext u v; exact adjMatrixInt_apply Γ u v

/-- `PaperLib.SerreGraph.adjMatrixInt` is symmetric because dart reversal swaps source and
target. -/
theorem isSymm_adjMatrixInt : (adjMatrixInt Γ).IsSymm := by
  ext u v; rw [Matrix.transpose_apply, adjMatrixInt_apply, adjMatrixInt_apply]
  have eqv : {e : Γ.E // Γ.src e = v ∧ Γ.tgt e = u} ≃
      {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = v} :=
    { toFun e := ⟨Γ.rev e.1, by simp [e.2.2], by simp [e.2.1]⟩
      invFun e := ⟨Γ.rev e.1, by simp [e.2.2], by simp [e.2.1]⟩
      left_inv e := Subtype.ext (Γ.rev_rev e.1)
      right_inv e := Subtype.ext (Γ.rev_rev e.1) }
  rw [Nat.card_congr eqv]

/-- Entries of `PaperLib.SerreGraph.adjMatrixInt` are nonnegative. -/
theorem adjMatrixInt_nonneg (u v : Γ.V) : 0 ≤ adjMatrixInt Γ u v := by
  rw [adjMatrixInt_apply]; exact Nat.cast_nonneg _

/-- Summing row `u` of `adjMatrixInt` gives the valency `valencyMatrixInt Γ u u`. -/
theorem sum_adjMatrixInt_row [Fintype Γ.V] (u : Γ.V) :
    ∑ v : Γ.V, adjMatrixInt Γ u v = valencyMatrixInt Γ u u := by
  classical
  have _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  let eqv : {e : Γ.E // Γ.src e = u} ≃ Σ v : Γ.V, {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = v} :=
    { toFun e := ⟨Γ.tgt e.1, ⟨e.1, e.2, rfl⟩⟩, invFun p := ⟨p.2.1, p.2.2.1⟩,
      left_inv _ := rfl, right_inv p := by rcases p with ⟨v, ⟨e, hs, ht⟩⟩; subst ht; rfl }
  simp_rw [adjMatrixInt_apply, valencyMatrixInt_apply_self]
  have hcard : ∑ v : Γ.V, Nat.card {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = v} =
      Nat.card {e : Γ.E // Γ.src e = u} := by
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [Nat.card_eq_fintype_card]
  exact_mod_cast hcard

/-- Summing column `v` of `adjMatrixInt` gives the valency `valencyMatrixInt Γ v v`. -/
theorem sum_adjMatrixInt_col [Fintype Γ.V] (v : Γ.V) :
    ∑ u : Γ.V, adjMatrixInt Γ u v = valencyMatrixInt Γ v v := by
  have hsymm : ∀ u : Γ.V, adjMatrixInt Γ u v = adjMatrixInt Γ v u := fun u ↦
    (congrFun (congrFun (isSymm_adjMatrixInt Γ) u) v).symm
  simp_rw [hsymm]; exact sum_adjMatrixInt_row Γ v

/-- The combinatorial Laplacian matrix `L = Q - A` of a finite-dart Serre graph. -/
noncomputable def laplacianMatrix : Matrix Γ.V Γ.V ℤ := valencyMatrixInt Γ - adjMatrixInt Γ

/-- Definitional unfolding of `PaperLib.SerreGraph.laplacianMatrix`. -/
theorem laplacianMatrix_def : laplacianMatrix Γ = valencyMatrixInt Γ - adjMatrixInt Γ := (rfl)

/-- Entry formula for `PaperLib.SerreGraph.laplacianMatrix`. -/
theorem laplacianMatrix_apply (u v : Γ.V) :
    laplacianMatrix Γ u v = valencyMatrixInt Γ u v - adjMatrixInt Γ u v := (rfl)

/-- Diagonal entry of `laplacianMatrix` equals the non-loop dart count at `v` (loops cancel). -/
@[simp, grind =]
theorem laplacianMatrix_apply_self (v : Γ.V) :
    laplacianMatrix Γ v v = (Nat.card {e : Γ.E // Γ.src e = v ∧ Γ.tgt e ≠ v} : ℤ) := by
  classical
  have _ : Fintype Γ.E := Fintype.ofFinite Γ.E
  rw [laplacianMatrix_apply, valencyMatrixInt_apply_self, adjMatrixInt_apply]
  let eqv : {e : Γ.E // Γ.src e = v} ≃
      {e : Γ.E // Γ.src e = v ∧ Γ.tgt e = v} ⊕ {e : Γ.E // Γ.src e = v ∧ Γ.tgt e ≠ v} :=
    { toFun e := if ht : Γ.tgt e.1 = v then Sum.inl ⟨e.1, e.2, ht⟩ else Sum.inr ⟨e.1, e.2, ht⟩
      invFun s := Sum.elim (fun e ↦ ⟨e.1, e.2.1⟩) (fun e ↦ ⟨e.1, e.2.1⟩) s
      left_inv e := by by_cases ht : Γ.tgt e.1 = v <;> simp [ht]
      right_inv s := by rcases s with e | e <;> simp [e.2.2] }
  have hsum : Nat.card {e : Γ.E // Γ.src e = v} =
      Nat.card {e : Γ.E // Γ.src e = v ∧ Γ.tgt e = v} +
        Nat.card {e : Γ.E // Γ.src e = v ∧ Γ.tgt e ≠ v} := by
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sum]
    simp_rw [Nat.card_eq_fintype_card]
  omega

/-- Off-diagonal entry of `PaperLib.SerreGraph.laplacianMatrix`. -/
@[simp, grind =]
theorem laplacianMatrix_apply_of_ne {u v : Γ.V} (h : u ≠ v) :
    laplacianMatrix Γ u v = -(Nat.card {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = v} : ℤ) := by
  rw [laplacianMatrix_apply, valencyMatrixInt_apply_of_ne Γ h, adjMatrixInt_apply, zero_sub]

/-- `PaperLib.SerreGraph.laplacianMatrix` is symmetric. -/
theorem isSymm_laplacianMatrix : (laplacianMatrix Γ).IsSymm :=
  (isSymm_valencyMatrixInt Γ).sub (isSymm_adjMatrixInt Γ)

/-- Every row of `laplacianMatrix` sums to zero: `L *ᵥ 1 = 0`. -/
theorem laplacianMatrix_mulVec_one [Fintype Γ.V] :
    laplacianMatrix Γ *ᵥ (fun _ ↦ 1) = 0 := by
  ext u
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply, laplacianMatrix_apply,
    Finset.sum_sub_distrib, sum_adjMatrixInt_row Γ u]
  rw [Finset.sum_eq_single u (fun v _ hv ↦ valencyMatrixInt_apply_of_ne Γ hv.symm) (by simp),
    sub_self]

/-- Every column of `laplacianMatrix` sums to zero. -/
theorem sum_laplacianMatrix_col [Fintype Γ.V] (v : Γ.V) :
    ∑ u : Γ.V, laplacianMatrix Γ u v = 0 := by
  have hsymm : ∀ u : Γ.V, laplacianMatrix Γ u v = laplacianMatrix Γ v u := fun u ↦
    (congrFun (congrFun (isSymm_laplacianMatrix Γ) u) v).symm
  simp_rw [hsymm]
  have hrow := congrFun (laplacianMatrix_mulVec_one Γ) v
  change (∑ u : Γ.V, laplacianMatrix Γ v u * 1) = 0 at hrow
  simpa only [mul_one] using hrow

end Matrices

section ToGraphBridge

variable (Γ : SerreGraph.{u, v})

/-- Canonical equivalence between the vertex type `Γ.V` and `V(Γ.toGraph)` induced by
`Γ.vertexSet_toGraph : V(Γ.toGraph) = Set.univ`. -/
def toGraphVertexEquiv : Γ.V ≃ V(Γ.toGraph) where
  toFun v := ⟨v, by simp⟩
  invFun v := v.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `PaperLib.SerreGraph.toGraphVertexEquiv`. -/
@[simp, grind =]
theorem toGraphVertexEquiv_apply (v : Γ.V) : (toGraphVertexEquiv Γ v).1 = v := (rfl)

/-- Evaluation of `(PaperLib.SerreGraph.toGraphVertexEquiv Γ).symm`. -/
@[simp, grind =]
theorem toGraphVertexEquiv_symm_apply (v : V(Γ.toGraph)) :
    (toGraphVertexEquiv Γ).symm v = v.1 := (rfl)

/-- `toGraphVertexEquiv` factors through `Equiv.Set.univ Γ.V` and `Γ.vertexSet_toGraph`. -/
theorem toGraphVertexEquiv_eq :
    toGraphVertexEquiv Γ =
      (Equiv.Set.univ Γ.V).symm.trans (Set.equivOfEq Γ.vertexSet_toGraph.symm) := by
  ext v; rfl

private lemma finsum_edge_ite_one_eq_natCard [Finite Γ.E] (P : Γ.Edge → Prop) :
    (∑ᶠ q ∈ E(Γ.toGraph), @ite ℤ (P q) (Classical.propDecidable _) 1 0) =
      (Nat.card {q : Γ.Edge // P q} : ℤ) := by
  classical
  have _ := finite_edge Γ
  have _ : Fintype Γ.Edge := Fintype.ofFinite Γ.Edge
  have hEfin : E(Γ.toGraph).Finite := Set.toFinite E(Γ.toGraph)
  rw [finsum_mem_eq_finite_toFinset_sum _ hEfin,
    show hEfin.toFinset = Finset.univ from by ext q; simp,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- `laplacianMatrix Γ` coincides with the unit-weight multigraph Laplacian
`Γ.toGraph.weightedLaplacian (fun _ ↦ (1 : ℤ))` transported along `toGraphVertexEquiv`. -/
theorem laplacianMatrix_eq_weightedLaplacian_toGraph [Finite Γ.E] :
    laplacianMatrix Γ =
      (Γ.toGraph.weightedLaplacian (fun _ ↦ (1 : ℤ))).submatrix
        (toGraphVertexEquiv Γ) (toGraphVertexEquiv Γ) := by
  ext u v; rw [Matrix.submatrix_apply]
  by_cases huv : u = v
  · subst huv
    rw [laplacianMatrix_apply_self, Graph.weightedLaplacian_apply_self, toGraphVertexEquiv_apply,
      finsum_edge_ite_one_eq_natCard]
    have hbij : Function.Bijective (fun e : {e : Γ.E // Γ.src e = u ∧ Γ.tgt e ≠ u} ↦
        (⟨Γ.edge e.1, ⟨Γ.tgt e.1, e.2.2, by rw [Γ.toGraph_isLink, Γ.edgeEnds_edge, e.2.1]⟩⟩ :
          {q : Γ.Edge // Γ.toGraph.IsNonloopAt q u})) := by
      refine ⟨fun e₁ e₂ h ↦ Subtype.ext ?_, fun ⟨q, w, hwu, hlink⟩ ↦ ?_⟩
      · rcases (Γ.edge_eq_iff e₁.1 e₂.1).mp (congrArg Subtype.val h) with heq | hrev
        · exact heq
        · exfalso; exact e₂.2.2 (by rw [← Γ.src_rev e₂.1, ← hrev, e₁.2.1])
      · obtain ⟨f, hf⟩ := Γ.exists_hom_of_toGraph_isLink hlink
        exact ⟨⟨f.1, f.2.1, by rw [f.2.2]; exact hwu⟩, Subtype.ext hf⟩
    rw [Nat.card_congr (Equiv.ofBijective _ hbij)]
  · have huv' : toGraphVertexEquiv Γ u ≠ toGraphVertexEquiv Γ v :=
      fun h ↦ huv ((toGraphVertexEquiv Γ).injective h)
    rw [laplacianMatrix_apply_of_ne Γ huv, Graph.weightedLaplacian_apply_of_ne _ _ huv',
      toGraphVertexEquiv_apply, toGraphVertexEquiv_apply, finsum_edge_ite_one_eq_natCard]
    have hbij : Function.Bijective (fun e : {e : Γ.E // Γ.src e = u ∧ Γ.tgt e = v} ↦
        (⟨Γ.edge e.1, by rw [Γ.toGraph_isLink, Γ.edgeEnds_edge, e.2.1, e.2.2]⟩ :
          {q : Γ.Edge // Γ.toGraph.IsLink q u v})) := by
      refine ⟨fun e₁ e₂ h ↦ Subtype.ext ?_, fun ⟨q, hq⟩ ↦ ?_⟩
      · rcases (Γ.edge_eq_iff e₁.1 e₂.1).mp (congrArg Subtype.val h) with heq | hrev
        · exact heq
        · exfalso; exact huv (e₁.2.1.symm.trans (by rw [hrev, Γ.src_rev, e₂.2.2]))
      · obtain ⟨f, hf⟩ := Γ.exists_hom_of_toGraph_isLink hq
        exact ⟨⟨f.1, f.2.1, f.2.2⟩, Subtype.ext hf⟩
    rw [Nat.card_congr (Equiv.ofBijective _ hbij)]

/-- Equivalent formulation expressing `Γ.toGraph.weightedLaplacian (fun _ ↦ (1 : ℤ))` as a
submatrix of `laplacianMatrix Γ`. -/
theorem weightedLaplacian_toGraph_eq_submatrix_laplacianMatrix [Finite Γ.E] :
    Γ.toGraph.weightedLaplacian (fun _ ↦ (1 : ℤ)) =
      (laplacianMatrix Γ).submatrix (toGraphVertexEquiv Γ).symm (toGraphVertexEquiv Γ).symm := by
  rw [laplacianMatrix_eq_weightedLaplacian_toGraph Γ, Matrix.submatrix_submatrix]
  ext u v; simp

end ToGraphBridge

/-! ### Principal Divisors and the Jacobian Group -/

/-- The integer Laplacian linear map `(Γ.V → ℤ) →+ (Γ.V → ℤ)` induced by `laplacianMatrix Γ`. -/
noncomputable def laplacianMap (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E] :
    (Γ.V → ℤ) →+ (Γ.V → ℤ) := by
  classical
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  exact (laplacianMatrix Γ).mulVecLin.toAddMonoidHom

/-- On a `Fintype` vertex set, `laplacianMap` coincides with matrix--vector multiplication by
`laplacianMatrix Γ`. -/
theorem laplacianMap_eq_mulVec (Γ : SerreGraph.{u, v}) [Fintype Γ.V] [Finite Γ.E]
    (x : Γ.V → ℤ) : laplacianMap Γ x = laplacianMatrix Γ *ᵥ x := by
  classical
  have hF : Fintype.ofFinite Γ.V = ‹Fintype Γ.V› := Subsingleton.elim _ _
  dsimp only [laplacianMap]; rw [hF]; rfl

section JacobianGroup

variable (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E]

/-- Definitional unfolding of `PaperLib.SerreGraph.laplacianMap`. -/
theorem laplacianMap_def :
    (laplacianMap Γ : (Γ.V → ℤ) → (Γ.V → ℤ)) =
      fun x u ↦ ∑ᶠ v : Γ.V, laplacianMatrix Γ u v * x v := by
  classical
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  funext x u; rw [laplacianMap_eq_mulVec]
  simp [Matrix.mulVec, dotProduct, finsum_eq_sum_of_fintype]

/-- Entrywise evaluation formula for `PaperLib.SerreGraph.laplacianMap`. -/
@[grind =]
theorem laplacianMap_apply (x : Γ.V → ℤ) (u : Γ.V) :
    laplacianMap Γ x u = ∑ᶠ v : Γ.V, laplacianMatrix Γ u v * x v :=
  congrFun (congrFun (laplacianMap_def Γ) x) u

/-- Every divisor in the image of `laplacianMap Γ` has degree zero. -/
@[simp, grind =]
theorem divisorDeg_laplacianMap (x : Γ.V → ℤ) : divisorDeg Γ (laplacianMap Γ x) = 0 := by
  classical
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  rw [divisorDeg_eq_sum]
  have hmul : ∀ u : Γ.V, laplacianMap Γ x u = ∑ v : Γ.V, laplacianMatrix Γ u v * x v := fun u ↦ by
    rw [laplacianMap_eq_mulVec Γ x]; rfl
  simp_rw [hmul]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [← Finset.sum_mul, sum_laplacianMatrix_col Γ v, zero_mul]

/-- The subgroup of principal divisors `Im(L) ≤ degZeroDivisor Γ`. -/
noncomputable def principalDivisors : AddSubgroup (degZeroDivisor Γ) :=
  ((laplacianMap Γ).codRestrict (degZeroDivisor Γ) fun x ↦ by
    rw [degZeroDivisor_def]; exact AddMonoidHom.mem_ker.mpr (divisorDeg_laplacianMap Γ x)).range

/-- Definitional unfolding of `PaperLib.SerreGraph.principalDivisors`. -/
theorem principalDivisors_def :
    principalDivisors Γ =
      ((laplacianMap Γ).codRestrict (degZeroDivisor Γ) fun x ↦ by
        rw [degZeroDivisor_def]
        exact AddMonoidHom.mem_ker.mpr (divisorDeg_laplacianMap Γ x)).range := (rfl)

/-- Membership characterization for `PaperLib.SerreGraph.principalDivisors`. -/
@[grind =]
theorem mem_principalDivisors_iff (d : degZeroDivisor Γ) :
    d ∈ principalDivisors Γ ↔ ∃ x : Γ.V → ℤ, laplacianMap Γ x = d.1 := by
  rw [principalDivisors_def, AddMonoidHom.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩

/-- The Jacobian (or critical / sandpile) group `degZeroDivisor Γ ⧸ principalDivisors Γ` of a
finite Serre graph. -/
abbrev JacobianGroup : Type u := degZeroDivisor Γ ⧸ principalDivisors Γ

end JacobianGroup

/-! ### Critical Group Isomorphism and Kirchhoff's Matrix--Tree Theorem -/

section MatrixTree

private lemma mul_spanningTreeCount_mem_range_laplacianMatrix (Γ : SerreGraph.{u, v})
    [Fintype Γ.V] [Finite Γ.E] (hConn : Γ.Connected) {d : Γ.V → ℤ}
    (hd : divisorDeg Γ d = 0) :
    (Γ.toGraph.spanningTreeCount : ℤ) • d ∈ LinearMap.range (laplacianMatrix Γ).mulVecLin := by
  classical
  have _ := finite_edgeSet_toGraph Γ
  have _ : Fintype V(Γ.toGraph) := Fintype.ofEquiv Γ.V (toGraphVertexEquiv Γ)
  obtain ⟨v₀⟩ := (Γ.connected_iff.mp hConn).1
  let v₀' : V(Γ.toGraph) := toGraphVertexEquiv Γ v₀
  let L := laplacianMatrix Γ
  let L₀ : Matrix {v : Γ.V // v ≠ v₀} {v : Γ.V // v ≠ v₀} ℤ := L.submatrix Subtype.val Subtype.val
  let eSub : {v : Γ.V // v ≠ v₀} ≃ {w : V(Γ.toGraph) // w ≠ v₀'} :=
    { toFun v := ⟨toGraphVertexEquiv Γ v.1, fun h ↦ v.2 ((toGraphVertexEquiv Γ).injective h)⟩
      invFun w := ⟨(toGraphVertexEquiv Γ).symm w.1,
        fun h ↦ w.2 ((toGraphVertexEquiv Γ).symm.injective (by simp [v₀', h]))⟩
      left_inv v := Subtype.ext ((toGraphVertexEquiv Γ).symm_apply_apply v.1)
      right_inv w := Subtype.ext ((toGraphVertexEquiv Γ).apply_symm_apply w.1) }
  have hdet : L₀.det = (Γ.toGraph.spanningTreeCount : ℤ) := by
    have hL₀ : L₀ = (Γ.toGraph.reducedLaplacian (fun _ ↦ (1 : ℤ)) v₀').submatrix eSub eSub := by
      ext i j; simp [L₀, L, eSub, laplacianMatrix_eq_weightedLaplacian_toGraph Γ]
    rw [hL₀, Matrix.det_submatrix_equiv_self eSub, Γ.toGraph.det_reducedLaplacian_one v₀']
  let d₀ : {v : Γ.V // v ≠ v₀} → ℤ := fun v ↦ d v.1
  let x₀ : {v : Γ.V // v ≠ v₀} → ℤ := L₀.adjugate *ᵥ d₀
  let x : Γ.V → ℤ := fun v ↦ if hv : v = v₀ then 0 else x₀ ⟨v, hv⟩
  refine ⟨x, funext fun v ↦ ?_⟩; rw [Matrix.mulVecLin_apply]
  have hmul_ne : ∀ {u : Γ.V} (_hu : u ≠ v₀),
      (L *ᵥ x) u = (Γ.toGraph.spanningTreeCount : ℤ) * d u := fun {u} hu ↦ by
    have hx₀ : (L *ᵥ x) u = (L₀ *ᵥ x₀) ⟨u, hu⟩ := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀), show x v₀ = 0 by simp [x],
        mul_zero, zero_add, Finset.sum_subtype (Finset.univ.erase v₀) (p := fun w ↦ w ≠ v₀)
        (fun w ↦ by simp) (fun w ↦ L u w * x w)]
      exact Finset.sum_congr rfl fun w _ ↦ by simp [x, w.2, L₀]
    rw [hx₀]
    have hadj := congrFun (by
      dsimp only [x₀]
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec] :
      L₀ *ᵥ x₀ = L₀.det • d₀) ⟨u, hu⟩
    simpa [hdet, d₀] using hadj
  by_cases hv : v = v₀
  · subst hv
    have hsumL : ∑ u : Γ.V, (L *ᵥ x) u = 0 := by
      rw [← laplacianMap_eq_mulVec Γ x]
      have hdeg := divisorDeg_laplacianMap Γ x; rwa [divisorDeg_eq_sum Γ] at hdeg
    have hsumd : ∑ u : Γ.V, d u = 0 := by rwa [← divisorDeg_eq_sum Γ d]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hsumL hsumd
    have herase : ∑ u ∈ Finset.univ.erase v, (L *ᵥ x) u =
        (Γ.toGraph.spanningTreeCount : ℤ) * ∑ u ∈ Finset.univ.erase v, d u := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u hu ↦ hmul_ne (Finset.mem_erase.mp hu).1
    have hLx : (L *ᵥ x) v = (Γ.toGraph.spanningTreeCount : ℤ) * d v := by
      linear_combination hsumL - (Γ.toGraph.spanningTreeCount : ℤ) * hsumd - herase
    simpa [Pi.smul_apply, smul_eq_mul] using hLx
  · simpa [Pi.smul_apply, smul_eq_mul] using hmul_ne hv

/-- On a connected finite Serre graph, a class `[d]` in `Matrix.intCokernel (laplacianMatrix Γ)`
is torsion (lies in `intCriticalGroup`) if and only if `d` has degree zero. -/
theorem mem_intCriticalGroup_laplacianMatrix_iff (Γ : SerreGraph.{u, v})
    [Fintype Γ.V] [Finite Γ.E] (hConn : Γ.Connected) (d : Γ.V → ℤ) :
    Submodule.Quotient.mk (p := LinearMap.range (laplacianMatrix Γ).mulVecLin) d ∈
      Matrix.intCriticalGroup (laplacianMatrix Γ) ↔ d ∈ degZeroDivisor Γ := by
  have _ := finite_edgeSet_toGraph Γ
  rw [Matrix.mem_intCriticalGroup_iff]
  refine ⟨fun ⟨c, hc, hcd⟩ ↦ ?_, fun hd ↦ ?_⟩
  · change Submodule.Quotient.mk (c • d) = 0 at hcd
    rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hcd
    obtain ⟨x, hx⟩ := hcd
    have hdeg := congrArg (divisorDeg Γ) hx
    rw [Matrix.mulVecLin_apply, ← laplacianMap_eq_mulVec Γ x, divisorDeg_laplacianMap Γ x,
      map_zsmul, smul_eq_mul] at hdeg
    exact (mul_eq_zero.mp hdeg.symm).resolve_left hc
  · have hpos := (Γ.connected_toGraph_iff.mpr hConn).spanningTreeCount_pos
    refine ⟨(Γ.toGraph.spanningTreeCount : ℤ), Int.natCast_ne_zero.mpr hpos.ne', ?_⟩
    change Submodule.Quotient.mk ((Γ.toGraph.spanningTreeCount : ℤ) • d) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact mul_spanningTreeCount_mem_range_laplacianMatrix Γ hConn
      (divisorDeg_eq_zero_of_mem_degZeroDivisor Γ hd)

/-- Canonical group isomorphism between the Jacobian group `JacobianGroup Γ` and the matrix
critical group `Matrix.intCriticalGroup (laplacianMatrix Γ)` for a connected finite Serre
graph. -/
noncomputable def jacobianGroupEquivIntCriticalGroup (Γ : SerreGraph.{u, v})
    [Fintype Γ.V] [Finite Γ.E] (hConn : Γ.Connected) :
    JacobianGroup Γ ≃+ Matrix.intCriticalGroup (laplacianMatrix Γ) := by
  let φ : degZeroDivisor Γ →+ Matrix.intCriticalGroup (laplacianMatrix Γ) :=
    { toFun d := ⟨Submodule.Quotient.mk d.1,
        (mem_intCriticalGroup_laplacianMatrix_iff Γ hConn d.1).mpr d.2⟩
      map_zero' := Subtype.ext (Submodule.Quotient.mk_zero _)
      map_add' d₁ d₂ := Subtype.ext (Submodule.Quotient.mk_add _) }
  have hsurj : Function.Surjective φ := fun ⟨q, hq⟩ ↦ by
    obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨⟨d, (mem_intCriticalGroup_laplacianMatrix_iff Γ hConn d).mp hq⟩, rfl⟩
  have hker : φ.ker = principalDivisors Γ := by
    ext d; rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
    change Submodule.Quotient.mk (p := LinearMap.range (laplacianMatrix Γ).mulVecLin) d.1 = 0 ↔
      d ∈ principalDivisors Γ
    rw [mem_principalDivisors_iff, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    simp_rw [Matrix.mulVecLin_apply, ← laplacianMap_eq_mulVec Γ]
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

/-- Evaluation of `jacobianGroupEquivIntCriticalGroup` on a coset `QuotientAddGroup.mk d`. -/
@[simp, grind =]
theorem jacobianGroupEquivIntCriticalGroup_mk (Γ : SerreGraph.{u, v})
    [Fintype Γ.V] [Finite Γ.E] (hConn : Γ.Connected) (d : degZeroDivisor Γ) :
    ((jacobianGroupEquivIntCriticalGroup Γ hConn (QuotientAddGroup.mk d) :
        Matrix.intCriticalGroup (laplacianMatrix Γ)) :
        Matrix.intCokernel (laplacianMatrix Γ)) = Submodule.Quotient.mk d.1 := by
  rfl

/-- Applying `(jacobianGroupEquivIntCriticalGroup Γ hConn).symm` to the class of `d` returns
`QuotientAddGroup.mk ⟨d, hd⟩`. -/
@[grind =]
theorem jacobianGroupEquivIntCriticalGroup_symm_mk (Γ : SerreGraph.{u, v})
    [Fintype Γ.V] [Finite Γ.E] (hConn : Γ.Connected) (d : Γ.V → ℤ)
    (hd : d ∈ degZeroDivisor Γ) :
    (jacobianGroupEquivIntCriticalGroup Γ hConn).symm
        ⟨Submodule.Quotient.mk d, (mem_intCriticalGroup_laplacianMatrix_iff Γ hConn d).mpr hd⟩ =
      QuotientAddGroup.mk ⟨d, hd⟩ := by
  apply (jacobianGroupEquivIntCriticalGroup Γ hConn).injective; ext; simp

/-- The Jacobian group of a connected finite Serre graph is finite. -/
theorem finite_jacobianGroup (Γ : SerreGraph.{u, v}) [Finite Γ.V] [Finite Γ.E]
    (hConn : Γ.Connected) : Finite (JacobianGroup Γ) := by
  classical
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  have _ := Matrix.finite_intCriticalGroup (laplacianMatrix Γ)
  exact Finite.of_equiv _ (jacobianGroupEquivIntCriticalGroup Γ hConn).symm.toEquiv

/-- **Kirchhoff's Matrix--Tree Theorem:** for any connected finite Serre graph `Γ`, the order of
`JacobianGroup Γ` equals the spanning-tree count `Γ.toGraph.spanningTreeCount`. -/
theorem natCard_jacobianGroup_eq_spanningTreeCount (Γ : SerreGraph.{u, v})
    [Finite Γ.V] [Finite Γ.E] (hConn : Γ.Connected) :
    Nat.card (JacobianGroup Γ) = Γ.toGraph.spanningTreeCount := by
  classical
  have _ := finite_edgeSet_toGraph Γ
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  let _ : Fintype V(Γ.toGraph) := Fintype.ofEquiv Γ.V (toGraphVertexEquiv Γ)
  have h1 : Nat.card (JacobianGroup Γ) =
      Nat.card (Matrix.intCriticalGroup (laplacianMatrix Γ)) :=
    Nat.card_congr (jacobianGroupEquivIntCriticalGroup Γ hConn).toEquiv
  have h2 : Nat.card (Matrix.intCriticalGroup (laplacianMatrix Γ)) =
      Nat.card (Matrix.intCriticalGroup (Γ.toGraph.weightedLaplacian (fun _ ↦ (1 : ℤ)))) := by
    rw [laplacianMatrix_eq_weightedLaplacian_toGraph Γ]
    exact Nat.card_congr (Matrix.intCriticalGroupEquivSubmatrix (toGraphVertexEquiv Γ)
      (Γ.toGraph.weightedLaplacian (fun _ ↦ (1 : ℤ)))).toEquiv
  rw [h1, h2]
  exact Γ.toGraph.natCard_intCriticalGroup_weightedLaplacian_one_eq_spanningTreeCount
    (Γ.connected_toGraph_iff.mpr hConn)

end MatrixTree

/-! ### The Jacobian Polynomial -/

section JacobianPoly

variable (Γ : SerreGraph.{u, v}) [Finite Γ.E]

/-- The Jacobian polynomial `J_Γ ∈ ℤ[X_e : e ∈ Γ.Edge]` of a finite-dart Serre graph:
`∑_{T ∈ 𝓣(Γ)} ∏_{e ∉ T} X_e`. -/
noncomputable def jacobianPoly : MvPolynomial Γ.Edge ℤ := by
  classical
  have _ := finite_edge Γ
  have _ := finite_edgeSet_toGraph Γ
  exact ∑ T ∈ (Γ.toGraph.finite_spanningTreeSets).toFinset,
    ∏ e ∈ (Set.toFinite (Set.univ : Set Γ.Edge)).toFinset.filter (fun e ↦ e ∉ T),
      MvPolynomial.X e

/-- Definitional unfolding of `PaperLib.SerreGraph.jacobianPoly` as a `finsum` / `finprod`. -/
theorem jacobianPoly_def :
    jacobianPoly Γ =
      ∑ᶠ T ∈ Γ.toGraph.spanningTreeSets,
        ∏ᶠ e ∈ Set.univ \ T, (MvPolynomial.X e : MvPolynomial Γ.Edge ℤ) := by
  classical
  have _ := finite_edge Γ; have _ := finite_edgeSet_toGraph Γ
  dsimp only [jacobianPoly]
  rw [finsum_mem_eq_finite_toFinset_sum _ Γ.toGraph.finite_spanningTreeSets]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite (Set.univ \ T))]
  congr 1; ext e; simp

/-- Evaluating `jacobianPoly Γ` at edge lengths `w : Γ.Edge → ℤ` gives the weighted
complementary spanning-tree sum. -/
theorem eval_jacobianPoly (w : Γ.Edge → ℤ) :
    MvPolynomial.eval w (jacobianPoly Γ) =
      ∑ᶠ T ∈ Γ.toGraph.spanningTreeSets, ∏ᶠ e ∈ Set.univ \ T, w e := by
  classical
  have _ := finite_edge Γ; have _ := finite_edgeSet_toGraph Γ
  rw [jacobianPoly_def, finsum_mem_eq_finite_toFinset_sum _ Γ.toGraph.finite_spanningTreeSets,
    finsum_mem_eq_finite_toFinset_sum _ Γ.toGraph.finite_spanningTreeSets, map_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite (Set.univ \ T)),
    finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite (Set.univ \ T)), map_prod]
  exact Finset.prod_congr rfl fun e _ ↦ MvPolynomial.eval_X e

/-- Evaluating `jacobianPoly Γ` at all `1`s recovers `Γ.toGraph.spanningTreeCount`. -/
@[simp, grind =]
theorem eval_one_jacobianPoly :
    MvPolynomial.eval 1 (jacobianPoly Γ) = (Γ.toGraph.spanningTreeCount : ℤ) := by
  classical
  have _ := finite_edgeSet_toGraph Γ
  rw [eval_jacobianPoly, finsum_mem_eq_finite_toFinset_sum _ Γ.toGraph.finite_spanningTreeSets]
  simp only [Pi.one_apply, finprod_mem_one, Finset.sum_const, nsmul_eq_mul, mul_one,
    Graph.spanningTreeCount_def, Set.ncard_eq_toFinset_card _ Γ.toGraph.finite_spanningTreeSets]

/-- A disconnected finite-dart Serre graph has `jacobianPoly Γ = 0`. -/
theorem jacobianPoly_eq_zero_of_not_connected (h : ¬ Γ.Connected) : jacobianPoly Γ = 0 := by
  have hst : Γ.toGraph.spanningTreeSets = ∅ :=
    Graph.spanningTreeSets_eq_empty_of_not_connected (fun hc ↦ h (Γ.connected_toGraph_iff.mp hc))
  rw [jacobianPoly_def, hst, finsum_mem_empty]

/-- The Jacobian polynomial `jacobianPoly Γ` is homogeneous of genus degree
`Nat.card Γ.Edge + 1 - Nat.card Γ.V`. -/
theorem isHomogeneous_jacobianPoly [Finite Γ.V] :
    (jacobianPoly Γ).IsHomogeneous (Nat.card Γ.Edge + 1 - Nat.card Γ.V) := by
  classical
  have _ := finite_edge Γ; have _ := finite_edgeSet_toGraph Γ
  have _ := finite_vertexSet_toGraph Γ
  rw [jacobianPoly_def, finsum_mem_eq_finite_toFinset_sum _ Γ.toGraph.finite_spanningTreeSets]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun T hT ↦ ?_
  have hspec := (Γ.toGraph.mem_spanningTreeSets_iff_connected_and_ncard).mp
    (Γ.toGraph.finite_spanningTreeSets.mem_toFinset.mp hT)
  have hTcard : T.ncard + 1 = Nat.card Γ.V := by
    simpa [Γ.vertexSet_toGraph, Set.ncard_univ] using hspec.2.2
  have hTle : T.ncard ≤ Nat.card Γ.Edge := by
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ T) (Set.toFinite Set.univ)
  have _hVpos : 1 ≤ Nat.card Γ.V := by omega
  let S : Finset Γ.Edge := (Set.toFinite (Set.univ \ T)).toFinset
  have hScard : S.card = Nat.card Γ.Edge + 1 - Nat.card Γ.V := by
    have hSncard : S.card = (Set.univ \ T).ncard := by rw [← Set.ncard_coe_finset]; simp [S]
    rw [hSncard, Set.ncard_sdiff (Set.subset_univ T), Set.ncard_univ]; omega
  rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite (Set.univ \ T))]
  have hprod := MvPolynomial.IsHomogeneous.prod S
    (fun e ↦ (MvPolynomial.X e : MvPolynomial Γ.Edge ℤ))
    (fun _ ↦ 1) (fun e _ ↦ MvPolynomial.isHomogeneous_X ℤ e)
  rw [Finset.sum_const, smul_eq_mul, mul_one, hScard] at hprod; exact hprod

/-- For a connected finite-dart Serre graph, `jacobianPoly Γ` is nonzero. -/
theorem jacobianPoly_ne_zero_of_connected (hConn : Γ.Connected) : jacobianPoly Γ ≠ 0 := by
  have _ := finite_edgeSet_toGraph Γ
  intro h0; have hev := eval_one_jacobianPoly Γ; rw [h0, map_zero] at hev
  have hpos := (Γ.connected_toGraph_iff.mpr hConn).spanningTreeCount_pos; omega

/-- For a connected finite Serre graph, `(jacobianPoly Γ).totalDegree` equals the graph genus
`Nat.card Γ.Edge + 1 - Nat.card Γ.V`. -/
theorem totalDegree_jacobianPoly [Finite Γ.V] (hConn : Γ.Connected) :
    (jacobianPoly Γ).totalDegree = Nat.card Γ.Edge + 1 - Nat.card Γ.V :=
  (isHomogeneous_jacobianPoly Γ).totalDegree (jacobianPoly_ne_zero_of_connected Γ hConn)

end JacobianPoly

/-! ### Concrete Examples -/

section Examples

/-- A rose on a finite petal type has finitely many darts. -/
local instance instFiniteRoseDartBasic (α : Type*) [Finite α] : Finite (rose α).E :=
  inferInstanceAs (Finite (α × Bool))

/-- On the 1-vertex 1-loop bouquet `rose Unit`, the single loop contributes `2` to both
`valencyMatrixInt` and `adjMatrixInt`, so `laplacianMatrix` is zero. -/
theorem rose_unit_valency_adj_laplacian :
    valencyMatrixInt (rose Unit) PUnit.unit PUnit.unit = 2 ∧
      adjMatrixInt (rose Unit) PUnit.unit PUnit.unit = 2 ∧
      laplacianMatrix (rose Unit) PUnit.unit PUnit.unit = 0 := by
  have hval : valencyMatrixInt (rose Unit) PUnit.unit PUnit.unit = 2 := by
    rw [valencyMatrixInt_apply_self (rose Unit) (PUnit.unit : (rose Unit).V)]
    let eqv : {e : (rose Unit).E // (rose Unit).src e = PUnit.unit} ≃ Bool :=
      { toFun e := e.1.2, invFun b := ⟨((), b), rfl⟩,
        left_inv e := Subtype.ext (by rcases e with ⟨⟨⟨⟩, b⟩, _⟩; rfl), right_inv _ := rfl }
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_bool]; rfl
  have hadj : adjMatrixInt (rose Unit) PUnit.unit PUnit.unit = 2 := by
    rw [adjMatrixInt_apply (rose Unit) (PUnit.unit : (rose Unit).V) (PUnit.unit : (rose Unit).V)]
    let eqv : {e : (rose Unit).E //
        (rose Unit).src e = PUnit.unit ∧ (rose Unit).tgt e = PUnit.unit} ≃ Bool :=
      { toFun e := e.1.2, invFun b := ⟨((), b), rfl, rfl⟩,
        left_inv e := Subtype.ext (by rcases e with ⟨⟨⟨⟩, b⟩, _⟩; rfl), right_inv _ := rfl }
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_bool]; rfl
  exact ⟨hval, hadj, by
    rw [laplacianMatrix_apply (rose Unit) (PUnit.unit : (rose Unit).V) (PUnit.unit : (rose Unit).V),
      hval, hadj, sub_self]⟩

private theorem rose_unit_jacobian_witness :
    (rose Unit).Connected ∧ Nat.card (JacobianGroup (rose Unit)) = 1 ∧
      (rose Unit).toGraph.spanningTreeCount = 1 ∧
      jacobianPoly (rose Unit) = MvPolynomial.X ((rose Unit).edge ((), true)) := by
  let e₀ := (rose Unit).edge ((), true)
  have hConn : (rose Unit).Connected := rose_connected Unit
  have hE : ∀ q : (rose Unit).Edge, q = e₀ := fun q ↦ by
    obtain ⟨⟨⟨⟩, b⟩, rfl⟩ := (rose Unit).edge_surjective q
    cases b <;> [exact ((rose Unit).edge_rev ((), false)).symm; rfl]
  have hst : (rose Unit).toGraph.spanningTreeSets = {∅} := by
    have _ := finite_edgeSet_toGraph (rose Unit); have _ := finite_vertexSet_toGraph (rose Unit)
    have hV : V((rose Unit).toGraph).ncard = 1 := by
      rw [(rose Unit).vertexSet_toGraph, Set.ncard_univ, Nat.card_eq_fintype_card]
      exact Fintype.card_punit
    ext T
    rw [(rose Unit).toGraph.mem_spanningTreeSets_iff_connected_and_ncard, hV, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, _, _hcard⟩ ↦ (Set.ncard_eq_zero (Set.toFinite T)).mp (by omega), fun h ↦ ?_⟩
    subst h
    refine ⟨Set.empty_subset _, Graph.connected_iff_forall_reachable.mpr
      ⟨⟨PUnit.unit, by rw [Graph.vertexSet_restrict, vertexSet_toGraph]; trivial⟩,
        fun x y hx _ ↦ by
          obtain rfl : x = y := Subsingleton.elim x y
          exact Graph.Reachable.refl hx⟩, by simp⟩
  have hcnt : (rose Unit).toGraph.spanningTreeCount = 1 := by
    rw [Graph.spanningTreeCount_def, hst, Set.ncard_singleton]
  have hjac : Nat.card (JacobianGroup (rose Unit)) = 1 := by
    rw [natCard_jacobianGroup_eq_spanningTreeCount (rose Unit) hConn, hcnt]
  have hpoly : jacobianPoly (rose Unit) = MvPolynomial.X e₀ := by
    have _ := finite_edge (rose Unit)
    have hU : Set.univ \ (∅ : Set (rose Unit).Edge) = {e₀} := by ext q; simp [hE q]
    rw [jacobianPoly_def, hst, finsum_mem_singleton, hU, finprod_mem_singleton]
  exact ⟨hConn, hjac, hcnt, hpoly⟩

/-- The Jacobian group of the 1-vertex 1-loop bouquet `rose Unit` has order `1`. -/
theorem natCard_rose_unit_jacobianGroup : Nat.card (JacobianGroup (rose Unit)) = 1 :=
  rose_unit_jacobian_witness.2.1

/-- The Jacobian polynomial of the 1-vertex 1-loop bouquet `rose Unit` is `X e₀`. -/
theorem jacobianPoly_rose_unit :
    jacobianPoly (rose Unit) = MvPolynomial.X ((rose Unit).edge ((), true)) :=
  rose_unit_jacobian_witness.2.2.2

/-- The 2-vertex 3-edge theta graph: vertices `Bool`, darts `Fin 3 × Bool` with `src (i, b) = b`
and `rev (i, b) = (i, !b)`. -/
@[expose] def thetaGraph : SerreGraph.{0, 0} where
  V := Bool
  E := Fin 3 × Bool
  src e := e.2
  rev e := (e.1, !e.2)
  rev_rev := by intro ⟨i, b⟩; cases b <;> rfl
  rev_ne := by intro ⟨i, b⟩; cases b <;> simp

/-- Source of a dart in `thetaGraph`. -/
@[simp, grind =] theorem thetaGraph_src (e : Fin 3 × Bool) : thetaGraph.src e = e.2 := (rfl)

/-- Reversal of a dart in `thetaGraph`. -/
@[simp, grind =] theorem thetaGraph_rev (e : Fin 3 × Bool) : thetaGraph.rev e = (e.1, !e.2) := (rfl)

/-- Target of a dart in `thetaGraph`. -/
@[simp, grind =] theorem thetaGraph_tgt (e : Fin 3 × Bool) : thetaGraph.tgt e = !e.2 := (rfl)

/-- `thetaGraph` has finitely many vertices. -/
instance instFintypeThetaGraphV : Fintype thetaGraph.V := inferInstanceAs (Fintype Bool)

/-- `thetaGraph` has finitely many darts. -/
instance instFintypeThetaGraphE : Fintype thetaGraph.E := inferInstanceAs (Fintype (Fin 3 × Bool))

/-- `thetaGraph` is connected. -/
theorem thetaGraph_connected : thetaGraph.Connected := by
  rw [thetaGraph.connected_iff]
  refine ⟨⟨false⟩, thetaGraph.preconnected_iff.mpr fun a b ↦ ?_⟩
  cases a <;> cases b <;>
    first | exact ⟨.nil⟩ | exact ⟨(thetaGraph.dart (0, false)).toPath⟩ |
      exact ⟨(thetaGraph.dart (0, true)).toPath⟩

/-- Bijection between the undirected edges of `thetaGraph` and `Fin 3`. -/
noncomputable def thetaGraphEdgeEquiv : thetaGraph.Edge ≃ Fin 3 where
  toFun q := (Classical.choose (thetaGraph.edge_surjective q)).1
  invFun i := thetaGraph.edge (i, false)
  left_inv q := by
    let e := Classical.choose (thetaGraph.edge_surjective q)
    have he : thetaGraph.edge e = q := Classical.choose_spec (thetaGraph.edge_surjective q)
    change thetaGraph.edge (e.1, false) = q; rw [← he]
    rcases e with ⟨i, b⟩; cases b <;> [rfl; exact (thetaGraph.edge_rev (i, false)).symm]
  right_inv i := by
    have he := Classical.choose_spec (thetaGraph.edge_surjective (thetaGraph.edge (i, false)))
    rcases (thetaGraph.edge_eq_iff _ (i, false)).mp he with h | h <;> exact congrArg Prod.fst h

/-- Evaluation of `thetaGraphEdgeEquiv` on an edge quotient representative. -/
@[simp, grind =]
theorem thetaGraphEdgeEquiv_edge (e : Fin 3 × Bool) :
    thetaGraphEdgeEquiv (thetaGraph.edge e) = e.1 := by
  dsimp only [thetaGraphEdgeEquiv]
  have he := Classical.choose_spec (thetaGraph.edge_surjective (thetaGraph.edge e))
  rcases (thetaGraph.edge_eq_iff _ e).mp he with h | h
  · exact congrArg Prod.fst h
  · exact (congrArg Prod.fst h).trans rfl

/-- Evaluation of `thetaGraphEdgeEquiv.symm`. -/
@[simp, grind =]
theorem thetaGraphEdgeEquiv_symm_apply (i : Fin 3) :
    thetaGraphEdgeEquiv.symm i = thetaGraph.edge (i, false) := by rfl

/-- Valency, adjacency, and Laplacian matrices of `thetaGraph`. -/
theorem thetaGraph_valency_adj_laplacian :
    (∀ u v : Bool, valencyMatrixInt thetaGraph u v = if u = v then 3 else 0) ∧
      (∀ u v : Bool, adjMatrixInt thetaGraph u v = if u = v then 0 else 3) ∧
      (∀ u v : Bool, laplacianMatrix thetaGraph u v = if u = v then 3 else -3) := by
  have hval : ∀ u : Bool, valencyMatrixInt thetaGraph u u = 3 := fun u ↦ by
    rw [valencyMatrixInt_apply_self thetaGraph u]
    let eqv : {e : thetaGraph.E // thetaGraph.src e = u} ≃ Fin 3 :=
      { toFun e := e.1.1, invFun i := ⟨(i, u), rfl⟩,
        left_inv e := Subtype.ext (by rcases e with ⟨⟨i, b⟩, hb⟩; cases hb; rfl),
        right_inv _ := rfl }
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have hadj_same : ∀ u : Bool, adjMatrixInt thetaGraph u u = 0 := fun u ↦ by
    rw [adjMatrixInt_apply thetaGraph u u]
    have hEmpty : IsEmpty {e : thetaGraph.E // thetaGraph.src e = u ∧ thetaGraph.tgt e = u} :=
      ⟨fun ⟨⟨_, b⟩, hs, ht⟩ ↦ by
        simp only [thetaGraph_src, thetaGraph_tgt] at hs ht; cases b <;> cases u <;> simp_all⟩
    rw [Nat.card_of_isEmpty]; rfl
  have hadj_ne : ∀ {u v : Bool}, u ≠ v → adjMatrixInt thetaGraph u v = 3 := fun {u v} huv ↦ by
    rw [adjMatrixInt_apply thetaGraph u v]
    have hv : v = !u := by cases u <;> cases v <;> simp_all
    subst hv
    let eqv : {e : thetaGraph.E // thetaGraph.src e = u ∧ thetaGraph.tgt e = !u} ≃ Fin 3 :=
      { toFun e := e.1.1, invFun i := ⟨(i, u), rfl, rfl⟩,
        left_inv e := Subtype.ext (by rcases e with ⟨⟨i, b⟩, hs, _⟩; cases hs; rfl),
        right_inv _ := rfl }
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · by_cases huv : u = v <;> [ (subst huv; simp [hval]);
      simp [huv, valencyMatrixInt_apply_of_ne thetaGraph (u := u) (v := v) huv] ]
  · by_cases huv : u = v <;> [ (subst huv; simp [hadj_same]); simp [huv, hadj_ne huv] ]
  · by_cases huv : u = v
    · subst huv; simp only [↓reduceIte]
      rw [laplacianMatrix_apply thetaGraph u u, hval u, hadj_same u, sub_zero]
    · simp only [huv, ↓reduceIte]
      rw [laplacianMatrix_apply thetaGraph u v,
        valencyMatrixInt_apply_of_ne thetaGraph (u := u) (v := v) huv, hadj_ne huv, zero_sub]

private theorem thetaGraph_jacobian_witness :
    thetaGraph.Connected ∧ Nat.card (JacobianGroup thetaGraph) = 3 ∧
      thetaGraph.toGraph.spanningTreeCount = 3 ∧
      jacobianPoly thetaGraph =
        MvPolynomial.X (thetaGraph.edge (0, false)) * MvPolynomial.X (thetaGraph.edge (1, false)) +
          MvPolynomial.X (thetaGraph.edge (0, false)) *
            MvPolynomial.X (thetaGraph.edge (2, false)) +
          MvPolynomial.X (thetaGraph.edge (1, false)) *
            MvPolynomial.X (thetaGraph.edge (2, false)) := by
  let e₀ := thetaGraph.edge (0, false)
  let e₁ := thetaGraph.edge (1, false)
  let e₂ := thetaGraph.edge (2, false)
  have _ := finite_edgeSet_toGraph thetaGraph; have _ := finite_vertexSet_toGraph thetaGraph
  have hConn := thetaGraph_connected
  have hV : V(thetaGraph.toGraph).ncard = 2 := by
    rw [thetaGraph.vertexSet_toGraph, Set.ncard_univ, Nat.card_eq_fintype_card]
    exact Fintype.card_bool
  have he_ne01 : e₀ ≠ e₁ := fun h ↦ by have := congrArg thetaGraphEdgeEquiv h; simp [e₀, e₁] at this
  have he_ne02 : e₀ ≠ e₂ := fun h ↦ by have := congrArg thetaGraphEdgeEquiv h; simp [e₀, e₂] at this
  have he_ne12 : e₁ ≠ e₂ := fun h ↦ by have := congrArg thetaGraphEdgeEquiv h; simp [e₁, e₂] at this
  have hE_all : ∀ q : thetaGraph.Edge, q = e₀ ∨ q = e₁ ∨ q = e₂ := fun q ↦ by
    generalize hi : thetaGraphEdgeEquiv q = i
    have hq : q = thetaGraph.edge (i, false) := thetaGraphEdgeEquiv.injective (by simp [hi])
    fin_cases i <;> [exact Or.inl hq; exact Or.inr (Or.inl hq); exact Or.inr (Or.inr hq)]
  have hlink_edge : ∀ i : Fin 3,
      thetaGraph.toGraph.IsLink (thetaGraph.edge (i, false)) (false : thetaGraph.V) true :=
    fun i ↦ (thetaGraph.toGraph_isLink _ _ _).mpr (thetaGraph.edgeEnds_edge (i, false) |>.trans rfl)
  have hst : thetaGraph.toGraph.spanningTreeSets = {{e₀}, {e₁}, {e₂}} := by
    ext T; rw [thetaGraph.toGraph.mem_spanningTreeSets_iff_connected_and_ncard, hV]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, _, hcard⟩ ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨q, rfl⟩ := Set.ncard_eq_one.mp (by omega : T.ncard = 1)
      rcases hE_all q with rfl | rfl | rfl <;> tauto
    · have hsingle : ∀ i : Fin 3,
          ({thetaGraph.edge (i, false)} : Set thetaGraph.Edge) ⊆ E(thetaGraph.toGraph) ∧
            (thetaGraph.toGraph.restrict {thetaGraph.edge (i, false)}).Connected ∧
            ({thetaGraph.edge (i, false)} : Set thetaGraph.Edge).ncard + 1 = 2 := fun i ↦ by
        refine ⟨by simp, Graph.connected_iff_forall_reachable.mpr
          ⟨⟨(false : thetaGraph.V),
            by rw [Graph.vertexSet_restrict, thetaGraph.vertexSet_toGraph]; trivial⟩,
            fun x y hx _ ↦ ?_⟩, by simp⟩
        have hl : (thetaGraph.toGraph.restrict {thetaGraph.edge (i, false)}).IsLink
            (thetaGraph.edge (i, false)) (false : thetaGraph.V) true :=
          (Graph.restrict_isLink _ _ _ _ _).mpr ⟨Set.mem_singleton _, hlink_edge i⟩
        cases x <;> cases y <;>
          [exact Graph.Reachable.refl hx; exact hl.reachable; exact hl.symm.reachable;
            exact Graph.Reachable.refl hx]
      rcases h with rfl | rfl | rfl <;> [exact hsingle 0; exact hsingle 1; exact hsingle 2]
  have h01 : ({e₀} : Set thetaGraph.Edge) ≠ {e₁} :=
    fun h ↦ he_ne01 (Set.singleton_eq_singleton_iff.mp h)
  have h02 : ({e₀} : Set thetaGraph.Edge) ≠ {e₂} :=
    fun h ↦ he_ne02 (Set.singleton_eq_singleton_iff.mp h)
  have h12 : ({e₁} : Set thetaGraph.Edge) ≠ {e₂} :=
    fun h ↦ he_ne12 (Set.singleton_eq_singleton_iff.mp h)
  have hcnt : thetaGraph.toGraph.spanningTreeCount = 3 := by
    rw [Graph.spanningTreeCount_def, hst, Set.ncard_insert_of_notMem (by simp [h01, h02]),
      Set.ncard_pair h12]
  have hjac : Nat.card (JacobianGroup thetaGraph) = 3 := by
    rw [natCard_jacobianGroup_eq_spanningTreeCount thetaGraph hConn, hcnt]
  have hpoly : jacobianPoly thetaGraph =
      MvPolynomial.X e₀ * MvPolynomial.X e₁ +
        MvPolynomial.X e₀ * MvPolynomial.X e₂ +
        MvPolynomial.X e₁ * MvPolynomial.X e₂ := by
    have hdiff : ∀ {a b c : thetaGraph.Edge}, (∀ q, q = a ∨ q = b ∨ q = c) →
        a ≠ b → a ≠ c → Set.univ \ ({a} : Set thetaGraph.Edge) = {b, c} := fun hall hab hac ↦ by
      ext q
      simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, Set.mem_insert_iff, true_and]
      rcases hall q with rfl | rfl | rfl <;> simp [hab, hac, hab.symm, hac.symm]
    rw [jacobianPoly_def, hst,
      finsum_mem_insert _ (by simp [h01, h02]) (Set.toFinite _),
      finsum_mem_insert _ (by simp [h12]) (Set.toFinite _),
      finsum_mem_singleton,
      hdiff hE_all he_ne01 he_ne02,
      hdiff (fun q ↦ by rcases hE_all q with h | h | h <;> tauto) he_ne01.symm he_ne12,
      hdiff (fun q ↦ by rcases hE_all q with h | h | h <;> tauto) he_ne02.symm he_ne12.symm,
      finprod_mem_insert _ (by simp [he_ne12]) (Set.finite_singleton _), finprod_mem_singleton,
      finprod_mem_insert _ (by simp [he_ne02]) (Set.finite_singleton _), finprod_mem_singleton,
      finprod_mem_insert _ (by simp [he_ne01]) (Set.finite_singleton _), finprod_mem_singleton]
    ring
  exact ⟨hConn, hjac, hcnt, hpoly⟩

/-- The Jacobian group of the 2-vertex 3-edge theta graph `thetaGraph` has order `3`. -/
theorem natCard_thetaGraph_jacobianGroup : Nat.card (JacobianGroup thetaGraph) = 3 :=
  thetaGraph_jacobian_witness.2.1

/-- The Jacobian polynomial of the 2-vertex 3-edge theta graph `thetaGraph` is
`X e₀ * X e₁ + X e₀ * X e₂ + X e₁ * X e₂`. -/
theorem jacobianPoly_thetaGraph :
    jacobianPoly thetaGraph =
      MvPolynomial.X (thetaGraph.edge (0, false)) * MvPolynomial.X (thetaGraph.edge (1, false)) +
        MvPolynomial.X (thetaGraph.edge (0, false)) * MvPolynomial.X (thetaGraph.edge (2, false)) +
        MvPolynomial.X (thetaGraph.edge (1, false)) *
          MvPolynomial.X (thetaGraph.edge (2, false)) :=
  thetaGraph_jacobian_witness.2.2.2

end Examples

end PaperLib.SerreGraph
