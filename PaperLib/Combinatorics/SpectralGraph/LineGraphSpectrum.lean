module

public import PaperLib.Combinatorics.SpectralGraph.LaplacianCospectrality
public import PaperLib.InformationTheory.Coding.GraphIncidence
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Line-Graph Spectra, Vertex-Edge Incidence Identities, and Regular Graph Eigenvalues

This module develops the spectral theory of line graphs of regular finite simple graphs on top
of `PaperLib.InformationTheory.Coding.GraphIncidence` (`SimpleGraph.edgeIncMatrix`),
`PaperLib.Combinatorics.SpectralGraph.LaplacianCospectrality`, and Mathlib's
`SimpleGraph.lineGraph` (see Cvetković–Rowlinson–Simić, *An Introduction to the Theory of
Graph Spectra*, 2009; Godsil–Royle, *Algebraic Graph Theory*, 2001):

1. **Scaled Weinstein–Aronszajn / Sylvester determinant identity**:
   `Matrix.pow_mul_det_smul_one_sub_mul_comm` gives
   $a^{|m|} \det(a I_n - B A) = a^{|n|} \det(a I_m - A B)$ over any commutative ring.
2. **Canonical edge equivalence and incidence Gram identities**:
   `SimpleGraph.edgeFinsetEquivEdgeSet` bridges `G.edgeFinset` and `G.edgeSet`. Reusing
   `SimpleGraph.edgeIncMatrix` ($R(G) \in R^{V \times E(G)}$), row and column sums equal
   `G.degree v` and `2`, $R(G) R(G)^T = D(G) + A(G)$ ($= A(G) + r I = 2 r I - L(G)$ when `G`
   is $r$-regular), and $R(G)^T R(G)$ identifies along `G.edgeFinsetEquivEdgeSet` with
   $A(\mathcal{L}(G)) + 2 I_{E(G)}$.
3. **Line-graph degrees**: for every edge $e \in E(G)$,
   $\deg_{\mathcal{L}(G)}(e) + 2 = \sum_{v \in e} \deg_G(v)$, specializing to $2 r$ when $G$
   is $r$-regular.
4. **Characteristic polynomial and spectrum of $\mathcal{L}(G)$**: for any $r$-regular graph $G$,
   we establish the determinant factorization of $a I - b(A(\mathcal{L}(G)) + 2 I)$, the
   unconditional polynomial identity
   $(X + 2)^{|V|} \chi_{A(\mathcal{L}(G))}(X) = (X + 2)^{|E(G)|} \chi_{A(G) + (r - 2) I}(X)$,
   and for $|V| \le |E(G)|$ the full characteristic polynomial and real adjacency/Laplacian
   spectrum multisets of $\mathcal{L}(G)$.
5. **Concrete witnesses**: spectral computations for $\mathcal{L}(K_3)$, $\mathcal{L}(C_4)$,
   and $\mathcal{L}(K_4)$.

## Main declarations

- **Matrix identity**: `Matrix.pow_mul_det_smul_one_sub_mul_comm`.
- **Edge equivalence and incidence Gram calculus**: `SimpleGraph.edgeFinsetEquivEdgeSet`,
  `SimpleGraph.edgeFinsetEquivEdgeSet_def`, `SimpleGraph.edgeFinsetEquivEdgeSet_apply`,
  `SimpleGraph.edgeFinsetEquivEdgeSet_symm_apply`,
  `SimpleGraph.LineGraphSpectrum.instDecidableRelLineGraphAdj`,
  `SimpleGraph.sum_edgeIncMatrix_row`, `SimpleGraph.sum_edgeIncMatrix_col`,
  `SimpleGraph.edgeIncMatrix_mul_transpose`,
  `SimpleGraph.IsRegularOfDegree.edgeIncMatrix_mul_transpose_eq_adjMatrix_add`,
  `SimpleGraph.IsRegularOfDegree.edgeIncMatrix_mul_transpose_eq_two_mul_sub_lapMatrix`,
  `SimpleGraph.transpose_edgeIncMatrix_mul_self`,
  `SimpleGraph.reindex_transpose_edgeIncMatrix_mul_self`.
- **Line-graph degrees**: `SimpleGraph.card_lineGraph_neighborFinset_eq`,
  `SimpleGraph.IsRegularOfDegree.lineGraph_degree_add_two`.
- **Line-graph spectra of regular graphs**:
  `SimpleGraph.IsRegularOfDegree.det_smul_one_sub_smul_add_two_adjMatrix_lineGraph`,
  `SimpleGraph.IsRegularOfDegree.pow_mul_charpoly_lineGraph`,
  `SimpleGraph.IsRegularOfDegree.charpoly_lineGraph`,
  `SimpleGraph.IsRegularOfDegree.spectrumMultiset_lineGraph`,
  `SimpleGraph.IsRegularOfDegree.spectrumMultiset_lineGraph_eq_map_adjEigenvalues`,
  `SimpleGraph.IsRegularOfDegree.spectrumMultiset_lineGraph_lapMatrix`,
  `SimpleGraph.IsRegularOfDegree.spectrumMultiset_lineGraph_eq_map_lapEigenvaluesAsc`.
- **Concrete witnesses**: `SimpleGraph.lineGraph_degree_completeGraph_fin_three`,
  `SimpleGraph.charpoly_adjMatrix_lineGraph_completeGraph_fin_three`,
  `SimpleGraph.spectrumMultiset_lineGraph_completeGraph_fin_three`,
  `SimpleGraph.lineGraph_degree_cycleGraph_four`,
  `SimpleGraph.charpoly_adjMatrix_lineGraph_cycleGraph_four`,
  `SimpleGraph.spectrumMultiset_lineGraph_cycleGraph_four`,
  `SimpleGraph.lineGraph_degree_completeGraph_fin_four`,
  `SimpleGraph.charpoly_adjMatrix_lineGraph_completeGraph_fin_four`,
  `SimpleGraph.spectrumMultiset_lineGraph_completeGraph_fin_four`.
-/

public section

open scoped Matrix Polynomial

namespace Matrix

/-- **Scaled Weinstein–Aronszajn / Sylvester determinant identity**: for rectangular matrices
`A : Matrix m n S` and `B : Matrix n m S` over any commutative ring `S` and any scalar `a : S`,
`a ^ card m * det (a • 1 - B * A) = a ^ card n * det (a • 1 - A * B)`. -/
theorem pow_mul_det_smul_one_sub_mul_comm {m n S : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing S] (A : Matrix m n S) (B : Matrix n m S) (a : S) :
    a ^ Fintype.card m * (a • (1 : Matrix n n S) - B * A).det =
      a ^ Fintype.card n * (a • (1 : Matrix m m S) - A * B).det := by
  have hmul :
      Matrix.fromBlocks (1 : Matrix m m S) 0 (-B) (a • (1 : Matrix n n S)) *
          Matrix.fromBlocks (a • (1 : Matrix m m S)) A B (1 : Matrix n n S) =
        Matrix.fromBlocks (a • (1 : Matrix m m S)) A 0 (a • (1 : Matrix n n S) - B * A) := by
    rw [Matrix.fromBlocks_multiply]
    simp [sub_eq_add_neg, add_comm]
  have hdet := congrArg Matrix.det hmul
  simpa [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fromBlocks_one₂₂] using hdet.symm

end Matrix

namespace SimpleGraph

private lemma matrix_scalar_eq_smul_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (x : R) :
    Matrix.scalar n x = x • (1 : Matrix n n R) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma eval_charpoly_eq_det_sub {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (M : Matrix n n R) (x : R) :
    M.charpoly.eval x = (x • (1 : Matrix n n R) - M).det := by
  rw [← matrix_scalar_eq_smul_one, Matrix.eval_charpoly]

section EdgeEquiv

/-- Canonical equivalence between the finite edge subtype `G.edgeFinset` and the edge set subtype
`G.edgeSet` of a simple graph `G` with finitely many edges. -/
def edgeFinsetEquivEdgeSet {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinset ≃ G.edgeSet where
  toFun e := ⟨e.1, mem_edgeFinset.mp e.2⟩
  invFun e := ⟨e.1, mem_edgeFinset.mpr e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional expansion of `SimpleGraph.edgeFinsetEquivEdgeSet`. -/
theorem edgeFinsetEquivEdgeSet_def {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinsetEquivEdgeSet =
      { toFun := fun e ↦ ⟨e.1, mem_edgeFinset.mp e.2⟩
        invFun := fun e ↦ ⟨e.1, mem_edgeFinset.mpr e.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := by
  rfl

/-- Evaluation of `SimpleGraph.edgeFinsetEquivEdgeSet` on an element of `G.edgeFinset`. -/
@[simp, grind =]
theorem edgeFinsetEquivEdgeSet_apply {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (e : G.edgeFinset) :
    G.edgeFinsetEquivEdgeSet e = ⟨(e : Sym2 V), mem_edgeFinset.mp e.2⟩ := by
  rfl

/-- Evaluation of `G.edgeFinsetEquivEdgeSet.symm` on an element of `G.edgeSet`. -/
@[simp, grind =]
theorem edgeFinsetEquivEdgeSet_symm_apply {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (e : G.edgeSet) :
    G.edgeFinsetEquivEdgeSet.symm e = ⟨(e : Sym2 V), mem_edgeFinset.mpr e.2⟩ := by
  rfl

namespace LineGraphSpectrum

/-- Scoped decidability of adjacency in the line graph `G.lineGraph` whenever vertex equality on
`V` is decidable. -/
scoped instance instDecidableRelLineGraphAdj
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    DecidableRel G.lineGraph.Adj := fun e₁ e₂ ↦
  let d : Decidable (e₁ ≠ e₂ ∧ ∃ v, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) :=
    Quot.recOnSubsingleton
      (motive := fun s ↦ Decidable (e₁ ≠ e₂ ∧ ∃ v, v ∈ s ∧ v ∈ (e₂ : Sym2 V)))
      (e₁ : Sym2 V)
      fun ⟨a, b⟩ ↦ decidable_of_iff (e₁ ≠ e₂ ∧ (a ∈ (e₂ : Sym2 V) ∨ b ∈ (e₂ : Sym2 V)))
        (and_congr_right' ⟨fun h ↦ h.elim (fun ha ↦ ⟨a, Sym2.mem_mk_left a b, ha⟩)
            (fun hb ↦ ⟨b, Sym2.mem_mk_right a b, hb⟩),
          fun ⟨_, hv₁, hv₂⟩ ↦ (Sym2.mem_iff.mp hv₁).elim (fun h ↦ h ▸ Or.inl hv₂)
            (fun h ↦ h ▸ Or.inr hv₂)⟩)
  @decidable_of_iff _ _ lineGraph_adj_iff_exists.symm d

end LineGraphSpectrum

end EdgeEquiv

section IncidenceGram

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Row sum of `G.edgeIncMatrix R`: at each vertex `v`, `∑ e, R(G)_{v,e} = deg_G(v)`. -/
theorem sum_edgeIncMatrix_row (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (R : Type*) [Semiring R] (v : V) :
    ∑ e : G.edgeFinset, G.edgeIncMatrix R v e = (G.degree v : R) := by
  simp only [edgeIncMatrix_apply, Finset.sum_boole]
  congr 1
  rw [← G.card_incidenceFinset_eq_degree v]
  refine Finset.card_bij (fun (e : G.edgeFinset) _ ↦ (e : Sym2 V))
    (fun e he ↦ G.mem_incidenceFinset.mpr
      ⟨mem_edgeFinset.mp e.2, (Finset.mem_filter.mp he).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun s hs ↦ ?_)
  obtain ⟨hs₁, hs₂⟩ := G.mem_incidenceFinset.mp hs
  exact ⟨⟨s, mem_edgeFinset.mpr hs₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₂⟩, rfl⟩

/-- Column sum of `G.edgeIncMatrix R`: at each edge `e`, `∑ v, R(G)_{v,e} = 2`. -/
theorem sum_edgeIncMatrix_col (G : SimpleGraph V) [Fintype G.edgeSet] (R : Type*) [Semiring R]
    (e : G.edgeFinset) :
    ∑ v : V, G.edgeIncMatrix R v e = 2 := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    have hne : a ≠ b := G.ne_of_adj (G.mem_edgeSet.mp (mem_edgeFinset.mp hs))
    simp only [edgeIncMatrix_apply, Finset.sum_boole, Sym2.mem_iff]
    have hfilt : (Finset.univ.filter fun v : V ↦ v = a ∨ v = b) = ({a, b} : Finset V) := by
      ext v; simp
    rw [hfilt, Finset.card_pair hne, Nat.cast_two]

/-- Over any semiring `R`, $R(G) R(G)^T = D(G) + A(G)$ (the signless Laplacian of `G`). -/
theorem edgeIncMatrix_mul_transpose (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (R : Type*) [Semiring R] :
    G.edgeIncMatrix R * (G.edgeIncMatrix R)ᵀ = G.degMatrix R + G.adjMatrix R := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeIncMatrix_apply, Matrix.add_apply,
    degMatrix, Matrix.diagonal_apply, adjMatrix_apply]
  by_cases huv : u = v
  · subst huv
    have hsq :
        (∑ e : G.edgeFinset, (if u ∈ (e : Sym2 V) then (1 : R) else 0) *
            if u ∈ (e : Sym2 V) then 1 else 0) =
          ∑ e : G.edgeFinset, G.edgeIncMatrix R u e :=
      Finset.sum_congr rfl fun e _ ↦ by by_cases h : u ∈ (e : Sym2 V) <;> simp [h]
    rw [hsq, G.sum_edgeIncMatrix_row R u]
    simp [SimpleGraph.irrefl]
  · simp only [huv, ↓reduceIte, zero_add]
    have hpair (e : G.edgeFinset) :
        (u ∈ (e : Sym2 V) ∧ v ∈ (e : Sym2 V)) ↔ (e : Sym2 V) = s(u, v) :=
      Sym2.mem_and_mem_iff huv
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte]
      let e₀ : G.edgeFinset := ⟨s(u, v), mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj)⟩
      rw [Finset.sum_eq_single e₀]
      · simp [e₀]
      · intro e _ hne
        have hnot : ¬ (u ∈ (e : Sym2 V) ∧ v ∈ (e : Sym2 V)) := by
          rw [hpair]; exact fun h ↦ hne (Subtype.ext h)
        by_cases hu : u ∈ (e : Sym2 V) <;> by_cases hv : v ∈ (e : Sym2 V) <;> simp_all
      · intro h0; exact absurd (Finset.mem_univ e₀) h0
    · simp only [hadj, ↓reduceIte]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hnot : ¬ (u ∈ (e : Sym2 V) ∧ v ∈ (e : Sym2 V)) := by
        rw [hpair]; intro heq
        exact hadj (G.mem_edgeSet.mp (heq ▸ mem_edgeFinset.mp e.2))
      by_cases hu : u ∈ (e : Sym2 V) <;> by_cases hv : v ∈ (e : Sym2 V) <;> simp_all

/-- For an `r`-regular finite simple graph `G`, $R(G) R(G)^T = A(G) + r I_n$. -/
theorem IsRegularOfDegree.edgeIncMatrix_mul_transpose_eq_adjMatrix_add {G : SimpleGraph V}
    [Fintype G.edgeSet] [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r)
    (R : Type*) [Semiring R] :
    G.edgeIncMatrix R * (G.edgeIncMatrix R)ᵀ = G.adjMatrix R + (r : R) • 1 := by
  rw [G.edgeIncMatrix_mul_transpose R, add_comm]
  congr 1
  ext u v
  by_cases huv : u = v
  · subst huv; simp [degMatrix, hG.degree_eq u]
  · simp [degMatrix, huv]

/-- For an `r`-regular finite simple graph `G` over a ring `R`, $R(G) R(G)^T = 2 r I_n - L(G)$. -/
theorem IsRegularOfDegree.edgeIncMatrix_mul_transpose_eq_two_mul_sub_lapMatrix
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) (R : Type*) [Ring R] :
    G.edgeIncMatrix R * (G.edgeIncMatrix R)ᵀ = (2 * (r : R)) • 1 - G.lapMatrix R := by
  rw [hG.edgeIncMatrix_mul_transpose_eq_adjMatrix_add R, SimpleGraph.lapMatrix]
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      degMatrix, Matrix.diagonal_apply_eq, adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte,
      hG.degree_eq u, smul_eq_mul, mul_one, two_mul, zero_add, sub_zero, add_sub_cancel_right]
  · simp [degMatrix, huv]

/-- Over any semiring `R`, $R(G)^T R(G)$ equals $A(\mathcal{L}(G)) + 2 I_m$ reindexed along
`G.edgeFinsetEquivEdgeSet.symm`. -/
theorem transpose_edgeIncMatrix_mul_self (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableRel G.lineGraph.Adj] (R : Type*) [Semiring R] :
    (G.edgeIncMatrix R)ᵀ * G.edgeIncMatrix R =
      (G.lineGraph.adjMatrix R + (2 : R) • 1).reindex
        G.edgeFinsetEquivEdgeSet.symm G.edgeFinsetEquivEdgeSet.symm := by
  ext e₁ e₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, edgeIncMatrix_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.add_apply, adjMatrix_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Equiv.symm_symm]
  have he_eq : G.edgeFinsetEquivEdgeSet e₁ = G.edgeFinsetEquivEdgeSet e₂ ↔ e₁ = e₂ :=
    G.edgeFinsetEquivEdgeSet.apply_eq_iff_eq
  by_cases he : e₁ = e₂
  · subst he
    have hsq :
        (∑ v : V, (if v ∈ (e₁ : Sym2 V) then (1 : R) else 0) *
            if v ∈ (e₁ : Sym2 V) then 1 else 0) =
          ∑ v : V, G.edgeIncMatrix R v e₁ :=
      Finset.sum_congr rfl fun v _ ↦ by by_cases h : v ∈ (e₁ : Sym2 V) <;> simp [h]
    rw [hsq, G.sum_edgeIncMatrix_col R e₁]
    simp [SimpleGraph.irrefl]
  · have he' : G.edgeFinsetEquivEdgeSet e₁ ≠ G.edgeFinsetEquivEdgeSet e₂ := he_eq.not.mpr he
    simp only [he', ↓reduceIte, mul_zero, add_zero]
    by_cases hadj :
        G.lineGraph.Adj (G.edgeFinsetEquivEdgeSet e₁) (G.edgeFinsetEquivEdgeSet e₂)
    · simp only [hadj, ↓reduceIte]
      obtain ⟨_, v₀, hv₀₁, hv₀₂⟩ := lineGraph_adj_iff_exists.mp hadj
      simp only [edgeFinsetEquivEdgeSet_apply] at hv₀₁ hv₀₂
      rw [Finset.sum_eq_single v₀]
      · simp [hv₀₁, hv₀₂]
      · intro v _ hvv₀
        by_cases hv₁ : v ∈ (e₁ : Sym2 V)
        · by_cases hv₂ : v ∈ (e₂ : Sym2 V)
          · have he₁ : (e₁ : Sym2 V) = s(v, v₀) := (Sym2.mem_and_mem_iff hvv₀).mp ⟨hv₁, hv₀₁⟩
            have he₂ : (e₂ : Sym2 V) = s(v, v₀) := (Sym2.mem_and_mem_iff hvv₀).mp ⟨hv₂, hv₀₂⟩
            exact absurd (Subtype.ext (he₁.trans he₂.symm)) he
          · simp [hv₁, hv₂]
        · simp [hv₁]
      · intro h0; exact absurd (Finset.mem_univ v₀) h0
    · simp only [hadj, ↓reduceIte]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hv₁ : v ∈ (e₁ : Sym2 V)
      · by_cases hv₂ : v ∈ (e₂ : Sym2 V)
        · exact absurd (lineGraph_adj_iff_exists.mpr ⟨he', v, hv₁, hv₂⟩) hadj
        · simp [hv₁, hv₂]
      · simp [hv₁]

/-- Reindexing $R(G)^T R(G)$ along `G.edgeFinsetEquivEdgeSet` yields
$A(\mathcal{L}(G)) + 2 I_m$ over any semiring `R`. -/
theorem reindex_transpose_edgeIncMatrix_mul_self (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableRel G.lineGraph.Adj] (R : Type*) [Semiring R] :
    ((G.edgeIncMatrix R)ᵀ * G.edgeIncMatrix R).reindex
        G.edgeFinsetEquivEdgeSet G.edgeFinsetEquivEdgeSet =
      G.lineGraph.adjMatrix R + (2 : R) • 1 := by
  rw [G.transpose_edgeIncMatrix_mul_self R]
  ext e₁ e₂
  simp

end IncidenceGram

section LineGraphDegrees

private lemma card_subtype_adj_ne {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {a b : V} (hab : G.Adj a b) :
    Fintype.card {w : V // G.Adj a w ∧ w ≠ b} + 1 = G.degree a := by
  rw [← card_neighborSet_eq_degree]
  let g : G.neighborSet a ≃ Option {w : V // G.Adj a w ∧ w ≠ b} :=
    { toFun := fun ⟨w, hw⟩ ↦ if hwb : w = b then none else some ⟨w, hw, hwb⟩
      invFun := fun
        | none => ⟨b, hab⟩
        | some ⟨w, hw, _⟩ => ⟨w, hw⟩
      left_inv := fun ⟨w, hw⟩ ↦ by
        dsimp only
        split_ifs with hwb
        · subst hwb; rfl
        · rfl
      right_inv := fun x ↦ by
        rcases x with _ | ⟨w, hw, hwb⟩
        · simp
        · simp [hwb] }
  rw [Fintype.card_congr g, Fintype.card_option]

variable {V : Type*} [Fintype V]

/-- Degree of an edge `e` in `G.lineGraph`: `G.lineGraph.degree e + 2 = ∑ v ∈ e, G.degree v`. -/
theorem card_lineGraph_neighborFinset_eq [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidableRel G.Adj] [DecidableRel G.lineGraph.Adj] (e : G.edgeSet) :
    G.lineGraph.degree e + 2 = ∑ v ∈ (e : Sym2 V).toFinset, G.degree v := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  have hne : a ≠ b := G.ne_of_adj hs
  have hto : (s(a, b) : Sym2 V).toFinset = {a, b} := Sym2.toFinset_mk_eq
  rw [hto, Finset.sum_pair hne]
  let e₀ : G.edgeSet := ⟨s(a, b), hs⟩
  let f : G.lineGraph.neighborSet e₀ ≃
      ({w : V // G.Adj a w ∧ w ≠ b} ⊕ {w : V // G.Adj b w ∧ w ≠ a}) :=
    { toFun := fun ⟨e', he'⟩ ↦
        let hadj := lineGraph_adj_iff_exists.1 he'
        have hmem : a ∈ (e' : Sym2 V) ∨ b ∈ (e' : Sym2 V) := by
          obtain ⟨v, hv1, hv2⟩ := hadj.2
          rcases Sym2.mem_iff.1 hv1 with rfl | rfl <;> [exact Or.inl hv2; exact Or.inr hv2]
        if ha : a ∈ (e' : Sym2 V) then
          let w := Sym2.Mem.other' ha
          have hw_adj : G.Adj a w := by
            have hspec : s(a, w) = (e' : Sym2 V) := Sym2.other_spec' ha
            rw [← mem_edgeSet, hspec]
            exact e'.2
          have hw_ne : w ≠ b := by
            intro hwb
            apply hadj.1
            apply Subtype.ext
            have hspec : s(a, w) = (e' : Sym2 V) := Sym2.other_spec' ha
            rw [← hspec, hwb]
          Sum.inl ⟨w, hw_adj, hw_ne⟩
        else
          have hb : b ∈ (e' : Sym2 V) := hmem.resolve_left ha
          let w := Sym2.Mem.other' hb
          have hw_adj : G.Adj b w := by
            have hspec : s(b, w) = (e' : Sym2 V) := Sym2.other_spec' hb
            rw [← mem_edgeSet, hspec]
            exact e'.2
          have hw_ne : w ≠ a := by
            intro hwa
            apply ha
            have hspec : s(b, w) = (e' : Sym2 V) := Sym2.other_spec' hb
            rw [← hspec, hwa]
            exact Sym2.mem_mk_right b a
          Sum.inr ⟨w, hw_adj, hw_ne⟩
      invFun := fun
        | Sum.inl ⟨w, haw, hwb⟩ =>
          ⟨⟨s(a, w), haw⟩, lineGraph_adj_iff_exists.2
            ⟨fun heq ↦ by
              have hs' : s(a, b) = s(a, w) := congrArg Subtype.val heq
              rw [Sym2.eq_iff] at hs'
              rcases hs' with ⟨_, h⟩ | ⟨_, h⟩
              · exact hwb h.symm
              · exact hne h.symm,
              a, Sym2.mem_mk_left a b, Sym2.mem_mk_left a w⟩⟩
        | Sum.inr ⟨w, hbw, hwa⟩ =>
          ⟨⟨s(b, w), hbw⟩, lineGraph_adj_iff_exists.2
            ⟨fun heq ↦ by
              have hs' : s(a, b) = s(b, w) := congrArg Subtype.val heq
              rw [Sym2.eq_iff] at hs'
              rcases hs' with ⟨h, _⟩ | ⟨h1, _⟩
              · exact hne h
              · exact hwa h1.symm,
              b, Sym2.mem_mk_right a b, Sym2.mem_mk_left b w⟩⟩
      left_inv := fun ⟨⟨e', he'⟩, hadj⟩ ↦ by
        dsimp only
        split_ifs with ha
        · apply Subtype.ext; apply Subtype.ext
          exact Sym2.other_spec' ha
        · apply Subtype.ext; apply Subtype.ext
          exact Sym2.other_spec' _
      right_inv := fun x ↦ by
        rcases x with ⟨w, haw, hwb⟩ | ⟨w, hbw, hwa⟩
        · have ha : a ∈ (s(a, w) : Sym2 V) := Sym2.mem_mk_left a w
          simp only [ha, ↓reduceDIte]
          apply congrArg Sum.inl
          apply Subtype.ext
          have hspec := Sym2.other_spec' ha
          rw [Sym2.eq_iff] at hspec
          rcases hspec with ⟨_, h⟩ | ⟨h1, _⟩
          · exact h
          · exact False.elim (haw.ne h1)
        · have ha : a ∉ (s(b, w) : Sym2 V) := by
            simp [Sym2.mem_iff, hne, hwa.symm]
          simp only [ha, ↓reduceDIte]
          apply congrArg Sum.inr
          apply Subtype.ext
          have hb : b ∈ (s(b, w) : Sym2 V) := Sym2.mem_mk_left b w
          have hspec := Sym2.other_spec' hb
          rw [Sym2.eq_iff] at hspec
          rcases hspec with ⟨_, h⟩ | ⟨h1, _⟩
          · exact h
          · exact False.elim (hbw.ne h1) }
  have hcard1 : Fintype.card {w : V // G.Adj a w ∧ w ≠ b} + 1 = G.degree a :=
    card_subtype_adj_ne G hs
  have hcard2 : Fintype.card {w : V // G.Adj b w ∧ w ≠ a} + 1 = G.degree b :=
    card_subtype_adj_ne G hs.symm
  rw [← card_neighborSet_eq_degree, Fintype.card_congr f, Fintype.card_sum]
  omega

/-- For an `r`-regular graph `G`, every edge `e` satisfies `G.lineGraph.degree e + 2 = 2 * r`. -/
theorem IsRegularOfDegree.lineGraph_degree_add_two {G : SimpleGraph V} [Fintype G.edgeSet]
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r)
    [DecidableRel G.lineGraph.Adj] (e : G.edgeSet) :
    G.lineGraph.degree e + 2 = 2 * r := by
  classical
  have hsum := G.card_lineGraph_neighborFinset_eq e
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with | _ a b =>
  have hne : a ≠ b := G.ne_of_adj hs
  have hto : (s(a, b) : Sym2 V).toFinset = {a, b} := Sym2.toFinset_mk_eq
  rw [hto, Finset.sum_pair hne, hG a, hG b] at hsum
  omega

end LineGraphDegrees

section LineGraphSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real determinant factorization of `a • I_m - b • (A(L(G)) + 2 • I_m)` for an `r`-regular
graph `G` when `a ≠ 0`, valid for arbitrary vertex and edge counts via integer-exponent scaling
`a ^ (|E(G)| - |V|)`. -/
theorem IsRegularOfDegree.det_smul_one_sub_smul_add_two_adjMatrix_lineGraph
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) [DecidableRel G.lineGraph.Adj]
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (a • (1 : Matrix G.edgeSet G.edgeSet ℝ) -
        b • (G.lineGraph.adjMatrix ℝ + (2 : ℝ) • 1)).det =
      a ^ ((Fintype.card G.edgeSet : ℤ) - (Fintype.card V : ℤ)) *
        ∏ i : Fin (Fintype.card V), (a - b * (G.adjEigenvalues i + (r : ℝ))) := by
  have hreidx :
      a • (1 : Matrix G.edgeSet G.edgeSet ℝ) - b • (G.lineGraph.adjMatrix ℝ + (2 : ℝ) • 1) =
        (a • (1 : Matrix G.edgeFinset G.edgeFinset ℝ) -
            b • ((G.edgeIncMatrix ℝ)ᵀ * G.edgeIncMatrix ℝ)).reindex
          G.edgeFinsetEquivEdgeSet G.edgeFinsetEquivEdgeSet := by
    rw [← G.reindex_transpose_edgeIncMatrix_mul_self ℝ]
    ext e₁ e₂
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_eq, smul_eq_mul]
    simp
  rw [hreidx, Matrix.det_reindex_self]
  have hsylv :=
    Matrix.pow_mul_det_smul_one_sub_mul_comm (b • G.edgeIncMatrix ℝ) (G.edgeIncMatrix ℝ)ᵀ a
  simp only [Matrix.mul_smul, Matrix.smul_mul] at hsylv
  have hrhs :
      (a • (1 : Matrix V V ℝ) - b • (G.edgeIncMatrix ℝ * (G.edgeIncMatrix ℝ)ᵀ)).det =
        ∏ i : Fin (Fintype.card V), (a - b * (G.adjEigenvalues i + (r : ℝ))) := by
    rw [hG.edgeIncMatrix_mul_transpose_eq_adjMatrix_add ℝ]
    by_cases hb : b = 0
    · subst hb; simp
    · have hmat :
          a • (1 : Matrix V V ℝ) - b • (G.adjMatrix ℝ + (r : ℝ) • (1 : Matrix V V ℝ)) =
            b • ((a / b - (r : ℝ)) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ) := by
        ext u v
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        field_simp [hb]
        ring
      rw [hmat, Matrix.det_smul, G.det_sub_adjMatrix_eq_prod]
      have hpow : b ^ Fintype.card V = ∏ _i : Fin (Fintype.card V), b := by simp
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      field_simp [hb]
      ring
  rw [hrhs, Fintype.card_congr G.edgeFinsetEquivEdgeSet] at hsylv
  have haV : a ^ Fintype.card V ≠ 0 := pow_ne_zero _ ha
  rw [zpow_sub₀ ha, zpow_natCast, zpow_natCast, div_mul_eq_mul_div, eq_div_iff haV, mul_comm]
  exact hsylv

/-- Unconditional polynomial relation between the adjacency characteristic polynomial of the line
graph `G.lineGraph` and that of `A(G) + (r - 2) • 1` for an `r`-regular graph `G` over any
commutative ring `R`:
`(X + 2) ^ card V * χ(A(L(G))) = (X + 2) ^ card E(G) * χ(A(G) + (r - 2) • 1)`. -/
theorem IsRegularOfDegree.pow_mul_charpoly_lineGraph {G : SimpleGraph V} [Fintype G.edgeSet]
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) [DecidableRel G.lineGraph.Adj]
    (R : Type*) [CommRing R] :
    (Polynomial.X + Polynomial.C (2 : R)) ^ Fintype.card V *
        (G.lineGraph.adjMatrix R).charpoly =
      (Polynomial.X + Polynomial.C (2 : R)) ^ Fintype.card G.edgeSet *
        (G.adjMatrix R + ((r : R) - 2) • (1 : Matrix V V R)).charpoly := by
  let A : Matrix V G.edgeFinset R[X] := (G.edgeIncMatrix R).map Polynomial.C
  let B : Matrix G.edgeFinset V R[X] := ((G.edgeIncMatrix R)ᵀ).map Polynomial.C
  have hsylv := Matrix.pow_mul_det_smul_one_sub_mul_comm A B (Polynomial.X + Polynomial.C (2 : R))
  have hBA :
      (Polynomial.X + Polynomial.C (2 : R)) • (1 : Matrix G.edgeFinset G.edgeFinset R[X]) -
          B * A =
        (G.lineGraph.adjMatrix R).charmatrix.reindex
          G.edgeFinsetEquivEdgeSet.symm G.edgeFinsetEquivEdgeSet.symm := by
    have hmul : B * A = ((G.edgeIncMatrix R)ᵀ * G.edgeIncMatrix R).map Polynomial.C := by
      refine Matrix.ext fun e₁ e₂ ↦ ?_
      simp [A, B, Matrix.mul_apply, apply_ite Polynomial.C]
    rw [hmul, G.transpose_edgeIncMatrix_mul_self R]
    refine Matrix.ext fun e₁ e₂ ↦ ?_
    by_cases he : e₁ = e₂
    · subst he
      simp [Matrix.charmatrix_apply_eq]
    · simp [Matrix.charmatrix_apply_ne, he]
  have hAB :
      (Polynomial.X + Polynomial.C (2 : R)) • (1 : Matrix V V R[X]) - A * B =
        (G.adjMatrix R + ((r : R) - 2) • (1 : Matrix V V R)).charmatrix := by
    have hmul : A * B = (G.edgeIncMatrix R * (G.edgeIncMatrix R)ᵀ).map Polynomial.C := by
      refine Matrix.ext fun u v ↦ ?_
      simp [A, B, Matrix.mul_apply, apply_ite Polynomial.C]
    rw [hmul, hG.edgeIncMatrix_mul_transpose_eq_adjMatrix_add R]
    refine Matrix.ext fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.map_apply,
        Matrix.add_apply, Matrix.charmatrix_apply_eq, smul_eq_mul, mul_one, map_add, map_sub,
        map_natCast, map_ofNat]
      ring
    · simp [Matrix.charmatrix_apply_ne, huv]
  rw [hBA, hAB, Matrix.det_reindex_self, Fintype.card_congr G.edgeFinsetEquivEdgeSet] at hsylv
  simpa only [Matrix.charpoly] using hsylv

/-- Characteristic polynomial of `G.lineGraph` for an `r`-regular graph `G` with
`card V ≤ card E(G)` over any commutative ring `R`. -/
theorem IsRegularOfDegree.charpoly_lineGraph {G : SimpleGraph V} [Fintype G.edgeSet]
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) [DecidableRel G.lineGraph.Adj]
    (R : Type*) [CommRing R] (hle : Fintype.card V ≤ Fintype.card G.edgeSet) :
    (G.lineGraph.adjMatrix R).charpoly =
      (G.adjMatrix R + ((r : R) - 2) • (1 : Matrix V V R)).charpoly *
        (Polynomial.X + Polynomial.C (2 : R)) ^ (Fintype.card G.edgeSet - Fintype.card V) := by
  have hpow := hG.pow_mul_charpoly_lineGraph R
  rw [← Nat.add_sub_cancel' hle, pow_add, mul_assoc] at hpow
  have hreg := ((Polynomial.monic_X_add_C (2 : R)).pow (Fintype.card V)).isRegular.left hpow
  rw [hreg, mul_comm]

/-- Adjacency spectrum multiset of the line graph of an `r`-regular graph `G` with
`card V ≤ card E(G)` in terms of the characteristic roots of `A(G) + (r - 2) • 1` and `-2` with
multiplicity `card E(G) - card V`. -/
theorem IsRegularOfDegree.spectrumMultiset_lineGraph {G : SimpleGraph V} [Fintype G.edgeSet]
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) [DecidableRel G.lineGraph.Adj]
    (hle : Fintype.card V ≤ Fintype.card G.edgeSet) :
    G.lineGraph.spectrumMultiset =
      (G.adjMatrix ℝ + ((r : ℝ) - 2) • (1 : Matrix V V ℝ)).charpoly.roots +
        Multiset.replicate (Fintype.card G.edgeSet - Fintype.card V) (-2) := by
  have hne₁ : (G.adjMatrix ℝ + ((r : ℝ) - 2) • (1 : Matrix V V ℝ)).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have hne₂ :
      (Polynomial.X + Polynomial.C (2 : ℝ)) ^ (Fintype.card G.edgeSet - Fintype.card V) ≠ 0 :=
    ((Polynomial.monic_X_add_C (2 : ℝ)).pow _).ne_zero
  have hX2 : Polynomial.X + Polynomial.C (2 : ℝ) = Polynomial.X - Polynomial.C (-2 : ℝ) := by
    simp [sub_neg_eq_add]
  rw [spectrumMultiset_def, hG.charpoly_lineGraph ℝ hle,
    Polynomial.roots_mul (mul_ne_zero hne₁ hne₂), hX2, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

/-- Adjacency spectrum multiset of the line graph of an `r`-regular graph `G` with
`card V ≤ card E(G)` expressed directly in terms of `G.adjEigenvalues i + r - 2`. -/
theorem IsRegularOfDegree.spectrumMultiset_lineGraph_eq_map_adjEigenvalues {G : SimpleGraph V}
    [Fintype G.edgeSet] [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r)
    [DecidableRel G.lineGraph.Adj] (hle : Fintype.card V ≤ Fintype.card G.edgeSet) :
    G.lineGraph.spectrumMultiset =
      Multiset.map (fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i + (r : ℝ) - 2)
        Finset.univ.val +
        Multiset.replicate (Fintype.card G.edgeSet - Fintype.card V) (-2) := by
  have hchar :
      (G.adjMatrix ℝ + ((r : ℝ) - 2) • (1 : Matrix V V ℝ)).charpoly =
        ∏ i : Fin (Fintype.card V),
          (Polynomial.X - Polynomial.C (G.adjEigenvalues i + (r : ℝ) - 2)) := by
    refine Polynomial.funext fun x ↦ ?_
    rw [eval_charpoly_eq_det_sub, Polynomial.eval_prod]
    have hshift :
        x • (1 : Matrix V V ℝ) - (G.adjMatrix ℝ + ((r : ℝ) - 2) • (1 : Matrix V V ℝ)) =
          (x - ((r : ℝ) - 2)) • (1 : Matrix V V ℝ) - G.adjMatrix ℝ := by
      ext u v
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hshift, G.det_sub_adjMatrix_eq_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  rw [hG.spectrumMultiset_lineGraph hle, hchar,
    Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C]
  simp

/-- Adjacency spectrum multiset of the line graph of an `r`-regular graph `G` with
`card V ≤ card E(G)` in terms of the characteristic roots of `2 * (r - 1) • 1 - L(G)` and `-2`
with multiplicity `card E(G) - card V`. -/
theorem IsRegularOfDegree.spectrumMultiset_lineGraph_lapMatrix {G : SimpleGraph V}
    [Fintype G.edgeSet] [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r)
    [DecidableRel G.lineGraph.Adj] (hle : Fintype.card V ≤ Fintype.card G.edgeSet) :
    G.lineGraph.spectrumMultiset =
      ((2 * ((r : ℝ) - 1)) • (1 : Matrix V V ℝ) - G.lapMatrix ℝ).charpoly.roots +
        Multiset.replicate (Fintype.card G.edgeSet - Fintype.card V) (-2) := by
  have hmat :
      G.adjMatrix ℝ + ((r : ℝ) - 2) • (1 : Matrix V V ℝ) =
        (2 * ((r : ℝ) - 1)) • (1 : Matrix V V ℝ) - G.lapMatrix ℝ := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply_eq, adjMatrix_apply,
        SimpleGraph.irrefl, ↓reduceIte, hG.degree_eq u, smul_eq_mul, mul_one]
      ring
    · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, huv]
  rw [hG.spectrumMultiset_lineGraph hle, hmat]

/-- Adjacency spectrum multiset of the line graph of an `r`-regular graph `G` with
`card V ≤ card E(G)` expressed directly in terms of `2 * (r - 1) - G.lapEigenvaluesAsc i`. -/
theorem IsRegularOfDegree.spectrumMultiset_lineGraph_eq_map_lapEigenvaluesAsc
    {G : SimpleGraph V} [Fintype G.edgeSet] [DecidableRel G.Adj] {r : ℕ}
    (hG : G.IsRegularOfDegree r) [DecidableRel G.lineGraph.Adj]
    (hle : Fintype.card V ≤ Fintype.card G.edgeSet) :
    G.lineGraph.spectrumMultiset =
      Multiset.map (fun i : Fin (Fintype.card V) ↦ 2 * ((r : ℝ) - 1) - G.lapEigenvaluesAsc i)
        Finset.univ.val +
        Multiset.replicate (Fintype.card G.edgeSet - Fintype.card V) (-2) := by
  rw [hG.spectrumMultiset_lineGraph_eq_map_adjEigenvalues hle]
  congr 1
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  rw [hG.lapEigenvaluesAsc_eq_sub_adjEigenvalues i]
  ring

end LineGraphSpectrum

section Witnesses

open scoped LineGraphSpectrum

private def cycleFourIsoK22 : cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toEquiv :=
    { toFun := fun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1
      invFun := fun | .inl 0 => 0 | .inr 0 => 1 | .inl 1 => 2 | .inr 1 => 3
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by rintro (i | i) <;> fin_cases i <;> rfl }
  map_rel_iff' := by intro a b; fin_cases a <;> fin_cases b <;> decide

private lemma completeGraph_fin_three_reg : (completeGraph (Fin 3)).IsRegularOfDegree 2 :=
  fun v ↦ by fin_cases v <;> decide

private lemma card_edgeSet_completeGraph_fin_three :
    Fintype.card (completeGraph (Fin 3)).edgeSet = 3 := by
  rw [← Fintype.card_congr (completeGraph (Fin 3)).edgeFinsetEquivEdgeSet, Fintype.card_coe]
  decide

private lemma cycleGraph_four_reg : (cycleGraph 4).IsRegularOfDegree 2 :=
  fun v ↦ by fin_cases v <;> decide

private lemma card_edgeSet_cycleGraph_four :
    Fintype.card (cycleGraph 4).edgeSet = 4 := by
  rw [← Fintype.card_congr (cycleGraph 4).edgeFinsetEquivEdgeSet, Fintype.card_coe]
  decide

private lemma completeGraph_fin_four_reg : (completeGraph (Fin 4)).IsRegularOfDegree 3 :=
  fun v ↦ by fin_cases v <;> decide

private lemma card_edgeSet_completeGraph_fin_four :
    Fintype.card (completeGraph (Fin 4)).edgeSet = 6 := by
  rw [← Fintype.card_congr (completeGraph (Fin 4)).edgeFinsetEquivEdgeSet, Fintype.card_coe]
  decide

/-- Every edge in `K_3` (`completeGraph (Fin 3)`) has degree `2` in
`(completeGraph (Fin 3)).lineGraph`. -/
theorem lineGraph_degree_completeGraph_fin_three
    (e : (completeGraph (Fin 3)).edgeSet) :
    (completeGraph (Fin 3)).lineGraph.degree e = 2 := by
  have h := completeGraph_fin_three_reg.lineGraph_degree_add_two e
  omega

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of `L(K_3)` is
`(X - 2) * (X + 1) ^ 2`. -/
theorem charpoly_adjMatrix_lineGraph_completeGraph_fin_three
    (R : Type*) [CommRing R] :
    ((completeGraph (Fin 3)).lineGraph.adjMatrix R).charpoly =
      (Polynomial.X - 2) * (Polynomial.X + 1) ^ 2 := by
  have hle : Fintype.card (Fin 3) ≤ Fintype.card (completeGraph (Fin 3)).edgeSet := by
    rw [Fintype.card_fin, card_edgeSet_completeGraph_fin_three]
  rw [completeGraph_fin_three_reg.charpoly_lineGraph R hle, card_edgeSet_completeGraph_fin_three,
    Fintype.card_fin, Nat.sub_self, pow_zero, mul_one]
  have h22 : (((2 : ℕ) : R) - 2) = 0 := by norm_num
  have hadj : (completeGraph (Fin 3)).adjMatrix R = (⊤ : SimpleGraph (Fin 3)).adjMatrix R := by
    ext i j; simp
  rw [h22, zero_smul, add_zero, hadj]
  exact charpoly_adjMatrix_top_fin_three R

/-- The real adjacency spectrum multiset of `L(K_3)` is `{2, -1, -1}`. -/
theorem spectrumMultiset_lineGraph_completeGraph_fin_three :
    (completeGraph (Fin 3)).lineGraph.spectrumMultiset = {2, -1, -1} := by
  have hpoly :
      ((completeGraph (Fin 3)).lineGraph.adjMatrix ℝ).charpoly =
        (Polynomial.X - Polynomial.C (2 : ℝ)) *
          ((Polynomial.X - Polynomial.C (-1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ))) := by
    rw [charpoly_adjMatrix_lineGraph_completeGraph_fin_three ℝ]
    simp only [map_ofNat, map_neg, map_one]
    ring
  rw [spectrumMultiset_def, hpoly,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))),
    Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

/-- Every edge in `C_4` (`cycleGraph 4`) has degree `2` in `(cycleGraph 4).lineGraph`. -/
theorem lineGraph_degree_cycleGraph_four
    (e : (cycleGraph 4).edgeSet) :
    (cycleGraph 4).lineGraph.degree e = 2 := by
  have h := cycleGraph_four_reg.lineGraph_degree_add_two e
  omega

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of `L(C_4)` is
`(X - 2) * X ^ 2 * (X + 2)`. -/
theorem charpoly_adjMatrix_lineGraph_cycleGraph_four
    (R : Type*) [CommRing R] :
    ((cycleGraph 4).lineGraph.adjMatrix R).charpoly =
      (Polynomial.X - 2) * Polynomial.X ^ 2 * (Polynomial.X + 2) := by
  have hle : Fintype.card (Fin 4) ≤ Fintype.card (cycleGraph 4).edgeSet := by
    rw [Fintype.card_fin, card_edgeSet_cycleGraph_four]
  rw [cycleGraph_four_reg.charpoly_lineGraph R hle, card_edgeSet_cycleGraph_four,
    Fintype.card_fin, Nat.sub_self, pow_zero, mul_one]
  norm_num
  have hc4Z :
      ((cycleGraph 4).adjMatrix ℤ).charpoly =
        Polynomial.X ^ 2 * (Polynomial.X ^ 2 - Polynomial.C 4) := by
    rw [cycleFourIsoK22.charpoly_adjMatrix_eq ℤ,
      charpoly_adjMatrix_completeBipartiteGraph_int (by omega) (by omega),
      show (2 + 2 - 2 : ℕ) = 2 by rfl, show ((2 * 2 : ℕ) : ℤ) = 4 by rfl]
  have hmap : ((cycleGraph 4).adjMatrix ℤ).charpoly.map (Int.castRingHom R) =
      ((cycleGraph 4).adjMatrix R).charpoly := by
    rw [← Matrix.charpoly_map]
    congr 1
    ext i j
    simp [adjMatrix_apply]
  have hc4R := congrArg (Polynomial.map (Int.castRingHom R)) hc4Z
  rw [hmap] at hc4R
  rw [hc4R]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  rw [map_ofNat, map_ofNat]
  ring

/-- The real adjacency spectrum multiset of `L(C_4)` is `{2, 0, 0, -2}`. -/
theorem spectrumMultiset_lineGraph_cycleGraph_four :
    (cycleGraph 4).lineGraph.spectrumMultiset = {2, 0, 0, -2} := by
  have hpoly :
      ((cycleGraph 4).lineGraph.adjMatrix ℝ).charpoly =
        (Polynomial.X - Polynomial.C (2 : ℝ)) *
          ((Polynomial.X * Polynomial.X) * (Polynomial.X - Polynomial.C (-2 : ℝ))) := by
    rw [charpoly_adjMatrix_lineGraph_cycleGraph_four ℝ]
    simp only [map_ofNat, map_neg]
    ring
  rw [spectrumMultiset_def, hpoly,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero Polynomial.X_ne_zero)
        (Polynomial.X_sub_C_ne_zero _))),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero Polynomial.X_ne_zero)
      (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_mul (mul_ne_zero Polynomial.X_ne_zero Polynomial.X_ne_zero),
    Polynomial.roots_X_sub_C, Polynomial.roots_X, Polynomial.roots_X_sub_C]
  rfl

/-- Every edge in `K_4` (`completeGraph (Fin 4)`) has degree `4` in
`(completeGraph (Fin 4)).lineGraph`. -/
theorem lineGraph_degree_completeGraph_fin_four
    (e : (completeGraph (Fin 4)).edgeSet) :
    (completeGraph (Fin 4)).lineGraph.degree e = 4 := by
  have h := completeGraph_fin_four_reg.lineGraph_degree_add_two e
  omega

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of `L(K_4)` is
`(X - 4) * X ^ 3 * (X + 2) ^ 2`. -/
theorem charpoly_adjMatrix_lineGraph_completeGraph_fin_four
    (R : Type*) [CommRing R] :
    ((completeGraph (Fin 4)).lineGraph.adjMatrix R).charpoly =
      (Polynomial.X - 4) * Polynomial.X ^ 3 * (Polynomial.X + 2) ^ 2 := by
  have hle : Fintype.card (Fin 4) ≤ Fintype.card (completeGraph (Fin 4)).edgeSet := by
    rw [Fintype.card_fin, card_edgeSet_completeGraph_fin_four]
    norm_num
  rw [completeGraph_fin_four_reg.charpoly_lineGraph R hle, card_edgeSet_completeGraph_fin_four,
    Fintype.card_fin]
  have h32 : (((3 : ℕ) : R) - 2) = 1 := by norm_num
  have hJ :
      (completeGraph (Fin 4)).adjMatrix R + (1 : Matrix (Fin 4) (Fin 4) R) =
        Matrix.of fun _ _ ↦ (1 : R) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hcharJ :
      (Matrix.of fun (_ _ : Fin 4) ↦ (1 : R)).charpoly =
        Polynomial.X ^ 3 * (Polynomial.X - 4) := by
    let A : Matrix (Fin 4) Unit R[X] := Matrix.of fun _ _ ↦ 1
    let B : Matrix Unit (Fin 4) R[X] := Matrix.of fun _ _ ↦ 1
    have hsylv := Matrix.pow_mul_det_smul_one_sub_mul_comm A B Polynomial.X
    have hAB :
        (Polynomial.X : R[X]) • (1 : Matrix (Fin 4) (Fin 4) R[X]) - A * B =
          (Matrix.of fun (_ _ : Fin 4) ↦ (1 : R)).charmatrix := by
      ext i j
      have hmul : (A * B) i j = 1 := by simp [A, B, Matrix.mul_apply]
      by_cases hij : i = j
      · subst hij; simp [hmul, Matrix.charmatrix_apply_eq]
      · simp [hmul, Matrix.charmatrix_apply_ne, hij]
    have hBA :
        (Polynomial.X : R[X]) • (1 : Matrix Unit Unit R[X]) - B * A =
          Matrix.of fun _ _ ↦ (Polynomial.X - 4 : R[X]) := by
      ext ⟨⟩ ⟨⟩
      have hmul : (B * A) () () = (4 : R[X]) := by
        simp [A, B, Matrix.mul_apply]
      simp [hmul]
    rw [hAB, hBA, Fintype.card_fin, Fintype.card_unit, pow_one, Matrix.det_unique] at hsylv
    change Polynomial.X ^ 4 * (Polynomial.X - 4) =
        Polynomial.X * (Matrix.of fun (_ _ : Fin 4) ↦ (1 : R)).charpoly at hsylv
    rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one, mul_assoc] at hsylv
    exact ((Polynomial.monic_X (R := R)).isRegular.left hsylv).symm
  rw [h32, one_smul, hJ, hcharJ]
  simp only [map_ofNat]
  ring

/-- The real adjacency spectrum multiset of `L(K_4)` is `{4, 0, 0, 0, -2, -2}`. -/
theorem spectrumMultiset_lineGraph_completeGraph_fin_four :
    (completeGraph (Fin 4)).lineGraph.spectrumMultiset = {4, 0, 0, 0, -2, -2} := by
  have hpoly :
      ((completeGraph (Fin 4)).lineGraph.adjMatrix ℝ).charpoly =
        (Polynomial.X - Polynomial.C (4 : ℝ)) *
          ((Polynomial.X ^ 3) * (Polynomial.X - Polynomial.C (-2 : ℝ)) ^ 2) := by
    rw [charpoly_adjMatrix_lineGraph_completeGraph_fin_four ℝ]
    simp only [map_ofNat, map_neg]
    ring
  rw [spectrumMultiset_def, hpoly,
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
      (mul_ne_zero (pow_ne_zero 3 Polynomial.X_ne_zero)
        (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _)))),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero 3 Polynomial.X_ne_zero)
      (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _))),
    Polynomial.roots_X_sub_C, Polynomial.roots_pow, Polynomial.roots_X,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C]
  rfl

end Witnesses

end SimpleGraph
