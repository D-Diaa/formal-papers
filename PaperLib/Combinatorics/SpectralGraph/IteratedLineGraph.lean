module

public import PaperLib.Combinatorics.SpectralGraph.SubdivisionGraph
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum

/-!
# Spectra and Energy of Line Graphs and Iterated Line Graphs

This module develops the spectral theory of line graphs `SimpleGraph.lineGraph` and iterated line
graphs `SimpleGraph.iteratedLineGraph` of simple graphs (Sachs 1967; Cvetković–Doob–Sachs 1980;
Ramane–Walikar 2004):

1. **Decidability, edge Gram identity, and degrees**: decidability of adjacency in `G.lineGraph`
   from `[DecidableEq V]`, the edge Gram identity
   `(G.vertexEdgeIncMatrix R)ᵀ * G.vertexEdgeIncMatrix R = G.lineGraph.adjMatrix R + 2 • 1` over
   arbitrary semirings, the edge degree formula `G.degree u + G.degree w - 2`, and
   `(2 * r - 2)`-regularity and edge count `G.edgeFinset.card * (r - 1)` for `r`-regular graphs.
2. **Sachs' theorem, minimum eigenvalue `-2`, and single-step line graph energy**: universal lower
   bound `-2 ≤ G.lineGraph.adjEigenvalues i` for arbitrary finite simple graphs, Sachs' polynomial
   identity `(X + 2) ^ |V| * χ(L(G); X) = (X + 2) ^ |E(G)| * χ(G; X + 2 - r)` for all `r : ℕ`,
   the cancelled and real-factored forms for `2 ≤ r`, the energy formula
   `G.lineGraph.energy = 2 * |V| * (r - 2)` when `2 ≤ r` and `2 - r ≤ G.adjEigenvalues i`, and
   cospectrality equivalence across `G ↦ G.lineGraph` for `r`-regular graphs of equal order.
3. **Iterated line graphs and the Ramane–Walikar theorem**: `SimpleGraph.IteratedLineVerts`,
   `SimpleGraph.iteratedLineGraph`, `SimpleGraph.iteratedLineDegree`, canonical graph isomorphisms,
   preservation of regularity, vertex counts, and cospectrality/non-cospectrality for all `k : ℕ`,
   spectral and energy invariance for `2`-regular graphs, and the Ramane–Walikar theorem that
   `(G₁.iteratedLineGraph k).energy = (G₂.iteratedLineGraph k).energy` for all `2 ≤ k` whenever
   `G₁` and `G₂` are `r`-regular (`3 ≤ r`) on the same number of vertices.
4. **Concrete witnesses**: `L(K₃)` has energy `4`, `L(K₄)` has energy `8` via the single-step
   formula, and `L(K₃,₃)` has characteristic polynomial `(X + 2) ^ 4 * (X - 1) ^ 4 * (X - 4)` and
   energy `16 ≠ 12`, demonstrating sharpness of the `2 - r ≤ λ_i(G)` threshold at `k = 1`.

## Main declarations

- **Line graph Gram identity & combinatorics**: `SimpleGraph.instDecidableRelLineGraphAdj`,
  `SimpleGraph.vertexEdgeIncMatrix_transpose_mul`, `SimpleGraph.degree_lineGraph`,
  `SimpleGraph.IsRegularOfDegree.lineGraph`,
  `SimpleGraph.card_edgeFinset_lineGraph_of_isRegularOfDegree`.
- **Sachs' theorem, `-2` bound & single-step energy**:
  `SimpleGraph.neg_two_le_adjEigenvalues_lineGraph`,
  `SimpleGraph.IsRegularOfDegree.X_add_two_pow_mul_charpoly_lineGraph`,
  `SimpleGraph.IsRegularOfDegree.charpoly_lineGraph_of_two_le`,
  `SimpleGraph.IsRegularOfDegree.charpoly_lineGraph_real`,
  `SimpleGraph.IsRegularOfDegree.energy_lineGraph_of_two_sub_le`,
  `SimpleGraph.not_exists_nonCospectral_of_isRegularOfDegree_le_one`,
  `SimpleGraph.areCospectral_lineGraph_iff_of_isRegularOfDegree`.
- **Iterated line graphs & Ramane–Walikar theorem**: `SimpleGraph.IteratedLineVerts`,
  `SimpleGraph.iteratedLineGraph`, `SimpleGraph.iteratedLineGraphZeroIso`,
  `SimpleGraph.iteratedLineGraphSuccIso`, `SimpleGraph.Iso.iteratedLineGraph`,
  `SimpleGraph.iteratedLineDegree`, `SimpleGraph.IsRegularOfDegree.iteratedLineGraph`,
  `SimpleGraph.card_iteratedLineVerts_eq_of_isRegularOfDegree`,
  `SimpleGraph.areCospectral_iteratedLineGraph_iff_of_isRegularOfDegree`,
  `SimpleGraph.not_areCospectral_iteratedLineGraph_of_isRegularOfDegree`,
  `SimpleGraph.isEmpty_iso_iteratedLineGraph_of_isRegularOfDegree`,
  `SimpleGraph.charpoly_iteratedLineGraph_of_isRegularOfDegree_two`,
  `SimpleGraph.energy_iteratedLineGraph_of_isRegularOfDegree_two`,
  `SimpleGraph.energy_iteratedLineGraph_of_three_le_of_two_le`,
  `SimpleGraph.energy_iteratedLineGraph_eq_of_isRegularOfDegree`.
- **Concrete witnesses**: `SimpleGraph.energy_lineGraph_completeGraph_fin_three`,
  `SimpleGraph.energy_lineGraph_completeGraph_fin_four`,
  `SimpleGraph.charpoly_lineGraph_completeBipartiteGraph_three_three`,
  `SimpleGraph.energy_lineGraph_completeBipartiteGraph_three_three`.
-/

public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Decidability, Edge Gram Identity, and Degrees -/

section LineGraphGramAndBasic

variable {V : Type*}

/-- Decidability of adjacency in `G.lineGraph` from decidable vertex equality on `V`. -/
scoped instance instDecidableRelLineGraphAdj (G : SimpleGraph V) [DecidableEq V] :
    DecidableRel G.lineGraph.Adj := fun e₁ e₂ ↦ by
  let shareBool : Bool :=
    Sym2.lift
      ⟨fun u w ↦ decide (u ∈ (e₂ : Sym2 V) ∨ w ∈ (e₂ : Sym2 V)),
        fun u w ↦ by simp only [or_comm]⟩
      (e₁ : Sym2 V)
  refine decidable_of_iff (e₁ ≠ e₂ ∧ shareBool = true) ?_
  rw [lineGraph_adj_iff_exists]
  refine and_congr_right' ?_
  rcases e₁ with ⟨s₁, hs₁⟩
  induction s₁ using Sym2.ind with
  | _ u w =>
    simp only [shareBool, Sym2.lift_mk, decide_eq_true_eq]
    constructor
    · rintro (hu | hw)
      · exact ⟨u, Sym2.mem_mk_left u w, hu⟩
      · exact ⟨w, Sym2.mem_mk_right u w, hw⟩
    · rintro ⟨v, hv₁, hv₂⟩
      rcases Sym2.mem_iff.mp hv₁ with rfl | rfl
      · exact Or.inl hv₂
      · exact Or.inr hv₂

private lemma sym2_eq_of_mem_of_ne {s₁ s₂ : Sym2 V} {x y : V} (hxy : x ≠ y)
    (hx₁ : x ∈ s₁) (hy₁ : y ∈ s₁) (hx₂ : x ∈ s₂) (hy₂ : y ∈ s₂) : s₁ = s₂ := by
  have hmk : ∀ {s : Sym2 V}, x ∈ s → y ∈ s → s(x, y) = s := by
    intro s hx hy
    induction s using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hy with rfl | rfl
      · exact (hxy rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hxy rfl).elim
  exact (hmk hx₁ hy₁).symm.trans (hmk hx₂ hy₂)

/-- Edge Gram identity for the vertex-edge incidence matrix: over any semiring `R`,
`(G.vertexEdgeIncMatrix R)ᵀ * G.vertexEdgeIncMatrix R = G.lineGraph.adjMatrix R + (2 : R) • 1`. -/
theorem vertexEdgeIncMatrix_transpose_mul (G : SimpleGraph V) (R : Type*) [Semiring R]
    [Fintype V] [DecidableEq V] :
    (G.vertexEdgeIncMatrix R)ᵀ * G.vertexEdgeIncMatrix R =
      G.lineGraph.adjMatrix R + (2 : R) • 1 := by
  ext e₁ e₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, adjMatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hmul : ∀ v : V, G.vertexEdgeIncMatrix R v e₁ * G.vertexEdgeIncMatrix R v e₂ =
      if v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V) then (1 : R) else 0 := by
    intro v
    simp only [vertexEdgeIncMatrix_apply]
    by_cases h1 : v ∈ (e₁ : Sym2 V) <;> by_cases h2 : v ∈ (e₂ : Sym2 V) <;> simp [h1, h2]
  simp_rw [hmul]
  by_cases h : e₁ = e₂
  · subst h
    have hdiag : (∑ v : V, if v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₁ : Sym2 V) then (1 : R) else 0) =
        ∑ v : V, G.vertexEdgeIncMatrix R v e₁ := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [vertexEdgeIncMatrix_apply]
    rw [hdiag, G.sum_vertexEdgeIncMatrix_col R e₁]
    simp
  · simp only [h, ite_false, mul_zero, add_zero]
    by_cases hadj : G.lineGraph.Adj e₁ e₂
    · simp only [hadj, ite_true]
      obtain ⟨_, v₀, hv₀₁, hv₀₂⟩ := lineGraph_adj_iff_exists.mp hadj
      have hfilter : (Finset.univ.filter fun v : V ↦ v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) =
          {v₀} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨hv₁, hv₂⟩ ↦ ?_, fun hv ↦ hv ▸ ⟨hv₀₁, hv₀₂⟩⟩
        by_contra hne
        exact h (Subtype.ext (sym2_eq_of_mem_of_ne hne hv₁ hv₀₁ hv₂ hv₀₂))
      rw [Finset.sum_boole, hfilter, Finset.card_singleton, Nat.cast_one]
    · simp only [hadj, ite_false]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [ite_eq_right_iff]
      intro hv
      exact (hadj (lineGraph_adj_iff_exists.mpr ⟨h, v, hv.1, hv.2⟩)).elim

/-- For any edge `s(u, w)` of `G` (`G.Adj u w`), its degree in `G.lineGraph` equals
`G.degree u + G.degree w - 2`. -/
theorem degree_lineGraph (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {u w : V} (h : G.Adj u w) :
    G.lineGraph.degree ⟨s(u, w), G.mem_edgeSet.mpr h⟩ = G.degree u + G.degree w - 2 := by
  let e : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr h⟩
  have hgram := congrArg (fun M : Matrix G.edgeSet G.edgeSet ℕ ↦ ∑ e' : G.edgeSet, M e e')
    (G.vertexEdgeIncMatrix_transpose_mul ℕ)
  have hrhs : (∑ e' : G.edgeSet, (G.lineGraph.adjMatrix ℕ + (2 : ℕ) • 1) e e') =
      G.lineGraph.degree e + 2 := by
    simp only [Matrix.add_apply, Finset.sum_add_distrib, adjMatrix_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    have hdeg := G.lineGraph.degree_eq_sum_if_adj (R := ℕ) e
    rw [Nat.cast_id] at hdeg
    rw [← hdeg]
    simp
  have hlhs : (∑ e' : G.edgeSet, ((G.vertexEdgeIncMatrix ℕ)ᵀ * G.vertexEdgeIncMatrix ℕ) e e') =
      G.degree u + G.degree w := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    have hinner : ∀ v : V,
        (∑ e' : G.edgeSet, G.vertexEdgeIncMatrix ℕ v e * G.vertexEdgeIncMatrix ℕ v e') =
          if v ∈ s(u, w) then G.degree v else 0 := by
      intro v
      rw [← Finset.mul_sum, G.sum_vertexEdgeIncMatrix_row ℕ v]
      simp [e, vertexEdgeIncMatrix_apply]
    simp_rw [hinner]
    have hfilter : (Finset.univ.filter fun v : V ↦ v ∈ s(u, w)) = {u, w} := by
      ext v; simp
    rw [← Finset.sum_filter, hfilter, Finset.sum_pair h.ne]
  rw [hlhs, hrhs] at hgram
  dsimp only [e] at hgram
  omega

/-- If `G` is `r`-regular, then `G.lineGraph` is `(2 * r - 2)`-regular. -/
theorem IsRegularOfDegree.lineGraph {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) :
    G.lineGraph.IsRegularOfDegree (2 * r - 2) := by
  rintro ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u w =>
    rw [G.degree_lineGraph (G.mem_edgeSet.mp hs), hG.degree_eq u, hG.degree_eq w]
    omega

/-- If `G` is `r`-regular, then `G.lineGraph` has `G.edgeFinset.card * (r - 1)` edges. -/
theorem card_edgeFinset_lineGraph_of_isRegularOfDegree {G : SimpleGraph V} [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) :
    G.lineGraph.edgeFinset.card = G.edgeFinset.card * (r - 1) := by
  have hshake := G.lineGraph.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ e : G.edgeSet, G.lineGraph.degree e = Fintype.card G.edgeSet * (2 * r - 2) := by
    simp [hG.lineGraph.degree_eq]
  have hcard : Fintype.card G.edgeSet = G.edgeFinset.card := by
    rw [edgeFinset, Set.toFinset_card]
  rw [hdeg, hcard] at hshake
  have hr2 : 2 * r - 2 = 2 * (r - 1) := by omega
  rw [hr2, ← mul_assoc, mul_comm G.edgeFinset.card 2, mul_assoc] at hshake
  exact (Nat.mul_left_cancel two_pos hshake).symm

end LineGraphGramAndBasic

/-! ### 2. Sachs' Theorem, Minimum Eigenvalue `-2`, and Single-Step Line Graph Energy -/

section SachsAndLineGraphEnergy

private lemma charpoly_comp_of_charmatrix_map {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] (A : Matrix m m R) (p : R[X]) :
    A.charpoly.comp p = (p • (1 : Matrix m m R[X]) - A.map Polynomial.C).det := by
  let φ : R[X] →+* R[X] := Polynomial.eval₂RingHom Polynomial.C p
  have hcomp : A.charpoly.comp p = φ A.charpoly := rfl
  rw [hcomp, Matrix.charpoly, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [φ, Matrix.charmatrix_apply_eq]
  · simp [φ, Matrix.charmatrix_apply_ne, hij]

private lemma charpoly_add_smul_one {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (A : Matrix m m R) (c : R) :
    (A + c • (1 : Matrix m m R)).charpoly = A.charpoly.comp (Polynomial.X - Polynomial.C c) := by
  rw [charpoly_comp_of_charmatrix_map, Matrix.charpoly]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix_apply_eq]; ring
  · simp [Matrix.charmatrix_apply_ne, hij]

private lemma nonneg_of_mem_roots_charpoly_self_mul_transpose {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] (C : Matrix m n ℝ) {μ : ℝ} (hμ : μ ∈ (C * Cᵀ).charpoly.roots) :
    0 ≤ μ := by
  have heval : (C * Cᵀ).charpoly.eval μ = 0 :=
    Polynomial.IsRoot.eq_zero (Polynomial.mem_roots'.mp hμ).2
  rw [Matrix.eval_charpoly] at heval
  obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr heval
  have hscalar : Matrix.scalar m μ *ᵥ x = μ • x := by
    ext i; simp [Matrix.scalar_apply]
  rw [Matrix.sub_mulVec, hscalar, sub_eq_zero] at hx0
  have hdot : (Cᵀ *ᵥ x) ⬝ᵥ (Cᵀ *ᵥ x) = μ * (x ⬝ᵥ x) := by
    calc (Cᵀ *ᵥ x) ⬝ᵥ (Cᵀ *ᵥ x)
        = (x ᵥ* C) ⬝ᵥ (Cᵀ *ᵥ x) :=
            congrFun (congrArg dotProduct (Matrix.mulVec_transpose C x)) (Cᵀ *ᵥ x)
      _ = x ⬝ᵥ (C *ᵥ (Cᵀ *ᵥ x)) := (Matrix.dotProduct_mulVec x C (Cᵀ *ᵥ x)).symm
      _ = x ⬝ᵥ ((C * Cᵀ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ (μ • x) := by rw [← hx0]
      _ = μ * (x ⬝ᵥ x) := by simp [dotProduct_smul]
  have hnn : 0 ≤ (Cᵀ *ᵥ x) ⬝ᵥ (Cᵀ *ᵥ x) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hxpos : 0 < x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx_ne
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  exact nonneg_of_mul_nonneg_left (hdot ▸ hnn) hxpos

private lemma two_mul_card_edgeSet_eq_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) :
    2 * Fintype.card G.edgeSet = Fintype.card V * r := by
  classical
  have hshake := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, G.degree v = Fintype.card V * r := by
    simp [hG.degree_eq]
  have hcard : Fintype.card G.edgeSet = G.edgeFinset.card := by
    rw [edgeFinset, Set.toFinset_card]
  omega

private lemma card_le_card_edgeSet_of_isRegularOfDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r) :
    Fintype.card V ≤ Fintype.card G.edgeSet := by
  have h2 := two_mul_card_edgeSet_eq_of_isRegularOfDegree hG
  have hmul : Fintype.card V * 2 ≤ Fintype.card V * r := Nat.mul_le_mul_left _ hr
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every real adjacency eigenvalue of a line graph `G.lineGraph` is at least `-2`. -/
theorem neg_two_le_adjEigenvalues_lineGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card G.edgeSet)) :
    -2 ≤ G.lineGraph.adjEigenvalues i := by
  have hp : (G.lineGraph.adjMatrix ℝ + (2 : ℝ) • 1).charpoly =
      ∏ j : Fin (Fintype.card G.edgeSet),
        (Polynomial.X - Polynomial.C (G.lineGraph.adjEigenvalues j + 2)) := by
    rw [charpoly_add_smul_one, G.lineGraph.charpoly_adjMatrix_real_eq_prod, Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add, map_ofNat]
    ring
  have hne : (G.lineGraph.adjMatrix ℝ + (2 : ℝ) • 1).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  have heval :
      (G.lineGraph.adjMatrix ℝ + (2 : ℝ) • 1).charpoly.eval
        (G.lineGraph.adjEigenvalues i + 2) = 0 := by
    rw [hp, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hmem : G.lineGraph.adjEigenvalues i + 2 ∈
      (((G.vertexEdgeIncMatrix ℝ)ᵀ * ((G.vertexEdgeIncMatrix ℝ)ᵀ)ᵀ).charpoly).roots := by
    rw [Matrix.transpose_transpose, G.vertexEdgeIncMatrix_transpose_mul ℝ]
    exact (Polynomial.mem_roots hne).mpr heval
  have hnn := nonneg_of_mem_roots_charpoly_self_mul_transpose (G.vertexEdgeIncMatrix ℝ)ᵀ hmem
  linarith

/-- **Sachs' polynomial identity** (Sachs 1967, unrestricted degree `r : ℕ`): for any `r`-regular
finite simple graph `G` and commutative ring `R`,
`(X + 2) ^ |V| * χ(L(G); X) = (X + 2) ^ |E(G)| * χ(G; X + 2 - r)`. -/
theorem IsRegularOfDegree.X_add_two_pow_mul_charpoly_lineGraph {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) (R : Type*) [CommRing R] :
    (Polynomial.X + 2) ^ Fintype.card V * (G.lineGraph.adjMatrix R).charpoly =
      (Polynomial.X + 2) ^ Fintype.card G.edgeSet *
        ((G.adjMatrix R).charpoly).comp (Polynomial.X + 2 - Polynomial.C (r : R)) := by
  have hcomm := Matrix.charpoly_mul_comm' (G.vertexEdgeIncMatrix R)ᵀ (G.vertexEdgeIncMatrix R)
  rw [G.vertexEdgeIncMatrix_transpose_mul R, hG.vertexEdgeIncMatrix_mul_transpose R,
    charpoly_add_smul_one, charpoly_add_smul_one] at hcomm
  have hcomp := congrArg (fun p : R[X] ↦ p.comp (Polynomial.X + 2)) hcomm
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.comp_assoc] at hcomp
  have hx2 : (Polynomial.X - Polynomial.C (2 : R)).comp (Polynomial.X + 2) = Polynomial.X := by
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [map_ofNat]
    ring
  have hxr : (Polynomial.X - Polynomial.C (r : R)).comp (Polynomial.X + 2) =
      Polynomial.X + 2 - Polynomial.C (r : R) := by
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  rw [hx2, Polynomial.comp_X, hxr] at hcomp
  exact hcomp

/-- **Sachs' Theorem** (Sachs 1967): for any `r`-regular finite simple graph `G` with `2 ≤ r` and
commutative ring `R`,
`χ(L(G); X) = (X + 2) ^ (|E(G)| - |V|) * χ(G; X + 2 - r)`. -/
theorem IsRegularOfDegree.charpoly_lineGraph_of_two_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r) (R : Type*) [CommRing R] :
    (G.lineGraph.adjMatrix R).charpoly =
      (Polynomial.X + 2) ^ (Fintype.card G.edgeSet - Fintype.card V) *
        ((G.adjMatrix R).charpoly).comp (Polynomial.X + 2 - Polynomial.C (r : R)) := by
  have hle := card_le_card_edgeSet_of_isRegularOfDegree hG hr
  have hcomm :=
    Matrix.charpoly_mul_comm_of_le (G.vertexEdgeIncMatrix R)ᵀ (G.vertexEdgeIncMatrix R) hle
  rw [G.vertexEdgeIncMatrix_transpose_mul R, hG.vertexEdgeIncMatrix_mul_transpose R,
    charpoly_add_smul_one, charpoly_add_smul_one] at hcomm
  have hcomp := congrArg (fun p : R[X] ↦ p.comp (Polynomial.X + 2)) hcomm
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.comp_assoc] at hcomp
  have hx2 : (Polynomial.X - Polynomial.C (2 : R)).comp (Polynomial.X + 2) = Polynomial.X := by
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [map_ofNat]
    ring
  have hxr : (Polynomial.X - Polynomial.C (r : R)).comp (Polynomial.X + 2) =
      Polynomial.X + 2 - Polynomial.C (r : R) := by
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  rw [hx2, Polynomial.comp_X, hxr] at hcomp
  exact hcomp

/-- Factored real characteristic polynomial of `G.lineGraph` for an `r`-regular graph `G` with
`2 ≤ r` (Sachs 1967). -/
theorem IsRegularOfDegree.charpoly_lineGraph_real {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r) :
    (G.lineGraph.adjMatrix ℝ).charpoly =
      (Polynomial.X + 2) ^ (Fintype.card G.edgeSet - Fintype.card V) *
        ∏ i : Fin (Fintype.card V),
          (Polynomial.X - Polynomial.C (G.adjEigenvalues i + (r : ℝ) - 2)) := by
  rw [hG.charpoly_lineGraph_of_two_le hr ℝ, G.charpoly_adjMatrix_real_eq_prod, Polynomial.prod_comp]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub, map_add,
    map_ofNat]
  ring

/-- **Single-step regular line graph energy** (Ramane–Walikar 2004): if `G` is `r`-regular with
`2 ≤ r` and every eigenvalue of `G` satisfies `2 - r ≤ G.adjEigenvalues i`, then
`G.lineGraph.energy = 2 * |V| * (r - 2)`. -/
theorem IsRegularOfDegree.energy_lineGraph_of_two_sub_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : ℕ} (hG : G.IsRegularOfDegree r) (hr : 2 ≤ r)
    (hle : ∀ i : Fin (Fintype.card V), (2 : ℝ) - (r : ℝ) ≤ G.adjEigenvalues i) :
    G.lineGraph.energy = 2 * (Fintype.card V : ℝ) * ((r : ℝ) - 2) := by
  have hpq : Fintype.card V ≤ Fintype.card G.edgeSet :=
    card_le_card_edgeSet_of_isRegularOfDegree hG hr
  have h2q : (2 : ℝ) * (Fintype.card G.edgeSet : ℝ) = (Fintype.card V : ℝ) * (r : ℝ) := by
    exact_mod_cast two_mul_card_edgeSet_eq_of_isRegularOfDegree hG
  have hC2 : (Polynomial.X + 2 : ℝ[X]) = Polynomial.X + Polynomial.C (2 : ℝ) := by
    rw [map_ofNat]
  have hmon₁ : ((Polynomial.X + 2 : ℝ[X]) ^ (Fintype.card G.edgeSet - Fintype.card V)).Monic := by
    rw [hC2]
    exact (Polynomial.monic_X_add_C (2 : ℝ)).pow _
  have hmon₂ : (∏ i : Fin (Fintype.card V),
      (Polynomial.X - Polynomial.C (G.adjEigenvalues i + (r : ℝ) - 2))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  rw [G.lineGraph.energy_eq_charpolyEnergy, Matrix.charpolyEnergy_def,
    hG.charpoly_lineGraph_real hr, Matrix.sum_abs_roots_mul hmon₁.ne_zero hmon₂.ne_zero]
  have hpart₁ :
      (((Polynomial.X + 2 : ℝ[X]) ^
        (Fintype.card G.edgeSet - Fintype.card V)).roots.map abs).sum =
      2 * ((Fintype.card G.edgeSet : ℝ) - (Fintype.card V : ℝ)) := by
    rw [hC2, Matrix.sum_map_abs_roots_X_add_C_pow (2 : ℝ)
      (Fintype.card G.edgeSet - Fintype.card V), Nat.cast_sub hpq]
    norm_num
    ring
  have hpart₂ :
      ((∏ i : Fin (Fintype.card V),
        (Polynomial.X - Polynomial.C (G.adjEigenvalues i + (r : ℝ) - 2))).roots.map abs).sum =
      (Fintype.card V : ℝ) * ((r : ℝ) - 2) := by
    have hrew : (∏ i : Fin (Fintype.card V),
        (Polynomial.X - Polynomial.C (G.adjEigenvalues i + (r : ℝ) - 2))) =
        ∏ i ∈ Finset.univ,
          (Polynomial.X + Polynomial.C (-(G.adjEigenvalues i + (r : ℝ) - 2))) ^ 1 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [sub_eq_add_neg]
    rw [hrew, Matrix.sum_abs_roots_prod_X_add_C_pow]
    have hterms : ∑ i : Fin (Fintype.card V),
        ((1 : ℕ) : ℝ) * |-(G.adjEigenvalues i + (r : ℝ) - 2)| =
        ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i + ((r : ℝ) - 2)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hnn : 0 ≤ G.adjEigenvalues i + (r : ℝ) - 2 := by linarith [hle i]
      rw [Nat.cast_one, one_mul, abs_neg, abs_of_nonneg hnn]
      ring
    rw [hterms, Finset.sum_add_distrib, G.sum_adjEigenvalues_eq_zero, zero_add, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp
  rw [hpart₁, hpart₂]
  linarith

end SachsAndLineGraphEnergy

/-! ### 3. Low-Degree Regular Cospectrality and Line-Graph Cospectrality Equivalence -/

section LowDegreeAndCospectralEquiv

private lemma charpoly_of_isRegularOfDegree_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 0) :
    (G.adjMatrix ℝ).charpoly = Polynomial.X ^ Fintype.card V := by
  have hbot : G = ⊥ := by
    ext u w
    simp only [bot_adj, iff_false]
    intro hadj
    have hmem : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr hadj
    have hpos : 0 < (G.neighborFinset u).card := Finset.card_pos.mpr ⟨w, hmem⟩
    have h0 : (G.neighborFinset u).card = 0 := hG.degree_eq u
    omega
  subst hbot
  rw [show (⊥ : SimpleGraph V).adjMatrix ℝ = 0 by ext u v; simp, Matrix.charpoly_zero]

private lemma adjMatrix_sq_of_isRegularOfDegree_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 1) :
    (G.adjMatrix ℝ) ^ 2 = 1 := by
  ext u w
  rw [sq]
  by_cases huw : u = w
  · subst huw
    rw [G.adjMatrix_mul_self_apply_self u, hG.degree_eq u]
    simp
  · simp only [Matrix.mul_apply, adjMatrix_apply, Matrix.one_apply, huw, ite_false]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases huv : G.Adj u v
    · by_cases hvw : G.Adj v w
      · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hG.degree_eq v)
        have hu : u = z := Finset.mem_singleton.mp (hz ▸ (G.mem_neighborFinset v u).mpr huv.symm)
        have hw : w = z := Finset.mem_singleton.mp (hz ▸ (G.mem_neighborFinset v w).mpr hvw)
        exact (huw (hu.trans hw.symm)).elim
      · simp [hvw]
    · simp [huv]

private lemma adjEigenvalues_eq_one_or_neg_one_of_isRegularOfDegree_one {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 1)
    (i : Fin (Fintype.card V)) :
    G.adjEigenvalues i = 1 ∨ G.adjEigenvalues i = -1 := by
  set μ := G.adjEigenvalues i
  have heval := G.eval_charpoly_adjMatrix_adjEigenvalues i
  rw [Matrix.eval_charpoly] at heval
  obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr heval
  have hscalar : Matrix.scalar V μ *ᵥ x = μ • x := by
    ext v; simp [Matrix.scalar_apply]
  rw [Matrix.sub_mulVec, hscalar, sub_eq_zero] at hx0
  have hAx : G.adjMatrix ℝ *ᵥ x = μ • x := hx0.symm
  have hA2x : ((G.adjMatrix ℝ) ^ 2) *ᵥ x = (μ ^ 2) • x := by
    rw [sq, ← Matrix.mulVec_mulVec, hAx, Matrix.mulVec_smul, hAx, smul_smul, sq]
  rw [adjMatrix_sq_of_isRegularOfDegree_one hG, Matrix.one_mulVec] at hA2x
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hx_ne
  have hv_eq : x v = μ ^ 2 * x v := by simpa using congrFun hA2x v
  have hsq : μ ^ 2 = 1 := mul_right_cancel₀ hv (by linarith)
  exact sq_eq_one_iff.mp hsq

private lemma charpoly_of_isRegularOfDegree_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 1) :
    (G.adjMatrix ℝ).charpoly =
      (Polynomial.X - 1) ^ (Fintype.card V / 2) * (Polynomial.X + 1) ^ (Fintype.card V / 2) := by
  let Spos := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i = 1
  let Sneg := Finset.univ.filter fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i = -1
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    linarith
  have hunion : Spos ∪ Sneg = Finset.univ := by
    ext i
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact adjEigenvalues_eq_one_or_neg_one_of_isRegularOfDegree_one hG i
  have hcard_sum : Spos.card + Sneg.card = Fintype.card V := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h
    omega
  have htr : (Spos.card : ℝ) - (Sneg.card : ℝ) = 0 := by
    have h0 := G.sum_adjEigenvalues_eq_zero
    rw [← hunion, Finset.sum_union hdisj] at h0
    have hsum₁ : ∑ i ∈ Spos, G.adjEigenvalues i = Spos.card := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
        nsmul_eq_mul, mul_one]
    have hsum₂ : ∑ i ∈ Sneg, G.adjEigenvalues i = -(Sneg.card : ℝ) := by
      rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.sum_const,
        nsmul_eq_mul, mul_neg, mul_one]
    linarith
  have hcards_eq : Spos.card = Sneg.card := by
    have : (Spos.card : ℝ) = (Sneg.card : ℝ) := by linarith
    exact_mod_cast this
  have hcard₁ : Spos.card = Fintype.card V / 2 := by omega
  have hcard₂ : Sneg.card = Fintype.card V / 2 := by omega
  rw [G.charpoly_adjMatrix_real_eq_prod, ← hunion, Finset.prod_union hdisj]
  have hp₁ : (∏ i ∈ Spos, (Polynomial.X - Polynomial.C (G.adjEigenvalues i))) =
      (Polynomial.X - 1) ^ Spos.card := by
    rw [Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, map_one]]
    exact Finset.prod_const _
  have hp₂ : (∏ i ∈ Sneg, (Polynomial.X - Polynomial.C (G.adjEigenvalues i))) =
      (Polynomial.X + 1) ^ Sneg.card := by
    rw [Finset.prod_congr rfl fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2, map_neg, map_one, sub_neg_eq_add]]
    exact Finset.prod_const _
  rw [hp₁, hp₂, hcard₁, hcard₂]

/-- Every pair of `r`-regular finite simple graphs with `r ≤ 1` on the same number of vertices are
cospectral. -/
theorem not_exists_nonCospectral_of_isRegularOfDegree_le_one {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r : ℕ} (hr : r ≤ 1) (hG₁ : G₁.IsRegularOfDegree r) (hG₂ : G₂.IsRegularOfDegree r)
    (hcard : Fintype.card V₁ = Fintype.card V₂) : G₁.AreCospectral G₂ := by
  rw [areCospectral_def]
  interval_cases r
  · rw [charpoly_of_isRegularOfDegree_zero hG₁, charpoly_of_isRegularOfDegree_zero hG₂, hcard]
  · rw [charpoly_of_isRegularOfDegree_one hG₁, charpoly_of_isRegularOfDegree_one hG₂, hcard]

/-- For `r`-regular finite simple graphs `G₁` and `G₂` on the same number of vertices (for any
`r : ℕ`), `G₁.lineGraph` and `G₂.lineGraph` are cospectral if and only if `G₁` and `G₂` are
cospectral. -/
theorem areCospectral_lineGraph_iff_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r : ℕ} (hG₁ : G₁.IsRegularOfDegree r) (hG₂ : G₂.IsRegularOfDegree r)
    (hcard : Fintype.card V₁ = Fintype.card V₂) :
    G₁.lineGraph.AreCospectral G₂.lineGraph ↔ G₁.AreCospectral G₂ := by
  have h2q₁ := two_mul_card_edgeSet_eq_of_isRegularOfDegree hG₁
  have h2q₂ := two_mul_card_edgeSet_eq_of_isRegularOfDegree hG₂
  have hq : Fintype.card G₁.edgeSet = Fintype.card G₂.edgeSet := by
    rw [hcard] at h2q₁
    omega
  by_cases hr : r ≤ 1
  · have hdeg0 : 2 * r - 2 ≤ 1 := by omega
    exact iff_of_true
      (not_exists_nonCospectral_of_isRegularOfDegree_le_one hdeg0 hG₁.lineGraph hG₂.lineGraph hq)
      (not_exists_nonCospectral_of_isRegularOfDegree_le_one hr hG₁ hG₂ hcard)
  · have hr2 : 2 ≤ r := by omega
    rw [areCospectral_def, areCospectral_def, hG₁.charpoly_lineGraph_of_two_le hr2 ℝ,
      hG₂.charpoly_lineGraph_of_two_le hr2 ℝ, hq, hcard]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have hC2 : (Polynomial.X + 2 : ℝ[X]) = Polynomial.X + Polynomial.C (2 : ℝ) := by
      rw [map_ofNat]
    have hmon : ((Polynomial.X + 2 : ℝ[X]) ^
        (Fintype.card G₂.edgeSet - Fintype.card V₂)).Monic := by
      rw [hC2]
      exact (Polynomial.monic_X_add_C (2 : ℝ)).pow _
    have hcancel := mul_left_cancel₀ hmon.ne_zero h
    have hcomp := congrArg
      (fun p : ℝ[X] ↦ p.comp (Polynomial.X - 2 + Polynomial.C (r : ℝ))) hcancel
    have hid : (Polynomial.X + 2 - Polynomial.C (r : ℝ)).comp
        (Polynomial.X - 2 + Polynomial.C (r : ℝ)) = Polynomial.X := by
      simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
        Polynomial.ofNat_comp]
      ring
    simpa only [Polynomial.comp_assoc, hid, Polynomial.comp_X] using hcomp

end LowDegreeAndCospectralEquiv

/-! ### 4. Iterated Line Graphs and the Ramane–Walikar Theorem -/

section IteratedLineGraph

universe u

/-- Recursive sigma pair packing the vertex type and graph structure of `L^k(G)`. -/
@[expose] def iteratedLinePair {V : Type u} (G : SimpleGraph V) :
    ℕ → Σ W : Type u, SimpleGraph W
  | 0 => ⟨V, G⟩
  | k + 1 => ⟨(iteratedLinePair G k).2.edgeSet, (iteratedLinePair G k).2.lineGraph⟩

/-- Vertex type of the `k`-th iterated line graph `L^k(G)` of a simple graph `G`. -/
@[expose] def IteratedLineVerts {V : Type u} (k : ℕ) (G : SimpleGraph V) : Type u :=
  (iteratedLinePair G k).1

/-- The `k`-th iterated line graph `L^k(G)` of a simple graph `G`, defined recursively by
`L^0(G) = G` and `L^(k+1)(G) = L(L^k(G))`. -/
@[expose] def iteratedLineGraph {V : Type u} (k : ℕ) (G : SimpleGraph V) :
    SimpleGraph (G.IteratedLineVerts k) :=
  (iteratedLinePair G k).2

/-- Canonical isomorphism `G.iteratedLineGraph 0 ≃g G`. -/
def iteratedLineGraphZeroIso {V : Type*} (G : SimpleGraph V) :
    G.iteratedLineGraph 0 ≃g G :=
  Iso.refl

/-- Canonical isomorphism `G.iteratedLineGraph (k + 1) ≃g (G.iteratedLineGraph k).lineGraph`. -/
def iteratedLineGraphSuccIso {V : Type*} (k : ℕ) (G : SimpleGraph V) :
    G.iteratedLineGraph (k + 1) ≃g (G.iteratedLineGraph k).lineGraph :=
  Iso.refl

/-- A graph isomorphism `G ≃g H` induces an isomorphism `G.iteratedLineGraph k ≃g
H.iteratedLineGraph k` for every `k : ℕ`. -/
def Iso.iteratedLineGraph {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    ∀ k : ℕ, G.iteratedLineGraph k ≃g H.iteratedLineGraph k
  | 0 => (iteratedLineGraphZeroIso G).trans (φ.trans (iteratedLineGraphZeroIso H).symm)
  | k + 1 =>
    (iteratedLineGraphSuccIso k G).trans
      (((φ.iteratedLineGraph k).lineGraph).trans (iteratedLineGraphSuccIso k H).symm)

/-- Degree sequence `r_k(r)` of the `k`-th iterated line graph of an `r`-regular graph:
`r_0(r) = r` and `r_{k+1}(r) = 2 * r_k(r) - 2`. -/
@[expose] def iteratedLineDegree : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r => 2 * iteratedLineDegree k r - 2

@[simp, grind =]
theorem iteratedLineDegree_zero (r : ℕ) : iteratedLineDegree 0 r = r := rfl

@[simp, grind =]
theorem iteratedLineDegree_succ (k r : ℕ) :
    iteratedLineDegree (k + 1) r = 2 * iteratedLineDegree k r - 2 := rfl

/-- Decidable equality on the vertices of `G.iteratedLineGraph k`. -/
instance instDecidableEqIteratedLineVerts {V : Type*} (k : ℕ) (G : SimpleGraph V)
    [DecidableEq V] : DecidableEq (G.IteratedLineVerts k) :=
  match k with
  | 0 => inferInstanceAs (DecidableEq V)
  | k + 1 =>
    @Subtype.instDecidableEq _ _ (@Sym2.instDecidableEq _ (instDecidableEqIteratedLineVerts k G))

/-- Decidable adjacency in `G.iteratedLineGraph k`. -/
instance instDecidableRelIteratedLineGraphAdj {V : Type*} (k : ℕ) (G : SimpleGraph V)
    [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (G.iteratedLineGraph k).Adj :=
  match k with
  | 0 => inferInstanceAs (DecidableRel G.Adj)
  | k + 1 =>
    @instDecidableRelLineGraphAdj _ (G.iteratedLineGraph k)
      (instDecidableEqIteratedLineVerts k G)

/-- Finiteness of the vertex type `G.IteratedLineVerts k` for a finite simple graph `G`. -/
instance instFintypeIteratedLineVerts {V : Type*} :
    ∀ (k : ℕ) (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj],
      Fintype (G.IteratedLineVerts k)
  | 0, _G, _, _, _ => inferInstanceAs (Fintype V)
  | k + 1, G, _, _, _ =>
    let instF : Fintype (G.IteratedLineVerts k) := instFintypeIteratedLineVerts k G
    let instA : DecidableRel (G.iteratedLineGraph k).Adj :=
      instDecidableRelIteratedLineGraphAdj k G
    @SimpleGraph.fintypeEdgeSet (G.IteratedLineVerts k) (G.iteratedLineGraph k)
      (@Sym2.instFintype _ instF) instA

private lemma isRegularOfDegree_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (φ : G ≃g H) {d : ℕ} (hH : H.IsRegularOfDegree d) :
    G.IsRegularOfDegree d := by
  intro v
  rw [← hH (φ v)]
  exact (φ.degree_eq v).symm

/-- If `G` is `r`-regular, then `G.iteratedLineGraph k` is `(iteratedLineDegree k r)`-regular for
every `k : ℕ`. -/
theorem IsRegularOfDegree.iteratedLineGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r : ℕ} (hG : G.IsRegularOfDegree r) (k : ℕ) :
    (G.iteratedLineGraph k).IsRegularOfDegree (iteratedLineDegree k r) := by
  induction k with
  | zero =>
    rw [iteratedLineDegree_zero]
    exact isRegularOfDegree_of_iso (iteratedLineGraphZeroIso G) hG
  | succ k ih =>
    rw [iteratedLineDegree_succ]
    exact isRegularOfDegree_of_iso (iteratedLineGraphSuccIso k G) ih.lineGraph

@[simp]
theorem card_iteratedLineVerts_zero {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] :
    Fintype.card (G.IteratedLineVerts 0) = Fintype.card V :=
  Fintype.card_congr (iteratedLineGraphZeroIso G).toEquiv

@[simp]
theorem card_iteratedLineVerts_succ {V : Type*} (k : ℕ) (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    Fintype.card (G.IteratedLineVerts (k + 1)) = Fintype.card (G.iteratedLineGraph k).edgeSet :=
  Fintype.card_congr (iteratedLineGraphSuccIso k G).toEquiv

/-- If `G₁` and `G₂` are `r`-regular finite simple graphs on the same number of vertices, then
their `k`-th iterated line graphs have equal vertex counts for every `k : ℕ`. -/
theorem card_iteratedLineVerts_eq_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r : ℕ} (hG₁ : G₁.IsRegularOfDegree r) (hG₂ : G₂.IsRegularOfDegree r)
    (hcard : Fintype.card V₁ = Fintype.card V₂) (k : ℕ) :
    Fintype.card (G₁.IteratedLineVerts k) = Fintype.card (G₂.IteratedLineVerts k) := by
  induction k with
  | zero =>
    rw [card_iteratedLineVerts_zero, card_iteratedLineVerts_zero, hcard]
  | succ k ih =>
    rw [card_iteratedLineVerts_succ, card_iteratedLineVerts_succ]
    have h₁ := two_mul_card_edgeSet_eq_of_isRegularOfDegree (hG₁.iteratedLineGraph k)
    have h₂ := two_mul_card_edgeSet_eq_of_isRegularOfDegree (hG₂.iteratedLineGraph k)
    rw [ih] at h₁
    omega

/-- For `r`-regular finite simple graphs `G₁` and `G₂` on the same number of vertices, their `k`-th
iterated line graphs are cospectral if and only if `G₁` and `G₂` are cospectral. -/
theorem areCospectral_iteratedLineGraph_iff_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r : ℕ} (hG₁ : G₁.IsRegularOfDegree r) (hG₂ : G₂.IsRegularOfDegree r)
    (hcard : Fintype.card V₁ = Fintype.card V₂) (k : ℕ) :
    (G₁.iteratedLineGraph k).AreCospectral (G₂.iteratedLineGraph k) ↔ G₁.AreCospectral G₂ := by
  induction k with
  | zero =>
    exact ⟨fun h ↦ (iteratedLineGraphZeroIso G₁).symm.areCospectral.trans
        (h.trans (iteratedLineGraphZeroIso G₂).areCospectral),
      fun h ↦ (iteratedLineGraphZeroIso G₁).areCospectral.trans
        (h.trans (iteratedLineGraphZeroIso G₂).symm.areCospectral)⟩
  | succ k ih =>
    have hstep :
        (G₁.iteratedLineGraph (k + 1)).AreCospectral (G₂.iteratedLineGraph (k + 1)) ↔
          (G₁.iteratedLineGraph k).lineGraph.AreCospectral
            (G₂.iteratedLineGraph k).lineGraph :=
      ⟨fun h ↦ (iteratedLineGraphSuccIso k G₁).symm.areCospectral.trans
          (h.trans (iteratedLineGraphSuccIso k G₂).areCospectral),
        fun h ↦ (iteratedLineGraphSuccIso k G₁).areCospectral.trans
          (h.trans (iteratedLineGraphSuccIso k G₂).symm.areCospectral)⟩
    rw [hstep, areCospectral_lineGraph_iff_of_isRegularOfDegree (hG₁.iteratedLineGraph k)
      (hG₂.iteratedLineGraph k) (card_iteratedLineVerts_eq_of_isRegularOfDegree hG₁ hG₂ hcard k),
      ih]

/-- Non-cospectral `r`-regular finite simple graphs on the same number of vertices remain
non-cospectral after any number `k : ℕ` of line-graph iterations (Ramane–Walikar 2004). -/
theorem not_areCospectral_iteratedLineGraph_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r : ℕ} (hG₁ : G₁.IsRegularOfDegree r) (hG₂ : G₂.IsRegularOfDegree r)
    (hcard : Fintype.card V₁ = Fintype.card V₂) (hncos : ¬ G₁.AreCospectral G₂) (k : ℕ) :
    ¬ (G₁.iteratedLineGraph k).AreCospectral (G₂.iteratedLineGraph k) :=
  mt (areCospectral_iteratedLineGraph_iff_of_isRegularOfDegree hG₁ hG₂ hcard k).mp hncos

/-- Non-cospectral `r`-regular finite simple graphs on the same number of vertices have
non-isomorphic `k`-th iterated line graphs for every `k : ℕ`. -/
theorem isEmpty_iso_iteratedLineGraph_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r : ℕ} (hG₁ : G₁.IsRegularOfDegree r) (hG₂ : G₂.IsRegularOfDegree r)
    (hcard : Fintype.card V₁ = Fintype.card V₂) (hncos : ¬ G₁.AreCospectral G₂) (k : ℕ) :
    IsEmpty (G₁.iteratedLineGraph k ≃g G₂.iteratedLineGraph k) :=
  ⟨fun φ ↦ not_areCospectral_iteratedLineGraph_of_isRegularOfDegree hG₁ hG₂ hcard hncos k
    φ.areCospectral⟩

private lemma iteratedLineDegree_two (k : ℕ) : iteratedLineDegree k 2 = 2 := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih]

private lemma charpoly_lineGraph_of_isRegularOfDegree_two {V R : Type*} [Fintype V] [DecidableEq V]
    [CommRing R] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 2) :
    (G.lineGraph.adjMatrix R).charpoly = (G.adjMatrix R).charpoly := by
  have h2q := two_mul_card_edgeSet_eq_of_isRegularOfDegree hG
  have hsub : Fintype.card G.edgeSet - Fintype.card V = 0 := by omega
  rw [hG.charpoly_lineGraph_of_two_le (le_refl 2) R, hsub, pow_zero, one_mul]
  have hx : Polynomial.X + 2 - Polynomial.C ((2 : ℕ) : R) = Polynomial.X := by
    simp only [Nat.cast_ofNat, map_ofNat]
    ring
  rw [hx, Polynomial.comp_X]

/-- For a `2`-regular finite simple graph `G`, every iterated line graph `G.iteratedLineGraph k`
has the same characteristic polynomial as `G` over any commutative ring `R`. -/
theorem charpoly_iteratedLineGraph_of_isRegularOfDegree_two {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 2) (k : ℕ) :
    ((G.iteratedLineGraph k).adjMatrix R).charpoly = (G.adjMatrix R).charpoly := by
  induction k with
  | zero =>
    exact (iteratedLineGraphZeroIso G).charpoly_adjMatrix_eq R
  | succ k ih =>
    have hreg : (G.iteratedLineGraph k).IsRegularOfDegree 2 := by
      simpa [iteratedLineDegree_two k] using hG.iteratedLineGraph k
    rw [(iteratedLineGraphSuccIso k G).charpoly_adjMatrix_eq R,
      charpoly_lineGraph_of_isRegularOfDegree_two hreg, ih]

/-- For a `2`-regular finite simple graph `G`, every iterated line graph `G.iteratedLineGraph k`
has the same energy as `G`. -/
theorem energy_iteratedLineGraph_of_isRegularOfDegree_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 2) (k : ℕ) :
    (G.iteratedLineGraph k).energy = G.energy := by
  rw [(G.iteratedLineGraph k).energy_eq_charpolyEnergy, G.energy_eq_charpolyEnergy,
    Matrix.charpolyEnergy_def, Matrix.charpolyEnergy_def,
    charpoly_iteratedLineGraph_of_isRegularOfDegree_two hG k]

private lemma four_le_iteratedLineDegree_succ {r : ℕ} (hr : 3 ≤ r) (n : ℕ) :
    4 ≤ iteratedLineDegree (n + 1) r := by
  induction n with
  | zero =>
    rw [zero_add, iteratedLineDegree_succ, iteratedLineDegree_zero]
    omega
  | succ n ih =>
    rw [iteratedLineDegree_succ]
    exact le_trans (by decide) (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 ih) 2)

/-- Explicit energy of `G.iteratedLineGraph k` for an `r`-regular finite simple graph `G` with
`3 ≤ r` and `2 ≤ k` (Ramane–Walikar 2004). -/
theorem energy_iteratedLineGraph_of_three_le_of_two_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {r k : ℕ}
    (hG : G.IsRegularOfDegree r) (hr : 3 ≤ r) (hk : 2 ≤ k) :
    (G.iteratedLineGraph k).energy =
      2 * (Fintype.card (G.IteratedLineVerts (k - 1)) : ℝ) *
        ((iteratedLineDegree (k - 1) r : ℝ) - 2) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hsub : n + 2 - 1 = n + 1 := by omega
  rw [hsub, (iteratedLineGraphSuccIso (n + 1) G).energy_eq]
  have hd4 : 4 ≤ iteratedLineDegree (n + 1) r := four_le_iteratedLineDegree_succ hr n
  have hd2 : 2 ≤ iteratedLineDegree (n + 1) r := by omega
  refine (hG.iteratedLineGraph (n + 1)).energy_lineGraph_of_two_sub_le hd2 fun i ↦ ?_
  have heig := congrFun (iteratedLineGraphSuccIso n G).adjEigenvalues_eq i
  simp only [Function.comp_apply] at heig
  have hneg2 := neg_two_le_adjEigenvalues_lineGraph (G.iteratedLineGraph n)
    (finCongr (Fintype.card_congr (iteratedLineGraphSuccIso n G).toEquiv) i)
  have hd4_real : (4 : ℝ) ≤ (iteratedLineDegree (n + 1) r : ℝ) := by exact_mod_cast hd4
  linarith

/-- **Ramane–Walikar Theorem** (2004): if `G₁` and `G₂` are `r`-regular finite simple graphs with
`3 ≤ r` on the same number of vertices, then for every `2 ≤ k`, their `k`-th iterated line graphs
have equal energy: `(G₁.iteratedLineGraph k).energy = (G₂.iteratedLineGraph k).energy`. -/
theorem energy_iteratedLineGraph_eq_of_isRegularOfDegree {V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {r k : ℕ} (hG₁ : G₁.IsRegularOfDegree r) (hG₂ : G₂.IsRegularOfDegree r)
    (hr : 3 ≤ r) (hcard : Fintype.card V₁ = Fintype.card V₂) (hk : 2 ≤ k) :
    (G₁.iteratedLineGraph k).energy = (G₂.iteratedLineGraph k).energy := by
  rw [energy_iteratedLineGraph_of_three_le_of_two_le hG₁ hr hk,
    energy_iteratedLineGraph_of_three_le_of_two_le hG₂ hr hk,
    card_iteratedLineVerts_eq_of_isRegularOfDegree hG₁ hG₂ hcard (k - 1)]

end IteratedLineGraph

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses (`L(K₃)`, `L(K₄)`, `L(K₃,₃)`) -/

section ConcreteWitnesses

/-- The line graph of `completeGraph (Fin 3)` (`K₃`) has energy `4`. -/
theorem energy_lineGraph_completeGraph_fin_three :
    (completeGraph (Fin 3)).lineGraph.energy = 4 := by
  have hreg : (completeGraph (Fin 3)).IsRegularOfDegree 2 := by
    simpa using IsRegularOfDegree.top (V := Fin 3)
  have hchar : ((completeGraph (Fin 3)).lineGraph.adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 : ℝ)) ^ 1 * (Polynomial.X + Polynomial.C (1 : ℝ)) ^ 2 := by
    rw [charpoly_lineGraph_of_isRegularOfDegree_two hreg, charpoly_adjMatrix_top_fin_three ℝ]
    simp only [pow_one, map_ofNat, map_one]
  rw [(completeGraph (Fin 3)).lineGraph.energy_eq_charpolyEnergy, Matrix.charpolyEnergy_def, hchar,
    Matrix.sum_abs_roots_mul ((Polynomial.monic_X_sub_C (2 : ℝ)).pow 1).ne_zero
      ((Polynomial.monic_X_add_C (1 : ℝ)).pow 2).ne_zero,
    Matrix.sum_map_abs_roots_X_sub_C_pow (2 : ℝ) 1,
    Matrix.sum_map_abs_roots_X_add_C_pow (1 : ℝ) 2]
  norm_num

/-- The line graph of `completeGraph (Fin 4)` (`K₄`) has energy `8`, witnessing
`IsRegularOfDegree.energy_lineGraph_of_two_sub_le` at `r = 3` (`λ_i(K₄) ∈ {3, -1} ⊆ [-1, ∞)`). -/
theorem energy_lineGraph_completeGraph_fin_four :
    (completeGraph (Fin 4)).lineGraph.energy = 8 := by
  have hreg : (completeGraph (Fin 4)).IsRegularOfDegree 3 := by
    simpa using IsRegularOfDegree.top (V := Fin 4)
  have hchar : ((completeGraph (Fin 4)).adjMatrix ℝ).charpoly =
      (Polynomial.X - 3) * (Polynomial.X + 1) ^ 3 := by
    simpa using charpoly_adjMatrix_top (V := Fin 4) ℝ
  have hle : ∀ i : Fin (Fintype.card (Fin 4)),
      (2 : ℝ) - (3 : ℕ) ≤ (completeGraph (Fin 4)).adjEigenvalues i := by
    intro i
    have heval := (completeGraph (Fin 4)).eval_charpoly_adjMatrix_adjEigenvalues i
    rw [hchar] at heval
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] at heval
    simp only [Nat.cast_ofNat]
    rcases mul_eq_zero.mp heval with h3 | h1
    · linarith
    · have h0 := eq_zero_of_pow_eq_zero h1
      linarith
  rw [hreg.energy_lineGraph_of_two_sub_le (by omega) hle, Fintype.card_fin]
  norm_num

private lemma isRegularOfDegree_completeBipartiteGraph_three_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsRegularOfDegree 3 := by
  rintro (i | j)
  · have h := (completeBipartiteGraph (Fin 3) (Fin 3)).degree_eq_sum_if_adj (R := ℕ) (.inl i)
    rw [Nat.cast_id, Fintype.sum_sum_type] at h
    simpa [completeBipartiteGraph] using h
  · have h := (completeBipartiteGraph (Fin 3) (Fin 3)).degree_eq_sum_if_adj (R := ℕ) (.inr j)
    rw [Nat.cast_id, Fintype.sum_sum_type] at h
    simpa [completeBipartiteGraph] using h

/-- Real characteristic polynomial of the line graph of `K₃,₃`:
`(X + 2) ^ 4 * (X - 1) ^ 4 * (X - 4)`. -/
theorem charpoly_lineGraph_completeBipartiteGraph_three_three :
    ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph.adjMatrix ℝ).charpoly =
      (Polynomial.X + 2) ^ 4 * (Polynomial.X - 1) ^ 4 * (Polynomial.X - 4) := by
  set G := completeBipartiteGraph (Fin 3) (Fin 3)
  have hreg : G.IsRegularOfDegree 3 := isRegularOfDegree_completeBipartiteGraph_three_three
  have hcardV : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by simp
  have h2q := two_mul_card_edgeSet_eq_of_isRegularOfDegree hreg
  have hcardE : Fintype.card G.edgeSet = 9 := by omega
  have hcharG : (G.adjMatrix ℝ).charpoly = Polynomial.X ^ 4 * (Polynomial.X ^ 2 - 9) := by
    have hint := charpoly_adjMatrix_completeBipartiteGraph_int (by decide : 1 ≤ 3)
      (by decide : 1 ≤ 3)
    have hmap : ((G.adjMatrix ℤ).charpoly).map (Int.castRingHom ℝ) = (G.adjMatrix ℝ).charpoly := by
      rw [← Matrix.charpoly_map]
      congr 1
      ext x y
      simp only [Matrix.map_apply, adjMatrix_apply]
      split_ifs <;> simp
    rw [← hmap, hint]
    simp
  rw [hreg.charpoly_lineGraph_of_two_le (by omega) ℝ, hcardE, hcardV, hcharG]
  simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.ofNat_comp, Nat.cast_ofNat, map_ofNat]
  ring

/-- The line graph of `K₃,₃` (`3`-regular on `6` vertices, minimum eigenvalue `-3 < 2 - 3 = -1`)
has energy `16 ≠ 12 = 2 * 6 * (3 - 2)`, witnessing sharpness of the eigenvalue lower-bound
hypothesis in `IsRegularOfDegree.energy_lineGraph_of_two_sub_le`. -/
theorem energy_lineGraph_completeBipartiteGraph_three_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph.energy = 16 := by
  have hC2 : (Polynomial.X + 2 : ℝ[X]) = Polynomial.X + Polynomial.C (2 : ℝ) := by rw [map_ofNat]
  have hC1 : (Polynomial.X - 1 : ℝ[X]) = Polynomial.X - Polynomial.C (1 : ℝ) := by rw [map_one]
  have hC4 : (Polynomial.X - 4 : ℝ[X]) = Polynomial.X - Polynomial.C (4 : ℝ) := by rw [map_ofNat]
  have hcp : ((completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph.adjMatrix ℝ).charpoly =
      ((Polynomial.X + Polynomial.C (2 : ℝ)) ^ 4 * (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 4) *
        (Polynomial.X - Polynomial.C (4 : ℝ)) ^ 1 := by
    rw [charpoly_lineGraph_completeBipartiteGraph_three_three, hC2, hC1, hC4, pow_one]
  have hp12 : ((Polynomial.X + Polynomial.C (2 : ℝ)) ^ 4 *
      (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 4).Monic :=
    ((Polynomial.monic_X_add_C (2 : ℝ)).pow 4).mul ((Polynomial.monic_X_sub_C (1 : ℝ)).pow 4)
  rw [(completeBipartiteGraph (Fin 3) (Fin 3)).lineGraph.energy_eq_charpolyEnergy,
    Matrix.charpolyEnergy_def, hcp,
    Matrix.sum_abs_roots_mul hp12.ne_zero ((Polynomial.monic_X_sub_C (4 : ℝ)).pow 1).ne_zero,
    Matrix.sum_abs_roots_mul ((Polynomial.monic_X_add_C (2 : ℝ)).pow 4).ne_zero
      ((Polynomial.monic_X_sub_C (1 : ℝ)).pow 4).ne_zero,
    Matrix.sum_map_abs_roots_X_add_C_pow (2 : ℝ) 4,
    Matrix.sum_map_abs_roots_X_sub_C_pow (1 : ℝ) 4,
    Matrix.sum_map_abs_roots_X_sub_C_pow (4 : ℝ) 1]
  norm_num

end ConcreteWitnesses

end SimpleGraph
