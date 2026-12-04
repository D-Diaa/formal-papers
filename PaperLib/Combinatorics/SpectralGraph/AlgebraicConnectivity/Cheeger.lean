/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds

import PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Ascending Rayleigh–Ritz Formula and Combinatorial Laplacian Cheeger Inequality

This module establishes the ascending Courant–Fischer Rayleigh–Ritz variational characterization for
real symmetric matrices on `EuclideanSpace ℝ (Fin n)` and Mohar's two-sided combinatorial Laplacian
Cheeger inequality relating `SimpleGraph.algebraicConnectivity` to `SimpleGraph.edgeIsoperimetric`
and `SimpleGraph.maxDegree`:

1. **Ascending Courant–Fischer Rayleigh–Ritz formula (`PaperLib.Matrix.eigenPrefixSpan`,
   `PaperLib.Matrix.IsSymm.isLeast_rayleigh_eigenPrefixSpan_orthogonal`,
   `PaperLib.Matrix.IsSymm.eigenvalue_eq_sInf_rayleigh_eigenPrefixSpan_orthogonal`)**: for any real
   symmetric matrix `Q : Matrix (Fin n) (Fin n) ℝ` with monotone eigenvalues `lam : Fin n → ℝ` and
   linearly independent eigenvectors `v : Fin n → EuclideanSpace ℝ (Fin n)`, each `lam k` is the
   least Rayleigh quotient `⇑x ⬝ᵥ (Q *ᵥ ⇑x)` over unit vectors `x` orthogonal to
   `PaperLib.Matrix.eigenPrefixSpan v k`.
2. **Edge-cut bridge and attainment
   (`PaperLib.SimpleGraph.outCutArcCount_toDigraph_eq_edgeCutCount`,
   `PaperLib.SimpleGraph.edgeIsoperimetric_eq_sInf_edgeCutCount`,
   `PaperLib.SimpleGraph.isLeast_edgeIsoperimetric`)**: identifies `G.toDigraph.outCutArcCount S`
   with `G.edgeCutCount S` and proves attainment of `G.edgeIsoperimetric` on nontrivial finite
   graphs.
3. **Combinatorial Laplacian Cheeger inequality
   (`PaperLib.SimpleGraph.algebraicConnectivity_le_two_mul_edgeIsoperimetric`,
   `PaperLib.SimpleGraph.edgeIsoperimetric_sq_le_two_mul_maxDegree_mul_algebraicConnectivity`,
   `PaperLib.SimpleGraph.cheeger_inequality_laplacian`,
   `PaperLib.SimpleGraph.Connected.cheeger_inequality_laplacian`)**: unconditional upper bound
   `a(G) ≤ 2 * i(G)` and cleared-denominator lower bound `i(G)^2 ≤ 2 * Δ(G) * a(G)`, yielding the
   two-sided quotient bound `i(G)^2 / (2 * Δ(G)) ≤ a(G) ≤ 2 * i(G)` whenever `0 < Δ(G)` or
   `G.Connected`.
4. **Universal cubic lower bound, squared Laplacian coercivity, and sharpness witnesses
   (`PaperLib.SimpleGraph.Connected.two_div_card_le_edgeIsoperimetric`,
   `PaperLib.SimpleGraph.Connected.two_div_card_cube_lt_algebraicConnectivity`,
   `PaperLib.SimpleGraph.algebraicConnectivity_sq_mul_dotProduct_le_sum_sq_lapMatrix_mulVec`)**:
   for any connected graph on `n = Fintype.card V ≥ 2` vertices, `2 / n ≤ i(G)` and
   `2 / n ^ 3 < a(G)`, alongside unconditional mean-zero coercivity
   `a(G)^2 * (u ⬝ᵥ u) ≤ ∑ v, ((L *ᵥ u) v)^2` and concrete sharpness evaluations on `K₂` and `C₄`.

## Main definitions

- `PaperLib.Matrix.eigenPrefixSpan`: subspace spanned by the first `k` vectors of an indexed
  family in `EuclideanSpace ℝ (Fin n)`.

## Main results

- `PaperLib.Matrix.eigenPrefixSpan_def`, `PaperLib.Matrix.eigenPrefixSpan_zero`,
  `PaperLib.Matrix.eigenPrefixSpan_mono`, `PaperLib.Matrix.mem_orthogonal_eigenPrefixSpan_iff`,
  `PaperLib.Matrix.IsSymm.isLeast_rayleigh_eigenPrefixSpan_orthogonal`,
  `PaperLib.Matrix.IsSymm.eigenvalue_eq_sInf_rayleigh_eigenPrefixSpan_orthogonal`.
- `PaperLib.SimpleGraph.outCutArcCount_toDigraph_eq_edgeCutCount`,
  `PaperLib.SimpleGraph.edgeIsoperimetric_eq_sInf_edgeCutCount`,
  `PaperLib.SimpleGraph.isLeast_edgeIsoperimetric`.
- `PaperLib.SimpleGraph.algebraicConnectivity_le_two_mul_edgeIsoperimetric`,
  `PaperLib.SimpleGraph.edgeIsoperimetric_sq_le_two_mul_maxDegree_mul_algebraicConnectivity`,
  `PaperLib.SimpleGraph.cheeger_inequality_laplacian`,
  `PaperLib.SimpleGraph.Connected.cheeger_inequality_laplacian`.
- `PaperLib.SimpleGraph.Connected.two_div_card_le_edgeIsoperimetric`,
  `PaperLib.SimpleGraph.Connected.two_div_card_cube_lt_algebraicConnectivity`,
  `PaperLib.SimpleGraph.algebraicConnectivity_sq_mul_dotProduct_le_sum_sq_lapMatrix_mulVec`.
- `PaperLib.SimpleGraph.edgeIsoperimetric_top_fin_two`,
  `PaperLib.SimpleGraph.cheeger_top_fin_two_sharp`,
  `PaperLib.SimpleGraph.algebraicConnectivity_cycleGraph_four`,
  `PaperLib.SimpleGraph.edgeIsoperimetric_cycleGraph_four`,
  `PaperLib.SimpleGraph.cheeger_cycleGraph_four_sharp`.

## References

* B. Mohar, *Isoperimetric numbers of graphs*, Journal of Combinatorial Theory, Series B **47**
  (1989), 274–291, doi:10.1016/0095-8956(89)90029-4.
* M. Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Mathematical Journal **23** (1973),
  no. 2, 298–305, doi:10.21136/cmj.1973.101168.
* M. Fiedler, *Laplacian of graphs and algebraic connectivity*, Banach Center Publications **25**
  (1989), 57–70, doi:10.4064/%2D25-1-57-70.
* L. W. Beineke and R. J. Wilson (eds.), *Topics in Algebraic Graph Theory*, Cambridge University
  Press, 2004, doi:10.1017/cbo9780511529993.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.

## Tags

spectral graph theory, algebraic connectivity, Cheeger inequality, Rayleigh-Ritz, Courant-Fischer,
edge isoperimetry
-/

public section

open scoped InnerProductSpace Matrix

/-! ### 1. Ascending Courant–Fischer Rayleigh–Ritz Formula -/

namespace PaperLib.Matrix

open _root_.Matrix

/-- The subspace of `EuclideanSpace ℝ (Fin n)` spanned by the prefix `{v j | (j : ℕ) < k}` of an
indexed vector family `v : Fin n → EuclideanSpace ℝ (Fin n)`. -/
@[expose] def eigenPrefixSpan {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (v '' {j : Fin n | (j : ℕ) < k})

/-- Definitional unfolding of `PaperLib.Matrix.eigenPrefixSpan`. -/
lemma eigenPrefixSpan_def {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    eigenPrefixSpan v k = Submodule.span ℝ (v '' {j : Fin n | (j : ℕ) < k}) :=
  rfl

/-- The zero-length prefix span `eigenPrefixSpan v 0` is the trivial subspace `⊥`. -/
@[simp, grind =]
theorem eigenPrefixSpan_zero {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    eigenPrefixSpan v 0 = ⊥ := by
  simp [eigenPrefixSpan_def]

/-- Prefix spans `eigenPrefixSpan v` are monotone in the prefix length `k`. -/
theorem eigenPrefixSpan_mono {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin n)) :
    Monotone (eigenPrefixSpan v) :=
  fun _ _ hjk ↦ Submodule.span_mono (Set.image_mono fun _ hj ↦ lt_of_lt_of_le hj hjk)

/-- A vector `x` belongs to `(eigenPrefixSpan v k)ᗮ` if and only if `⟪v j, x⟫_ℝ = 0` for all
`j : Fin n` satisfying `(j : ℕ) < k`. -/
@[grind =]
theorem mem_orthogonal_eigenPrefixSpan_iff {n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin n)} {k : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ (eigenPrefixSpan v k)ᗮ ↔ ∀ j : Fin n, (j : ℕ) < k → ⟪v j, x⟫_ℝ = 0 := by
  rw [eigenPrefixSpan_def, Submodule.mem_orthogonal]
  refine ⟨fun hx j hj ↦ hx (v j) (Submodule.subset_span ⟨j, hj, rfl⟩), fun hx u hu ↦ ?_⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨j, hj, rfl⟩
    exact hx j hj
  · simp
  · intro y z _ _ hy hz
    rw [inner_add_left, hy, hz, add_zero]
  · intro c y _ hy
    rw [inner_smul_left, hy, mul_zero]

private lemma toEuclideanLin_gramSchmidt_eq_smul {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) {lam : Fin n → ℝ} {v : Fin n → EuclideanSpace ℝ (Fin n)}
    (hv_eig : ∀ i, Q *ᵥ ⇑(v i) = lam i • ⇑(v i)) :
    ∀ i : Fin n,
      Matrix.toEuclideanLin Q (InnerProductSpace.gramSchmidt ℝ v i) =
        lam i • InnerProductSpace.gramSchmidt ℝ v i := by
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Q
  have hT_symm : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hQ)
  have hTv : ∀ i : Fin n, T (v i) = lam i • v i := fun i ↦
    PiLp.ext fun x ↦ by
      simpa [T, Matrix.toLpLin_apply] using congr_fun (hv_eig i) x
  intro i
  refine wellFounded_lt.induction
    (C := fun m ↦ T (InnerProductSpace.gramSchmidt ℝ v m) =
      lam m • InnerProductSpace.gramSchmidt ℝ v m) i fun m ih ↦ ?_
  rw [InnerProductSpace.gramSchmidt_def ℝ v m, map_sub, map_sum, hTv m, smul_sub, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j < m := Finset.mem_Iio.mp hj
  let gm := InnerProductSpace.gramSchmidt ℝ v j
  have hgm : T gm = lam j • gm := ih j hjm
  rw [Submodule.starProjection_singleton, map_smul, hgm, smul_smul, smul_smul]
  have hinner_eq :
      (⟪gm, v m⟫_ℝ / (‖gm‖ : ℝ) ^ 2) * lam j = lam m * (⟪gm, v m⟫_ℝ / (‖gm‖ : ℝ) ^ 2) := by
    have hsym : lam j * ⟪gm, v m⟫_ℝ = lam m * ⟪gm, v m⟫_ℝ := by
      calc
        lam j * ⟪gm, v m⟫_ℝ = ⟪lam j • gm, v m⟫_ℝ := by
          rw [inner_smul_left, starRingEnd_apply, star_trivial]
        _ = ⟪T gm, v m⟫_ℝ := by rw [hgm]
        _ = ⟪gm, T (v m)⟫_ℝ := hT_symm gm (v m)
        _ = ⟪gm, lam m • v m⟫_ℝ := by rw [hTv m]
        _ = lam m * ⟪gm, v m⟫_ℝ := inner_smul_right gm (v m) (lam m)
    calc
      (⟪gm, v m⟫_ℝ / ‖gm‖ ^ 2) * lam j = (lam j * ⟪gm, v m⟫_ℝ) / ‖gm‖ ^ 2 := by ring
      _ = (lam m * ⟪gm, v m⟫_ℝ) / ‖gm‖ ^ 2 := by rw [hsym]
      _ = lam m * (⟪gm, v m⟫_ℝ / ‖gm‖ ^ 2) := by ring
  exact congrArg (· • gm) hinner_eq

private lemma quadForm_eq_sum_orthonormalBasis {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ)
    (hb_eig : ∀ i, Q *ᵥ ⇑(b i) = lam i • ⇑(b i)) (x : EuclideanSpace ℝ (Fin n)) :
    ⇑x ⬝ᵥ (Q *ᵥ ⇑x) = ∑ i : Fin n, lam i * ⟪b i, x⟫_ℝ ^ 2 := by
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Q
  have hTb : ∀ i : Fin n, T (b i) = lam i • b i := fun i ↦
    PiLp.ext fun r ↦ by simpa [T, Matrix.toLpLin_apply] using congr_fun (hb_eig i) r
  have hx_repr : x = ∑ i : Fin n, ⟪b i, x⟫_ℝ • b i := (b.sum_repr' x).symm
  have hTx : T x = ∑ i : Fin n, (⟪b i, x⟫_ℝ * lam i) • b i := by
    conv_lhs => rw [hx_repr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hTb i, smul_smul]
  have hdot : ⇑x ⬝ᵥ (Q *ᵥ ⇑x) = ⟪x, T x⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp [T, Matrix.toLpLin_apply, dotProduct, mul_comm]
  rw [hdot, hTx, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_right, real_inner_comm x (b i)]
  ring

/-- **Ascending Courant–Fischer Rayleigh–Ritz Formula (`IsLeast` form)**: for a real symmetric
matrix `Q : Matrix (Fin n) (Fin n) ℝ` with ascending eigenvalues `lam : Fin n → ℝ` and linearly
independent corresponding eigenvectors `v : Fin n → EuclideanSpace ℝ (Fin n)`, each `lam k` is the
least value of `⇑x ⬝ᵥ (Q *ᵥ ⇑x)` over unit vectors `x ∈ (eigenPrefixSpan v k.val)ᗮ`. -/
theorem IsSymm.isLeast_rayleigh_eigenPrefixSpan_orthogonal {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) {lam : Fin n → ℝ} (hlam : Monotone lam)
    {v : Fin n → EuclideanSpace ℝ (Fin n)} (hv_ind : LinearIndependent ℝ v)
    (hv_eig : ∀ i, Q *ᵥ ⇑(v i) = lam i • ⇑(v i)) (k : Fin n) :
    IsLeast
      ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⇑x ⬝ᵥ (Q *ᵥ ⇑x)) ''
        {x : EuclideanSpace ℝ (Fin n) | ‖x‖ = 1 ∧ x ∈ (eigenPrefixSpan v k.val)ᗮ})
      (lam k) := by
  have : NeZero n := ⟨k.pos.ne'⟩
  let u : Fin n → EuclideanSpace ℝ (Fin n) := InnerProductSpace.gramSchmidtNormed ℝ v
  have hu_orth : Orthonormal ℝ u := InnerProductSpace.gramSchmidtNormed_orthonormal hv_ind
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    OrthonormalBasis.mk hu_orth
      (hu_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hbi : ∀ i : Fin n, b i = u i := fun i ↦ by dsimp [b]; rw [OrthonormalBasis.coe_mk]
  have hu_eig : ∀ i : Fin n, Q *ᵥ ⇑(u i) = lam i • ⇑(u i) := fun i ↦ by
    have hgs := toEuclideanLin_gramSchmidt_eq_smul hQ hv_eig i
    have hnormed :
        Matrix.toEuclideanLin Q (u i) = lam i • u i := by
      dsimp only [u, InnerProductSpace.gramSchmidtNormed]
      rw [map_smul, hgs, smul_comm]
    ext r
    simpa [Matrix.toLpLin_apply] using congr_fun (congrArg WithLp.ofLp hnormed) r
  have hb_eig : ∀ i : Fin n, Q *ᵥ ⇑(b i) = lam i • ⇑(b i) := fun i ↦ by
    rw [hbi i]; exact hu_eig i
  have hspan_eq : eigenPrefixSpan u k.val = eigenPrefixSpan v k.val := by
    have hset : {j : Fin n | (j : ℕ) < k.val} = Set.Iio k := Set.ext fun _ ↦ Fin.val_fin_lt
    rw [eigenPrefixSpan_def, eigenPrefixSpan_def, hset]
    exact (InnerProductSpace.span_gramSchmidtNormed v (Set.Iio k)).trans
      (InnerProductSpace.span_gramSchmidt_Iio ℝ v k)
  refine ⟨⟨b k, ⟨b.orthonormal.1 k, ?_⟩, ?_⟩, ?_⟩
  · rw [← hspan_eq, mem_orthogonal_eigenPrefixSpan_iff]
    intro j hj
    rw [← hbi j]
    exact b.orthonormal.2 (Fin.ne_of_lt hj)
  · dsimp only
    rw [hb_eig k, dotProduct_smul, smul_eq_mul]
    have hsq : ⇑(b k) ⬝ᵥ ⇑(b k) = 1 := by
      have hn : ‖b k‖ ^ 2 = 1 := by rw [b.orthonormal.1 k, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hn
      simpa [dotProduct, sq, Real.norm_eq_abs, sq_abs] using hn
    rw [hsq, mul_one]
  · rintro _ ⟨x, ⟨hx_norm, hx_orth⟩, rfl⟩
    rw [← hspan_eq, mem_orthogonal_eigenPrefixSpan_iff] at hx_orth
    have hparseval : ∑ i : Fin n, ⟪b i, x⟫_ℝ ^ 2 = 1 := by
      have hp := b.sum_sq_norm_inner_right x
      simp only [Real.norm_eq_abs, sq_abs] at hp
      rw [hp, hx_norm, one_pow]
    dsimp only
    rw [quadForm_eq_sum_orthonormalBasis Q b lam hb_eig x]
    calc
      lam k = lam k * ∑ i : Fin n, ⟪b i, x⟫_ℝ ^ 2 := by rw [hparseval, mul_one]
      _ = ∑ i : Fin n, lam k * ⟪b i, x⟫_ℝ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin n, lam i * ⟪b i, x⟫_ℝ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hik : i < k
        · have h0 : ⟪b i, x⟫_ℝ = 0 := by rw [hbi i]; exact hx_orth i hik
          simp [h0]
        · exact mul_le_mul_of_nonneg_right (hlam (not_lt.mp hik)) (sq_nonneg _)

/-- **Ascending Courant–Fischer Rayleigh–Ritz Formula (`sInf` form)**: under the hypotheses of
`PaperLib.Matrix.IsSymm.isLeast_rayleigh_eigenPrefixSpan_orthogonal`, `lam k` equals the infimum of
`⇑x ⬝ᵥ (Q *ᵥ ⇑x)` over unit vectors `x ∈ (eigenPrefixSpan v k.val)ᗮ`. -/
theorem IsSymm.eigenvalue_eq_sInf_rayleigh_eigenPrefixSpan_orthogonal {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) {lam : Fin n → ℝ} (hlam : Monotone lam)
    {v : Fin n → EuclideanSpace ℝ (Fin n)} (hv_ind : LinearIndependent ℝ v)
    (hv_eig : ∀ i, Q *ᵥ ⇑(v i) = lam i • ⇑(v i)) (k : Fin n) :
    lam k =
      sInf
        ((fun x : EuclideanSpace ℝ (Fin n) ↦ ⇑x ⬝ᵥ (Q *ᵥ ⇑x)) ''
          {x : EuclideanSpace ℝ (Fin n) | ‖x‖ = 1 ∧ x ∈ (eigenPrefixSpan v k.val)ᗮ}) :=
  (IsSymm.isLeast_rayleigh_eigenPrefixSpan_orthogonal hQ hlam hv_ind hv_eig k).csInf_eq.symm

end PaperLib.Matrix

/-! ### 2. Edge-Cut Bridge and Attainment of `SimpleGraph.edgeIsoperimetric` -/

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section EdgeIsoperimetricBridge

/-- The outgoing cut-arc count of `G.toDigraph` across `S` equals `G.edgeCutCount S`. -/
@[simp, grind =]
theorem outCutArcCount_toDigraph_eq_edgeCutCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.toDigraph.outCutArcCount S = G.edgeCutCount S := by
  classical
  rw [Digraph.outCutArcCount_eq_card_filter, G.edgeCutCount_eq_card_filter]
  congr 1
  ext p
  simp

/-- Expresses `G.edgeIsoperimetric` as the infimum of `(G.edgeCutCount S : ℝ) / S.card` over
subsets `S` satisfying `0 < S.card` and `2 * S.card ≤ Fintype.card V`. -/
theorem edgeIsoperimetric_eq_sInf_edgeCutCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeIsoperimetric =
      sInf ((fun S : Finset V ↦ (G.edgeCutCount S : ℝ) / S.card) ''
        {S : Finset V | 0 < S.card ∧ 2 * S.card ≤ Fintype.card V}) := by
  rw [G.edgeIsoperimetric_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_image, outCutArcCount_toDigraph_eq_edgeCutCount]
  exact ⟨fun ⟨S, h1, h2, hr⟩ ↦ ⟨S, ⟨h1, h2⟩, hr.symm⟩,
    fun ⟨S, ⟨h1, h2⟩, hr⟩ ↦ ⟨S, h1, h2, hr.symm⟩⟩

/-- On any nontrivial finite vertex set, `G.edgeIsoperimetric` is the least element of the image
of `S ↦ (G.edgeCutCount S : ℝ) / S.card` on `{S : Finset V | 0 < S.card ∧ 2 * S.card ≤ |V|}`. -/
theorem isLeast_edgeIsoperimetric {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsLeast
      ((fun S : Finset V ↦ (G.edgeCutCount S : ℝ) / S.card) ''
        {S : Finset V | 0 < S.card ∧ 2 * S.card ≤ Fintype.card V})
      G.edgeIsoperimetric := by
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hpos, hhalf, heq⟩ := G.exists_finset_edgeIsoperimetric_eq Fintype.one_lt_card
    exact ⟨S, ⟨hpos, hhalf⟩, by dsimp only; rw [← outCutArcCount_toDigraph_eq_edgeCutCount, ← heq]⟩
  · rintro _ ⟨S, ⟨hpos, hhalf⟩, rfl⟩
    simpa only [outCutArcCount_toDigraph_eq_edgeCutCount] using
      G.edgeIsoperimetric_le_div hpos hhalf

end EdgeIsoperimetricBridge

/-! ### 3. Combinatorial Laplacian Cheeger Inequality -/

section LaplacianCheeger

private lemma sum_adj_indicator_sub_sq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (c : ℝ) :
    let u : V → ℝ := fun v ↦ (if v ∈ S then (1 : ℝ) else 0) - c
    (∑ x : V, ∑ y : V, if G.Adj x y then (u x - u y) ^ 2 else 0) =
      2 * (G.edgeCutCount S : ℝ) := by
  intro u
  have hterm : ∀ x y : V,
      (if G.Adj x y then (u x - u y) ^ 2 else 0) =
        (if x ∈ S ∧ y ∉ S ∧ G.Adj x y then (1 : ℝ) else 0) +
          (if y ∈ S ∧ x ∉ S ∧ G.Adj x y then (1 : ℝ) else 0) := fun x y ↦ by
    dsimp only [u]
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hadj : G.Adj x y <;>
      simp only [hx, hy, hadj, not_true_eq_false, not_false_eq_true, and_self, and_false,
        false_and, ↓reduceIte] <;> ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 :
      (∑ x : V, ∑ y : V, if x ∈ S ∧ y ∉ S ∧ G.Adj x y then (1 : ℝ) else 0) =
        (G.edgeCutCount S : ℝ) := by
    rw [G.edgeCutCount_eq_card_filter, Finset.card_filter,
      ← Fintype.sum_prod_type
        (fun p : V × V ↦ if p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 then 1 else 0)]
    simp
  have h2 :
      (∑ x : V, ∑ y : V, if y ∈ S ∧ x ∉ S ∧ G.Adj x y then (1 : ℝ) else 0) =
        (G.edgeCutCount S : ℝ) := by
    rw [Finset.sum_comm]
    have hsw : ∀ y x : V,
        (if y ∈ S ∧ x ∉ S ∧ G.Adj x y then (1 : ℝ) else 0) =
          (if y ∈ S ∧ x ∉ S ∧ G.Adj y x then (1 : ℝ) else 0) :=
      fun y x ↦ by simp [G.adj_comm]
    simp_rw [hsw]
    exact h1
  rw [h1, h2, two_mul]

/-- **Upper Combinatorial Laplacian Cheeger Inequality**: on any nontrivial finite vertex set,
`G.algebraicConnectivity ≤ 2 * G.edgeIsoperimetric`. -/
theorem algebraicConnectivity_le_two_mul_edgeIsoperimetric {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) :
    G.algebraicConnectivity ≤ 2 * G.edgeIsoperimetric := by
  classical
  obtain ⟨S, ⟨hpos, hhalf⟩, hS_eq⟩ := (isLeast_edgeIsoperimetric G).1
  set n : ℝ := (Fintype.card V : ℝ)
  set s : ℝ := (S.card : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hs_pos : 0 < s := Nat.cast_pos.mpr hpos
  have h2s : 2 * s ≤ n := by dsimp only [s, n]; exact_mod_cast hhalf
  let u : V → ℝ := fun v ↦ (if v ∈ S then (1 : ℝ) else 0) - s / n
  have hu0 : ∑ v : V, u v = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp [hn_pos.ne']
    ring
  have hu_sq : ∑ v : V, u v ^ 2 = s * (n - s) / n := by
    have hexp : ∀ v : V, u v ^ 2 =
        (if v ∈ S then (1 : ℝ) else 0) - 2 * (s / n) * (if v ∈ S then (1 : ℝ) else 0) +
          (s / n) ^ 2 := fun v ↦ by
      dsimp only [u]
      split_ifs <;> ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    field_simp [hn_pos.ne']
    ring
  have hray := G.algebraicConnectivity_mul_sum_sq_le hu0
  rw [hu_sq, sum_adj_indicator_sub_sq G S (s / n)] at hray
  have hhalf_sq : s / 2 ≤ s * (n - s) / n := by
    rw [div_le_div_iff₀ (by norm_num) hn_pos]
    nlinarith
  have hle : G.algebraicConnectivity * (s / 2) ≤ (G.edgeCutCount S : ℝ) := by
    calc
      G.algebraicConnectivity * (s / 2)
          ≤ G.algebraicConnectivity * (s * (n - s) / n) :=
            mul_le_mul_of_nonneg_left hhalf_sq G.algebraicConnectivity_nonneg
      _ ≤ (1 / 2 : ℝ) * (2 * (G.edgeCutCount S : ℝ)) := hray
      _ = (G.edgeCutCount S : ℝ) := by ring
  rw [← hS_eq]
  change G.algebraicConnectivity ≤ 2 * ((G.edgeCutCount S : ℝ) / s)
  rw [show 2 * ((G.edgeCutCount S : ℝ) / s) = (G.edgeCutCount S : ℝ) / (s / 2) by ring,
    le_div_iff₀ (by positivity)]
  exact hle

private lemma sum_adj_abs_indicator_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (∑ x : V, ∑ y : V,
        if G.Adj x y then |(if x ∈ S then (1 : ℝ) else 0) - (if y ∈ S then 1 else 0)| else 0) =
      2 * (G.edgeCutCount S : ℝ) := by
  rw [← sum_adj_indicator_sub_sq G S 0]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> by_cases hadj : G.Adj x y <;>
    simp [hx, hy, hadj]

/-- Layer-peeling discrete coarea bound for `SimpleGraph.edgeIsoperimetric` on nonnegative
functions supported on at most half the vertices. -/
private lemma two_mul_edgeIsoperimetric_mul_sum_le_sum_adj_abs {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (m : ℕ) (ϕ : V → ℝ),
      (∀ u : V, 0 ≤ ϕ u) →
      (Finset.univ.filter fun u ↦ 0 < ϕ u).card ≤ m →
      2 * (Finset.univ.filter fun u ↦ 0 < ϕ u).card ≤ Fintype.card V →
      2 * G.edgeIsoperimetric * (∑ u : V, ϕ u) ≤
        ∑ x : V, ∑ y : V, if G.Adj x y then |ϕ x - ϕ y| else 0
  | 0, ϕ, hnn, hcard0, _ => by
    have hzero : ∀ u : V, ϕ u = 0 := fun u ↦ by
      by_contra hne
      have hpos : 0 < ϕ u := (hnn u).lt_of_ne' hne
      have hmem : u ∈ Finset.univ.filter (fun w ↦ 0 < ϕ w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hpos⟩
      exact Nat.not_lt_zero _ ((Finset.card_pos.mpr ⟨u, hmem⟩).trans_le hcard0)
    simp [hzero]
  | m + 1, ϕ, hnn, hcard_le, hhalf => by
    classical
    let S : Finset V := Finset.univ.filter fun u ↦ 0 < ϕ u
    by_cases hSne : S.Nonempty
    · let c : ℝ := (S.image ϕ).min' (hSne.image ϕ)
      obtain ⟨u₀, hu₀S, hc_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hSne.image ϕ))
      have hc_pos : 0 < c := by
        dsimp only [c]; rw [← hc_eq]; exact (Finset.mem_filter.mp hu₀S).2
      have hc_le : ∀ u ∈ S, c ≤ ϕ u := fun u hu ↦
        Finset.min'_le _ (ϕ u) (Finset.mem_image_of_mem ϕ hu)
      have hnotS : ∀ u ∉ S, ϕ u = 0 := fun u hu ↦ by
        have hle0 : ϕ u ≤ 0 := not_lt.mp fun hp ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hp⟩)
        exact le_antisymm hle0 (hnn u)
      let ψ : V → ℝ := fun u ↦ if u ∈ S then ϕ u - c else 0
      have hψ_nn : ∀ u : V, 0 ≤ ψ u := fun u ↦ by
        dsimp only [ψ]
        split_ifs with hu
        · exact sub_nonneg.mpr (hc_le u hu)
        · exact le_rfl
      have hϕ_decomp : ∀ u : V, ϕ u = ψ u + c * (if u ∈ S then (1 : ℝ) else 0) := fun u ↦ by
        dsimp only [ψ]
        by_cases hu : u ∈ S
        · simp [hu]
        · simp [hu, hnotS u hu]
      let S' : Finset V := Finset.univ.filter fun u ↦ 0 < ψ u
      have hS'_sub : S' ⊆ S := fun u hu ↦ by
        have hpos : 0 < ψ u := (Finset.mem_filter.mp hu).2
        by_contra hnot
        simp [ψ, hnot] at hpos
      have hu₀_not : u₀ ∉ S' := by
        have h0 : ψ u₀ = 0 := by simp only [ψ, c, hu₀S, ↓reduceIte, hc_eq, sub_self]
        simp [S', h0]
      have hS'_lt : S'.card < S.card :=
        Finset.card_lt_card ⟨hS'_sub, fun h ↦ hu₀_not (h hu₀S)⟩
      have hS'_card : S'.card ≤ m := by change S.card ≤ m + 1 at hcard_le; omega
      have hS'_half : 2 * S'.card ≤ Fintype.card V :=
        (Nat.mul_le_mul_left 2 (Finset.card_le_card hS'_sub)).trans hhalf
      have hih := two_mul_edgeIsoperimetric_mul_sum_le_sum_adj_abs G m ψ hψ_nn hS'_card hS'_half
      have hcut_S : G.edgeIsoperimetric * (S.card : ℝ) ≤ (G.edgeCutCount S : ℝ) := by
        have hScard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
        have hdiv := G.edgeIsoperimetric_le_div hSne.card_pos hhalf
        rw [outCutArcCount_toDigraph_eq_edgeCutCount, le_div_iff₀ hScard_pos] at hdiv
        exact hdiv
      have hsum_vert : (∑ u : V, ϕ u) = (∑ u : V, ψ u) + c * (S.card : ℝ) := by
        simp_rw [hϕ_decomp]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
      have hedge_pt : ∀ x y : V,
          |ϕ x - ϕ y| =
            |ψ x - ψ y| + c * |(if x ∈ S then (1 : ℝ) else 0) - (if y ∈ S then 1 else 0)| := by
        intro x y
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
        · simp [ψ, hx, hy]
        · have hx_ge : c ≤ ϕ x := hc_le x hx
          have hy0 : ϕ y = 0 := hnotS y hy
          simp only [ψ, hx, hy, ↓reduceIte, hy0, sub_zero, mul_one, abs_one]
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          ring
        · have hy_ge : c ≤ ϕ y := hc_le y hy
          have hx0 : ϕ x = 0 := hnotS x hx
          simp only [ψ, hx, hy, ↓reduceIte, hx0, zero_sub, abs_neg, abs_one, mul_one]
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          ring
        · simp [ψ, hx, hy, hnotS x hx, hnotS y hy]
      have hsum_edge :
          (∑ x : V, ∑ y : V, if G.Adj x y then |ϕ x - ϕ y| else 0) =
            (∑ x : V, ∑ y : V, if G.Adj x y then |ψ x - ψ y| else 0) +
              2 * c * (G.edgeCutCount S : ℝ) := by
        have hsplit : ∀ x y : V,
            (if G.Adj x y then |ϕ x - ϕ y| else 0) =
              (if G.Adj x y then |ψ x - ψ y| else 0) +
                c * (if G.Adj x y then
                  |(if x ∈ S then (1 : ℝ) else 0) - (if y ∈ S then 1 else 0)| else 0) :=
          fun x y ↦ by
            by_cases h : G.Adj x y <;> simp only [h, ↓reduceIte] <;> [exact hedge_pt x y; ring]
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, sum_adj_abs_indicator_sub]
        ring
      rw [hsum_vert, hsum_edge]
      nlinarith [mul_le_mul_of_nonneg_left hcut_S hc_pos.le]
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      exact two_mul_edgeIsoperimetric_mul_sum_le_sum_adj_abs G 0 ϕ hnn
        (by simp [S] at hSne; simp [hSne]) hhalf

/-- **Lower Combinatorial Laplacian Cheeger Inequality (cleared-denominator form)**: on any
nontrivial finite vertex set, `G.edgeIsoperimetric ^ 2 ≤ 2 * G.maxDegree * G.algebraicConnectivity`.
-/
theorem edgeIsoperimetric_sq_le_two_mul_maxDegree_mul_algebraicConnectivity {V : Type*}
    [Fintype V] [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeIsoperimetric ^ 2 ≤ 2 * (G.maxDegree : ℝ) * G.algebraicConnectivity := by
  classical
  obtain ⟨u₀, hu₀1, hu₀0, heig₀⟩ := exists_unit_eigenvector_algebraicConnectivity G
  let Spos : Finset V := Finset.univ.filter fun v ↦ 0 < u₀ v
  let Sneg : Finset V := Finset.univ.filter fun v ↦ 0 < -u₀ v
  have hdisj : Disjoint Spos Sneg :=
    Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by linarith
  have hcard_sum : Spos.card + Sneg.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  obtain ⟨f, hf1, hf0, heig, hhalf⟩ :
      ∃ f : V → ℝ, (∑ v : V, f v ^ 2) = 1 ∧ (∑ v : V, f v) = 0 ∧
        G.lapMatrix ℝ *ᵥ f = G.algebraicConnectivity • f ∧
        2 * (Finset.univ.filter fun v ↦ 0 < f v).card ≤ Fintype.card V := by
    by_cases h : 2 * Spos.card ≤ Fintype.card V
    · exact ⟨u₀, hu₀1, hu₀0, heig₀, h⟩
    · refine ⟨-u₀, by simpa using hu₀1, by simp [hu₀0], ?_, ?_⟩
      · rw [Matrix.mulVec_neg, heig₀, smul_neg]
      · change 2 * Sneg.card ≤ Fintype.card V
        omega
  let g : V → ℝ := fun v ↦ max (f v) 0
  have hg_nn : ∀ v : V, 0 ≤ g v := fun v ↦ le_max_right (f v) 0
  set M : ℝ := ∑ v : V, g v ^ 2
  have hM_pos : 0 < M := by
    have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    refine hM_nn.lt_of_ne' fun hM0 ↦ ?_
    have hg0 : ∀ v : V, g v = 0 := fun v ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hM0 v
        (Finset.mem_univ v))
    have hfle0 : ∀ v : V, f v ≤ 0 := fun v ↦ (le_max_left (f v) 0).trans_eq (hg0 v)
    have hf_zero : ∀ v : V, f v = 0 := fun v ↦
      (Finset.sum_eq_zero_iff_of_nonpos fun w _ ↦ hfle0 w).mp hf0 v (Finset.mem_univ v)
    simp [hf_zero] at hf1
  have hgLg : g ⬝ᵥ (G.lapMatrix ℝ *ᵥ g) ≤ G.algebraicConnectivity * M := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases hv : 0 < f v
    · have hgv : g v = f v := max_eq_left hv.le
      have hLf : (G.lapMatrix ℝ *ᵥ f) v = G.algebraicConnectivity * f v := by
        simpa using congr_fun heig v
      have hLg_le : (G.lapMatrix ℝ *ᵥ g) v ≤ (G.lapMatrix ℝ *ᵥ f) v := by
        rw [G.lapMatrix_mulVec_apply, G.lapMatrix_mulVec_apply, hgv]
        have hsum_le : ∑ w ∈ G.neighborFinset v, f w ≤ ∑ w ∈ G.neighborFinset v, g w :=
          Finset.sum_le_sum fun w _ ↦ le_max_left (f w) 0
        linarith
      have hpt : (G.lapMatrix ℝ *ᵥ g) v ≤ G.algebraicConnectivity * g v := by
        rw [hgv, ← hLf]
        exact hLg_le
      nlinarith [hg_nn v]
    · have hgv : g v = 0 := max_eq_right (not_lt.mp hv)
      simp [hgv]
  let D : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2
  have hsum_D : ∀ h : V → V → ℝ,
      (∑ x : V, ∑ y : V, if G.Adj x y then h x y else 0) = ∑ p ∈ D, h p.1 p.2 := fun h ↦ by
    rw [Finset.sum_filter, ← Fintype.sum_prod_type' (fun x y ↦ if G.Adj x y then h x y else 0)]
  have hdiff_le : ∑ p ∈ D, (g p.1 - g p.2) ^ 2 ≤ 2 * G.algebraicConnectivity * M := by
    have hquad : g ⬝ᵥ (G.lapMatrix ℝ *ᵥ g) = (∑ p ∈ D, (g p.1 - g p.2) ^ 2) / 2 := by
      rw [← hsum_D (fun x y ↦ (g x - g y) ^ 2), ← Matrix.toLinearMap₂'_apply',
        G.lapMatrix_toLinearMap₂' ℝ g]
    linarith
  have hadd_le : ∑ p ∈ D, (g p.1 + g p.2) ^ 2 ≤ 4 * (G.maxDegree : ℝ) * M := by
    have hpair : ∑ p ∈ D, (g p.1 + g p.2) ^ 2 ≤ ∑ p ∈ D, 2 * (g p.1 ^ 2 + g p.2 ^ 2) :=
      Finset.sum_le_sum fun p _ ↦ by nlinarith [sq_nonneg (g p.1 - g p.2)]
    rw [← hsum_D (fun x y ↦ (g x + g y) ^ 2),
      ← hsum_D (fun x y ↦ 2 * (g x ^ 2 + g y ^ 2))] at hpair
    rw [← hsum_D (fun x y ↦ (g x + g y) ^ 2)]
    have hsplit :
        (∑ x : V, ∑ y : V, if G.Adj x y then 2 * (g x ^ 2 + g y ^ 2) else 0) =
          4 * ∑ x : V, (G.degree x : ℝ) * g x ^ 2 := by
      have h1 : ∀ x y : V,
          (if G.Adj x y then 2 * (g x ^ 2 + g y ^ 2) else 0) =
            2 * (if G.Adj x y then g x ^ 2 else 0) + 2 * (if G.Adj x y then g y ^ 2 else 0) :=
        fun x y ↦ by split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsymm :
          (∑ x : V, ∑ y : V, if G.Adj x y then g y ^ 2 else 0) =
            ∑ x : V, ∑ y : V, if G.Adj x y then g x ^ 2 else 0 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
          if_congr (G.adj_comm y x) rfl rfl
      have hdeg :
          (∑ x : V, ∑ y : V, if G.Adj x y then g x ^ 2 else 0) =
            ∑ x : V, (G.degree x : ℝ) * g x ^ 2 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [G.degree_eq_sum_if_adj (R := ℝ) x, Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> ring
      rw [hsymm, hdeg]
      ring
    have hdeg_le : ∑ x : V, (G.degree x : ℝ) * g x ^ 2 ≤ (G.maxDegree : ℝ) * M := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.degree_le_maxDegree x)) (sq_nonneg _)
    linarith
  let ϕ : V → ℝ := fun v ↦ g v ^ 2
  have hϕ_supp :
      (Finset.univ.filter fun v ↦ 0 < ϕ v) = Finset.univ.filter fun v ↦ 0 < f v := by
    ext v
    simp only [ϕ, g, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by by_contra hle; simp [not_lt.mp hle] at h,
      fun h ↦ by rw [max_eq_left h.le]; positivity⟩
  have hcoarea := two_mul_edgeIsoperimetric_mul_sum_le_sum_adj_abs G
    (Finset.univ.filter fun v ↦ 0 < ϕ v).card ϕ (fun v ↦ sq_nonneg (g v)) le_rfl
    (by rwa [hϕ_supp])
  rw [hsum_D (fun x y ↦ |ϕ x - ϕ y|)] at hcoarea
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq D
    (fun p ↦ |g p.1 - g p.2|) (fun p ↦ g p.1 + g p.2)
  have hcs_lhs :
      (∑ p ∈ D, |g p.1 - g p.2| * (g p.1 + g p.2)) = ∑ p ∈ D, |ϕ p.1 - ϕ p.2| := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp only [ϕ]
    rw [show g p.1 ^ 2 - g p.2 ^ 2 = (g p.1 - g p.2) * (g p.1 + g p.2) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (hg_nn p.1) (hg_nn p.2))]
  have hcs_r1 : (∑ p ∈ D, |g p.1 - g p.2| ^ 2) = ∑ p ∈ D, (g p.1 - g p.2) ^ 2 :=
    Finset.sum_congr rfl fun p _ ↦ sq_abs _
  rw [hcs_lhs, hcs_r1] at hcs
  have hiso_nn : 0 ≤ G.edgeIsoperimetric := by
    obtain ⟨_, _, heq⟩ := (isLeast_edgeIsoperimetric G).1
    rw [← heq]
    positivity
  have hsq1 : (2 * G.edgeIsoperimetric * M) ^ 2 ≤ (∑ p ∈ D, |ϕ p.1 - ϕ p.2|) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcoarea 2
  have hsq2 :
      (∑ p ∈ D, (g p.1 - g p.2) ^ 2) * (∑ p ∈ D, (g p.1 + g p.2) ^ 2) ≤
        (2 * G.algebraicConnectivity * M) * (4 * (G.maxDegree : ℝ) * M) :=
    mul_le_mul hdiff_le hadd_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) G.algebraicConnectivity_nonneg) hM_pos.le)
  have hcomb : 4 * G.edgeIsoperimetric ^ 2 * M ^ 2 ≤
      8 * (G.maxDegree : ℝ) * G.algebraicConnectivity * M ^ 2 := by
    nlinarith [hsq1.trans (hcs.trans hsq2)]
  have hdiv := le_of_mul_le_mul_right hcomb (sq_pos_of_pos hM_pos)
  linarith

/-- **Two-Sided Combinatorial Laplacian Cheeger Inequality**: on any nontrivial finite graph `G`
with `0 < G.maxDegree`,
`G.edgeIsoperimetric ^ 2 / (2 * G.maxDegree) ≤ G.algebraicConnectivity` and
`G.algebraicConnectivity ≤ 2 * G.edgeIsoperimetric`. -/
theorem cheeger_inequality_laplacian {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : 0 < G.maxDegree) :
    G.edgeIsoperimetric ^ 2 / (2 * (G.maxDegree : ℝ)) ≤ G.algebraicConnectivity ∧
      G.algebraicConnectivity ≤ 2 * G.edgeIsoperimetric := by
  refine ⟨?_, algebraicConnectivity_le_two_mul_edgeIsoperimetric G⟩
  have hden : (0 : ℝ) < 2 * (G.maxDegree : ℝ) := by positivity
  rw [div_le_iff₀ hden, mul_comm G.algebraicConnectivity]
  exact edgeIsoperimetric_sq_le_two_mul_maxDegree_mul_algebraicConnectivity G

/-- **Connected Combinatorial Laplacian Cheeger Inequality**: for every connected finite graph `G`
on a nontrivial vertex set,
`G.edgeIsoperimetric ^ 2 / (2 * G.maxDegree) ≤ G.algebraicConnectivity ≤ 2 * G.edgeIsoperimetric`.
-/
theorem Connected.cheeger_inequality_laplacian {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    G.edgeIsoperimetric ^ 2 / (2 * (G.maxDegree : ℝ)) ≤ G.algebraicConnectivity ∧
      G.algebraicConnectivity ≤ 2 * G.edgeIsoperimetric := by
  obtain ⟨v⟩ := hG.nonempty
  have hΔ : 0 < G.maxDegree :=
    (hG.preconnected.degree_pos_of_nontrivial v).trans_le (G.degree_le_maxDegree v)
  exact PaperLib.SimpleGraph.cheeger_inequality_laplacian G hΔ

end LaplacianCheeger

/-! ### 4. Universal Cubic Lower Bound, Squared Laplacian Coercivity, and Sharpness Witnesses -/

section CubicLowerAndCoercivity

/-- Every connected finite graph on `n = Fintype.card V ≥ 2` vertices has edge-isoperimetric number
at least `2 / n`. -/
theorem Connected.two_div_card_le_edgeIsoperimetric {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    2 / (Fintype.card V : ℝ) ≤ G.edgeIsoperimetric := by
  classical
  obtain ⟨S, ⟨hpos, hhalf⟩, hS_eq⟩ := (isLeast_edgeIsoperimetric G).1
  rw [← hS_eq]
  have hSne : S.Nonempty := Finset.card_pos.mp hpos
  have hSn : S ≠ Finset.univ := fun h ↦ by
    have hc := congrArg Finset.card h
    have _h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
    simp only [Finset.card_univ] at hc
    omega
  have hcut : (1 : ℝ) ≤ (G.edgeCutCount S : ℝ) :=
    Nat.one_le_cast.mpr (G.edgeCutCount_pos_of_connected hG hSne hSn)
  have hs_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hpos
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h2s : 2 * (S.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hhalf
  rw [div_le_div_iff₀ hn_pos hs_pos]
  nlinarith

/-- **Universal Cubic Lower Bound on Algebraic Connectivity**: every connected finite simple graph
on `n = Fintype.card V ≥ 2` vertices satisfies `2 / n ^ 3 < G.algebraicConnectivity`. -/
theorem Connected.two_div_card_cube_lt_algebraicConnectivity {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    2 / (Fintype.card V : ℝ) ^ 3 < G.algebraicConnectivity := by
  classical
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have ha_pos : 0 < G.algebraicConnectivity := (algebraicConnectivity_pos_iff_connected G).mpr hG
  have hiso : 2 / n ≤ G.edgeIsoperimetric := Connected.two_div_card_le_edgeIsoperimetric hG
  have hiso_sq : (2 / n) ^ 2 ≤ G.edgeIsoperimetric ^ 2 :=
    pow_le_pow_left₀ (by positivity) hiso 2
  have hcheeger := edgeIsoperimetric_sq_le_two_mul_maxDegree_mul_algebraicConnectivity G
  have hΔ_lt : (G.maxDegree : ℝ) < n := by
    have hlt_nat : G.maxDegree < Fintype.card V := by
      have : Nonempty V := hG.nonempty
      by_cases h0 : G.maxDegree = 0
      · rw [h0]; exact Fintype.card_pos
      · obtain ⟨w, hw⟩ := G.exists_maximal_degree_vertex
        rw [hw]
        exact G.degree_lt_card_verts w
    dsimp only [n]
    exact_mod_cast hlt_nat
  have hstrict : (2 / n) ^ 2 < 2 * n * G.algebraicConnectivity := by
    calc
      (2 / n) ^ 2 ≤ G.edgeIsoperimetric ^ 2 := hiso_sq
      _ ≤ 2 * (G.maxDegree : ℝ) * G.algebraicConnectivity := hcheeger
      _ < 2 * n * G.algebraicConnectivity := by nlinarith
  rw [div_lt_iff₀ (pow_pos hn_pos 3)]
  have hmul := mul_lt_mul_of_pos_right hstrict (pow_pos hn_pos 2)
  have hlhs : (2 / n) ^ 2 * n ^ 2 = 4 := by
    field_simp [hn_pos.ne']
    ring
  rw [hlhs] at hmul
  nlinarith

/-- **Squared Laplacian Coercivity on Mean-Zero Vectors**: for every finite simple graph `G` and
every mean-zero vector `u : V → ℝ` (`∑ v, u v = 0`),
`G.algebraicConnectivity ^ 2 * (u ⬝ᵥ u) ≤ ∑ v, ((G.lapMatrix ℝ *ᵥ u) v) ^ 2`. -/
theorem algebraicConnectivity_sq_mul_dotProduct_le_sum_sq_lapMatrix_mulVec {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {u : V → ℝ}
    (hu : ∑ v : V, u v = 0) :
    G.algebraicConnectivity ^ 2 * (u ⬝ᵥ u) ≤ ∑ v : V, ((G.lapMatrix ℝ *ᵥ u) v) ^ 2 := by
  have hu_eq : u ⬝ᵥ u = ∑ v : V, u v ^ 2 := by simp [dotProduct, sq]
  have hu_nn : 0 ≤ u ⬝ᵥ u := by rw [hu_eq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
  · rw [← hu0, mul_zero]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · have hray : G.algebraicConnectivity * (u ⬝ᵥ u) ≤ u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u) := by
      rw [hu_eq]
      exact G.algebraicConnectivity_mul_sum_sq_le_lapMatrix hu
    have hsq : (G.algebraicConnectivity * (u ⬝ᵥ u)) ^ 2 ≤ (u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg G.algebraicConnectivity_nonneg hu_pos.le) hray 2
    have hcs : (u ⬝ᵥ (G.lapMatrix ℝ *ᵥ u)) ^ 2 ≤
        (u ⬝ᵥ u) * ∑ v : V, ((G.lapMatrix ℝ *ᵥ u) v) ^ 2 := by
      rw [dotProduct, hu_eq]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (G.lapMatrix ℝ *ᵥ u)
    have hcomb :
        (G.algebraicConnectivity ^ 2 * (u ⬝ᵥ u)) * (u ⬝ᵥ u) ≤
          (∑ v : V, ((G.lapMatrix ℝ *ᵥ u) v) ^ 2) * (u ⬝ᵥ u) := by
      nlinarith
    exact le_of_mul_le_mul_right hcomb hu_pos

end CubicLowerAndCoercivity

/-! ### 5. Concrete `[Nontrivial]` Sharpness Witnesses on `K₂` and `C₄` -/

section Witnesses

/-- On `K₂` (`⊤ : SimpleGraph (Fin 2)`), the edge-isoperimetric number equals `1`. -/
theorem edgeIsoperimetric_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).edgeIsoperimetric = 1 := by
  refine le_antisymm ?_ ?_
  · have h := (⊤ : SimpleGraph (Fin 2)).edgeIsoperimetric_le_div (A := {0}) (by decide) (by decide)
    rw [outCutArcCount_toDigraph_eq_edgeCutCount] at h
    have hcut : (⊤ : SimpleGraph (Fin 2)).edgeCutCount {0} = 1 := by
      rw [edgeCutCount_eq_card_filter]; decide
    rw [hcut] at h
    norm_num at h
    exact h
  · have h := Connected.two_div_card_le_edgeIsoperimetric (connected_top (V := Fin 2))
    norm_num at h
    exact h

/-- `K₂` simultaneously attains equality in `2 / |V| ≤ i(G)` and in the upper Cheeger bound
`a(G) ≤ 2 * i(G)`. -/
theorem cheeger_top_fin_two_sharp :
    (⊤ : SimpleGraph (Fin 2)).edgeIsoperimetric = 2 / (Fintype.card (Fin 2) : ℝ) ∧
      (⊤ : SimpleGraph (Fin 2)).algebraicConnectivity =
        2 * (⊤ : SimpleGraph (Fin 2)).edgeIsoperimetric := by
  rw [edgeIsoperimetric_top_fin_two, algebraicConnectivity_top_fin_two]
  norm_num

/-- The `4`-cycle `cycleGraph 4` has algebraic connectivity `2`. -/
theorem algebraicConnectivity_cycleGraph_four :
    (cycleGraph 4).algebraicConnectivity = 2 := by
  rw [algebraicConnectivity_cycleGraph (by norm_num)]
  rw [show 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 by norm_num; ring, Real.cos_pi_div_two]
  ring

/-- The `4`-cycle `cycleGraph 4` has edge-isoperimetric number `1`. -/
theorem edgeIsoperimetric_cycleGraph_four :
    (cycleGraph 4).edgeIsoperimetric = 1 := by
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin 4) := {0, 1}
    have h := (cycleGraph 4).edgeIsoperimetric_le_div (A := S) (by decide) (by decide)
    rw [outCutArcCount_toDigraph_eq_edgeCutCount] at h
    have hcut : (cycleGraph 4).edgeCutCount S = 2 := by
      rw [edgeCutCount_eq_card_filter]; decide
    have hcard : S.card = 2 := by decide
    rw [hcut, hcard] at h
    norm_num at h
    exact h
  · have hup := algebraicConnectivity_le_two_mul_edgeIsoperimetric (cycleGraph 4)
    rw [algebraicConnectivity_cycleGraph_four] at hup
    linarith

/-- On `cycleGraph 4`, `i(C₄) = 1 > 2 / 4`, while the upper Cheeger bound `a(C₄) = 2 * i(C₄)` holds
with equality on a non-complete graph. -/
theorem cheeger_cycleGraph_four_sharp :
    (cycleGraph 4).edgeIsoperimetric = 1 ∧
      2 / (Fintype.card (Fin 4) : ℝ) < (cycleGraph 4).edgeIsoperimetric ∧
      (cycleGraph 4).algebraicConnectivity = 2 * (cycleGraph 4).edgeIsoperimetric := by
  rw [edgeIsoperimetric_cycleGraph_four, algebraicConnectivity_cycleGraph_four]
  norm_num

end Witnesses

end PaperLib.SimpleGraph
