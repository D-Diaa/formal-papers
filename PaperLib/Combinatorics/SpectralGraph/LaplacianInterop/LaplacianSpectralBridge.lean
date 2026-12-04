module

public import PaperLib.Combinatorics.SimpleGraph.DigraphQuiverInterop.CarrierConversions
public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger
public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Unified Graph Spectral Radius and Laplacian Interoperability Bridge

This module unifies the graph spectral-radius and Laplacian operator APIs across `Mathlib`,
`TauCeti`, and `PaperLib`:

1. **Adjacency Spectral Radius Unification**: Proves the exact identity
   `G.spectralRadius = G.adjSpectralRadius`, uniting the `SimpleGraph.Energy` norm-based definition
   and the `SpectralGraph.SpectralRadius` Perron-Frobenius definition (including the empty-graph
   edge case), together with Euclidean operator-norm and positivity bridges.
2. **Combinatorial vs. Weighted Laplacian Bridge**: Proves that the unit-weight matrix-tree
   Laplacian `SimpleGraph.weightedLapMatrix G (fun _ _ ↦ 1)` coincides identically with Mathlib's
   combinatorial Laplacian `G.lapMatrix R = D - A` over every ring `R`, and extends to arbitrary
   constant edge weights `c` and zero-grounded Laplacians.
3. **Random-Walk Laplacian, Generator, and Symmetric Normalized Laplacian**: Defines the
   inverse-degree diagonal matrix `invDegMatrix`, the random-walk Laplacian `L_rw = I - P`, and
   the Markov generator `Q = P - I = -L_rw` on top of `SimpleGraph.normWalkMatrix`, proving:
   - `L_rw = D⁻¹ * L` when all vertices have positive degree,
   - the exact similarity `L_rw = D^{-1/2} * L_norm * D^{1/2}` and characteristic-polynomial
     equality `L_rw.charpoly = L_norm.charpoly`,
   - exact eigenvector intertwining for both `L_rw` and `Q = -L_rw`,
   - on `d`-regular graphs (`1 ≤ d`), `L_norm = I - (1 / d) • A = (1 / d) • L = L_rw`.
4. **Regular-Graph Eigenvalue Translations**: Proves the exact sorted eigenvalue identities
   `λ_k(L) = d - μ_{n-1-k}(A)` and `λ_k(L_norm) = 1 - μ_{n-1-k}(A) / d` (both in descending
   `eigenvalues₀` order and ascending `Fin.rev` order).
5. **Unified Quadratic Dirichlet Forms**: Defines `dirichletForm M x = x ⬝ᵥ (M *ᵥ x)` and unifies
   the quadratic forms of `G.lapMatrix`, `G.weightedLapMatrix`, `orientedIncidence`,
   `G.normLapMatrix`, `randomWalkLaplacian`, and `randomWalkGenerator` (with exact opposite sign
   for `Q = P - I`).

## Main declarations

- `SimpleGraph.LaplacianInterop.spectralRadius_eq_adjSpectralRadius`:
  `G.spectralRadius = G.adjSpectralRadius`.
- `SimpleGraph.LaplacianInterop.weightedLapMatrix_const_one_eq_lapMatrix`:
  `G.weightedLapMatrix (fun _ _ ↦ (1 : R)) = G.lapMatrix R`.
- `SimpleGraph.LaplacianInterop.invDegMatrix`, `SimpleGraph.LaplacianInterop.randomWalkLaplacian`,
  and `SimpleGraph.LaplacianInterop.randomWalkGenerator`: canonical degree-inverse, random-walk
  Laplacian `I - P`, and opposite-sign Markov generator `P - I`.
- `SimpleGraph.LaplacianInterop.normLapMatrix_regular_eq_one_sub_inv_deg_adj`:
  on a `d`-regular graph (`1 ≤ d`), `G.normLapMatrix = 1 - ((d : ℝ)⁻¹) • G.adjMatrix ℝ`.
- `SimpleGraph.LaplacianInterop.randomWalkLaplacian_similar_normLapMatrix`:
  for positive-degree graphs, `randomWalkLaplacian G = G.invSqrtDegMatrix * G.normLapMatrix *
  G.sqrtDegMatrix`.
- `SimpleGraph.LaplacianInterop.lapEigenvalues_regular_eq_deg_sub_adjEigenvalues` and
  `SimpleGraph.LaplacianInterop.normLapEigenvalues_regular_eq_one_sub_adjEigenvalues_div`:
  exact sorted eigenvalue translations on `d`-regular graphs.
- `SimpleGraph.LaplacianInterop.dirichletForm` and
  `SimpleGraph.LaplacianInterop.dirichletForm_lapMatrix_eq_half_edgeSum`: unified quadratic
  Dirichlet-form identities across `L`, `weightedLapMatrix`, `Bᵀ`, `L_norm`, `L_rw`, and `Q`.
-/

public section

universe u

namespace SimpleGraph.LaplacianInterop

open Matrix

/-! ### 1. Spectral Radius Unification (`spectralRadius = adjSpectralRadius`) -/

section SpectralRadiusBridge

variable {V : Type u} [Fintype V]

/-- **Exact spectral-radius unification**: the norm-based spectral radius
`SimpleGraph.spectralRadius` (from `SimpleGraph.Energy`) coincides identically with the
Perron-Frobenius adjacency spectral radius `SimpleGraph.adjSpectralRadius` (from
`SpectralGraph.SpectralRadius`) for every finite simple graph, including on empty vertex types. -/
theorem spectralRadius_eq_adjSpectralRadius [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.spectralRadius = G.adjSpectralRadius := by
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · rw [G.adjSpectralRadius_isEmpty, G.spectralRadius_def, norm_eq_zero]
    ext i
    exact (IsEmpty.false (Fintype.card_eq_zero_iff.mpr hEmpty ▸ i : Fin 0)).elim
  · rw [G.spectralRadius_eq_adjEigenvalues_zero, G.adjSpectralRadius_eq_adjEigenvalues_zero]

open scoped Matrix.Norms.L2Operator in
/-- Under `Matrix.Norms.L2Operator`, the Euclidean operator norm of `G.adjMatrix ℝ` equals
`G.adjSpectralRadius`. -/
theorem l2_opNorm_adjMatrix_eq_adjSpectralRadius [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ‖G.adjMatrix ℝ‖ = G.adjSpectralRadius := by
  rw [G.l2_opNorm_adjMatrix_eq_spectralRadius, spectralRadius_eq_adjSpectralRadius]

/-- The adjacency spectral radius `G.adjSpectralRadius` vanishes iff `G` has no edges. -/
theorem adjSpectralRadius_eq_zero_iff_card_edgeFinset_eq_zero (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.adjSpectralRadius = 0 ↔ G.edgeFinset.card = 0 := by
  classical
  rw [← spectralRadius_eq_adjSpectralRadius]
  exact G.spectralRadius_eq_zero_iff_card_edgeFinset_eq_zero

/-- The adjacency spectral radius `G.adjSpectralRadius` is strictly positive iff `G` has at least
one edge. -/
theorem adjSpectralRadius_pos_iff_card_edgeFinset_pos (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    0 < G.adjSpectralRadius ↔ 0 < G.edgeFinset.card := by
  classical
  rw [← spectralRadius_eq_adjSpectralRadius]
  exact G.spectralRadius_pos_iff_card_edgeFinset_pos

/-- On a nonempty finite vertex type, `G.spectralRadius` equals the largest symmetric eigenvalue
`maxEigenvalue` of `G.adjMatrix ℝ`. -/
theorem spectralRadius_eq_maxEigenvalue [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.spectralRadius = (G.isSymm_adjMatrix (α := ℝ)).maxEigenvalue := by
  rw [spectralRadius_eq_adjSpectralRadius, G.adjSpectralRadius_eq_maxEigenvalue]

end SpectralRadiusBridge

/-! ### 2. Combinatorial Laplacian vs. Matrix-Tree Weighted Laplacian -/

section WeightedLaplacianBridge

variable {V : Type u} [Fintype V] [DecidableEq V] {R : Type*}

/-- **Constant-weight bridge**: `SimpleGraph.weightedLapMatrix` with uniform edge weight `c`
equals `c • G.lapMatrix R` over any ring `R`. -/
theorem weightedLapMatrix_const_eq_smul_lapMatrix [Ring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : R) :
    G.weightedLapMatrix (fun _ _ ↦ c) = c • G.lapMatrix R := by
  ext i j
  rw [Matrix.smul_apply, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [G.weightedLapMatrix_apply_same]
    simp only [ite_true, SimpleGraph.irrefl, ite_false, sub_zero]
    have hsum :
        (∑ k : V, if G.Adj k i then c else (0 : R)) = (G.degree i : R) * c := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : (Finset.univ.filter fun k ↦ G.Adj k i) = G.neighborFinset i := by
        ext k
        simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
      rw [hcard, G.card_neighborFinset_eq_degree]
    rw [hsum, Nat.cast_comm]
  · rw [G.weightedLapMatrix_apply_of_ne _ hij]
    simp only [hij, ite_false, zero_sub]
    split_ifs <;> simp

/-- **Unit-weight combinatorial Laplacian bridge**: `SimpleGraph.weightedLapMatrix G (fun _ _ ↦ 1)`
equals Mathlib's combinatorial Laplacian `G.lapMatrix R = D - A` over every ring `R`. -/
theorem weightedLapMatrix_const_one_eq_lapMatrix [Ring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.weightedLapMatrix (fun _ _ ↦ (1 : R)) = G.lapMatrix R := by
  simpa using weightedLapMatrix_const_eq_smul_lapMatrix G (1 : R)

/-- Zero-grounded unit-weight Laplacian coincides with Mathlib's combinatorial Laplacian
`G.lapMatrix R`. -/
theorem groundedLapMatrix_const_one_zero_eq_lapMatrix [Ring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.groundedLapMatrix (fun _ _ ↦ (1 : R)) 0 = G.lapMatrix R := by
  rw [SimpleGraph.groundedLapMatrix_def, weightedLapMatrix_const_one_eq_lapMatrix]
  ext i j
  simp

end WeightedLaplacianBridge

/-! ### 3. Random-Walk Laplacian `I - P`, Generator `P - I`, and Similarity to `L_norm` -/

section RandomWalkAndSimilarity

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The real inverse-degree diagonal matrix `D⁻¹` of `G`, with diagonal entry `(G.degree v : ℝ)⁻¹`
(which equals `0` at isolated vertices `G.degree v = 0`). -/
noncomputable def invDegMatrix (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ (G.degree v : ℝ)⁻¹

/-- Definitional formula for `invDegMatrix`. -/
theorem invDegMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    invDegMatrix G = Matrix.diagonal fun v ↦ (G.degree v : ℝ)⁻¹ := by rfl

/-- Diagonal entry of `invDegMatrix`. -/
@[simp, grind =]
theorem invDegMatrix_apply_self (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    invDegMatrix G u u = (G.degree u : ℝ)⁻¹ := by
  simp [invDegMatrix_def]

/-- Off-diagonal entry of `invDegMatrix`. -/
@[simp, grind =]
theorem invDegMatrix_apply_of_ne (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (h : u ≠ v) :
    invDegMatrix G u v = 0 := by
  simp [invDegMatrix_def, h]

/-- `invDegMatrix G` is symmetric. -/
theorem isSymm_invDegMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    (invDegMatrix G).IsSymm := by
  rw [invDegMatrix_def]
  exact Matrix.isSymm_diagonal _

/-- `invDegMatrix G` factors as `G.invSqrtDegMatrix * G.invSqrtDegMatrix`. -/
theorem invSqrtDegMatrix_mul_invSqrtDegMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.invSqrtDegMatrix * G.invSqrtDegMatrix = invDegMatrix G := by
  rw [SimpleGraph.invSqrtDegMatrix_def, invDegMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext v
  rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- Left product `invDegMatrix G * G.degMatrix ℝ` equals the indicator diagonal on positive-degree
vertices. -/
theorem invDegMatrix_mul_degMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    invDegMatrix G * G.degMatrix ℝ =
      Matrix.diagonal fun v ↦ if G.degree v = 0 then (0 : ℝ) else 1 := by
  rw [invDegMatrix_def, SimpleGraph.degMatrix, Matrix.diagonal_mul_diagonal]
  congr 1
  ext v
  by_cases hv : G.degree v = 0
  · simp [hv]
  · simp [hv]

/-- On a graph without isolated vertices, `invDegMatrix G * G.degMatrix ℝ = 1`. -/
theorem invDegMatrix_mul_degMatrix_eq_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    invDegMatrix G * G.degMatrix ℝ = 1 := by
  rw [invDegMatrix_mul_degMatrix]
  ext u v
  by_cases huv : u = v
  · subst huv
    simp [(hdeg u).ne']
  · simp [huv]

/-- `G.normWalkMatrix` equals `invDegMatrix G * G.adjMatrix ℝ`. -/
theorem normWalkMatrix_eq_invDegMatrix_mul_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.normWalkMatrix = invDegMatrix G * G.adjMatrix ℝ := by
  ext u v
  rw [invDegMatrix_def, Matrix.diagonal_mul, G.normWalkMatrix_apply, SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

/-- The **random-walk Laplacian** `L_rw = I - P = 1 - G.normWalkMatrix` of a finite simple graph
`G`, with positive-semidefinite convention matching `G.lapMatrix ℝ = D - A` and `G.normLapMatrix`.
-/
noncomputable def randomWalkLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  1 - G.normWalkMatrix

/-- Definitional formula for `randomWalkLaplacian`. -/
theorem randomWalkLaplacian_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    randomWalkLaplacian G = 1 - G.normWalkMatrix := by rfl

/-- Diagonal entry of `randomWalkLaplacian G` is always `1` (since `G` is loopless). -/
@[simp, grind =]
theorem randomWalkLaplacian_apply_self (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    randomWalkLaplacian G u u = 1 := by
  simp [randomWalkLaplacian_def, SimpleGraph.normWalkMatrix_apply]

/-- Adjacent off-diagonal entry of `randomWalkLaplacian G` is `-(G.degree u : ℝ)⁻¹`. -/
@[simp, grind =]
theorem randomWalkLaplacian_apply_of_adj (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (hadj : G.Adj u v) :
    randomWalkLaplacian G u v = -(G.degree u : ℝ)⁻¹ := by
  simp [randomWalkLaplacian_def, hadj.ne, SimpleGraph.normWalkMatrix_apply, hadj]

/-- Non-adjacent off-diagonal entry of `randomWalkLaplacian G` is `0`. -/
@[simp, grind =]
theorem randomWalkLaplacian_apply_of_ne_not_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    randomWalkLaplacian G u v = 0 := by
  simp [randomWalkLaplacian_def, hne, SimpleGraph.normWalkMatrix_apply, hnadj]

/-- Entrywise action of `randomWalkLaplacian G` on a vector `f : V → ℝ`. -/
theorem randomWalkLaplacian_mulVec_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (u : V) :
    (randomWalkLaplacian G *ᵥ f) u = f u - (G.degree u : ℝ)⁻¹ * ∑ v ∈ G.neighborFinset u, f v := by
  rw [randomWalkLaplacian_def, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    G.normWalkMatrix_mulVec_apply]

/-- For a graph with no isolated vertices, the constant vector `1` lies in the kernel of
`randomWalkLaplacian G`. -/
theorem randomWalkLaplacian_mulVec_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    randomWalkLaplacian G *ᵥ (1 : V → ℝ) = 0 := by
  rw [randomWalkLaplacian_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    G.normWalkMatrix_mulVec_one hdeg, sub_self]

/-- Direct formula `L_rw = I - D⁻¹ A` for every finite simple graph (valid even with isolated
vertices, where `D⁻¹` vanishes on isolated vertices). -/
theorem randomWalkLaplacian_eq_one_sub_invDegMatrix_mul_adjMatrix (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    randomWalkLaplacian G = 1 - invDegMatrix G * G.adjMatrix ℝ := by
  rw [randomWalkLaplacian_def, normWalkMatrix_eq_invDegMatrix_mul_adjMatrix]

/-- On a graph without isolated vertices, `randomWalkLaplacian G = invDegMatrix G * G.lapMatrix ℝ`
(`I - D⁻¹ A = D⁻¹ (D - A)`). -/
theorem randomWalkLaplacian_eq_invDegMatrix_mul_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    randomWalkLaplacian G = invDegMatrix G * G.lapMatrix ℝ := by
  rw [randomWalkLaplacian_def, SimpleGraph.lapMatrix, mul_sub,
    invDegMatrix_mul_degMatrix_eq_one G hdeg, normWalkMatrix_eq_invDegMatrix_mul_adjMatrix]

/-- On a graph without isolated vertices, the symmetric normalized Laplacian satisfies the standard
textbook formula `L_norm = I - D^{-1/2} A D^{-1/2}`. -/
theorem normLapMatrix_eq_one_sub_invSqrtDegMatrix_mul_adjMatrix_mul (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    G.normLapMatrix = 1 - G.invSqrtDegMatrix * G.adjMatrix ℝ * G.invSqrtDegMatrix := by
  rw [G.normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul, SimpleGraph.lapMatrix, mul_sub,
    sub_mul, Matrix.mul_assoc G.invSqrtDegMatrix (G.degMatrix ℝ) G.invSqrtDegMatrix]
  have hdiag : G.invSqrtDegMatrix * (G.degMatrix ℝ * G.invSqrtDegMatrix) = 1 := by
    rw [SimpleGraph.invSqrtDegMatrix_def, SimpleGraph.degMatrix, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    ext u v
    by_cases huv : u = v
    · subst huv
      have hpos : (0 : ℝ) < (G.degree u : ℝ) := Nat.cast_pos.mpr (hdeg u)
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      calc
        (Real.sqrt (G.degree u : ℝ))⁻¹ * ((G.degree u : ℝ) * (Real.sqrt (G.degree u : ℝ))⁻¹)
            = ((G.degree u : ℝ)) * ((Real.sqrt (G.degree u : ℝ))⁻¹ *
                (Real.sqrt (G.degree u : ℝ))⁻¹) := by ring
        _ = (G.degree u : ℝ) * (Real.sqrt (G.degree u : ℝ) * Real.sqrt (G.degree u : ℝ))⁻¹ := by
              rw [mul_inv]
        _ = (G.degree u : ℝ) * (G.degree u : ℝ)⁻¹ := by
              rw [Real.mul_self_sqrt hpos.le]
        _ = 1 := mul_inv_cancel₀ hpos.ne'
    · simp [huv]
  rw [hdiag]

/-- The **Markov random-walk generator** `Q = P - I = G.normWalkMatrix - 1`, using the
continuous-time probability sign convention (`Q = -L_rw`). -/
noncomputable def randomWalkGenerator (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  G.normWalkMatrix - 1

/-- Definitional formula for `randomWalkGenerator`. -/
theorem randomWalkGenerator_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    randomWalkGenerator G = G.normWalkMatrix - 1 := by rfl

/-- Exact opposite-sign identity: `L_rw = -Q`. -/
theorem randomWalkLaplacian_eq_neg_randomWalkGenerator (G : SimpleGraph V) [DecidableRel G.Adj] :
    randomWalkLaplacian G = -randomWalkGenerator G := by
  rw [randomWalkLaplacian_def, randomWalkGenerator_def, neg_sub]

/-- Exact opposite-sign identity: `Q = -L_rw`. -/
@[simp]
theorem randomWalkGenerator_eq_neg_randomWalkLaplacian (G : SimpleGraph V) [DecidableRel G.Adj] :
    randomWalkGenerator G = -randomWalkLaplacian G := by
  rw [randomWalkLaplacian_def, randomWalkGenerator_def, neg_sub]

/-- Exact cancellation `L_rw + Q = 0`. -/
theorem randomWalkLaplacian_add_randomWalkGenerator (G : SimpleGraph V) [DecidableRel G.Adj] :
    randomWalkLaplacian G + randomWalkGenerator G = 0 := by
  rw [randomWalkGenerator_eq_neg_randomWalkLaplacian, add_neg_cancel]

/-- For a graph without isolated vertices, `randomWalkGenerator G *ᵥ 1 = 0`. -/
theorem randomWalkGenerator_mulVec_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    randomWalkGenerator G *ᵥ (1 : V → ℝ) = 0 := by
  rw [randomWalkGenerator_eq_neg_randomWalkLaplacian, Matrix.neg_mulVec,
    randomWalkLaplacian_mulVec_one G hdeg, neg_zero]

/-- **Exact similarity between the random-walk Laplacian and the symmetric normalized Laplacian**:
on any graph with positive vertex degrees,
`randomWalkLaplacian G = G.invSqrtDegMatrix * G.normLapMatrix * G.sqrtDegMatrix`. -/
theorem randomWalkLaplacian_similar_normLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    randomWalkLaplacian G = G.invSqrtDegMatrix * G.normLapMatrix * G.sqrtDegMatrix := by
  rw [randomWalkLaplacian_def, G.normWalkMatrix_eq_invSqrtDegMatrix_mul_normSymmAdjMatrix_mul hdeg,
    G.normLapMatrix_eq_one_sub_normSymmAdjMatrix, mul_sub, sub_mul, mul_one,
    G.invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one hdeg]

/-- Inverse similarity expressing `G.normLapMatrix` from `randomWalkLaplacian G`:
`G.normLapMatrix = G.sqrtDegMatrix * randomWalkLaplacian G * G.invSqrtDegMatrix`. -/
theorem normLapMatrix_similar_randomWalkLaplacian (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    G.normLapMatrix = G.sqrtDegMatrix * randomWalkLaplacian G * G.invSqrtDegMatrix := by
  rw [randomWalkLaplacian_similar_normLapMatrix G hdeg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    G.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg, one_mul, Matrix.mul_assoc,
    G.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg, mul_one]

/-- Exact opposite-sign similarity for the Markov generator `Q = P - I`:
`randomWalkGenerator G = G.invSqrtDegMatrix * (-G.normLapMatrix) * G.sqrtDegMatrix`. -/
theorem randomWalkGenerator_similar_neg_normLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    randomWalkGenerator G = G.invSqrtDegMatrix * (-G.normLapMatrix) * G.sqrtDegMatrix := by
  rw [randomWalkGenerator_eq_neg_randomWalkLaplacian,
    randomWalkLaplacian_similar_normLapMatrix G hdeg, Matrix.mul_neg, Matrix.neg_mul]

/-- The random-walk Laplacian `I - P` and the symmetric normalized Laplacian `L_norm` are
isospectral (share the exact same characteristic polynomial) whenever all degrees are positive. -/
theorem charpoly_randomWalkLaplacian_eq_normLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    (randomWalkLaplacian G).charpoly = G.normLapMatrix.charpoly := by
  rw [randomWalkLaplacian_similar_normLapMatrix G hdeg, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, G.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg, one_mul]

/-- The Markov generator `Q = P - I` and `-L_norm` share the exact same characteristic polynomial
whenever all degrees are positive. -/
theorem charpoly_randomWalkGenerator_eq_neg_normLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    (randomWalkGenerator G).charpoly = (-G.normLapMatrix).charpoly := by
  rw [randomWalkGenerator_similar_neg_normLapMatrix G hdeg, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, G.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg, one_mul]

/-- Eigenvector intertwining between `randomWalkLaplacian G` and `G.normLapMatrix` under `D^{1/2}`:
`L_rw *ᵥ f = λ • f ↔ L_norm *ᵥ (D^{1/2} *ᵥ f) = λ • (D^{1/2} *ᵥ f)`. -/
theorem randomWalkLaplacian_mulVec_eq_smul_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (f : V → ℝ) (lam : ℝ) :
    randomWalkLaplacian G *ᵥ f = lam • f ↔
      G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ f) = lam • (G.sqrtDegMatrix *ᵥ f) := by
  have hL :
      G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ f) =
        G.sqrtDegMatrix *ᵥ (randomWalkLaplacian G *ᵥ f) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      randomWalkLaplacian_similar_normLapMatrix G hdeg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      G.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg, one_mul]
  constructor
  · intro hf
    rw [hL, hf, Matrix.mulVec_smul]
  · intro hy
    have hmul := congrArg (G.invSqrtDegMatrix *ᵥ ·) hy
    rw [hL, Matrix.mulVec_mulVec, G.invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one hdeg,
      Matrix.one_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      G.invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one hdeg, Matrix.one_mulVec] at hmul
    exact hmul

/-- Opposite-sign eigenvector intertwining between the Markov generator `Q = P - I` and
`G.normLapMatrix`: `Q *ᵥ f = (-λ) • f ↔ L_norm *ᵥ (D^{1/2} *ᵥ f) = λ • (D^{1/2} *ᵥ f)`. -/
theorem randomWalkGenerator_mulVec_eq_smul_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) (f : V → ℝ) (lam : ℝ) :
    randomWalkGenerator G *ᵥ f = (-lam) • f ↔
      G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ f) = lam • (G.sqrtDegMatrix *ᵥ f) := by
  rw [← randomWalkLaplacian_mulVec_eq_smul_iff G hdeg f lam,
    randomWalkGenerator_eq_neg_randomWalkLaplacian, Matrix.neg_mulVec, neg_smul, neg_inj]

end RandomWalkAndSimilarity

/-! ### 4. Regular-Graph Operator Identities and Exact Eigenvalue Translations -/

section RegularGraphSpectrum

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- On a `d`-regular graph, the combinatorial Laplacian satisfies `L = d • I - A` over any ring
`R`. -/
theorem lapMatrix_regular_eq_deg_smul_one_sub_adjMatrix {R : Type*} [Ring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.lapMatrix R = (d : R) • (1 : Matrix V V R) - G.adjMatrix R := by
  ext u v
  rw [SimpleGraph.lapMatrix, Matrix.sub_apply, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv
    simp [hreg u]
  · simp [huv]

/-- **Regular normalized Laplacian formula**: on a `d`-regular graph with `1 ≤ d`,
`G.normLapMatrix = 1 - ((d : ℝ)⁻¹) • G.adjMatrix ℝ`. -/
theorem normLapMatrix_regular_eq_one_sub_inv_deg_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    G.normLapMatrix = 1 - ((d : ℝ)⁻¹) • G.adjMatrix ℝ := by
  rw [G.normLapMatrix_eq_one_sub_normSymmAdjMatrix,
    G.normSymmAdjMatrix_eq_normAdjMatrix_of_regular hreg hd,
    SimpleGraph.normAdjMatrix_def, one_div]

/-- On a `d`-regular graph with `1 ≤ d`, `G.normLapMatrix = ((d : ℝ)⁻¹) • G.lapMatrix ℝ`. -/
theorem normLapMatrix_regular_eq_inv_deg_smul_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    G.normLapMatrix = ((d : ℝ)⁻¹) • G.lapMatrix ℝ := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [normLapMatrix_regular_eq_one_sub_inv_deg_adj G hreg hd,
    lapMatrix_regular_eq_deg_smul_one_sub_adjMatrix G hreg, smul_sub, smul_smul,
    inv_mul_cancel₀ hd0, one_smul]

/-- On a `d`-regular graph with `1 ≤ d`, the random-walk Laplacian equals the symmetric normalized
Laplacian (`L_rw = L_norm`). -/
theorem randomWalkLaplacian_regular_eq_normLapMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d) :
    randomWalkLaplacian G = G.normLapMatrix := by
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ by rw [hreg v]; omega
  rw [randomWalkLaplacian_eq_invDegMatrix_mul_lapMatrix G hdeg,
    normLapMatrix_regular_eq_inv_deg_smul_lapMatrix G hreg hd]
  ext u v
  rw [invDegMatrix_def, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, hreg u]

/-- Private helper: uniqueness of descendingly sorted Hermitian eigenvalues from an orthonormal
eigenbasis. -/
private theorem hermitian_eigenvalues₀_eq_of_orthonormalBasis
    {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (heig : ∀ k, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) :
    hA.eigenvalues₀ = lam := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B' := B.reindex e
  let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  have hT_std :
      LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
        (EuclideanSpace.basisFun V ℝ).toBasis T = A := by
    ext i j
    simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B' :
      LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = lam (e.symm j) • B' j := by
      apply PiLp.ext
      intro x
      simpa [B', T, Matrix.toLpLin_apply] using congrFun (heig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar :
      A.charpoly = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) := by
    rw [← hT_std, LinearMap.charpoly_toMatrix T (EuclideanSpace.basisFun V ℝ).toBasis,
      ← LinearMap.charpoly_toMatrix T B'.toBasis, hT_B', Matrix.charpoly_diagonal]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hroots : A.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod] <;>
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
      Function.comp_def, RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn, decide_eq_true_eq, ge_iff_le]
    exact hlam (Fin.mk_le_mk.mpr (Nat.le_of_lt hij))
  exact List.ofFn_inj.mp (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

/-- **Exact `d`-regular combinatorial Laplacian eigenvalue translation** (descending `eigenvalues₀`
index): for every `k : Fin (Fintype.card V)`,
`λ_k(L) = d - μ_{n - 1 - k}(A)`. -/
theorem lapEigenvalues_regular_eq_deg_sub_adjEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (k : Fin (Fintype.card V)) :
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ k = (d : ℝ) - G.adjEigenvalues (Fin.rev k) := by
  let hA : (G.adjMatrix ℝ).IsHermitian := G.isHermitian_adjMatrix_real
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    hA.eigenvectorBasis.reindex (e.symm.trans Fin.revPerm)
  let lam : Fin (Fintype.card V) → ℝ := fun i ↦ (d : ℝ) - G.adjEigenvalues (Fin.rev i)
  have hlam : Antitone lam := fun _ _ hab ↦
    sub_le_sub_left (G.adjEigenvalues_antitone (Fin.rev_le_rev.mpr hab)) (d : ℝ)
  have hBeig : ∀ i, G.lapMatrix ℝ *ᵥ ⇑(B i) = lam i • ⇑(B i) := fun i ↦ by
    have hBi : (⇑(B i) : V → ℝ) = ⇑(hA.eigenvectorBasis (e (Fin.rev i))) := by
      simp [B, OrthonormalBasis.reindex_apply]
    have heig := hA.mulVec_eigenvectorBasis (e (Fin.rev i))
    have hval : hA.eigenvalues (e (Fin.rev i)) = G.adjEigenvalues (Fin.rev i) := by
      rw [G.adjEigenvalues_def]
      exact Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hA (Fin.rev i)
    rw [hBi, lapMatrix_regular_eq_deg_smul_one_sub_adjMatrix G hreg, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, heig, hval, sub_smul]
  exact congrFun
    (hermitian_eigenvalues₀_eq_of_orthonormalBasis (G.isHermitian_lapMatrix ℝ) B lam hlam hBeig) k

/-- Ascending-order `d`-regular combinatorial Laplacian eigenvalue translation:
`λ_k^↑(L) = d - μ_k(A)` for every `k : Fin (Fintype.card V)`. -/
theorem ascLapEigenvalues_regular_eq_deg_sub_adjEigenvalues (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (k : Fin (Fintype.card V)) :
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ (Fin.rev k) = (d : ℝ) - G.adjEigenvalues k := by
  simpa using lapEigenvalues_regular_eq_deg_sub_adjEigenvalues G hreg (Fin.rev k)

/-- **Exact `d`-regular normalized Laplacian eigenvalue translation** (descending `eigenvalues₀`
index): for every `k : Fin (Fintype.card V)` and `1 ≤ d`,
`λ_k(L_norm) = 1 - μ_{n - 1 - k}(A) / d`. -/
theorem normLapEigenvalues_regular_eq_one_sub_adjEigenvalues_div (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d)
    (k : Fin (Fintype.card V)) :
    G.isHermitian_normLapMatrix.eigenvalues₀ k = 1 - G.adjEigenvalues (Fin.rev k) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := G.normAdjEigenvalue_eq_one_sub_normLapMatrix (Fin.rev k)
  rw [Fin.rev_rev, G.normAdjEigenvalue_eq_normAdjMatrix_of_regular hreg hd,
    G.eigenvalues₀_normAdjMatrix_eq hd_pos] at h1
  have hadj :
      (Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_adjMatrix (α := ℝ))).eigenvalues₀ (Fin.rev k) =
        G.adjEigenvalues (Fin.rev k) := by
    rw [G.adjEigenvalues_def]
  rw [hadj] at h1
  linarith

/-- Ascending-order `d`-regular normalized Laplacian eigenvalue translation:
`λ_k^↑(L_norm) = 1 - μ_k(A) / d` for every `k : Fin (Fintype.card V)` and `1 ≤ d`. -/
theorem ascNormLapEigenvalues_regular_eq_one_sub_adjEigenvalues_div (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 1 ≤ d)
    (k : Fin (Fintype.card V)) :
    G.isHermitian_normLapMatrix.eigenvalues₀ (Fin.rev k) = 1 - G.adjEigenvalues k / (d : ℝ) := by
  simpa using normLapEigenvalues_regular_eq_one_sub_adjEigenvalues_div G hreg hd (Fin.rev k)

end RegularGraphSpectrum

/-! ### 5. Unified Quadratic Dirichlet Forms Across All Four Laplacian Operators -/

section DirichletForms

variable {V : Type u} [Fintype V]

/-- The quadratic Dirichlet form `E_M(x) = x ⬝ᵥ (M *ᵥ x)` associated to a matrix `M : Matrix V V R`.
-/
def dirichletForm {R : Type*} [NonUnitalNonAssocSemiring R] (M : Matrix V V R) (x : V → R) : R :=
  x ⬝ᵥ (M *ᵥ x)

/-- Definitional formula for `dirichletForm`. -/
theorem dirichletForm_def {R : Type*} [NonUnitalNonAssocSemiring R] (M : Matrix V V R)
    (x : V → R) :
    dirichletForm M x = x ⬝ᵥ (M *ᵥ x) := by rfl

/-- `dirichletForm` of the zero matrix vanishes identically. -/
@[simp, grind =]
theorem dirichletForm_zero {R : Type*} [NonUnitalNonAssocSemiring R] (x : V → R) :
    dirichletForm (0 : Matrix V V R) x = 0 := by
  simp [dirichletForm_def]

/-- `dirichletForm` at the zero vector vanishes identically. -/
@[simp, grind =]
theorem dirichletForm_apply_zero {R : Type*} [NonUnitalNonAssocSemiring R] (M : Matrix V V R) :
    dirichletForm M 0 = 0 := by
  simp [dirichletForm_def]

/-- `dirichletForm` negates when the matrix is negated. -/
@[simp]
theorem dirichletForm_neg {R : Type*} [Ring R] (M : Matrix V V R) (x : V → R) :
    dirichletForm (-M) x = -dirichletForm M x := by
  simp [dirichletForm_def, Matrix.neg_mulVec, dotProduct_neg]

/-- `dirichletForm` scales linearly in the matrix. -/
@[simp]
theorem dirichletForm_smul_matrix {R : Type*} [CommSemiring R] (c : R) (M : Matrix V V R)
    (x : V → R) :
    dirichletForm (c • M) x = c * dirichletForm M x := by
  simp [dirichletForm_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **Combinatorial Laplacian Dirichlet form** (over any field `R` of characteristic zero):
`xᵀ L x = (1 / 2) ∑_{u, v : u ~ v} (x u - x v)^2`. -/
theorem dirichletForm_lapMatrix_eq_half_edgeSum [DecidableEq V] {R : Type*} [Field R] [CharZero R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → R) :
    dirichletForm (G.lapMatrix R) x =
      2⁻¹ * ∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0 :=
  G.dotProduct_lapMatrix_mulVec_eq_half_sum x

/-- Unordered edge-sum Dirichlet form for `G.lapMatrix R`:
`xᵀ L x = ∑_{e = {u, v} ∈ E(G)} (x u - x v)^2`. -/
theorem dirichletForm_lapMatrix_eq_sum_edgeFinset [DecidableEq V] {R : Type*} [Field R] [CharZero R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → R) :
    dirichletForm (G.lapMatrix R) x =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (x u - x v) ^ 2, fun _ _ ↦ by ring⟩ e :=
  G.dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset x

/-- **Oriented incidence factorization of the Dirichlet form**: for any orientation `D` of `G` and
commutative ring `R`, `xᵀ L x = (Bᵀ x) ⬝ᵥ (Bᵀ x)`. -/
theorem dirichletForm_lapMatrix_eq_orientedIncidence_normSq [DecidableEq V] {R : Type*} [CommRing R]
    {D : Digraph V} {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet]
    (h : D.IsOrientationOf G) (x : V → R) :
    dirichletForm (G.lapMatrix R) x =
      ((DigraphQuiverInterop.orientedIncidence D G R)ᵀ *ᵥ x) ⬝ᵥ
        ((DigraphQuiverInterop.orientedIncidence D G R)ᵀ *ᵥ x) := by
  rw [dirichletForm_def, ← DigraphQuiverInterop.orientedIncidence_mul_transpose_eq_lapMatrix R h,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  congr 1
  ext e
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]

/-- The Dirichlet form of the unit-weight matrix-tree Laplacian coincides with the combinatorial
Laplacian Dirichlet form. -/
theorem dirichletForm_weightedLapMatrix_const_one [DecidableEq V] {R : Type*} [Ring R]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → R) :
    dirichletForm (G.weightedLapMatrix (fun _ _ ↦ (1 : R))) x =
      dirichletForm (G.lapMatrix R) x := by
  rw [weightedLapMatrix_const_one_eq_lapMatrix]

/-- **General symmetric weighted Laplacian Dirichlet form**: for any symmetric edge weight
`w : V → V → R` over a field `R` of characteristic zero,
`xᵀ L_w x = (1 / 2) ∑_{u, v : u ~ v} w(u, v) (x u - x v)^2`. -/
theorem dirichletForm_weightedLapMatrix_eq_half_edgeSum [DecidableEq V] {R : Type*} [Field R]
    [CharZero R] (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → V → R}
    (hw : ∀ u v, w u v = w v u) (x : V → R) :
    dirichletForm (G.weightedLapMatrix w) x =
      2⁻¹ * ∑ u : V, ∑ v : V, if G.Adj u v then w u v * (x u - x v) ^ 2 else 0 := by
  have htwo : (2 : R) ≠ 0 := two_ne_zero
  rw [eq_comm, inv_mul_eq_iff_eq_mul₀ htwo, dirichletForm_def]
  have hexpand :
      (∑ u : V, ∑ v : V, if G.Adj u v then w u v * (x u - x v) ^ 2 else 0) =
        (∑ u : V, ∑ v : V, if G.Adj u v then w u v * x u ^ 2 else 0) +
          (∑ u : V, ∑ v : V, if G.Adj u v then w u v * x v ^ 2 else 0) -
          2 * ∑ u : V, ∑ v : V, if G.Adj u v then w u v * x u * x v else 0 := by
    have hpt :
        ∀ u v : V,
          (if G.Adj u v then w u v * (x u - x v) ^ 2 else 0) =
            (if G.Adj u v then w u v * x u ^ 2 else 0) +
              (if G.Adj u v then w u v * x v ^ 2 else 0) -
              2 * (if G.Adj u v then w u v * x u * x v else 0) := fun u v ↦ by
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hswap :
      (∑ u : V, ∑ v : V, if G.Adj u v then w u v * x v ^ 2 else 0) =
        ∑ u : V, ∑ v : V, if G.Adj u v then w u v * x u ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hadj : G.Adj u v
    · simp [hadj, hadj.symm, hw v u]
    · have hba : ¬ G.Adj v u := fun h ↦ hadj h.symm
      simp [hadj, hba]
  have hform :
      x ⬝ᵥ (G.weightedLapMatrix w *ᵥ x) =
        (∑ u : V, ∑ v : V, if G.Adj u v then w u v * x u ^ 2 else 0) -
          ∑ u : V, ∑ v : V, if G.Adj u v then w u v * x u * x v else 0 := by
    simp only [dotProduct, Matrix.mulVec]
    have hrow :
        ∀ u : V,
          x u * (∑ v : V, G.weightedLapMatrix w u v * x v) =
            (∑ v : V, if G.Adj u v then w u v * x u ^ 2 else 0) -
              ∑ v : V, if G.Adj u v then w u v * x u * x v else 0 := fun u ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), G.weightedLapMatrix_apply_same,
        mul_add]
      have hdiag :
          x u * ((∑ k : V, if G.Adj k u then w k u else 0) * x u) =
            ∑ v : V, if G.Adj u v then w u v * x u ^ 2 else 0 := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hadj : G.Adj u v
        · simp only [hadj, hadj.symm, ite_true, hw v u]; ring
        · have hba : ¬ G.Adj v u := fun h ↦ hadj h.symm
          simp [hadj, hba]
      have hoff :
          x u * ∑ v ∈ Finset.univ.erase u, G.weightedLapMatrix w u v * x v =
            -(∑ v : V, if G.Adj u v then w u v * x u * x v else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        have herase :
            (∑ v : V, -(if G.Adj u v then w u v * x u * x v else 0)) =
              ∑ v ∈ Finset.univ.erase u, -(if G.Adj u v then w u v * x u * x v else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
          simp
        rw [herase]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
        rw [G.weightedLapMatrix_apply_of_ne w huv]
        split_ifs <;> ring
      rw [hdiag, hoff, sub_eq_add_neg]
    simp_rw [hrow, Finset.sum_sub_distrib]
  rw [hexpand, hswap, hform]
  ring

/-- **Symmetric normalized Laplacian Dirichlet form**:
`yᵀ L_norm y = (1 / 2) ∑_{u, v : u ~ v} (y u / √d_u - y v / √d_v)^2`. -/
theorem dirichletForm_normLapMatrix_eq_half_edgeSum [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (y : V → ℝ) :
    dirichletForm G.normLapMatrix y =
      2⁻¹ * ∑ u : V, ∑ v : V,
        if G.Adj u v then
          (y u / Real.sqrt (G.degree u) - y v / Real.sqrt (G.degree v)) ^ 2
        else 0 :=
  G.dotProduct_normLapMatrix_mulVec_eq_half_sum y

/-- **Change-of-variables unification between `L_norm` and `L`**:
`dirichletForm G.normLapMatrix (D^{1/2} *ᵥ x) = dirichletForm (G.lapMatrix ℝ) x`. -/
theorem dirichletForm_normLapMatrix_sqrtDeg_eq_lapMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    dirichletForm G.normLapMatrix (G.sqrtDegMatrix *ᵥ x) =
      dirichletForm (G.lapMatrix ℝ) x :=
  G.dotProduct_normLapMatrix_mulVec_sqrtDeg x

/-- **Random-walk Laplacian Dirichlet form in the degree inner product `degInner`**:
`⟨f, L_rw f⟩_D = dirichletForm (G.lapMatrix ℝ) f = (1 / 2) ∑_{u ~ v} (f u - f v)^2`. -/
theorem dirichletForm_randomWalkLaplacian_degInner_eq_lapMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℝ) :
    G.degInner f (randomWalkLaplacian G *ᵥ f) = dirichletForm (G.lapMatrix ℝ) f := by
  rw [randomWalkLaplacian_def, Matrix.sub_mulVec, Matrix.one_mulVec,
    G.degInner_sub_normWalkMatrix, dirichletForm_lapMatrix_eq_sum_edgeFinset]

/-- **Markov generator Dirichlet form in the degree inner product `degInner`**
(exact opposite sign): `⟨f, Q f⟩_D = -dirichletForm (G.lapMatrix ℝ) f`. -/
theorem dirichletForm_randomWalkGenerator_degInner_eq_neg_lapMatrix [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    G.degInner f (randomWalkGenerator G *ᵥ f) = -dirichletForm (G.lapMatrix ℝ) f := by
  rw [randomWalkGenerator_eq_neg_randomWalkLaplacian, Matrix.neg_mulVec, G.degInner_neg_right,
    dirichletForm_randomWalkLaplacian_degInner_eq_lapMatrix]

/-- Nonnegativity of the combinatorial Laplacian Dirichlet form over `ℝ`. -/
theorem dirichletForm_lapMatrix_nonneg [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ) :
    0 ≤ dirichletForm (G.lapMatrix ℝ) x := by
  rw [dirichletForm_lapMatrix_eq_half_edgeSum]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- Nonnegativity of the symmetric normalized Laplacian Dirichlet form over `ℝ`. -/
theorem dirichletForm_normLapMatrix_nonneg [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : V → ℝ) :
    0 ≤ dirichletForm G.normLapMatrix y := by
  rw [dirichletForm_normLapMatrix_eq_half_edgeSum]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_)
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

end DirichletForms

/-! ### 6. Non-Vacuity Witnesses (Regular `K₃` and Irregular `P₃`) -/

section Witnesses

/-- Non-degenerate regular witness on `K₃` (`⊤ : SimpleGraph (Fin 3)`, `2`-regular): verifies
spectral-radius unification `spectralRadius = adjSpectralRadius = 2`, unit-weight Laplacian
agreement, normalized and random-walk Laplacian equality, similarity, regular eigenvalue
translation, and positive Dirichlet form on a non-constant vector. -/
theorem witness_k3_laplacian_interop :
    let G : SimpleGraph (Fin 3) := ⊤
    let x : Fin 3 → ℝ := ![1, -1, 0]
    G.spectralRadius = G.adjSpectralRadius ∧
      G.adjSpectralRadius = 2 ∧
      G.weightedLapMatrix (fun _ _ ↦ (1 : ℝ)) = G.lapMatrix ℝ ∧
      G.normLapMatrix = 1 - ((2 : ℝ)⁻¹) • G.adjMatrix ℝ ∧
      randomWalkLaplacian G = G.normLapMatrix ∧
      randomWalkLaplacian G = G.invSqrtDegMatrix * G.normLapMatrix * G.sqrtDegMatrix ∧
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀ 0 = 2 - G.adjEigenvalues 2 ∧
      G.isHermitian_normLapMatrix.eigenvalues₀ 0 = 1 - G.adjEigenvalues 2 / 2 ∧
      dirichletForm (G.lapMatrix ℝ) x = 6 ∧
      G.degInner x (randomWalkLaplacian G *ᵥ x) = 6 ∧
      G.degInner x (randomWalkGenerator G *ᵥ x) = -6 := by
  intro G x
  have hreg : G.IsRegularOfDegree 2 := fun v ↦ by
    fin_cases v <;> decide
  have hdeg : ∀ v : Fin 3, 0 < G.degree v := fun v ↦ by
    rw [hreg v]; omega
  have hdir : dirichletForm (G.lapMatrix ℝ) x = 6 := by
    rw [dirichletForm_lapMatrix_eq_half_edgeSum]
    simp [G, x, Fin.sum_univ_three]
    norm_num
  have hlap0 :
      (G.isHermitian_lapMatrix ℝ).eigenvalues₀ 0 = 2 - G.adjEigenvalues 2 := by
    have h :=
      lapEigenvalues_regular_eq_deg_sub_adjEigenvalues G hreg (0 : Fin (Fintype.card (Fin 3)))
    have hrev : Fin.rev (0 : Fin (Fintype.card (Fin 3))) = (2 : Fin (Fintype.card (Fin 3))) := by
      decide
    simpa [hrev] using h
  have hnorm0 :
      G.isHermitian_normLapMatrix.eigenvalues₀ 0 = 1 - G.adjEigenvalues 2 / 2 := by
    have h := normLapEigenvalues_regular_eq_one_sub_adjEigenvalues_div G hreg (by decide)
      (0 : Fin (Fintype.card (Fin 3)))
    have hrev : Fin.rev (0 : Fin (Fintype.card (Fin 3))) = (2 : Fin (Fintype.card (Fin 3))) := by
      decide
    simpa [hrev] using h
  refine ⟨spectralRadius_eq_adjSpectralRadius G, ?_,
    weightedLapMatrix_const_one_eq_lapMatrix G,
    normLapMatrix_regular_eq_one_sub_inv_deg_adj G hreg (by decide),
    randomWalkLaplacian_regular_eq_normLapMatrix G hreg (by decide),
    randomWalkLaplacian_similar_normLapMatrix G hdeg,
    hlap0, hnorm0, hdir, ?_, ?_⟩
  · simpa [G] using SimpleGraph.adjSpectralRadius_completeGraph_fin_three
  · rw [dirichletForm_randomWalkLaplacian_degInner_eq_lapMatrix, hdir]
  · rw [dirichletForm_randomWalkGenerator_degInner_eq_neg_lapMatrix, hdir]

/-- Non-degenerate irregular witness on the 3-vertex path `P₃ = pathGraph 3` (degrees `1, 2, 1`):
verifies spectral-radius unification `spectralRadius = adjSpectralRadius = √2`, strict asymmetry of
`randomWalkLaplacian` (`L_rw ≠ L_norm`), exact similarity `L_rw = D^{-1/2} L_norm D^{1/2}`,
characteristic-polynomial equality `L_rw.charpoly = L_norm.charpoly`, and unified Dirichlet-form
evaluation. -/
theorem witness_p3_irregular_laplacian_interop :
    let G : SimpleGraph (Fin 3) := pathGraph 3
    let x : Fin 3 → ℝ := ![1, 0, -1]
    G.spectralRadius = G.adjSpectralRadius ∧
      G.adjSpectralRadius = Real.sqrt 2 ∧
      randomWalkLaplacian G ≠ G.normLapMatrix ∧
      randomWalkLaplacian G = G.invSqrtDegMatrix * G.normLapMatrix * G.sqrtDegMatrix ∧
      (randomWalkLaplacian G).charpoly = G.normLapMatrix.charpoly ∧
      dirichletForm (G.lapMatrix ℝ) x = 2 ∧
      dirichletForm G.normLapMatrix (G.sqrtDegMatrix *ᵥ x) = 2 ∧
      G.degInner x (randomWalkLaplacian G *ᵥ x) = 2 ∧
      G.degInner x (randomWalkGenerator G *ᵥ x) = -2 := by
  intro G x
  have hdeg : ∀ v : Fin 3, 0 < G.degree v := fun v ↦ by
    fin_cases v <;> decide
  have hdir : dirichletForm (G.lapMatrix ℝ) x = 2 := by
    rw [dirichletForm_lapMatrix_eq_half_edgeSum]
    simp [G, x, pathGraph_adj, Fin.sum_univ_three]
    norm_num
  have hne : randomWalkLaplacian G ≠ G.normLapMatrix := by
    intro heq
    have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) heq
    have hadj : G.Adj 0 1 := by simp [G, pathGraph_adj]
    have hd0 : G.degree 0 = 1 := by decide
    have hd1 : G.degree 1 = 2 := by decide
    rw [randomWalkLaplacian_apply_of_adj G hadj, G.normLapMatrix_apply_of_adj hadj, hd0, hd1] at h01
    norm_num at h01
  refine ⟨spectralRadius_eq_adjSpectralRadius G,
    SimpleGraph.adjSpectralRadius_pathGraph_three,
    hne,
    randomWalkLaplacian_similar_normLapMatrix G hdeg,
    charpoly_randomWalkLaplacian_eq_normLapMatrix G hdeg,
    hdir, ?_, ?_, ?_⟩
  · rw [dirichletForm_normLapMatrix_sqrtDeg_eq_lapMatrix, hdir]
  · rw [dirichletForm_randomWalkLaplacian_degInner_eq_lapMatrix, hdir]
  · rw [dirichletForm_randomWalkGenerator_degInner_eq_neg_lapMatrix, hdir]

end Witnesses

end SimpleGraph.LaplacianInterop

end
