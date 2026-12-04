module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Fan Chung's and Bauer's Directed Normalized Laplacians

Develops Bauer's (2012) directed normalized Laplacian and Fan Chung's (2005) directed normalized
Laplacian on finite weighted matrices `W : Matrix V V ℝ` and finite directed graphs `D : Digraph V`,
together with transition probability matrices, Perron stationary vectors, Dirichlet quadratic
identities, Chung's spectral gap, Chung's upper spectral comparison against transition eigenvalues,
isomorphism invariance, and concrete `[Nontrivial]` witnesses. All results are proved
unconditionally under standard Lean axioms.

## Main declarations

- `PaperLib.Matrix.invOutWeightDiag`, `PaperLib.Matrix.invInWeightDiag`,
  `PaperLib.Matrix.transitionProbMatrix`, `PaperLib.Matrix.revTransitionProbMatrix`,
  `PaperLib.Matrix.sum_revTransitionProbMatrix_row`,
  `PaperLib.Matrix.revTransitionProbMatrix_mem_rowStochastic`,
  `PaperLib.Matrix.bauerLaplacianMatrix`, `PaperLib.Matrix.bauerLaplacianOp`,
  `PaperLib.Matrix.bauerLaplacianOp_const`, `PaperLib.Matrix.bauerLaplacianMatrix_mulVec_const`,
  `PaperLib.Matrix.revBauerLaplacianMatrix`, `PaperLib.Matrix.revBauerLaplacianOp`
- `PaperLib.Matrix.chungPerronVec`, `PaperLib.Matrix.existsUnique_chungPerronVec`,
  `PaperLib.Matrix.chungLaplacian`, `PaperLib.Matrix.posSemidef_chungLaplacian`,
  `PaperLib.Matrix.chungLaplacian_mulVec_eq_zero_iff`, `PaperLib.Matrix.rank_chungLaplacian_eq`,
  `PaperLib.Matrix.chungSpectralGap`, `PaperLib.Matrix.chungSpectralGap_pos`,
  `PaperLib.Matrix.chungSpectralGap_le_dirichlet_rayleigh`,
  `PaperLib.Matrix.chungSpectralGap_le_one_sub_re_of_eigenvalue`
- `PaperLib.Digraph.transitionProbMatrix`, `PaperLib.Digraph.revTransitionProbMatrix`,
  `PaperLib.Digraph.bauerLaplacianMatrix`, `PaperLib.Digraph.chungPerronVec`,
  `PaperLib.Digraph.chungLaplacian`, `PaperLib.Digraph.chungSpectralGap`,
  `PaperLib.Digraph.Iso.chungSpectralGap_eq`,
  `PaperLib.Digraph.Iso.charpoly_bauerLaplacianMatrix_eq`,
  `PaperLib.Digraph.Iso.charpoly_transitionProbMatrix_eq`
- `PaperLib.Matrix.chungSpectralGap_directedCycle3`,
  `PaperLib.Digraph.chungLowerBoundCounterexample`,
  `PaperLib.Digraph.chungLowerBoundCounterexample_refutes_lower_bound`

## References

* F. Chung, *Laplacians and the Cheeger Inequality for Directed Graphs*, Annals of Combinatorics
  **9** (2005), 1–19, doi:10.1007/s00026-005-0237-z.
* F. Bauer, *Normalized graph Laplace operator for directed graphs*, Linear Algebra and its
  Applications **436** (2012), 4193–4222, doi:10.1016/j.laa.2012.01.020.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
* B. Bollobás, *Modern Graph Theory*, Springer, 1998, doi:10.1007/978-1-4612-0619-4.
-/

public section

open Finset Function Polynomial
open scoped Matrix ComplexOrder

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Transition Probability Matrices and Bauer's Directed Laplacian -/

section TransitionAndBauer

variable {V V' : Type*} [Fintype V]

/-- Diagonal matrix of inverse out-weights `(W.outWeight u)⁻¹` (with `0⁻¹ = 0`). -/
noncomputable def invOutWeightDiag (W : Matrix V V ℝ) : Matrix V V ℝ := by
  classical exact Matrix.diagonal fun u ↦ (W.outWeight u)⁻¹

/-- Definitional expansion of `PaperLib.Matrix.invOutWeightDiag`. -/
theorem invOutWeightDiag_def [DecidableEq V] (W : Matrix V V ℝ) :
    invOutWeightDiag W = Matrix.diagonal fun u ↦ (W.outWeight u)⁻¹ := by
  ext u v; by_cases h : u = v <;> simp [invOutWeightDiag, h]

@[simp, grind =]
theorem invOutWeightDiag_apply_self (W : Matrix V V ℝ) (u : V) :
    invOutWeightDiag W u u = (W.outWeight u)⁻¹ := by
  classical simp [invOutWeightDiag]

@[simp, grind =]
theorem invOutWeightDiag_apply_of_ne (W : Matrix V V ℝ) {u v : V} (h : u ≠ v) :
    invOutWeightDiag W u v = 0 := by
  classical simp [invOutWeightDiag, h]

theorem invOutWeightDiag_apply [DecidableEq V] (W : Matrix V V ℝ) (u v : V) :
    invOutWeightDiag W u v = if u = v then (W.outWeight u)⁻¹ else 0 := by
  rw [invOutWeightDiag_def, Matrix.diagonal_apply]

/-- At a vertex of zero out-weight, `invOutWeightDiag W u u = 0`. -/
theorem invOutWeightDiag_apply_of_outWeight_eq_zero {W : Matrix V V ℝ} {u : V}
    (h : W.outWeight u = 0) : invOutWeightDiag W u u = 0 := by simp [h]

/-- Diagonal matrix of inverse in-weights `(W.inWeight u)⁻¹` (with `0⁻¹ = 0`). -/
noncomputable def invInWeightDiag (W : Matrix V V ℝ) : Matrix V V ℝ := by
  classical exact Matrix.diagonal fun u ↦ (W.inWeight u)⁻¹

/-- Definitional expansion of `PaperLib.Matrix.invInWeightDiag`. -/
theorem invInWeightDiag_def [DecidableEq V] (W : Matrix V V ℝ) :
    invInWeightDiag W = Matrix.diagonal fun u ↦ (W.inWeight u)⁻¹ := by
  ext u v; by_cases h : u = v <;> simp [invInWeightDiag, h]

@[simp, grind =]
theorem invInWeightDiag_apply_self (W : Matrix V V ℝ) (u : V) :
    invInWeightDiag W u u = (W.inWeight u)⁻¹ := by
  classical simp [invInWeightDiag]

@[simp, grind =]
theorem invInWeightDiag_apply_of_ne (W : Matrix V V ℝ) {u v : V} (h : u ≠ v) :
    invInWeightDiag W u v = 0 := by
  classical simp [invInWeightDiag, h]

theorem invInWeightDiag_apply [DecidableEq V] (W : Matrix V V ℝ) (u v : V) :
    invInWeightDiag W u v = if u = v then (W.inWeight u)⁻¹ else 0 := by
  rw [invInWeightDiag_def, Matrix.diagonal_apply]

/-- Random-walk transition probability matrix `P = D_out⁻¹ * W`. -/
@[expose] noncomputable def transitionProbMatrix (W : Matrix V V ℝ) : Matrix V V ℝ :=
  invOutWeightDiag W * W

/-- Definitional expansion of `PaperLib.Matrix.transitionProbMatrix`. -/
theorem transitionProbMatrix_def (W : Matrix V V ℝ) :
    transitionProbMatrix W = invOutWeightDiag W * W := rfl

@[simp, grind =]
theorem transitionProbMatrix_apply (W : Matrix V V ℝ) (u v : V) :
    transitionProbMatrix W u v = (W.outWeight u)⁻¹ * W u v := by
  classical rw [transitionProbMatrix_def, invOutWeightDiag_def, Matrix.diagonal_mul]

/-- Every row of `transitionProbMatrix W` with nonzero out-weight sums to `1`. -/
theorem sum_transitionProbMatrix_row {W : Matrix V V ℝ} {u : V} (h : W.outWeight u ≠ 0) :
    ∑ v, transitionProbMatrix W u v = 1 := by
  simp_rw [transitionProbMatrix_apply, ← Finset.mul_sum, ← outWeight_def, inv_mul_cancel₀ h]

/-- Nonnegativity is preserved by `transitionProbMatrix`. -/
theorem isNonnegWeightMatrix_transitionProbMatrix {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) : (transitionProbMatrix W).IsNonnegWeightMatrix := fun u v ↦ by
  rw [transitionProbMatrix_apply]
  exact mul_nonneg (inv_nonneg.mpr (outWeight_nonneg hW u)) (hW u v)

/-- If `W` is nonnegative with nonzero out-weights everywhere, `transitionProbMatrix W` is
row-stochastic. -/
theorem transitionProbMatrix_mem_rowStochastic [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hout : ∀ u, W.outWeight u ≠ 0) :
    transitionProbMatrix W ∈ rowStochastic ℝ V :=
  mem_rowStochastic_iff_sum.mpr
    ⟨isNonnegWeightMatrix_transitionProbMatrix hW, fun u ↦ sum_transitionProbMatrix_row (hout u)⟩

/-- Reversed-degree transition matrix `P^{rev} = D_in⁻¹ * Wᵀ`. -/
@[expose] noncomputable def revTransitionProbMatrix (W : Matrix V V ℝ) : Matrix V V ℝ :=
  invInWeightDiag W * Wᵀ

/-- Definitional expansion of `PaperLib.Matrix.revTransitionProbMatrix`. -/
theorem revTransitionProbMatrix_def (W : Matrix V V ℝ) :
    revTransitionProbMatrix W = invInWeightDiag W * Wᵀ := rfl

@[simp, grind =]
theorem revTransitionProbMatrix_apply (W : Matrix V V ℝ) (u v : V) :
    revTransitionProbMatrix W u v = (W.inWeight u)⁻¹ * W v u := by
  classical
  rw [revTransitionProbMatrix_def, invInWeightDiag_def, Matrix.diagonal_mul,
    Matrix.transpose_apply]

/-- `revTransitionProbMatrix W` equals `transitionProbMatrix Wᵀ`. -/
theorem revTransitionProbMatrix_eq_transitionProbMatrix_transpose (W : Matrix V V ℝ) :
    revTransitionProbMatrix W = transitionProbMatrix Wᵀ := by
  ext u v; simp [revTransitionProbMatrix_apply, transitionProbMatrix_apply]

/-- Every row of `revTransitionProbMatrix W` with nonzero in-weight sums to `1`. -/
theorem sum_revTransitionProbMatrix_row {W : Matrix V V ℝ} {u : V} (h : W.inWeight u ≠ 0) :
    ∑ v, revTransitionProbMatrix W u v = 1 := by
  simp_rw [revTransitionProbMatrix_apply, ← Finset.mul_sum, ← inWeight_def, inv_mul_cancel₀ h]

/-- Nonnegativity is preserved by `revTransitionProbMatrix`. -/
theorem isNonnegWeightMatrix_revTransitionProbMatrix {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) : (revTransitionProbMatrix W).IsNonnegWeightMatrix := fun u v ↦ by
  rw [revTransitionProbMatrix_apply]
  exact mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun i _ ↦ hW i u)) (hW v u)

/-- If `W` is nonnegative with nonzero in-weights everywhere, `revTransitionProbMatrix W` is
row-stochastic. -/
theorem revTransitionProbMatrix_mem_rowStochastic [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hin : ∀ u, W.inWeight u ≠ 0) :
    revTransitionProbMatrix W ∈ rowStochastic ℝ V :=
  mem_rowStochastic_iff_sum.mpr ⟨isNonnegWeightMatrix_revTransitionProbMatrix hW,
    fun u ↦ sum_revTransitionProbMatrix_row (hin u)⟩

private lemma bauerOp_eq_mulVec_aux (A : Matrix V V ℝ) (d : V → ℝ)
    (op : (V → ℂ) →ₗ[ℂ] (V → ℂ))
    (hop : ∀ g v, op g v = if d v = 0 then 0 else g v - (d v : ℂ)⁻¹ * ∑ u, (A v u : ℂ) * g u)
    (M : Matrix V V ℝ)
    (hM : ∀ [DecidableEq V] v u,
      M v u = if d v = 0 then 0 else (if v = u then 1 else 0) - (d v)⁻¹ * A v u)
    (f : V → ℂ) : op f = (M.map Complex.ofReal) *ᵥ f := by
  classical
  ext v; rw [hop f v, Matrix.mulVec, dotProduct]
  by_cases hv : d v = 0
  · simp [hv, hM]
  · simp only [hv, ↓reduceIte, Matrix.map_apply, hM]
    have hterm (u : V) :
        ((if v = u then (1 : ℝ) else 0) - (d v)⁻¹ * A v u : ℝ) * f u =
          (if v = u then f u else 0) - (d v : ℂ)⁻¹ * ((A v u : ℂ) * f u) := by
      by_cases hvu : v = u <;> simp [hvu, sub_mul, mul_assoc]
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum]

/-- Bauer's directed normalized Laplacian matrix `Δ_W`: row `v` is `0` when `W.inWeight v = 0`,
and otherwise agrees with row `v` of `1 - revTransitionProbMatrix W`, with `(v, u)`-entry
`δ_{vu} - (W.inWeight v)⁻¹ * W u v`. -/
noncomputable def bauerLaplacianMatrix (W : Matrix V V ℝ) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun v u ↦
    if W.inWeight v = 0 then 0 else (if v = u then 1 else 0) - (W.inWeight v)⁻¹ * W u v

/-- Definitional expansion of `PaperLib.Matrix.bauerLaplacianMatrix`. -/
theorem bauerLaplacianMatrix_def [DecidableEq V] (W : Matrix V V ℝ) :
    bauerLaplacianMatrix W = Matrix.of fun v u ↦
      if W.inWeight v = 0 then 0 else (if v = u then 1 else 0) - (W.inWeight v)⁻¹ * W u v := by
  ext v u; by_cases h : v = u <;> simp [bauerLaplacianMatrix, h]

@[simp, grind =]
theorem bauerLaplacianMatrix_apply [DecidableEq V] (W : Matrix V V ℝ) (v u : V) :
    bauerLaplacianMatrix W v u =
      if W.inWeight v = 0 then 0 else (if v = u then 1 else 0) - (W.inWeight v)⁻¹ * W u v := by
  rw [bauerLaplacianMatrix_def, Matrix.of_apply]

/-- When every vertex has nonzero in-weight,
`bauerLaplacianMatrix W = 1 - revTransitionProbMatrix W`. -/
theorem bauerLaplacianMatrix_eq_one_sub [DecidableEq V] {W : Matrix V V ℝ}
    (hin : ∀ v, W.inWeight v ≠ 0) :
    bauerLaplacianMatrix W = 1 - revTransitionProbMatrix W := by
  ext v u; simp [hin v, Matrix.one_apply]

/-- Bauer's directed normalized Laplacian as a `ℂ`-linear operator on `V → ℂ`. -/
@[expose] noncomputable def bauerLaplacianOp (W : Matrix V V ℝ) : (V → ℂ) →ₗ[ℂ] (V → ℂ) where
  toFun f v :=
    if W.inWeight v = 0 then 0 else f v - (W.inWeight v : ℂ)⁻¹ * ∑ u, (W u v : ℂ) * f u
  map_add' f g := by
    ext v; by_cases hv : W.inWeight v = 0
    · simp [hv]
    · simp only [hv, ↓reduceIte, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  map_smul' c f := by
    ext v; by_cases hv : W.inWeight v = 0
    · simp [hv]
    · simp only [hv, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      simp_rw [← mul_assoc, mul_comm _ c, mul_assoc, ← Finset.mul_sum]; ring

@[simp, grind =]
theorem bauerLaplacianOp_apply (W : Matrix V V ℝ) (f : V → ℂ) (v : V) :
    bauerLaplacianOp W f v =
      if W.inWeight v = 0 then 0 else f v - (W.inWeight v : ℂ)⁻¹ * ∑ u, (W u v : ℂ) * f u := rfl

/-- Bauer's Laplacian operator coincides with multiplication by `bauerLaplacianMatrix W`. -/
theorem bauerLaplacianOp_eq_mulVec (W : Matrix V V ℝ) (f : V → ℂ) :
    bauerLaplacianOp W f = ((bauerLaplacianMatrix W).map Complex.ofReal) *ᵥ f :=
  bauerOp_eq_mulVec_aux Wᵀ W.inWeight (bauerLaplacianOp W) (fun _ _ ↦ rfl)
    (bauerLaplacianMatrix W) (fun _ _ ↦ bauerLaplacianMatrix_apply W _ _) f

/-- Bauer's Laplacian operator annihilates constant functions. -/
theorem bauerLaplacianOp_const (W : Matrix V V ℝ) (c : ℂ) :
    bauerLaplacianOp W (fun _ ↦ c) = 0 := by
  ext v; rw [bauerLaplacianOp_apply, Pi.zero_apply]
  split_ifs with hv
  · rfl
  · simp_rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← inWeight_def]
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hv), one_mul, sub_self]

/-- Bauer's Laplacian matrix annihilates constant vectors. -/
theorem bauerLaplacianMatrix_mulVec_const (W : Matrix V V ℝ) (c : ℝ) :
    bauerLaplacianMatrix W *ᵥ (fun _ ↦ c) = 0 := by
  ext v; apply Complex.ofReal_injective
  have h := congrFun (bauerLaplacianOp_eq_mulVec W (fun _ ↦ (c : ℂ))).symm v
  rw [bauerLaplacianOp_const, Pi.zero_apply] at h
  simpa [Matrix.mulVec, dotProduct, Complex.ofReal_sum] using h

/-- Out-weight variant `Δ_W^{rev}` of Bauer's directed normalized Laplacian matrix. -/
noncomputable def revBauerLaplacianMatrix (W : Matrix V V ℝ) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun v u ↦
    if W.outWeight v = 0 then 0 else (if v = u then 1 else 0) - (W.outWeight v)⁻¹ * W v u

/-- Definitional expansion of `PaperLib.Matrix.revBauerLaplacianMatrix`. -/
theorem revBauerLaplacianMatrix_def [DecidableEq V] (W : Matrix V V ℝ) :
    revBauerLaplacianMatrix W =
      Matrix.of fun v u ↦
        if W.outWeight v = 0 then 0
        else (if v = u then 1 else 0) - (W.outWeight v)⁻¹ * W v u := by
  ext v u; by_cases h : v = u <;> simp [revBauerLaplacianMatrix, h]

@[simp, grind =]
theorem revBauerLaplacianMatrix_apply [DecidableEq V] (W : Matrix V V ℝ) (v u : V) :
    revBauerLaplacianMatrix W v u =
      if W.outWeight v = 0 then 0
      else (if v = u then 1 else 0) - (W.outWeight v)⁻¹ * W v u := by
  rw [revBauerLaplacianMatrix_def, Matrix.of_apply]

/-- When every vertex has nonzero out-weight,
`revBauerLaplacianMatrix W = 1 - transitionProbMatrix W`. -/
theorem revBauerLaplacianMatrix_eq_one_sub [DecidableEq V] {W : Matrix V V ℝ}
    (hout : ∀ v, W.outWeight v ≠ 0) :
    revBauerLaplacianMatrix W = 1 - transitionProbMatrix W := by
  ext v u; simp [hout v, Matrix.one_apply]

/-- `bauerLaplacianMatrix W` coincides with `revBauerLaplacianMatrix Wᵀ`. -/
theorem bauerLaplacianMatrix_eq_revBauerLaplacianMatrix_transpose (W : Matrix V V ℝ) :
    bauerLaplacianMatrix W = revBauerLaplacianMatrix Wᵀ := by
  classical
  ext v u; by_cases hv : W.inWeight v = 0 <;>
    simp [hv, bauerLaplacianMatrix_apply, revBauerLaplacianMatrix_apply]

/-- Out-weight variant `Δ_W^{rev}` of Bauer's directed normalized Laplacian operator. -/
@[expose] noncomputable def revBauerLaplacianOp (W : Matrix V V ℝ) : (V → ℂ) →ₗ[ℂ] (V → ℂ) where
  toFun f v :=
    if W.outWeight v = 0 then 0 else f v - (W.outWeight v : ℂ)⁻¹ * ∑ u, (W v u : ℂ) * f u
  map_add' f g := by
    ext v; by_cases hv : W.outWeight v = 0
    · simp [hv]
    · simp only [hv, ↓reduceIte, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
  map_smul' c f := by
    ext v; by_cases hv : W.outWeight v = 0
    · simp [hv]
    · simp only [hv, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      simp_rw [← mul_assoc, mul_comm _ c, mul_assoc, ← Finset.mul_sum]; ring

@[simp, grind =]
theorem revBauerLaplacianOp_apply (W : Matrix V V ℝ) (f : V → ℂ) (v : V) :
    revBauerLaplacianOp W f v =
      if W.outWeight v = 0 then 0 else f v - (W.outWeight v : ℂ)⁻¹ * ∑ u, (W v u : ℂ) * f u := rfl

/-- `bauerLaplacianOp W` coincides with `revBauerLaplacianOp Wᵀ`. -/
theorem bauerLaplacianOp_eq_revBauerLaplacianOp_transpose (W : Matrix V V ℝ) :
    bauerLaplacianOp W = revBauerLaplacianOp Wᵀ := by
  ext f v
  by_cases hv : W.inWeight v = 0 <;> simp [hv, bauerLaplacianOp_apply, revBauerLaplacianOp_apply]

/-- `revBauerLaplacianOp W` coincides with multiplication by `revBauerLaplacianMatrix W`. -/
theorem revBauerLaplacianOp_eq_mulVec (W : Matrix V V ℝ) (f : V → ℂ) :
    revBauerLaplacianOp W f = ((revBauerLaplacianMatrix W).map Complex.ofReal) *ᵥ f :=
  bauerOp_eq_mulVec_aux W W.outWeight (revBauerLaplacianOp W) (fun _ _ ↦ rfl)
    (revBauerLaplacianMatrix W) (fun _ _ ↦ revBauerLaplacianMatrix_apply W _ _) f

/-- `revBauerLaplacianOp W` annihilates constant functions. -/
theorem revBauerLaplacianOp_const (W : Matrix V V ℝ) (c : ℂ) :
    revBauerLaplacianOp W (fun _ ↦ c) = 0 := by
  rw [show revBauerLaplacianOp W = bauerLaplacianOp Wᵀ from
    (bauerLaplacianOp_eq_revBauerLaplacianOp_transpose Wᵀ).symm]
  exact bauerLaplacianOp_const Wᵀ c

/-- `revBauerLaplacianMatrix W` annihilates constant vectors. -/
theorem revBauerLaplacianMatrix_mulVec_const (W : Matrix V V ℝ) (c : ℝ) :
    revBauerLaplacianMatrix W *ᵥ (fun _ ↦ c) = 0 := by
  rw [show revBauerLaplacianMatrix W = bauerLaplacianMatrix Wᵀ from
    (bauerLaplacianMatrix_eq_revBauerLaplacianMatrix_transpose Wᵀ).symm]
  exact bauerLaplacianMatrix_mulVec_const Wᵀ c

/-! #### Reindexing invariance for transition and Bauer matrices -/

variable [Fintype V']

/-- Principal reindexing commutes with `transitionProbMatrix`. -/
theorem transitionProbMatrix_submatrix_equiv (W : Matrix V V ℝ) (e : V' ≃ V) :
    transitionProbMatrix (W.submatrix e e) = (transitionProbMatrix W).submatrix e e := by
  ext u v; simp [Matrix.submatrix_apply]

/-- Principal reindexing commutes with `revTransitionProbMatrix`. -/
theorem revTransitionProbMatrix_submatrix_equiv (W : Matrix V V ℝ) (e : V' ≃ V) :
    revTransitionProbMatrix (W.submatrix e e) = (revTransitionProbMatrix W).submatrix e e := by
  ext u v; simp [Matrix.submatrix_apply]

/-- Principal reindexing commutes with `bauerLaplacianMatrix`. -/
theorem bauerLaplacianMatrix_submatrix_equiv (W : Matrix V V ℝ) (e : V' ≃ V) :
    bauerLaplacianMatrix (W.submatrix e e) = (bauerLaplacianMatrix W).submatrix e e := by
  classical ext v u; simp [e.apply_eq_iff_eq]

/-- Principal reindexing commutes with `revBauerLaplacianMatrix`. -/
theorem revBauerLaplacianMatrix_submatrix_equiv (W : Matrix V V ℝ) (e : V' ≃ V) :
    revBauerLaplacianMatrix (W.submatrix e e) = (revBauerLaplacianMatrix W).submatrix e e := by
  classical ext v u; simp [e.apply_eq_iff_eq]

end TransitionAndBauer

/-! ### 2. Perron Vector, Chung's Directed Normalized Laplacian, and Spectral Gap -/

section PerronVector

variable {V : Type*} [Fintype V]

/-- For a strongly connected nonnegative weight matrix on a nontrivial finite vertex type, every
vertex has strictly positive out-weight. -/
theorem outWeight_pos_of_isStronglyConnected [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) (u : V) :
    0 < W.outWeight u := by
  obtain ⟨v, huv⟩ := exists_ne u
  obtain ⟨w, huw, _⟩ := Relation.TransGen.head'_iff.mp
    ((Relation.reflTransGen_iff_eq_or_transGen.mp (hsc u v)).resolve_left huv)
  rw [supportDigraph_adj] at huw
  rw [outWeight_def]
  exact Finset.sum_pos' (fun j _ ↦ hW u j) ⟨w, Finset.mem_univ w, huw⟩

/-- For a strongly connected nonnegative weight matrix on a nontrivial finite vertex type, every
vertex has strictly positive in-weight. -/
theorem inWeight_pos_of_isStronglyConnected [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) (v : V) :
    0 < W.inWeight v := by
  rw [← outWeight_transpose]
  exact outWeight_pos_of_isStronglyConnected (isNonnegWeightMatrix_transpose_iff.mpr hW)
    (isStronglyConnected_transpose_iff.mpr hsc) v

/-- The transition probability matrix `transitionProbMatrix W` of a strongly connected nonnegative
weight matrix on a nontrivial finite vertex type is irreducible. -/
theorem isIrreducible_transitionProbMatrix [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) :
    Matrix.IsIrreducible (transitionProbMatrix W) := by
  have hPnn := isNonnegWeightMatrix_transitionProbMatrix hW
  rw [isIrreducible_iff_isStronglyConnected_supportDigraph hPnn]
  have hsup : (transitionProbMatrix W).supportDigraph = W.supportDigraph := by
    ext u v
    simp only [supportDigraph_adj, transitionProbMatrix_apply]
    exact mul_pos_iff_of_pos_left
      (inv_pos.mpr (outWeight_pos_of_isStronglyConnected hW hsc u))
  rw [_root_.Digraph.isStronglyConnected_iff_forall_reflTransGen, hsup]
  exact hsc

/-- **Existence and uniqueness of the normalized left Perron vector**: for a strongly connected
nonnegative weight matrix `W` on a nontrivial finite vertex type, there is a unique strictly
positive probability vector `φ : V → ℝ` satisfying `φ ᵥ* transitionProbMatrix W = φ`. -/
theorem existsUnique_chungPerronVec [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) :
    ∃! φ : V → ℝ, (∀ v, 0 < φ v) ∧ ∑ v, φ v = 1 ∧ φ ᵥ* transitionProbMatrix W = φ := by
  classical
  have hout : ∀ u, W.outWeight u ≠ 0 :=
    fun u ↦ (outWeight_pos_of_isStronglyConnected hW hsc u).ne'
  exact existsUnique_stationaryVec_of_isIrreducible_rowStochastic
    (transitionProbMatrix_mem_rowStochastic hW hout)
    (isIrreducible_transitionProbMatrix hW hsc)

/-- The normalized left Perron vector `φ` of `transitionProbMatrix W`. -/
noncomputable def chungPerronVec (W : Matrix V V ℝ) : V → ℝ := by
  classical
  exact if h : ∃ φ : V → ℝ, (∀ v, 0 < φ v) ∧ ∑ v, φ v = 1 ∧ φ ᵥ* transitionProbMatrix W = φ
    then h.choose else 0

/-- Definitional characterization of `PaperLib.Matrix.chungPerronVec`. -/
theorem chungPerronVec_def [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) :
    chungPerronVec W = (existsUnique_chungPerronVec hW hsc).exists.choose := by
  classical
  have hex : ∃ φ : V → ℝ, (∀ v, 0 < φ v) ∧ ∑ v, φ v = 1 ∧ φ ᵥ* transitionProbMatrix W = φ :=
    (existsUnique_chungPerronVec hW hsc).exists
  simp [chungPerronVec, hex]

/-- Every entry of `chungPerronVec W` is strictly positive. -/
theorem chungPerronVec_pos [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) (v : V) :
    0 < chungPerronVec W v := by
  rw [chungPerronVec_def hW hsc]; exact (existsUnique_chungPerronVec hW hsc).exists.choose_spec.1 v

/-- The entries of `chungPerronVec W` sum to `1`. -/
theorem sum_chungPerronVec [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) :
    ∑ v, chungPerronVec W v = 1 := by
  rw [chungPerronVec_def hW hsc]
  exact (existsUnique_chungPerronVec hW hsc).exists.choose_spec.2.1

/-- Left stationarity: `chungPerronVec W ᵥ* transitionProbMatrix W = chungPerronVec W`. -/
theorem vecMul_chungPerronVec_transitionProbMatrix [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) :
    chungPerronVec W ᵥ* transitionProbMatrix W = chungPerronVec W := by
  rw [chungPerronVec_def hW hsc]
  exact (existsUnique_chungPerronVec hW hsc).exists.choose_spec.2.2

/-- Any positive probability vector fixed on the left by `transitionProbMatrix W` equals
`chungPerronVec W`. -/
theorem eq_chungPerronVec_of_pos_of_sum_eq_one [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) {φ : V → ℝ}
    (hpos : ∀ v, 0 < φ v) (hsum : ∑ v, φ v = 1)
    (heig : φ ᵥ* transitionProbMatrix W = φ) : φ = chungPerronVec W := by
  obtain ⟨_, -, huniq⟩ := existsUnique_chungPerronVec hW hsc
  exact (huniq φ ⟨hpos, hsum, heig⟩).trans
    (huniq (chungPerronVec W) ⟨chungPerronVec_pos hW hsc, sum_chungPerronVec hW hsc,
      vecMul_chungPerronVec_transitionProbMatrix hW hsc⟩).symm

end PerronVector

section ChungLaplacian

variable {V V' : Type*} [Fintype V]

/-- Diagonal matrix `Φ^{1/2}` with diagonal entries `Real.sqrt (chungPerronVec W v)`. -/
noncomputable def sqrtPerronDiag (W : Matrix V V ℝ) : Matrix V V ℝ := by
  classical exact Matrix.diagonal fun v ↦ Real.sqrt (chungPerronVec W v)

/-- Diagonal matrix `Φ^{-1/2}` with diagonal entries `(Real.sqrt (chungPerronVec W v))⁻¹`. -/
noncomputable def invSqrtPerronDiag (W : Matrix V V ℝ) : Matrix V V ℝ := by
  classical exact Matrix.diagonal fun v ↦ (Real.sqrt (chungPerronVec W v))⁻¹

theorem sqrtPerronDiag_def [DecidableEq V] (W : Matrix V V ℝ) :
    sqrtPerronDiag W = Matrix.diagonal fun v ↦ Real.sqrt (chungPerronVec W v) := by
  ext u v; by_cases h : u = v <;> simp [sqrtPerronDiag, h]

theorem invSqrtPerronDiag_def [DecidableEq V] (W : Matrix V V ℝ) :
    invSqrtPerronDiag W = Matrix.diagonal fun v ↦ (Real.sqrt (chungPerronVec W v))⁻¹ := by
  ext u v; by_cases h : u = v <;> simp [invSqrtPerronDiag, h]

/-- Fan Chung's directed normalized Laplacian matrix:
`1 - (1 / 2 : ℝ) • (Φ^{1/2} * P * Φ^{-1/2} + Φ^{-1/2} * Pᵀ * Φ^{1/2})`. -/
noncomputable def chungLaplacian (W : Matrix V V ℝ) : Matrix V V ℝ := by
  classical
  exact 1 - (1 / 2 : ℝ) •
    (sqrtPerronDiag W * transitionProbMatrix W * invSqrtPerronDiag W +
      invSqrtPerronDiag W * (transitionProbMatrix W)ᵀ * sqrtPerronDiag W)

/-- Definitional expansion of `PaperLib.Matrix.chungLaplacian`. -/
theorem chungLaplacian_def [DecidableEq V] (W : Matrix V V ℝ) :
    chungLaplacian W = 1 - (1 / 2 : ℝ) •
      (sqrtPerronDiag W * transitionProbMatrix W * invSqrtPerronDiag W +
        invSqrtPerronDiag W * (transitionProbMatrix W)ᵀ * sqrtPerronDiag W) := by
  ext u v; by_cases h : u = v <;> simp [chungLaplacian, h]

/-- Entrywise formula for `chungLaplacian W`. -/
theorem chungLaplacian_apply [DecidableEq V] (W : Matrix V V ℝ) (u v : V) :
    chungLaplacian W u v = (if u = v then 1 else 0) - (1 / 2 : ℝ) *
      (Real.sqrt (chungPerronVec W u) * transitionProbMatrix W u v *
          (Real.sqrt (chungPerronVec W v))⁻¹ +
        (Real.sqrt (chungPerronVec W u))⁻¹ * transitionProbMatrix W v u *
          Real.sqrt (chungPerronVec W v)) := by
  rw [chungLaplacian_def, sqrtPerronDiag_def, invSqrtPerronDiag_def]
  simp [Matrix.one_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- Fan Chung's directed normalized Laplacian `chungLaplacian W` is symmetric. -/
theorem isSymm_chungLaplacian (W : Matrix V V ℝ) : (chungLaplacian W).IsSymm := by
  classical
  ext u v
  rw [Matrix.transpose_apply, chungLaplacian_apply, chungLaplacian_apply, eq_comm (a := v) (b := u)]
  ring

/-- Fan Chung's directed normalized Laplacian `chungLaplacian W` is Hermitian. -/
theorem isHermitian_chungLaplacian (W : Matrix V V ℝ) : (chungLaplacian W).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_chungLaplacian W)

private noncomputable def perronFlowMatrix (W : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ chungPerronVec W u * transitionProbMatrix W u v

private lemma perronFlowMatrix_outWeight [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) (u : V) :
    (perronFlowMatrix W).outWeight u = chungPerronVec W u := by
  rw [outWeight_def]
  simp only [perronFlowMatrix, Matrix.of_apply, ← Finset.mul_sum]
  rw [sum_transitionProbMatrix_row (outWeight_pos_of_isStronglyConnected hW hsc u).ne', mul_one]

private lemma perronFlowMatrix_isWeightBalanced [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) :
    (perronFlowMatrix W).IsWeightBalanced := fun v ↦ by
  rw [perronFlowMatrix_outWeight hW hsc v, inWeight_def]
  have h := congrFun (vecMul_chungPerronVec_transitionProbMatrix hW hsc) v
  simpa [perronFlowMatrix, Matrix.vecMul, dotProduct] using h.symm

private lemma perronFlowMatrix_isStronglyConnected [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) :
    (perronFlowMatrix W).IsStronglyConnected := by
  have hsup : (perronFlowMatrix W).supportDigraph = W.supportDigraph := by
    ext u v
    simp only [supportDigraph_adj, perronFlowMatrix, Matrix.of_apply, transitionProbMatrix_apply]
    rw [mul_pos_iff_of_pos_left (chungPerronVec_pos hW hsc u),
      mul_pos_iff_of_pos_left (inv_pos.mpr (outWeight_pos_of_isStronglyConnected hW hsc u))]
  rwa [isStronglyConnected_iff, hsup]

private lemma chungLaplacian_eq_invSqrt_symOutLaplacian [DecidableEq V] [Nontrivial V]
    {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) :
    chungLaplacian W =
      invSqrtPerronDiag W * (perronFlowMatrix W).symOutLaplacian * invSqrtPerronDiag W := by
  ext u v
  rw [invSqrtPerronDiag_def, Matrix.mul_diagonal, Matrix.diagonal_mul, chungLaplacian_apply,
    symOutLaplacian_apply, perronFlowMatrix_outWeight hW hsc u]
  simp only [perronFlowMatrix, Matrix.of_apply]
  have hu : Real.sqrt (chungPerronVec W u) ≠ 0 :=
    (Real.sqrt_pos.mpr (chungPerronVec_pos hW hsc u)).ne'
  have hv : Real.sqrt (chungPerronVec W v) ≠ 0 :=
    (Real.sqrt_pos.mpr (chungPerronVec_pos hW hsc v)).ne'
  have hsu := Real.sq_sqrt (chungPerronVec_pos hW hsc u).le
  have hsv := Real.sq_sqrt (chungPerronVec_pos hW hsc v).le
  by_cases huv : u = v
  · subst huv; simp only [↓reduceIte]; field_simp [hu]; rw [hsu]; ring
  · simp only [huv, ↓reduceIte]; field_simp [hu, hv]; rw [hsu, hsv]; ring

private lemma dotProduct_sqrt_mul_left [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) (g : V → ℝ) :
    (fun v ↦ Real.sqrt (chungPerronVec W v) * g v) ⬝ᵥ (fun v ↦ Real.sqrt (chungPerronVec W v)) =
      ∑ v, chungPerronVec W v * g v :=
  Finset.sum_congr rfl fun v _ ↦ by
    rw [mul_right_comm, Real.mul_self_sqrt (chungPerronVec_pos hW hsc v).le]

private lemma dotProduct_sqrt_mul_self [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) (g : V → ℝ) :
    (fun v ↦ Real.sqrt (chungPerronVec W v) * g v) ⬝ᵥ
        (fun v ↦ Real.sqrt (chungPerronVec W v) * g v) =
      ∑ v, chungPerronVec W v * (g v) ^ 2 :=
  Finset.sum_congr rfl fun v _ ↦ by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (chungPerronVec_pos hW hsc v).le, sq]

/-- The vector `v ↦ √(chungPerronVec W v)` lies in the right kernel of `chungLaplacian W`. -/
theorem chungLaplacian_mulVec_sqrtPerronVec [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) :
    chungLaplacian W *ᵥ (fun v ↦ Real.sqrt (chungPerronVec W v)) = 0 := by
  classical
  have hinv : invSqrtPerronDiag W *ᵥ (fun v ↦ Real.sqrt (chungPerronVec W v)) = fun _ ↦ 1 := by
    ext v; rw [invSqrtPerronDiag_def, Matrix.mulVec_diagonal]
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (chungPerronVec_pos hW hsc v)).ne'
  rw [chungLaplacian_eq_invSqrt_symOutLaplacian hW hsc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hinv,
    symOutLaplacian_mulVec_const (perronFlowMatrix_isWeightBalanced hW hsc) 1, Matrix.mulVec_zero]

/-- **Dirichlet quadratic form identity** for Fan Chung's directed normalized Laplacian. -/
theorem dotProduct_chungLaplacian_mulVec_eq [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) (g : V → ℝ) :
    (fun v ↦ Real.sqrt (chungPerronVec W v) * g v) ⬝ᵥ
        (chungLaplacian W *ᵥ (fun v ↦ Real.sqrt (chungPerronVec W v) * g v)) =
      (1 / 2 : ℝ) * ∑ u, ∑ v,
        chungPerronVec W u * transitionProbMatrix W u v * (g u - g v) ^ 2 := by
  classical
  let f : V → ℝ := fun v ↦ Real.sqrt (chungPerronVec W v) * g v
  have hinv : invSqrtPerronDiag W *ᵥ f = g := by
    ext v; rw [invSqrtPerronDiag_def, Matrix.mulVec_diagonal]
    simp [f, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (chungPerronVec_pos hW hsc v)).ne']
  have hsym : (invSqrtPerronDiag W).IsSymm := by
    rw [invSqrtPerronDiag_def]; exact Matrix.isSymm_diagonal _
  have hquad : f ⬝ᵥ (chungLaplacian W *ᵥ f) = g ⬝ᵥ ((perronFlowMatrix W).symOutLaplacian *ᵥ g) := by
    rw [chungLaplacian_eq_invSqrt_symOutLaplacian hW hsc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      show f ᵥ* invSqrtPerronDiag W = invSqrtPerronDiag W *ᵥ f by
        rw [← Matrix.vecMul_transpose, hsym.eq], hinv]
  rw [hquad, dotProduct_symOutLaplacian_mulVec_eq_dirichlet
    (perronFlowMatrix_isWeightBalanced hW hsc)]
  simp only [perronFlowMatrix, Matrix.of_apply, one_div]

/-- Fan Chung's directed normalized Laplacian is positive semidefinite. -/
theorem posSemidef_chungLaplacian [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) :
    (chungLaplacian W).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_chungLaplacian W) fun f ↦ ?_
  let g : V → ℝ := fun v ↦ (Real.sqrt (chungPerronVec W v))⁻¹ * f v
  have hf : f = fun v ↦ Real.sqrt (chungPerronVec W v) * g v := by
    ext v; simp [g, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (chungPerronVec_pos hW hsc v)).ne']
  rw [star_trivial, hf, dotProduct_chungLaplacian_mulVec_eq hW hsc g]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
    mul_nonneg (mul_nonneg (chungPerronVec_pos hW hsc u).le
      (isNonnegWeightMatrix_transitionProbMatrix hW u v)) (sq_nonneg _))

/-- **Kernel characterization**: `chungLaplacian W *ᵥ f = 0` iff `f` is a scalar multiple of
`v ↦ √(chungPerronVec W v)`. -/
theorem chungLaplacian_mulVec_eq_zero_iff [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) (f : V → ℝ) :
    chungLaplacian W *ᵥ f = 0 ↔ ∃ c : ℝ, f = c • (fun v ↦ Real.sqrt (chungPerronVec W v)) := by
  classical
  constructor
  · intro hf
    let g : V → ℝ := fun v ↦ (Real.sqrt (chungPerronVec W v))⁻¹ * f v
    have hfg : f = fun v ↦ Real.sqrt (chungPerronVec W v) * g v := by
      ext v; simp [g, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (chungPerronVec_pos hW hsc v)).ne']
    have hdir : (1 / 2 : ℝ) * ∑ u, ∑ v,
        chungPerronVec W u * transitionProbMatrix W u v * (g u - g v) ^ 2 = 0 := by
      rw [← dotProduct_chungLaplacian_mulVec_eq hW hsc g, ← hfg, hf, dotProduct_zero]
    have hquad : g ⬝ᵥ ((perronFlowMatrix W).symOutLaplacian *ᵥ g) = 0 := by
      rw [dotProduct_symOutLaplacian_mulVec_eq_dirichlet
        (perronFlowMatrix_isWeightBalanced hW hsc)]
      simpa [perronFlowMatrix, one_div] using hdir
    rw [dotProduct_symOutLaplacian_mulVec] at hquad
    have hnn : (perronFlowMatrix W).IsNonnegWeightMatrix := fun u v ↦
      mul_nonneg (chungPerronVec_pos hW hsc u).le (isNonnegWeightMatrix_transitionProbMatrix hW u v)
    obtain ⟨c, hc⟩ := eq_const_of_dotProduct_outLaplacian_eq_zero hnn
      (perronFlowMatrix_isWeightBalanced hW hsc) (perronFlowMatrix_isStronglyConnected hW hsc) hquad
    exact ⟨c, by rw [hfg, hc]; ext v; simp [mul_comm]⟩
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, chungLaplacian_mulVec_sqrtPerronVec hW hsc, smul_zero]

/-- Rank of `chungLaplacian W` is `Fintype.card V - 1`. -/
theorem rank_chungLaplacian_eq [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) :
    (chungLaplacian W).rank = Fintype.card V - 1 := by
  classical
  let s : V → ℝ := fun v ↦ Real.sqrt (chungPerronVec W v)
  have hker : LinearMap.ker (chungLaplacian W).toLin' = ℝ ∙ s := by
    ext f
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Submodule.mem_span_singleton,
      chungLaplacian_mulVec_eq_zero_iff hW hsc f]
    simp only [s, eq_comm]
  obtain ⟨v₀⟩ := ‹Nontrivial V›.to_nonempty
  have hs0 : s ≠ 0 := fun h ↦
    (Real.sqrt_pos.mpr (chungPerronVec_pos hW hsc v₀)).ne' (congrFun h v₀)
  have hrank := Matrix.rank_eq_finrank_range_toLin (chungLaplacian W)
    (Pi.basisFun ℝ V) (Pi.basisFun ℝ V)
  rw [Matrix.toLin_eq_toLin'] at hrank
  have hdim := LinearMap.finrank_range_add_finrank_ker (chungLaplacian W).toLin'
  rw [← hrank, hker, finrank_span_singleton hs0, Module.finrank_fintype_fun_eq_card] at hdim
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos; omega

/-- Fan Chung's spectral gap `λ(W)`: the smallest nonzero eigenvalue of `chungLaplacian W`. -/
noncomputable def chungSpectralGap (W : Matrix V V ℝ) : ℝ := by
  classical
  exact if h : 2 ≤ Fintype.card V then
    (isHermitian_chungLaplacian W).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩
  else 0

/-- Characterization of `chungSpectralGap W` via `eigenvalues₀`. -/
theorem chungSpectralGap_eq_eigenvalues₀ [DecidableEq V] [Nontrivial V] (W : Matrix V V ℝ) :
    chungSpectralGap W =
      (isHermitian_chungLaplacian W).eigenvalues₀
        ⟨Fintype.card V - 2, by have := Fintype.one_lt_card (α := V); omega⟩ := by
  classical
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  simp only [chungSpectralGap, h2, ↓reduceDIte]; congr 1

private lemma eigenvalues_apply_equivOfCardEq [DecidableEq V] (A : Matrix V V ℝ)
    (hA : A.IsHermitian) (k : Fin (Fintype.card V)) :
    hA.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) k) =
      hA.eigenvalues₀ k := by simp [Matrix.IsHermitian.eigenvalues]

private lemma posSemidef_eigenvalues₀_nonneg [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.PosSemidef) (k : Fin (Fintype.card V)) :
    0 ≤ hA.isHermitian.eigenvalues₀ k := by
  rw [← eigenvalues_apply_equivOfCardEq A hA.isHermitian k]; exact hA.eigenvalues_nonneg _

private lemma eigenvalues₀_chungLaplacian_last [DecidableEq V] [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) :
    (isHermitian_chungLaplacian W).eigenvalues₀
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 0 := by
  have hpsd := posSemidef_chungLaplacian hW hsc
  let hL := isHermitian_chungLaplacian W
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  obtain ⟨v₀⟩ := ‹Nontrivial V›.to_nonempty
  have hs0 : (fun v ↦ Real.sqrt (chungPerronVec W v)) ≠ 0 := fun h ↦
    (Real.sqrt_pos.mpr (chungPerronVec_pos hW hsc v₀)).ne' (congrFun h v₀)
  have h0_mem : (0 : ℝ) ∈ Set.range hL.eigenvalues := by
    rw [← hL.spectrum_real_eq_range_eigenvalues, mem_spectrum_iff_exists_mulVec_eq_smul]
    exact ⟨_, hs0, by rw [zero_smul]; exact chungLaplacian_mulVec_sqrtPerronVec hW hsc⟩
  obtain ⟨j, hj⟩ := h0_mem
  have hk₀ : hL.eigenvalues₀ (e.symm j) = 0 := by
    rw [← eigenvalues_apply_equivOfCardEq _ hL (e.symm j), e.apply_symm_apply j, hj]
  exact le_antisymm
    (hk₀ ▸ hL.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt (e.symm j).isLt)))
    (posSemidef_eigenvalues₀_nonneg hpsd _)

private lemma eigenvalues₀_chungLaplacian_pos_of_lt [DecidableEq V] [Nontrivial V]
    {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected)
    {i : Fin (Fintype.card V)} (hi : (i : ℕ) < Fintype.card V - 1) :
    0 < (isHermitian_chungLaplacian W).eigenvalues₀ i := by
  have hpsd := posSemidef_chungLaplacian hW hsc
  let hL := isHermitian_chungLaplacian W
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let kLast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  by_contra hle
  have hi0 : hL.eigenvalues₀ i = 0 :=
    le_antisymm (not_lt.mp hle) (posSemidef_eigenvalues₀_nonneg hpsd i)
  let b := hL.eigenvectorBasis
  have hker_i : chungLaplacian W *ᵥ ⇑(b (e i)) = 0 := by
    rw [hL.mulVec_eigenvectorBasis (e i), eigenvalues_apply_equivOfCardEq _ hL i, hi0, zero_smul]
  have hker_last : chungLaplacian W *ᵥ ⇑(b (e kLast)) = 0 := by
    rw [hL.mulVec_eigenvectorBasis (e kLast), eigenvalues_apply_equivOfCardEq _ hL kLast,
      eigenvalues₀_chungLaplacian_last hW hsc, zero_smul]
  obtain ⟨c₁, hc₁⟩ := (chungLaplacian_mulVec_eq_zero_iff hW hsc _).mp hker_i
  obtain ⟨c₂, hc₂⟩ := (chungLaplacian_mulVec_eq_zero_iff hW hsc _).mp hker_last
  have hc₁0 : c₁ ≠ 0 := fun h0 ↦ b.orthonormal.ne_zero (e i) <| by
    apply WithLp.ofLp_injective 2; change ⇑(b (e i)) = 0; rw [hc₁, h0, zero_smul]
  have hc₂0 : c₂ ≠ 0 := fun h0 ↦ b.orthonormal.ne_zero (e kLast) <| by
    apply WithLp.ofLp_injective 2; change ⇑(b (e kLast)) = 0; rw [hc₂, h0, zero_smul]
  have hine : i ≠ kLast := fun h ↦ by have := congrArg Fin.val h; dsimp [kLast] at this; omega
  have horth : (⇑(b (e i)) : V → ℝ) ⬝ᵥ ⇑(b (e kLast)) = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      b.orthonormal.2 (e.injective.ne hine)
  let s : V → ℝ := fun v ↦ Real.sqrt (chungPerronVec W v)
  obtain ⟨v₀⟩ := ‹Nontrivial V›.to_nonempty
  have hs_pos : 0 < s ⬝ᵥ s := Finset.sum_pos' (fun v _ ↦ mul_self_nonneg (s v))
    ⟨v₀, Finset.mem_univ v₀,
      mul_self_pos.mpr (Real.sqrt_pos.mpr (chungPerronVec_pos hW hsc v₀)).ne'⟩
  have hmul : c₁ * c₂ * (s ⬝ᵥ s) = 0 := by
    rw [hc₁, hc₂, _root_.dotProduct_smul, _root_.smul_dotProduct, smul_eq_mul, smul_eq_mul] at horth
    linarith
  rcases mul_eq_zero.mp hmul with h12 | hs0
  · exact (mul_eq_zero.mp h12).elim hc₁0 hc₂0
  · exact hs_pos.ne' hs0

/-- Fan Chung's spectral gap `chungSpectralGap W` is strictly positive. -/
theorem chungSpectralGap_pos [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) :
    0 < chungSpectralGap W := by
  classical
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  rw [chungSpectralGap_eq_eigenvalues₀]
  exact eigenvalues₀_chungLaplacian_pos_of_lt hW hsc (by dsimp; omega)

/-- `chungSpectralGap W` belongs to `spectrum ℝ (chungLaplacian W)`. -/
theorem chungSpectralGap_mem_spectrum [DecidableEq V] [Nontrivial V] (W : Matrix V V ℝ) :
    chungSpectralGap W ∈ spectrum ℝ (chungLaplacian W) := by
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  let kGap : Fin (Fintype.card V) := ⟨Fintype.card V - 2, by omega⟩
  rw [chungSpectralGap_eq_eigenvalues₀,
    ← eigenvalues_apply_equivOfCardEq _ (isHermitian_chungLaplacian W) kGap]
  exact (isHermitian_chungLaplacian W).eigenvalues_mem_spectrum_real _

/-- `chungSpectralGap W` is at most every strictly positive eigenvalue of `chungLaplacian W`. -/
theorem chungSpectralGap_le_of_mem_spectrum_pos [DecidableEq V] [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (chungLaplacian W)) (hpos : 0 < μ) :
    chungSpectralGap W ≤ μ := by
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  rw [(isHermitian_chungLaplacian W).spectrum_real_eq_range_eigenvalues] at hμ
  obtain ⟨j, rfl⟩ := hμ
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hk_eq : (isHermitian_chungLaplacian W).eigenvalues j =
      (isHermitian_chungLaplacian W).eigenvalues₀ (e.symm j) := by
    rw [← eigenvalues_apply_equivOfCardEq _ (isHermitian_chungLaplacian W) (e.symm j),
      e.apply_symm_apply j]
  rw [hk_eq, chungSpectralGap_eq_eigenvalues₀]
  have hne : e.symm j ≠ ⟨Fintype.card V - 1, by omega⟩ := fun heq ↦ by
    rw [heq, eigenvalues₀_chungLaplacian_last hW hsc] at hk_eq; linarith
  exact (isHermitian_chungLaplacian W).eigenvalues₀_antitone <|
    Fin.mk_le_mk.mpr (Nat.le_pred_of_lt (Nat.lt_of_le_of_ne (Nat.le_pred_of_lt (e.symm j).isLt)
      fun h ↦ hne (Fin.ext h)))

private lemma chungSpectralGap_mul_dotProduct_le [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) {f : V → ℝ}
    (horth : f ⬝ᵥ (fun v ↦ Real.sqrt (chungPerronVec W v)) = 0) :
    chungSpectralGap W * (f ⬝ᵥ f) ≤ f ⬝ᵥ (chungLaplacian W *ᵥ f) := by
  classical
  have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  let hL := isHermitian_chungLaplacian W
  let b := hL.eigenvectorBasis
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let kLast : Fin (Fintype.card V) := ⟨Fintype.card V - 1, by omega⟩
  have hlast_eig : chungLaplacian W *ᵥ ⇑(b (e kLast)) = 0 := by
    rw [hL.mulVec_eigenvectorBasis (e kLast), eigenvalues_apply_equivOfCardEq _ hL kLast,
      eigenvalues₀_chungLaplacian_last hW hsc, zero_smul]
  obtain ⟨c, hc⟩ := (chungLaplacian_mulVec_eq_zero_iff hW hsc _).mp hlast_eig
  let x : EuclideanSpace ℝ V := WithLp.toLp 2 f
  have hx_last : b.repr x (e kLast) = 0 := by
    rw [b.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hc,
      _root_.dotProduct_smul, smul_eq_mul]
    change c * (f ⬝ᵥ (fun v ↦ Real.sqrt (chungPerronVec W v))) = 0; rw [horth, mul_zero]
  have hx_norm : f ⬝ᵥ f = ∑ k : Fin (Fintype.card V), (b.repr x (e k)) ^ 2 := by
    have hparseval := b.sum_sq_norm_inner_right x
    simp_rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] at hparseval
    rw [Fintype.sum_equiv e (fun k ↦ (b.repr x).ofLp (e k) ^ 2)
      (fun j ↦ (b.repr x).ofLp j ^ 2) (fun _ ↦ rfl), hparseval, EuclideanSpace.real_norm_sq_eq]
    simp [x, dotProduct, sq]
  have hquad : f ⬝ᵥ (chungLaplacian W *ᵥ f) =
      ∑ k : Fin (Fintype.card V), hL.eigenvalues₀ k * (b.repr x (e k)) ^ 2 := by
    let T := (chungLaplacian W).toEuclideanLin
    have hTb : ∀ j : V, T (b j) = hL.eigenvalues j • b j := fun j ↦ by
      apply WithLp.ofLp_injective 2
      simpa [T, Matrix.toLpLin_apply] using hL.mulVec_eigenvectorBasis j
    have hreprT : ∀ j : V, b.repr (T x) j = hL.eigenvalues j * b.repr x j := fun j ↦ by
      rw [b.repr_apply_apply, ← (isSymmetric_toEuclideanLin_iff.mpr hL) (b j) x, hTb,
        real_inner_smul_left, ← b.repr_apply_apply]
    have hinner : f ⬝ᵥ (chungLaplacian W *ᵥ f) = inner ℝ x (T x) := by
      rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]; rfl
    rw [hinner, ← b.repr.inner_map_map x (T x), PiLp.inner_apply,
      ← Fintype.sum_equiv e (fun k ↦ inner ℝ (b.repr x (e k)) (b.repr (T x) (e k)))
        (fun j ↦ inner ℝ (b.repr x j) (b.repr (T x) j)) (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, hreprT (e k), eigenvalues_apply_equivOfCardEq _ hL k]
    ring
  rw [chungSpectralGap_eq_eigenvalues₀, hx_norm, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases hk : k = kLast
  · subst hk; simp [hx_last]
  · have hk_lt := k.isLt
    have hk_ne : (k : ℕ) ≠ Fintype.card V - 1 := fun h ↦ hk (Fin.ext h)
    exact mul_le_mul_of_nonneg_right
      (hL.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))) (sq_nonneg _)

/-- **Rayleigh quotient bound** for `chungSpectralGap W`: for every nonzero `f : V → ℝ` with
`f ⬝ᵥ (fun v ↦ √(chungPerronVec W v)) = 0`,
`chungSpectralGap W ≤ (f ⬝ᵥ (chungLaplacian W *ᵥ f)) / (f ⬝ᵥ f)`. -/
theorem chungSpectralGap_le_rayleigh [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) {f : V → ℝ} (hf : f ≠ 0)
    (horth : f ⬝ᵥ (fun v ↦ Real.sqrt (chungPerronVec W v)) = 0) :
    chungSpectralGap W ≤ (f ⬝ᵥ (chungLaplacian W *ᵥ f)) / (f ⬝ᵥ f) := by
  have hpos : 0 < f ⬝ᵥ f := by
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hf
    exact Finset.sum_pos' (fun v _ ↦ mul_self_nonneg (f v))
      ⟨v₀, Finset.mem_univ v₀, mul_self_pos.mpr hv₀⟩
  exact (le_div_iff₀ hpos).mpr (chungSpectralGap_mul_dotProduct_le hW hsc horth)

/-- **Dirichlet Rayleigh quotient bound** for `chungSpectralGap W`. -/
theorem chungSpectralGap_le_dirichlet_rayleigh [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) {g : V → ℝ}
    (hg_sum : ∑ v, chungPerronVec W v * g v = 0)
    (hg_norm : ∑ v, chungPerronVec W v * (g v) ^ 2 ≠ 0) :
    chungSpectralGap W ≤
      ((1 / 2 : ℝ) * ∑ u, ∑ v, chungPerronVec W u * transitionProbMatrix W u v * (g u - g v) ^ 2) /
        (∑ v, chungPerronVec W v * (g v) ^ 2) := by
  let f : V → ℝ := fun v ↦ Real.sqrt (chungPerronVec W v) * g v
  have hff : f ⬝ᵥ f = ∑ v, chungPerronVec W v * (g v) ^ 2 := dotProduct_sqrt_mul_self hW hsc g
  have hf0 : f ≠ 0 := fun h ↦ hg_norm (by rw [← hff, h, dotProduct_zero])
  have hray := chungSpectralGap_le_rayleigh hW hsc hf0
    ((dotProduct_sqrt_mul_left hW hsc g).trans hg_sum)
  rwa [dotProduct_chungLaplacian_mulVec_eq hW hsc g, hff] at hray

/-- **Chung's upper spectral comparison**: for any eigenvalue `ρ ≠ 1` of
`(transitionProbMatrix W).map Complex.ofReal`, `chungSpectralGap W ≤ 1 - ρ.re`. -/
theorem chungSpectralGap_le_one_sub_re_of_eigenvalue [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) {ρ : ℂ} (hρ : ρ ≠ 1)
    {z : V → ℂ} (hz : z ≠ 0)
    (hz_eig : ((transitionProbMatrix W).map Complex.ofReal) *ᵥ z = ρ • z) :
    chungSpectralGap W ≤ 1 - ρ.re := by
  let φ : V → ℝ := chungPerronVec W
  let P : Matrix V V ℝ := transitionProbMatrix W
  let φC : V → ℂ := fun v ↦ (φ v : ℂ)
  let PC : Matrix V V ℂ := P.map Complex.ofReal
  have hφC_vecMul : φC ᵥ* PC = φC := by
    ext v
    simpa [φC, PC, φ, P, Matrix.vecMul, dotProduct, Complex.ofReal_sum] using
      congrArg Complex.ofReal (congrFun (vecMul_chungPerronVec_transitionProbMatrix hW hsc) v)
  have hsum_z : ∑ v, φC v * z v = 0 := by
    have hpair : φC ⬝ᵥ z = ρ * (φC ⬝ᵥ z) := by
      calc φC ⬝ᵥ z = (φC ᵥ* PC) ⬝ᵥ z := by rw [hφC_vecMul]
        _ = φC ⬝ᵥ (PC *ᵥ z) := (Matrix.dotProduct_mulVec φC PC z).symm
        _ = ρ * (φC ⬝ᵥ z) := by rw [hz_eig, _root_.dotProduct_smul, smul_eq_mul]
    exact (mul_eq_zero.mp (by linear_combination hpair : (1 - ρ) * (φC ⬝ᵥ z) = 0)).resolve_left
      (sub_ne_zero.mpr hρ.symm)
  let a : V → ℝ := fun v ↦ (z v).re
  let b : V → ℝ := fun v ↦ (z v).im
  have ha_sum : ∑ v, φ v * a v = 0 := by
    simpa [φC, a, Complex.re_sum] using congrArg Complex.re hsum_z
  have hb_sum : ∑ v, φ v * b v = 0 := by
    simpa [φC, b, Complex.im_sum] using congrArg Complex.im hsum_z
  have hbd_a := chungSpectralGap_mul_dotProduct_le hW hsc
    ((dotProduct_sqrt_mul_left hW hsc a).trans ha_sum)
  have hbd_b := chungSpectralGap_mul_dotProduct_le hW hsc
    ((dotProduct_sqrt_mul_left hW hsc b).trans hb_sum)
  rw [dotProduct_chungLaplacian_mulVec_eq hW hsc a, dotProduct_sqrt_mul_self hW hsc a] at hbd_a
  rw [dotProduct_chungLaplacian_mulVec_eq hW hsc b, dotProduct_sqrt_mul_self hW hsc b] at hbd_b
  let S : ℝ := ∑ v, φ v * ((a v) ^ 2 + (b v) ^ 2)
  have hS_pos : 0 < S := by
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hz
    have hsq0 : 0 < (a v₀) ^ 2 + (b v₀) ^ 2 := by
      rw [show (a v₀) ^ 2 + (b v₀) ^ 2 = ‖z v₀‖ ^ 2 by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring]
      exact sq_pos_of_pos (norm_pos_iff.mpr hv₀)
    exact Finset.sum_pos' (fun v _ ↦ mul_nonneg (chungPerronVec_pos hW hsc v).le (by positivity))
      ⟨v₀, Finset.mem_univ v₀, mul_pos (chungPerronVec_pos hW hsc v₀) hsq0⟩
  have h1 : ∑ u, ∑ v, φ u * P u v * ((a u) ^ 2 + (b u) ^ 2) = S :=
    Finset.sum_congr rfl fun u _ ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [sum_transitionProbMatrix_row (outWeight_pos_of_isStronglyConnected hW hsc u).ne', one_mul]
  have h2 : ∑ u, ∑ v, φ u * P u v * ((a v) ^ 2 + (b v) ^ 2) = S := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp_rw [← Finset.sum_mul]
    have hcol : ∑ u, φ u * P u v = φ v :=
      congrFun (vecMul_chungPerronVec_transitionProbMatrix hW hsc) v
    rw [hcol]
  have h3_complex : ∑ u, ∑ v, φC u * PC u v * (star (z u) * z v) = ρ * ((S : ℝ) : ℂ) := by
    have hinner (u : V) : ∑ v, φC u * PC u v * (star (z u) * z v) =
        φC u * star (z u) * (PC *ᵥ z) u := by
      simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    simp_rw [hinner, show PC *ᵥ z = ρ • z from hz_eig, Pi.smul_apply, smul_eq_mul]
    rw [show ∑ u, φC u * star (z u) * (ρ * z u) = ρ * ∑ u, φC u * (star (z u) * z u) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring]
    congr 1; rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hzz : star (z u) * z u = (((a u) ^ 2 + (b u) ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [a, b, sq]; ring
    rw [hzz, Complex.ofReal_mul]
  have h3 : ∑ u, ∑ v, φ u * P u v * (a u * a v + b u * b v) = ρ.re * S := by
    have hre := congrArg Complex.re h3_complex
    rw [Complex.re_sum] at hre
    have hlhs : ∑ u, (∑ v, φC u * PC u v * (star (z u) * z v)).re =
        ∑ u, ∑ v, φ u * P u v * (a u * a v + b u * b v) :=
      Finset.sum_congr rfl fun u _ ↦ by
        rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by simp [φC, PC, a, b, Complex.mul_re]
    rw [hlhs, show (ρ * ((S : ℝ) : ℂ)).re = ρ.re * S by simp] at hre
    exact hre
  have hsum_dir :
      (1 / 2 : ℝ) * ∑ u, ∑ v, φ u * P u v * (a u - a v) ^ 2 +
        (1 / 2 : ℝ) * ∑ u, ∑ v, φ u * P u v * (b u - b v) ^ 2 = (1 - ρ.re) * S := by
    have hexp (u v : V) :
        φ u * P u v * (a u - a v) ^ 2 + φ u * P u v * (b u - b v) ^ 2 =
          φ u * P u v * ((a u) ^ 2 + (b u) ^ 2) + φ u * P u v * ((a v) ^ 2 + (b v) ^ 2) -
            2 * (φ u * P u v * (a u * a v + b u * b v)) := by ring
    calc (1 / 2 : ℝ) * ∑ u, ∑ v, φ u * P u v * (a u - a v) ^ 2 +
            (1 / 2 : ℝ) * ∑ u, ∑ v, φ u * P u v * (b u - b v) ^ 2
        = (1 / 2 : ℝ) * ∑ u, ∑ v,
            (φ u * P u v * (a u - a v) ^ 2 + φ u * P u v * (b u - b v) ^ 2) := by
          rw [← mul_add]; congr 1; simp_rw [← Finset.sum_add_distrib]
      _ = (1 / 2 : ℝ) * (S + S - 2 * (ρ.re * S)) := by
          simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            h1, h2, h3]
      _ = (1 - ρ.re) * S := by ring
  have hcomb : chungSpectralGap W * S ≤ (1 - ρ.re) * S := by
    calc chungSpectralGap W * S
        = chungSpectralGap W * ∑ v, φ v * (a v) ^ 2 +
            chungSpectralGap W * ∑ v, φ v * (b v) ^ 2 := by
          simp_rw [S, mul_add, Finset.sum_add_distrib, mul_add]
      _ ≤ (1 / 2 : ℝ) * ∑ u, ∑ v, φ u * P u v * (a u - a v) ^ 2 +
            (1 / 2 : ℝ) * ∑ u, ∑ v, φ u * P u v * (b u - b v) ^ 2 := add_le_add hbd_a hbd_b
      _ = (1 - ρ.re) * S := hsum_dir
  exact le_of_mul_le_mul_right hcomb hS_pos

/-! #### Reindexing invariance for Perron vectors, Chung Laplacian, and spectral gap -/

variable [Fintype V']

/-- Principal reindexing along `e : V' ≃ V` pulls back `chungPerronVec W` by `e`. -/
theorem chungPerronVec_submatrix_equiv [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) (e : V' ≃ V) :
    chungPerronVec (W.submatrix e e) = chungPerronVec W ∘ e := by
  have _ : Nontrivial V' := e.nontrivial
  symm
  refine eq_chungPerronVec_of_pos_of_sum_eq_one
    ((isNonnegWeightMatrix_submatrix_equiv e).mpr hW)
    ((isStronglyConnected_submatrix_equiv e).mpr hsc)
    (fun v ↦ chungPerronVec_pos hW hsc (e v))
    ((Equiv.sum_comp e (chungPerronVec W)).trans (sum_chungPerronVec hW hsc)) ?_
  ext v; rw [transitionProbMatrix_submatrix_equiv]
  have hmul := Equiv.sum_comp e (fun u ↦ chungPerronVec W u * transitionProbMatrix W u (e v))
  simpa [Matrix.vecMul, dotProduct, Matrix.submatrix_apply] using
    hmul.trans (congrFun (vecMul_chungPerronVec_transitionProbMatrix hW hsc) (e v))

/-- Principal reindexing along `e : V' ≃ V` commutes with `chungLaplacian`. -/
theorem chungLaplacian_submatrix_equiv [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) (e : V' ≃ V) :
    chungLaplacian (W.submatrix e e) = (chungLaplacian W).submatrix e e := by
  classical
  ext u v
  rw [Matrix.submatrix_apply, chungLaplacian_apply, chungLaplacian_apply,
    chungPerronVec_submatrix_equiv hW hsc e, transitionProbMatrix_submatrix_equiv]
  simp [e.apply_eq_iff_eq]

private lemma list_ofFn_eigenvalues₀_eq_sort_roots_charpoly {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) (hA : A.IsHermitian) :
    List.ofFn hA.eigenvalues₀ = A.charpoly.roots.sort (· ≥ ·) := by
  have hchar : A.charpoly = ∏ k : Fin (Fintype.card α), (X - C (hA.eigenvalues₀ k)) := by
    rw [hA.charpoly_eq]
    exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl
  have hroots : A.charpoly.roots = Multiset.ofList (List.ofFn hA.eigenvalues₀) := by
    rw [hchar, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp [Polynomial.roots_X_sub_C, Fin.univ_def, List.ofFn_eq_map]
  rw [hroots, Multiset.coe_sort]; symm
  exact List.mergeSort_eq_self (· ≥ ·) (by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj; simp only [List.getElem_ofFn]
    exact hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hij.le))

/-- Principal reindexing along `e : V' ≃ V` preserves `chungSpectralGap`. -/
theorem chungSpectralGap_submatrix_equiv [Nontrivial V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hsc : W.IsStronglyConnected) (e : V' ≃ V) :
    chungSpectralGap (W.submatrix e e) = chungSpectralGap W := by
  classical
  have _ : Nontrivial V' := e.nontrivial
  have hcard : Fintype.card V' = Fintype.card V := Fintype.card_congr e
  have h2V : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have h2V' : 2 ≤ Fintype.card V' := Fintype.one_lt_card
  have hL : chungLaplacian (W.submatrix e e) = (chungLaplacian W).reindex e.symm e.symm := by
    rw [chungLaplacian_submatrix_equiv hW hsc e]; ext i j; rfl
  have hlist :
      List.ofFn (isHermitian_chungLaplacian (W.submatrix e e)).eigenvalues₀ =
        List.ofFn (isHermitian_chungLaplacian W).eigenvalues₀ := by
    rw [list_ofFn_eigenvalues₀_eq_sort_roots_charpoly,
      list_ofFn_eigenvalues₀_eq_sort_roots_charpoly, hL, Matrix.charpoly_reindex]
  have hget := congrArg (fun l : List ℝ ↦ l[Fintype.card V - 2]?) hlist
  have hltV : Fintype.card V - 2 < Fintype.card V := by omega
  have hltV' : Fintype.card V - 2 < Fintype.card V' := by omega
  simp only [List.getElem?_ofFn, hltV', hltV, ↓reduceDIte, Option.some.injEq] at hget
  rw [chungSpectralGap_eq_eigenvalues₀, chungSpectralGap_eq_eigenvalues₀]
  convert hget using 1; congr 1; exact Fin.ext (by simp [hcard])

end ChungLaplacian
end PaperLib.Matrix

/-! ### 3. Digraph-Level Lifts and Isomorphism Invariance -/

namespace PaperLib.Digraph

open _root_.Digraph

section Unfintype
variable {V : Type*}

/-- The real adjacency matrix `D.adjMatrix ℝ` is a nonnegative weight matrix. -/
theorem isNonnegWeightMatrix_adjMatrix (D : _root_.Digraph V) :
    (D.adjMatrix ℝ).IsNonnegWeightMatrix := fun u v ↦ by
  classical rw [D.adjMatrix_apply ℝ u v]; split_ifs <;> norm_num

@[simp]
theorem supportDigraph_adjMatrix (D : _root_.Digraph V) :
    (D.adjMatrix ℝ).supportDigraph = D := by
  classical
  ext u v; simp only [_root_.Matrix.supportDigraph_adj, D.adjMatrix_apply ℝ u v]
  split_ifs <;> simp_all

/-- Strong connectivity of `D.adjMatrix ℝ` coincides with `D.IsStronglyConnected`. -/
theorem isStronglyConnected_adjMatrix_iff (D : _root_.Digraph V) :
    (D.adjMatrix ℝ).IsStronglyConnected ↔ D.IsStronglyConnected := by
  rw [_root_.Matrix.isStronglyConnected_def, supportDigraph_adjMatrix]; rfl

end Unfintype

section Lifts
variable {V : Type*} [Fintype V]

@[simp] theorem outWeight_adjMatrix (D : _root_.Digraph V) (u : V) :
    (D.adjMatrix ℝ).outWeight u = (D.outDegree u : ℝ) := by
  rw [_root_.Matrix.outWeight_def, D.sum_adjMatrix_row ℝ u]

@[simp] theorem inWeight_adjMatrix (D : _root_.Digraph V) (v : V) :
    (D.adjMatrix ℝ).inWeight v = (D.inDegree v : ℝ) := by
  rw [_root_.Matrix.inWeight_def, D.sum_adjMatrix_col ℝ v]

/-- Transition probability matrix `P_D` of a finite digraph `D`. -/
@[expose] noncomputable def transitionProbMatrix (D : _root_.Digraph V) : Matrix V V ℝ :=
  PaperLib.Matrix.transitionProbMatrix (D.adjMatrix ℝ)

theorem transitionProbMatrix_def (D : _root_.Digraph V) :
    transitionProbMatrix D = PaperLib.Matrix.transitionProbMatrix (D.adjMatrix ℝ) := rfl

/-- Reversed-degree transition matrix `P_D^{rev}` of a finite digraph `D`. -/
@[expose] noncomputable def revTransitionProbMatrix (D : _root_.Digraph V) : Matrix V V ℝ :=
  PaperLib.Matrix.revTransitionProbMatrix (D.adjMatrix ℝ)

theorem revTransitionProbMatrix_def (D : _root_.Digraph V) :
    revTransitionProbMatrix D = PaperLib.Matrix.revTransitionProbMatrix (D.adjMatrix ℝ) := rfl

/-- Bauer's directed normalized Laplacian matrix `Δ_D` of a finite digraph `D`. -/
@[expose] noncomputable def bauerLaplacianMatrix (D : _root_.Digraph V) : Matrix V V ℝ :=
  PaperLib.Matrix.bauerLaplacianMatrix (D.adjMatrix ℝ)

theorem bauerLaplacianMatrix_def (D : _root_.Digraph V) :
    bauerLaplacianMatrix D = PaperLib.Matrix.bauerLaplacianMatrix (D.adjMatrix ℝ) := rfl

/-- Out-degree variant `Δ_D^{rev}` of Bauer's directed normalized Laplacian matrix. -/
@[expose] noncomputable def revBauerLaplacianMatrix (D : _root_.Digraph V) : Matrix V V ℝ :=
  PaperLib.Matrix.revBauerLaplacianMatrix (D.adjMatrix ℝ)

theorem revBauerLaplacianMatrix_def (D : _root_.Digraph V) :
    revBauerLaplacianMatrix D = PaperLib.Matrix.revBauerLaplacianMatrix (D.adjMatrix ℝ) := rfl

/-- Bauer's directed normalized Laplacian operator on `V → ℂ` for `D`. -/
@[expose] noncomputable def bauerLaplacianOp (D : _root_.Digraph V) :
    (V → ℂ) →ₗ[ℂ] (V → ℂ) :=
  PaperLib.Matrix.bauerLaplacianOp (D.adjMatrix ℝ)

/-- Normalized left Perron vector of a finite digraph `D`. -/
@[expose] noncomputable def chungPerronVec (D : _root_.Digraph V) : V → ℝ :=
  PaperLib.Matrix.chungPerronVec (D.adjMatrix ℝ)

theorem chungPerronVec_def (D : _root_.Digraph V) :
    chungPerronVec D = PaperLib.Matrix.chungPerronVec (D.adjMatrix ℝ) := rfl

/-- Fan Chung's directed normalized Laplacian matrix `ℒ_D` of a finite digraph `D`. -/
@[expose] noncomputable def chungLaplacian (D : _root_.Digraph V) : Matrix V V ℝ :=
  PaperLib.Matrix.chungLaplacian (D.adjMatrix ℝ)

theorem chungLaplacian_def (D : _root_.Digraph V) :
    chungLaplacian D = PaperLib.Matrix.chungLaplacian (D.adjMatrix ℝ) := rfl

/-- Fan Chung's directed normalized Laplacian spectral gap `λ(D)` of a finite digraph `D`. -/
@[expose] noncomputable def chungSpectralGap (D : _root_.Digraph V) : ℝ :=
  PaperLib.Matrix.chungSpectralGap (D.adjMatrix ℝ)

theorem chungSpectralGap_def (D : _root_.Digraph V) :
    chungSpectralGap D = PaperLib.Matrix.chungSpectralGap (D.adjMatrix ℝ) := rfl

end Lifts

section Isomorphism

variable {V V' : Type*} {D : _root_.Digraph V} {E : _root_.Digraph V'}

/-- A digraph isomorphism `φ : D.Iso E` identifies `E.adjMatrix R` with
`(D.adjMatrix R).submatrix φ.symm.toEquiv φ.symm.toEquiv`. -/
theorem Iso.adjMatrix_eq_submatrix (φ : D.Iso E) (R : Type*) [Zero R] [One R] :
    E.adjMatrix R = (D.adjMatrix R).submatrix φ.symm.toEquiv φ.symm.toEquiv := by
  classical ext u v; simp [adjMatrix_apply, φ.symm.map_rel_iff]

variable [Fintype V] [Fintype V']

/-- Digraph isomorphisms transport `transitionProbMatrix` by `Matrix.submatrix`. -/
theorem Iso.transitionProbMatrix_eq (φ : D.Iso E) :
    transitionProbMatrix E =
      (transitionProbMatrix D).submatrix φ.symm.toEquiv φ.symm.toEquiv := by
  rw [transitionProbMatrix_def, transitionProbMatrix_def, Iso.adjMatrix_eq_submatrix φ ℝ,
    PaperLib.Matrix.transitionProbMatrix_submatrix_equiv]

/-- Digraph isomorphisms transport `bauerLaplacianMatrix` by `Matrix.submatrix`. -/
theorem Iso.bauerLaplacianMatrix_eq (φ : D.Iso E) :
    bauerLaplacianMatrix E =
      (bauerLaplacianMatrix D).submatrix φ.symm.toEquiv φ.symm.toEquiv := by
  rw [bauerLaplacianMatrix_def, bauerLaplacianMatrix_def, Iso.adjMatrix_eq_submatrix φ ℝ,
    PaperLib.Matrix.bauerLaplacianMatrix_submatrix_equiv]

/-- Isomorphic finite digraphs have equal `transitionProbMatrix` characteristic polynomials. -/
theorem Iso.charpoly_transitionProbMatrix_eq [DecidableEq V] [DecidableEq V'] (φ : D.Iso E) :
    (transitionProbMatrix D).charpoly = (transitionProbMatrix E).charpoly := by
  rw [Iso.transitionProbMatrix_eq φ,
    show (transitionProbMatrix D).submatrix φ.symm.toEquiv φ.symm.toEquiv =
      (transitionProbMatrix D).reindex φ.toEquiv φ.toEquiv from rfl,
    _root_.Matrix.charpoly_reindex]

/-- Isomorphic finite digraphs have equal `bauerLaplacianMatrix` characteristic polynomials. -/
theorem Iso.charpoly_bauerLaplacianMatrix_eq [DecidableEq V] [DecidableEq V'] (φ : D.Iso E) :
    (bauerLaplacianMatrix D).charpoly = (bauerLaplacianMatrix E).charpoly := by
  rw [Iso.bauerLaplacianMatrix_eq φ,
    show (bauerLaplacianMatrix D).submatrix φ.symm.toEquiv φ.symm.toEquiv =
      (bauerLaplacianMatrix D).reindex φ.toEquiv φ.toEquiv from rfl,
    _root_.Matrix.charpoly_reindex]

/-- Isomorphic strongly connected digraphs on nontrivial finite vertex types have equal Chung
spectral gaps. -/
theorem Iso.chungSpectralGap_eq [Nontrivial V] (φ : D.Iso E) (hD : D.IsStronglyConnected) :
    chungSpectralGap D = chungSpectralGap E := by
  rw [chungSpectralGap_def, chungSpectralGap_def, Iso.adjMatrix_eq_submatrix φ ℝ]
  exact (PaperLib.Matrix.chungSpectralGap_submatrix_equiv (isNonnegWeightMatrix_adjMatrix D)
    ((isStronglyConnected_adjMatrix_iff D).mpr hD) φ.symm.toEquiv).symm

end Isomorphism
end PaperLib.Digraph

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses
namespace PaperLib.Matrix

open _root_.Matrix

/-- On `Matrix.directedCycle3`, `chungPerronVec` is uniform `(1/3, 1/3, 1/3)`. -/
theorem chungPerronVec_directedCycle3 :
    chungPerronVec directedCycle3 = fun _ ↦ (1 / 3 : ℝ) := by
  have hprop := directedCycle3_properties; symm
  refine eq_chungPerronVec_of_pos_of_sum_eq_one hprop.1 hprop.2.2.1 (fun _ ↦ by norm_num)
    (by simp) ?_
  ext j
  have hout : ∀ u : Fin 3, directedCycle3.outWeight u = 1 := fun u ↦ by
    rw [outWeight_def, Fin.sum_univ_three]; fin_cases u <;> simp [directedCycle3_apply]
  fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, transitionProbMatrix_apply, hout, Fin.sum_univ_three]

/-- Fan Chung's directed normalized Laplacian spectral gap of `Matrix.directedCycle3` is `3 / 2`. -/
theorem chungSpectralGap_directedCycle3 : chungSpectralGap directedCycle3 = 3 / 2 := by
  have ⟨hnn, _, hsc, _⟩ := directedCycle3_properties
  have hout : ∀ u : Fin 3, directedCycle3.outWeight u = 1 := fun u ↦ by
    rw [outWeight_def, Fin.sum_univ_three]; fin_cases u <;> simp [directedCycle3_apply]
  have hL_eq : chungLaplacian directedCycle3 =
      Matrix.of ![![(1 : ℝ), -1 / 2, -1 / 2], ![-1 / 2, 1, -1 / 2], ![-1 / 2, -1 / 2, 1]] := by
    ext i j
    rw [chungLaplacian_apply, chungPerronVec_directedCycle3, transitionProbMatrix_apply,
      transitionProbMatrix_apply, hout i, hout j]
    fin_cases i <;> fin_cases j <;> simp [directedCycle3_apply] <;> norm_num
  let hL := isHermitian_chungLaplacian directedCycle3
  let e : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := Fintype.equivOfCardEq (Fintype.card_fin _)
  let b := hL.eigenvectorBasis
  let kGap : Fin (Fintype.card (Fin 3)) := ⟨1, by decide⟩
  let kLast : Fin (Fintype.card (Fin 3)) := ⟨2, by decide⟩
  let v : Fin 3 → ℝ := ⇑(b (e kGap))
  have hw_eig : chungLaplacian directedCycle3 *ᵥ ⇑(b (e kLast)) = 0 := by
    rw [hL.mulVec_eigenvectorBasis (e kLast), eigenvalues_apply_equivOfCardEq _ hL kLast,
      show kLast = ⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from rfl,
      eigenvalues₀_chungLaplacian_last hnn hsc, zero_smul]
  obtain ⟨c, hc⟩ := (chungLaplacian_mulVec_eq_zero_iff hnn hsc _).mp hw_eig
  have hc0 : c ≠ 0 := fun h0 ↦ b.orthonormal.ne_zero (e kLast) <| by
    apply WithLp.ofLp_injective 2; change ⇑(b (e kLast)) = 0; rw [hc, h0, zero_smul]
  have horth : v ⬝ᵥ ⇑(b (e kLast)) = 0 := by
    simpa [v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      b.orthonormal.2 fun h ↦ absurd (congrArg Fin.val (e.injective h)) (by decide)
  have hv_sum : v 0 + v 1 + v 2 = 0 := by
    have hdot : c * Real.sqrt (1 / 3 : ℝ) * (v 0 + v 1 + v 2) = 0 := by
      rw [hc] at horth
      simp only [chungPerronVec_directedCycle3, Pi.smul_apply, smul_eq_mul, dotProduct,
        Fin.sum_univ_three] at horth
      linarith
    exact (mul_eq_zero.mp hdot).resolve_left (mul_ne_zero hc0 (by positivity))
  have hv_eig1 : chungLaplacian directedCycle3 *ᵥ v = (3 / 2 : ℝ) • v := by
    rw [hL_eq]; ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
  have hv_eig2 : chungLaplacian directedCycle3 *ᵥ v = (hL.eigenvalues₀ kGap) • v := by
    have heq := hL.mulVec_eigenvectorBasis (e kGap)
    rwa [eigenvalues_apply_equivOfCardEq _ hL kGap] at heq
  have hv0 : v ≠ 0 := fun h ↦ b.orthonormal.ne_zero (e kGap) (WithLp.ofLp_injective 2 h)
  rw [chungSpectralGap_eq_eigenvalues₀]
  exact smul_left_injective ℝ hv0 (hv_eig2.symm.trans hv_eig1)

end PaperLib.Matrix

namespace PaperLib.Digraph

open _root_.Digraph

private lemma adjMatrix_directedCycle3_supportDigraph :
    _root_.Matrix.directedCycle3.supportDigraph.adjMatrix ℝ = _root_.Matrix.directedCycle3 := by
  classical
  ext u v; rw [adjMatrix_apply]
  fin_cases u <;> fin_cases v <;> simp [_root_.Matrix.directedCycle3_apply]

/-- For the unweighted directed 3-cycle `Matrix.directedCycle3.supportDigraph`, the normalized left
Perron vector is uniform `(1/3, 1/3, 1/3)`. -/
theorem chungPerronVec_directedCycle3_supportDigraph :
    chungPerronVec _root_.Matrix.directedCycle3.supportDigraph = fun _ ↦ (1 / 3 : ℝ) := by
  rw [chungPerronVec_def, adjMatrix_directedCycle3_supportDigraph,
    PaperLib.Matrix.chungPerronVec_directedCycle3]

/-- Fan Chung's directed normalized Laplacian spectral gap of the unweighted directed 3-cycle
`Matrix.directedCycle3.supportDigraph` equals `3 / 2`. -/
theorem chungSpectralGap_directedCycle3_supportDigraph :
    chungSpectralGap _root_.Matrix.directedCycle3.supportDigraph = 3 / 2 := by
  rw [chungSpectralGap_def, adjMatrix_directedCycle3_supportDigraph,
    PaperLib.Matrix.chungSpectralGap_directedCycle3]

/-- 5-vertex loopless unweighted strongly connected digraph refuting the lower inequality
`min_{ρ ≠ 1} (1 - ‖ρ‖) ≤ λ`:
`0 → 3`; `1 → 2`; `2 → {0, 1, 3, 4}`; `3 → {0, 4}`; `4 → {0, 1, 3}`. -/
def chungLowerBoundCounterexample : _root_.Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 4)) ∨
    (u = 3 ∧ (v = 0 ∨ v = 4)) ∨ (u = 4 ∧ (v = 0 ∨ v = 1 ∨ v = 3))

theorem chungLowerBoundCounterexample_adj (u v : Fin 5) :
    chungLowerBoundCounterexample.Adj u v ↔
      (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 4)) ∨
      (u = 3 ∧ (v = 0 ∨ v = 4)) ∨ (u = 4 ∧ (v = 0 ∨ v = 1 ∨ v = 3)) := Iff.rfl

instance instDecidableRelChungLowerBoundCounterexample :
    DecidableRel chungLowerBoundCounterexample.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (
    (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ (v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 4)) ∨
    (u = 3 ∧ (v = 0 ∨ v = 4)) ∨ (u = 4 ∧ (v = 0 ∨ v = 1 ∨ v = 3))))

/-- `chungLowerBoundCounterexample` is loopless. -/
theorem isLoopless_chungLowerBoundCounterexample :
    chungLowerBoundCounterexample.IsLoopless := by
  intro v h; fin_cases v <;> simp [chungLowerBoundCounterexample_adj] at h

/-- `chungLowerBoundCounterexample` is strongly connected (containing `0 → 3 → 4 → 1 → 2 → 0`). -/
theorem isStronglyConnected_chungLowerBoundCounterexample :
    chungLowerBoundCounterexample.IsStronglyConnected := by
  have h03 : chungLowerBoundCounterexample.Adj 0 3 := by simp [chungLowerBoundCounterexample_adj]
  have h34 : chungLowerBoundCounterexample.Adj 3 4 := by simp [chungLowerBoundCounterexample_adj]
  have h41 : chungLowerBoundCounterexample.Adj 4 1 := by simp [chungLowerBoundCounterexample_adj]
  have h12 : chungLowerBoundCounterexample.Adj 1 2 := by simp [chungLowerBoundCounterexample_adj]
  have h20 : chungLowerBoundCounterexample.Adj 2 0 := by simp [chungLowerBoundCounterexample_adj]
  have hcyc : ∀ i : Fin 5, Relation.ReflTransGen chungLowerBoundCounterexample.Adj 0 i := fun i ↦ by
    fin_cases i; exacts [.refl, .tail (.tail (.single h03) h34) h41,
      .tail (.tail (.tail (.single h03) h34) h41) h12, .single h03, .tail (.single h03) h34]
  have hto0 : ∀ i : Fin 5, Relation.ReflTransGen chungLowerBoundCounterexample.Adj i 0 := fun i ↦ by
    fin_cases i; exacts [.refl, .tail (.single h12) h20, .single h20,
      .tail (.tail (.tail (.single h34) h41) h12) h20, .tail (.tail (.single h41) h12) h20]
  intro u v; exact (hto0 u).trans (hcyc v)

private lemma outDegree_chungLowerBoundCounterexample :
    chungLowerBoundCounterexample.outDegree 0 = 1 ∧
    chungLowerBoundCounterexample.outDegree 1 = 1 ∧
    chungLowerBoundCounterexample.outDegree 2 = 4 ∧
    chungLowerBoundCounterexample.outDegree 3 = 2 ∧
    chungLowerBoundCounterexample.outDegree 4 = 3 := by
  simp only [outDegree_eq_card_filter, chungLowerBoundCounterexample_adj]; decide

private lemma transitionProbMatrix_chungLowerBoundCounterexample_apply :
    transitionProbMatrix chungLowerBoundCounterexample =
      _root_.Matrix.of
        ![![(0 : ℝ), 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![1 / 4, 1 / 4, 0, 1 / 4, 1 / 4],
          ![1 / 2, 0, 0, 0, 1 / 2], ![1 / 3, 1 / 3, 0, 1 / 3, 0]] := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := outDegree_chungLowerBoundCounterexample
  ext u v
  rw [transitionProbMatrix_def, PaperLib.Matrix.transitionProbMatrix_apply, outWeight_adjMatrix]
  fin_cases u <;> fin_cases v <;>
    simp [adjMatrix_apply, chungLowerBoundCounterexample_adj, hd0, hd1, hd2, hd3, hd4]

/-- Exact normalized left Perron vector of `chungLowerBoundCounterexample`. -/
theorem chungPerronVec_chungLowerBoundCounterexample :
    chungPerronVec chungLowerBoundCounterexample =
      ![(4 / 15 : ℝ), 4 / 45, 4 / 45, 16 / 45, 1 / 5] := by
  rw [chungPerronVec_def]; symm
  refine PaperLib.Matrix.eq_chungPerronVec_of_pos_of_sum_eq_one
    (isNonnegWeightMatrix_adjMatrix _) ((isStronglyConnected_adjMatrix_iff _).mpr
      isStronglyConnected_chungLowerBoundCounterexample)
    (fun v ↦ by fin_cases v <;> norm_num) (by simp [Fin.sum_univ_five]; norm_num) ?_
  ext j
  change (![(4 / 15 : ℝ), 4 / 45, 4 / 45, 16 / 45, 1 / 5] ᵥ*
    transitionProbMatrix chungLowerBoundCounterexample) j = _
  rw [transitionProbMatrix_chungLowerBoundCounterexample_apply]
  fin_cases j <;> simp [_root_.Matrix.vecMul, dotProduct, Fin.sum_univ_five] <;> norm_num

/-- Characteristic polynomial of `transitionProbMatrix chungLowerBoundCounterexample` over `ℂ`. -/
theorem charpoly_transitionProbMatrix_chungLowerBoundCounterexample :
    ((transitionProbMatrix chungLowerBoundCounterexample).map Complex.ofReal).charpoly =
      (X - 1) * (X + C (1 / 2 : ℂ)) ^ 2 * (X ^ 2 - C (1 / 6 : ℂ)) := by
  let Pℚ : Matrix (Fin 5) (Fin 5) ℚ := _root_.Matrix.of
    ![![0, 0, 0, 1, 0], ![0, 0, 1, 0, 0], ![1 / 4, 1 / 4, 0, 1 / 4, 1 / 4],
      ![1 / 2, 0, 0, 0, 1 / 2], ![1 / 3, 1 / 3, 0, 1 / 3, 0]]
  have hmap : (transitionProbMatrix chungLowerBoundCounterexample).map Complex.ofReal =
      Pℚ.map (Rat.castHom ℂ) := by
    rw [transitionProbMatrix_chungLowerBoundCounterexample_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Pℚ]
  have hcharℚ : Pℚ.charpoly = (X - 1) * (X + C (1 / 2 : ℚ)) ^ 2 * (X ^ 2 - C (1 / 6 : ℚ)) := by
    have hdet4 (M : Matrix (Fin 4) (Fin 4) ℚ[X]) :
        M.det = M 0 0 * (M.submatrix Fin.succ (Fin.succAbove 0)).det -
          M 0 1 * (M.submatrix Fin.succ (Fin.succAbove 1)).det +
          M 0 2 * (M.submatrix Fin.succ (Fin.succAbove 2)).det -
          M 0 3 * (M.submatrix Fin.succ (Fin.succAbove 3)).det := by
      rw [_root_.Matrix.det_succ_row_zero, Fin.sum_univ_four]; norm_num; ring
    apply mul_left_cancel₀ (by norm_num : (24 : ℚ[X]) ≠ 0)
    have hlhs : (24 : ℚ[X]) * Pℚ.charpoly = 24 * X ^ 5 - 22 * X ^ 3 - 6 * X ^ 2 + 3 * X + 1 := by
      rw [_root_.Matrix.charpoly, _root_.Matrix.det_succ_row_zero, Fin.sum_univ_five]
      simp_rw [hdet4, _root_.Matrix.det_fin_three]; simp [Pℚ, Fin.succAbove, Fin.succ]; ring_nf
      rw [show (24 : ℚ[X]) = C 24 from (map_ofNat C 24).symm]
      simp only [mul_assoc, ← Polynomial.C_mul]; norm_num; simp only [map_ofNat]; ring
    have hrhs : (24 : ℚ[X]) * ((X - 1) * (X + C (1 / 2 : ℚ)) ^ 2 * (X ^ 2 - C (1 / 6 : ℚ))) =
        24 * X ^ 5 - 22 * X ^ 3 - 6 * X ^ 2 + 3 * X + 1 := by
      calc (24 : ℚ[X]) * ((X - 1) * (X + C (1 / 2 : ℚ)) ^ 2 * (X ^ 2 - C (1 / 6 : ℚ)))
          = (X - 1) * (C 2 * (X + C (1 / 2 : ℚ))) ^ 2 * (C 6 * (X ^ 2 - C (1 / 6 : ℚ))) := by
              simp only [map_ofNat]; ring
        _ = (X - 1) * (2 * X + 1) ^ 2 * (6 * X ^ 2 - 1) := by
              simp only [mul_add, mul_sub, ← Polynomial.C_mul]; norm_num; simp only [map_ofNat]
        _ = 24 * X ^ 5 - 22 * X ^ 3 - 6 * X ^ 2 + 3 * X + 1 := by ring
    exact hlhs.trans hrhs.symm
  rw [hmap, _root_.Matrix.charpoly_map, hcharℚ]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, eq_ratCast]
  norm_num

/-- Every complex eigenvalue `ρ ≠ 1` of `transitionProbMatrix chungLowerBoundCounterexample`
satisfies `‖ρ‖ ≤ 1 / 2` and `1 / 2 ≤ 1 - ‖ρ‖`. -/
theorem norm_eigenvalue_le_half_chungLowerBoundCounterexample {ρ : ℂ} (hρ : ρ ≠ 1)
    {z : Fin 5 → ℂ} (hz : z ≠ 0)
    (hz_eig : ((transitionProbMatrix chungLowerBoundCounterexample).map Complex.ofReal) *ᵥ z =
      ρ • z) :
    ‖ρ‖ ≤ 1 / 2 ∧ 1 / 2 ≤ 1 - ‖ρ‖ := by
  have hmem := _root_.Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨z, hz, hz_eig⟩
  rw [_root_.Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot,
    charpoly_transitionProbMatrix_chungLowerBoundCounterexample] at hmem
  simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_one, eval_C, mul_eq_zero,
    sq_eq_zero_iff, sub_eq_zero] at hmem
  have hnorm : ‖ρ‖ ≤ 1 / 2 := by
    rcases hmem with (rfl | hhalf) | hsq
    · exact absurd rfl hρ
    · rw [eq_neg_of_add_eq_zero_left hhalf, norm_neg]; norm_num
    · have hnorm_sq : ‖ρ‖ ^ 2 = 1 / 6 := by rw [← norm_pow ρ 2, hsq]; norm_num
      nlinarith [norm_nonneg ρ]
  exact ⟨hnorm, by linarith⟩

/-- Using `g = ![-2, 5, 5, -1, 0]` in `chungSpectralGap_le_dirichlet_rayleigh`,
`chungSpectralGap chungLowerBoundCounterexample ≤ 19 / 44`. -/
theorem chungSpectralGap_le_chungLowerBoundCounterexample :
    chungSpectralGap chungLowerBoundCounterexample ≤ 19 / 44 := by
  let g : Fin 5 → ℝ := ![-2, 5, 5, -1, 0]
  have hg_sum : ∑ v : Fin 5, PaperLib.Matrix.chungPerronVec
      (chungLowerBoundCounterexample.adjMatrix ℝ) v * g v = 0 := by
    rw [← chungPerronVec_def, chungPerronVec_chungLowerBoundCounterexample, Fin.sum_univ_five]
    norm_num [g]
  have hg_norm : ∑ v : Fin 5, PaperLib.Matrix.chungPerronVec
      (chungLowerBoundCounterexample.adjMatrix ℝ) v * (g v) ^ 2 = 88 / 15 := by
    rw [← chungPerronVec_def, chungPerronVec_chungLowerBoundCounterexample, Fin.sum_univ_five]
    norm_num [g]
  have hdir : (1 / 2 : ℝ) * ∑ u : Fin 5, ∑ v : Fin 5,
      PaperLib.Matrix.chungPerronVec (chungLowerBoundCounterexample.adjMatrix ℝ) u *
        PaperLib.Matrix.transitionProbMatrix (chungLowerBoundCounterexample.adjMatrix ℝ) u v *
        (g u - g v) ^ 2 = 38 / 15 := by
    rw [← chungPerronVec_def, chungPerronVec_chungLowerBoundCounterexample,
      ← transitionProbMatrix_def, transitionProbMatrix_chungLowerBoundCounterexample_apply]
    simp only [Fin.sum_univ_five]; norm_num [g]
  have hray := PaperLib.Matrix.chungSpectralGap_le_dirichlet_rayleigh
    (isNonnegWeightMatrix_adjMatrix chungLowerBoundCounterexample)
    ((isStronglyConnected_adjMatrix_iff chungLowerBoundCounterexample).mpr
      isStronglyConnected_chungLowerBoundCounterexample)
    hg_sum (by rw [hg_norm]; norm_num)
  rw [← chungSpectralGap_def, hdir, hg_norm] at hray; linarith

/-- **Refutation of the lower spectral inequality**: `chungLowerBoundCounterexample` is a finite
loopless strongly connected digraph with `chungSpectralGap ≤ 19 / 44 < 1 / 2`, while every
eigenvalue `ρ ≠ 1` of its transition probability matrix satisfies `1 / 2 ≤ 1 - ‖ρ‖`. -/
theorem chungLowerBoundCounterexample_refutes_lower_bound :
    chungLowerBoundCounterexample.IsLoopless ∧
      chungLowerBoundCounterexample.IsStronglyConnected ∧
      chungSpectralGap chungLowerBoundCounterexample ≤ 19 / 44 ∧
      chungSpectralGap chungLowerBoundCounterexample < 1 / 2 ∧
      ∀ (ρ : ℂ) (z : Fin 5 → ℂ), ρ ≠ 1 → z ≠ 0 →
        ((transitionProbMatrix chungLowerBoundCounterexample).map Complex.ofReal) *ᵥ z = ρ • z →
        1 / 2 ≤ 1 - ‖ρ‖ ∧ chungSpectralGap chungLowerBoundCounterexample < 1 - ‖ρ‖ := by
  have hle := chungSpectralGap_le_chungLowerBoundCounterexample
  have hlt : chungSpectralGap chungLowerBoundCounterexample < 1 / 2 := by linarith
  refine ⟨isLoopless_chungLowerBoundCounterexample,
    isStronglyConnected_chungLowerBoundCounterexample, hle, hlt, fun ρ z hρ hz hzeig ↦ ?_⟩
  exact ⟨(norm_eigenvalue_le_half_chungLowerBoundCounterexample hρ hz hzeig).2,
    hlt.trans_le (norm_eigenvalue_le_half_chungLowerBoundCounterexample hρ hz hzeig).2⟩

end PaperLib.Digraph
end Witnesses
