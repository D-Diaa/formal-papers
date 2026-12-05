module

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Matrix.HoffmanWielandt

/-!
# The Unit Spectrahedron, Principal Spectral Faces, and Smooth Frank–Wolfe Certificates

Convex, spectral, and facial geometry of the unit spectrahedron
$\mathcal{S}_n = \{X \in \mathbb{S}^n : \mathrm{tr}(X) = 1,\, X \succeq 0\}$ in
`Matrix.SymmFrobenius`, the symmetric Fan–von Neumann trace inequality, Ding–Fei–Xu–Yang quadratic
growth onto principal spectral faces under a positive eigenvalue gap, and Hilbert-space smooth
convex Frank–Wolfe duality-gap bounds.

## Main definitions

- `PaperLib.Matrix.SymmFrobenius.unitSpectrahedron`, `PaperLib.Matrix.SymmFrobenius.uniformState`,
  `PaperLib.Matrix.SymmFrobenius.conjByOrthoCols`.
- `PaperLib.Matrix.SymmFrobenius.sortedEig`, `PaperLib.Matrix.SymmFrobenius.sortedEigNat`,
  `PaperLib.Matrix.SymmFrobenius.sortedEigAsc`, `PaperLib.Matrix.SymmFrobenius.eigVecAsc`.
- `PaperLib.Matrix.SymmFrobenius.IsBottomEigFrame`,
  `PaperLib.Matrix.SymmFrobenius.bottomEigVectors`,
  `PaperLib.Matrix.SymmFrobenius.spectralFaceOfFrame`,
  `PaperLib.Matrix.SymmFrobenius.spectralFaceSet`.
- `PaperLib.Optimization.frankWolfeGap`.

## Main results

- `PaperLib.Matrix.SymmFrobenius.isCompact_unitSpectrahedron`,
  `PaperLib.Matrix.SymmFrobenius.norm_le_one_of_mem_unitSpectrahedron`,
  `PaperLib.Matrix.SymmFrobenius.norm_sub_le_sqrt_two_of_mem_unitSpectrahedron`.
- `PaperLib.Matrix.SymmFrobenius.sortedEig_diagonal_of_antitone`,
  `PaperLib.Matrix.SymmFrobenius.sum_sq_sortedEig_sub_le_norm_sq`,
  `PaperLib.Matrix.SymmFrobenius.abs_sortedEigNat_sub_le_norm`.
- `PaperLib.Matrix.sum_mul_le_sum_doublyStochastic`,
  `PaperLib.Matrix.SymmFrobenius.sortedEigAsc_dotProduct_le_trace_orthogonal_mul`,
  `PaperLib.Matrix.SymmFrobenius.sortedEigAsc_zero_le_trace_orthogonal_mul_simplex`.
- `PaperLib.Matrix.SymmFrobenius.spectralFaceOfFrame_eq_spectralFaceSet`,
  `PaperLib.Matrix.SymmFrobenius.exists_mem_spectralFaceOfFrame_quad_growth`,
  `PaperLib.Matrix.SymmFrobenius.exists_mem_spectralFaceSet_quad_growth`,
  `PaperLib.Matrix.SymmFrobenius.not_exists_mem_spectralFaceOfFrame_quad_growth_fin_two`.
- `PaperLib.Optimization.apply_le_add_inner_gradient_add_div_norm_sq`,
  `PaperLib.Optimization.add_inner_gradient_le_of_convexOn`,
  `PaperLib.Optimization.frankWolfeGap_nonneg`, `PaperLib.Optimization.sub_le_frankWolfeGap`,
  `PaperLib.Optimization.frankWolfeGap_eq_zero_iff_isMinOn`.

## References

- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  `doi:10.1017/cbo9780511804441`.
- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press (2013),
  `doi:10.1017/cbo9781139020411`.
- M. Frank and P. Wolfe, *An algorithm for quadratic programming*, Naval Res. Logist. Quart. 3
  (1956), 95–110, `doi:10.1002/nav.3800030109`.
- J. C. Dunn and S. Harshbarger, *Conditional gradient algorithms with open loop step size rules*,
  J. Math. Anal. Appl. 62 (1978), 432–444, `doi:10.1016/0022-247x(78)90137-3`.
- A. Beck, *First-Order Methods in Optimization*, SIAM (2017), `doi:10.1137/1.9781611974997`.
- L. Ding, Y. Fei, Q. Xu, and C. Yang, *Spectral Frank–Wolfe Algorithm: Strict Complementarity
  and Linear Convergence*, `arXiv:2006.01719` (2020).
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

open scoped MatrixOrder Matrix.Norms.Frobenius in
private lemma posSemidef_trace_mul_le_trace_mul_trace {ι : Type*} [Fintype ι]
    {M N : Matrix ι ι ℝ} (hM : M.PosSemidef) (hN : N.PosSemidef) :
    (M * N).trace ≤ M.trace * N.trace := by
  classical
  let RM := CFC.sqrt M
  let RN := CFC.sqrt N
  have hRM : RMᴴ = RM := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian
  have hRN : RNᴴ = RN := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg N)).isHermitian
  have htrM : ‖RM‖ ^ 2 = M.trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hRM,
      CFC.sqrt_mul_sqrt_self M hM.nonneg]
  have htrN : ‖RN‖ ^ 2 = N.trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hRN,
      CFC.sqrt_mul_sqrt_self N hN.nonneg]
  have htrMN : ‖RM * RN‖ ^ 2 = (M * N).trace := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_mul, hRM, hRN, Matrix.mul_assoc, ← Matrix.mul_assoc RM RM RN,
      CFC.sqrt_mul_sqrt_self M hM.nonneg, ← Matrix.mul_assoc RN M RN, Matrix.trace_mul_cycle,
      CFC.sqrt_mul_sqrt_self N hN.nonneg, Matrix.trace_mul_comm]
  calc (M * N).trace = ‖RM * RN‖ ^ 2 := htrMN.symm
    _ ≤ (‖RM‖ * ‖RN‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le RM RN) 2
    _ = M.trace * N.trace := by rw [mul_pow, htrM, htrN]

namespace SymmFrobenius

open _root_.Matrix.SymmFrobenius

/-! ### 1. The unit spectrahedron -/

/-- The *unit spectrahedron* $\{X \in \mathbb{S}^\iota : \mathrm{tr}(X) = 1,\, X \succeq 0\}$. -/
def unitSpectrahedron (ι : Type*) [Fintype ι] : Set (SymmFrobenius ι) :=
  {X | X.toMatrix.trace = 1 ∧ X.toMatrix.PosSemidef}

/-- Definitional carrier formula for `PaperLib.Matrix.SymmFrobenius.unitSpectrahedron`. -/
lemma unitSpectrahedron_def (ι : Type*) [Fintype ι] :
    unitSpectrahedron ι = {X | X.toMatrix.trace = 1 ∧ X.toMatrix.PosSemidef} := (rfl)

section UnitSpectrahedron
variable {ι : Type*} [Fintype ι]

@[simp, grind =] lemma mem_unitSpectrahedron_iff {X : SymmFrobenius ι} :
    X ∈ unitSpectrahedron ι ↔ X.toMatrix.trace = 1 ∧ X.toMatrix.PosSemidef := .rfl

/-- Characterization of `unitSpectrahedron ι` as the unit-trace slice of `ProperCone.psdCone ι`. -/
theorem mem_unitSpectrahedron_iff_mem_psdCone {X : SymmFrobenius ι} :
    X ∈ unitSpectrahedron ι ↔ X.toMatrix.trace = 1 ∧ X ∈ ProperCone.psdCone ι := .rfl

/-- The unit spectrahedron `unitSpectrahedron ι` is convex in `Matrix.SymmFrobenius ι`. -/
theorem convex_unitSpectrahedron : Convex ℝ (unitSpectrahedron ι) := by
  intro X hX Y hY a b ha hb hab
  refine ⟨?_, by rw [map_add, map_smul, map_smul]; exact (hX.2.smul ha).add (hY.2.smul hb)⟩
  rw [map_add, map_smul, map_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hX.1,
    hY.1, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]

/-- The unit spectrahedron `unitSpectrahedron ι` is closed in `Matrix.SymmFrobenius ι`. -/
theorem isClosed_unitSpectrahedron : IsClosed (unitSpectrahedron ι) :=
  (isClosed_eq (LinearMap.continuous_of_finiteDimensional
    ((Matrix.traceLinearMap ι ℝ ℝ).comp toMatrix)) continuous_const).inter
    (ProperCone.psdCone ι).isClosed

/-- Every `X ∈ unitSpectrahedron ι` satisfies `‖X‖ ^ 2 ≤ 1`. -/
theorem norm_sq_le_one_of_mem_unitSpectrahedron {X : SymmFrobenius ι}
    (hX : X ∈ unitSpectrahedron ι) : ‖X‖ ^ 2 ≤ 1 := by
  rw [X.norm_sq_eq_trace_sq]; simpa [hX.1] using posSemidef_trace_mul_le_trace_mul_trace hX.2 hX.2

/-- Every `X ∈ unitSpectrahedron ι` has Frobenius norm at most `1`. -/
theorem norm_le_one_of_mem_unitSpectrahedron {X : SymmFrobenius ι} (hX : X ∈ unitSpectrahedron ι) :
    ‖X‖ ≤ 1 :=
  (sq_le_sq₀ (norm_nonneg X) zero_le_one).mp
    (by simpa using norm_sq_le_one_of_mem_unitSpectrahedron hX)

/-- The unit spectrahedron `unitSpectrahedron ι` is bounded in `Matrix.SymmFrobenius ι`. -/
theorem isBounded_unitSpectrahedron : Bornology.IsBounded (unitSpectrahedron ι) :=
  Metric.isBounded_iff_subset_closedBall 0 |>.mpr
    ⟨1, fun _ hX ↦ by simpa using norm_le_one_of_mem_unitSpectrahedron hX⟩

/-- The unit spectrahedron `unitSpectrahedron ι` is compact in `Matrix.SymmFrobenius ι`. -/
theorem isCompact_unitSpectrahedron : IsCompact (unitSpectrahedron ι) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_unitSpectrahedron isBounded_unitSpectrahedron

/-- Any two elements of `unitSpectrahedron ι` have nonnegative Frobenius inner product. -/
theorem inner_nonneg_of_mem_unitSpectrahedron {X Y : SymmFrobenius ι}
    (hX : X ∈ unitSpectrahedron ι) (hY : Y ∈ unitSpectrahedron ι) : 0 ≤ inner ℝ X Y :=
  ProperCone.inner_nonneg_of_mem_psdCone hX.2 hY.2

/-- Any two elements `X, Y ∈ unitSpectrahedron ι` satisfy `‖X - Y‖ ^ 2 ≤ 2`. -/
theorem norm_sub_sq_le_two_of_mem_unitSpectrahedron {X Y : SymmFrobenius ι}
    (hX : X ∈ unitSpectrahedron ι) (hY : Y ∈ unitSpectrahedron ι) : ‖X - Y‖ ^ 2 ≤ 2 := by
  rw [norm_sub_sq_real]
  linarith [norm_sq_le_one_of_mem_unitSpectrahedron hX, norm_sq_le_one_of_mem_unitSpectrahedron hY,
    inner_nonneg_of_mem_unitSpectrahedron hX hY]

/-- Frobenius diameter bound: any `X, Y ∈ unitSpectrahedron ι` satisfy `‖X - Y‖ ≤ √2`. -/
theorem norm_sub_le_sqrt_two_of_mem_unitSpectrahedron {X Y : SymmFrobenius ι}
    (hX : X ∈ unitSpectrahedron ι) (hY : Y ∈ unitSpectrahedron ι) : ‖X - Y‖ ≤ √2 :=
  Real.le_sqrt_of_sq_le (norm_sub_sq_le_two_of_mem_unitSpectrahedron hX hY)

/-- For every unit Euclidean vector `‖v‖ = 1`, `outerSelf v` belongs to `unitSpectrahedron ι`. -/
theorem outerSelf_mem_unitSpectrahedron {v : EuclideanSpace ℝ ι} (hv : ‖v‖ = 1) :
    outerSelf v ∈ unitSpectrahedron ι := by
  refine ⟨?_, posSemidef_toMatrix_outerSelf v⟩
  have hsq : ∑ i : ι, v.ofLp i * v.ofLp i = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  simp only [Matrix.trace, Matrix.diag_apply, toMatrix_outerSelf_apply, hsq, hv, one_pow]
end UnitSpectrahedron

section UniformState
variable (ι : Type*) [Fintype ι]

/-- The *uniform symmetric state* `(Fintype.card ι)⁻¹ • I` in `Matrix.SymmFrobenius ι`. -/
noncomputable def uniformState [DecidableEq ι] : SymmFrobenius ι :=
  (Fintype.card ι : ℝ)⁻¹ • ofIsSymm 1 Matrix.isSymm_one

/-- Definitional formula for `PaperLib.Matrix.SymmFrobenius.uniformState`. -/
lemma uniformState_def [DecidableEq ι] :
    uniformState ι = (Fintype.card ι : ℝ)⁻¹ • ofIsSymm 1 Matrix.isSymm_one := (rfl)

@[simp, grind =] lemma toMatrix_uniformState [DecidableEq ι] :
    (uniformState ι).toMatrix = (Fintype.card ι : ℝ)⁻¹ • (1 : Matrix ι ι ℝ) := by
  rw [uniformState_def, map_smul, toMatrix_ofIsSymm]

/-- For nonempty finite `ι`, `uniformState ι` belongs to `unitSpectrahedron ι`. -/
theorem uniformState_mem_unitSpectrahedron [DecidableEq ι] [Nonempty ι] :
    uniformState ι ∈ unitSpectrahedron ι := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mem_unitSpectrahedron_iff, toMatrix_uniformState]
  refine ⟨?_, Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg _))⟩
  rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, inv_mul_cancel₀ hc]

/-- For nonempty finite `ι`, `unitSpectrahedron ι` is nonempty. -/
theorem unitSpectrahedron_nonempty [Nonempty ι] : (unitSpectrahedron ι).Nonempty := by
  classical exact ⟨uniformState ι, uniformState_mem_unitSpectrahedron ι⟩
end UniformState

section ConjByOrthoCols
variable {ι κ : Type*} [Fintype κ]

/-- Symmetric congruence map $S \mapsto V S V^\top$ along `V : Matrix ι κ ℝ`. -/
def conjByOrthoCols (V : Matrix ι κ ℝ) (S : SymmFrobenius κ) : SymmFrobenius ι :=
  ofIsSymm (V * S.toMatrix * Vᵀ) (by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
      S.transpose_toMatrix, Matrix.mul_assoc])

/-- Definitional formula for `PaperLib.Matrix.SymmFrobenius.conjByOrthoCols`. -/
lemma conjByOrthoCols_def (V : Matrix ι κ ℝ) (S : SymmFrobenius κ) :
    conjByOrthoCols V S = ofIsSymm (V * S.toMatrix * Vᵀ) (by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
        S.transpose_toMatrix, Matrix.mul_assoc]) := (rfl)

@[simp, grind =] lemma toMatrix_conjByOrthoCols (V : Matrix ι κ ℝ) (S : SymmFrobenius κ) :
    (conjByOrthoCols V S).toMatrix = V * S.toMatrix * Vᵀ := toMatrix_ofIsSymm _ _

@[simp] lemma conjByOrthoCols_zero (V : Matrix ι κ ℝ) :
    conjByOrthoCols V (0 : SymmFrobenius κ) = 0 := toMatrix_injective (by simp)

/-- Additivity of `conjByOrthoCols V`. -/
theorem conjByOrthoCols_add (V : Matrix ι κ ℝ) (S₁ S₂ : SymmFrobenius κ) :
    conjByOrthoCols V (S₁ + S₂) = conjByOrthoCols V S₁ + conjByOrthoCols V S₂ :=
  toMatrix_injective (by simp [Matrix.mul_add, Matrix.add_mul])

/-- Subtraction compatibility of `conjByOrthoCols V`. -/
theorem conjByOrthoCols_sub (V : Matrix ι κ ℝ) (S₁ S₂ : SymmFrobenius κ) :
    conjByOrthoCols V (S₁ - S₂) = conjByOrthoCols V S₁ - conjByOrthoCols V S₂ :=
  toMatrix_injective (by simp [Matrix.mul_sub, Matrix.sub_mul])

/-- Scalar-multiplication compatibility of `conjByOrthoCols V`. -/
theorem conjByOrthoCols_smul (V : Matrix ι κ ℝ) (r : ℝ) (S : SymmFrobenius κ) :
    conjByOrthoCols V (r • S) = r • conjByOrthoCols V S :=
  toMatrix_injective (by simp [Matrix.mul_smul, Matrix.smul_mul])

/-- Composition of `conjByOrthoCols` along compatible matrices `U` and `V`. -/
theorem conjByOrthoCols_conjByOrthoCols {μ : Type*} [Fintype μ]
    (U : Matrix ι κ ℝ) (V : Matrix κ μ ℝ) (S : SymmFrobenius μ) :
    conjByOrthoCols U (conjByOrthoCols V S) = conjByOrthoCols (U * V) S :=
  toMatrix_injective
    (by simp only [toMatrix_conjByOrthoCols, Matrix.transpose_mul, Matrix.mul_assoc])

/-- When `Vᵀ * V = 1`, `conjByOrthoCols V` preserves the Frobenius inner product. -/
theorem inner_conjByOrthoCols [Fintype ι] [DecidableEq κ] {V : Matrix ι κ ℝ} (hV : Vᵀ * V = 1)
    (S₁ S₂ : SymmFrobenius κ) :
    inner ℝ (conjByOrthoCols V S₁) (conjByOrthoCols V S₂) = inner ℝ S₁ S₂ := by
  rw [inner_eq_trace_mul, inner_eq_trace_mul, toMatrix_conjByOrthoCols, toMatrix_conjByOrthoCols]
  calc (V * S₁.toMatrix * Vᵀ * (V * S₂.toMatrix * Vᵀ)).trace
    _ = (V * S₁.toMatrix * (Vᵀ * V) * S₂.toMatrix * Vᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = (V * (S₁.toMatrix * S₂.toMatrix) * Vᵀ).trace := by
        rw [hV, Matrix.mul_one, Matrix.mul_assoc V S₁.toMatrix S₂.toMatrix]
    _ = (Vᵀ * V * (S₁.toMatrix * S₂.toMatrix)).trace := Matrix.trace_mul_cycle _ _ _
    _ = (S₁.toMatrix * S₂.toMatrix).trace := by rw [hV, Matrix.one_mul]

/-- When `Vᵀ * V = 1`, `conjByOrthoCols V` is a Frobenius isometry. -/
theorem norm_conjByOrthoCols [Fintype ι] [DecidableEq κ] {V : Matrix ι κ ℝ} (hV : Vᵀ * V = 1)
    (S : SymmFrobenius κ) : ‖conjByOrthoCols V S‖ = ‖S‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_conjByOrthoCols hV])

/-- Conjugation by a partial isometry (`Vᵀ * V = 1`) preserves membership in `unitSpectrahedron`. -/
theorem conjByOrthoCols_mem_unitSpectrahedron [Fintype ι] [DecidableEq κ] {V : Matrix ι κ ℝ}
    (hV : Vᵀ * V = 1) {S : SymmFrobenius κ} (hS : S ∈ unitSpectrahedron κ) :
    conjByOrthoCols V S ∈ unitSpectrahedron ι := by
  rw [mem_unitSpectrahedron_iff, toMatrix_conjByOrthoCols]
  refine ⟨by rw [Matrix.trace_mul_cycle, hV, Matrix.one_mul, hS.1], ?_⟩
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.2.mul_mul_conjTranspose_same V
end ConjByOrthoCols

/-! ### 2. Ordered eigenvalues, ascending eigenvectors, and perturbation bounds -/

section OrderedSpectrum
variable {n : ℕ}

/-- Decreasingly ordered eigenvalues $\lambda_0(X) \ge \dots \ge \lambda_{n-1}(X)$ of `X`. -/
noncomputable def sortedEig (X : SymmFrobenius (Fin n)) : Fin n → ℝ :=
  fun i ↦ X.isHermitian_toMatrix.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

/-- Definitional formula for `PaperLib.Matrix.SymmFrobenius.sortedEig`. -/
lemma sortedEig_def (X : SymmFrobenius (Fin n)) :
    sortedEig X =
      fun i ↦ X.isHermitian_toMatrix.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) :=
  (rfl)

/-- `sortedEig X` is antitone (nonincreasing) on `Fin n`. -/
theorem sortedEig_antitone (X : SymmFrobenius (Fin n)) : Antitone (sortedEig X) :=
  fun _ _ hij ↦ X.isHermitian_toMatrix.eigenvalues₀_antitone hij

/-- The sum of the ordered eigenvalues `sortedEig X` equals `X.toMatrix.trace`. -/
theorem sum_sortedEig_eq_trace (X : SymmFrobenius (Fin n)) :
    ∑ i : Fin n, sortedEig X i = X.toMatrix.trace := by
  have htr := X.isHermitian_toMatrix.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  let e₁ := (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv
  let e₂ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  exact (e₁.sum_comp X.isHermitian_toMatrix.eigenvalues₀).trans
    ((Finset.sum_congr rfl fun k _ ↦
      (X.isHermitian_toMatrix.eigenvalues_apply_equivOfCardEq k).symm).trans
      ((e₂.sum_comp X.isHermitian_toMatrix.eigenvalues).trans htr.symm))

/-- Every ordered eigenvalue of positive semidefinite `X` is nonnegative. -/
theorem sortedEig_nonneg_of_posSemidef {X : SymmFrobenius (Fin n)} (hX : X.toMatrix.PosSemidef)
    (i : Fin n) : 0 ≤ sortedEig X i :=
  hX.eigenvalues₀_nonneg (Fin.cast (Fintype.card_fin n).symm i)

/-- Every ordered eigenvalue of `X ∈ unitSpectrahedron (Fin n)` lies in `[0, 1]`. -/
theorem sortedEig_mem_Icc_of_mem_unitSpectrahedron {X : SymmFrobenius (Fin n)}
    (hX : X ∈ unitSpectrahedron (Fin n)) (i : Fin n) : sortedEig X i ∈ Set.Icc 0 1 :=
  ⟨sortedEig_nonneg_of_posSemidef hX.2 i,
    (Finset.single_le_sum (fun j _ ↦ sortedEig_nonneg_of_posSemidef hX.2 j)
      (Finset.mem_univ i)).trans_eq ((sum_sortedEig_eq_trace X).trans hX.1)⟩

/-- The matrix rank of `X.toMatrix` equals the number of nonzero entries of `sortedEig X`. -/
theorem rank_eq_card_sortedEig_ne_zero (X : SymmFrobenius (Fin n)) :
    X.toMatrix.rank = Fintype.card {i : Fin n // sortedEig X i ≠ 0} := by
  classical
  rw [X.isHermitian_toMatrix.rank_eq_card_non_zero_eigenvalues₀]
  exact Fintype.card_congr
    (((Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv.subtypeEquiv fun _ ↦ .rfl).symm)

/-- For positive semidefinite `X`, `X.toMatrix.rank ≤ r` iff `sortedEig X i = 0` for `r ≤ i.1`. -/
theorem rank_le_iff_sortedEig_eq_zero {X : SymmFrobenius (Fin n)} (hX : X.toMatrix.PosSemidef)
    (r : ℕ) : X.toMatrix.rank ≤ r ↔ ∀ i : Fin n, r ≤ i.1 → sortedEig X i = 0 := by
  rw [hX.rank_le_iff_eigenvalues₀_eq_zero r]
  exact ⟨fun h i hi ↦ h (Fin.cast (Fintype.card_fin n).symm i) hi,
    fun h j hj ↦ h (Fin.cast (Fintype.card_fin n) j) hj⟩

/-- For any antitone diagonal tuple `d : Fin n → ℝ`, `sortedEig` of `Matrix.diagonal d` equals
`d`. -/
theorem sortedEig_diagonal_of_antitone {d : Fin n → ℝ} (hd : Antitone d) :
    sortedEig (ofIsSymm (Matrix.diagonal d) (Matrix.isSymm_diagonal d)) = d := by
  let D : SymmFrobenius (Fin n) := ofIsSymm (Matrix.diagonal d) (Matrix.isSymm_diagonal d)
  have hroots : D.toMatrix.charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [toMatrix_ofIsSymm, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort₁ : (D.toMatrix.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn d := by
    rw [hroots, show (RCLike.re : ℝ → ℝ) = id from rfl, Multiset.map_id, Fin.univ_val_map,
      Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hd.sortedGE_ofFn
  have hlist := D.isHermitian_toMatrix.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort₁
  funext i
  have hi₀ : i.1 < Fintype.card (Fin n) := (Fintype.card_fin n).symm ▸ i.2
  have hget := congrArg (fun l : List ℝ ↦ l[i.1]?) hlist
  rw [List.getElem?_ofFn, List.getElem?_ofFn] at hget
  simp only [hi₀, i.2, ↓reduceDIte] at hget; exact Option.some.inj hget

/-- Zero-extended ordered eigenvalues of `X : Matrix.SymmFrobenius (Fin n)` indexed by `ℕ`. -/
noncomputable def sortedEigNat (X : SymmFrobenius (Fin n)) (k : ℕ) : ℝ :=
  if hk : k < n then sortedEig X ⟨k, hk⟩ else 0

/-- Definitional formula for `PaperLib.Matrix.SymmFrobenius.sortedEigNat`. -/
lemma sortedEigNat_def (X : SymmFrobenius (Fin n)) (k : ℕ) :
    sortedEigNat X k = if hk : k < n then sortedEig X ⟨k, hk⟩ else 0 := (rfl)

@[simp, grind =] lemma sortedEigNat_of_lt (X : SymmFrobenius (Fin n)) {k : ℕ} (hk : k < n) :
    sortedEigNat X k = sortedEig X ⟨k, hk⟩ := by simp [sortedEigNat, hk]

@[simp, grind =] lemma sortedEigNat_of_ge (X : SymmFrobenius (Fin n)) {k : ℕ} (hk : n ≤ k) :
    sortedEigNat X k = 0 := by simp [sortedEigNat, not_lt.mpr hk]

/-- `sortedEigNat X` is antitone across indices `j ≤ k < n`. -/
theorem sortedEigNat_antitone_lt (X : SymmFrobenius (Fin n)) {j k : ℕ} (hjk : j ≤ k) (hk : k < n) :
    sortedEigNat X k ≤ sortedEigNat X j := by
  rw [sortedEigNat_of_lt X hk, sortedEigNat_of_lt X (lt_of_le_of_lt hjk hk)]
  exact sortedEig_antitone X hjk

/-- Nonnegativity of `sortedEigNat X k` for positive semidefinite `X` and all `k : ℕ`. -/
theorem sortedEigNat_nonneg_of_posSemidef {X : SymmFrobenius (Fin n)} (hX : X.toMatrix.PosSemidef)
    (k : ℕ) : 0 ≤ sortedEigNat X k := by
  by_cases hk : k < n
  · rw [sortedEigNat_of_lt X hk]; exact sortedEig_nonneg_of_posSemidef hX ⟨k, hk⟩
  · simp [le_of_not_gt hk]

/-- Global antitonicity of `sortedEigNat X : ℕ → ℝ` for positive semidefinite `X`. -/
theorem sortedEigNat_antitone_of_posSemidef {X : SymmFrobenius (Fin n)}
    (hX : X.toMatrix.PosSemidef) : Antitone (sortedEigNat X) := fun j k hjk ↦ by
  by_cases hk : k < n
  · exact sortedEigNat_antitone_lt X hjk hk
  · rw [sortedEigNat_of_ge X (le_of_not_gt hk)]; exact sortedEigNat_nonneg_of_posSemidef hX j

/-- For positive semidefinite `X` of rank at most `r`, `sortedEigNat X k = 0` for all `k ≥ r`. -/
theorem sortedEigNat_eq_zero_of_rank_le {X : SymmFrobenius (Fin n)} (hX : X.toMatrix.PosSemidef)
    {r k : ℕ} (hr : X.toMatrix.rank ≤ r) (hk : r ≤ k) : sortedEigNat X k = 0 := by
  by_cases hkn : k < n
  · rw [sortedEigNat_of_lt X hkn]; exact (rank_le_iff_sortedEig_eq_zero hX r).mp hr ⟨k, hkn⟩ hk
  · exact sortedEigNat_of_ge X (le_of_not_gt hkn)

/-- For positive semidefinite `X`, `0 < sortedEigNat X k` whenever `k < X.toMatrix.rank`. -/
theorem sortedEigNat_pos_of_lt_rank {X : SymmFrobenius (Fin n)} (hX : X.toMatrix.PosSemidef)
    {k : ℕ} (hk : k < X.toMatrix.rank) : 0 < sortedEigNat X k := by
  have hkn : k < n := by
    classical refine lt_of_lt_of_le hk ?_
    rw [rank_eq_card_sortedEig_ne_zero X]
    exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)
  refine lt_of_le_of_ne (sortedEigNat_nonneg_of_posSemidef hX k) fun h0 ↦ ?_
  have hk0 : sortedEig X ⟨k, hkn⟩ = 0 := by rwa [← sortedEigNat_of_lt X hkn, eq_comm]
  have hzero : ∀ i : Fin n, k ≤ i.1 → sortedEig X i = 0 := fun i hi ↦
    le_antisymm ((sortedEig_antitone X hi).trans_eq hk0) (sortedEig_nonneg_of_posSemidef hX i)
  exact not_le_of_gt hk ((rank_le_iff_sortedEig_eq_zero hX k).mpr hzero)

/-- Harmonic spectral decay on `unitSpectrahedron (Fin n)`:
`((k : ℝ) + 1) * sortedEigNat X k ≤ 1`. -/
theorem mul_sortedEigNat_le_one_of_mem_unitSpectrahedron {X : SymmFrobenius (Fin n)}
    (hX : X ∈ unitSpectrahedron (Fin n)) (k : ℕ) : ((k : ℝ) + 1) * sortedEigNat X k ≤ 1 := by
  by_cases hk : k < n
  · let S : Finset (Fin n) := Finset.map (Fin.castLEEmb (by omega : k + 1 ≤ n)) Finset.univ
    calc ((k : ℝ) + 1) * sortedEigNat X k = ∑ _i ∈ S, sortedEigNat X k := by simp [S]
      _ ≤ ∑ i ∈ S, sortedEig X i := Finset.sum_le_sum fun i hi ↦ by
          simp only [S, Finset.mem_map, Finset.mem_univ, true_and] at hi; obtain ⟨j, rfl⟩ := hi
          rw [sortedEigNat_of_lt X hk]; exact sortedEig_antitone X (Nat.lt_succ_iff.mp j.2)
      _ ≤ ∑ i : Fin n, sortedEig X i :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦ sortedEig_nonneg_of_posSemidef hX.2 i
      _ = 1 := (sum_sortedEig_eq_trace X).trans hX.1
  · simp [sortedEigNat_of_ge X (le_of_not_gt hk)]

/-- Reciprocal form of harmonic spectral decay: `sortedEigNat X k ≤ ((k : ℝ) + 1)⁻¹`. -/
theorem sortedEigNat_le_inv_of_mem_unitSpectrahedron {X : SymmFrobenius (Fin n)}
    (hX : X ∈ unitSpectrahedron (Fin n)) (k : ℕ) : sortedEigNat X k ≤ ((k : ℝ) + 1)⁻¹ := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  calc sortedEigNat X k = ((k : ℝ) + 1)⁻¹ * (((k : ℝ) + 1) * sortedEigNat X k) := by field_simp
    _ ≤ ((k : ℝ) + 1)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (mul_sortedEigNat_le_one_of_mem_unitSpectrahedron hX k)
          (inv_nonneg.mpr hk1.le)
    _ = ((k : ℝ) + 1)⁻¹ := mul_one _

/-- **Hoffman–Wielandt inequality** on `Matrix.SymmFrobenius (Fin n)`:
`∑ i, (sortedEig X i - sortedEig Y i) ^ 2 ≤ ‖X - Y‖ ^ 2`. -/
theorem sum_sq_sortedEig_sub_le_norm_sq (X Y : SymmFrobenius (Fin n)) :
    ∑ i : Fin n, (sortedEig X i - sortedEig Y i) ^ 2 ≤ ‖X - Y‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hhw :=
    X.isHermitian_toMatrix.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq Y.isHermitian_toMatrix
  have hsum := (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv.sum_comp fun k ↦
    (X.isHermitian_toMatrix.eigenvalues₀ k - Y.isHermitian_toMatrix.eigenvalues₀ k) ^ 2
  exact hsum.trans_le (hhw.trans_eq (by rw [← map_sub]; rfl))

/-- Euclidean `L²` norm form of Hoffman–Wielandt on `Matrix.SymmFrobenius (Fin n)`. -/
theorem norm_toLp_sortedEig_sub_le (X Y : SymmFrobenius (Fin n)) :
    ‖WithLp.toLp 2 (sortedEig X - sortedEig Y)‖ ≤ ‖X - Y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  simpa only [Pi.sub_apply, Real.norm_eq_abs, sq_abs] using sum_sq_sortedEig_sub_le_norm_sq X Y

/-- Pointwise Frobenius eigenvalue perturbation bound on `Matrix.SymmFrobenius (Fin n)`. -/
theorem abs_sortedEig_sub_le_norm (X Y : SymmFrobenius (Fin n)) (i : Fin n) :
    |sortedEig X i - sortedEig Y i| ≤ ‖X - Y‖ :=
  (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp <| (sq_abs _).trans_le <|
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (sortedEig X j - sortedEig Y j))
      (Finset.mem_univ i)).trans (sum_sq_sortedEig_sub_le_norm_sq X Y)

/-- Uniform `ℕ`-indexed Frobenius eigenvalue perturbation bound for all `k : ℕ`. -/
theorem abs_sortedEigNat_sub_le_norm (X Y : SymmFrobenius (Fin n)) (k : ℕ) :
    |sortedEigNat X k - sortedEigNat Y k| ≤ ‖X - Y‖ := by
  by_cases hk : k < n
  · simpa only [sortedEigNat_of_lt _ hk] using abs_sortedEig_sub_le_norm X Y ⟨k, hk⟩
  · simp [sortedEigNat_of_ge _ (le_of_not_gt hk)]

/-- Ascendingly ordered eigenvalues $\mu_0(G) \le \dots \le \mu_{n-1}(G)$ of `G`. -/
noncomputable def sortedEigAsc (G : SymmFrobenius (Fin n)) : Fin n → ℝ := fun i ↦ sortedEig G i.rev

/-- Definitional formula for `PaperLib.Matrix.SymmFrobenius.sortedEigAsc`. -/
lemma sortedEigAsc_def (G : SymmFrobenius (Fin n)) :
    sortedEigAsc G = fun i ↦ sortedEig G i.rev :=
  (rfl)

@[simp, grind =] lemma sortedEigAsc_apply (G : SymmFrobenius (Fin n)) (i : Fin n) :
    sortedEigAsc G i = sortedEig G i.rev := (rfl)

/-- `sortedEigAsc G` is monotone (nondecreasing) on `Fin n`. -/
theorem sortedEigAsc_monotone (G : SymmFrobenius (Fin n)) : Monotone (sortedEigAsc G) :=
  fun _ _ hij ↦ sortedEig_antitone G (Fin.rev_le_rev.mpr hij)

/-- Reindexing identity `sortedEigAsc G j = sortedEigNat G (n - 1 - j.1)` for `j : Fin n`. -/
theorem sortedEigAsc_eq_sortedEigNat (G : SymmFrobenius (Fin n)) (j : Fin n) :
    sortedEigAsc G j = sortedEigNat G (n - 1 - j.1) := by
  have hj2 := j.2; have hj : n - 1 - j.1 < n := by omega
  rw [sortedEigAsc_apply, sortedEigNat_of_lt G hj]
  congr 1; ext; change n - (j.1 + 1) = n - 1 - j.1; omega

private noncomputable def ascPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  Fin.revPerm.trans ((Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))))

private lemma eigenvalues_ascPerm (G : SymmFrobenius (Fin n)) (j : Fin n) :
    G.isHermitian_toMatrix.eigenvalues (ascPerm n j) = sortedEigAsc G j :=
  G.isHermitian_toMatrix.eigenvalues_apply_equivOfCardEq (Fin.cast (Fintype.card_fin n).symm j.rev)

/-- Canonical orthogonal `n × n` matrix `eigVecAsc G` whose `j`-th column is a normalized
eigenvector of `G.toMatrix` with eigenvalue `sortedEigAsc G j`. -/
noncomputable def eigVecAsc (G : SymmFrobenius (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (G.isHermitian_toMatrix.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ).submatrix id (ascPerm n)

/-- Column orthonormality `(eigVecAsc G)ᵀ * eigVecAsc G = 1`. -/
@[simp] theorem transpose_eigVecAsc_mul_self (G : SymmFrobenius (Fin n)) :
    (eigVecAsc G)ᵀ * eigVecAsc G = 1 := by
  let U : Matrix (Fin n) (Fin n) ℝ := G.isHermitian_toMatrix.eigenvectorUnitary
  have hU : Uᵀ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      G.isHermitian_toMatrix.eigenvectorUnitary.prop.1
  ext j k
  simpa only [eigVecAsc, U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, (ascPerm n).injective.eq_iff] using
    congrFun (congrFun hU (ascPerm n j)) (ascPerm n k)

/-- Row orthonormality `eigVecAsc G * (eigVecAsc G)ᵀ = 1`. -/
@[simp] theorem eigVecAsc_mul_transpose_self (G : SymmFrobenius (Fin n)) :
    eigVecAsc G * (eigVecAsc G)ᵀ = 1 := mul_eq_one_comm.mp (transpose_eigVecAsc_mul_self G)

/-- `eigVecAsc G` belongs to the real orthogonal group `Matrix.orthogonalGroup (Fin n) ℝ`. -/
theorem eigVecAsc_mem_orthogonalGroup (G : SymmFrobenius (Fin n)) :
    eigVecAsc G ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr (eigVecAsc_mul_transpose_self G)

/-- The `j`-th column of `eigVecAsc G` is an eigenvector of `G.toMatrix` for `sortedEigAsc G j`. -/
theorem toMatrix_mulVec_col_eigVecAsc (G : SymmFrobenius (Fin n)) (j : Fin n) :
    G.toMatrix *ᵥ (fun i ↦ eigVecAsc G i j) = sortedEigAsc G j • (fun i ↦ eigVecAsc G i j) := by
  simpa only [eigVecAsc, Matrix.submatrix_apply, id_eq, Matrix.IsHermitian.eigenvectorUnitary_apply,
    eigenvalues_ascPerm G j] using G.isHermitian_toMatrix.mulVec_eigenvectorBasis (ascPerm n j)

/-- Matrix eigenvector identity
`G.toMatrix * eigVecAsc G = eigVecAsc G * diagonal (sortedEigAsc G)`. -/
theorem toMatrix_mul_eigVecAsc (G : SymmFrobenius (Fin n)) :
    G.toMatrix * eigVecAsc G = eigVecAsc G * Matrix.diagonal (sortedEigAsc G) := by
  ext i j; rw [Matrix.mul_diagonal]
  exact (congrFun (toMatrix_mulVec_col_eigVecAsc G j) i).trans (mul_comm _ _)

/-- Canonical ascending orthogonal diagonalization
`(eigVecAsc G)ᵀ * G.toMatrix * eigVecAsc G = Matrix.diagonal (sortedEigAsc G)`. -/
theorem transpose_eigVecAsc_mul_toMatrix_mul (G : SymmFrobenius (Fin n)) :
    (eigVecAsc G)ᵀ * G.toMatrix * eigVecAsc G = Matrix.diagonal (sortedEigAsc G) := by
  rw [Matrix.mul_assoc, toMatrix_mul_eigVecAsc G, ← Matrix.mul_assoc,
    transpose_eigVecAsc_mul_self G, Matrix.one_mul]
end OrderedSpectrum

end SymmFrobenius

/-! ### 3. Symmetric Fan–von Neumann trace inequality -/

section FanTrace

private lemma sum_Iic_le_sum_doublyStochastic {n : ℕ} {g : Fin n → ℝ} (hg : Monotone g)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : D ∈ doublyStochastic ℝ (Fin n)) (r : Fin n) :
    ∑ i ∈ Finset.Iic r, g i ≤ ∑ k : Fin n, g k * ∑ i ∈ Finset.Iic r, D k i := by
  obtain ⟨hD_nn, hD_row, hD_col⟩ := mem_doublyStochastic_iff_sum.mp hD
  let w : Fin n → ℝ := fun k ↦ ∑ i ∈ Finset.Iic r, D k i
  let ind : Fin n → ℝ := fun k ↦ if k ∈ Finset.Iic r then 1 else 0
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ Finset.sum_nonneg fun i _ ↦ hD_nn k i
  have hw_le : ∀ k, w k ≤ 1 := fun k ↦
    (Finset.sum_le_univ_sum_of_nonneg fun i ↦ hD_nn k i).trans_eq (hD_row k)
  have hw_sum : ∑ k : Fin n, (w k - ind k) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ k : Fin n, w k = ((Finset.Iic r).card : ℝ) :=
      (Finset.sum_comm (f := fun k i ↦ D k i)).trans (by simp [hD_col])
    have h2 : ∑ k : Fin n, ind k = ((Finset.Iic r).card : ℝ) := by
      dsimp only [ind]; rw [Finset.sum_ite_mem, Finset.univ_inter]; simp
    linarith
  have hnonneg : 0 ≤ ∑ k : Fin n, (g k - g r) * (w k - ind k) := Finset.sum_nonneg fun k _ ↦ by
    by_cases hkr : k ≤ r
    · simp only [ind, Finset.mem_Iic, hkr, ↓reduceIte]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hg hkr)) (sub_nonpos.mpr (hw_le k))
    · simp only [ind, Finset.mem_Iic, hkr, ↓reduceIte, sub_zero]
      exact mul_nonneg (sub_nonneg.mpr (hg (le_of_not_ge hkr))) (hw_nn k)
  have hind_sum : ∑ k : Fin n, g k * ind k = ∑ i ∈ Finset.Iic r, g i := by
    simp only [ind, mul_ite, mul_one, mul_zero]; rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hexpand : ∑ k : Fin n, (g k - g r) * (w k - ind k) =
      (∑ k : Fin n, g k * w k) - ∑ i ∈ Finset.Iic r, g i := calc
    ∑ k : Fin n, (g k - g r) * (w k - ind k)
      = (∑ k : Fin n, g k * w k - ∑ k : Fin n, g k * ind k) - g r * ∑ k : Fin n, (w k - ind k) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (∑ k : Fin n, g k * w k) - ∑ i ∈ Finset.Iic r, g i := by
          rw [hw_sum, mul_zero, sub_zero, hind_sum]
  linarith

private lemma apply_eq_last_add_sum_step {m : ℕ} (a : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    a i = a (Fin.last m) +
      ∑ r : Fin m, if i ∈ Finset.Iic r.castSucc then a r.castSucc - a r.succ else 0 := by
  induction m with
  | zero => rw [show i = Fin.last 0 from Fin.ext (by have := i.2; omega)]; simp
  | succ m ih =>
      by_cases hi : i = Fin.last (m + 1)
      · subst hi
        have hno : ∀ r : Fin (m + 1), ¬ (Fin.last (m + 1) ≤ r.castSucc) := fun r hr ↦ by
          have := r.2; change m + 1 ≤ r.1 at hr; omega
        simp [Finset.mem_Iic, hno]
      · have hlt : i.1 < m + 1 := by
          have := i.2; have : i.1 ≠ m + 1 := fun h ↦ hi (Fin.ext h); omega
        let j : Fin (m + 1) := ⟨i.1, hlt⟩
        rw [show i = j.castSucc from Fin.ext rfl, Fin.sum_univ_castSucc]
        have hjlast : j ≤ Fin.last m := Nat.le_of_lt_succ hlt
        have hstep := ih (fun k : Fin (m + 1) ↦ a k.castSucc) j
        simp only [Finset.mem_Iic, Fin.castSucc_le_castSucc_iff, Fin.succ_castSucc] at hstep ⊢
        simp only [hjlast, ↓reduceIte, Fin.succ_last]; linarith

private lemma sum_mul_row_stochastic_step {m : ℕ} (g a : Fin (m + 1) → ℝ)
    {M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hM : ∀ k, ∑ i, M k i = 1) :
    ∑ k : Fin (m + 1), ∑ i : Fin (m + 1), g k * M k i * a i =
      (∑ k : Fin (m + 1), g k * a (Fin.last m)) + ∑ r : Fin m, (a r.castSucc - a r.succ) *
        ∑ k : Fin (m + 1), g k * ∑ i ∈ Finset.Iic r.castSucc, M k i := by
  have hinner : ∀ k : Fin (m + 1), ∑ i : Fin (m + 1), g k * M k i * a i =
      g k * a (Fin.last m) + ∑ r : Fin m, (a r.castSucc - a r.succ) *
        (g k * ∑ i ∈ Finset.Iic r.castSucc, M k i) := fun k ↦ by
    conv_lhs => arg 2; ext i; rw [apply_eq_last_add_sum_step a i, mul_add, Finset.mul_sum]
    rw [Finset.sum_add_distrib]; congr 1
    · calc ∑ i : Fin (m + 1), g k * M k i * a (Fin.last m)
        _ = g k * a (Fin.last m) * ∑ i : Fin (m + 1), M k i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ = g k * a (Fin.last m) := by rw [hM k, mul_one]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hinner, Finset.sum_add_distrib]; congr 1
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm

/-- **Doubly-stochastic summation-by-parts inequality**: for any monotone `g : Fin n → ℝ`,
antitone `a : Fin n → ℝ`, and doubly stochastic matrix `D ∈ doublyStochastic ℝ (Fin n)`,
`∑ i, g i * a i ≤ ∑ k, ∑ i, g k * D k i * a i`. -/
theorem sum_mul_le_sum_doublyStochastic {n : ℕ} {g a : Fin n → ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hg : Monotone g) (ha : Antitone a) (hD : D ∈ doublyStochastic ℝ (Fin n)) :
    ∑ i : Fin n, g i * a i ≤ ∑ k : Fin n, ∑ i : Fin n, g k * D k i * a i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨_, hD_row, _⟩ := mem_doublyStochastic_iff_sum.mp hD
    have h1_row : ∀ k : Fin (m + 1), ∑ i, (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) k i = 1 :=
      (mem_doublyStochastic_iff_sum.mp (Submonoid.one_mem (doublyStochastic ℝ (Fin (m + 1))))).2.1
    have hlhs : ∑ i : Fin (m + 1), g i * a i =
        ∑ k : Fin (m + 1), ∑ i : Fin (m + 1), g k * (1 : Matrix _ _ ℝ) k i * a i :=
      Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.one_apply]
    rw [hlhs, sum_mul_row_stochastic_step g a h1_row, sum_mul_row_stochastic_step g a hD_row]
    refine add_le_add le_rfl (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_
      (sub_nonneg.mpr (ha (Fin.castSucc_le_succ r))))
    have hid : (∑ k : Fin (m + 1), g k * ∑ i ∈ Finset.Iic r.castSucc, (1 : Matrix _ _ ℝ) k i) =
        ∑ i ∈ Finset.Iic r.castSucc, g i := by
      have hrow : ∀ k : Fin (m + 1),
          (∑ i ∈ Finset.Iic r.castSucc, (1 : Matrix _ _ ℝ) k i) =
            if k ∈ Finset.Iic r.castSucc then 1 else 0 := fun k ↦ by simp [Matrix.one_apply]
      simp only [hrow, mul_ite, mul_one, mul_zero]; rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hid]; exact sum_Iic_le_sum_doublyStochastic hg hD r.castSucc
end FanTrace

namespace SymmFrobenius

open _root_.Matrix.SymmFrobenius

section SymmetricFanTrace
variable {n : ℕ} (G : SymmFrobenius (Fin n))

private lemma trace_orthogonal_conj_mul_diagonal (Q : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    (Qᵀ * G.toMatrix * Q * Matrix.diagonal w).trace =
      ∑ k : Fin n, ∑ i : Fin n, sortedEigAsc G k * (((eigVecAsc G)ᵀ * Q) k i) ^ 2 * w i := by
  let U := (eigVecAsc G)ᵀ * Q
  have hG : G.toMatrix = eigVecAsc G * Matrix.diagonal (sortedEigAsc G) * (eigVecAsc G)ᵀ := by
    rw [← Matrix.mul_one G.toMatrix, ← eigVecAsc_mul_transpose_self G, ← Matrix.mul_assoc,
      toMatrix_mul_eigVecAsc G]
  have hQGQ : Qᵀ * G.toMatrix * Q = Uᵀ * Matrix.diagonal (sortedEigAsc G) * U := by
    rw [hG]; simp only [U, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hQGQ]
  calc (Uᵀ * Matrix.diagonal (sortedEigAsc G) * U * Matrix.diagonal w).trace
    _ = ∑ i : Fin n, (Uᵀ * Matrix.diagonal (sortedEigAsc G) * U) i i * w i := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
    _ = ∑ i : Fin n, ∑ k : Fin n, sortedEigAsc G k * (U k i) ^ 2 * w i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
    _ = ∑ k : Fin n, ∑ i : Fin n, sortedEigAsc G k * (U k i) ^ 2 * w i := Finset.sum_comm

private lemma doublyStochastic_eigVecAsc_mul {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (Matrix.of fun k i ↦ (((eigVecAsc G)ᵀ * Q) k i) ^ 2) ∈ doublyStochastic ℝ (Fin n) := by
  let U := (eigVecAsc G)ᵀ * Q
  have hQQ' := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ
  have hQ'Q := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  have hUU' : U * Uᵀ = 1 := calc
    U * Uᵀ = (eigVecAsc G)ᵀ * Q * (Qᵀ * eigVecAsc G) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = (eigVecAsc G)ᵀ * (Q * Qᵀ) * eigVecAsc G := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᵀ (eigVecAsc G), ← Matrix.mul_assoc]
    _ = 1 := by rw [hQQ', Matrix.mul_one, transpose_eigVecAsc_mul_self G]
  have hU'U : Uᵀ * U = 1 := calc
    Uᵀ * U = Qᵀ * eigVecAsc G * ((eigVecAsc G)ᵀ * Q) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = Qᵀ * (eigVecAsc G * (eigVecAsc G)ᵀ) * Q := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (eigVecAsc G) _ Q, ← Matrix.mul_assoc]
    _ = 1 := by rw [eigVecAsc_mul_transpose_self G, Matrix.mul_one, hQ'Q]
  change (Matrix.of fun k i ↦ (U k i) ^ 2) ∈ doublyStochastic ℝ (Fin n)
  refine mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ ↦ sq_nonneg _, fun k ↦ ?_, fun i ↦ ?_⟩
  · simpa only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      sq] using congrFun (congrFun hUU' k) k
  · simpa only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
      sq] using congrFun (congrFun hU'U i) i

/-- **Symmetric Fan–von Neumann trace inequality**: for antitone `a : Fin n → ℝ` and
`Q ∈ Matrix.orthogonalGroup (Fin n) ℝ`,
`sortedEigAsc G ⬝ᵥ a ≤ (Qᵀ * G.toMatrix * Q * Matrix.diagonal a).trace`. -/
theorem sortedEigAsc_dotProduct_le_trace_orthogonal_mul {a : Fin n → ℝ} (ha : Antitone a)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    sortedEigAsc G ⬝ᵥ a ≤ (Qᵀ * G.toMatrix * Q * Matrix.diagonal a).trace := by
  rw [dotProduct, trace_orthogonal_conj_mul_diagonal]
  simpa only [Matrix.of_apply] using sum_mul_le_sum_doublyStochastic (sortedEigAsc_monotone G)
    ha (doublyStochastic_eigVecAsc_mul G hQ)

/-- Frobenius inner-product form of the symmetric Fan–von Neumann trace inequality. -/
theorem sortedEigAsc_dotProduct_le_inner_conjByOrthoCols_diagonal {a : Fin n → ℝ} (ha : Antitone a)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    sortedEigAsc G ⬝ᵥ a ≤
      inner ℝ G (conjByOrthoCols Q (ofIsSymm (Matrix.diagonal a) (Matrix.isSymm_diagonal a))) := by
  rw [inner_eq_trace_mul, toMatrix_conjByOrthoCols, toMatrix_ofIsSymm]
  have htr : (G.toMatrix * (Q * Matrix.diagonal a * Qᵀ)).trace =
      (Qᵀ * G.toMatrix * Q * Matrix.diagonal a).trace := calc
    (G.toMatrix * (Q * Matrix.diagonal a * Qᵀ)).trace
      = (Qᵀ * (G.toMatrix * (Q * Matrix.diagonal a))).trace := by
          rw [← Matrix.mul_assoc G.toMatrix (Q * Matrix.diagonal a) Qᵀ, Matrix.trace_mul_comm _ Qᵀ]
    _ = (Qᵀ * G.toMatrix * Q * Matrix.diagonal a).trace := by
          rw [← Matrix.mul_assoc Qᵀ G.toMatrix _, ← Matrix.mul_assoc (Qᵀ * G.toMatrix) Q _]
  exact htr ▸ sortedEigAsc_dotProduct_le_trace_orthogonal_mul G ha hQ

/-- Direct `ofIsSymm (Q * Matrix.diagonal a * Qᵀ)` Frobenius inner-product form of the symmetric
Fan–von Neumann trace inequality. -/
theorem sortedEigAsc_dotProduct_le_inner_ofIsSymm_diagonal {a : Fin n → ℝ} (ha : Antitone a)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hsymm : (Q * Matrix.diagonal a * Qᵀ).IsSymm) :
    sortedEigAsc G ⬝ᵥ a ≤ inner ℝ G (ofIsSymm (Q * Matrix.diagonal a * Qᵀ) hsymm) := by
  rw [show ofIsSymm (Q * Matrix.diagonal a * Qᵀ) hsymm =
    conjByOrthoCols Q (ofIsSymm (Matrix.diagonal a) (Matrix.isSymm_diagonal a)) from
    toMatrix_injective (by simp)]
  exact sortedEigAsc_dotProduct_le_inner_conjByOrthoCols_diagonal G ha hQ

/-- Equality in the symmetric Fan–von Neumann trace inequality whenever
`Qᵀ * G.toMatrix * Q = Matrix.diagonal (sortedEigAsc G)`. -/
theorem trace_orthogonal_mul_eq_sortedEigAsc_dotProduct (a : Fin n → ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ}
    (hdiag : Qᵀ * G.toMatrix * Q = Matrix.diagonal (sortedEigAsc G)) :
    (Qᵀ * G.toMatrix * Q * Matrix.diagonal a).trace = sortedEigAsc G ⬝ᵥ a := by
  rw [hdiag, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, dotProduct]

/-- Attainment of the symmetric Fan–von Neumann lower bound at `Q = eigVecAsc G`. -/
@[simp] theorem trace_eigVecAsc_mul_eq_sortedEigAsc_dotProduct (a : Fin n → ℝ) :
    ((eigVecAsc G)ᵀ * G.toMatrix * eigVecAsc G * Matrix.diagonal a).trace =
      sortedEigAsc G ⬝ᵥ a :=
  trace_orthogonal_mul_eq_sortedEigAsc_dotProduct G a (transpose_eigVecAsc_mul_toMatrix_mul G)

/-- Minimum-eigenvalue lower bound over the unit simplex and orthogonal group. -/
theorem sortedEigAsc_zero_le_trace_orthogonal_mul_simplex (hn : 0 < n) {l : Fin n → ℝ}
    (hl_nn : ∀ i, 0 ≤ l i) (hl_sum : ∑ i : Fin n, l i = 1) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    sortedEigAsc G ⟨0, hn⟩ ≤ (Qᵀ * G.toMatrix * Q * Matrix.diagonal l).trace := by
  obtain ⟨hD_nn, _, hD_col⟩ :=
    mem_doublyStochastic_iff_sum.mp (doublyStochastic_eigVecAsc_mul G hQ)
  simp only [Matrix.of_apply] at hD_nn hD_col
  rw [trace_orthogonal_conj_mul_diagonal, Finset.sum_comm]
  calc sortedEigAsc G ⟨0, hn⟩
    _ = ∑ i : Fin n, sortedEigAsc G ⟨0, hn⟩ * l i := by rw [← Finset.mul_sum, hl_sum, mul_one]
    _ = ∑ i : Fin n, ∑ k : Fin n,
        sortedEigAsc G ⟨0, hn⟩ * (((eigVecAsc G)ᵀ * Q) k i) ^ 2 * l i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum, hD_col i, mul_one]
    _ ≤ ∑ i : Fin n, ∑ k : Fin n, sortedEigAsc G k * (((eigVecAsc G)ᵀ * Q) k i) ^ 2 * l i :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (sortedEigAsc_monotone G (Nat.zero_le k.1)) (hD_nn k i))
          (hl_nn i)
end SymmetricFanTrace

/-! ### 4. Principal spectral faces and Ding–Fei–Xu–Yang quadratic growth -/

section SpectralFaces
variable {n r : ℕ}

/-- Predicate stating that `V : Matrix (Fin n) (Fin r) ℝ` is an orthonormal frame of bottom `r`
eigenvectors of `G : Matrix.SymmFrobenius (Fin n)`. -/
def IsBottomEigFrame (G : SymmFrobenius (Fin n)) (V : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  r ≤ n ∧ Vᵀ * V = 1 ∧
    ∀ j : Fin r, G.toMatrix *ᵥ (fun i ↦ V i j) = sortedEigNat G (n - 1 - j.1) • (fun i ↦ V i j)

/-- Definitional formula for `PaperLib.Matrix.SymmFrobenius.IsBottomEigFrame`. -/
lemma isBottomEigFrame_def (G : SymmFrobenius (Fin n)) (V : Matrix (Fin n) (Fin r) ℝ) :
    IsBottomEigFrame G V = (r ≤ n ∧ Vᵀ * V = 1 ∧ ∀ j : Fin r,
      G.toMatrix *ᵥ (fun i ↦ V i j) = sortedEigNat G (n - 1 - j.1) • (fun i ↦ V i j)) := (rfl)

@[grind =] lemma isBottomEigFrame_iff {G : SymmFrobenius (Fin n)}
    {V : Matrix (Fin n) (Fin r) ℝ} : IsBottomEigFrame G V ↔ r ≤ n ∧ Vᵀ * V = 1 ∧
      ∀ j : Fin r, G.toMatrix *ᵥ (fun i ↦ V i j) = sortedEigNat G (n - 1 - j.1) • (fun i ↦ V i j) :=
  .rfl

/-- Canonical `n × r` matrix extracting the first `r` ascending eigenvectors of `eigVecAsc G`. -/
noncomputable def bottomEigVectors (G : SymmFrobenius (Fin n)) (r : ℕ) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun i j ↦ if hj : j.1 < n then eigVecAsc G i ⟨j.1, hj⟩ else 0

/-- Definitional formula for `PaperLib.Matrix.SymmFrobenius.bottomEigVectors`. -/
lemma bottomEigVectors_def (G : SymmFrobenius (Fin n)) (r : ℕ) :
    bottomEigVectors G r =
      Matrix.of fun i j ↦ if hj : j.1 < n then eigVecAsc G i ⟨j.1, hj⟩ else 0 := (rfl)

@[simp, grind =] lemma bottomEigVectors_apply (G : SymmFrobenius (Fin n)) (r : ℕ)
    (i : Fin n) (j : Fin r) :
    bottomEigVectors G r i j = if hj : j.1 < n then eigVecAsc G i ⟨j.1, hj⟩ else 0 := (rfl)

/-- When `r ≤ n`, `bottomEigVectors G r` is a valid `IsBottomEigFrame` for `G`. -/
theorem isBottomEigFrame_bottomEigVectors (G : SymmFrobenius (Fin n)) (hr : r ≤ n) :
    IsBottomEigFrame G (bottomEigVectors G r) := by
  refine ⟨hr, ?_, fun j ↦ ?_⟩
  · ext j k; have hj : j.1 < n := lt_of_lt_of_le j.2 hr; have hk : k.1 < n := lt_of_lt_of_le k.2 hr
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, bottomEigVectors_apply, hj, hk,
      ↓reduceDIte, Matrix.one_apply, Fin.ext_iff] using
      congrFun (congrFun (transpose_eigVecAsc_mul_self G) ⟨j.1, hj⟩) ⟨k.1, hk⟩
  · have hj : j.1 < n := lt_of_lt_of_le j.2 hr
    simp only [bottomEigVectors_apply, hj, ↓reduceDIte, ← sortedEigAsc_eq_sortedEigNat G ⟨j.1, hj⟩]
    exact toMatrix_mulVec_col_eigVecAsc G ⟨j.1, hj⟩

/-- Spectral face $\{V S V^\top : S \in \mathcal{S}_r\} \subseteq \mathbb{S}^n$ generated by `V`. -/
def spectralFaceOfFrame (V : Matrix (Fin n) (Fin r) ℝ) : Set (SymmFrobenius (Fin n)) :=
  {W | ∃ S ∈ unitSpectrahedron (Fin r), W = conjByOrthoCols V S}

/-- Definitional carrier formula for `PaperLib.Matrix.SymmFrobenius.spectralFaceOfFrame`. -/
lemma spectralFaceOfFrame_def (V : Matrix (Fin n) (Fin r) ℝ) :
    spectralFaceOfFrame V = {W | ∃ S ∈ unitSpectrahedron (Fin r), W = conjByOrthoCols V S} := (rfl)

@[grind =] lemma mem_spectralFaceOfFrame_iff {V : Matrix (Fin n) (Fin r) ℝ}
    {W : SymmFrobenius (Fin n)} :
    W ∈ spectralFaceOfFrame V ↔ ∃ S ∈ unitSpectrahedron (Fin r), W = conjByOrthoCols V S := .rfl

/-- Canonical principal `r`-spectral face $\mathcal{C}_r(G)$ of
`G : Matrix.SymmFrobenius (Fin n)`. -/
noncomputable def spectralFaceSet (G : SymmFrobenius (Fin n)) (r : ℕ) :
    Set (SymmFrobenius (Fin n)) :=
  spectralFaceOfFrame (bottomEigVectors G r)

/-- Definitional formula for `PaperLib.Matrix.SymmFrobenius.spectralFaceSet`. -/
lemma spectralFaceSet_def (G : SymmFrobenius (Fin n)) (r : ℕ) :
    spectralFaceSet G r = spectralFaceOfFrame (bottomEigVectors G r) := (rfl)

lemma mem_spectralFaceSet_iff {G W : SymmFrobenius (Fin n)} :
    W ∈ spectralFaceSet G r ↔
      ∃ S ∈ unitSpectrahedron (Fin r), W = conjByOrthoCols (bottomEigVectors G r) S := .rfl

/-- Whenever `Vᵀ * V = 1`, `spectralFaceOfFrame V` is contained in `unitSpectrahedron (Fin n)`. -/
theorem spectralFaceOfFrame_subset_unitSpectrahedron {V : Matrix (Fin n) (Fin r) ℝ}
    (hV : Vᵀ * V = 1) : spectralFaceOfFrame V ⊆ unitSpectrahedron (Fin n) := by
  rintro _ ⟨S, hS, rfl⟩; exact conjByOrthoCols_mem_unitSpectrahedron hV hS

/-- Whenever `r ≤ n`, `spectralFaceSet G r` is contained in `unitSpectrahedron (Fin n)`. -/
theorem spectralFaceSet_subset_unitSpectrahedron (G : SymmFrobenius (Fin n)) (hr : r ≤ n) :
    spectralFaceSet G r ⊆ unitSpectrahedron (Fin n) :=
  spectralFaceOfFrame_subset_unitSpectrahedron (isBottomEigFrame_bottomEigVectors G hr).2.1

private def conjByOrthoColsLM (V : Matrix (Fin n) (Fin r) ℝ) :
    SymmFrobenius (Fin r) →ₗ[ℝ] SymmFrobenius (Fin n) :=
  ⟨⟨conjByOrthoCols V, conjByOrthoCols_add V⟩, conjByOrthoCols_smul V⟩

private lemma spectralFaceOfFrame_eq_image (V : Matrix (Fin n) (Fin r) ℝ) :
    spectralFaceOfFrame V = conjByOrthoColsLM V '' unitSpectrahedron (Fin r) := by
  ext; simp [mem_spectralFaceOfFrame_iff, conjByOrthoColsLM, eq_comm]

/-- `spectralFaceOfFrame V` is convex for every `V : Matrix (Fin n) (Fin r) ℝ`. -/
theorem convex_spectralFaceOfFrame (V : Matrix (Fin n) (Fin r) ℝ) :
    Convex ℝ (spectralFaceOfFrame V) :=
  spectralFaceOfFrame_eq_image V ▸ convex_unitSpectrahedron.linear_image (conjByOrthoColsLM V)

/-- `spectralFaceOfFrame V` is compact for every `V : Matrix (Fin n) (Fin r) ℝ`. -/
theorem isCompact_spectralFaceOfFrame (V : Matrix (Fin n) (Fin r) ℝ) :
    IsCompact (spectralFaceOfFrame V) :=
  spectralFaceOfFrame_eq_image V ▸
    isCompact_unitSpectrahedron.image (LinearMap.continuous_of_finiteDimensional _)

/-- For `1 ≤ r`, `spectralFaceOfFrame V` is nonempty. -/
theorem spectralFaceOfFrame_nonempty (V : Matrix (Fin n) (Fin r) ℝ) (hr : 1 ≤ r) :
    (spectralFaceOfFrame V).Nonempty := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨S, hS⟩ := unitSpectrahedron_nonempty (Fin r); exact ⟨conjByOrthoCols V S, S, hS, rfl⟩

/-- **Frame invariance of principal spectral faces under a positive eigenvalue gap**: when
`r < n` and `sortedEigNat G (n - r) < sortedEigNat G (n - 1 - r)`, every bottom eigenvector frame
`V` satisfying `IsBottomEigFrame G V` satisfies `spectralFaceOfFrame V = spectralFaceSet G r`. -/
theorem spectralFaceOfFrame_eq_spectralFaceSet {G : SymmFrobenius (Fin n)}
    {V : Matrix (Fin n) (Fin r) ℝ} (hrn : r < n)
    (hgap : sortedEigNat G (n - r) < sortedEigNat G (n - 1 - r)) (hV : IsBottomEigFrame G V) :
    spectralFaceOfFrame V = spectralFaceSet G r := by
  let P := eigVecAsc G
  let V₀ := bottomEigVectors G r
  let Vperp : Matrix (Fin n) (Fin (n - r)) ℝ := Matrix.of fun i l ↦ P i ⟨r + l.1, by omega⟩
  have hpart : V₀ * V₀ᵀ + Vperp * Vperpᵀ = 1 := by
    ext i m
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← congrFun (congrFun (eigVecAsc_mul_transpose_self G) i) m, Matrix.mul_apply]
    let e : Fin r ⊕ Fin (n - r) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (by omega : r + (n - r) = n))
    rw [← e.sum_comp (fun k ↦ P i k * (Pᵀ) k m), Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) (Finset.sum_congr rfl fun l _ ↦ ?_)
    · have hj : j.1 < n := lt_trans j.2 hrn
      have hej : e (Sum.inl j) = ⟨j.1, hj⟩ := by ext; simp [e]
      simp [V₀, P, hj, hej]
    · have hel : e (Sum.inr l) = ⟨r + l.1, by omega⟩ := by ext; simp [e]
      simp [Vperp, P, hel]
  have horth : Vperpᵀ * V = 0 := by
    ext l j; rw [Matrix.zero_apply, Matrix.mul_apply]
    let u : Fin n → ℝ := fun i ↦ P i ⟨r + l.1, by omega⟩
    let v : Fin n → ℝ := fun i ↦ V i j
    have hsym : (G.toMatrix *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (G.toMatrix *ᵥ v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, G.transpose_toMatrix]
    rw [toMatrix_mulVec_col_eigVecAsc G ⟨r + l.1, by omega⟩, hV.2.2 j, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul] at hsym
    have hmu_ge : sortedEigNat G (n - 1 - r) ≤ sortedEigAsc G ⟨r + l.1, by omega⟩ :=
      (sortedEigAsc_eq_sortedEigNat G ⟨r, hrn⟩) ▸ sortedEigAsc_monotone G (Nat.le_add_right r l.1)
    have hlam_le : sortedEigNat G (n - 1 - j.1) ≤ sortedEigNat G (n - r) :=
      sortedEigNat_antitone_lt G (by omega) (by omega)
    have hne : sortedEigAsc G ⟨r + l.1, by omega⟩ - sortedEigNat G (n - 1 - j.1) ≠ 0 := by linarith
    have hmul : (sortedEigAsc G ⟨r + l.1, by omega⟩ - sortedEigNat G (n - 1 - j.1)) *
        (u ⬝ᵥ v) = 0 := by linear_combination hsym
    simpa only [dotProduct, Matrix.transpose_apply, Vperp, Matrix.of_apply, u, v] using
      (mul_eq_zero.mp hmul).resolve_left hne
  let Q : Matrix (Fin r) (Fin r) ℝ := V₀ᵀ * V
  have hVQ : V = V₀ * Q := by
    calc V = (V₀ * V₀ᵀ + Vperp * Vperpᵀ) * V := by rw [hpart, Matrix.one_mul]
      _ = V₀ * Q := by
          rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, horth, Matrix.mul_zero, add_zero]
  have hQtQ : Qᵀ * Q = 1 := by
    calc Qᵀ * Q = Vᵀ * (V₀ * Q) := by simp [Q, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [← hVQ, hV.2.1]
  have hQQt : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQtQ
  have hV₀Q : V₀ = V * Qᵀ := by rw [hVQ, Matrix.mul_assoc, hQQt, Matrix.mul_one]
  ext W; rw [spectralFaceSet_def, mem_spectralFaceOfFrame_iff, mem_spectralFaceOfFrame_iff]
  refine ⟨fun ⟨S, hS, hW⟩ ↦ ⟨conjByOrthoCols Q S, conjByOrthoCols_mem_unitSpectrahedron hQtQ hS,
    by rw [hW, conjByOrthoCols_conjByOrthoCols, ← hVQ]⟩, fun ⟨S, hS, hW⟩ ↦ ?_⟩
  exact ⟨conjByOrthoCols Qᵀ S, conjByOrthoCols_mem_unitSpectrahedron (by simpa using hQQt) hS,
    by rw [hW, conjByOrthoCols_conjByOrthoCols, ← hV₀Q]⟩

private def stdFrame (n r : ℕ) : Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun a b ↦ if a.1 = b.1 then 1 else 0

private lemma toMatrix_conjByOrthoCols_stdFrame (S : SymmFrobenius (Fin r)) (i k : Fin n) :
    (conjByOrthoCols (stdFrame n r) S).toMatrix i k =
      if hi : i.1 < r then if hk : k.1 < r then S.toMatrix ⟨i.1, hi⟩ ⟨k.1, hk⟩ else 0 else 0 := by
  rw [toMatrix_conjByOrthoCols]; simp only [Matrix.mul_apply, Matrix.transpose_apply, stdFrame,
    Matrix.of_apply]
  by_cases hi : i.1 < r
  · by_cases hk : k.1 < r
    · simp only [hi, hk, ↓reduceDIte]; rw [Finset.sum_eq_single ⟨k.1, hk⟩]
      · simp only [↓reduceIte, mul_one]; rw [Finset.sum_eq_single ⟨i.1, hi⟩]
        · simp
        · intro j _ hj; simp [show i.1 ≠ j.1 from fun h ↦ hj (Fin.ext h.symm)]
        · intro hj; exact False.elim (hj (Finset.mem_univ _))
      · intro l _ hl; simp [show k.1 ≠ l.1 from fun h ↦ hl (Fin.ext h.symm)]
      · intro hl; exact False.elim (hl (Finset.mem_univ _))
    · simp only [hi, hk, ↓reduceDIte]
      exact Finset.sum_eq_zero fun l _ ↦ by simp [show k.1 ≠ l.1 from fun h ↦ hk (h ▸ l.2)]
  · simp only [hi, ↓reduceDIte]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    have h0 : ∑ j : Fin r, (if i.1 = j.1 then (1 : ℝ) else 0) * S.toMatrix j l = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [show i.1 ≠ j.1 from fun h ↦ hi (h ▸ j.2)]
    rw [h0, zero_mul]

private lemma sub_toMatrix_apply {ι : Type*} (X Y : SymmFrobenius ι) (i j : ι) :
    (X - Y).toMatrix i j = X.toMatrix i j - Y.toMatrix i j := rfl

open scoped MatrixOrder Matrix.Norms.Frobenius in
private lemma posSemidef_sum_proj_mul_sq_le {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {q p : Fin n → ℝ} (hq : ∀ i, q i ^ 2 = q i) (hp : ∀ i, p i ^ 2 = p i) :
    ∑ i : Fin n, ∑ k : Fin n, q i * p k * M i k ^ 2 ≤
      (∑ i : Fin n, q i * M i i) * ∑ k : Fin n, p k * M k k := by
  classical
  let R := CFC.sqrt M
  have hR : Rᴴ = R := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian
  have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have hqq : Matrix.diagonal q * Matrix.diagonal q = Matrix.diagonal q := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact (sq (q i)).symm.trans (hq i)
  have hpp : Matrix.diagonal p * Matrix.diagonal p = Matrix.diagonal p := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i; exact (sq (p i)).symm.trans (hp i)
  have hnorm₁ : ‖Matrix.diagonal q * R‖ ^ 2 = ∑ i : Fin n, q i * M i i := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_mul, hR, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.diagonal q) (Matrix.diagonal q) R, hqq,
      ← Matrix.mul_assoc R (Matrix.diagonal q) R, Matrix.trace_mul_cycle, hRR,
      Matrix.trace_mul_comm]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  have hnorm₂ : ‖R * Matrix.diagonal p‖ ^ 2 = ∑ k : Fin n, p k * M k k := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_mul, hR, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc R R _, hRR,
      ← Matrix.mul_assoc (Matrix.diagonal p) M (Matrix.diagonal p), Matrix.trace_mul_cycle, hpp]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  have hId : ∑ i : Fin n, ∑ k : Fin n, q i * p k * M i k ^ 2 =
      ‖(Matrix.diagonal q * R) * (R * Matrix.diagonal p)‖ ^ 2 := by
    have hprod : (Matrix.diagonal q * R) * (R * Matrix.diagonal p) =
        Matrix.diagonal q * M * Matrix.diagonal p := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc R R _, hRR, ← Matrix.mul_assoc]
    rw [hprod, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    calc q i * p k * M i k ^ 2 = q i ^ 2 * p k ^ 2 * M i k ^ 2 := by rw [hq i, hp k]
      _ = q i * M i k * p k * (q i * M i k * p k) := by ring
  rw [hId]
  calc ‖(Matrix.diagonal q * R) * (R * Matrix.diagonal p)‖ ^ 2
    _ ≤ (‖Matrix.diagonal q * R‖ * ‖R * Matrix.diagonal p‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) 2
    _ = (∑ i : Fin n, q i * M i i) * ∑ k : Fin n, p k * M k k := by rw [mul_pow, hnorm₁, hnorm₂]

private lemma exists_diag_block_quad_growth (h1r : 1 ≤ r) (hrn : r < n)
    {A : SymmFrobenius (Fin n)} (hA : A ∈ unitSpectrahedron (Fin n)) :
    let τ : ℝ := ∑ i : Fin n, if r ≤ i.1 then A.toMatrix i i else 0
    ∃ S ∈ unitSpectrahedron (Fin r),
      let B := conjByOrthoCols (stdFrame n r) S
      ‖A - B‖ ^ 2 ≤ 2 * τ ∧ ∀ d : Fin n → ℝ, Monotone d →
        τ * (d ⟨r, hrn⟩ - d ⟨0, lt_of_lt_of_le (by omega) hrn.le⟩) ≤
          ∑ i : Fin n, (A.toMatrix i i - B.toMatrix i i) * d i := by
  intro τ
  have hn0 : 0 < n := lt_of_lt_of_le (by omega) hrn.le
  have hr0 : 0 < r := by omega
  have hdiag_nn : ∀ i : Fin n, 0 ≤ A.toMatrix i i := fun _ ↦ hA.2.diag_nonneg
  have hτ_nn : 0 ≤ τ := Finset.sum_nonneg fun i _ ↦ by
    by_cases hri : r ≤ i.1 <;> simp [hri, hdiag_nn i]
  let emb : Fin r ↪ Fin n := Fin.castLEEmb hrn.le
  let A₁₁ : Matrix (Fin r) (Fin r) ℝ := A.toMatrix.submatrix emb emb
  let S : SymmFrobenius (Fin r) :=
    ofIsSymm A₁₁ (A.isSymm_toMatrix.submatrix emb) + τ • symmSingle ⟨0, hr0⟩ ⟨0, hr0⟩
  have hS : S ∈ unitSpectrahedron (Fin r) := by
    refine ⟨?_, ?_⟩
    · rw [map_add, map_smul, toMatrix_ofIsSymm, toMatrix_symmSingle_self, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_single_eq_same, smul_eq_mul, mul_one]
      have himg : Finset.map emb Finset.univ = Finset.univ.filter (fun i : Fin n ↦ i.1 < r) := by
        ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, emb, Fin.castLEEmb_apply,
          Fin.ext_iff, Fin.val_castLE, Finset.mem_filter]
        exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.2, fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩⟩
      have htrA₁₁ : A₁₁.trace = ∑ i : Fin n, if i.1 < r then A.toMatrix i i else 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, A₁₁, Matrix.submatrix_apply]
        rw [← Finset.sum_map Finset.univ emb (fun i ↦ A.toMatrix i i), himg, Finset.sum_filter]
      rw [htrA₁₁]
      have hsplit :
          (∑ i : Fin n, if i.1 < r then A.toMatrix i i else 0) + τ = A.toMatrix.trace := by
        simp only [τ, ← Finset.sum_add_distrib, Matrix.trace, Matrix.diag_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by
          by_cases hi : i.1 < r <;> simp [hi, not_le.mpr, le_of_not_gt]
      exact hsplit.trans hA.1
    · rw [map_add, map_smul, toMatrix_ofIsSymm]
      exact (hA.2.submatrix emb).add ((posSemidef_toMatrix_symmSingle_self _).smul hτ_nn)
  let B : SymmFrobenius (Fin n) := conjByOrthoCols (stdFrame n r) S
  have hB_entry : ∀ i k : Fin n, B.toMatrix i k = if i.1 < r ∧ k.1 < r then
      A.toMatrix i k + if i = ⟨0, hn0⟩ ∧ k = ⟨0, hn0⟩ then τ else 0 else 0 := fun i k ↦ by
    rw [toMatrix_conjByOrthoCols_stdFrame]
    by_cases hi : i.1 < r <;> by_cases hk : k.1 < r
    · simp only [hi, hk, ↓reduceDIte, and_self, ↓reduceIte, S, map_add, map_smul, toMatrix_ofIsSymm,
        A₁₁, Matrix.add_apply, Matrix.smul_apply, Matrix.submatrix_apply, emb, Fin.castLEEmb_apply,
        Fin.castLE, Fin.eta, toMatrix_symmSingle_self, Matrix.single_apply, Fin.ext_iff,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      congr 2; exact propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
    · simp [hi, hk]
    · simp [hi, hk]
    · simp [hi, hk]
  refine ⟨S, hS, ?_, fun d hd ↦ ?_⟩
  · rw [norm_sq_eq_sum_sq]
    let p₁ : Fin n → ℝ := fun i ↦ if i.1 < r then 1 else 0
    let p₂ : Fin n → ℝ := fun i ↦ if r ≤ i.1 then 1 else 0
    have hp₁_sq : ∀ i, p₁ i ^ 2 = p₁ i := fun i ↦ by simp only [p₁]; split_ifs <;> norm_num
    have hp₂_sq : ∀ i, p₂ i ^ 2 = p₂ i := fun i ↦ by simp only [p₂]; split_ifs <;> norm_num
    have hsum_p₂ : ∑ i : Fin n, p₂ i * A.toMatrix i i = τ := by
      simp only [p₂, τ]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    have hsum_p₁ : ∑ i : Fin n, p₁ i * A.toMatrix i i = 1 - τ := by
      have htot : (∑ i : Fin n, p₁ i * A.toMatrix i i) + ∑ i : Fin n, p₂ i * A.toMatrix i i =
          A.toMatrix.trace := by
        rw [← Finset.sum_add_distrib, Matrix.trace]; exact Finset.sum_congr rfl fun i _ ↦ by
          by_cases hi : i.1 < r <;> simp [p₁, p₂, Matrix.diag_apply, hi, not_le.mpr, le_of_not_gt]
      linarith [hA.1, hsum_p₂]
    have hterm : ∀ i k : Fin n, (A - B).toMatrix i k ^ 2 =
        (if i = ⟨0, hn0⟩ ∧ k = ⟨0, hn0⟩ then τ ^ 2 else 0) + p₁ i * p₂ k * A.toMatrix i k ^ 2 +
          p₂ i * p₁ k * A.toMatrix i k ^ 2 + p₂ i * p₂ k * A.toMatrix i k ^ 2 := fun i k ↦ by
      rw [sub_toMatrix_apply, hB_entry i k]; set a := A.toMatrix i k
      by_cases hik : i.1 < r ∧ k.1 < r
      · simp only [hik, ↓reduceIte, p₁, p₂, not_le.mpr hik.1, not_le.mpr hik.2]
        by_cases h00 : i = ⟨0, hn0⟩ ∧ k = ⟨0, hn0⟩ <;> simp [h00]
      · have h00 : ¬ (i = ⟨0, hn0⟩ ∧ k = ⟨0, hn0⟩) := fun ⟨h1, h2⟩ ↦ hik ⟨h1 ▸ hr0, h2 ▸ hr0⟩
        simp only [hik, ↓reduceIte, h00, p₁, p₂]
        by_cases hi : i.1 < r <;> by_cases hk : k.1 < r
        · exact False.elim (hik ⟨hi, hk⟩)
        · simp only [hi, hk, ↓reduceIte, not_le.mpr hi, le_of_not_gt hk]; ring
        · simp only [hi, hk, ↓reduceIte, le_of_not_gt hi, not_le.mpr hk]; ring
        · simp only [hi, hk, ↓reduceIte, le_of_not_gt hi, le_of_not_gt hk]; ring
    have hsum_all : (∑ i : Fin n, ∑ k : Fin n, (A - B).toMatrix i k ^ 2) =
        (∑ i : Fin n, ∑ k : Fin n, if i = ⟨0, hn0⟩ ∧ k = ⟨0, hn0⟩ then τ ^ 2 else 0) +
          (∑ i : Fin n, ∑ k : Fin n, p₁ i * p₂ k * A.toMatrix i k ^ 2) +
          (∑ i : Fin n, ∑ k : Fin n, p₂ i * p₁ k * A.toMatrix i k ^ 2) +
          ∑ i : Fin n, ∑ k : Fin n, p₂ i * p₂ k * A.toMatrix i k ^ 2 :=
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ hterm i k).trans
        (by simp only [Finset.sum_add_distrib])
    have h00_sum : (∑ i : Fin n, ∑ k : Fin n,
        if i = ⟨0, hn0⟩ ∧ k = ⟨0, hn0⟩ then τ ^ 2 else 0) = τ ^ 2 := by
      simp [ite_and]
    have hsym_sum : (∑ i : Fin n, ∑ k : Fin n, p₂ i * p₁ k * A.toMatrix i k ^ 2) =
        ∑ i : Fin n, ∑ k : Fin n, p₁ i * p₂ k * A.toMatrix i k ^ 2 :=
      Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        rw [A.toMatrix_apply_comm i k]; ring)
    have hb₁ := posSemidef_sum_proj_mul_sq_le hA.2 hp₁_sq hp₂_sq
    have hb₂ := posSemidef_sum_proj_mul_sq_le hA.2 hp₂_sq hp₂_sq
    rw [hsum_p₁, hsum_p₂] at hb₁; rw [hsum_p₂] at hb₂; rw [hsum_all, h00_sum, hsym_sum]; nlinarith
  · have hsplit : ∀ i : Fin n, (A.toMatrix i i - B.toMatrix i i) * d i =
        (if i = ⟨0, hn0⟩ then (-τ) * d ⟨0, hn0⟩ else 0) +
          if r ≤ i.1 then A.toMatrix i i * d i else 0 := fun i ↦ by
      rw [hB_entry i i]; set a := A.toMatrix i i
      by_cases hi : i.1 < r
      · simp only [hi, and_self, ↓reduceIte, not_le.mpr hi]
        by_cases hi0 : i = ⟨0, hn0⟩ <;> simp [hi0]
      · simp only [hi, and_self, ↓reduceIte, le_of_not_gt hi,
          show i ≠ ⟨0, hn0⟩ from fun h ↦ hi (h ▸ hr0)]; ring
    have hsum_d : (∑ i : Fin n, (A.toMatrix i i - B.toMatrix i i) * d i) =
        (-τ) * d ⟨0, hn0⟩ + ∑ i : Fin n, if r ≤ i.1 then A.toMatrix i i * d i else 0 :=
      (Finset.sum_congr rfl fun i _ ↦ hsplit i).trans (by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte])
    have hlow : τ * d ⟨r, hrn⟩ ≤ ∑ i : Fin n, if r ≤ i.1 then A.toMatrix i i * d i else 0 := by
      simp only [τ, Finset.sum_mul]; refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hri : r ≤ i.1
      · simp only [hri, ↓reduceIte]; exact mul_le_mul_of_nonneg_left (hd hri) (hdiag_nn i)
      · simp [hri]
    rw [hsum_d]; nlinarith

/-- **Ding–Fei–Xu–Yang spectral-face quadratic growth** on `spectralFaceSet Y r`: when `1 ≤ r`,
`r < n`, `0 < δ`, and `δ ≤ sortedEigNat Y (n - 1 - r) - sortedEigNat Y (n - r)`, every
`X ∈ unitSpectrahedron (Fin n)` admits `W ∈ spectralFaceSet Y r` satisfying
`(δ / 2) * ‖X - W‖ ^ 2 ≤ inner ℝ (X - W) Y`. -/
theorem exists_mem_spectralFaceSet_quad_growth (h1r : 1 ≤ r) (hrn : r < n)
    (Y : SymmFrobenius (Fin n)) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ sortedEigNat Y (n - 1 - r) - sortedEigNat Y (n - r))
    {X : SymmFrobenius (Fin n)} (hX : X ∈ unitSpectrahedron (Fin n)) :
    ∃ W ∈ spectralFaceSet Y r, (δ / 2) * ‖X - W‖ ^ 2 ≤ inner ℝ (X - W) Y := by
  let P := eigVecAsc Y
  have hPt_orth : (Pᵀ)ᵀ * Pᵀ = 1 := by
    simpa only [Matrix.transpose_transpose] using eigVecAsc_mul_transpose_self Y
  let A : SymmFrobenius (Fin n) := conjByOrthoCols Pᵀ X
  have hA : A ∈ unitSpectrahedron (Fin n) := conjByOrthoCols_mem_unitSpectrahedron hPt_orth hX
  have hXP : X = conjByOrthoCols P A := by
    rw [conjByOrthoCols_conjByOrthoCols, eigVecAsc_mul_transpose_self Y]
    exact toMatrix_injective (by simp)
  obtain ⟨S, hS, hnormB, hinnerB⟩ := exists_diag_block_quad_growth h1r hrn hA
  have hPE : bottomEigVectors Y r = P * stdFrame n r := by
    ext i j; have hj : j.1 < n := lt_trans j.2 hrn
    simp only [bottomEigVectors_apply, hj, ↓reduceDIte, P, stdFrame, Matrix.mul_apply,
      Matrix.of_apply]
    rw [Finset.sum_eq_single ⟨j.1, hj⟩]
    · simp
    · intro k _ hk; simp [show k.1 ≠ j.1 from fun h ↦ hk (Fin.ext h)]
    · intro hj'; exact False.elim (hj' (Finset.mem_univ _))
  let B := conjByOrthoCols (stdFrame n r) S
  let W := conjByOrthoCols (bottomEigVectors Y r) S
  have hWP : W = conjByOrthoCols P B := by
    dsimp only [W, B]; rw [conjByOrthoCols_conjByOrthoCols, hPE]
  refine ⟨W, ⟨S, hS, rfl⟩, ?_⟩
  have hiso : ‖X - W‖ ^ 2 = ‖A - B‖ ^ 2 := by
    rw [hXP, hWP, ← conjByOrthoCols_sub, norm_conjByOrthoCols (transpose_eigVecAsc_mul_self Y)]
  have htr_id : inner ℝ (X - W) Y =
      ∑ i : Fin n, (A.toMatrix i i - B.toMatrix i i) * sortedEigAsc Y i := by
    rw [hXP, hWP, ← conjByOrthoCols_sub, inner_eq_trace_mul, toMatrix_conjByOrthoCols]
    calc (P * (A - B).toMatrix * Pᵀ * Y.toMatrix).trace
      _ = (Y.toMatrix * P * (A - B).toMatrix * Pᵀ).trace := by
          rw [Matrix.trace_mul_comm _ Y.toMatrix]; simp only [Matrix.mul_assoc]
      _ = (Pᵀ * (Y.toMatrix * P) * (A - B).toMatrix).trace := Matrix.trace_mul_cycle _ _ _
      _ = (Matrix.diagonal (sortedEigAsc Y) * (A - B).toMatrix).trace := by
          rw [← Matrix.mul_assoc Pᵀ, transpose_eigVecAsc_mul_toMatrix_mul Y]
      _ = ∑ i : Fin n, (A.toMatrix i i - B.toMatrix i i) * sortedEigAsc Y i := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, sub_toMatrix_apply]
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  let τ : ℝ := ∑ i : Fin n, if r ≤ i.1 then A.toMatrix i i else 0
  have _hτ_nn : 0 ≤ τ := Finset.sum_nonneg fun i _ ↦ by
    by_cases hri : r ≤ i.1 <;> simp [hri, hA.2.diag_nonneg]
  have hn0 : 0 < n := lt_of_lt_of_le (by omega) hrn.le
  have h0_le : sortedEigAsc Y ⟨0, hn0⟩ ≤ sortedEigNat Y (n - r) := by
    rw [sortedEigAsc_eq_sortedEigNat Y ⟨0, hn0⟩]
    exact sortedEigNat_antitone_lt Y (show n - r ≤ n - 1 - 0 by omega)
      (show n - 1 - 0 < n by omega)
  have hr_eq := sortedEigAsc_eq_sortedEigNat Y ⟨r, hrn⟩
  have hlow := hinnerB (sortedEigAsc Y) (sortedEigAsc_monotone Y)
  have hmul : (δ / 2) * ‖X - W‖ ^ 2 ≤ δ * τ := by
    rw [hiso]; linarith [mul_le_mul_of_nonneg_left hnormB (by positivity : 0 ≤ δ / 2)]
  rw [htr_id]; nlinarith

/-- **Ding–Fei–Xu–Yang spectral-face quadratic growth** for any bottom eigenvector frame `V`. -/
theorem exists_mem_spectralFaceOfFrame_quad_growth (h1r : 1 ≤ r) (hrn : r < n)
    (Y : SymmFrobenius (Fin n)) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ sortedEigNat Y (n - 1 - r) - sortedEigNat Y (n - r))
    {V : Matrix (Fin n) (Fin r) ℝ} (hV : IsBottomEigFrame Y V)
    {X : SymmFrobenius (Fin n)} (hX : X ∈ unitSpectrahedron (Fin n)) :
    ∃ W ∈ spectralFaceOfFrame V, (δ / 2) * ‖X - W‖ ^ 2 ≤ inner ℝ (X - W) Y := by
  rw [spectralFaceOfFrame_eq_spectralFaceSet hrn (by linarith) hV]
  exact exists_mem_spectralFaceSet_quad_growth h1r hrn Y hδ0 hδ hX

/-- **Spectral-gap sharpness on `Fin 2`**: when `Y = I₂`, no `δ > 0` and no `2 × 1` orthonormal
frame `V` satisfy the quadratic growth bound at `X = uniformState (Fin 2)`. -/
theorem not_exists_mem_spectralFaceOfFrame_quad_growth_fin_two :
    let Y : SymmFrobenius (Fin 2) := ofIsSymm 1 Matrix.isSymm_one
    sortedEigNat Y 0 = sortedEigNat Y 1 ∧
      ∀ V : Matrix (Fin 2) (Fin 1) ℝ, Vᵀ * V = 1 → ∀ δ : ℝ, 0 < δ →
        ¬ ∀ X ∈ unitSpectrahedron (Fin 2),
          ∃ W ∈ spectralFaceOfFrame V, (δ / 2) * ‖X - W‖ ^ 2 ≤ inner ℝ (X - W) Y := by
  intro Y; refine ⟨?_, fun V hV δ hδ hall ↦ ?_⟩
  · have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) := by
      ext i j; simp [Matrix.diagonal_one]
    have hY : Y = ofIsSymm (Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ))) (Matrix.isSymm_diagonal _) :=
      toMatrix_injective (by rw [toMatrix_ofIsSymm, toMatrix_ofIsSymm, h1])
    simp [sortedEigNat_of_lt, hY ▸ sortedEig_diagonal_of_antitone antitone_const]
  · let X : SymmFrobenius (Fin 2) := uniformState (Fin 2)
    obtain ⟨W, ⟨S, hS, rfl⟩, hgrowth⟩ := hall X (uniformState_mem_unitSpectrahedron (Fin 2))
    have hW_mem := conjByOrthoCols_mem_unitSpectrahedron hV hS
    have hinner : inner ℝ (X - conjByOrthoCols V S) Y = 0 := by
      rw [inner_eq_trace_mul, map_sub, toMatrix_ofIsSymm, Matrix.mul_one, Matrix.trace_sub,
        (uniformState_mem_unitSpectrahedron (Fin 2)).1, hW_mem.1, sub_self]
    have hnormW : ‖conjByOrthoCols V S‖ ^ 2 = 1 := by
      rw [norm_conjByOrthoCols hV, norm_sq_eq_sum_sq, Fin.sum_univ_one, Fin.sum_univ_one]
      rw [show S.toMatrix 0 0 = 1 by simpa [Matrix.trace, Fin.sum_univ_one] using hS.1, one_pow]
    have hnormX : ‖X‖ ^ 2 = 1 / 2 := by
      rw [norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [X, toMatrix_uniformState]; norm_num
    have hne : X ≠ conjByOrthoCols V S := fun h ↦ by linarith [congrArg (fun Z ↦ ‖Z‖ ^ 2) h]
    have hpos : 0 < (δ / 2) * ‖X - conjByOrthoCols V S‖ ^ 2 :=
      mul_pos (half_pos hδ) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    linarith
end SpectralFaces

end SymmFrobenius

end PaperLib.Matrix

/-! ### 5. Hilbert-space smooth convex descent and Frank–Wolfe duality gap -/

namespace PaperLib.Optimization

section SmoothFrankWolfe
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Hilbert-space smooth quadratic upper bound** on a convex set `C`: if `f : E → ℝ` is
differentiable and `gradient f` is `L`-Lipschitz on `C`, then for all `x, y ∈ C`,
`f y ≤ f x + inner ℝ (gradient f x) (y - x) + (L / 2) * ‖y - x‖ ^ 2`. -/
theorem apply_le_add_inner_gradient_add_div_norm_sq {C : Set E} (hC : Convex ℝ C) {L : ℝ}
    {f : E → ℝ} (hf : Differentiable ℝ f)
    (hLip : ∀ x ∈ C, ∀ y ∈ C, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    f y ≤ f x + inner ℝ (gradient f x) (y - x) + (L / 2) * ‖y - x‖ ^ 2 := by
  rcases eq_or_ne x y with rfl | _hxy
  · simp
  · let g : ℝ → ℝ := f ∘ fun t : ℝ ↦ x + t • (y - x)
    let g' : ℝ → ℝ := fun t ↦ inner ℝ (gradient f (x + t • (y - x))) (y - x)
    let B : ℝ → ℝ := fun t ↦ f x + t * inner ℝ (gradient f x) (y - x) +
      (L / 2) * t ^ 2 * ‖y - x‖ ^ 2
    let B' : ℝ → ℝ := fun t ↦ inner ℝ (gradient f x) (y - x) + L * t * ‖y - x‖ ^ 2
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
      have hpath : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
        simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
      exact (hf (x + t • (y - x))).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hpath
    have hB_deriv : ∀ t : ℝ, HasDerivAt B (B' t) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ f x + s * inner ℝ (gradient f x) (y - x))
          (inner ℝ (gradient f x) (y - x)) t := by
        simpa using ((hasDerivAt_id t).mul_const (inner ℝ (gradient f x) (y - x))).const_add (f x)
      have h2 : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖y - x‖ ^ 2)
          ((L / 2) * ((2 : ℕ) * t ^ (2 - 1)) * ‖y - x‖ ^ 2) t :=
        (((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖y - x‖ ^ 2))
      rw [show (L / 2) * ((2 : ℕ) * t ^ (2 - 1)) * ‖y - x‖ ^ 2 = L * t * ‖y - x‖ ^ 2 by
        push_cast; ring] at h2
      exact h1.add h2
    have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, g' t ≤ B' t := fun t ht ↦ by
      have hzt : x + t • (y - x) ∈ C := hC.add_smul_sub_mem hx hy ⟨ht.1, ht.2.le⟩
      have hsub : g' t - inner ℝ (gradient f x) (y - x) =
          inner ℝ (gradient f (x + t • (y - x)) - gradient f x) (y - x) := by rw [inner_sub_left]
      have hcs : inner ℝ (gradient f (x + t • (y - x)) - gradient f x) (y - x) ≤
          L * t * ‖y - x‖ ^ 2 := calc
        inner ℝ (gradient f (x + t • (y - x)) - gradient f x) (y - x)
          ≤ ‖gradient f (x + t • (y - x)) - gradient f x‖ * ‖y - x‖ := real_inner_le_norm _ _
        _ ≤ (L * ‖(x + t • (y - x)) - x‖) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right (hLip _ hzt x hx) (norm_nonneg _)
        _ = L * t * ‖y - x‖ ^ 2 := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]; ring
      dsimp only [B']; linarith
    have hle := image_le_of_deriv_right_le_deriv_boundary
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt) (by simp [g, B])
      (fun t _ ↦ (hB_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hB_deriv t).hasDerivWithinAt) hbound (Set.right_mem_Icc.mpr zero_le_one)
    simpa [g, B] using hle

/-- **First-order convexity inequality** on a Hilbert space: if `f : E → ℝ` is differentiable and
convex on `C`, then `f x + inner ℝ (gradient f x) (y - x) ≤ f y` for all `x, y ∈ C`. -/
theorem add_inner_gradient_le_of_convexOn {C : Set E} {f : E → ℝ} (hf : Differentiable ℝ f)
    (hconv : ConvexOn ℝ C f) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    f x + inner ℝ (gradient f x) (y - x) ≤ f y := by
  simpa only [InnerProductSpace.toDual_apply_apply, zero_div, zero_mul, add_zero] using
    (strongConvexOn_zero.mpr hconv).add_add_le_of_hasFDerivWithinAt hx hy
      (hf x).hasGradientAt.hasFDerivAt.hasFDerivWithinAt

/-- The Hilbert-space *Frank–Wolfe duality gap* `sup_{y ∈ C} ⟪gradient f x, x - y⟫_ℝ`. -/
noncomputable def frankWolfeGap (C : Set E) (f : E → ℝ) (x : E) : ℝ :=
  sSup ((fun y ↦ inner ℝ (gradient f x) (x - y)) '' C)

/-- Definitional formula for `PaperLib.Optimization.frankWolfeGap`. -/
lemma frankWolfeGap_def (C : Set E) (f : E → ℝ) (x : E) :
    frankWolfeGap C f x = sSup ((fun y ↦ inner ℝ (gradient f x) (x - y)) '' C) := (rfl)

/-- On any bounded set `C : Set E`, the linearization image defining `frankWolfeGap C f x` is
bounded above. -/
theorem bddAbove_frankWolfeGap_image_of_isBounded {C : Set E} (hC : Bornology.IsBounded C)
    (f : E → ℝ) (x : E) : BddAbove ((fun y ↦ inner ℝ (gradient f x) (x - y)) '' C) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.mp hC
  refine ⟨‖gradient f x‖ * (‖x‖ + max R 0), ?_⟩; rintro _ ⟨y, hy, rfl⟩
  have hyR : ‖y‖ ≤ max R 0 := (by simpa using hR hy : ‖y‖ ≤ R).trans (le_max_left R 0)
  calc inner ℝ (gradient f x) (x - y) ≤ ‖gradient f x‖ * ‖x - y‖ := real_inner_le_norm _ _
    _ ≤ ‖gradient f x‖ * (‖x‖ + ‖y‖) := mul_le_mul_of_nonneg_left (norm_sub_le x y) (norm_nonneg _)
    _ ≤ ‖gradient f x‖ * (‖x‖ + max R 0) := by gcongr

/-- Every `y ∈ C` of a bounded set `C` gives a lower bound on `frankWolfeGap C f x`. -/
theorem le_frankWolfeGap_of_isBounded {C : Set E} (hC : Bornology.IsBounded C) (f : E → ℝ)
    (x : E) {y : E} (hy : y ∈ C) : inner ℝ (gradient f x) (x - y) ≤ frankWolfeGap C f x :=
  le_csSup (bddAbove_frankWolfeGap_image_of_isBounded hC f x) (Set.mem_image_of_mem _ hy)

/-- On a nonempty compact set `C`, the supremum defining `frankWolfeGap C f x` is attained. -/
theorem exists_mem_eq_frankWolfeGap_of_isCompact {C : Set E} (hC : IsCompact C) (hne : C.Nonempty)
    (f : E → ℝ) (x : E) : ∃ s ∈ C, inner ℝ (gradient f x) (x - s) = frankWolfeGap C f x := by
  have hcont : ContinuousOn (fun y : E ↦ inner ℝ (gradient f x) (x - y)) C :=
    (continuous_const.inner (continuous_const.sub continuous_id)).continuousOn
  obtain ⟨s, hsC, hsmax⟩ := hC.exists_isMaxOn hne hcont
  refine ⟨s, hsC, le_antisymm (le_frankWolfeGap_of_isBounded hC.isBounded f x hsC) ?_⟩
  rw [frankWolfeGap_def]; exact csSup_le (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hsmax hy)

/-- At any feasible point `x ∈ C` of a compact set `C`, `0 ≤ frankWolfeGap C f x`. -/
theorem frankWolfeGap_nonneg {C : Set E} (hC : IsCompact C) (f : E → ℝ) {x : E} (hx : x ∈ C) :
    0 ≤ frankWolfeGap C f x := by simpa using le_frankWolfeGap_of_isBounded hC.isBounded f x hx

/-- **Frank–Wolfe primal suboptimality bound**: for compact `C`, differentiable convex `f`, and
`x, y ∈ C`, `f x - f y ≤ frankWolfeGap C f x`. -/
theorem sub_le_frankWolfeGap {C : Set E} (hC : IsCompact C) {f : E → ℝ} (hf : Differentiable ℝ f)
    (hconv : ConvexOn ℝ C f) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    f x - f y ≤ frankWolfeGap C f x := by
  have h1 := add_inner_gradient_le_of_convexOn hf hconv hx hy
  have h2 := le_frankWolfeGap_of_isBounded hC.isBounded f x hy
  linarith [show inner ℝ (gradient f x) (x - y) = -inner ℝ (gradient f x) (y - x) by
    rw [← inner_neg_right, neg_sub]]

/-- **Frank–Wolfe suboptimality sandwich** at a constrained minimizer `xStar ∈ C`. -/
theorem sub_le_frankWolfeGap_of_isMinOn {C : Set E} (hC : IsCompact C) {f : E → ℝ}
    (hf : Differentiable ℝ f) (hconv : ConvexOn ℝ C f) {x xStar : E} (hx : x ∈ C)
    (hxStar : xStar ∈ C) (hmin : IsMinOn f C xStar) :
    0 ≤ f x - f xStar ∧ f x - f xStar ≤ frankWolfeGap C f x :=
  ⟨sub_nonneg.mpr (hmin hx), sub_le_frankWolfeGap hC hf hconv hx hxStar⟩

/-- First-order optimality characterization via `PaperLib.Optimization.frankWolfeGap` on compact
convex `C`: at `x ∈ C`, `frankWolfeGap C f x = 0` holds if and only if `IsMinOn f C x`. -/
theorem frankWolfeGap_eq_zero_iff_isMinOn {C : Set E} (hC : IsCompact C) {f : E → ℝ}
    (hf : Differentiable ℝ f) (hconv : ConvexOn ℝ C f) {x : E} (hx : x ∈ C) :
    frankWolfeGap C f x = 0 ↔ IsMinOn f C x := by
  refine ⟨fun h0 ↦ isMinOn_iff.mpr fun y hy ↦ by linarith [sub_le_frankWolfeGap hC hf hconv hx hy],
    fun hmin ↦ le_antisymm ?_ (frankWolfeGap_nonneg hC f hx)⟩
  rw [frankWolfeGap_def]
  have hne : C.Nonempty := ⟨x, hx⟩
  refine csSup_le (hne.image _) ?_; rintro _ ⟨y, hy, rfl⟩
  let g : ℝ → ℝ := f ∘ fun t : ℝ ↦ x + t • (y - x)
  have hderiv : HasDerivAt g (inner ℝ (gradient f x) (y - x)) 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hgrad : HasFDerivAt f (InnerProductSpace.toDual ℝ E (gradient f x))
        (x + (0 : ℝ) • (y - x)) := by simpa using (hf x).hasGradientAt.hasFDerivAt
    exact hgrad.comp_hasDerivAt (0 : ℝ) hpath
  have hslope : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ slope g 0 t := fun t ht ↦ by
    have hfx := hmin (hconv.1.add_smul_sub_mem hx hy ⟨ht.1.le, ht.2.le⟩)
    simp only [slope_def_field, g, Function.comp_apply, sub_zero, zero_smul, add_zero]
    exact div_nonneg (sub_nonneg.mpr hfx) ht.1.le
  have htend := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hderiv.hasDerivWithinAt
  have hnn := ge_of_tendsto htend (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)
  linarith [show inner ℝ (gradient f x) (x - y) = -inner ℝ (gradient f x) (y - x) by
    rw [← inner_neg_right, neg_sub]]
end SmoothFrankWolfe

end PaperLib.Optimization
