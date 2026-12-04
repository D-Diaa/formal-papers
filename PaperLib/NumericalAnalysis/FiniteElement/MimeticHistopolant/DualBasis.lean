module

public import PaperLib.NumericalAnalysis.FiniteElement.MimeticHistopolant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Algebraic Dual Polynomial Bases and 1D Mimetic Mass Matrices

Construction (under standard Lean axioms) of $L^2([a, b])$ polynomial Gram (mass) matrices and
algebraic dual polynomial bases $\widetilde{\Psi} = \Psi M^{-1}$ for finite linearly independent
polynomial families in $\mathbb{R}[X]$, specialized on $[-1, 1]$ to the 1D mimetic spectral
element nodal Lagrange basis $l_i$ and edge histopolant basis $e_i$, together with exact
$L^2$ Kronecker-delta biorthogonality, dual mass-matrix inversion, span preservation, metric-free
discrete derivative pairing, and explicit degree-$1$ Gauss–Lobatto–Legendre benchmark formulas.

## Main declarations

- **General $L^2([a, b])$ polynomial mass matrices**:
  `FiniteElement.polyMassMatrix`, `FiniteElement.polyMassMatrix_def`,
  `FiniteElement.polyMassMatrix_apply`, `FiniteElement.isSymm_polyMassMatrix`,
  `FiniteElement.mulVec_polyMassMatrix_apply`,
  `FiniteElement.dotProduct_mulVec_polyMassMatrix`,
  `FiniteElement.posSemidef_polyMassMatrix`, `FiniteElement.posDef_polyMassMatrix`,
  `FiniteElement.isUnit_polyMassMatrix`, `FiniteElement.isUnit_det_polyMassMatrix`.
- **Algebraic dual polynomial family**:
  `FiniteElement.dualPoly`, `FiniteElement.dualPoly_def`, `FiniteElement.eval_dualPoly`,
  `FiniteElement.natDegree_dualPoly_le`, `FiniteElement.integral_mul_dualPoly`,
  `FiniteElement.integral_dualPoly_mul`,
  `FiniteElement.integral_expansion_mul_dualExpansion`,
  `FiniteElement.polyMassMatrix_dualPoly`, `FiniteElement.linearIndependent_dualPoly`,
  `FiniteElement.span_dualPoly_eq`.
- **1D mimetic nodal and edge dual bases on $[-1, 1]$**:
  `FiniteElement.nodalMass1D`, `FiniteElement.edgeMass1D`,
  `FiniteElement.dualEdgePoly`, `FiniteElement.dualNodalPoly`,
  `FiniteElement.isSymm_nodalMass1D`, `FiniteElement.isSymm_edgeMass1D`,
  `FiniteElement.posDef_nodalMass1D`, `FiniteElement.posDef_edgeMass1D`,
  `FiniteElement.isUnit_nodalMass1D`, `FiniteElement.isUnit_edgeMass1D`,
  `FiniteElement.integral_nodalPoly_mul_dualEdgePoly`,
  `FiniteElement.integral_dualEdgePoly_mul_nodalPoly`,
  `FiniteElement.integral_edgePoly_mul_dualNodalPoly`,
  `FiniteElement.integral_dualNodalPoly_mul_edgePoly`,
  `FiniteElement.integral_nodalExpansion_mul_dualEdgeExpansion`,
  `FiniteElement.integral_edgeExpansion_mul_dualNodalExpansion`,
  `FiniteElement.integral_derivative_nodalExpansion_mul_dualNodalExpansion`,
  `FiniteElement.polyMassMatrix_dualEdgePoly`, `FiniteElement.polyMassMatrix_dualNodalPoly`,
  `FiniteElement.linearIndependent_dualEdgePoly`,
  `FiniteElement.linearIndependent_dualNodalPoly`,
  `FiniteElement.span_dualEdgePoly_eq`, `FiniteElement.span_dualNodalPoly_eq`,
  `FiniteElement.natDegree_dualEdgePoly_le`, `FiniteElement.natDegree_dualNodalPoly_le`.
- **Degree-$1$ Gauss–Lobatto–Legendre benchmark formulas**:
  `FiniteElement.edgeMass1D_symmGLLNodes_one`,
  `FiniteElement.dualNodalPoly_symmGLLNodes_one`,
  `FiniteElement.nodalMass1D_symmGLLNodes_one`,
  `FiniteElement.dualEdgePoly_symmGLLNodes_one`.
-/

public section

open scoped BigOperators Matrix Polynomial

namespace FiniteElement

/-! ### 1. General $L^2([a, b])$ Polynomial Mass Matrices -/

private lemma poly_eval_continuous (q : ℝ[X]) : Continuous fun x : ℝ ↦ q.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (q.hasDerivAt x).continuousAt

private lemma continuous_sum_mul_eval {ι : Type*} (s : Finset ι) (d : ι → ℝ) (Φ : ι → ℝ[X]) :
    Continuous fun x : ℝ ↦ ∑ j ∈ s, d j * (Φ j).eval x := by
  have heq : (fun x : ℝ ↦ ∑ j ∈ s, d j * (Φ j).eval x) =
      fun x : ℝ ↦ (∑ j ∈ s, Polynomial.C (d j) * Φ j).eval x := by
    ext x
    simp [Polynomial.eval_finsetSum]
  rw [heq]
  exact poly_eval_continuous _

private lemma exists_eval_ne_zero_mem_Icc {a b : ℝ} (hab : a < b) {P : ℝ[X]} (hP : P ≠ 0) :
    ∃ x ∈ Set.Icc a b, P.eval x ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  set N : ℕ := P.natDegree + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let pts : Fin (N + 1) → ℝ := fun k ↦ a + (k : ℝ) / (N : ℝ) * (b - a)
  have hpts_mem : ∀ k : Fin (N + 1), pts k ∈ Set.Icc a b := fun k ↦ by
    have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hdiv_nonneg : 0 ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have hdiv_le : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr hk_le
    refine ⟨?_, ?_⟩
    · dsimp only [pts]
      nlinarith
    · dsimp only [pts]
      nlinarith
  have hpts_inj : Function.Injective pts := by
    intro j k hjk
    dsimp only [pts] at hjk
    have hmul : (j : ℝ) / (N : ℝ) = (k : ℝ) / (N : ℝ) :=
      mul_right_cancel₀ hba_pos.ne' (add_left_cancel hjk)
    have hcast : (j : ℝ) = (k : ℝ) :=
      (div_left_inj₀ hN_pos.ne').mp hmul
    exact Fin.ext (Nat.cast_injective hcast)
  have hsub : Finset.univ.image pts ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hall _ (hpts_mem k)))
  have hcard_le : (Finset.univ.image pts).card ≤ P.natDegree :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P))
  rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin] at hcard_le
  omega

private lemma integral_eval_mul_self_pos {a b : ℝ} (hab : a < b) {P : ℝ[X]} (hP : P ≠ 0) :
    0 < ∫ x in a..b, P.eval x * P.eval x := by
  obtain ⟨c, hc_mem, hc_ne⟩ := exists_eval_ne_zero_mem_Icc hab hP
  have hcont : ContinuousOn (fun x : ℝ ↦ P.eval x * P.eval x) (Set.Icc a b) :=
    ((poly_eval_continuous P).mul (poly_eval_continuous P)).continuousOn
  simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hab continuousOn_const hcont (fun x _ ↦ mul_self_nonneg (P.eval x))
    ⟨c, hc_mem, mul_self_pos.mpr hc_ne⟩

/-- The $L^2([a, b])$ polynomial Gram (mass) matrix of a polynomial family `Ψ : ι → ℝ[X]` on
the interval `[a, b]`, with entries `M_{i, j} = ∫ x in a..b, (Ψ i).eval x * (Ψ j).eval x`. -/
noncomputable def polyMassMatrix {ι : Type*} (a b : ℝ) (Ψ : ι → ℝ[X]) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ ∫ x in a..b, (Ψ i).eval x * (Ψ j).eval x

/-- Unapplied definitional unfolding of `FiniteElement.polyMassMatrix`. -/
theorem polyMassMatrix_def {ι : Type*} (a b : ℝ) (Ψ : ι → ℝ[X]) :
    polyMassMatrix a b Ψ =
      Matrix.of fun i j ↦ ∫ x in a..b, (Ψ i).eval x * (Ψ j).eval x := by rfl

/-- Entrywise evaluation formula for `FiniteElement.polyMassMatrix`. -/
@[simp, grind =]
theorem polyMassMatrix_apply {ι : Type*} (a b : ℝ) (Ψ : ι → ℝ[X]) (i j : ι) :
    polyMassMatrix a b Ψ i j = ∫ x in a..b, (Ψ i).eval x * (Ψ j).eval x := by rfl

/-- The polynomial mass matrix `polyMassMatrix a b Ψ` is symmetric for any `[a, b]` and `Ψ`. -/
theorem isSymm_polyMassMatrix {ι : Type*} (a b : ℝ) (Ψ : ι → ℝ[X]) :
    (polyMassMatrix a b Ψ).IsSymm := by
  exact Matrix.IsSymm.ext fun i j ↦ by simp only [polyMassMatrix_apply, mul_comm]

private lemma integral_sum_univ {ι : Type*} [Fintype ι] (a b : ℝ) (f : ι → ℝ → ℝ)
    (hf : ∀ i : ι, Continuous (f i)) :
    ∫ x in a..b, (∑ i : ι, f i x) = ∑ i : ι, ∫ x in a..b, f i x := by
  simpa using intervalIntegral.integral_finsetSum (s := Finset.univ) (f := f)
    fun i _ ↦ (hf i).intervalIntegrable a b

/-- Matrix-vector action of `polyMassMatrix a b Ψ` as the $L^2([a, b])$ inner product of `Ψ i`
against the polynomial expansion `∑ j, d j * (Ψ j).eval x`. -/
theorem mulVec_polyMassMatrix_apply {ι : Type*} [Fintype ι] (a b : ℝ) (Ψ : ι → ℝ[X])
    (d : ι → ℝ) (i : ι) :
    (polyMassMatrix a b Ψ *ᵥ d) i =
      ∫ x in a..b, (Ψ i).eval x * (∑ j : ι, d j * (Ψ j).eval x) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ j : ι, polyMassMatrix a b Ψ i j * d j =
      ∫ x in a..b, (Ψ i).eval x * (d j * (Ψ j).eval x) := fun j ↦ by
    rw [polyMassMatrix_apply, ← intervalIntegral.integral_mul_const]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  simp_rw [hterm]
  rw [← integral_sum_univ a b (fun j x ↦ (Ψ i).eval x * (d j * (Ψ j).eval x)) fun j ↦
    (poly_eval_continuous (Ψ i)).mul (continuous_const.mul (poly_eval_continuous (Ψ j)))]
  exact intervalIntegral.integral_congr fun x _ ↦ (Finset.mul_sum _ _ _).symm

/-- Bilinear quadratic-form identity for `polyMassMatrix a b Ψ`: `c ⬝ᵥ (M *ᵥ d)` equals the
$L^2([a, b])$ inner product of the two polynomial expansions. -/
theorem dotProduct_mulVec_polyMassMatrix {ι : Type*} [Fintype ι] (a b : ℝ) (Ψ : ι → ℝ[X])
    (c d : ι → ℝ) :
    c ⬝ᵥ (polyMassMatrix a b Ψ *ᵥ d) =
      ∫ x in a..b, (∑ i : ι, c i * (Ψ i).eval x) * (∑ j : ι, d j * (Ψ j).eval x) := by
  rw [dotProduct]
  have hcont_sum : Continuous fun x : ℝ ↦ ∑ j : ι, d j * (Ψ j).eval x :=
    continuous_sum_mul_eval Finset.univ d Ψ
  have hterm : ∀ i : ι, c i * (polyMassMatrix a b Ψ *ᵥ d) i =
      ∫ x in a..b, (c i * (Ψ i).eval x) * (∑ j : ι, d j * (Ψ j).eval x) := fun i ↦ by
    rw [mulVec_polyMassMatrix_apply, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  simp_rw [hterm]
  rw [← integral_sum_univ a b
    (fun i x ↦ (c i * (Ψ i).eval x) * (∑ j : ι, d j * (Ψ j).eval x)) fun i ↦
    (continuous_const.mul (poly_eval_continuous (Ψ i))).mul hcont_sum]
  exact intervalIntegral.integral_congr fun x _ ↦ (Finset.sum_mul _ _ _).symm

/-- For `a ≤ b`, the polynomial mass matrix `polyMassMatrix a b Ψ` is positive semidefinite. -/
theorem posSemidef_polyMassMatrix {ι : Type*} [Finite ι] {a b : ℝ} (hab : a ≤ b)
    (Ψ : ι → ℝ[X]) : (polyMassMatrix a b Ψ).PosSemidef := by
  cases nonempty_fintype ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_polyMassMatrix a b Ψ)) fun c ↦ ?_
  rw [star_trivial, dotProduct_mulVec_polyMassMatrix]
  exact intervalIntegral.integral_nonneg hab fun x _ ↦ mul_self_nonneg _

/-- For `a < b` and an `ℝ`-linearly independent polynomial family `Ψ`, the polynomial mass matrix
`polyMassMatrix a b Ψ` is symmetric positive definite. -/
theorem posDef_polyMassMatrix {ι : Type*} [Finite ι] {a b : ℝ} (hab : a < b)
    {Ψ : ι → ℝ[X]} (hli : LinearIndependent ℝ Ψ) :
    (polyMassMatrix a b Ψ).PosDef := by
  cases nonempty_fintype ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_polyMassMatrix a b Ψ)) fun c hc ↦ ?_
  rw [star_trivial, dotProduct_mulVec_polyMassMatrix]
  let P : ℝ[X] := ∑ i : ι, c i • Ψ i
  have hP_ne : P ≠ 0 := by
    intro hP0
    apply hc
    ext i
    exact Fintype.linearIndependent_iff.mp hli c hP0 i
  have hP_eval : ∀ x : ℝ, P.eval x = ∑ i : ι, c i * (Ψ i).eval x := fun x ↦ by
    simp [P, Polynomial.eval_finsetSum, Polynomial.eval_smul]
  simp_rw [← hP_eval]
  exact integral_eval_mul_self_pos hab hP_ne

/-- For `a < b` and an `ℝ`-linearly independent polynomial family `Ψ`, the polynomial mass matrix
`polyMassMatrix a b Ψ` is invertible as a matrix. -/
theorem isUnit_polyMassMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ℝ} (hab : a < b)
    {Ψ : ι → ℝ[X]} (hli : LinearIndependent ℝ Ψ) :
    IsUnit (polyMassMatrix a b Ψ) :=
  (posDef_polyMassMatrix hab hli).isUnit

/-- For `a < b` and an `ℝ`-linearly independent polynomial family `Ψ`, the determinant of
`polyMassMatrix a b Ψ` is a unit in `ℝ`. -/
theorem isUnit_det_polyMassMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ℝ} (hab : a < b)
    {Ψ : ι → ℝ[X]} (hli : LinearIndependent ℝ Ψ) :
    IsUnit (polyMassMatrix a b Ψ).det :=
  (polyMassMatrix a b Ψ).isUnit_iff_isUnit_det.mp (isUnit_polyMassMatrix hab hli)

/-! ### 2. Algebraic Dual Polynomial Family $\widetilde{\Psi} = \Psi M^{-1}$ -/

/-- The algebraic dual polynomial family associated with `Ψ : ι → ℝ[X]` on `[a, b]`, defined by
right-multiplying `Ψ` by the inverse mass matrix `(polyMassMatrix a b Ψ)⁻¹`. -/
noncomputable def dualPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℝ) (Ψ : ι → ℝ[X]) (i : ι) : ℝ[X] :=
  ∑ j : ι, Polynomial.C ((polyMassMatrix a b Ψ)⁻¹ j i) * Ψ j

/-- Definitional unfolding of `FiniteElement.dualPoly`. -/
theorem dualPoly_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℝ) (Ψ : ι → ℝ[X]) (i : ι) :
    dualPoly a b Ψ i = ∑ j : ι, Polynomial.C ((polyMassMatrix a b Ψ)⁻¹ j i) * Ψ j := by rfl

/-- Pointwise evaluation formula for `FiniteElement.dualPoly`. -/
@[simp, grind =]
theorem eval_dualPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℝ) (Ψ : ι → ℝ[X]) (i : ι) (x : ℝ) :
    (dualPoly a b Ψ i).eval x =
      ∑ j : ι, (polyMassMatrix a b Ψ)⁻¹ j i * (Ψ j).eval x := by
  simp [dualPoly_def, Polynomial.eval_finsetSum]

/-- Natural-degree bound for `dualPoly`: if every `Ψ j` has `natDegree ≤ d`, then every dual
polynomial `dualPoly a b Ψ i` also has `natDegree ≤ d`. -/
theorem natDegree_dualPoly_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℝ) (Ψ : ι → ℝ[X]) {d : ℕ} (hd : ∀ j : ι, (Ψ j).natDegree ≤ d) (i : ι) :
    (dualPoly a b Ψ i).natDegree ≤ d := by
  rw [dualPoly_def]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun j _ ↦ ?_⟩
  exact Polynomial.natDegree_mul_le.trans (by simpa using hd j)

/-- Primal–dual $L^2([a, b])$ Kronecker-delta biorthogonality:
`∫ x in a..b, (Ψ i).eval x * (dualPoly a b Ψ j).eval x = δ_{i, j}`. -/
theorem integral_mul_dualPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ℝ} (hab : a < b) {Ψ : ι → ℝ[X]} (hli : LinearIndependent ℝ Ψ) (i j : ι) :
    ∫ x in a..b, (Ψ i).eval x * (dualPoly a b Ψ j).eval x = if i = j then 1 else 0 := by
  simp_rw [eval_dualPoly]
  rw [← mulVec_polyMassMatrix_apply]
  change (polyMassMatrix a b Ψ * (polyMassMatrix a b Ψ)⁻¹) i j = if i = j then 1 else 0
  rw [Matrix.mul_nonsing_inv (polyMassMatrix a b Ψ) (isUnit_det_polyMassMatrix hab hli),
    Matrix.one_apply]

/-- Dual–primal $L^2([a, b])$ Kronecker-delta biorthogonality:
`∫ x in a..b, (dualPoly a b Ψ i).eval x * (Ψ j).eval x = δ_{i, j}`. -/
theorem integral_dualPoly_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ℝ} (hab : a < b) {Ψ : ι → ℝ[X]} (hli : LinearIndependent ℝ Ψ) (i j : ι) :
    ∫ x in a..b, (dualPoly a b Ψ i).eval x * (Ψ j).eval x = if i = j then 1 else 0 := by
  simp_rw [mul_comm ((dualPoly a b Ψ i).eval _)]
  rw [integral_mul_dualPoly hab hli j i]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- Exact Euclidean inner-product pairing between a primal polynomial expansion in `Ψ` and an
algebraic dual expansion in `dualPoly a b Ψ`. -/
theorem integral_expansion_mul_dualExpansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ℝ} (hab : a < b) {Ψ : ι → ℝ[X]} (hli : LinearIndependent ℝ Ψ) (α β : ι → ℝ) :
    ∫ x in a..b,
        (∑ i : ι, α i * (Ψ i).eval x) * (∑ j : ι, β j * (dualPoly a b Ψ j).eval x) =
      α ⬝ᵥ β := by
  have hcont_dual : Continuous fun x : ℝ ↦ ∑ j : ι, β j * (dualPoly a b Ψ j).eval x :=
    continuous_sum_mul_eval Finset.univ β (dualPoly a b Ψ)
  have hsplit : ∫ x in a..b,
        (∑ i : ι, α i * (Ψ i).eval x) * (∑ j : ι, β j * (dualPoly a b Ψ j).eval x) =
      ∑ i : ι, α i * ∫ x in a..b,
        (Ψ i).eval x * (∑ j : ι, β j * (dualPoly a b Ψ j).eval x) := by
    simp_rw [Finset.sum_mul]
    rw [integral_sum_univ a b
      (fun i x ↦ (α i * (Ψ i).eval x) * (∑ j : ι, β j * (dualPoly a b Ψ j).eval x)) fun i ↦
      (continuous_const.mul (poly_eval_continuous (Ψ i))).mul hcont_dual]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul (α i) _
  rw [hsplit, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ∫ x in a..b, (Ψ i).eval x * (∑ j : ι, β j * (dualPoly a b Ψ j).eval x) =
      β i := by
    simp_rw [Finset.mul_sum]
    rw [integral_sum_univ a b
      (fun j x ↦ (Ψ i).eval x * (β j * (dualPoly a b Ψ j).eval x)) fun j ↦
      (poly_eval_continuous (Ψ i)).mul
        (continuous_const.mul (poly_eval_continuous (dualPoly a b Ψ j)))]
    have hterm : ∀ j : ι, ∫ x in a..b, (Ψ i).eval x * (β j * (dualPoly a b Ψ j).eval x) =
        β j * (if i = j then 1 else 0) := fun j ↦ by
      have hcomm : (fun x : ℝ ↦ (Ψ i).eval x * (β j * (dualPoly a b Ψ j).eval x)) =
          fun x : ℝ ↦ β j * ((Ψ i).eval x * (dualPoly a b Ψ j).eval x) := by
        ext x; ring
      rw [hcomm, intervalIntegral.integral_const_mul, integral_mul_dualPoly hab hli i j]
    simp_rw [hterm]
    simp
  rw [hinner]

/-- The $L^2([a, b])$ mass matrix of the algebraic dual basis `dualPoly a b Ψ` equals the inverse
mass matrix `(polyMassMatrix a b Ψ)⁻¹` of the primal basis. -/
theorem polyMassMatrix_dualPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ℝ} (hab : a < b) {Ψ : ι → ℝ[X]} (hli : LinearIndependent ℝ Ψ) :
    polyMassMatrix a b (dualPoly a b Ψ) = (polyMassMatrix a b Ψ)⁻¹ := by
  ext i j
  rw [polyMassMatrix_apply]
  let δj : ι → ℝ := fun k ↦ if k = j then 1 else 0
  have hsingle : ∀ x : ℝ, (dualPoly a b Ψ j).eval x =
      ∑ k : ι, δj k * (dualPoly a b Ψ k).eval x := fun x ↦ by
    simp [δj]
  simp_rw [eval_dualPoly a b Ψ i, hsingle]
  rw [integral_expansion_mul_dualExpansion hab hli (fun k ↦ (polyMassMatrix a b Ψ)⁻¹ k i) δj]
  simp only [dotProduct, δj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  exact ((isSymm_polyMassMatrix a b Ψ).inv).apply i j

/-- Linear independence of the algebraic dual polynomial family `dualPoly a b Ψ`. -/
theorem linearIndependent_dualPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ℝ} (hab : a < b) {Ψ : ι → ℝ[X]} (hli : LinearIndependent ℝ Ψ) :
    LinearIndependent ℝ (dualPoly a b Ψ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have heval : ∀ x : ℝ, ∑ j : ι, c j * (dualPoly a b Ψ j).eval x = 0 := fun x ↦ by
    have hx := congrArg (Polynomial.eval x) hc
    simpa [Polynomial.eval_finsetSum, Polynomial.eval_smul] using hx
  let δi : ι → ℝ := fun k ↦ if k = i then 1 else 0
  have hpair := integral_expansion_mul_dualExpansion hab hli δi c
  simp only [heval, mul_zero, intervalIntegral.integral_zero, dotProduct, δi, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hpair
  exact hpair.symm

private lemma sum_polyMassMatrix_smul_dualPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ℝ} (hab : a < b) {Ψ : ι → ℝ[X]} (hli : LinearIndependent ℝ Ψ) (k : ι) :
    ∑ i : ι, polyMassMatrix a b Ψ i k • dualPoly a b Ψ i = Ψ k := by
  have hterm : ∀ i : ι, polyMassMatrix a b Ψ i k • dualPoly a b Ψ i =
      ∑ j : ι, ((polyMassMatrix a b Ψ)⁻¹ j i * polyMassMatrix a b Ψ i k) • Ψ j := fun i ↦ by
    rw [dualPoly_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul, smul_smul, mul_comm]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have hmat : ∀ j : ι,
      (∑ i : ι, (polyMassMatrix a b Ψ)⁻¹ j i * polyMassMatrix a b Ψ i k) =
        if j = k then 1 else 0 := fun j ↦ by
    change ((polyMassMatrix a b Ψ)⁻¹ * polyMassMatrix a b Ψ) j k = if j = k then 1 else 0
    rw [Matrix.nonsing_inv_mul (polyMassMatrix a b Ψ) (isUnit_det_polyMassMatrix hab hli),
      Matrix.one_apply]
  simp_rw [hmat]
  simp

/-- The algebraic dual polynomial family `dualPoly a b Ψ` spans the exact same `ℝ`-subspace of
`ℝ[X]` as the primal family `Ψ`. -/
theorem span_dualPoly_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ℝ} (hab : a < b) {Ψ : ι → ℝ[X]} (hli : LinearIndependent ℝ Ψ) :
    Submodule.span ℝ (Set.range (dualPoly a b Ψ)) = Submodule.span ℝ (Set.range Ψ) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [dualPoly_def]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [← sum_polyMassMatrix_smul_dualPoly hab hli k]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-! ### 3. 1D Mimetic Spectral Element Nodal and Edge Dual Bases on `[-1, 1]` -/

/-- The `(p + 1) × (p + 1)` 1D nodal mass matrix on the reference interval `[-1, 1]`,
`M^{(0)}_{i, j} = ∫_{-1}^1 l_i(x) l_j(x) dx`. -/
noncomputable def nodalMass1D {p : ℕ} (ξ : Fin (p + 1) → ℝ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  polyMassMatrix (-1) 1 (nodalPoly ξ)

/-- Definitional unfolding of `FiniteElement.nodalMass1D`. -/
theorem nodalMass1D_def {p : ℕ} (ξ : Fin (p + 1) → ℝ) :
    nodalMass1D ξ = polyMassMatrix (-1) 1 (nodalPoly ξ) := by rfl

/-- Entrywise evaluation formula for `FiniteElement.nodalMass1D`. -/
@[simp, grind =]
theorem nodalMass1D_apply {p : ℕ} (ξ : Fin (p + 1) → ℝ) (i j : Fin (p + 1)) :
    nodalMass1D ξ i j =
      ∫ x in (-1 : ℝ)..1, (nodalPoly ξ i).eval x * (nodalPoly ξ j).eval x := by rfl

/-- The `p × p` 1D mimetic edge mass matrix on the reference interval `[-1, 1]`,
`M^{(1)}_{i, j} = ∫_{-1}^1 e_i(x) e_j(x) dx`. -/
noncomputable def edgeMass1D {p : ℕ} (ξ : Fin (p + 1) → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  polyMassMatrix (-1) 1 (edgePoly ξ)

/-- Definitional unfolding of `FiniteElement.edgeMass1D`. -/
theorem edgeMass1D_def {p : ℕ} (ξ : Fin (p + 1) → ℝ) :
    edgeMass1D ξ = polyMassMatrix (-1) 1 (edgePoly ξ) := by rfl

/-- Entrywise evaluation formula for `FiniteElement.edgeMass1D`. -/
@[simp, grind =]
theorem edgeMass1D_apply {p : ℕ} (ξ : Fin (p + 1) → ℝ) (i j : Fin p) :
    edgeMass1D ξ i j = ∫ x in (-1 : ℝ)..1, (edgePoly ξ i).eval x * (edgePoly ξ j).eval x := by rfl

/-- The 1D algebraic dual edge polynomial `ẽ_i` (`i : Fin (p + 1)`) on `[-1, 1]`, dual in
$L^2([-1, 1])$ to the primal nodal Lagrange basis `nodalPoly ξ`. -/
noncomputable def dualEdgePoly {p : ℕ} (ξ : Fin (p + 1) → ℝ) (i : Fin (p + 1)) : ℝ[X] :=
  dualPoly (-1) 1 (nodalPoly ξ) i

/-- Definitional unfolding of `FiniteElement.dualEdgePoly`. -/
theorem dualEdgePoly_def {p : ℕ} (ξ : Fin (p + 1) → ℝ) (i : Fin (p + 1)) :
    dualEdgePoly ξ i = dualPoly (-1) 1 (nodalPoly ξ) i := by rfl

/-- Pointwise evaluation formula for `FiniteElement.dualEdgePoly` in terms of `(nodalMass1D ξ)⁻¹`.
-/
@[simp, grind =]
theorem eval_dualEdgePoly {p : ℕ} (ξ : Fin (p + 1) → ℝ) (i : Fin (p + 1)) (x : ℝ) :
    (dualEdgePoly ξ i).eval x =
      ∑ j : Fin (p + 1), (nodalMass1D ξ)⁻¹ j i * (nodalPoly ξ j).eval x := by
  rw [dualEdgePoly_def, eval_dualPoly, nodalMass1D_def]

/-- The 1D algebraic dual nodal polynomial `l̃_i` (`i : Fin p`) on `[-1, 1]`, dual in
$L^2([-1, 1])$ to the primal mimetic edge histopolant basis `edgePoly ξ`. -/
noncomputable def dualNodalPoly {p : ℕ} (ξ : Fin (p + 1) → ℝ) (i : Fin p) : ℝ[X] :=
  dualPoly (-1) 1 (edgePoly ξ) i

/-- Definitional unfolding of `FiniteElement.dualNodalPoly`. -/
theorem dualNodalPoly_def {p : ℕ} (ξ : Fin (p + 1) → ℝ) (i : Fin p) :
    dualNodalPoly ξ i = dualPoly (-1) 1 (edgePoly ξ) i := by rfl

/-- Pointwise evaluation formula for `FiniteElement.dualNodalPoly` in terms of `(edgeMass1D ξ)⁻¹`.
-/
@[simp, grind =]
theorem eval_dualNodalPoly {p : ℕ} (ξ : Fin (p + 1) → ℝ) (i : Fin p) (x : ℝ) :
    (dualNodalPoly ξ i).eval x =
      ∑ j : Fin p, (edgeMass1D ξ)⁻¹ j i * (edgePoly ξ j).eval x := by
  rw [dualNodalPoly_def, eval_dualPoly, edgeMass1D_def]

/-- Symmetry of the 1D nodal mass matrix `nodalMass1D ξ`. -/
theorem isSymm_nodalMass1D {p : ℕ} (ξ : Fin (p + 1) → ℝ) : (nodalMass1D ξ).IsSymm := by
  exact isSymm_polyMassMatrix (-1) 1 (nodalPoly ξ)

/-- Symmetry of the 1D edge mass matrix `edgeMass1D ξ`. -/
theorem isSymm_edgeMass1D {p : ℕ} (ξ : Fin (p + 1) → ℝ) : (edgeMass1D ξ).IsSymm := by
  exact isSymm_polyMassMatrix (-1) 1 (edgePoly ξ)

private lemma neg_one_lt_one : (-1 : ℝ) < 1 := by norm_num

/-- For pairwise distinct nodes `ξ`, the 1D nodal mass matrix `nodalMass1D ξ` is symmetric
positive definite. -/
theorem posDef_nodalMass1D {p : ℕ} {ξ : Fin (p + 1) → ℝ} (hξ : Function.Injective ξ) :
    (nodalMass1D ξ).PosDef := by
  exact posDef_polyMassMatrix neg_one_lt_one (nodalPoly_linearIndependent hξ)

/-- For pairwise distinct nodes `ξ`, the 1D edge mass matrix `edgeMass1D ξ` is symmetric
positive definite. -/
theorem posDef_edgeMass1D {p : ℕ} {ξ : Fin (p + 1) → ℝ} (hξ : Function.Injective ξ) :
    (edgeMass1D ξ).PosDef := by
  exact posDef_polyMassMatrix neg_one_lt_one (edgePoly_linearIndependent hξ)

/-- Invertibility of `nodalMass1D ξ` for pairwise distinct nodes `ξ`. -/
theorem isUnit_nodalMass1D {p : ℕ} {ξ : Fin (p + 1) → ℝ} (hξ : Function.Injective ξ) :
    IsUnit (nodalMass1D ξ) :=
  (posDef_nodalMass1D hξ).isUnit

/-- Invertibility of `edgeMass1D ξ` for pairwise distinct nodes `ξ`. -/
theorem isUnit_edgeMass1D {p : ℕ} {ξ : Fin (p + 1) → ℝ} (hξ : Function.Injective ξ) :
    IsUnit (edgeMass1D ξ) :=
  (posDef_edgeMass1D hξ).isUnit

/-- $L^2([-1, 1])$ biorthogonality between primal nodal polynomials `nodalPoly ξ` and algebraic
dual edge polynomials `dualEdgePoly ξ`. -/
theorem integral_nodalPoly_mul_dualEdgePoly {p : ℕ} {ξ : Fin (p + 1) → ℝ}
    (hξ : Function.Injective ξ) (i j : Fin (p + 1)) :
    ∫ x in (-1 : ℝ)..1, (nodalPoly ξ i).eval x * (dualEdgePoly ξ j).eval x =
      if i = j then 1 else 0 := by
  exact integral_mul_dualPoly neg_one_lt_one (nodalPoly_linearIndependent hξ) i j

/-- $L^2([-1, 1])$ biorthogonality between algebraic dual edge polynomials `dualEdgePoly ξ` and
primal nodal polynomials `nodalPoly ξ`. -/
theorem integral_dualEdgePoly_mul_nodalPoly {p : ℕ} {ξ : Fin (p + 1) → ℝ}
    (hξ : Function.Injective ξ) (i j : Fin (p + 1)) :
    ∫ x in (-1 : ℝ)..1, (dualEdgePoly ξ i).eval x * (nodalPoly ξ j).eval x =
      if i = j then 1 else 0 := by
  exact integral_dualPoly_mul neg_one_lt_one (nodalPoly_linearIndependent hξ) i j

/-- $L^2([-1, 1])$ biorthogonality between primal edge polynomials `edgePoly ξ` and algebraic
dual nodal polynomials `dualNodalPoly ξ`. -/
theorem integral_edgePoly_mul_dualNodalPoly {p : ℕ} {ξ : Fin (p + 1) → ℝ}
    (hξ : Function.Injective ξ) (i j : Fin p) :
    ∫ x in (-1 : ℝ)..1, (edgePoly ξ i).eval x * (dualNodalPoly ξ j).eval x =
      if i = j then 1 else 0 := by
  exact integral_mul_dualPoly neg_one_lt_one (edgePoly_linearIndependent hξ) i j

/-- $L^2([-1, 1])$ biorthogonality between algebraic dual nodal polynomials `dualNodalPoly ξ` and
primal edge polynomials `edgePoly ξ`. -/
theorem integral_dualNodalPoly_mul_edgePoly {p : ℕ} {ξ : Fin (p + 1) → ℝ}
    (hξ : Function.Injective ξ) (i j : Fin p) :
    ∫ x in (-1 : ℝ)..1, (dualNodalPoly ξ i).eval x * (edgePoly ξ j).eval x =
      if i = j then 1 else 0 := by
  exact integral_dualPoly_mul neg_one_lt_one (edgePoly_linearIndependent hξ) i j

/-- Exact Euclidean dot-product pairing on `[-1, 1]` between a primal nodal expansion and a dual
edge expansion. -/
theorem integral_nodalExpansion_mul_dualEdgeExpansion {p : ℕ} {ξ : Fin (p + 1) → ℝ}
    (hξ : Function.Injective ξ) (α β : Fin (p + 1) → ℝ) :
    ∫ x in (-1 : ℝ)..1,
        (∑ i : Fin (p + 1), α i * (nodalPoly ξ i).eval x) *
          (∑ j : Fin (p + 1), β j * (dualEdgePoly ξ j).eval x) =
      α ⬝ᵥ β := by
  exact integral_expansion_mul_dualExpansion neg_one_lt_one (nodalPoly_linearIndependent hξ) α β

/-- Exact Euclidean dot-product pairing on `[-1, 1]` between a primal edge expansion and a dual
nodal expansion. -/
theorem integral_edgeExpansion_mul_dualNodalExpansion {p : ℕ} {ξ : Fin (p + 1) → ℝ}
    (hξ : Function.Injective ξ) (α β : Fin p → ℝ) :
    ∫ x in (-1 : ℝ)..1,
        (∑ i : Fin p, α i * (edgePoly ξ i).eval x) *
          (∑ j : Fin p, β j * (dualNodalPoly ξ j).eval x) =
      α ⬝ᵥ β := by
  exact integral_expansion_mul_dualExpansion neg_one_lt_one (edgePoly_linearIndependent hξ) α β

/-- Metric-free discrete derivative pairing on `[-1, 1]`: the $L^2([-1, 1])$ inner product of the
continuous derivative of a primal nodal expansion with a dual nodal expansion reduces to the
topological coboundary pairing `(incidence1D p *ᵥ α) ⬝ᵥ β`. -/
theorem integral_derivative_nodalExpansion_mul_dualNodalExpansion {p : ℕ} {ξ : Fin (p + 1) → ℝ}
    (hξ : Function.Injective ξ) (α : Fin (p + 1) → ℝ) (β : Fin p → ℝ) :
    ∫ x in (-1 : ℝ)..1,
        (∑ i : Fin (p + 1), Polynomial.C (α i) * nodalPoly ξ i).derivative.eval x *
          (∑ j : Fin p, β j * (dualNodalPoly ξ j).eval x) =
      (incidence1D p *ᵥ α) ⬝ᵥ β := by
  rw [derivative_nodal_expansion hξ α]
  have heval : ∀ x : ℝ,
      (∑ i : Fin p, Polynomial.C ((incidence1D p *ᵥ α) i) * edgePoly ξ i).eval x =
        ∑ i : Fin p, (incidence1D p *ᵥ α) i * (edgePoly ξ i).eval x := fun x ↦ by
    simp [Polynomial.eval_finsetSum]
  simp_rw [heval]
  exact integral_edgeExpansion_mul_dualNodalExpansion hξ (incidence1D p *ᵥ α) β

/-- The $L^2([-1, 1])$ mass matrix of `dualEdgePoly ξ` equals `(nodalMass1D ξ)⁻¹`. -/
theorem polyMassMatrix_dualEdgePoly {p : ℕ} {ξ : Fin (p + 1) → ℝ} (hξ : Function.Injective ξ) :
    polyMassMatrix (-1) 1 (dualEdgePoly ξ) = (nodalMass1D ξ)⁻¹ := by
  exact polyMassMatrix_dualPoly neg_one_lt_one (nodalPoly_linearIndependent hξ)

/-- The $L^2([-1, 1])$ mass matrix of `dualNodalPoly ξ` equals `(edgeMass1D ξ)⁻¹`. -/
theorem polyMassMatrix_dualNodalPoly {p : ℕ} {ξ : Fin (p + 1) → ℝ} (hξ : Function.Injective ξ) :
    polyMassMatrix (-1) 1 (dualNodalPoly ξ) = (edgeMass1D ξ)⁻¹ := by
  exact polyMassMatrix_dualPoly neg_one_lt_one (edgePoly_linearIndependent hξ)

/-- Linear independence of the 1D algebraic dual edge polynomials `dualEdgePoly ξ`. -/
theorem linearIndependent_dualEdgePoly {p : ℕ} {ξ : Fin (p + 1) → ℝ}
    (hξ : Function.Injective ξ) :
    LinearIndependent ℝ (dualEdgePoly ξ) := by
  exact linearIndependent_dualPoly neg_one_lt_one (nodalPoly_linearIndependent hξ)

/-- Linear independence of the 1D algebraic dual nodal polynomials `dualNodalPoly ξ`. -/
theorem linearIndependent_dualNodalPoly {p : ℕ} {ξ : Fin (p + 1) → ℝ}
    (hξ : Function.Injective ξ) :
    LinearIndependent ℝ (dualNodalPoly ξ) := by
  exact linearIndependent_dualPoly neg_one_lt_one (edgePoly_linearIndependent hξ)

/-- `dualEdgePoly ξ` spans the same `(p + 1)`-dimensional polynomial subspace as `nodalPoly ξ`. -/
theorem span_dualEdgePoly_eq {p : ℕ} {ξ : Fin (p + 1) → ℝ} (hξ : Function.Injective ξ) :
    Submodule.span ℝ (Set.range (dualEdgePoly ξ)) =
      Submodule.span ℝ (Set.range (nodalPoly ξ)) := by
  exact span_dualPoly_eq neg_one_lt_one (nodalPoly_linearIndependent hξ)

/-- `dualNodalPoly ξ` spans the same `p`-dimensional polynomial subspace as `edgePoly ξ`. -/
theorem span_dualNodalPoly_eq {p : ℕ} {ξ : Fin (p + 1) → ℝ} (hξ : Function.Injective ξ) :
    Submodule.span ℝ (Set.range (dualNodalPoly ξ)) =
      Submodule.span ℝ (Set.range (edgePoly ξ)) := by
  exact span_dualPoly_eq neg_one_lt_one (edgePoly_linearIndependent hξ)

/-- Each 1D dual edge polynomial `dualEdgePoly ξ i` has natural degree at most `p`. -/
theorem natDegree_dualEdgePoly_le {p : ℕ} {ξ : Fin (p + 1) → ℝ}
    (hξ : Function.Injective ξ) (i : Fin (p + 1)) :
    (dualEdgePoly ξ i).natDegree ≤ p := by
  exact natDegree_dualPoly_le (-1) 1 (nodalPoly ξ) (nodalPoly_natDegree_le hξ) i

/-- Each 1D dual nodal polynomial `dualNodalPoly ξ i` has natural degree at most `p - 1`. -/
theorem natDegree_dualNodalPoly_le {p : ℕ} {ξ : Fin (p + 1) → ℝ}
    (hξ : Function.Injective ξ) (i : Fin p) :
    (dualNodalPoly ξ i).natDegree ≤ p - 1 := by
  exact natDegree_dualPoly_le (-1) 1 (edgePoly ξ) (edgePoly_natDegree_le hξ) i

/-! ### 4. Explicit Degree-$1$ Gauss–Lobatto–Legendre Benchmark Formulas -/

private lemma integral_quad_neg_one_one (c₀ c₁ c₂ : ℝ) :
    ∫ x in (-1 : ℝ)..1, (c₀ + c₁ * x + c₂ * x ^ 2) = 2 * c₀ + 2 / 3 * c₂ := by
  let Q : ℝ[X] := Polynomial.C c₀ * Polynomial.X +
    Polynomial.C (c₁ / 2) * Polynomial.X ^ 2 + Polynomial.C (c₂ / 3) * Polynomial.X ^ 3
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Q.eval t) (c₀ + c₁ * x + c₂ * x ^ 2) x := fun x _ ↦ by
    convert Q.hasDerivAt x using 1
    simp only [Q, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.derivative_X_pow, zero_mul, zero_add, mul_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.C_eq_natCast, Polynomial.eval_natCast]
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2)
      MeasureTheory.volume (-1) 1 := by
    have heq : (fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2) = fun x : ℝ ↦
        (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
          Polynomial.C c₂ * Polynomial.X ^ 2).eval x := by
      ext x; simp
    rw [heq]
    exact (poly_eval_continuous _).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow]
  ring

private lemma symmGLLNodes_one_apply_one : symmGLLNodes 1 1 = 1 :=
  symmGLLNodes_last (p := 1) le_rfl

private lemma nodalPoly_symmGLLNodes_one_zero :
    nodalPoly (symmGLLNodes 1) 0 = Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) := by
  let q : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)
  have hq_nat : q.natDegree ≤ 1 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le 1 Polynomial.X).trans (by simp)
    simpa [q] using h1
  have hq_deg : q.degree < ((1 + 1 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hq_nat))
  have hrep := nodalPoly_reproduce (injective_symmGLLNodes 1) q hq_deg
  rw [Fin.sum_univ_two, symmGLLNodes_zero 1, symmGLLNodes_one_apply_one] at hrep
  have he0 : q.eval (-1 : ℝ) = 1 := by simp [q]; norm_num
  have he1 : q.eval (1 : ℝ) = 0 := by simp [q]
  rw [he0, he1, map_one, one_mul, map_zero, zero_mul, add_zero] at hrep
  exact hrep

private lemma nodalPoly_symmGLLNodes_one_one :
    nodalPoly (symmGLLNodes 1) 1 = Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X) := by
  let q : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X)
  have hq_nat : q.natDegree ≤ 1 := Polynomial.natDegree_mul_le.trans (by simp)
  have hq_deg : q.degree < ((1 + 1 : ℕ) : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hq_nat))
  have hrep := nodalPoly_reproduce (injective_symmGLLNodes 1) q hq_deg
  rw [Fin.sum_univ_two, symmGLLNodes_zero 1, symmGLLNodes_one_apply_one] at hrep
  have he0 : q.eval (-1 : ℝ) = 0 := by simp [q]
  have he1 : q.eval (1 : ℝ) = 1 := by simp [q]; norm_num
  rw [he0, he1, map_zero, zero_mul, zero_add, map_one, one_mul] at hrep
  exact hrep

/-- Explicit degree-$1$ edge mass matrix on symmetric GLL nodes `[-1, 1]`: the unique entry of
`edgeMass1D (symmGLLNodes 1)` equals `1 / 2`. -/
theorem edgeMass1D_symmGLLNodes_one :
    edgeMass1D (symmGLLNodes 1) = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
  ext i j
  rw [edgeMass1D_apply, Matrix.of_apply]
  fin_cases i
  fin_cases j
  change ∫ x in (-1 : ℝ)..1,
      (edgePoly (symmGLLNodes 1) 0).eval x * (edgePoly (symmGLLNodes 1) 0).eval x = 1 / 2
  rw [symmGLLNodes_one_edgePoly]
  have hfun : (fun x : ℝ ↦ (Polynomial.C (1 / 2 : ℝ)).eval x *
      (Polynomial.C (1 / 2 : ℝ)).eval x) =
      fun x : ℝ ↦ (1 / 4 : ℝ) + 0 * x + 0 * x ^ 2 := by
    ext x
    simp
    norm_num
  rw [hfun, integral_quad_neg_one_one]
  norm_num

/-- Explicit degree-$1$ algebraic dual nodal polynomial on symmetric GLL nodes `[-1, 1]`:
`dualNodalPoly (symmGLLNodes 1) 0 = 1`. -/
theorem dualNodalPoly_symmGLLNodes_one :
    dualNodalPoly (symmGLLNodes 1) 0 = 1 := by
  set M := edgeMass1D (symmGLLNodes 1)
  have hdet : IsUnit M.det :=
    M.isUnit_iff_isUnit_det.mp (isUnit_edgeMass1D (injective_symmGLLNodes 1))
  have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv M hdet) 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hmul
  have hM00 : M 0 0 = 1 / 2 := by
    rw [show M = edgeMass1D (symmGLLNodes 1) from rfl, edgeMass1D_symmGLLNodes_one,
      Matrix.of_apply]
  rw [hM00] at hmul
  have hinv : M⁻¹ 0 0 = 2 := by linarith
  rw [dualNodalPoly_def, dualPoly_def, ← edgeMass1D_def, show edgeMass1D (symmGLLNodes 1) = M from
    rfl, Fin.sum_univ_one, hinv, symmGLLNodes_one_edgePoly, ← map_mul]
  norm_num

private lemma integral_half_one_add_mul (s₁ s₂ : ℝ) :
    ∫ x in (-1 : ℝ)..1,
        (Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.C s₁ * Polynomial.X)).eval x *
          (Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.C s₂ * Polynomial.X)).eval x =
      1 / 2 + s₁ * s₂ / 6 := by
  have hfun : (fun x : ℝ ↦
      (Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.C s₁ * Polynomial.X)).eval x *
        (Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.C s₂ * Polynomial.X)).eval x) =
      fun x : ℝ ↦ (1 / 4 : ℝ) + ((s₁ + s₂) / 4) * x + (s₁ * s₂ / 4) * x ^ 2 := by
    ext x; simp; ring
  rw [hfun, integral_quad_neg_one_one]
  ring

/-- Explicit degree-$1$ nodal mass matrix on symmetric GLL nodes `[-1, 1]`: diagonal entries are
`2 / 3` and off-diagonal entries are `1 / 3`. -/
theorem nodalMass1D_symmGLLNodes_one :
    nodalMass1D (symmGLLNodes 1) =
      Matrix.of fun i j ↦ if i = j then (2 / 3 : ℝ) else 1 / 3 := by
  have hl0 : nodalPoly (symmGLLNodes 1) 0 =
      Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.C (-1 : ℝ) * Polynomial.X) := by
    rw [nodalPoly_symmGLLNodes_one_zero]; simp [sub_eq_add_neg]
  have hl1 : nodalPoly (symmGLLNodes 1) 1 =
      Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.C (1 : ℝ) * Polynomial.X) := by
    rw [nodalPoly_symmGLLNodes_one_one]; simp
  ext i j
  rw [nodalMass1D_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, hl0, hl1, integral_half_one_add_mul] <;>
    norm_num

/-- Explicit degree-$1$ algebraic dual edge polynomials on symmetric GLL nodes `[-1, 1]`:
`ẽ_0(X) = (1 - 3 X) / 2` and `ẽ_1(X) = (1 + 3 X) / 2`. -/
theorem dualEdgePoly_symmGLLNodes_one :
    dualEdgePoly (symmGLLNodes 1) 0 =
        Polynomial.C (1 / 2 : ℝ) - Polynomial.C (3 / 2 : ℝ) * Polynomial.X ∧
      dualEdgePoly (symmGLLNodes 1) 1 =
        Polynomial.C (1 / 2 : ℝ) + Polynomial.C (3 / 2 : ℝ) * Polynomial.X := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else -1
  set N := nodalMass1D (symmGLLNodes 1)
  have hNB : N * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp [N, B, nodalMass1D_symmGLLNodes_one] <;>
      norm_num
  have hdet : IsUnit N.det :=
    N.isUnit_iff_isUnit_det.mp (isUnit_nodalMass1D (injective_symmGLLNodes 1))
  have hinv : N⁻¹ = B := by
    calc N⁻¹ = N⁻¹ * (N * B) := by rw [hNB, Matrix.mul_one]
      _ = B := Matrix.nonsing_inv_mul_cancel_left N B hdet
  have hB00 : B 0 0 = 2 := rfl
  have hB10 : B 1 0 = -1 := rfl
  have hB01 : B 0 1 = -1 := rfl
  have hB11 : B 1 1 = 2 := rfl
  constructor
  · rw [dualEdgePoly_def, dualPoly_def, ← nodalMass1D_def, show nodalMass1D (symmGLLNodes 1) = N
      from rfl, hinv, Fin.sum_univ_two, hB00, hB10, nodalPoly_symmGLLNodes_one_zero,
      nodalPoly_symmGLLNodes_one_one]
    ext n
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> norm_num
  · rw [dualEdgePoly_def, dualPoly_def, ← nodalMass1D_def, show nodalMass1D (symmGLLNodes 1) = N
      from rfl, hinv, Fin.sum_univ_two, hB01, hB11, nodalPoly_symmGLLNodes_one_zero,
      nodalPoly_symmGLLNodes_one_one]
    ext n
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> norm_num

end FiniteElement
