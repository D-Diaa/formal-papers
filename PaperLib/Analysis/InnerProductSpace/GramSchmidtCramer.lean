module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Gram–Schmidt Cramer Coordinates and Centered Covariance Projection

Closed-form determinantal expressions for orthogonal projection coordinates and unnormalized
Gram–Schmidt expansion coefficients in real inner product spaces and square-integrable probability
spaces.

Given a finite linearly independent family `v : ι → E` in a real inner product space `E`, orthogonal
decomposition normal equations `Matrix.gram ℝ v *ᵥ β = gramRHS v y` invert via Cramer's rule with
strictly positive Gram determinant `(Matrix.gram ℝ v).det > 0`. For an ordered family
`v : Fin (P + 1) → E` starting at an anchor vector `v 0`, subtracting the rank-one projection onto
`ℝ ∙ v 0` reduces intermediate unnormalized Gram–Schmidt coordinates
`⟪gramSchmidt ℝ v j, v l⟫_ℝ / ⟪gramSchmidt ℝ v j, gramSchmidt ℝ v j⟫_ℝ` (`0 < j < l`) to ratios of
`j × j` centered Gram determinants
`(reducedTriangleMatrix v j l).det / (reducedSquareMatrix v j).det`.

Specializing to `Lp ℝ 2 μ` on a probability space `(Ω, μ)` with unit constant anchor
`Φ 0 = Lp.const 2 μ 1` identifies the centered Gram entries with scalar covariances
`cov[Φ a, Φ b; μ]`, yielding the four-branch covariance-determinant coordinate formula used in
polynomial chaos and flow-driven spectral chaos mode transfer.

## Main declarations

- `PaperLib.InnerProductSpace.gramRHS`, `PaperLib.InnerProductSpace.gramRowMatrix`,
  `PaperLib.InnerProductSpace.gramCramerCoord`: normal-equation right-hand side, row-replaced Gram
  matrix, and Gram–Cramer coordinate in a real inner product space.
- `PaperLib.InnerProductSpace.det_gram_pos_of_linearIndependent`,
  `PaperLib.InnerProductSpace.gram_mulVec_eq_gramRHS`,
  `PaperLib.InnerProductSpace.eq_gramCramerCoord_of_gram_mulVec`,
  `PaperLib.InnerProductSpace.eq_gramCramerCoord_of_orth_decomp`: strict positivity of the Gram
  determinant and Cramer inversion of orthogonal decompositions.
- `PaperLib.InnerProductSpace.gramSchmidtCoord`, `PaperLib.InnerProductSpace.reducedGerm`,
  `PaperLib.InnerProductSpace.reducedSquareMatrix`,
  `PaperLib.InnerProductSpace.reducedTriangleMatrix`: unnormalized Gram–Schmidt coordinates,
  anchor-reduced germs, and reduced `j × j` Gram and numerator matrices.
- `PaperLib.InnerProductSpace.linearIndependent_reducedGerm`,
  `PaperLib.InnerProductSpace.det_reducedSquareMatrix_pos`,
  `PaperLib.InnerProductSpace.gramSchmidtCoord_of_pos_lt`,
  `PaperLib.InnerProductSpace.gramSchmidtCoord_eq_cramer`: linear independence of reduced germs,
  strict positivity of `det (reducedSquareMatrix v j)`, and the four-branch Gram–Schmidt Cramer
  formula.
- `PaperLib.InnerProductSpace.euclideanCramerWitness`,
  `PaperLib.InnerProductSpace.euclideanSingularWitness`: concrete `ℝ³` positive witness and
  collinear rank-drop sharpness witness showing linear independence cannot be omitted.
- `PaperLib.ProbabilityTheory.covSquareMatrix`, `PaperLib.ProbabilityTheory.covTriangleMatrix`,
  `PaperLib.ProbabilityTheory.covSquareMatrix_eq_reducedSquareMatrix`,
  `PaperLib.ProbabilityTheory.covTriangleMatrix_eq_reducedTriangleMatrix`,
  `PaperLib.ProbabilityTheory.det_covSquareMatrix_pos`,
  `PaperLib.ProbabilityTheory.lp_gramSchmidtCoord_eq_cov_cramer`: covariance Gram matrices on
  `Lp ℝ 2 μ`, identification with anchor-reduced Gram matrices under `Φ 0 = Lp.const 2 μ 1`,
  `1 × 1` and `2 × 2` determinant formulas, and the four-branch probability `L²` covariance Cramer
  theorem.
-/

public section

noncomputable section

open Finset InnerProductSpace Matrix MeasureTheory ProbabilityTheory Submodule
open scoped RealInnerProductSpace

namespace PaperLib.InnerProductSpace

section NormalEquations

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Right-hand side vector `i ↦ ⟪v i, y⟫` of the Gram normal equations for `v : ι → E` and target
vector `y : E`. -/
def gramRHS (v : ι → E) (y : E) : ι → ℝ :=
  fun i ↦ ⟪v i, y⟫

@[simp, grind =]
theorem gramRHS_apply (v : ι → E) (y : E) (i : ι) :
    gramRHS v y i = ⟪v i, y⟫ := by
  rfl

/-- Matrix obtained from `Matrix.gram ℝ v` by replacing row `i` with `gramRHS v y`. -/
def gramRowMatrix [DecidableEq ι] (v : ι → E) (y : E) (i : ι) : Matrix ι ι ℝ :=
  (Matrix.gram ℝ v).updateRow i (gramRHS v y)

@[simp, grind =]
theorem gramRowMatrix_apply_same [DecidableEq ι] (v : ι → E) (y : E) (i c : ι) :
    gramRowMatrix v y i i c = ⟪v c, y⟫ := by
  simp [gramRowMatrix]

theorem gramRowMatrix_apply_of_ne [DecidableEq ι] (v : ι → E) (y : E) {i r : ι} (hri : r ≠ i)
    (c : ι) :
    gramRowMatrix v y i r c = ⟪v r, v c⟫ := by
  simp [gramRowMatrix, hri]

/-- The Gram–Cramer coordinate `det (gramRowMatrix v y i) / det (Matrix.gram ℝ v)` of `y` along
`v i` (`def:gram-cramer-coord`). -/
def gramCramerCoord [Fintype ι] [DecidableEq ι] (v : ι → E) (y : E) (i : ι) : ℝ :=
  (gramRowMatrix v y i).det / (Matrix.gram ℝ v).det

theorem gramCramerCoord_def [Fintype ι] [DecidableEq ι] (v : ι → E) (y : E) (i : ι) :
    gramCramerCoord v y i = (gramRowMatrix v y i).det / (Matrix.gram ℝ v).det := by
  rfl

/-- If a finite family `v : ι → E` in a real inner product space is `ℝ`-linearly independent, then
its Gram matrix has strictly positive determinant (`prop:gram-normal-cramer`(i)). -/
theorem det_gram_pos_of_linearIndependent [Fintype ι] [DecidableEq ι] {v : ι → E}
    (hv : LinearIndependent ℝ v) :
    0 < (Matrix.gram ℝ v).det :=
  (Matrix.posDef_gram_of_linearIndependent hv).det_pos

/-- If `y = ∑ k, β k • v k + w` with `w` orthogonal to every `v i`, then `β` satisfies the normal
equations `Matrix.gram ℝ v *ᵥ β = gramRHS v y` (`prop:gram-normal-cramer`(ii)). -/
theorem gram_mulVec_eq_gramRHS [Fintype ι] {v : ι → E} {y w : E} {β : ι → ℝ}
    (hy : y = ∑ k, β k • v k + w) (hw : ∀ i, ⟪v i, w⟫ = 0) :
    Matrix.gram ℝ v *ᵥ β = gramRHS v y := by
  ext i
  rw [hy, gramRHS_apply, inner_add_right, hw i, add_zero, inner_sum]
  simp [Matrix.mulVec, dotProduct, inner_smul_right, mul_comm]

/-- For an `ℝ`-linearly independent family `v : ι → E`, any solution `β` of the normal equations
`Matrix.gram ℝ v *ᵥ β = gramRHS v y` satisfies `β i = gramCramerCoord v y i`
(`prop:gram-normal-cramer`(iii)). -/
theorem eq_gramCramerCoord_of_gram_mulVec [Fintype ι] [DecidableEq ι] {v : ι → E} {y : E}
    {β : ι → ℝ} (hv : LinearIndependent ℝ v) (hβ : Matrix.gram ℝ v *ᵥ β = gramRHS v y) (i : ι) :
    β i = gramCramerCoord v y i := by
  have hdet_pos : 0 < (Matrix.gram ℝ v).det := det_gram_pos_of_linearIndependent hv
  have hsymm : (Matrix.gram ℝ v)ᵀ = Matrix.gram ℝ v := by
    simpa using (Matrix.isHermitian_gram ℝ v).eq
  have hnum : (gramRowMatrix v y i).det = (Matrix.gram ℝ v).det * β i := by
    calc
      (gramRowMatrix v y i).det
          = Matrix.cramer (Matrix.gram ℝ v)ᵀ (gramRHS v y) i := by
            rw [gramRowMatrix, Matrix.cramer_transpose_apply]
      _ = Matrix.cramer (Matrix.gram ℝ v) (gramRHS v y) i := by rw [hsymm]
      _ = ((Matrix.gram ℝ v).adjugate *ᵥ (Matrix.gram ℝ v *ᵥ β)) i := by
            rw [← hβ, Matrix.cramer_eq_adjugate_mulVec]
      _ = (((Matrix.gram ℝ v).adjugate * Matrix.gram ℝ v) *ᵥ β) i := by
            rw [Matrix.mulVec_mulVec]
      _ = (Matrix.gram ℝ v).det * β i := by
            rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
              smul_eq_mul]
  rw [gramCramerCoord_def, hnum, mul_div_cancel_left₀ _ hdet_pos.ne']

/-- Orthogonal decomposition inversion via Cramer's rule: if `v` is `ℝ`-linearly independent and
`y = ∑ k, β k • v k + w` with `⟪v r, w⟫ = 0` for all `r`, then `β i = gramCramerCoord v y i`
(`prop:gram-normal-cramer`(iii)). -/
theorem eq_gramCramerCoord_of_orth_decomp [Fintype ι] [DecidableEq ι] {v : ι → E} {y w : E}
    {β : ι → ℝ} (hv : LinearIndependent ℝ v) (hy : y = ∑ k, β k • v k + w)
    (hw : ∀ r, ⟪v r, w⟫ = 0) (i : ι) :
    β i = gramCramerCoord v y i :=
  eq_gramCramerCoord_of_gram_mulVec hv (gram_mulVec_eq_gramRHS hy hw) i

end NormalEquations

section AnchorReduction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : ℕ}

/-- Unnormalized Gram–Schmidt coordinate
`⟪gramSchmidt ℝ v j, y⟫ / ⟪gramSchmidt ℝ v j, gramSchmidt ℝ v j⟫` of `y : E` along the `j`-th
orthogonalized vector (`def:gs-coord-reduced-germ`(i)). -/
def gramSchmidtCoord (v : Fin (P + 1) → E) (j : Fin (P + 1)) (y : E) : ℝ :=
  ⟪gramSchmidt ℝ v j, y⟫ / ⟪gramSchmidt ℝ v j, gramSchmidt ℝ v j⟫

theorem gramSchmidtCoord_def (v : Fin (P + 1) → E) (j : Fin (P + 1)) (y : E) :
    gramSchmidtCoord v j y =
      ⟪gramSchmidt ℝ v j, y⟫ / ⟪gramSchmidt ℝ v j, gramSchmidt ℝ v j⟫ := by
  rfl

/-- Strict positivity of `⟪gramSchmidt ℝ v j, gramSchmidt ℝ v j⟫` for a linearly independent family
(`lem:gs-reduced-germs`(i)). -/
theorem gramSchmidt_inner_self_pos {v : Fin (P + 1) → E} (hv : LinearIndependent ℝ v)
    (j : Fin (P + 1)) :
    0 < ⟪gramSchmidt ℝ v j, gramSchmidt ℝ v j⟫ :=
  real_inner_self_pos.mpr (gramSchmidt_ne_zero j hv)

/-- Kronecker delta property of `gramSchmidtCoord` on the Gram–Schmidt vectors themselves
(`lem:gs-reduced-germs`(i)). -/
theorem gramSchmidtCoord_gramSchmidt {v : Fin (P + 1) → E} (hv : LinearIndependent ℝ v)
    (j k : Fin (P + 1)) :
    gramSchmidtCoord v j (gramSchmidt ℝ v k) = if j = k then 1 else 0 := by
  split_ifs with hjk
  · subst hjk
    exact div_self (gramSchmidt_inner_self_pos hv j).ne'
  · rw [gramSchmidtCoord_def, gramSchmidt_orthogonal ℝ v hjk, zero_div]

/-- Initial Gram–Schmidt coordinate `gramSchmidtCoord v 0 y = ⟪v 0, y⟫ / ⟪v 0, v 0⟫`
(`lem:gs-reduced-germs`(ii)). -/
@[simp, grind =]
theorem gramSchmidtCoord_zero_apply (v : Fin (P + 1) → E) (y : E) :
    gramSchmidtCoord v 0 y = ⟪v 0, y⟫ / ⟪v 0, v 0⟫ := by
  have hbot : (0 : Fin (P + 1)) = ⊥ := rfl
  rw [gramSchmidtCoord_def, hbot, gramSchmidt_bot]

/-- Diagonal Gram–Schmidt coordinate `gramSchmidtCoord v l (v l) = 1` under linear independence
(`lem:gs-reduced-germs`(ii)). -/
theorem gramSchmidtCoord_self {v : Fin (P + 1) → E} (hv : LinearIndependent ℝ v)
    (l : Fin (P + 1)) :
    gramSchmidtCoord v l (v l) = 1 := by
  have hinner : ⟪gramSchmidt ℝ v l, v l⟫ = ⟪gramSchmidt ℝ v l, gramSchmidt ℝ v l⟫ := by
    conv_lhs => rw [gramSchmidt_def'' ℝ v l]
    rw [inner_add_right, inner_sum]
    convert add_zero ⟪gramSchmidt ℝ v l, gramSchmidt ℝ v l⟫
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [inner_smul_right, gramSchmidt_orthogonal ℝ v (Finset.mem_Iio.mp hi).ne', mul_zero]
  rw [gramSchmidtCoord_def, hinner, div_self (gramSchmidt_inner_self_pos hv l).ne']

/-- Strict upper-triangular vanishing `gramSchmidtCoord v j (v l) = 0` for `l < j`
(`lem:gs-reduced-germs`(ii)). -/
theorem gramSchmidtCoord_of_lt (v : Fin (P + 1) → E) {j l : Fin (P + 1)} (hlj : l < j) :
    gramSchmidtCoord v j (v l) = 0 := by
  rw [gramSchmidtCoord_def, gramSchmidt_inv_triangular ℝ v hlj, zero_div]

/-- Every vector `y ∈ span ℝ (Set.range v)` expands as
`∑ k, gramSchmidtCoord v k y • gramSchmidt ℝ v k` when `v` is linearly independent
(`lem:gs-reduced-germs`(ii)). -/
theorem sum_gramSchmidtCoord_smul_eq {v : Fin (P + 1) → E} (hv : LinearIndependent ℝ v) {y : E}
    (hy : y ∈ span ℝ (Set.range v)) :
    ∑ k : Fin (P + 1), gramSchmidtCoord v k y • gramSchmidt ℝ v k = y := by
  rw [← span_gramSchmidt ℝ v, mem_span_range_iff_exists_fun] at hy
  rcases hy with ⟨c, rfl⟩
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  suffices gramSchmidtCoord v k (∑ i, c i • gramSchmidt ℝ v i) = c k by rw [this]
  rw [gramSchmidtCoord_def, inner_sum]
  have hsum :
      ∑ i : Fin (P + 1), ⟪gramSchmidt ℝ v k, c i • gramSchmidt ℝ v i⟫ =
        c k * ⟪gramSchmidt ℝ v k, gramSchmidt ℝ v k⟫ := by
    rw [Finset.sum_eq_single k]
    · rw [inner_smul_right]
    · intro i _ hik
      rw [inner_smul_right, gramSchmidt_orthogonal ℝ v hik.symm, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hsum, mul_div_cancel_right₀ _ (gramSchmidt_inner_self_pos hv k).ne']

/-- Triangular Gram–Schmidt expansion
`v l = ∑ k ∈ Finset.Iic l, gramSchmidtCoord v k (v l) • gramSchmidt ℝ v k` under linear
independence (`lem:gs-reduced-germs`(ii)). -/
theorem sum_gramSchmidtCoord_smul_self {v : Fin (P + 1) → E} (hv : LinearIndependent ℝ v)
    (l : Fin (P + 1)) :
    ∑ k ∈ Finset.Iic l, gramSchmidtCoord v k (v l) • gramSchmidt ℝ v k = v l := by
  conv_rhs => rw [← sum_gramSchmidtCoord_smul_eq hv (subset_span ⟨l, rfl⟩)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hkl
  have hlk : l < k := not_le.mp (by simpa using hkl)
  rw [gramSchmidtCoord_of_lt v hlk, zero_smul]

/-- Anchor-reduced germ `ṽ k = v k - (⟪v 0, v k⟫ / ⟪v 0, v 0⟫) • v 0` obtained by subtracting the
rank-one projection onto `v 0` (`def:gs-coord-reduced-germ`(ii)). -/
def reducedGerm (v : Fin (P + 1) → E) (k : Fin (P + 1)) : E :=
  v k - (⟪v 0, v k⟫ / ⟪v 0, v 0⟫) • v 0

theorem reducedGerm_def (v : Fin (P + 1) → E) (k : Fin (P + 1)) :
    reducedGerm v k = v k - (⟪v 0, v k⟫ / ⟪v 0, v 0⟫) • v 0 := by
  rfl

@[simp, grind =]
theorem reducedGerm_zero (v : Fin (P + 1) → E) :
    reducedGerm v 0 = 0 := by
  by_cases hv0 : v 0 = 0
  · simp [reducedGerm, hv0]
  · have hpos : ⟪v 0, v 0⟫ ≠ 0 := inner_self_ne_zero.mpr hv0
    rw [reducedGerm_def, div_self hpos, one_smul, sub_self]

/-- Every anchor-reduced germ is orthogonal to `v 0` (`lem:gs-reduced-germs`(iii)). -/
theorem inner_zero_reducedGerm (v : Fin (P + 1) → E) (k : Fin (P + 1)) :
    ⟪v 0, reducedGerm v k⟫ = 0 := by
  by_cases hv0 : v 0 = 0
  · simp [hv0]
  · have hpos : ⟪v 0, v 0⟫ ≠ 0 := inner_self_ne_zero.mpr hv0
    rw [reducedGerm_def, inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hpos, sub_self]

/-- Shifted index `(r : Fin j.val) ↦ (r + 1 : Fin (P + 1))` enumerating `{1, …, j}`. -/
def reducedIdx {j : Fin (P + 1)} (r : Fin j.val) : Fin (P + 1) :=
  ⟨r.val + 1, by omega⟩

@[simp, grind =]
theorem val_reducedIdx {j : Fin (P + 1)} (r : Fin j.val) :
    (reducedIdx r).val = r.val + 1 := by
  rfl

theorem reducedIdx_ne_zero {j : Fin (P + 1)} (r : Fin j.val) :
    reducedIdx r ≠ 0 := by
  intro h
  have hval := congrArg Fin.val h
  simp at hval

theorem reducedIdx_injective {j : Fin (P + 1)} :
    Function.Injective (reducedIdx (j := j)) := by
  intro r s h
  have hval := congrArg Fin.val h
  simp only [val_reducedIdx, add_left_inj] at hval
  exact Fin.ext hval

/-- Family of anchor-reduced germs `r ↦ ṽ_{r+1}` for `r : Fin j.val`. -/
def reducedGermFamily (v : Fin (P + 1) → E) (j : Fin (P + 1)) : Fin j.val → E :=
  fun r ↦ reducedGerm v (reducedIdx r)

/-- Reduced `j × j` Gram matrix `□_j(v)_{r, s} = ⟪ṽ_{r+1}, ṽ_{s+1}⟫`
(`def:gs-coord-reduced-germ`(iii)). -/
def reducedSquareMatrix (v : Fin (P + 1) → E) (j : Fin (P + 1)) :
    Matrix (Fin j.val) (Fin j.val) ℝ :=
  Matrix.gram ℝ (reducedGermFamily v j)

@[simp, grind =]
theorem reducedSquareMatrix_apply (v : Fin (P + 1) → E) (j : Fin (P + 1)) (r s : Fin j.val) :
    reducedSquareMatrix v j r s = ⟪reducedGerm v (reducedIdx r), reducedGerm v (reducedIdx s)⟫ := by
  rfl

/-- Reduced `j × j` numerator matrix `△_j(v, l)` obtained from `□_j(v)` by replacing its final row
`r = j - 1` with `s ↦ ⟪ṽ_{s+1}, ṽ_l⟫` (`def:gs-coord-reduced-germ`(iii)). -/
def reducedTriangleMatrix (v : Fin (P + 1) → E) (j l : Fin (P + 1)) :
    Matrix (Fin j.val) (Fin j.val) ℝ :=
  Matrix.of fun r s ↦
    if r.val + 1 = j.val then
      ⟪reducedGerm v (reducedIdx s), reducedGerm v l⟫
    else
      ⟪reducedGerm v (reducedIdx r), reducedGerm v (reducedIdx s)⟫

theorem reducedTriangleMatrix_eq_gramRowMatrix (v : Fin (P + 1) → E) {j : Fin (P + 1)}
    (hj : 0 < j.val) (l : Fin (P + 1)) :
    reducedTriangleMatrix v j l =
      gramRowMatrix (reducedGermFamily v j) (reducedGerm v l)
        ⟨j.val - 1, Nat.sub_lt hj Nat.one_pos⟩ := by
  ext r s
  by_cases hr : r.val + 1 = j.val
  · have hreq : r = ⟨j.val - 1, Nat.sub_lt hj Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
    subst hreq
    simp [reducedTriangleMatrix, gramRowMatrix, reducedGermFamily, hr]
  · have hrne : r ≠ ⟨j.val - 1, Nat.sub_lt hj Nat.one_pos⟩ := by
      intro h
      rw [h] at hr
      exact hr (Nat.sub_add_cancel hj)
    simp [reducedTriangleMatrix, gramRowMatrix, reducedGermFamily, hr, hrne]

/-- Linear independence of `v` implies linear independence of the anchor-reduced germs
`(ṽ_1, …, ṽ_j)` (`lem:gs-reduced-germs`(iv)). -/
theorem linearIndependent_reducedGerm {v : Fin (P + 1) → E} (hv : LinearIndependent ℝ v)
    (j : Fin (P + 1)) :
    LinearIndependent ℝ (reducedGermFamily v j) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  let g : Fin (P + 1) →₀ ℝ :=
    (∑ s : Fin j.val, Finsupp.single (reducedIdx s) (c s)) -
      Finsupp.single 0 (∑ s : Fin j.val, c s * (⟪v 0, v (reducedIdx s)⟫ / ⟪v 0, v 0⟫))
  have hg : Finsupp.linearCombination ℝ v g = 0 := by
    simp only [g, map_sub, map_sum, Finsupp.linearCombination_single, Finset.sum_smul, mul_smul]
    rw [sub_eq_zero]
    have hc' :
        ∑ s : Fin j.val, c s • v (reducedIdx s) -
          ∑ s : Fin j.val, c s • ((⟪v 0, v (reducedIdx s)⟫ / ⟪v 0, v 0⟫) • v 0) = 0 := by
      simpa [reducedGermFamily, reducedGerm, smul_sub, Finset.sum_sub_distrib] using hc
    exact sub_eq_zero.mp hc'
  have hg0 : g = 0 := linearIndependent_iff.mp hv g hg
  have hgr : Finsupp.lapply (R := ℝ) (reducedIdx r) g = 0 := by simp [hg0]
  simp only [g, map_sub, map_sum, Finsupp.lapply_apply] at hgr
  have h0 :
      (Finsupp.single (0 : Fin (P + 1))
        (∑ s : Fin j.val, c s * (⟪v 0, v (reducedIdx s)⟫ / ⟪v 0, v 0⟫))) (reducedIdx r) = 0 :=
    Finsupp.single_eq_of_ne' (reducedIdx_ne_zero r).symm
  rw [h0, sub_zero, Finset.sum_eq_single r] at hgr
  · simpa using hgr
  · intro s _ hsr
    exact Finsupp.single_eq_of_ne' fun h ↦ hsr (reducedIdx_injective h)
  · intro hr
    exact absurd (Finset.mem_univ r) hr

/-- Strict positivity of `det (reducedSquareMatrix v j)` for any linearly independent family `v`
(`lem:gs-reduced-germs`(iv)). -/
theorem det_reducedSquareMatrix_pos {v : Fin (P + 1) → E} (hv : LinearIndependent ℝ v)
    (j : Fin (P + 1)) :
    0 < (reducedSquareMatrix v j).det :=
  det_gram_pos_of_linearIndependent (linearIndependent_reducedGerm hv j)

private lemma gramSchmidt_eq_sum_reducedGerm (v : Fin (P + 1) → E) {j : Fin (P + 1)} :
    ∀ k : Fin (P + 1), 0 < k.val → k ≤ j →
      ∃ α : Fin j.val → ℝ,
        gramSchmidt ℝ v k = ∑ s : Fin j.val, α s • reducedGermFamily v j s ∧
        ∀ s : Fin j.val, k.val ≤ s.val + 1 → α s = if s.val + 1 = k.val then 1 else 0 := by
  intro k
  apply wellFounded_lt.induction
    (C := fun k : Fin (P + 1) ↦ 0 < k.val → k ≤ j →
      ∃ α : Fin j.val → ℝ,
        gramSchmidt ℝ v k = ∑ s : Fin j.val, α s • reducedGermFamily v j s ∧
        ∀ s : Fin j.val, k.val ≤ s.val + 1 → α s = if s.val + 1 = k.val then 1 else 0) k
  intro k ih hk0 hkj
  have hgs :
      gramSchmidt ℝ v k =
        reducedGerm v k -
          ∑ m ∈ (Finset.Iio k).erase 0, gramSchmidtCoord v m (v k) • gramSchmidt ℝ v m := by
    have hdef := gramSchmidt_def'' ℝ v k
    have hnorm :
        ∑ i ∈ Finset.Iio k,
          (⟪gramSchmidt ℝ v i, v k⟫ / (RCLike.ofReal ‖gramSchmidt ℝ v i‖ : ℝ) ^ 2) •
            gramSchmidt ℝ v i =
        ∑ i ∈ Finset.Iio k, gramSchmidtCoord v i (v k) • gramSchmidt ℝ v i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [gramSchmidtCoord_def]
    rw [hnorm] at hdef
    have hmem0 : (0 : Fin (P + 1)) ∈ Finset.Iio k := Finset.mem_Iio.mpr hk0
    rw [← Finset.insert_erase hmem0, Finset.sum_insert (Finset.notMem_erase 0 _)] at hdef
    have hbot : gramSchmidt ℝ v 0 = v 0 := gramSchmidt_bot ℝ v
    rw [gramSchmidtCoord_zero_apply, hbot] at hdef
    calc
      gramSchmidt ℝ v k
          = v k - ((⟪v 0, v k⟫ / ⟪v 0, v 0⟫) • v 0 +
              ∑ m ∈ (Finset.Iio k).erase 0, gramSchmidtCoord v m (v k) • gramSchmidt ℝ v m) :=
            eq_sub_of_add_eq hdef.symm
      _ = reducedGerm v k -
            ∑ m ∈ (Finset.Iio k).erase 0, gramSchmidtCoord v m (v k) • gramSchmidt ℝ v m := by
            rw [reducedGerm_def, sub_add_eq_sub_sub]
  let idxK : Fin j.val := ⟨k.val - 1, by omega⟩
  have hredK :
      reducedGerm v k =
        ∑ s : Fin j.val, (if s = idxK then (1 : ℝ) else 0) • reducedGermFamily v j s := by
    rw [Finset.sum_eq_single idxK]
    · simp only [↓reduceIte, one_smul, reducedGermFamily]
      congr 1
      ext
      simp [idxK]
      omega
    · intro s _ hs
      simp [hs]
    · intro hmem
      exact absurd (Finset.mem_univ idxK) hmem
  choose αF hα_eq hα_tri using fun (m : {m // m ∈ (Finset.Iio k).erase 0}) ↦
    ih m.1 (Finset.mem_Iio.mp (Finset.mem_of_mem_erase m.2))
      (Nat.pos_of_ne_zero fun h0 ↦ (Finset.ne_of_mem_erase m.2) (Fin.ext h0))
      ((Finset.mem_Iio.mp (Finset.mem_of_mem_erase m.2)).le.trans hkj)
  let α : Fin j.val → ℝ := fun s ↦
    (if s = idxK then 1 else 0) -
      ∑ m : {m // m ∈ (Finset.Iio k).erase 0}, gramSchmidtCoord v m.1 (v k) * αF m s
  refine ⟨α, ?_, ?_⟩
  · rw [hgs, hredK, ← Finset.sum_attach ((Finset.Iio k).erase 0)]
    have hsub :
        ∑ m ∈ ((Finset.Iio k).erase 0).attach,
            gramSchmidtCoord v m.1 (v k) • gramSchmidt ℝ v m.1 =
          ∑ s : Fin j.val,
            (∑ m : {m // m ∈ (Finset.Iio k).erase 0},
              gramSchmidtCoord v m.1 (v k) * αF m s) • reducedGermFamily v j s := by
      simp_rw [Finset.univ_eq_attach]
      calc
        ∑ m ∈ ((Finset.Iio k).erase 0).attach,
            gramSchmidtCoord v m.1 (v k) • gramSchmidt ℝ v m.1
            = ∑ m ∈ ((Finset.Iio k).erase 0).attach,
                ∑ s : Fin j.val,
                  (gramSchmidtCoord v m.1 (v k) * αF m s) • reducedGermFamily v j s := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [hα_eq m, Finset.smul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [mul_smul]
        _ = ∑ s : Fin j.val,
              (∑ m ∈ ((Finset.Iio k).erase 0).attach,
                gramSchmidtCoord v m.1 (v k) * αF m s) • reducedGermFamily v j s := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.sum_smul]
    rw [hsub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [α, sub_smul]
  · intro s hks
    have hsum0 :
        ∑ m : {m // m ∈ (Finset.Iio k).erase 0}, gramSchmidtCoord v m.1 (v k) * αF m s = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hmk : m.1 < k := Finset.mem_Iio.mp (Finset.mem_of_mem_erase m.2)
      have hms : m.1.val < s.val + 1 := Nat.lt_of_lt_of_le hmk hks
      have hne : s.val + 1 ≠ m.1.val := Nat.ne_of_gt hms
      rw [hα_tri m s hms.le]
      simp [hne]
    simp only [α, hsum0, sub_zero]
    by_cases hsk : s.val + 1 = k.val
    · have hsidx : s = idxK := Fin.ext (by dsimp [idxK]; omega)
      have hidx : idxK.val + 1 = k.val := Nat.sub_add_cancel hk0
      simp only [hsidx, hidx, ↓reduceIte]
    · have hsidx : s ≠ idxK := by
        intro h
        apply hsk
        rw [h]
        exact Nat.sub_add_cancel hk0
      simp only [hsk, hsidx, ↓reduceIte]

/-- Intermediate Gram–Schmidt Cramer formula: for `0 < j < l` and linearly independent `v`,
`gramSchmidtCoord v j (v l) = det (reducedTriangleMatrix v j l) / det (reducedSquareMatrix v j)`
(`thm:gs-four-branch-cramer`(ii)). -/
theorem gramSchmidtCoord_of_pos_lt {v : Fin (P + 1) → E} (hv : LinearIndependent ℝ v)
    {j l : Fin (P + 1)} (hj : 0 < j.val) (hjl : j < l) :
    gramSchmidtCoord v j (v l) =
      (reducedTriangleMatrix v j l).det / (reducedSquareMatrix v j).det := by
  let S₁ : Finset (Fin (P + 1)) := (Finset.Iic j).erase 0
  let S₂ : Finset (Fin (P + 1)) := Finset.Ioc j l
  have hexp :
      reducedGerm v l =
        (∑ k ∈ S₁, gramSchmidtCoord v k (v l) • gramSchmidt ℝ v k) +
          ∑ k ∈ S₂, gramSchmidtCoord v k (v l) • gramSchmidt ℝ v k := by
    have hvl := (sum_gramSchmidtCoord_smul_self hv l).symm
    have hpart : Finset.Iic l = insert 0 (S₁ ∪ S₂) := by
      ext k
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_union, S₁, S₂, Finset.mem_erase,
        Finset.mem_Ioc]
      constructor
      · intro hkl
        by_cases hk0 : k = 0
        · exact Or.inl hk0
        · by_cases hkj : k ≤ j
          · exact Or.inr (Or.inl ⟨hk0, hkj⟩)
          · exact Or.inr (Or.inr ⟨not_le.mp hkj, hkl⟩)
      · rintro (rfl | ⟨_, hkj⟩ | ⟨_, hkl⟩)
        · exact Fin.zero_le l
        · exact hkj.trans hjl.le
        · exact hkl
    have hdisj0 : (0 : Fin (P + 1)) ∉ S₁ ∪ S₂ := by
      simp only [Finset.mem_union, S₁, S₂, Finset.mem_erase, Finset.mem_Ioc, not_or, not_and]
      exact ⟨fun h ↦ absurd rfl h, fun h0j _ ↦ (Nat.not_lt_zero j.val) h0j⟩
    have hdisj12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      exact absurd (Finset.mem_Iic.mp (Finset.mem_of_mem_erase hk1))
        (not_le.mpr (Finset.mem_Ioc.mp hk2).1)
    rw [hpart, Finset.sum_insert hdisj0, Finset.sum_union hdisj12] at hvl
    have hbot : gramSchmidt ℝ v 0 = v 0 := gramSchmidt_bot ℝ v
    rw [gramSchmidtCoord_zero_apply, hbot] at hvl
    rw [reducedGerm_def]
    nth_rw 1 [hvl]
    abel
  choose αF hα_eq hα_tri using fun (k : {k // k ∈ S₁}) ↦
    gramSchmidt_eq_sum_reducedGerm v k.1
      (Nat.pos_of_ne_zero fun h0 ↦ (Finset.ne_of_mem_erase k.2) (Fin.ext h0))
      (Finset.mem_Iic.mp (Finset.mem_of_mem_erase k.2))
  let β : Fin j.val → ℝ := fun s ↦
    ∑ k : {k // k ∈ S₁}, gramSchmidtCoord v k.1 (v l) * αF k s
  have hS1 :
      ∑ k ∈ S₁, gramSchmidtCoord v k (v l) • gramSchmidt ℝ v k =
        ∑ s : Fin j.val, β s • reducedGermFamily v j s := by
    rw [← Finset.sum_attach S₁]
    calc
      ∑ k ∈ S₁.attach, gramSchmidtCoord v k.1 (v l) • gramSchmidt ℝ v k.1
          = ∑ k ∈ S₁.attach,
              ∑ s : Fin j.val,
                (gramSchmidtCoord v k.1 (v l) * αF k s) • reducedGermFamily v j s := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hα_eq k, Finset.smul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [mul_smul]
      _ = ∑ s : Fin j.val, β s • reducedGermFamily v j s := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp [β, Finset.sum_smul]
  let idxLast : Fin j.val := ⟨j.val - 1, Nat.sub_lt hj Nat.one_pos⟩
  have hβ_last : β idxLast = gramSchmidtCoord v j (v l) := by
    have hj_mem : j ∈ S₁ := Finset.mem_erase.mpr ⟨Fin.ne_of_gt hj, Finset.mem_Iic.mpr le_rfl⟩
    let jSub : {k // k ∈ S₁} := ⟨j, hj_mem⟩
    simp only [β]
    rw [Finset.sum_eq_single jSub]
    · have hlast : j.val ≤ idxLast.val + 1 := by
        simp [idxLast]
        omega
      have heq : idxLast.val + 1 = j.val := by
        simp [idxLast]
        omega
      rw [hα_tri jSub idxLast hlast]
      simp [jSub, heq]
    · intro k _ hkj
      have hk_le : k.1 ≤ j := Finset.mem_Iic.mp (Finset.mem_of_mem_erase k.2)
      have hk_ne : k.1 ≠ j := fun h ↦ hkj (Subtype.ext h)
      have hlt : k.1 < j := lt_of_le_of_ne hk_le hk_ne
      have hk_lt : k.1.val < idxLast.val + 1 := by
        have hlt' : k.1.val < j.val := hlt
        simp [idxLast]
        omega
      have hne : idxLast.val + 1 ≠ k.1.val := Nat.ne_of_gt hk_lt
      rw [hα_tri k idxLast hk_lt.le]
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ jSub) hmem
  have horth :
      ∀ r : Fin j.val,
        ⟪reducedGermFamily v j r,
          ∑ k ∈ S₂, gramSchmidtCoord v k (v l) • gramSchmidt ℝ v k⟫ = 0 := by
    intro r
    rw [inner_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hjk : j < k := (Finset.mem_Ioc.mp hk).1
    have hrk : reducedIdx r < k := by
      change r.val + 1 < k.val
      have hrj : r.val < j.val := r.isLt
      have hjk' : j.val < k.val := hjk
      omega
    have h0k : (0 : Fin (P + 1)) < k := lt_trans hj hjk
    rw [inner_smul_right, reducedGermFamily, reducedGerm_def, inner_sub_left, inner_smul_left]
    have h1 : ⟪v (reducedIdx r), gramSchmidt ℝ v k⟫ = 0 := by
      rw [real_inner_comm]
      exact gramSchmidt_inv_triangular ℝ v hrk
    have h2 : ⟪v 0, gramSchmidt ℝ v k⟫ = 0 := by
      rw [real_inner_comm]
      exact gramSchmidt_inv_triangular ℝ v h0k
    simp [h1, h2]
  rw [hS1] at hexp
  have hcramer := eq_gramCramerCoord_of_orth_decomp (linearIndependent_reducedGerm hv j) hexp horth
    idxLast
  rw [hβ_last, gramCramerCoord_def, ← reducedTriangleMatrix_eq_gramRowMatrix v hj l] at hcramer
  exact hcramer

/-- **Four-Branch Gram–Schmidt Cramer Formula** (`thm:gs-four-branch-cramer`): for an `ℝ`-linearly
independent family `v : Fin (P + 1) → E`, the unnormalized Gram–Schmidt coordinates
`gramSchmidtCoord v j (v l)` satisfy all four branches `(j = 0, 0 < j < l, j = l, l < j)`. -/
theorem gramSchmidtCoord_eq_cramer {v : Fin (P + 1) → E} (hv : LinearIndependent ℝ v)
    (j l : Fin (P + 1)) :
    gramSchmidtCoord v j (v l) =
      if j = 0 then
        ⟪v 0, v l⟫ / ⟪v 0, v 0⟫
      else if j < l then
        (reducedTriangleMatrix v j l).det / (reducedSquareMatrix v j).det
      else if j = l then
        1
      else
        0 := by
  split_ifs with hj0 hjl hjeql
  · subst hj0
    exact gramSchmidtCoord_zero_apply v (v l)
  · have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
    exact gramSchmidtCoord_of_pos_lt hv hjpos hjl
  · subst hjeql
    exact gramSchmidtCoord_self hv j
  · have hlj : l < j := lt_of_le_of_ne (not_lt.mp hjl) (Ne.symm hjeql)
    exact gramSchmidtCoord_of_lt v hlj

end AnchorReduction

section Witnesses

/-- Concrete linearly independent family in `ℝ³` witnessing non-trivial Gram–Schmidt Cramer
projection (`prop:gs-cramer-witnesses`(i)): `v_0 = (1, 0, 0)`, `v_1 = (1, 1, 0)`,
`v_2 = (1, 2, 1)`. -/
def euclideanCramerWitness : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => !₂[1, 0, 0]
  | 1 => !₂[1, 1, 0]
  | 2 => !₂[1, 2, 1]

/-- Linear independence and explicit Cramer coordinate evaluation `gramSchmidtCoord v 1 (v 2) = 2`
for `euclideanCramerWitness` (`prop:gs-cramer-witnesses`(i)). -/
theorem euclideanCramerWitness_cramer :
    LinearIndependent ℝ euclideanCramerWitness ∧
      (reducedSquareMatrix euclideanCramerWitness 1).det = 1 ∧
      (reducedTriangleMatrix euclideanCramerWitness 1 2).det = 2 ∧
      gramSchmidtCoord euclideanCramerWitness 1 (euclideanCramerWitness 2) = 2 := by
  have hli : LinearIndependent ℝ euclideanCramerWitness := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0) hc
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 1) hc
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 2) hc
    simp [Fin.sum_univ_three, euclideanCramerWitness] at h0 h1 h2
    intro i
    fin_cases i <;> dsimp <;> linarith
  have hv00 : ⟪euclideanCramerWitness 0, euclideanCramerWitness 0⟫ = 1 := by
    rw [PiLp.inner_apply]
    norm_num [Fin.sum_univ_three, euclideanCramerWitness]
  have hv01 : ⟪euclideanCramerWitness 0, euclideanCramerWitness 1⟫ = 1 := by
    rw [PiLp.inner_apply]
    norm_num [Fin.sum_univ_three, euclideanCramerWitness]
  have hv02 : ⟪euclideanCramerWitness 0, euclideanCramerWitness 2⟫ = 1 := by
    rw [PiLp.inner_apply]
    norm_num [Fin.sum_univ_three, euclideanCramerWitness]
  have hred11 :
      ⟪reducedGerm euclideanCramerWitness 1, reducedGerm euclideanCramerWitness 1⟫ = 1 := by
    rw [reducedGerm_def, hv00, hv01, div_one, one_smul, PiLp.inner_apply]
    norm_num [Fin.sum_univ_three, euclideanCramerWitness]
  have hred12 :
      ⟪reducedGerm euclideanCramerWitness 1, reducedGerm euclideanCramerWitness 2⟫ = 2 := by
    rw [reducedGerm_def, reducedGerm_def, hv00, hv01, hv02, div_one, one_smul, PiLp.inner_apply]
    norm_num [Fin.sum_univ_three, euclideanCramerWitness]
  let e1 : Fin (1 : Fin 3).val ≃ Fin 1 := Equiv.refl (Fin 1)
  have hsq : (reducedSquareMatrix euclideanCramerWitness 1).det = 1 := by
    rw [← Matrix.det_reindex_self e1, Matrix.det_fin_one]
    exact hred11
  have htri : (reducedTriangleMatrix euclideanCramerWitness 1 2).det = 2 := by
    rw [← Matrix.det_reindex_self e1, Matrix.det_fin_one]
    simpa [e1, reducedTriangleMatrix, reducedIdx] using hred12
  refine ⟨hli, hsq, htri, ?_⟩
  rw [gramSchmidtCoord_of_pos_lt hli (by decide) (by decide), htri, hsq, div_one]

/-- Collinear family in `ℝ³` (`w_0 = (1, 0, 0)`, `w_1 = (2, 0, 0)`, `w_2 = (0, 1, 0)`) showing
that omitting linear independence causes `det (reducedSquareMatrix w 1) = 0`
(`prop:gs-cramer-witnesses`(ii)). -/
def euclideanSingularWitness : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => !₂[1, 0, 0]
  | 1 => !₂[2, 0, 0]
  | 2 => !₂[0, 1, 0]

/-- Sharpness of linear independence: `euclideanSingularWitness` is linearly dependent and has
vanishing reduced Gram determinant `det (reducedSquareMatrix w 1) = 0`
(`prop:gs-cramer-witnesses`(ii)). -/
theorem euclideanSingularWitness_det_eq_zero :
    ¬LinearIndependent ℝ euclideanSingularWitness ∧
      (reducedSquareMatrix euclideanSingularWitness 1).det = 0 := by
  refine ⟨?_, ?_⟩
  · intro hli
    rw [Fintype.linearIndependent_iff] at hli
    let c : Fin 3 → ℝ := ![(-2 : ℝ), 1, 0]
    have hc : ∑ i : Fin 3, c i • euclideanSingularWitness i = 0 := by
      ext k
      fin_cases k <;> simp [Fin.sum_univ_three, c, euclideanSingularWitness]
    have hc1 := hli c hc 1
    simp [c] at hc1
  · let e1 : Fin (1 : Fin 3).val ≃ Fin 1 := Equiv.refl (Fin 1)
    rw [← Matrix.det_reindex_self e1, Matrix.det_fin_one]
    change ⟪reducedGerm euclideanSingularWitness 1, reducedGerm euclideanSingularWitness 1⟫ = 0
    have hv00 : ⟪euclideanSingularWitness 0, euclideanSingularWitness 0⟫ = 1 := by
      rw [PiLp.inner_apply]
      norm_num [Fin.sum_univ_three, euclideanSingularWitness]
    have hv01 : ⟪euclideanSingularWitness 0, euclideanSingularWitness 1⟫ = 2 := by
      rw [PiLp.inner_apply]
      norm_num [Fin.sum_univ_three, euclideanSingularWitness]
    rw [reducedGerm_def, hv00, hv01, div_one, PiLp.inner_apply]
    norm_num [Fin.sum_univ_three, euclideanSingularWitness]

end Witnesses

end PaperLib.InnerProductSpace

namespace PaperLib.ProbabilityTheory

open PaperLib.InnerProductSpace

section CovarianceCramer

variable {Ω : Type*} [MeasurableSpace Ω] {P : ℕ}

/-- Centered covariance Gram matrix `□^{\mathrm{cov}}_j(Φ, μ)` on `Lp ℝ 2 μ` with `(r, s)` entry
`cov[Φ_{r+1}, Φ_{s+1}; μ]` (`def:cov-square-triangle`(i)). -/
def covSquareMatrix (μ : Measure Ω) (Φ : Fin (P + 1) → Lp ℝ 2 μ) (j : Fin (P + 1)) :
    Matrix (Fin j.val) (Fin j.val) ℝ :=
  Matrix.of fun r s ↦ cov[Φ (reducedIdx r), Φ (reducedIdx s); μ]

@[simp, grind =]
theorem covSquareMatrix_apply (μ : Measure Ω) (Φ : Fin (P + 1) → Lp ℝ 2 μ) (j : Fin (P + 1))
    (r s : Fin j.val) :
    covSquareMatrix μ Φ j r s = cov[Φ (reducedIdx r), Φ (reducedIdx s); μ] := by
  rfl

/-- Centered covariance numerator matrix `△^{\mathrm{cov}}_j(Φ, μ, l)` obtained by replacing row
`j - 1` of `covSquareMatrix μ Φ j` with `s ↦ cov[Φ_l, Φ_{s+1}; μ]`
(`def:cov-square-triangle`(ii)). -/
def covTriangleMatrix (μ : Measure Ω) (Φ : Fin (P + 1) → Lp ℝ 2 μ) (j l : Fin (P + 1)) :
    Matrix (Fin j.val) (Fin j.val) ℝ :=
  Matrix.of fun r s ↦
    if r.val + 1 = j.val then
      cov[Φ l, Φ (reducedIdx s); μ]
    else
      cov[Φ (reducedIdx r), Φ (reducedIdx s); μ]

/-- Explicit `1 × 1` covariance denominator determinant `det (covSquareMatrix μ Φ 1) = Var[Φ_1; μ]`
(`lem:cov-eq-reduced-gram`). -/
theorem det_covSquareMatrix_one (μ : Measure Ω) {P : ℕ} (Φ : Fin (P + 2) → Lp ℝ 2 μ) :
    (covSquareMatrix μ Φ 1).det = variance (Φ 1) μ := by
  let e1 : Fin (1 : Fin (P + 2)).val ≃ Fin 1 := Equiv.refl (Fin 1)
  rw [← Matrix.det_reindex_self e1, Matrix.det_fin_one]
  exact covariance_self (Lp.aestronglyMeasurable (Φ 1)).aemeasurable

/-- Explicit `1 × 1` covariance numerator determinant
`det (covTriangleMatrix μ Φ 1 l) = cov[Φ_l, Φ_1; μ]` (`lem:cov-eq-reduced-gram`). -/
theorem det_covTriangleMatrix_one (μ : Measure Ω) {P : ℕ} (Φ : Fin (P + 2) → Lp ℝ 2 μ)
    (l : Fin (P + 2)) :
    (covTriangleMatrix μ Φ 1 l).det = cov[Φ l, Φ 1; μ] := by
  let e1 : Fin (1 : Fin (P + 2)).val ≃ Fin 1 := Equiv.refl (Fin 1)
  rw [← Matrix.det_reindex_self e1, Matrix.det_fin_one]
  rfl

/-- Explicit `2 × 2` covariance denominator determinant
`Var[Φ_1; μ] * Var[Φ_2; μ] - cov[Φ_1, Φ_2; μ] ^ 2` (`lem:cov-eq-reduced-gram`). -/
theorem det_covSquareMatrix_two (μ : Measure Ω) {P : ℕ} (Φ : Fin (P + 3) → Lp ℝ 2 μ) :
    (covSquareMatrix μ Φ 2).det =
      variance (Φ 1) μ * variance (Φ 2) μ - cov[Φ 1, Φ 2; μ] ^ 2 := by
  let e2 : Fin (2 : Fin (P + 3)).val ≃ Fin 2 := Equiv.refl (Fin 2)
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.reindex e2 e2 (covSquareMatrix μ Φ 2)
  have hdet : (covSquareMatrix μ Φ 2).det = M.det := (Matrix.det_reindex_self e2 _).symm
  rw [hdet, Matrix.det_fin_two]
  have h00 : M 0 0 = variance (Φ 1) μ :=
    covariance_self (Lp.aestronglyMeasurable (Φ 1)).aemeasurable
  have h11 : M 1 1 = variance (Φ 2) μ :=
    covariance_self (Lp.aestronglyMeasurable (Φ 2)).aemeasurable
  have h01 : M 0 1 = cov[Φ 1, Φ 2; μ] := rfl
  have h10 : M 1 0 = cov[Φ 1, Φ 2; μ] := covariance_comm (Φ 2) (Φ 1)
  rw [h00, h11, h01, h10, sq]

/-- Explicit `2 × 2` covariance numerator determinant
`Var[Φ_1; μ] * cov[Φ_l, Φ_2; μ] - cov[Φ_1, Φ_2; μ] * cov[Φ_l, Φ_1; μ]`
(`lem:cov-eq-reduced-gram`). -/
theorem det_covTriangleMatrix_two (μ : Measure Ω) {P : ℕ} (Φ : Fin (P + 3) → Lp ℝ 2 μ)
    (l : Fin (P + 3)) :
    (covTriangleMatrix μ Φ 2 l).det =
      variance (Φ 1) μ * cov[Φ l, Φ 2; μ] - cov[Φ 1, Φ 2; μ] * cov[Φ l, Φ 1; μ] := by
  let e2 : Fin (2 : Fin (P + 3)).val ≃ Fin 2 := Equiv.refl (Fin 2)
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.reindex e2 e2 (covTriangleMatrix μ Φ 2 l)
  have hdet : (covTriangleMatrix μ Φ 2 l).det = M.det := (Matrix.det_reindex_self e2 _).symm
  rw [hdet, Matrix.det_fin_two]
  have h00 : M 0 0 = variance (Φ 1) μ :=
    covariance_self (Lp.aestronglyMeasurable (Φ 1)).aemeasurable
  have h01 : M 0 1 = cov[Φ 1, Φ 2; μ] := rfl
  have h10 : M 1 0 = cov[Φ l, Φ 1; μ] := rfl
  have h11 : M 1 1 = cov[Φ l, Φ 2; μ] := rfl
  rw [h00, h01, h10, h11]

private lemma inner_const_one_lp {μ : Measure Ω} [IsProbabilityMeasure μ] (f : Lp ℝ 2 μ) :
    ⟪Lp.const 2 μ (1 : ℝ), f⟫ = ∫ ω, f ω ∂μ := by
  rw [← indicatorConstLp_univ, L2.inner_indicatorConstLp_one, setIntegral_univ]

private lemma inner_const_one_self_lp (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ⟪Lp.const 2 μ (1 : ℝ), Lp.const 2 μ (1 : ℝ)⟫ = 1 := by
  rw [inner_const_one_lp, integral_congr_ae (Lp.coeFn_const 2 μ (1 : ℝ))]
  simp

/-- On a probability space, when `Φ 0 = Lp.const 2 μ 1`, the `L²` inner product of anchor-reduced
germs equals scalar covariance `cov[Φ a, Φ b; μ]` (`lem:cov-eq-reduced-gram`). -/
theorem inner_reducedGerm_eq_covariance {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Φ : Fin (P + 1) → Lp ℝ 2 μ} (hΦ0 : Φ 0 = Lp.const 2 μ 1) (a b : Fin (P + 1)) :
    ⟪reducedGerm Φ a, reducedGerm Φ b⟫ = cov[Φ a, Φ b; μ] := by
  have ha : ⇑(reducedGerm Φ a) =ᵐ[μ] fun ω ↦ (Φ a : Ω → ℝ) ω - ∫ x, (Φ a : Ω → ℝ) x ∂μ := by
    rw [reducedGerm_def, hΦ0, inner_const_one_self_lp, div_one, inner_const_one_lp]
    filter_upwards [Lp.coeFn_sub (Φ a) ((∫ x, Φ a x ∂μ) • Lp.const 2 μ (1 : ℝ)),
      Lp.coeFn_smul (∫ x, Φ a x ∂μ) (Lp.const 2 μ (1 : ℝ)),
      Lp.coeFn_const 2 μ (1 : ℝ)] with ω hsub hsmul hconst
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hconst, Function.const_apply, smul_eq_mul,
      mul_one]
  have hb : ⇑(reducedGerm Φ b) =ᵐ[μ] fun ω ↦ (Φ b : Ω → ℝ) ω - ∫ x, (Φ b : Ω → ℝ) x ∂μ := by
    rw [reducedGerm_def, hΦ0, inner_const_one_self_lp, div_one, inner_const_one_lp]
    filter_upwards [Lp.coeFn_sub (Φ b) ((∫ x, Φ b x ∂μ) • Lp.const 2 μ (1 : ℝ)),
      Lp.coeFn_smul (∫ x, Φ b x ∂μ) (Lp.const 2 μ (1 : ℝ)),
      Lp.coeFn_const 2 μ (1 : ℝ)] with ω hsub hsmul hconst
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hconst, Function.const_apply, smul_eq_mul,
      mul_one]
  rw [L2.inner_def, covariance]
  refine integral_congr_ae ?_
  filter_upwards [ha, hb] with ω hωa hωb
  simp [hωa, hωb, mul_comm]

/-- Under `Φ 0 = Lp.const 2 μ 1`, `covSquareMatrix μ Φ j` agrees with `reducedSquareMatrix Φ j`
(`lem:cov-eq-reduced-gram`). -/
theorem covSquareMatrix_eq_reducedSquareMatrix {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Φ : Fin (P + 1) → Lp ℝ 2 μ} (hΦ0 : Φ 0 = Lp.const 2 μ 1) (j : Fin (P + 1)) :
    covSquareMatrix μ Φ j = reducedSquareMatrix Φ j := by
  ext r s
  rw [covSquareMatrix_apply, reducedSquareMatrix_apply, inner_reducedGerm_eq_covariance hΦ0]

/-- Under `Φ 0 = Lp.const 2 μ 1`, `covTriangleMatrix μ Φ j l` agrees with
`reducedTriangleMatrix Φ j l` (`lem:cov-eq-reduced-gram`). -/
theorem covTriangleMatrix_eq_reducedTriangleMatrix {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Φ : Fin (P + 1) → Lp ℝ 2 μ} (hΦ0 : Φ 0 = Lp.const 2 μ 1) (j l : Fin (P + 1)) :
    covTriangleMatrix μ Φ j l = reducedTriangleMatrix Φ j l := by
  ext r s
  simp only [covTriangleMatrix, reducedTriangleMatrix, Matrix.of_apply]
  split_ifs with hr
  · rw [inner_reducedGerm_eq_covariance hΦ0, covariance_comm]
  · rw [inner_reducedGerm_eq_covariance hΦ0]

/-- Strict positivity of `det (covSquareMatrix μ Φ j)` for linearly independent observables `Φ`
starting at `Φ 0 = Lp.const 2 μ 1` (`thm:lp-gs-cov-cramer`). -/
theorem det_covSquareMatrix_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Φ : Fin (P + 1) → Lp ℝ 2 μ} (hΦ0 : Φ 0 = Lp.const 2 μ 1) (hli : LinearIndependent ℝ Φ)
    (j : Fin (P + 1)) :
    0 < (covSquareMatrix μ Φ j).det := by
  rw [covSquareMatrix_eq_reducedSquareMatrix hΦ0]
  exact det_reducedSquareMatrix_pos hli j

/-- Zeroth Gram–Schmidt coordinate on `Lp ℝ 2 μ` with constant anchor `Φ 0 = Lp.const 2 μ 1`
equals the expectation `∫ ω, Φ l ω ∂μ` (`thm:lp-gs-cov-cramer`). -/
theorem lp_gramSchmidtCoord_zero {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Φ : Fin (P + 1) → Lp ℝ 2 μ} (hΦ0 : Φ 0 = Lp.const 2 μ 1) (l : Fin (P + 1)) :
    gramSchmidtCoord Φ 0 (Φ l) = ∫ ω, Φ l ω ∂μ := by
  rw [gramSchmidtCoord_zero_apply, hΦ0, inner_const_one_self_lp, div_one, inner_const_one_lp]

/-- Intermediate covariance-Cramer Gram–Schmidt coordinate on `Lp ℝ 2 μ` (`0 < j < l`,
`thm:lp-gs-cov-cramer`). -/
theorem lp_gramSchmidtCoord_pos_lt {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Φ : Fin (P + 1) → Lp ℝ 2 μ} (hΦ0 : Φ 0 = Lp.const 2 μ 1) (hli : LinearIndependent ℝ Φ)
    {j l : Fin (P + 1)} (hj : 0 < j.val) (hjl : j < l) :
    gramSchmidtCoord Φ j (Φ l) =
      (covTriangleMatrix μ Φ j l).det / (covSquareMatrix μ Φ j).det := by
  rw [covTriangleMatrix_eq_reducedTriangleMatrix hΦ0, covSquareMatrix_eq_reducedSquareMatrix hΦ0]
  exact gramSchmidtCoord_of_pos_lt hli hj hjl

/-- **Probability `L²` Gram–Schmidt Covariance Formula** (`thm:lp-gs-cov-cramer`): for a linearly
independent family `Φ : Fin (P + 1) → Lp ℝ 2 μ` on a probability space `(Ω, μ)` with
`Φ 0 = Lp.const 2 μ 1`, the unnormalized Gram–Schmidt coordinates satisfy the four-branch
expectation and covariance-determinant formula. -/
theorem lp_gramSchmidtCoord_eq_cov_cramer {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Φ : Fin (P + 1) → Lp ℝ 2 μ} (hΦ0 : Φ 0 = Lp.const 2 μ 1) (hli : LinearIndependent ℝ Φ)
    (j l : Fin (P + 1)) :
    gramSchmidtCoord Φ j (Φ l) =
      if j = 0 then
        ∫ ω, Φ l ω ∂μ
      else if j < l then
        (covTriangleMatrix μ Φ j l).det / (covSquareMatrix μ Φ j).det
      else if j = l then
        1
      else
        0 := by
  rw [gramSchmidtCoord_eq_cramer hli]
  split_ifs with hj0 hjl
  · rw [hΦ0, inner_const_one_self_lp, div_one, inner_const_one_lp]
  · rw [covTriangleMatrix_eq_reducedTriangleMatrix hΦ0, covSquareMatrix_eq_reducedSquareMatrix hΦ0]
  · rfl
  · rfl

end CovarianceCramer

end PaperLib.ProbabilityTheory

end
