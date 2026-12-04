/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Conic.ComplexMoment.Defs

/-!
# Complex Moment Matrices, Localizing Matrices, and the Dense Moment–HSOS Hierarchy

Complex truncated moment–HSOS duality and the dense complex Lasserre semidefinite relaxation
hierarchy for polynomial optimization over `ℂⁿ`:

1. **Hermitian moment sequences and complex Riesz functionals**: `IsHermitianSeq y`, the
   `ℂ`-linear complex Riesz functional `complexRiesz y : MvPolynomial (Fin n ⊕ Fin n) ℂ →ₗ[ℂ] ℂ`,
   the point-evaluation moment sequence `pointMomentSeq z`, conjugate-compatibility
   `complexRiesz_conjPoly`, real-valuedness `im_complexRiesz_eq_zero`, and point evaluation
   `complexRiesz_pointMomentSeq`.
2. **Complex moment and localizing matrices**: `complexMomentMatrix n d y` and
   `complexLocalizingMatrix n d g y` indexed by `BoundedDegreeIndex (Fin n) d`, Hermitian
   preservation, rank-one point-evaluation formulas and PSDness, exact Riesz–Frobenius trace
   duality `complexRiesz_complexGramPoly_eq_trace_mul_transpose` and
   `complexRiesz_mul_complexGramPoly_eq_trace_mul_transpose`, and the Moment–HSOS PSD
   characterizations `posSemidef_complexMomentMatrix_iff` and
   `posSemidef_complexLocalizingMatrix_iff`.
3. **Complex polynomial optimization and dense hierarchy**: `ComplexPop n m`, `feasibleSet`,
   `optVal`, complex bidegree order `complexPolyHalfDegree`, `constrOrder`, `minOrder`,
   moment-matrix truncation dependency lemmas (`complexRiesz_eq_of_complexMomentMatrix_eq`,
   `complexLocalizingMatrix_eq_of_complexMomentMatrix_eq`), dense primal and dual feasibility
   (`IsDensePrimalFeasible`, `IsDenseDualFeasible`) for orders `r ≥ minOrder` and optimal values
   (`densePrimalOptVal`, `denseDualOptVal`), weak duality `denseDualOptVal_le_densePrimalOptVal`,
   relaxation lower bound `densePrimalOptVal_le_optVal`, and monotonicity `densePrimalOptVal_mono`
   and `denseDualOptVal_mono`.
4. **Nontrivial `Fin 2` positive and negative witnesses**: degree-`1` HSOS certificate for
   `|z₀|² + |z₁|²`, degree-`0` and indefinite refutations, non-balanced complex bidegree witness
   `z₀² + w₀²`, and exact order-`1` SDP collapse witnesses for minimizing `|z₀|² + |z₁|²` and
   `-|z₀|² - |z₁|²` over the complex unit ball in `ℂ²`.

## Main declarations

- `PaperLib.Optimization.ComplexMoment.IsHermitianSeq`,
  `PaperLib.Optimization.ComplexMoment.complexRiesz`,
  `PaperLib.Optimization.ComplexMoment.pointMomentSeq`,
  `PaperLib.Optimization.ComplexMoment.complexRiesz_conjPoly`,
  `PaperLib.Optimization.ComplexMoment.im_complexRiesz_eq_zero`,
  `PaperLib.Optimization.ComplexMoment.complexRiesz_pointMomentSeq`.
- `PaperLib.Optimization.ComplexMoment.complexMomentMatrix`,
  `PaperLib.Optimization.ComplexMoment.complexLocalizingMatrix`,
  `PaperLib.Optimization.ComplexMoment.isHermitian_complexMomentMatrix`,
  `PaperLib.Optimization.ComplexMoment.isHermitian_complexLocalizingMatrix`,
  `PaperLib.Optimization.ComplexMoment.complexMomentMatrix_pointMomentSeq`,
  `PaperLib.Optimization.ComplexMoment.complexLocalizingMatrix_pointMomentSeq`,
  `PaperLib.Optimization.ComplexMoment.complexRiesz_complexGramPoly_eq_trace_mul_transpose`,
  `PaperLib.Optimization.ComplexMoment.complexRiesz_mul_complexGramPoly_eq_trace_mul_transpose`,
  `PaperLib.Optimization.ComplexMoment.posSemidef_complexMomentMatrix_iff`,
  `PaperLib.Optimization.ComplexMoment.posSemidef_complexLocalizingMatrix_iff`.
- `PaperLib.Optimization.ComplexMoment.ComplexPop`,
  `PaperLib.Optimization.ComplexMoment.ComplexPop.feasibleSet`,
  `PaperLib.Optimization.ComplexMoment.ComplexPop.optVal`,
  `PaperLib.Optimization.ComplexMoment.complexPolyHalfDegree`,
  `PaperLib.Optimization.ComplexMoment.IsBoundedDegreeHSOS.complexPolyHalfDegree_le`,
  `PaperLib.Optimization.ComplexMoment.complexRiesz_eq_of_complexMomentMatrix_eq`,
  `PaperLib.Optimization.ComplexMoment.complexLocalizingMatrix_eq_of_complexMomentMatrix_eq`,
  `PaperLib.Optimization.ComplexMoment.ComplexPop.constrOrder`,
  `PaperLib.Optimization.ComplexMoment.ComplexPop.minOrder`,
  `PaperLib.Optimization.ComplexMoment.ComplexPop.IsDensePrimalFeasible`,
  `PaperLib.Optimization.ComplexMoment.ComplexPop.densePrimalOptVal`,
  `PaperLib.Optimization.ComplexMoment.ComplexPop.IsDenseDualFeasible`,
  `PaperLib.Optimization.ComplexMoment.ComplexPop.denseDualOptVal`,
  `PaperLib.Optimization.ComplexMoment.ComplexPop.denseDualOptVal_le_densePrimalOptVal`,
  `PaperLib.Optimization.ComplexMoment.ComplexPop.densePrimalOptVal_le_optVal`,
  `PaperLib.Optimization.ComplexMoment.ComplexPop.densePrimalOptVal_mono`,
  `PaperLib.Optimization.ComplexMoment.ComplexPop.denseDualOptVal_mono`.
- `PaperLib.Optimization.ComplexMoment.isBoundedDegreeHSOS_normSqPoly_two`,
  `PaperLib.Optimization.ComplexMoment.not_isBoundedDegreeHSOS_zero_normSqPoly_two`,
  `PaperLib.Optimization.ComplexMoment.not_isBoundedDegreeHSOS_neg_one_fin_two`,
  `PaperLib.Optimization.ComplexMoment.not_isBoundedDegreeHSOS_indefinite_fin_two`,
  `PaperLib.Optimization.ComplexMoment.complexPolyHalfDegree_nonbalanced_two`,
  `PaperLib.Optimization.ComplexMoment.unitBallNormSqPop`,
  `PaperLib.Optimization.ComplexMoment.unitBallNormSqPop_exact_collapse`,
  `PaperLib.Optimization.ComplexMoment.unitBallNegNormSqPop`,
  `PaperLib.Optimization.ComplexMoment.unitBallNegNormSqPop_exact_collapse`.
-/

public section

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix ComplexConjugate ComplexOrder

namespace PaperLib.Optimization.ComplexMoment

/-! ### Section 1: Hermitian moment sequences and complex Riesz functionals -/

section RieszAndSequences

variable {n : ℕ}

/-- A complex moment sequence `y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ` is **Hermitian** if
`y (β, γ) = star (y (γ, β))` for all multi-indices `β, γ`. -/
def IsHermitianSeq (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) : Prop :=
  ∀ β γ : Fin n →₀ ℕ, y (β, γ) = star (y (γ, β))

/-- Unfolding lemma for `PaperLib.Optimization.ComplexMoment.IsHermitianSeq`. -/
theorem isHermitianSeq_def (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) :
    IsHermitianSeq y = ∀ β γ : Fin n →₀ ℕ, y (β, γ) = star (y (γ, β)) := by rfl

/-- Characterization of `PaperLib.Optimization.ComplexMoment.IsHermitianSeq`. -/
@[grind =] theorem isHermitianSeq_iff {y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ} :
    IsHermitianSeq y ↔ ∀ β γ : Fin n →₀ ℕ, y (β, γ) = star (y (γ, β)) := Iff.rfl

/-- The zero moment sequence is Hermitian. -/
theorem isHermitianSeq_zero : IsHermitianSeq (0 : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) := by
  intro β γ; simp

/-- Sums of Hermitian moment sequences are Hermitian. -/
theorem IsHermitianSeq.add {y₁ y₂ : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ}
    (hy₁ : IsHermitianSeq y₁) (hy₂ : IsHermitianSeq y₂) : IsHermitianSeq (y₁ + y₂) := by
  intro β γ; simp only [Pi.add_apply, star_add, hy₁ β γ, hy₂ β γ]

/-- Differences of Hermitian moment sequences are Hermitian. -/
theorem IsHermitianSeq.sub {y₁ y₂ : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ}
    (hy₁ : IsHermitianSeq y₁) (hy₂ : IsHermitianSeq y₂) : IsHermitianSeq (y₁ - y₂) := by
  intro β γ; simp only [Pi.sub_apply, star_sub, hy₁ β γ, hy₂ β γ]

/-- Real scalar multiples of Hermitian moment sequences are Hermitian. -/
theorem IsHermitianSeq.smul {r : ℝ} {y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ}
    (hy : IsHermitianSeq y) : IsHermitianSeq (r • y) := by
  intro β γ
  simp only [Pi.smul_apply, Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal,
    ← hy β γ]

/-- Diagonal entries `y (β, β)` of a Hermitian moment sequence are real. -/
theorem IsHermitianSeq.diag_im_eq_zero {y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ}
    (hy : IsHermitianSeq y) (β : Fin n →₀ ℕ) : (y (β, β)).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using (hy β β).symm)

/-- The `ℂ`-linear **complex Riesz functional** associated to a complex moment sequence
`y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ`, acting by
`∑ s ∈ P.support, P.coeff s * y (splitLeft s, splitRight s)`. -/
noncomputable def complexRiesz (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ →ₗ[ℂ] ℂ where
  toFun P := P.coeff.sum fun s c ↦ c * y (splitLeft s, splitRight s)
  map_add' P Q := by
    classical
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  map_smul' a P := by
    classical
    simp only [RingHom.id_apply, smul_eq_mul, AddMonoidAlgebra.coeff_smul]
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
    simp only [Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      change (a * P.coeff s) * y (splitLeft s, splitRight s) = _
      ring

/-- Definitional formula for `PaperLib.Optimization.ComplexMoment.complexRiesz`. -/
theorem complexRiesz_def (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexRiesz y P = P.coeff.sum fun s c ↦ c * y (splitLeft s, splitRight s) := by rfl

/-- Explicit support-sum formula for `PaperLib.Optimization.ComplexMoment.complexRiesz`. -/
@[grind =] theorem complexRiesz_apply (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexRiesz y P = ∑ s ∈ P.support, P.coeff s * y (splitLeft s, splitRight s) := by rfl

@[simp] theorem complexRiesz_monomial (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ)
    (s : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℂ) :
    complexRiesz y (monomial s c) = c * y (splitLeft s, splitRight s) := by
  classical
  rw [complexRiesz_apply]
  by_cases hc : c = 0
  · subst hc; simp
  · rw [MvPolynomial.support_monomial, ite_eq_right_iff.mpr (fun h ↦ (hc h).elim),
      Finset.sum_singleton, coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

theorem complexRiesz_monomial_joinExp (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ)
    (α β : Fin n →₀ ℕ) (c : ℂ) :
    complexRiesz y (monomial (joinExp α β) c) = c * y (α, β) := by
  rw [complexRiesz_monomial, splitLeft_joinExp, splitRight_joinExp]

@[simp] theorem complexRiesz_C (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) (c : ℂ) :
    complexRiesz y (C c : MvPolynomial (Fin n ⊕ Fin n) ℂ) = c * y (0, 0) := by
  rw [← monomial_zero', complexRiesz_monomial, splitLeft_zero, splitRight_zero]

@[simp] theorem complexRiesz_one (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) :
    complexRiesz y (1 : MvPolynomial (Fin n ⊕ Fin n) ℂ) = y (0, 0) := by
  rw [← C_1, complexRiesz_C, one_mul]

@[simp] theorem complexRiesz_zero_seq (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexRiesz (0 : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) P = 0 := by
  simp [complexRiesz_apply]

@[simp] theorem complexRiesz_add_seq (y₁ y₂ : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexRiesz (y₁ + y₂) P = complexRiesz y₁ P + complexRiesz y₂ P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, complexRiesz_monomial, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp] theorem complexRiesz_smul_seq (c : ℂ) (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ)
    (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexRiesz (c • y) P = c * complexRiesz y P := by
  classical
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, complexRiesz_monomial, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Point-evaluation moment sequence `(β, γ) ↦ z^β * (star z)^γ` at `z : Fin n → ℂ`. -/
noncomputable def pointMomentSeq (z : Fin n → ℂ) : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ :=
  fun p ↦ (∏ i : Fin n, z i ^ p.1 i) * (∏ i : Fin n, star (z i) ^ p.2 i)

/-- Unfolding lemma for `PaperLib.Optimization.ComplexMoment.pointMomentSeq`. -/
theorem pointMomentSeq_def (z : Fin n → ℂ) :
    pointMomentSeq z =
      fun p ↦ (∏ i : Fin n, z i ^ p.1 i) * (∏ i : Fin n, star (z i) ^ p.2 i) := by rfl

/-- Component evaluation formula for `PaperLib.Optimization.ComplexMoment.pointMomentSeq`. -/
@[simp, grind =] theorem pointMomentSeq_apply (z : Fin n → ℂ) (β γ : Fin n →₀ ℕ) :
    pointMomentSeq z (β, γ) =
      (∏ i : Fin n, z i ^ β i) * (∏ i : Fin n, star (z i) ^ γ i) := by rfl

theorem pointMomentSeq_zero_zero (z : Fin n → ℂ) : pointMomentSeq z (0, 0) = 1 := by
  simp [pointMomentSeq_apply]

/-- Every point-evaluation moment sequence `pointMomentSeq z` is Hermitian. -/
theorem isHermitianSeq_pointMomentSeq (z : Fin n → ℂ) :
    IsHermitianSeq (pointMomentSeq z) := by
  intro β γ
  simp only [pointMomentSeq_apply, star_mul', star_prod, star_pow, star_star]
  ring

/-- For a Hermitian moment sequence `y`, `complexRiesz y` intertwines `conjPoly n` with `star`. -/
theorem complexRiesz_conjPoly {y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ} (hy : IsHermitianSeq y)
    (f : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexRiesz y (conjPoly n f) = star (complexRiesz y f) := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hp, hq, star_add]
  | monomial s c =>
    rw [conjPoly_monomial, complexRiesz_monomial, complexRiesz_monomial,
      splitLeft_mapDomain_swap, splitRight_mapDomain_swap, star_mul',
      hy (splitRight s) (splitLeft s), mul_comm]

/-- For a Hermitian moment sequence `y` and a Hermitian polynomial `f`, `complexRiesz y f` is
real (`(complexRiesz y f).im = 0`). -/
theorem im_complexRiesz_eq_zero {y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ} (hy : IsHermitianSeq y)
    {f : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hf : IsHermitianPoly f) :
    (complexRiesz y f).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  rw [← Complex.star_def, ← complexRiesz_conjPoly hy f, (isHermitianPoly_iff.mp hf)]

/-- Applying `complexRiesz (pointMomentSeq z)` to any polynomial `f` equals `evalConj z f`. -/
theorem complexRiesz_pointMomentSeq (z : Fin n → ℂ) (f : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexRiesz (pointMomentSeq z) f = evalConj z f := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial s c =>
    rw [complexRiesz_monomial, pointMomentSeq_apply, evalConj_monomial]
    ring

end RieszAndSequences

/-! ### Section 2: Complex moment and localizing matrices and trace duality -/

section MatricesAndDuality

/-- The order-`d` complex moment matrix `M_d(y)` on `BoundedDegreeIndex (Fin n) d`, with
`(β, γ)`-entry `y (β.1, γ.1)`. -/
noncomputable def complexMomentMatrix (n d : ℕ)
    (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) :
    Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ :=
  Matrix.of fun β γ ↦ y (β.1, γ.1)

/-- Definitional formula for `PaperLib.Optimization.ComplexMoment.complexMomentMatrix`. -/
theorem complexMomentMatrix_def (n d : ℕ) (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) :
    complexMomentMatrix n d y = Matrix.of fun β γ ↦ y (β.1, γ.1) := by rfl

@[simp, grind =] theorem complexMomentMatrix_apply (n d : ℕ)
    (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) (β γ : BoundedDegreeIndex (Fin n) d) :
    complexMomentMatrix n d y β γ = y (β.1, γ.1) := by rfl

@[simp] theorem complexMomentMatrix_zero (n d : ℕ) :
    complexMomentMatrix n d (0 : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) = 0 := by
  ext β γ; simp

@[simp] theorem complexMomentMatrix_add (n d : ℕ)
    (y₁ y₂ : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) :
    complexMomentMatrix n d (y₁ + y₂) =
      complexMomentMatrix n d y₁ + complexMomentMatrix n d y₂ := by
  ext β γ; simp

@[simp] theorem complexMomentMatrix_smul (n d : ℕ) (c : ℂ)
    (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) :
    complexMomentMatrix n d (c • y) = c • complexMomentMatrix n d y := by
  ext β γ; simp

/-- The complex moment matrix of a Hermitian sequence is Hermitian. -/
theorem isHermitian_complexMomentMatrix {n d : ℕ}
    {y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ} (hy : IsHermitianSeq y) :
    (complexMomentMatrix n d y).IsHermitian := by
  ext β γ
  simp only [Matrix.conjTranspose_apply, complexMomentMatrix_apply]
  exact (hy β.1 γ.1).symm

/-- The complex moment matrix of `pointMomentSeq z` is the rank-one outer product
`v_d(z) v_d(z)*`. -/
theorem complexMomentMatrix_pointMomentSeq (n d : ℕ) (z : Fin n → ℂ) :
    complexMomentMatrix n d (pointMomentSeq z) =
      Matrix.vecMulVec (complexMonomialVec d z) (star (complexMonomialVec d z)) := by
  ext β γ
  simp only [complexMomentMatrix_apply, pointMomentSeq_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, complexMonomialVec_apply, star_prod, star_pow]

/-- Every point-evaluation complex moment matrix is positive semidefinite. -/
theorem posSemidef_complexMomentMatrix_pointMomentSeq (n d : ℕ) (z : Fin n → ℂ) :
    (complexMomentMatrix n d (pointMomentSeq z)).PosSemidef := by
  rw [complexMomentMatrix_pointMomentSeq]
  exact Matrix.posSemidef_vecMulVec_self_star (complexMonomialVec d z)

/-- The order-`d` complex localizing matrix `M_d(g y)` associated to a weight polynomial
`g : MvPolynomial (Fin n ⊕ Fin n) ℂ` and moment sequence `y`, with `(β, γ)`-entry
`complexRiesz y (g * monomial (joinExp β.1 γ.1) 1)`. -/
noncomputable def complexLocalizingMatrix (n d : ℕ) (g : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) :
    Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ :=
  Matrix.of fun β γ ↦ complexRiesz y (g * monomial (joinExp β.1 γ.1) 1)

/-- Definitional formula for `PaperLib.Optimization.ComplexMoment.complexLocalizingMatrix`. -/
theorem complexLocalizingMatrix_def (n d : ℕ) (g : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) :
    complexLocalizingMatrix n d g y =
      Matrix.of fun β γ ↦ complexRiesz y (g * monomial (joinExp β.1 γ.1) 1) := by rfl

@[simp, grind =] theorem complexLocalizingMatrix_apply (n d : ℕ)
    (g : MvPolynomial (Fin n ⊕ Fin n) ℂ) (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ)
    (β γ : BoundedDegreeIndex (Fin n) d) :
    complexLocalizingMatrix n d g y β γ =
      complexRiesz y (g * monomial (joinExp β.1 γ.1) 1) := by rfl

@[simp] theorem complexLocalizingMatrix_one (n d : ℕ)
    (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) :
    complexLocalizingMatrix n d 1 y = complexMomentMatrix n d y := by
  ext β γ; simp

@[simp] theorem complexLocalizingMatrix_zero_poly (n d : ℕ)
    (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) :
    complexLocalizingMatrix n d 0 y = 0 := by
  ext β γ; simp

@[simp] theorem complexLocalizingMatrix_zero_seq (n d : ℕ)
    (g : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexLocalizingMatrix n d g 0 = 0 := by
  ext β γ; simp

theorem complexLocalizingMatrix_add_poly (n d : ℕ)
    (g₁ g₂ : MvPolynomial (Fin n ⊕ Fin n) ℂ) (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) :
    complexLocalizingMatrix n d (g₁ + g₂) y =
      complexLocalizingMatrix n d g₁ y + complexLocalizingMatrix n d g₂ y := by
  ext β γ
  simp only [complexLocalizingMatrix_apply, Matrix.add_apply, add_mul, map_add]

theorem complexLocalizingMatrix_smul_poly (n d : ℕ) (c : ℂ)
    (g : MvPolynomial (Fin n ⊕ Fin n) ℂ) (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) :
    complexLocalizingMatrix n d (c • g) y = c • complexLocalizingMatrix n d g y := by
  ext β γ
  simp only [complexLocalizingMatrix_apply, Matrix.smul_apply, smul_eq_mul, smul_mul_assoc,
    map_smul]

theorem complexLocalizingMatrix_add_seq (n d : ℕ)
    (g : MvPolynomial (Fin n ⊕ Fin n) ℂ) (y₁ y₂ : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) :
    complexLocalizingMatrix n d g (y₁ + y₂) =
      complexLocalizingMatrix n d g y₁ + complexLocalizingMatrix n d g y₂ := by
  ext β γ
  simp only [complexLocalizingMatrix_apply, Matrix.add_apply, complexRiesz_add_seq]

theorem complexLocalizingMatrix_smul_seq (n d : ℕ)
    (g : MvPolynomial (Fin n ⊕ Fin n) ℂ) (c : ℂ) (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) :
    complexLocalizingMatrix n d g (c • y) = c • complexLocalizingMatrix n d g y := by
  ext β γ
  simp only [complexLocalizingMatrix_apply, Matrix.smul_apply, smul_eq_mul, complexRiesz_smul_seq]

/-- The complex localizing matrix of a Hermitian polynomial and Hermitian moment sequence is
Hermitian. -/
theorem isHermitian_complexLocalizingMatrix {n d : ℕ}
    {g : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hg : IsHermitianPoly g)
    {y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ} (hy : IsHermitianSeq y) :
    (complexLocalizingMatrix n d g y).IsHermitian := by
  ext β γ
  simp only [Matrix.conjTranspose_apply, complexLocalizingMatrix_apply]
  rw [← complexRiesz_conjPoly hy, map_mul, isHermitianPoly_iff.mp hg,
    conjPoly_monomial_joinExp, star_one]

/-- Point-evaluation formula for `complexLocalizingMatrix`. -/
theorem complexLocalizingMatrix_pointMomentSeq (n d : ℕ)
    (g : MvPolynomial (Fin n ⊕ Fin n) ℂ) (z : Fin n → ℂ) :
    complexLocalizingMatrix n d g (pointMomentSeq z) =
      evalConj z g •
        Matrix.vecMulVec (complexMonomialVec d z) (star (complexMonomialVec d z)) := by
  ext β γ
  simp only [complexLocalizingMatrix_apply, complexRiesz_pointMomentSeq, map_mul,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Pi.star_apply,
    complexMonomialVec_mul_star_complexMonomialVec]

/-- If `g` is Hermitian and `0 ≤ (evalConj z g).re`, then the point-evaluation localizing matrix
`complexLocalizingMatrix n d g (pointMomentSeq z)` is positive semidefinite. -/
theorem posSemidef_complexLocalizingMatrix_pointMomentSeq_of_nonneg {n d : ℕ}
    {g : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hg : IsHermitianPoly g) {z : Fin n → ℂ}
    (hgz : 0 ≤ (evalConj z g).re) :
    (complexLocalizingMatrix n d g (pointMomentSeq z)).PosSemidef := by
  rw [complexLocalizingMatrix_pointMomentSeq]
  have him : (evalConj z g).im = 0 := isHermitianPoly_iff_forall_im_evalConj_eq_zero.mp hg z
  have hreal : evalConj z g •
      Matrix.vecMulVec (complexMonomialVec d z) (star (complexMonomialVec d z)) =
      (evalConj z g).re •
        Matrix.vecMulVec (complexMonomialVec d z) (star (complexMonomialVec d z)) := by
    ext β γ
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    congr 1
    exact Complex.ext rfl him
  rw [hreal]
  exact (Matrix.posSemidef_vecMulVec_self_star (complexMonomialVec d z)).smul hgz

/-- **Complex Riesz–Frobenius Trace Duality** (moment matrix): applying `complexRiesz y` to a
complex Gram polynomial `complexGramPoly Q` equals `(Qᵀ * complexMomentMatrix n d y).trace`. -/
theorem complexRiesz_complexGramPoly_eq_trace_mul_transpose {n d : ℕ}
    (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ)
    (Q : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ) :
    complexRiesz y (complexGramPoly Q) = (Qᵀ * complexMomentMatrix n d y).trace := by
  rw [complexGramPoly_def, map_sum]
  conv_lhs =>
    arg 2; ext β
    rw [map_sum]
  rw [Finset.sum_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul, complexRiesz_monomial_joinExp, one_mul,
    Matrix.transpose_apply, complexMomentMatrix_apply]

/-- **Complex Localizing Trace Duality**: applying `complexRiesz y` to `g * complexGramPoly Q`
equals `(Qᵀ * complexLocalizingMatrix n d g y).trace`. -/
theorem complexRiesz_mul_complexGramPoly_eq_trace_mul_transpose {n d : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) ℂ) (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ)
    (Q : Matrix (BoundedDegreeIndex (Fin n) d) (BoundedDegreeIndex (Fin n) d) ℂ) :
    complexRiesz y (g * complexGramPoly Q) = (Qᵀ * complexLocalizingMatrix n d g y).trace := by
  rw [complexGramPoly_def, Finset.mul_sum, map_sum]
  conv_lhs =>
    arg 2; ext β
    rw [Finset.mul_sum, map_sum]
  rw [Finset.sum_comm, Matrix.trace]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [show g * (C (Q β γ) * monomial (joinExp β.1 γ.1) 1) =
      Q β γ • (g * monomial (joinExp β.1 γ.1) 1) by rw [smul_eq_C_mul]; ring,
    map_smul, smul_eq_mul, Matrix.transpose_apply, complexLocalizingMatrix_apply]

/-- Sesquilinear quadratic form of `complexMomentMatrix n d y`. -/
theorem dotProduct_complexMomentMatrix_mulVec {n d : ℕ}
    (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) (c : BoundedDegreeIndex (Fin n) d → ℂ) :
    dotProduct (star c) ((complexMomentMatrix n d y).mulVec c) =
      complexRiesz y
        (hermitianSq (∑ β : BoundedDegreeIndex (Fin n) d, C (star (c β)) * monomial β.1 1)) := by
  have hQ : Matrix.vecMulVec (star c) (star (star c)) = Matrix.vecMulVec (star c) c := by
    rw [star_star]
  have hvec : (∑ β : BoundedDegreeIndex (Fin n) d, C (star c β) * monomial β.1 1) =
      (∑ β : BoundedDegreeIndex (Fin n) d, C (star (c β)) * monomial β.1 1) := rfl
  rw [← hvec, ← complexGramPoly_vecMulVec (star c), hQ,
    complexRiesz_complexGramPoly_eq_trace_mul_transpose, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring

/-- Sesquilinear quadratic form of `complexLocalizingMatrix n d g y`. -/
theorem dotProduct_complexLocalizingMatrix_mulVec {n d : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) ℂ) (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ)
    (c : BoundedDegreeIndex (Fin n) d → ℂ) :
    dotProduct (star c) ((complexLocalizingMatrix n d g y).mulVec c) =
      complexRiesz y
        (g * hermitianSq
          (∑ β : BoundedDegreeIndex (Fin n) d, C (star (c β)) * monomial β.1 1)) := by
  have hQ : Matrix.vecMulVec (star c) (star (star c)) = Matrix.vecMulVec (star c) c := by
    rw [star_star]
  have hvec : (∑ β : BoundedDegreeIndex (Fin n) d, C (star c β) * monomial β.1 1) =
      (∑ β : BoundedDegreeIndex (Fin n) d, C (star (c β)) * monomial β.1 1) := rfl
  rw [← hvec, ← complexGramPoly_vecMulVec (star c), hQ,
    complexRiesz_mul_complexGramPoly_eq_trace_mul_transpose, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ by ring

private lemma posSemidef_transpose_complex {α : Type*} [Finite α] {Q : Matrix α α ℂ}
    (hQ : Q.PosSemidef) : Qᵀ.PosSemidef := by
  let _ : Fintype α := Fintype.ofFinite α
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    have h := congrFun (congrFun hQ.isHermitian.eq j) i
    simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
  · have hquad : star x ⬝ᵥ Qᵀ *ᵥ x = star (star (star x) ⬝ᵥ Q *ᵥ star x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_sum,
        star_mul', star_star, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hij : star (Q i j) = Q j i := by
        simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hQ.isHermitian.eq j) i
      rw [hij]
    rw [hquad, star_nonneg_iff]
    exact hQ.dotProduct_mulVec_nonneg (star x)

private lemma totalDegree_sum_boundedDegree_le {n d : ℕ} (c : BoundedDegreeIndex (Fin n) d → ℂ) :
    (∑ β : BoundedDegreeIndex (Fin n) d, C (c β) * monomial β.1 (1 : ℂ)).totalDegree ≤ d := by
  refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun β _ ↦ ?_)
  exact (totalDegree_mul _ _).trans <| by
    rw [totalDegree_C, zero_add]; exact (totalDegree_monomial_le β.1 1).trans β.2

/-- **Complex Moment–HSOS Duality Theorem**: for a Hermitian moment sequence `y`, the order-`d`
complex moment matrix `complexMomentMatrix n d y` is positive semidefinite if and only if
`0 ≤ (complexRiesz y σ).re` for every bounded-degree HSOS polynomial `σ` of half-degree at most
`d`. -/
theorem posSemidef_complexMomentMatrix_iff {n d : ℕ}
    {y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ} (hy : IsHermitianSeq y) :
    (complexMomentMatrix n d y).PosSemidef ↔
      ∀ σ, IsBoundedDegreeHSOS d σ → 0 ≤ (complexRiesz y σ).re := by
  refine ⟨fun hM σ hσ ↦ ?_, fun hL ↦ ?_⟩
  · obtain ⟨Q, hQ, rfl⟩ := isBoundedDegreeHSOS_iff_exists_posSemidef.mp hσ
    rw [complexRiesz_complexGramPoly_eq_trace_mul_transpose]
    exact (posSemidef_transpose_complex hQ).hermTraceInner_nonneg hM
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_complexMomentMatrix hy)
      fun c ↦ ?_
    have hHerm : (complexMomentMatrix n d y).IsHermitian := isHermitian_complexMomentMatrix hy
    have hre : 0 ≤ (dotProduct (star c) ((complexMomentMatrix n d y).mulVec c)).re := by
      rw [dotProduct_complexMomentMatrix_mulVec]
      exact hL _ (isBoundedDegreeHSOS_hermitianSq (totalDegree_sum_boundedDegree_le _))
    have him : (dotProduct (star c) ((complexMomentMatrix n d y).mulVec c)).im = 0 :=
      Complex.conj_eq_iff_im.mp (by
        simpa [Complex.star_def] using hHerm.star_dotProduct_mulVec_comm c c)
    exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩

/-- **Complex Localizing-Matrix HSOS Duality Theorem**: for a Hermitian weight polynomial `g` and
Hermitian moment sequence `y`, `complexLocalizingMatrix n d g y` is positive semidefinite if and
only if `0 ≤ (complexRiesz y (g * σ)).re` for every `σ` satisfying `IsBoundedDegreeHSOS d σ`. -/
theorem posSemidef_complexLocalizingMatrix_iff {n d : ℕ}
    {g : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hg : IsHermitianPoly g)
    {y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ} (hy : IsHermitianSeq y) :
    (complexLocalizingMatrix n d g y).PosSemidef ↔
      ∀ σ, IsBoundedDegreeHSOS d σ → 0 ≤ (complexRiesz y (g * σ)).re := by
  refine ⟨fun hM σ hσ ↦ ?_, fun hL ↦ ?_⟩
  · obtain ⟨Q, hQ, rfl⟩ := isBoundedDegreeHSOS_iff_exists_posSemidef.mp hσ
    rw [complexRiesz_mul_complexGramPoly_eq_trace_mul_transpose]
    exact (posSemidef_transpose_complex hQ).hermTraceInner_nonneg hM
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_complexLocalizingMatrix hg hy) fun c ↦ ?_
    have hHerm : (complexLocalizingMatrix n d g y).IsHermitian :=
      isHermitian_complexLocalizingMatrix hg hy
    have hre : 0 ≤ (dotProduct (star c) ((complexLocalizingMatrix n d g y).mulVec c)).re := by
      rw [dotProduct_complexLocalizingMatrix_mulVec]
      exact hL _ (isBoundedDegreeHSOS_hermitianSq (totalDegree_sum_boundedDegree_le _))
    have him : (dotProduct (star c) ((complexLocalizingMatrix n d g y).mulVec c)).im = 0 :=
      Complex.conj_eq_iff_im.mp (by
        simpa [Complex.star_def] using hHerm.star_dotProduct_mulVec_comm c c)
    exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩

end MatricesAndDuality

/-! ### Section 3: Complex polynomial optimization and the dense moment–HSOS hierarchy -/

/-- A complex polynomial optimization problem (`ComplexPop n m`) over `ℂⁿ` minimizing the real part
`(evalConj z obj).re` subject to `m` Hermitian polynomial inequality constraints
`0 ≤ (evalConj z (constr j)).re`. -/
structure ComplexPop (n m : ℕ) where
  /-- Objective Hermitian polynomial `f(z, \bar z)`. -/
  obj : MvPolynomial (Fin n ⊕ Fin n) ℂ
  /-- Constraint Hermitian polynomials `g_j(z, \bar z)`. -/
  constr : Fin m → MvPolynomial (Fin n ⊕ Fin n) ℂ
  /-- Hermiticity of the objective polynomial. -/
  obj_hermitian : IsHermitianPoly obj
  /-- Hermiticity of every constraint polynomial. -/
  constr_hermitian : ∀ j : Fin m, IsHermitianPoly (constr j)

section ComplexPopTheory

/-- Complex bidegree order (complex half-degree)
`p.support.sup fun s ↦ max (splitLeft s).degree (splitRight s).degree` of a complex polynomial
`p : MvPolynomial (Fin n ⊕ Fin n) ℂ`, i.e., the maximum holomorphic or anti-holomorphic total
degree among monomials in `p.support`. -/
noncomputable def complexPolyHalfDegree {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) : ℕ :=
  p.support.sup fun s ↦ max (splitLeft s).degree (splitRight s).degree

/-- Definitional formula for `PaperLib.Optimization.ComplexMoment.complexPolyHalfDegree`. -/
theorem complexPolyHalfDegree_def {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexPolyHalfDegree p =
      p.support.sup fun s ↦ max (splitLeft s).degree (splitRight s).degree := by rfl

/-- Sum-based formula for `PaperLib.Optimization.ComplexMoment.complexPolyHalfDegree`. -/
theorem complexPolyHalfDegree_eq_sum_sup {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexPolyHalfDegree p =
      p.support.sup fun s ↦
        max ((splitLeft s).sum fun _ k ↦ k) ((splitRight s).sum fun _ k ↦ k) := by
  simp only [complexPolyHalfDegree_def, Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
    smul_eq_mul, mul_one]

@[simp] theorem complexPolyHalfDegree_zero {n : ℕ} :
    complexPolyHalfDegree (0 : MvPolynomial (Fin n ⊕ Fin n) ℂ) = 0 := by
  simp [complexPolyHalfDegree_def]

@[simp] theorem complexPolyHalfDegree_C {n : ℕ} (c : ℂ) :
    complexPolyHalfDegree (C c : MvPolynomial (Fin n ⊕ Fin n) ℂ) = 0 := by
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
  rw [mem_support_iff, coeff_C] at hs
  split_ifs at hs with hs0
  · subst hs0; simp
  · exact (hs rfl).elim

@[simp] theorem complexPolyHalfDegree_one {n : ℕ} :
    complexPolyHalfDegree (1 : MvPolynomial (Fin n ⊕ Fin n) ℂ) = 0 := by
  rw [← C_1, complexPolyHalfDegree_C]

/-- `complexPolyHalfDegree p ≤ k` iff every monomial `s ∈ p.support` has both holomorphic degree
`(splitLeft s).degree ≤ k` and anti-holomorphic degree `(splitRight s).degree ≤ k`. -/
theorem complexPolyHalfDegree_le_iff {n : ℕ} {p : MvPolynomial (Fin n ⊕ Fin n) ℂ} {k : ℕ} :
    complexPolyHalfDegree p ≤ k ↔
      ∀ s ∈ p.support, (splitLeft s).degree ≤ k ∧ (splitRight s).degree ≤ k := by
  simp only [complexPolyHalfDegree_def, Finset.sup_le_iff, max_le_iff]

/-- Every monomial `s ∈ p.support` has `(splitLeft s).degree ≤ complexPolyHalfDegree p`. -/
theorem degree_splitLeft_le_complexPolyHalfDegree {n : ℕ} {p : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    {s : (Fin n ⊕ Fin n) →₀ ℕ} (hs : s ∈ p.support) :
    (splitLeft s).degree ≤ complexPolyHalfDegree p :=
  (complexPolyHalfDegree_le_iff.mp le_rfl s hs).1

/-- Every monomial `s ∈ p.support` has `(splitRight s).degree ≤ complexPolyHalfDegree p`. -/
theorem degree_splitRight_le_complexPolyHalfDegree {n : ℕ} {p : MvPolynomial (Fin n ⊕ Fin n) ℂ}
    {s : (Fin n ⊕ Fin n) →₀ ℕ} (hs : s ∈ p.support) :
    (splitRight s).degree ≤ complexPolyHalfDegree p :=
  (complexPolyHalfDegree_le_iff.mp le_rfl s hs).2

/-- Every polynomial satisfies `p.totalDegree ≤ 2 * complexPolyHalfDegree p`. -/
theorem totalDegree_le_two_mul_complexPolyHalfDegree {n : ℕ}
    (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) : p.totalDegree ≤ 2 * complexPolyHalfDegree p := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]
  intro s hs
  have hl := degree_splitLeft_le_complexPolyHalfDegree hs
  have hr := degree_splitRight_le_complexPolyHalfDegree hs
  have hsum : s.sum (fun _ e ↦ e) = s.degree := by
    simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
  rw [hsum, ← degree_splitLeft_add_degree_splitRight s]
  omega

/-- Subadditivity of `complexPolyHalfDegree` under addition. -/
theorem complexPolyHalfDegree_add_le {n : ℕ} (p q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexPolyHalfDegree (p + q) ≤ max (complexPolyHalfDegree p) (complexPolyHalfDegree q) := by
  rw [complexPolyHalfDegree_le_iff]
  intro s hs
  rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hp | hq
  · exact ⟨(degree_splitLeft_le_complexPolyHalfDegree hp).trans (le_max_left _ _),
      (degree_splitRight_le_complexPolyHalfDegree hp).trans (le_max_left _ _)⟩
  · exact ⟨(degree_splitLeft_le_complexPolyHalfDegree hq).trans (le_max_right _ _),
      (degree_splitRight_le_complexPolyHalfDegree hq).trans (le_max_right _ _)⟩

@[simp] theorem complexPolyHalfDegree_neg {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexPolyHalfDegree (-p) = complexPolyHalfDegree p := by
  simp [complexPolyHalfDegree_def]

/-- Bound on `complexPolyHalfDegree (p - q)`. -/
theorem complexPolyHalfDegree_sub_le {n : ℕ} (p q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexPolyHalfDegree (p - q) ≤ max (complexPolyHalfDegree p) (complexPolyHalfDegree q) := by
  rw [sub_eq_add_neg, ← complexPolyHalfDegree_neg q]
  exact complexPolyHalfDegree_add_le p (-q)

/-- Complex scalar scaling does not increase `complexPolyHalfDegree`. -/
theorem complexPolyHalfDegree_smul_le {n : ℕ} (c : ℂ) (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexPolyHalfDegree (c • p) ≤ complexPolyHalfDegree p := by
  rw [complexPolyHalfDegree_le_iff]
  intro s hs
  have hp : s ∈ p.support := by
    rw [mem_support_iff] at hs ⊢
    intro h0
    apply hs
    simp [h0]
  exact ⟨degree_splitLeft_le_complexPolyHalfDegree hp,
    degree_splitRight_le_complexPolyHalfDegree hp⟩

/-- Subadditivity of `complexPolyHalfDegree` under multiplication. -/
theorem complexPolyHalfDegree_mul_le {n : ℕ} (p q : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexPolyHalfDegree (p * q) ≤ complexPolyHalfDegree p + complexPolyHalfDegree q := by
  rw [complexPolyHalfDegree_le_iff]
  intro s hs
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hs)
  simp only [splitLeft_add, splitRight_add, map_add]
  exact ⟨add_le_add (degree_splitLeft_le_complexPolyHalfDegree ha)
      (degree_splitLeft_le_complexPolyHalfDegree hb),
    add_le_add (degree_splitRight_le_complexPolyHalfDegree ha)
      (degree_splitRight_le_complexPolyHalfDegree hb)⟩

private lemma conjPoly_conjPoly_eq {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    conjPoly n (conjPoly n p) = p :=
  eq_of_forall_evalConj_eq fun z ↦ by simp

private lemma complexPolyHalfDegree_conjPoly_le {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexPolyHalfDegree (conjPoly n p) ≤ complexPolyHalfDegree p := by
  rw [complexPolyHalfDegree_le_iff]
  intro s hs
  have hswap : conjPoly n p =
      ∑ t ∈ p.support, monomial (Finsupp.mapDomain Sum.swap t) (star (p.coeff t)) := by
    conv_lhs => rw [p.as_sum, map_sum]
    exact Finset.sum_congr rfl fun t _ ↦ conjPoly_monomial t (p.coeff t)
  rw [hswap] at hs
  obtain ⟨t, ht, hst⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
  have hts : s = Finsupp.mapDomain Sum.swap t := by
    simpa using MvPolynomial.support_monomial_subset hst
  subst hts
  rw [splitLeft_mapDomain_swap, splitRight_mapDomain_swap]
  exact ⟨degree_splitRight_le_complexPolyHalfDegree ht,
    degree_splitLeft_le_complexPolyHalfDegree ht⟩

/-- Polynomial conjugation `conjPoly n` preserves `complexPolyHalfDegree`. -/
@[simp] theorem complexPolyHalfDegree_conjPoly {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℂ) :
    complexPolyHalfDegree (conjPoly n p) = complexPolyHalfDegree p := by
  refine le_antisymm (complexPolyHalfDegree_conjPoly_le p) ?_
  calc complexPolyHalfDegree p
      = complexPolyHalfDegree (conjPoly n (conjPoly n p)) := by rw [conjPoly_conjPoly_eq]
    _ ≤ complexPolyHalfDegree (conjPoly n p) := complexPolyHalfDegree_conjPoly_le _

/-- Every polynomial satisfying `IsBoundedDegreeHSOS d p` has `complexPolyHalfDegree p ≤ d`. -/
theorem IsBoundedDegreeHSOS.complexPolyHalfDegree_le {n d : ℕ}
    {p : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hp : IsBoundedDegreeHSOS d p) :
    complexPolyHalfDegree p ≤ d := by
  obtain ⟨Q, _, rfl⟩ := isBoundedDegreeHSOS_iff_exists_posSemidef.mp hp
  rw [complexGramPoly_def, complexPolyHalfDegree_le_iff]
  intro s hs
  obtain ⟨β, _, hs1⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs)
  obtain ⟨γ, _, hs2⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hs1)
  have hmem : s ∈ (C (Q β γ) * monomial (joinExp β.1 γ.1) (1 : ℂ)).support := hs2
  rw [C_mul_monomial] at hmem
  have hs_eq : s = joinExp β.1 γ.1 := by simpa using MvPolynomial.support_monomial_subset hmem
  subst hs_eq
  rw [splitLeft_joinExp, splitRight_joinExp]
  exact ⟨β.2, γ.2⟩

/-- Truncation dependency for `complexRiesz`: if `complexMomentMatrix n r y₁ =
complexMomentMatrix n r y₂` and `complexPolyHalfDegree p ≤ r`, then
`complexRiesz y₁ p = complexRiesz y₂ p`. -/
theorem complexRiesz_eq_of_complexMomentMatrix_eq {n r : ℕ}
    {y₁ y₂ : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ}
    (hM : complexMomentMatrix n r y₁ = complexMomentMatrix n r y₂)
    {p : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hp : complexPolyHalfDegree p ≤ r) :
    complexRiesz y₁ p = complexRiesz y₂ p := by
  rw [complexRiesz_apply, complexRiesz_apply]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg := complexPolyHalfDegree_le_iff.mp hp s hs
  have h_entry := congrArg (fun M ↦ M ⟨splitLeft s, hdeg.1⟩ ⟨splitRight s, hdeg.2⟩) hM
  simp only [complexMomentMatrix_apply] at h_entry
  rw [h_entry]

/-- Truncation dependency for `complexLocalizingMatrix`: if `complexMomentMatrix n r y₁ =
complexMomentMatrix n r y₂` and `d + complexPolyHalfDegree g ≤ r`, then
`complexLocalizingMatrix n d g y₁ = complexLocalizingMatrix n d g y₂`. -/
theorem complexLocalizingMatrix_eq_of_complexMomentMatrix_eq {n d r : ℕ}
    {y₁ y₂ : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ}
    (hM : complexMomentMatrix n r y₁ = complexMomentMatrix n r y₂)
    {g : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hg : d + complexPolyHalfDegree g ≤ r) :
    complexLocalizingMatrix n d g y₁ = complexLocalizingMatrix n d g y₂ := by
  ext β γ
  simp only [complexLocalizingMatrix_apply]
  refine complexRiesz_eq_of_complexMomentMatrix_eq hM ?_
  have hm : complexPolyHalfDegree (monomial (joinExp β.1 γ.1) (1 : ℂ)) ≤ d := by
    rw [complexPolyHalfDegree_le_iff]
    intro s hs
    have hs_eq : s = joinExp β.1 γ.1 := by simpa using MvPolynomial.support_monomial_subset hs
    subst hs_eq
    rw [splitLeft_joinExp, splitRight_joinExp]
    exact ⟨β.2, γ.2⟩
  exact (complexPolyHalfDegree_mul_le g _).trans (by omega)

namespace ComplexPop

variable {n m : ℕ}

/-- Feasible set `{z : Fin n → ℂ | ∀ j, 0 ≤ (evalConj z (P.constr j)).re}` of a complex POP. -/
def feasibleSet (P : ComplexPop n m) : Set (Fin n → ℂ) :=
  {z | ∀ j : Fin m, 0 ≤ (evalConj z (P.constr j)).re}

/-- Definitional equality for `ComplexPop.feasibleSet`. -/
theorem feasibleSet_def (P : ComplexPop n m) :
    P.feasibleSet = {z | ∀ j : Fin m, 0 ≤ (evalConj z (P.constr j)).re} := by rfl

@[grind =] theorem mem_feasibleSet_iff {P : ComplexPop n m} {z : Fin n → ℂ} :
    z ∈ P.feasibleSet ↔ ∀ j : Fin m, 0 ≤ (evalConj z (P.constr j)).re := Iff.rfl

/-- Exact optimal value of `P` in `EReal`:
`sInf {((evalConj z P.obj).re : EReal) | z ∈ feasibleSet}`. -/
noncomputable def optVal (P : ComplexPop n m) : EReal :=
  sInf ((fun z : Fin n → ℂ ↦ ((evalConj z P.obj).re : EReal)) '' P.feasibleSet)

/-- Definitional equality for `ComplexPop.optVal`. -/
theorem optVal_def (P : ComplexPop n m) :
    P.optVal = sInf ((fun z : Fin n → ℂ ↦ ((evalConj z P.obj).re : EReal)) '' P.feasibleSet) := by
  rfl

/-- Any feasible point upper-bounds `P.optVal`. -/
theorem optVal_le_of_mem {P : ComplexPop n m} {z : Fin n → ℂ} (hz : z ∈ P.feasibleSet) :
    P.optVal ≤ ((evalConj z P.obj).re : EReal) :=
  sInf_le ⟨z, hz, rfl⟩

/-- Complex bidegree order `complexPolyHalfDegree (P.constr j)` of the `j`-th constraint
polynomial of `P`. -/
noncomputable def constrOrder (P : ComplexPop n m) (j : Fin m) : ℕ :=
  complexPolyHalfDegree (P.constr j)

/-- Definitional formula for `ComplexPop.constrOrder`. -/
theorem constrOrder_def (P : ComplexPop n m) (j : Fin m) :
    P.constrOrder j = complexPolyHalfDegree (P.constr j) := by rfl

/-- Minimal dense relaxation order `max (complexPolyHalfDegree P.obj) (sup_j constrOrder j)`
of `P`. -/
noncomputable def minOrder (P : ComplexPop n m) : ℕ :=
  max (complexPolyHalfDegree P.obj) (Finset.univ.sup P.constrOrder)

/-- Definitional formula for `ComplexPop.minOrder`. -/
theorem minOrder_def (P : ComplexPop n m) :
    P.minOrder = max (complexPolyHalfDegree P.obj) (Finset.univ.sup P.constrOrder) := by rfl

theorem complexPolyHalfDegree_obj_le_minOrder (P : ComplexPop n m) :
    complexPolyHalfDegree P.obj ≤ P.minOrder :=
  le_max_left _ _

theorem constrOrder_le_minOrder (P : ComplexPop n m) (j : Fin m) :
    P.constrOrder j ≤ P.minOrder :=
  (Finset.le_sup (f := P.constrOrder) (Finset.mem_univ j)).trans (le_max_right _ _)

/-- Dense moment-relaxation primal feasibility at order `r` for a moment sequence `y`:
`P.minOrder ≤ r` (so `r - constrOrder j` is non-truncating and both `L_y(obj)` and
`M_{r - constrOrder j}(g_j y)` depend only on `M_r(y)`), `y` is Hermitian with `y (0, 0) = 1`,
`M_r(y) ⪰ 0`, and `M_{r - constrOrder j}(g_j y) ⪰ 0` for every `j : Fin m`. -/
def IsDensePrimalFeasible (P : ComplexPop n m) (r : ℕ)
    (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) : Prop :=
  P.minOrder ≤ r ∧ IsHermitianSeq y ∧ y (0, 0) = 1 ∧ (complexMomentMatrix n r y).PosSemidef ∧
    ∀ j : Fin m, (complexLocalizingMatrix n (r - P.constrOrder j) (P.constr j) y).PosSemidef

/-- Definitional equality for `ComplexPop.IsDensePrimalFeasible`. -/
theorem isDensePrimalFeasible_def (P : ComplexPop n m) (r : ℕ)
    (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) :
    P.IsDensePrimalFeasible r y =
      (P.minOrder ≤ r ∧ IsHermitianSeq y ∧ y (0, 0) = 1 ∧
        (complexMomentMatrix n r y).PosSemidef ∧
        ∀ j : Fin m,
          (complexLocalizingMatrix n (r - P.constrOrder j) (P.constr j) y).PosSemidef) := by
  rfl

@[grind =] theorem isDensePrimalFeasible_iff {P : ComplexPop n m} {r : ℕ}
    {y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ} :
    P.IsDensePrimalFeasible r y ↔
      P.minOrder ≤ r ∧ IsHermitianSeq y ∧ y (0, 0) = 1 ∧
        (complexMomentMatrix n r y).PosSemidef ∧
        ∀ j : Fin m,
          (complexLocalizingMatrix n (r - P.constrOrder j) (P.constr j) y).PosSemidef :=
  Iff.rfl

/-- Dense primal feasibility depends only on the order-`r` truncated moment matrix `M_r(y)`
(together with `IsHermitianSeq y`). -/
theorem isDensePrimalFeasible_iff_of_complexMomentMatrix_eq {P : ComplexPop n m} {r : ℕ}
    {y₁ y₂ : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ}
    (hy₁ : IsHermitianSeq y₁) (hy₂ : IsHermitianSeq y₂)
    (hM : complexMomentMatrix n r y₁ = complexMomentMatrix n r y₂) :
    P.IsDensePrimalFeasible r y₁ ↔ P.IsDensePrimalFeasible r y₂ := by
  have h0 : (0 : Fin n →₀ ℕ).degree ≤ r := by simp
  have hy0 : y₁ (0, 0) = y₂ (0, 0) := by
    have := congrArg (fun M ↦ M ⟨0, h0⟩ ⟨0, h0⟩) hM
    simpa [complexMomentMatrix_apply] using this
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine ⟨h.1, hy₂, hy0.symm.trans h.2.2.1, hM ▸ h.2.2.2.1, fun j ↦ ?_⟩
    have hj : (r - P.constrOrder j) + P.constrOrder j ≤ r := by
      have := (P.constrOrder_le_minOrder j).trans h.1
      omega
    rw [← complexLocalizingMatrix_eq_of_complexMomentMatrix_eq hM hj]
    exact h.2.2.2.2 j
  · refine ⟨h.1, hy₁, hy0.trans h.2.2.1, hM.symm ▸ h.2.2.2.1, fun j ↦ ?_⟩
    have hj : (r - P.constrOrder j) + P.constrOrder j ≤ r := by
      have := (P.constrOrder_le_minOrder j).trans h.1
      omega
    rw [complexLocalizingMatrix_eq_of_complexMomentMatrix_eq hM hj]
    exact h.2.2.2.2 j

/-- Dense order-`r` moment-relaxation optimal value in `EReal`. -/
noncomputable def densePrimalOptVal (P : ComplexPop n m) (r : ℕ) : EReal :=
  sInf ((fun y ↦ ((complexRiesz y P.obj).re : EReal)) '' {y | P.IsDensePrimalFeasible r y})

/-- Definitional equality for `ComplexPop.densePrimalOptVal`. -/
theorem densePrimalOptVal_def (P : ComplexPop n m) (r : ℕ) :
    P.densePrimalOptVal r =
      sInf ((fun y ↦ ((complexRiesz y P.obj).re : EReal)) ''
        {y | P.IsDensePrimalFeasible r y}) := by rfl

/-- Dense HSOS dual feasibility at order `r` for `lam : ℝ`:
`P.minOrder ≤ r` and `P.obj - C (lam : ℂ) = σ₀ + ∑ j, P.constr j * σ j` for some `σ₀ ∈ HSOS_r`
and `σ j ∈ HSOS_{r - constrOrder j}`. -/
def IsDenseDualFeasible (P : ComplexPop n m) (r : ℕ) (lam : ℝ) : Prop :=
  P.minOrder ≤ r ∧
    ∃ (σ₀ : MvPolynomial (Fin n ⊕ Fin n) ℂ) (σ : Fin m → MvPolynomial (Fin n ⊕ Fin n) ℂ),
      IsBoundedDegreeHSOS r σ₀ ∧
        (∀ j : Fin m, IsBoundedDegreeHSOS (r - P.constrOrder j) (σ j)) ∧
        P.obj - C (lam : ℂ) = σ₀ + ∑ j : Fin m, P.constr j * σ j

/-- Definitional equality for `ComplexPop.IsDenseDualFeasible`. -/
theorem isDenseDualFeasible_def (P : ComplexPop n m) (r : ℕ) (lam : ℝ) :
    P.IsDenseDualFeasible r lam =
      (P.minOrder ≤ r ∧
        ∃ (σ₀ : MvPolynomial (Fin n ⊕ Fin n) ℂ) (σ : Fin m → MvPolynomial (Fin n ⊕ Fin n) ℂ),
          IsBoundedDegreeHSOS r σ₀ ∧
            (∀ j : Fin m, IsBoundedDegreeHSOS (r - P.constrOrder j) (σ j)) ∧
            P.obj - C (lam : ℂ) = σ₀ + ∑ j : Fin m, P.constr j * σ j) := by rfl

@[grind =] theorem isDenseDualFeasible_iff {P : ComplexPop n m} {r : ℕ} {lam : ℝ} :
    P.IsDenseDualFeasible r lam ↔
      P.minOrder ≤ r ∧
        ∃ (σ₀ : MvPolynomial (Fin n ⊕ Fin n) ℂ) (σ : Fin m → MvPolynomial (Fin n ⊕ Fin n) ℂ),
          IsBoundedDegreeHSOS r σ₀ ∧
            (∀ j : Fin m, IsBoundedDegreeHSOS (r - P.constrOrder j) (σ j)) ∧
            P.obj - C (lam : ℂ) = σ₀ + ∑ j : Fin m, P.constr j * σ j := Iff.rfl

/-- Dense order-`r` HSOS dual optimal value in `EReal`. -/
noncomputable def denseDualOptVal (P : ComplexPop n m) (r : ℕ) : EReal :=
  sSup ((fun lam : ℝ ↦ (lam : EReal)) '' {lam | P.IsDenseDualFeasible r lam})

/-- Definitional equality for `ComplexPop.denseDualOptVal`. -/
theorem denseDualOptVal_def (P : ComplexPop n m) (r : ℕ) :
    P.denseDualOptVal r =
      sSup ((fun lam : ℝ ↦ (lam : EReal)) '' {lam | P.IsDenseDualFeasible r lam}) := by rfl

/-- Pointwise weak duality between dense dual and dense primal relaxations at order `r`. -/
theorem dense_weak_duality {P : ComplexPop n m} {r : ℕ} {lam : ℝ}
    {y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ} (hlam : P.IsDenseDualFeasible r lam)
    (hy : P.IsDensePrimalFeasible r y) : lam ≤ (complexRiesz y P.obj).re := by
  obtain ⟨_, σ₀, σ, hσ₀, hσ, heq⟩ := hlam
  obtain ⟨_, hy_herm, hy0, hM, hL⟩ := hy
  have hdiff : complexRiesz y P.obj - (lam : ℂ) =
      complexRiesz y σ₀ + ∑ j : Fin m, complexRiesz y (P.constr j * σ j) := by
    calc complexRiesz y P.obj - (lam : ℂ)
        = complexRiesz y (P.obj - C (lam : ℂ)) := by
          rw [map_sub, complexRiesz_C, hy0, mul_one]
      _ = complexRiesz y (σ₀ + ∑ j : Fin m, P.constr j * σ j) := by rw [heq]
      _ = complexRiesz y σ₀ + ∑ j : Fin m, complexRiesz y (P.constr j * σ j) := by
          rw [map_add, map_sum]
  have hre : (complexRiesz y P.obj).re - lam =
      (complexRiesz y σ₀).re + ∑ j : Fin m, (complexRiesz y (P.constr j * σ j)).re := by
    have := congrArg Complex.re hdiff
    simpa [Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.re_sum] using this
  have h0 : 0 ≤ (complexRiesz y σ₀).re :=
    (posSemidef_complexMomentMatrix_iff hy_herm).mp hM σ₀ hσ₀
  have hj : ∀ j : Fin m, 0 ≤ (complexRiesz y (P.constr j * σ j)).re := fun j ↦
    (posSemidef_complexLocalizingMatrix_iff (P.constr_hermitian j) hy_herm).mp (hL j)
      (σ j) (hσ j)
  linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin m))) fun j _ ↦ hj j]

/-- **Dense Hierarchy Weak Duality**: `denseDualOptVal P r ≤ densePrimalOptVal P r` for every
relaxation order `r` (vacuously `⊥ ≤ ⊤` when `r < P.minOrder`). -/
theorem denseDualOptVal_le_densePrimalOptVal (P : ComplexPop n m) (r : ℕ) :
    P.denseDualOptVal r ≤ P.densePrimalOptVal r := by
  rw [denseDualOptVal_def, densePrimalOptVal_def]
  refine sSup_le ?_
  rintro _ ⟨lam, hlam, rfl⟩
  refine le_sInf ?_
  rintro _ ⟨y, hy, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (dense_weak_duality hlam hy)

/-- Every feasible point `z ∈ P.feasibleSet` yields a dense primal feasible moment sequence
`pointMomentSeq z` at every relaxation order `r ≥ P.minOrder`. -/
theorem isDensePrimalFeasible_pointMomentSeq {P : ComplexPop n m} {r : ℕ} (hr : P.minOrder ≤ r)
    {z : Fin n → ℂ} (hz : z ∈ P.feasibleSet) :
    P.IsDensePrimalFeasible r (pointMomentSeq z) :=
  ⟨hr, isHermitianSeq_pointMomentSeq z, pointMomentSeq_zero_zero z,
    posSemidef_complexMomentMatrix_pointMomentSeq n r z,
    fun j ↦ posSemidef_complexLocalizingMatrix_pointMomentSeq_of_nonneg
      (d := r - P.constrOrder j) (P.constr_hermitian j) (hz j)⟩

/-- **Relaxation Lower Bound**: `densePrimalOptVal P r ≤ P.optVal` for every relaxation order
`r ≥ P.minOrder`. -/
theorem densePrimalOptVal_le_optVal (P : ComplexPop n m) {r : ℕ} (hr : P.minOrder ≤ r) :
    P.densePrimalOptVal r ≤ P.optVal := by
  rw [densePrimalOptVal_def, optVal_def]
  refine le_sInf ?_
  rintro _ ⟨z, hz, rfl⟩
  refine sInf_le ⟨pointMomentSeq z, isDensePrimalFeasible_pointMomentSeq hr hz, ?_⟩
  simp only [complexRiesz_pointMomentSeq]

private def complexIndexCast {n d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    BoundedDegreeIndex (Fin n) d₁ → BoundedDegreeIndex (Fin n) d₂ :=
  fun β ↦ ⟨β.1, β.2.trans hd⟩

private lemma complexMomentMatrix_submatrix_eq {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) :
    (complexMomentMatrix n d₂ y).submatrix
        (complexIndexCast hd) (complexIndexCast hd) =
      complexMomentMatrix n d₁ y := by
  ext β γ; rfl

private lemma complexLocalizingMatrix_submatrix_eq {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (g : MvPolynomial (Fin n ⊕ Fin n) ℂ) (y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ) :
    (complexLocalizingMatrix n d₂ g y).submatrix
        (complexIndexCast hd) (complexIndexCast hd) =
      complexLocalizingMatrix n d₁ g y := by
  ext β γ; rfl

/-- Monotonicity of dense primal feasibility with respect to relaxation order
`P.minOrder ≤ r₁ ≤ r₂`. -/
theorem IsDensePrimalFeasible.mono {P : ComplexPop n m} {r₁ r₂ : ℕ}
    (hr₁ : P.minOrder ≤ r₁) (hr : r₁ ≤ r₂)
    {y : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) → ℂ} (hy : P.IsDensePrimalFeasible r₂ y) :
    P.IsDensePrimalFeasible r₁ y := by
  refine ⟨hr₁, hy.2.1, hy.2.2.1, ?_, fun j ↦ ?_⟩
  · rw [← complexMomentMatrix_submatrix_eq hr y]
    exact hy.2.2.2.1.submatrix _
  · rw [← complexLocalizingMatrix_submatrix_eq (Nat.sub_le_sub_right hr _) (P.constr j) y]
    exact (hy.2.2.2.2 j).submatrix _

/-- **Dense Primal Hierarchy Monotonicity**: `densePrimalOptVal P r₁ ≤ densePrimalOptVal P r₂`
whenever `P.minOrder ≤ r₁ ≤ r₂`. -/
theorem densePrimalOptVal_mono (P : ComplexPop n m) {r₁ r₂ : ℕ}
    (hr₁ : P.minOrder ≤ r₁) (hr : r₁ ≤ r₂) :
    P.densePrimalOptVal r₁ ≤ P.densePrimalOptVal r₂ := by
  rw [densePrimalOptVal_def, densePrimalOptVal_def]
  refine le_sInf ?_
  rintro _ ⟨y, hy, rfl⟩
  exact sInf_le ⟨y, IsDensePrimalFeasible.mono (P := P) hr₁ hr hy, rfl⟩

/-- Monotonicity of dense dual feasibility with respect to relaxation order `r₁ ≤ r₂`. -/
theorem IsDenseDualFeasible.mono {P : ComplexPop n m} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {lam : ℝ}
    (hlam : P.IsDenseDualFeasible r₁ lam) : P.IsDenseDualFeasible r₂ lam := by
  obtain ⟨hr₁, σ₀, σ, hσ₀, hσ, heq⟩ := hlam
  exact ⟨hr₁.trans hr, σ₀, σ, hσ₀.mono hr, fun j ↦ (hσ j).mono (Nat.sub_le_sub_right hr _), heq⟩

/-- **Dense Dual Hierarchy Monotonicity**: `denseDualOptVal P r₁ ≤ denseDualOptVal P r₂`
whenever `r₁ ≤ r₂`. -/
theorem denseDualOptVal_mono (P : ComplexPop n m) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    P.denseDualOptVal r₁ ≤ P.denseDualOptVal r₂ := by
  rw [denseDualOptVal_def, denseDualOptVal_def]
  refine sSup_le ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact le_sSup ⟨lam, IsDenseDualFeasible.mono (P := P) hr hlam, rfl⟩

end ComplexPop

end ComplexPopTheory

/-! ### Section 4: Nontrivial `Fin 2` positive and negative witnesses -/

section Witnesses

/-- Positive HSOS witness on `Fin 2`: `normSqPoly 2 = |z₀|² + |z₁|²` satisfies
`IsBoundedDegreeHSOS 1`. -/
theorem isBoundedDegreeHSOS_normSqPoly_two :
    IsBoundedDegreeHSOS 1 (normSqPoly 2) := by
  rw [isBoundedDegreeHSOS_iff]
  refine ⟨2, X, fun i ↦ by simp, ?_⟩
  rw [normSqPoly_def]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [hermitianSq_X]

private lemma coeff_normSqPoly_two_e00 :
    (normSqPoly 2).coeff (Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inr 0) 1) = 1 := by
  have h00 : ((X (Sum.inl (0 : Fin 2)) : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ) *
      X (Sum.inr 0)).coeff (Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inr 0) 1) = 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      coeff_monomial, ite_eq_left_iff]
    intro hne; exact (hne rfl).elim
  have h11 : ((X (Sum.inl (1 : Fin 2)) : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ) *
      X (Sum.inr 1)).coeff (Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inr 0) 1) = 0 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      coeff_monomial, ite_eq_right_iff]
    intro heq
    have := congrArg (fun s : (Fin 2 ⊕ Fin 2) →₀ ℕ ↦ s (Sum.inl 0)) heq
    simp at this
  rw [normSqPoly_def, Fin.sum_univ_two]
  change ((X (Sum.inl (0 : Fin 2)) : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ) * X (Sum.inr 0)).coeff _ +
    ((X (Sum.inl (1 : Fin 2)) : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ) * X (Sum.inr 1)).coeff _ = 1
  rw [h00, h11, add_zero]

private lemma two_le_totalDegree_of_coeff_e00_ne_zero {p : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ}
    (hp : p.coeff (Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inr 0) 1) ≠ 0) :
    2 ≤ p.totalDegree := by
  have hmem : Finsupp.single (Sum.inl (0 : Fin 2)) 1 + Finsupp.single (Sum.inr 0) 1 ∈ p.support :=
    mem_support_iff.mpr hp
  have hle := MvPolynomial.le_totalDegree hmem
  rw [show Finsupp.single (Sum.inl (0 : Fin 2)) 1 + Finsupp.single (Sum.inr 0) 1 =
      joinExp (Finsupp.single 0 1) (Finsupp.single 0 1) from by
        ext x; cases x with
        | inl i => simp [joinExp_apply_inl, Finsupp.single_apply]
        | inr i => simp [joinExp_apply_inr, Finsupp.single_apply]] at hle
  change (joinExp (Finsupp.single (0 : Fin 2) 1) (Finsupp.single 0 1)).degree ≤ p.totalDegree at hle
  rw [degree_joinExp] at hle
  simpa only [Finsupp.degree_single] using hle

/-- Degree-sharpness witness on `Fin 2`: `normSqPoly 2` is not `IsBoundedDegreeHSOS 0`. -/
theorem not_isBoundedDegreeHSOS_zero_normSqPoly_two :
    ¬ IsBoundedDegreeHSOS 0 (normSqPoly 2) := by
  intro h
  have hge := two_le_totalDegree_of_coeff_e00_ne_zero
    (by rw [coeff_normSqPoly_two_e00]; exact one_ne_zero)
  have hle := h.totalDegree_le
  omega

/-- Negative HSOS witness on `Fin 2`: `-1` is never `IsBoundedDegreeHSOS d` for any `d : ℕ`. -/
theorem not_isBoundedDegreeHSOS_neg_one_fin_two (d : ℕ) :
    ¬ IsBoundedDegreeHSOS d (-1 : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ) := by
  intro h
  have hev := h.evalConj_re_nonneg 0
  simp only [map_neg, map_one, Complex.neg_re, Complex.one_re] at hev
  linarith

/-- Negative indefinite witness on `Fin 2`: `|z₀|² - |z₁|²` is never `IsBoundedDegreeHSOS d` for
any `d : ℕ`. -/
theorem not_isBoundedDegreeHSOS_indefinite_fin_two (d : ℕ) :
    ¬ IsBoundedDegreeHSOS d
      (hermitianSq (X (0 : Fin 2)) - hermitianSq (X (1 : Fin 2))) := by
  intro h
  have hev := h.evalConj_re_nonneg ![0, 1]
  simp only [map_sub, evalConj_hermitianSq, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.normSq_zero, Complex.normSq_one, Complex.ofReal_zero, Complex.ofReal_one, zero_sub,
    Complex.neg_re, Complex.one_re] at hev
  linarith

/-- Non-balanced Hermitian polynomial witness on `Fin 2`: `z₀² + w₀²` has `totalDegree = 2`
(real half-degree ceiling `1`), yet its complex bidegree order is `2`. -/
theorem complexPolyHalfDegree_nonbalanced_two :
    complexPolyHalfDegree
      ((X (Sum.inl (0 : Fin 2)) : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ) ^ 2 +
        X (Sum.inr 0) ^ 2) = 2 := by
  refine le_antisymm ?_ ?_
  · refine (complexPolyHalfDegree_add_le _ _).trans (max_le ?_ ?_)
    · rw [sq]
      refine (complexPolyHalfDegree_mul_le _ _).trans ?_
      have hx : complexPolyHalfDegree (X (Sum.inl (0 : Fin 2)) : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ) ≤
          1 := by
        rw [complexPolyHalfDegree_le_iff]
        intro s hs
        have hseq : s = Finsupp.single (Sum.inl 0) 1 := by
          simpa [MvPolynomial.X] using MvPolynomial.support_monomial_subset hs
        subst hseq
        simp [splitLeft_def, splitRight_def, Finsupp.degree_single]
      omega
    · rw [sq]
      refine (complexPolyHalfDegree_mul_le _ _).trans ?_
      have hx : complexPolyHalfDegree (X (Sum.inr (0 : Fin 2)) : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ) ≤
          1 := by
        rw [complexPolyHalfDegree_le_iff]
        intro s hs
        have hseq : s = Finsupp.single (Sum.inr 0) 1 := by
          simpa [MvPolynomial.X] using MvPolynomial.support_monomial_subset hs
        subst hseq
        simp [splitLeft_def, splitRight_def, Finsupp.degree_single]
      omega
  · have hmem : Finsupp.single (Sum.inl (0 : Fin 2)) 2 ∈
        ((X (Sum.inl (0 : Fin 2)) : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ) ^ 2 +
          X (Sum.inr 0) ^ 2).support := by
      rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        coeff_X_pow, coeff_X_pow]
      have hne : (Finsupp.single (Sum.inr (0 : Fin 2)) 2 : (Fin 2 ⊕ Fin 2) →₀ ℕ) ≠
          Finsupp.single (Sum.inl (0 : Fin 2)) 2 := by
        intro h
        have h0 := congrArg (fun f : (Fin 2 ⊕ Fin 2) →₀ ℕ ↦ f (Sum.inl (0 : Fin 2))) h
        simp at h0
      simp [hne]
    have hle := degree_splitLeft_le_complexPolyHalfDegree hmem
    simpa [splitLeft_def, Finsupp.degree_single] using hle

/-- Canonical `ℂ²` unit-ball minimization problem: minimize `|z₀|² + |z₁|²` subject to
`1 - (|z₀|² + |z₁|²) ≥ 0`. -/
noncomputable def unitBallNormSqPop : ComplexPop 2 1 where
  obj := normSqPoly 2
  constr _ := 1 - normSqPoly 2
  obj_hermitian := (isHermitianSOS_normSqPoly 2).isHermitianPoly
  constr_hermitian _ := isHermitianPoly_one.sub (isHermitianSOS_normSqPoly 2).isHermitianPoly

private lemma one_le_complexPolyHalfDegree_of_coeff_e00_ne_zero
    {p : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ}
    (hp : p.coeff (Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inr 0) 1) ≠ 0) :
    1 ≤ complexPolyHalfDegree p := by
  have hmem : Finsupp.single (Sum.inl (0 : Fin 2)) 1 + Finsupp.single (Sum.inr 0) 1 ∈ p.support :=
    mem_support_iff.mpr hp
  have hle := degree_splitLeft_le_complexPolyHalfDegree hmem
  have hdeg : (splitLeft (Finsupp.single (Sum.inl (0 : Fin 2)) 1 +
      Finsupp.single (Sum.inr 0) 1)).degree = 1 := by
    rw [splitLeft_add]
    have h1 : splitLeft (Finsupp.single (Sum.inl (0 : Fin 2)) 1) = Finsupp.single 0 1 := by
      ext i; simp [splitLeft_apply, Finsupp.single_apply]
    have h2 : splitLeft (Finsupp.single (Sum.inr (0 : Fin 2)) 1) = 0 := by
      ext i; simp [splitLeft_apply]
    rw [h1, h2, add_zero, Finsupp.degree_single]
  omega

private lemma complexPolyHalfDegree_normSqPoly_two :
    complexPolyHalfDegree (normSqPoly 2) = 1 := by
  refine le_antisymm isBoundedDegreeHSOS_normSqPoly_two.complexPolyHalfDegree_le ?_
  exact one_le_complexPolyHalfDegree_of_coeff_e00_ne_zero
    (by rw [coeff_normSqPoly_two_e00]; exact one_ne_zero)

private lemma complexPolyHalfDegree_one_sub_normSqPoly_two :
    complexPolyHalfDegree (1 - normSqPoly 2) = 1 := by
  refine le_antisymm ?_ (one_le_complexPolyHalfDegree_of_coeff_e00_ne_zero ?_)
  · refine (complexPolyHalfDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact complexPolyHalfDegree_normSqPoly_two.le
  · have h1 : (1 : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ).coeff
        (Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inr 0) 1) = 0 := by
      rw [← C_1, coeff_C, ite_eq_right_iff]
      intro h
      have := congrArg (fun s : (Fin 2 ⊕ Fin 2) →₀ ℕ ↦ s (Sum.inl 0)) h.symm
      simp at this
    rw [coeff_sub, h1, zero_sub, coeff_normSqPoly_two_e00]
    norm_num

/-- The minimal relaxation order of `unitBallNormSqPop` is `1`. -/
theorem unitBallNormSqPop_minOrder : unitBallNormSqPop.minOrder = 1 := by
  rw [ComplexPop.minOrder_def, show unitBallNormSqPop.obj = normSqPoly 2 from rfl,
    complexPolyHalfDegree_normSqPoly_two]
  have hsup : Finset.univ.sup unitBallNormSqPop.constrOrder = 1 := by
    rw [Finset.univ_unique, Finset.sup_singleton, ComplexPop.constrOrder_def]
    change complexPolyHalfDegree (1 - normSqPoly 2) = 1
    exact complexPolyHalfDegree_one_sub_normSqPoly_two
  rw [hsup]; decide

/-- Positive complex feasibility witness: `(1/2, i/2)` lies in `unitBallNormSqPop.feasibleSet`. -/
theorem mem_feasibleSet_unitBallNormSqPop_complex :
    ![(1 : ℂ) / 2, Complex.I / 2] ∈ unitBallNormSqPop.feasibleSet := by
  intro j
  change 0 ≤ (evalConj ![(1 : ℂ) / 2, Complex.I / 2] (1 - normSqPoly 2)).re
  rw [map_sub, map_one, evalConj_normSqPoly, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_div, Complex.normSq_one,
    Complex.normSq_I, Complex.normSq_ofNat, Complex.sub_re, Complex.one_re, Complex.add_re,
    Complex.ofReal_re]
  norm_num

/-- Negative complex feasibility witness: `(1, i)` lies outside `unitBallNormSqPop.feasibleSet`. -/
theorem not_mem_feasibleSet_unitBallNormSqPop_complex :
    ![(1 : ℂ), Complex.I] ∉ unitBallNormSqPop.feasibleSet := by
  intro h
  have h0 := h 0
  change 0 ≤ (evalConj ![(1 : ℂ), Complex.I] (1 - normSqPoly 2)).re at h0
  rw [map_sub, map_one, evalConj_normSqPoly, Fin.sum_univ_two] at h0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_one, Complex.normSq_I,
    Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re] at h0
  norm_num at h0

/-- Positive dense primal moment witness at order `1` for `unitBallNormSqPop`. -/
theorem isDensePrimalFeasible_unitBallNormSqPop_pointMomentSeq :
    unitBallNormSqPop.IsDensePrimalFeasible 1
      (pointMomentSeq ![(1 : ℂ) / 2, Complex.I / 2]) :=
  ComplexPop.isDensePrimalFeasible_pointMomentSeq unitBallNormSqPop_minOrder.le
    mem_feasibleSet_unitBallNormSqPop_complex

/-- Negative dense primal moment witness: the point moment sequence of `(1, i)` violates
localizing-matrix PSDness for `unitBallNormSqPop` at order `1`. -/
theorem not_isDensePrimalFeasible_unitBallNormSqPop_outside :
    ¬ unitBallNormSqPop.IsDensePrimalFeasible 1
      (pointMomentSeq ![(1 : ℂ), Complex.I]) := by
  intro h
  have hL := h.2.2.2.2 0
  have hnn := (posSemidef_complexLocalizingMatrix_iff (unitBallNormSqPop.constr_hermitian 0)
    h.2.1).mp hL 1 (isBoundedDegreeHSOS_one _)
  rw [mul_one, complexRiesz_pointMomentSeq] at hnn
  exact not_mem_feasibleSet_unitBallNormSqPop_complex (fun _ ↦ hnn)

/-- Positive dense dual witness: `0` is order-`1` dense dual feasible for `unitBallNormSqPop`. -/
theorem isDenseDualFeasible_unitBallNormSqPop_zero :
    unitBallNormSqPop.IsDenseDualFeasible 1 0 := by
  refine ⟨unitBallNormSqPop_minOrder.le, normSqPoly 2, fun _ ↦ 0,
    isBoundedDegreeHSOS_normSqPoly_two, fun _ ↦ isBoundedDegreeHSOS_zero _, ?_⟩
  change normSqPoly 2 - C ((0 : ℝ) : ℂ) = normSqPoly 2 + ∑ _ : Fin 1, (1 - normSqPoly 2) * 0
  simp

/-- Negative dense dual witness: `1` is not order-`1` dense dual feasible for
`unitBallNormSqPop`. -/
theorem not_isDenseDualFeasible_unitBallNormSqPop_one :
    ¬ unitBallNormSqPop.IsDenseDualFeasible 1 1 := by
  intro h
  have hwd := ComplexPop.dense_weak_duality h
    (ComplexPop.isDensePrimalFeasible_pointMomentSeq unitBallNormSqPop_minOrder.le (z := 0)
      (fun _ ↦ by
        change 0 ≤ (evalConj (0 : Fin 2 → ℂ) (1 - normSqPoly 2)).re
        simp))
  have hz : (complexRiesz (pointMomentSeq (0 : Fin 2 → ℂ)) unitBallNormSqPop.obj).re = 0 := by
    rw [complexRiesz_pointMomentSeq]
    change (evalConj (0 : Fin 2 → ℂ) (normSqPoly 2)).re = 0
    simp
  linarith

/-- Exact order-`1` collapse witness for `unitBallNormSqPop`:
`denseDualOptVal 1 = 0 = densePrimalOptVal 1 = optVal`. -/
theorem unitBallNormSqPop_exact_collapse :
    unitBallNormSqPop.denseDualOptVal 1 = 0 ∧
      unitBallNormSqPop.densePrimalOptVal 1 = 0 ∧ unitBallNormSqPop.optVal = 0 := by
  have hzero_mem : (0 : Fin 2 → ℂ) ∈ unitBallNormSqPop.feasibleSet := fun _ ↦ by
    change 0 ≤ (evalConj (0 : Fin 2 → ℂ) (1 - normSqPoly 2)).re
    simp
  have hopt_le : unitBallNormSqPop.optVal ≤ 0 := by
    have h1 := ComplexPop.optVal_le_of_mem hzero_mem
    have hz : (evalConj (0 : Fin 2 → ℂ) unitBallNormSqPop.obj).re = 0 := by
      change (evalConj (0 : Fin 2 → ℂ) (normSqPoly 2)).re = 0
      simp
    simpa [hz] using h1
  have hdual_ge : (0 : EReal) ≤ unitBallNormSqPop.denseDualOptVal 1 := by
    rw [ComplexPop.denseDualOptVal_def]
    exact le_sSup ⟨0, isDenseDualFeasible_unitBallNormSqPop_zero, rfl⟩
  have h1 := unitBallNormSqPop.denseDualOptVal_le_densePrimalOptVal 1
  have h2 := unitBallNormSqPop.densePrimalOptVal_le_optVal unitBallNormSqPop_minOrder.le
  exact ⟨le_antisymm (h1.trans (h2.trans hopt_le)) hdual_ge,
    le_antisymm (h2.trans hopt_le) (hdual_ge.trans h1),
    le_antisymm hopt_le (hdual_ge.trans (h1.trans h2))⟩

/-- Canonical `ℂ²` unit-ball maximization-of-norm-squared problem (minimizing `-(|z₀|² + |z₁|²)`
subject to `1 - (|z₀|² + |z₁|²) ≥ 0`), where the constraint is active at optimality. -/
noncomputable def unitBallNegNormSqPop : ComplexPop 2 1 where
  obj := -normSqPoly 2
  constr _ := 1 - normSqPoly 2
  obj_hermitian := (isHermitianSOS_normSqPoly 2).isHermitianPoly.neg
  constr_hermitian _ := isHermitianPoly_one.sub (isHermitianSOS_normSqPoly 2).isHermitianPoly

private lemma unitBallNegNormSqPop_minOrder : unitBallNegNormSqPop.minOrder = 1 := by
  rw [ComplexPop.minOrder_def, show unitBallNegNormSqPop.obj = -normSqPoly 2 from rfl,
    complexPolyHalfDegree_neg, complexPolyHalfDegree_normSqPoly_two]
  have hsup : Finset.univ.sup unitBallNegNormSqPop.constrOrder = 1 := by
    rw [Finset.univ_unique, Finset.sup_singleton, ComplexPop.constrOrder_def]
    change complexPolyHalfDegree (1 - normSqPoly 2) = 1
    exact complexPolyHalfDegree_one_sub_normSqPoly_two
  rw [hsup]; decide

/-- Exact order-`1` collapse witness with active unit-sphere constraint:
`unitBallNegNormSqPop.denseDualOptVal 1 = -1 = densePrimalOptVal 1 = optVal`. -/
theorem unitBallNegNormSqPop_exact_collapse :
    unitBallNegNormSqPop.denseDualOptVal 1 = -1 ∧
      unitBallNegNormSqPop.densePrimalOptVal 1 = -1 ∧ unitBallNegNormSqPop.optVal = -1 := by
  have hpt_mem : ![(1 : ℂ), 0] ∈ unitBallNegNormSqPop.feasibleSet := fun _ ↦ by
    change 0 ≤ (evalConj ![(1 : ℂ), 0] (1 - normSqPoly 2)).re
    rw [map_sub, map_one, evalConj_normSqPoly, Fin.sum_univ_two]
    simp
  have hopt_le : unitBallNegNormSqPop.optVal ≤ -1 := by
    have h1 := ComplexPop.optVal_le_of_mem hpt_mem
    have hev : (evalConj ![(1 : ℂ), 0] unitBallNegNormSqPop.obj).re = -1 := by
      change (evalConj ![(1 : ℂ), 0] (-normSqPoly 2)).re = -1
      rw [map_neg, evalConj_normSqPoly, Fin.sum_univ_two]
      simp
    simpa [hev] using h1
  have hdual_feas : unitBallNegNormSqPop.IsDenseDualFeasible 1 (-1) := by
    refine ⟨unitBallNegNormSqPop_minOrder.le, 0, fun _ ↦ 1, isBoundedDegreeHSOS_zero _,
      fun _ ↦ isBoundedDegreeHSOS_one _, ?_⟩
    change -normSqPoly 2 - C ((-1 : ℝ) : ℂ) = 0 + ∑ _ : Fin 1, (1 - normSqPoly 2) * 1
    simp only [Complex.ofReal_neg, Complex.ofReal_one, map_neg, map_one, sub_neg_eq_add, zero_add,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, mul_one]
    ring
  have hdual_ge : (-1 : EReal) ≤ unitBallNegNormSqPop.denseDualOptVal 1 := by
    rw [ComplexPop.denseDualOptVal_def]
    exact le_sSup ⟨-1, hdual_feas, rfl⟩
  have h1 := unitBallNegNormSqPop.denseDualOptVal_le_densePrimalOptVal 1
  have h2 := unitBallNegNormSqPop.densePrimalOptVal_le_optVal unitBallNegNormSqPop_minOrder.le
  exact ⟨le_antisymm (h1.trans (h2.trans hopt_le)) hdual_ge,
    le_antisymm (h2.trans hopt_le) (hdual_ge.trans h1),
    le_antisymm hopt_le (hdual_ge.trans (h1.trans h2))⟩

end Witnesses

end PaperLib.Optimization.ComplexMoment
