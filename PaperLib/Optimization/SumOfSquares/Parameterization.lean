module

public import PaperLib.Geometry.RealAlgebraic.AlgebraicSet
public import PaperLib.Optimization.SumOfSquares.SOSConvex
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.AlgebraicDependence

/-!
# Polynomial Parameterizations, Zariski-Open Genericity Bridge, and Finite-Set Unique Minimizers

This module supplies the algebraic parameterizations, Zariski-open genericity bridge, and
finite-set generic uniqueness results underlying Zariski-open generic optimality for polynomial
and symmetric-matrix quadratic optimization:

1. **Zariski-open genericity bridge**: any Lebesgue-null semialgebraic bad locus in `ι → ℝ`
   (`[Fintype ι]`) has empty interior and is therefore contained in the zero locus of a nonzero
   multivariate polynomial (`exists_nonzero_poly_disjoint_of_isSemialgebraic_ae_notMem`), cutting
   out a nonempty Zariski-open good locus (`isOpen_zariskiTopology_setOf_eval_ne_zero`,
   `nonempty_setOf_eval_ne_zero`). Every semialgebraic subset of `ι → ℝ` (`[Finite ι]`) is Borel
   measurable (`isSemialgebraic_measurableSet`).
2. **Coefficient, linear-tilt, and symmetric-matrix parameterizations**: `polyOfCoeffs` maps
   `BoundedDegreeIndex σ d → ℝ` linearly onto polynomials of total degree at most `d`;
   `addLinearTilt` adds a linear perturbation `∑ i, C (b i) * X i`; `UpperTriIdx` and
   `symmMatrixOfUpper` parameterize real symmetric `N × N` matrices; `affineLift`,
   `affineLiftPoly`, and `symmQuadPoly` form quadratic polynomials
   `(affineLift x)ᵀ ((F + Fᵀ) / 2) (affineLift x)` in affine-lifted coordinates; and
   `anchorPairIdx` selects the anchor–coordinate upper-triangular entries realizing arbitrary
   linear tilts inside the symmetric-matrix family (`symmQuadPoly_single_anchorPairIdx`).
3. **Finite-set Zariski-open unique minimizer**: on any nonempty finite set `V ⊆ σ → ℝ`, a nonzero
   discriminant product yields a Zariski-open set of degree-`≤ d` objectives (`1 ≤ d`,
   `exists_zariskiOpen_uniqueMin_of_finite`) and symmetric-matrix quadratic objectives
   (`exists_zariskiOpen_uniqueMin_symmQuad_of_finite`) attaining a unique global minimizer on `V`.
4. **Nontrivial `Fin 2` witnesses**: positive and negative witnesses on `{![0, 0], ![1, 0]}`
   showing that the nonvanishing condition `eval c (X α₀) ≠ 0` characterizes unique global
   minimizers among degree-`≤ 1` objectives (`uniqueMin_twoPoints_fin_two_of_eval_ne_zero`,
   `not_uniqueMin_twoPoints_fin_two_of_eval_eq_zero`).

## Main declarations

- `Optimization.SumOfSquares.exists_nonzero_poly_disjoint_of_isSemialgebraic_ae_notMem`,
  `Optimization.SumOfSquares.isOpen_zariskiTopology_setOf_eval_ne_zero`,
  `Optimization.SumOfSquares.nonempty_setOf_eval_ne_zero`,
  `Optimization.SumOfSquares.isSemialgebraic_measurableSet`: Zariski-open genericity bridge and
  Borel measurability of semialgebraic sets.
- `Optimization.SumOfSquares.polyOfCoeffs`, `Optimization.SumOfSquares.addLinearTilt`,
  `Optimization.SumOfSquares.UpperTriIdx`, `Optimization.SumOfSquares.symmMatrixOfUpper`,
  `Optimization.SumOfSquares.affineLift`, `Optimization.SumOfSquares.affineLiftPoly`,
  `Optimization.SumOfSquares.symmQuadPoly`, `Optimization.SumOfSquares.anchorPairIdx`,
  `Optimization.SumOfSquares.anchorPairIdx_injective`,
  `Optimization.SumOfSquares.symmQuadPoly_single_anchorPairIdx`: objective parameterizations
  and anchor-pair tilt lemmas.
- `Optimization.SumOfSquares.exists_zariskiOpen_uniqueMin_of_finite`,
  `Optimization.SumOfSquares.exists_zariskiOpen_uniqueMin_symmQuad_of_finite`: finite-set
  Zariski-open unique minimizer theorems.
- `Optimization.SumOfSquares.uniqueMin_twoPoints_fin_two_of_eval_ne_zero`,
  `Optimization.SumOfSquares.not_uniqueMin_twoPoints_fin_two_of_eval_eq_zero`: nontrivial
  `Fin 2` positive and negative witnesses.
-/

@[expose] public section

open MeasureTheory MvPolynomial Set
open scoped Matrix

namespace Optimization.SumOfSquares

/-! ### Zariski-open genericity bridge -/

section ZariskiGenericity

/-- **Zariski-open genericity bridge**: if a semialgebraic bad locus `Bad ⊆ ι → ℝ` (`[Fintype ι]`)
is avoided almost everywhere with respect to Lebesgue measure, then `Bad` has empty interior and
hence lies inside the zero locus of a nonzero multivariate polynomial `R : MvPolynomial ι ℝ`. -/
theorem exists_nonzero_poly_disjoint_of_isSemialgebraic_ae_notMem {ι : Type*} [Fintype ι]
    {Bad : Set (ι → ℝ)} (hBad : TauCeti.IsSemialgebraic Bad)
    (hae : ∀ᵐ c : ι → ℝ ∂volume, c ∉ Bad) :
    ∃ R : MvPolynomial ι ℝ, R ≠ 0 ∧ ∀ c : ι → ℝ, eval c R ≠ 0 → c ∉ Bad := by
  have hvol : volume Bad = 0 := by
    rw [ae_iff] at hae
    have hset : {a : ι → ℝ | ¬ a ∉ Bad} = Bad := by
      ext c
      simp
    rwa [hset] at hae
  have hint : interior Bad = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_
    exact isOpen_interior.measure_ne_zero volume ⟨c, hc⟩
      (measure_mono_null interior_subset hvol)
  obtain ⟨R, hR0, hR⟩ := hBad.exists_ne_zero_polynomial_of_interior_eq_empty hint
  exact ⟨R, hR0, fun c hc hmem ↦ hc (hR c hmem)⟩

/-- The nonvanishing locus `{c : ι → ℝ | eval c R ≠ 0}` of any multivariate polynomial `R` is open
in the Zariski topology `MvPolynomial.zariskiTopology ℝ ι`. -/
theorem isOpen_zariskiTopology_setOf_eval_ne_zero {ι : Type*} (R : MvPolynomial ι ℝ) :
    @IsOpen (ι → ℝ) (MvPolynomial.zariskiTopology ℝ ι) {c : ι → ℝ | eval c R ≠ 0} := by
  rw [MvPolynomial.isOpen_zariskiTopology_iff, MvPolynomial.isAlgebraicSet_iff_exists_set_eval]
  exact ⟨{R}, by ext c; simp⟩

/-- The nonvanishing locus `{c : ι → ℝ | eval c R ≠ 0}` of any nonzero real multivariate polynomial
`R` is nonempty. -/
theorem nonempty_setOf_eval_ne_zero {ι : Type*} {R : MvPolynomial ι ℝ} (hR : R ≠ 0) :
    {c : ι → ℝ | eval c R ≠ 0}.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  apply hR
  refine MvPolynomial.funext fun c ↦ ?_
  have hc : c ∉ {x : ι → ℝ | eval x R ≠ 0} := h ▸ notMem_empty c
  simpa only [mem_ofPred_eq, not_not, map_zero] using hc

/-- Every semialgebraic subset of a finite-dimensional real coordinate space `ι → ℝ` is
Borel measurable. -/
theorem isSemialgebraic_measurableSet {ι : Type*} [Finite ι] {s : Set (ι → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) : MeasurableSet s := by
  refine hs.induction (motive := MeasurableSet) (fun p ↦ ?_) (fun p ↦ ?_)
    (fun _ _ ih ↦ ih.compl) (fun _ _ _ _ ihs iht ↦ ihs.union iht)
  · exact (isClosed_singleton.preimage (continuous_eval p)).measurableSet
  · exact (isOpen_Ioi.preimage (continuous_eval p)).measurableSet

end ZariskiGenericity

/-! ### Coefficient maps, linear tilts, symmetric matrices, and affine-lifted quadratics -/

section Parameterizations

private lemma totalDegree_finset_sum_le {σ κ : Type*} (s : Finset κ)
    (f : κ → MvPolynomial σ ℝ) {n : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ n) :
    (∑ i ∈ s, f i).totalDegree ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans <|
      max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The real multivariate polynomial of total degree at most `d` determined by coefficient vector
`c : BoundedDegreeIndex σ d → ℝ`. -/
noncomputable def polyOfCoeffs {σ : Type*} [Fintype σ] (d : ℕ)
    (c : BoundedDegreeIndex σ d → ℝ) : MvPolynomial σ ℝ :=
  ∑ α : BoundedDegreeIndex σ d, C (c α) * monomial α.1 1

/-- Definitional formula for `Optimization.SumOfSquares.polyOfCoeffs`. -/
theorem polyOfCoeffs_def {σ : Type*} [Fintype σ] (d : ℕ) (c : BoundedDegreeIndex σ d → ℝ) :
    polyOfCoeffs d c = ∑ α : BoundedDegreeIndex σ d, C (c α) * monomial α.1 1 :=
  rfl

/-- Every polynomial `polyOfCoeffs d c` has total degree at most `d`. -/
theorem totalDegree_polyOfCoeffs_le {σ : Type*} [Fintype σ] (d : ℕ)
    (c : BoundedDegreeIndex σ d → ℝ) :
    (polyOfCoeffs d c).totalDegree ≤ d := by
  rw [polyOfCoeffs_def]
  refine totalDegree_finset_sum_le Finset.univ _ fun α _ ↦ ?_
  calc (C (c α) * monomial α.1 (1 : ℝ)).totalDegree
      ≤ (C (c α) : MvPolynomial σ ℝ).totalDegree + (monomial α.1 (1 : ℝ)).totalDegree :=
        totalDegree_mul _ _
    _ ≤ 0 + α.1.degree := by
        rw [totalDegree_C]
        exact Nat.add_le_add_left (totalDegree_monomial_le α.1 1) 0
    _ ≤ d := by simpa using α.2

/-- Pointwise evaluation of `polyOfCoeffs d c` pairs `c` against `monomialVec d x`. -/
@[simp, grind =]
theorem eval_polyOfCoeffs {σ : Type*} [Fintype σ] (d : ℕ) (c : BoundedDegreeIndex σ d → ℝ)
    (x : σ → ℝ) :
    eval x (polyOfCoeffs d c) = ∑ α : BoundedDegreeIndex σ d, c α * monomialVec d x α := by
  simp only [polyOfCoeffs_def, map_sum, map_mul, eval_C, eval_monomial_eq_monomialVec]

/-- The zero coefficient vector produces the zero polynomial. -/
@[simp]
theorem polyOfCoeffs_zero {σ : Type*} [Fintype σ] (d : ℕ) :
    polyOfCoeffs d (0 : BoundedDegreeIndex σ d → ℝ) = 0 := by
  simp [polyOfCoeffs_def]

/-- `Optimization.SumOfSquares.polyOfCoeffs` is additive in the coefficient vector. -/
@[simp]
theorem polyOfCoeffs_add {σ : Type*} [Fintype σ] (d : ℕ)
    (c₁ c₂ : BoundedDegreeIndex σ d → ℝ) :
    polyOfCoeffs d (c₁ + c₂) = polyOfCoeffs d c₁ + polyOfCoeffs d c₂ := by
  simp only [polyOfCoeffs_def, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- `Optimization.SumOfSquares.polyOfCoeffs` is homogeneous in the coefficient vector. -/
@[simp]
theorem polyOfCoeffs_smul {σ : Type*} [Fintype σ] (d : ℕ) (r : ℝ)
    (c : BoundedDegreeIndex σ d → ℝ) :
    polyOfCoeffs d (r • c) = r • polyOfCoeffs d c := by
  simp only [polyOfCoeffs_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum,
    smul_eq_C_mul, mul_assoc]

/-- Perturbation of a polynomial `f₀` by the linear form `∑ i, C (b i) * X i`. -/
noncomputable def addLinearTilt {σ : Type*} [Fintype σ] (f₀ : MvPolynomial σ ℝ) (b : σ → ℝ) :
    MvPolynomial σ ℝ :=
  f₀ + ∑ i : σ, C (b i) * X i

/-- Definitional formula for `Optimization.SumOfSquares.addLinearTilt`. -/
theorem addLinearTilt_def {σ : Type*} [Fintype σ] (f₀ : MvPolynomial σ ℝ) (b : σ → ℝ) :
    addLinearTilt f₀ b = f₀ + ∑ i : σ, C (b i) * X i :=
  rfl

/-- Evaluating `addLinearTilt f₀ b` at `x` adds `dotProduct b x` to `eval x f₀`. -/
@[simp, grind =]
theorem eval_addLinearTilt {σ : Type*} [Fintype σ] (f₀ : MvPolynomial σ ℝ) (b x : σ → ℝ) :
    eval x (addLinearTilt f₀ b) = eval x f₀ + dotProduct b x := by
  simp [addLinearTilt_def, dotProduct]

/-- Formal partial derivative of `addLinearTilt f₀ b` shifts `pderiv i f₀` by the constant `b i`. -/
@[simp, grind =]
theorem pderiv_addLinearTilt {σ : Type*} [Fintype σ] (f₀ : MvPolynomial σ ℝ) (b : σ → ℝ) (i : σ) :
    pderiv i (addLinearTilt f₀ b) = pderiv i f₀ + C (b i) := by
  classical
  simp [addLinearTilt_def, map_sum, pderiv_X, Pi.single_apply]

/-- Adding a linear tilt leaves the formal Hessian matrix unchanged. -/
@[simp]
theorem hessianMatrix_addLinearTilt {σ : Type*} [Fintype σ] (f₀ : MvPolynomial σ ℝ) (b : σ → ℝ) :
    hessianMatrix (addLinearTilt f₀ b) = hessianMatrix f₀ := by
  ext i j
  simp [hessianMatrix_apply]

/-- Zero linear tilt leaves `f₀` unchanged. -/
@[simp]
theorem addLinearTilt_zero {σ : Type*} [Fintype σ] (f₀ : MvPolynomial σ ℝ) :
    addLinearTilt f₀ 0 = f₀ := by
  simp [addLinearTilt_def]

/-- Upper-triangular index subtype `TauCeti.upperTriangle N` (`{(r, s) : Fin N × Fin N // r ≤ s}`)
parameterizing the entries of real symmetric `N × N` matrices. -/
abbrev UpperTriIdx (N : ℕ) := TauCeti.upperTriangle N

/-- The real symmetric `N × N` matrix whose upper-triangular entries `r ≤ s` are given by `u`,
defined via `(TauCeti.symmetricCoordinates N).symm`. -/
noncomputable def symmMatrixOfUpper {N : ℕ} (u : UpperTriIdx N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  ((TauCeti.symmetricCoordinates N).symm u : Matrix (Fin N) (Fin N) ℝ)

/-- Definitional formula for `Optimization.SumOfSquares.symmMatrixOfUpper`. -/
theorem symmMatrixOfUpper_def {N : ℕ} (u : UpperTriIdx N → ℝ) :
    symmMatrixOfUpper u = ((TauCeti.symmetricCoordinates N).symm u : Matrix (Fin N) (Fin N) ℝ) :=
  rfl

/-- Upper-triangular entry formula for `Optimization.SumOfSquares.symmMatrixOfUpper`. -/
@[simp]
theorem symmMatrixOfUpper_apply_of_le {N : ℕ} (u : UpperTriIdx N → ℝ) {r s : Fin N} (h : r ≤ s) :
    symmMatrixOfUpper u r s = u ⟨(r, s), h⟩ :=
  TauCeti.coe_symmetricCoordinates_symm_apply_of_le N u h

/-- Every matrix constructed by `Optimization.SumOfSquares.symmMatrixOfUpper` is symmetric. -/
theorem symmMatrixOfUpper_isSymm {N : ℕ} (u : UpperTriIdx N → ℝ) :
    (symmMatrixOfUpper u).IsSymm :=
  selfAdjoint.transpose_coe ((TauCeti.symmetricCoordinates N).symm u)

/-- Strictly lower-triangular entry formula for `Optimization.SumOfSquares.symmMatrixOfUpper`. -/
@[simp]
theorem symmMatrixOfUpper_apply_of_lt {N : ℕ} (u : UpperTriIdx N → ℝ) {r s : Fin N} (h : s < r) :
    symmMatrixOfUpper u r s = u ⟨(s, r), h.le⟩ := by
  have hsym : symmMatrixOfUpper u r s = symmMatrixOfUpper u s r :=
    (congrFun (congrFun (symmMatrixOfUpper_isSymm u) r) s).symm
  exact hsym.trans (symmMatrixOfUpper_apply_of_le u h.le)

/-- Every real symmetric `N × N` matrix arises from a unique upper-triangular parameter vector
`u : UpperTriIdx N → ℝ`. -/
theorem symmMatrixOfUpper_surj {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) :
    ∃! u : UpperTriIdx N → ℝ, symmMatrixOfUpper u = A := by
  let A_sa : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ) :=
    ⟨A, Matrix.isHermitian_iff_isSymm.mpr hA⟩
  refine ⟨TauCeti.symmetricCoordinates N A_sa, ?_, ?_⟩
  · exact congrArg Subtype.val ((TauCeti.symmetricCoordinates N).symm_apply_apply A_sa)
  · intro u hu
    have hu_sa : (TauCeti.symmetricCoordinates N).symm u = A_sa := Subtype.ext hu
    exact ((TauCeti.symmetricCoordinates N).symm_apply_eq).mp hu_sa

/-- Zero upper-triangular parameter gives the zero matrix. -/
@[simp]
theorem symmMatrixOfUpper_zero (N : ℕ) :
    symmMatrixOfUpper (0 : UpperTriIdx N → ℝ) = 0 := by
  simp [symmMatrixOfUpper_def]

/-- `Optimization.SumOfSquares.symmMatrixOfUpper` is additive. -/
@[simp]
theorem symmMatrixOfUpper_add {N : ℕ} (u₁ u₂ : UpperTriIdx N → ℝ) :
    symmMatrixOfUpper (u₁ + u₂) = symmMatrixOfUpper u₁ + symmMatrixOfUpper u₂ := by
  simp [symmMatrixOfUpper_def]

/-- `Optimization.SumOfSquares.symmMatrixOfUpper` is homogeneous under scalar multiplication. -/
@[simp]
theorem symmMatrixOfUpper_smul {N : ℕ} (r : ℝ) (u : UpperTriIdx N → ℝ) :
    symmMatrixOfUpper (r • u) = r • symmMatrixOfUpper u := by
  simp [symmMatrixOfUpper_def]

/-- Affine coordinate lift embedding `x : σ → ℝ` along `e : σ ↪ τ` and setting coordinates outside
`Set.range e` to fixed constants `c_fix : τ → ℝ`. -/
noncomputable def affineLift {σ τ : Type*} (e : σ ↪ τ) (c_fix : τ → ℝ) (x : σ → ℝ) : τ → ℝ :=
  fun t ↦
    let _ := Classical.dec (∃ i, e i = t)
    if h : ∃ i, e i = t then x h.choose else c_fix t

/-- Definitional formula for `Optimization.SumOfSquares.affineLift`. -/
theorem affineLift_def {σ τ : Type*} (e : σ ↪ τ) (c_fix : τ → ℝ) (x : σ → ℝ) (t : τ) :
    affineLift e c_fix x t =
      (let _ := Classical.dec (∃ i, e i = t)
       if h : ∃ i, e i = t then x h.choose else c_fix t) :=
  rfl

/-- At an embedded index `e i`, `affineLift e c_fix x` recovers `x i`. -/
@[simp, grind =]
theorem affineLift_apply_emb {σ τ : Type*} (e : σ ↪ τ) (c_fix : τ → ℝ) (x : σ → ℝ) (i : σ) :
    affineLift e c_fix x (e i) = x i := by
  have hex : ∃ j, e j = e i := ⟨i, rfl⟩
  rw [affineLift_def]
  dsimp only
  rw [dite_eq_left hex]
  exact congrArg x (e.injective hex.choose_spec)

/-- At an index `t ∉ Set.range e`, `affineLift e c_fix x` equals the fixed constant `c_fix t`. -/
theorem affineLift_apply_of_notMem_range {σ τ : Type*} (e : σ ↪ τ) (c_fix : τ → ℝ) (x : σ → ℝ)
    {t : τ} (ht : t ∉ Set.range e) :
    affineLift e c_fix x t = c_fix t := by
  have hnot : ¬ ∃ i, e i = t := ht
  rw [affineLift_def]
  dsimp only
  rw [dite_eq_right hnot]

/-- Polynomial coordinate lift sending `e i` to `X i` and `t ∉ Set.range e` to `C (c_fix t)`. -/
noncomputable def affineLiftPoly {σ τ : Type*} (e : σ ↪ τ) (c_fix : τ → ℝ) :
    τ → MvPolynomial σ ℝ :=
  fun t ↦
    let _ := Classical.dec (∃ i, e i = t)
    if h : ∃ i, e i = t then X h.choose else C (c_fix t)

/-- Definitional formula for `Optimization.SumOfSquares.affineLiftPoly`. -/
theorem affineLiftPoly_def {σ τ : Type*} (e : σ ↪ τ) (c_fix : τ → ℝ) (t : τ) :
    affineLiftPoly e c_fix t =
      (let _ := Classical.dec (∃ i, e i = t)
       if h : ∃ i, e i = t then X h.choose else C (c_fix t)) :=
  rfl

/-- Evaluating `affineLiftPoly e c_fix t` at `x` yields `affineLift e c_fix x t`. -/
@[simp, grind =]
theorem eval_affineLiftPoly {σ τ : Type*} (e : σ ↪ τ) (c_fix : τ → ℝ) (x : σ → ℝ) (t : τ) :
    eval x (affineLiftPoly e c_fix t) = affineLift e c_fix x t := by
  rw [affineLiftPoly_def, affineLift_def]
  dsimp only
  by_cases h : ∃ i, e i = t
  · rw [dite_eq_left h, dite_eq_left h, eval_X]
  · rw [dite_eq_right h, dite_eq_right h, eval_C]

/-- At an embedded index `e i`, `affineLiftPoly e c_fix` recovers the coordinate polynomial
`X i`. -/
@[simp, grind =]
theorem affineLiftPoly_apply_emb {σ τ : Type*} (e : σ ↪ τ) (c_fix : τ → ℝ) (i : σ) :
    affineLiftPoly e c_fix (e i) = X i := by
  have hex : ∃ j, e j = e i := ⟨i, rfl⟩
  rw [affineLiftPoly_def]
  dsimp only
  rw [dite_eq_left hex]
  exact congrArg X (e.injective hex.choose_spec)

/-- At an index `t ∉ Set.range e`, `affineLiftPoly e c_fix` equals the constant `C (c_fix t)`. -/
theorem affineLiftPoly_apply_of_notMem_range {σ τ : Type*} (e : σ ↪ τ) (c_fix : τ → ℝ)
    {t : τ} (ht : t ∉ Set.range e) :
    affineLiftPoly e c_fix t = C (c_fix t) := by
  have hnot : ¬ ∃ i, e i = t := ht
  rw [affineLiftPoly_def]
  dsimp only
  rw [dite_eq_right hnot]

/-- The symmetrized quadratic polynomial on affine-lifted coordinates associated to a matrix
`F : Matrix τ τ ℝ`, evaluating at `x` to
`(affineLift e c_fix x)ᵀ ((F + Fᵀ) / 2) (affineLift e c_fix x)`. -/
noncomputable def symmQuadPoly {σ τ : Type*} [Fintype τ] (e : σ ↪ τ) (c_fix : τ → ℝ)
    (F : Matrix τ τ ℝ) : MvPolynomial σ ℝ :=
  ∑ r : τ, ∑ s : τ,
    C ((F r s + F s r) / 2) * affineLiftPoly e c_fix r * affineLiftPoly e c_fix s

/-- Definitional formula for `Optimization.SumOfSquares.symmQuadPoly`. -/
theorem symmQuadPoly_def {σ τ : Type*} [Fintype τ] (e : σ ↪ τ) (c_fix : τ → ℝ)
    (F : Matrix τ τ ℝ) :
    symmQuadPoly e c_fix F =
      ∑ r : τ, ∑ s : τ,
        C ((F r s + F s r) / 2) * affineLiftPoly e c_fix r * affineLiftPoly e c_fix s :=
  rfl

/-- Evaluating `symmQuadPoly e c_fix F` at `x` yields the quadratic form of `(F + Fᵀ) / 2` on
`affineLift e c_fix x`. -/
@[simp, grind =]
theorem eval_symmQuadPoly {σ τ : Type*} [Fintype τ] (e : σ ↪ τ) (c_fix : τ → ℝ)
    (F : Matrix τ τ ℝ) (x : σ → ℝ) :
    eval x (symmQuadPoly e c_fix F) =
      dotProduct (affineLift e c_fix x)
        ((Matrix.of fun r s ↦ (F r s + F s r) / 2).mulVec (affineLift e c_fix x)) := by
  simp only [symmQuadPoly_def, map_sum, map_mul, eval_C, eval_affineLiftPoly, dotProduct,
    Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- For a symmetric matrix `F`, evaluating `symmQuadPoly e c_fix F` at `x` yields
`(affineLift e c_fix x)ᵀ F (affineLift e c_fix x)`. -/
theorem eval_symmQuadPoly_of_isSymm {σ τ : Type*} [Fintype τ] (e : σ ↪ τ) (c_fix : τ → ℝ)
    {F : Matrix τ τ ℝ} (hF : F.IsSymm) (x : σ → ℝ) :
    eval x (symmQuadPoly e c_fix F) =
      dotProduct (affineLift e c_fix x) (F.mulVec (affineLift e c_fix x)) := by
  rw [eval_symmQuadPoly]
  have hmat : (Matrix.of fun r s ↦ (F r s + F s r) / 2) = F := by
    ext r s
    have hrs : F s r = F r s := congrFun (congrFun hF r) s
    simp [hrs]
  rw [hmat]

/-- The zero matrix produces the zero quadratic polynomial. -/
@[simp]
theorem symmQuadPoly_zero {σ τ : Type*} [Fintype τ] (e : σ ↪ τ) (c_fix : τ → ℝ) :
    symmQuadPoly e c_fix (0 : Matrix τ τ ℝ) = 0 := by
  simp [symmQuadPoly_def]

/-- `Optimization.SumOfSquares.symmQuadPoly` is additive in the matrix `F`. -/
@[simp]
theorem symmQuadPoly_add {σ τ : Type*} [Fintype τ] (e : σ ↪ τ) (c_fix : τ → ℝ)
    (F₁ F₂ : Matrix τ τ ℝ) :
    symmQuadPoly e c_fix (F₁ + F₂) = symmQuadPoly e c_fix F₁ + symmQuadPoly e c_fix F₂ := by
  simp only [symmQuadPoly_def, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have h : (F₁ r s + F₂ r s + (F₁ s r + F₂ s r)) / 2 =
      (F₁ r s + F₁ s r) / 2 + (F₂ r s + F₂ s r) / 2 := by ring
  rw [h, map_add]
  ring

/-- `Optimization.SumOfSquares.symmQuadPoly` is homogeneous in the matrix `F`. -/
@[simp]
theorem symmQuadPoly_smul {σ τ : Type*} [Fintype τ] (e : σ ↪ τ) (c_fix : τ → ℝ)
    (a : ℝ) (F : Matrix τ τ ℝ) :
    symmQuadPoly e c_fix (a • F) = a • symmQuadPoly e c_fix F := by
  simp only [symmQuadPoly_def, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_eq_C_mul]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have h : (a * F r s + a * F s r) / 2 = a * ((F r s + F s r) / 2) := by ring
  rw [h, map_mul]
  ring

/-- Every affine-lifted quadratic polynomial `symmQuadPoly e c_fix F` has total degree at most `2`.
-/
theorem totalDegree_symmQuadPoly_le {σ τ : Type*} [Fintype τ] (e : σ ↪ τ) (c_fix : τ → ℝ)
    (F : Matrix τ τ ℝ) :
    (symmQuadPoly e c_fix F).totalDegree ≤ 2 := by
  have hdeg : ∀ t : τ, (affineLiftPoly e c_fix t).totalDegree ≤ 1 := by
    intro t
    by_cases h : ∃ i, e i = t
    · obtain ⟨i, rfl⟩ := h
      simp
    · rw [affineLiftPoly_apply_of_notMem_range e c_fix h]
      simp
  rw [symmQuadPoly_def]
  refine totalDegree_finset_sum_le Finset.univ _ fun r _ ↦
    totalDegree_finset_sum_le Finset.univ _ fun s _ ↦ ?_
  calc (C ((F r s + F s r) / 2) * affineLiftPoly e c_fix r * affineLiftPoly e c_fix s).totalDegree
      ≤ (C ((F r s + F s r) / 2) * affineLiftPoly e c_fix r).totalDegree +
          (affineLiftPoly e c_fix s).totalDegree := totalDegree_mul _ _
    _ ≤ ((C ((F r s + F s r) / 2) : MvPolynomial σ ℝ).totalDegree +
          (affineLiftPoly e c_fix r).totalDegree) + (affineLiftPoly e c_fix s).totalDegree :=
        Nat.add_le_add_right (totalDegree_mul _ _) _
    _ ≤ (0 + 1) + 1 := by
        rw [totalDegree_C]
        exact Nat.add_le_add (Nat.add_le_add_left (hdeg r) 0) (hdeg s)
    _ = 2 := rfl

/-- The upper-triangular index corresponding to the unordered pair `{k₀, e i}`. -/
def anchorPairIdx {σ : Type*} {N : ℕ} (e : σ ↪ Fin N) (k₀ : Fin N) (i : σ) :
    UpperTriIdx N :=
  if h : k₀ ≤ e i then ⟨(k₀, e i), h⟩ else ⟨(e i, k₀), le_of_not_ge h⟩

/-- Definitional formula for `Optimization.SumOfSquares.anchorPairIdx`. -/
theorem anchorPairIdx_def {σ : Type*} {N : ℕ} (e : σ ↪ Fin N) (k₀ : Fin N) (i : σ) :
    anchorPairIdx e k₀ i =
      if h : k₀ ≤ e i then ⟨(k₀, e i), h⟩ else ⟨(e i, k₀), le_of_not_ge h⟩ :=
  rfl

/-- Upper-triangular formula for `anchorPairIdx` when `k₀ ≤ e i`. -/
@[simp]
theorem anchorPairIdx_of_le {σ : Type*} {N : ℕ} (e : σ ↪ Fin N) {k₀ : Fin N} {i : σ}
    (h : k₀ ≤ e i) :
    anchorPairIdx e k₀ i = ⟨(k₀, e i), h⟩ := by
  rw [anchorPairIdx_def, dite_eq_left h]

/-- Upper-triangular formula for `anchorPairIdx` when `e i < k₀`. -/
@[simp]
theorem anchorPairIdx_of_lt {σ : Type*} {N : ℕ} (e : σ ↪ Fin N) {k₀ : Fin N} {i : σ}
    (h : e i < k₀) :
    anchorPairIdx e k₀ i = ⟨(e i, k₀), h.le⟩ := by
  have hnot : ¬ k₀ ≤ e i := not_le_of_gt h
  rw [anchorPairIdx_def, dite_eq_right hnot]

/-- When `k₀ ∉ Set.range e`, the map `i ↦ anchorPairIdx e k₀ i` is injective. -/
theorem anchorPairIdx_injective {σ : Type*} {N : ℕ} (e : σ ↪ Fin N) {k₀ : Fin N}
    (hk₀ : k₀ ∉ Set.range e) :
    Function.Injective (anchorPairIdx e k₀) := by
  intro i j hij
  simp only [anchorPairIdx_def] at hij
  split_ifs at hij with hi hj hj
  · exact e.injective (by simpa using congrArg (fun p : UpperTriIdx N ↦ p.1.2) hij)
  · have h : k₀ = e j := by simpa using congrArg (fun p : UpperTriIdx N ↦ p.1.1) hij
    exact (hk₀ ⟨j, h.symm⟩).elim
  · have h : e i = k₀ := by simpa using congrArg (fun p : UpperTriIdx N ↦ p.1.1) hij
    exact (hk₀ ⟨i, h⟩).elim
  · exact e.injective (by simpa using congrArg (fun p : UpperTriIdx N ↦ p.1.1) hij)

/-- Updating a single anchor-pair upper-triangular entry `(k₀, e i)` to `w` (when `k₀ ∉ Set.range e`
and `c_fix k₀ = 1`) produces the linear polynomial `C (2 * w) * X i`. -/
theorem symmQuadPoly_single_anchorPairIdx {σ : Type*} {N : ℕ} (e : σ ↪ Fin N) {k₀ : Fin N}
    (hk₀ : k₀ ∉ Set.range e) {c_fix : Fin N → ℝ} (hc_fix : c_fix k₀ = 1) (i : σ) (w : ℝ) :
    symmQuadPoly e c_fix
        (symmMatrixOfUpper (Function.update (0 : UpperTriIdx N → ℝ) (anchorPairIdx e k₀ i) w)) =
      C (2 * w) * X i := by
  classical
  have hne : e i ≠ k₀ := fun h ↦ hk₀ ⟨i, h⟩
  have hidx_iff : ∀ (r s : Fin N) (hrs : r ≤ s),
      (⟨(r, s), hrs⟩ : UpperTriIdx N) = anchorPairIdx e k₀ i ↔
        (r = k₀ ∧ s = e i) ∨ (r = e i ∧ s = k₀) := by
    intro r s hrs
    rcases le_total k₀ (e i) with hki | hik
    · rw [anchorPairIdx_of_le e hki, Subtype.mk.injEq, Prod.mk.injEq]
      refine ⟨Or.inl, fun h ↦ h.elim id ?_⟩
      rintro ⟨rfl, rfl⟩
      exact (hne (le_antisymm hrs hki)).elim
    · have hlt : e i < k₀ := lt_of_le_of_ne hik hne
      rw [anchorPairIdx_of_lt e hlt, Subtype.mk.injEq, Prod.mk.injEq]
      refine ⟨Or.inr, fun h ↦ h.elim ?_ id⟩
      rintro ⟨rfl, rfl⟩
      exact (hne (le_antisymm hik hrs)).elim
  have hmat : ∀ r s : Fin N,
      symmMatrixOfUpper (Function.update (0 : UpperTriIdx N → ℝ) (anchorPairIdx e k₀ i) w) r s =
        if (r = k₀ ∧ s = e i) ∨ (r = e i ∧ s = k₀) then w else 0 := by
    intro r s
    by_cases hle : r ≤ s
    · rw [symmMatrixOfUpper_apply_of_le _ hle, Function.update_apply, Pi.zero_apply,
        if_congr (hidx_iff r s hle) rfl rfl]
    · have hlt : s < r := lt_of_not_ge hle
      rw [symmMatrixOfUpper_apply_of_lt _ hlt, Function.update_apply, Pi.zero_apply]
      have hswap : ((s = k₀ ∧ r = e i) ∨ (s = e i ∧ r = k₀)) ↔
          ((r = k₀ ∧ s = e i) ∨ (r = e i ∧ s = k₀)) := by tauto
      rw [if_congr ((hidx_iff s r hlt.le).trans hswap) rfl rfl]
  have hsymm := symmMatrixOfUpper_isSymm
    (Function.update (0 : UpperTriIdx N → ℝ) (anchorPairIdx e k₀ i) w)
  rw [symmQuadPoly_def]
  have hsimp : ∀ r s : Fin N,
      (C ((symmMatrixOfUpper (Function.update 0 (anchorPairIdx e k₀ i) w) r s +
          symmMatrixOfUpper (Function.update 0 (anchorPairIdx e k₀ i) w) s r) / 2) :
          MvPolynomial σ ℝ) =
        C (if (r = k₀ ∧ s = e i) ∨ (r = e i ∧ s = k₀) then w else 0) := by
    intro r s
    have hs : symmMatrixOfUpper (Function.update 0 (anchorPairIdx e k₀ i) w) s r =
        symmMatrixOfUpper (Function.update 0 (anchorPairIdx e k₀ i) w) r s :=
      congrFun (congrFun hsymm r) s
    rw [hs, add_self_div_two, hmat]
  simp_rw [hsimp]
  have hpair : ∑ r : Fin N, ∑ s : Fin N,
      C (if (r = k₀ ∧ s = e i) ∨ (r = e i ∧ s = k₀) then w else 0) *
        affineLiftPoly e c_fix r * affineLiftPoly e c_fix s =
      C w * affineLiftPoly e c_fix k₀ * affineLiftPoly e c_fix (e i) +
      C w * affineLiftPoly e c_fix (e i) * affineLiftPoly e c_fix k₀ := by
    rw [Finset.sum_eq_add k₀ (e i) hne.symm
      (fun r _ ⟨hrk, hrei⟩ ↦ Finset.sum_eq_zero fun s _ ↦ by simp [hrk, hrei])
      (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    congr 1
    · rw [Finset.sum_eq_single (e i)
        (fun s _ hs ↦ by simp [hs, hne.symm]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp
    · rw [Finset.sum_eq_single k₀
        (fun s _ hs ↦ by simp [hs, hne]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp
  rw [hpair, affineLiftPoly_apply_of_notMem_range e c_fix hk₀, hc_fix, map_one,
    affineLiftPoly_apply_emb, map_mul, map_ofNat]
  ring

end Parameterizations

/-! ### Finite-set Zariski-open unique minimizer theorems -/

section FiniteUniqueMin

private lemma existsUnique_min_of_finite_of_injOn {α : Type*} {V : Set α}
    (hVne : V.Nonempty) (hVfin : V.Finite) {f : α → ℝ}
    (hinj : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → f x ≠ f y) :
    ∃! u : α, u ∈ V ∧ ∀ x ∈ V, f u ≤ f x := by
  obtain ⟨u, hu, hmin⟩ := hVfin.toFinset.exists_min_image f
    (by simpa [Set.Finite.toFinset_nonempty] using hVne)
  have huV : u ∈ V := hVfin.mem_toFinset.mp hu
  refine ⟨u, ⟨huV, fun x hx ↦ hmin x (hVfin.mem_toFinset.mpr hx)⟩, fun y ⟨hyV, hymin⟩ ↦ ?_⟩
  by_contra hne
  exact hinj y hyV u huV hne (le_antisymm (hymin u huV) (hmin y (hVfin.mem_toFinset.mpr hyV)))

/-- **Finite-set Zariski-open unique minimizer (degree-`≤ d` polynomials)**: on any nonempty finite
subset `V ⊆ σ → ℝ` and any `d ≥ 1`, there exists a nonzero polynomial `R` in the degree-`≤ d`
coefficients such that every coefficient vector `c` with `eval c R ≠ 0` defines a polynomial
`polyOfCoeffs d c` attaining a unique global minimum on `V`. -/
theorem exists_zariskiOpen_uniqueMin_of_finite {σ : Type*} [Fintype σ]
    {V : Set (σ → ℝ)} (hVne : V.Nonempty) (hVfin : V.Finite) {d : ℕ} (hd : 1 ≤ d) :
    ∃ R : MvPolynomial (BoundedDegreeIndex σ d) ℝ, R ≠ 0 ∧
      ∀ c : BoundedDegreeIndex σ d → ℝ, eval c R ≠ 0 →
        ∃! u : σ → ℝ, u ∈ V ∧ ∀ x ∈ V, eval u (polyOfCoeffs d c) ≤ eval x (polyOfCoeffs d c) := by
  classical
  let diffPoly (x y : σ → ℝ) : MvPolynomial (BoundedDegreeIndex σ d) ℝ :=
    ∑ α : BoundedDegreeIndex σ d, C (monomialVec d x α - monomialVec d y α) * X α
  have heval_diff : ∀ x y c,
      eval c (diffPoly x y) = eval x (polyOfCoeffs d c) - eval y (polyOfCoeffs d c) := by
    intro x y c
    simp only [diffPoly, map_sum, map_mul, eval_C, eval_X, eval_polyOfCoeffs,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  have hdiff_ne : ∀ x y : σ → ℝ, x ≠ y → diffPoly x y ≠ 0 := by
    intro x y hxy
    have hex : ∃ i : σ, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨i, hi⟩ := hex
    let α₀ : BoundedDegreeIndex σ d := ⟨Finsupp.single i 1, by simpa using hd⟩
    intro h0
    have hval := congrArg (eval (Pi.single α₀ (1 : ℝ))) h0
    rw [map_zero, heval_diff] at hval
    have h1 : ∀ z : σ → ℝ, eval z (polyOfCoeffs d (Pi.single α₀ 1)) = z i := by
      intro z
      rw [eval_polyOfCoeffs, Finset.sum_eq_single α₀
        (fun α _ hα ↦ by simp [Pi.single_eq_of_ne hα]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp only [Pi.single_eq_same, one_mul, monomialVec_apply, α₀]
      rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [Finsupp.single_eq_of_ne hj])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp
    rw [h1 x, h1 y] at hval
    exact hi (sub_eq_zero.mp hval)
  let R : MvPolynomial (BoundedDegreeIndex σ d) ℝ :=
    ∏ p ∈ hVfin.toFinset.offDiag, diffPoly p.1 p.2
  refine ⟨R, Finset.prod_ne_zero_iff.mpr fun p hp ↦
      hdiff_ne p.1 p.2 (Finset.mem_offDiag.mp hp).2.2, fun c hc ↦ ?_⟩
  refine existsUnique_min_of_finite_of_injOn hVne hVfin fun x hx y hy hxy ↦ ?_
  have hmem : (x, y) ∈ hVfin.toFinset.offDiag :=
    Finset.mem_offDiag.mpr ⟨hVfin.mem_toFinset.mpr hx, hVfin.mem_toFinset.mpr hy, hxy⟩
  have hne0 : eval c (diffPoly x y) ≠ 0 := by
    intro h0
    exact hc (by rw [map_prod]; exact Finset.prod_eq_zero hmem h0)
  rw [heval_diff] at hne0
  exact sub_ne_zero.mp hne0

/-- **Finite-set Zariski-open unique minimizer (symmetric-matrix quadratics)**: given an embedding
`e : σ ↪ Fin N`, an anchor index `k₀ ∉ Set.range e` with `c_fix k₀ = 1`, and a nonempty finite set
`V ⊆ σ → ℝ`, there exists a nonzero polynomial `R` on `UpperTriIdx N` such that every symmetric
matrix `symmMatrixOfUpper u` with `eval u R ≠ 0` defines a quadratic polynomial
`symmQuadPoly e c_fix (symmMatrixOfUpper u)` attaining a unique global minimum on `V`. -/
theorem exists_zariskiOpen_uniqueMin_symmQuad_of_finite {N : ℕ} {σ : Type*}
    (e : σ ↪ Fin N) {k₀ : Fin N} (hk₀ : k₀ ∉ Set.range e) {c_fix : Fin N → ℝ}
    (hc_fix : c_fix k₀ = 1) {V : Set (σ → ℝ)} (hVne : V.Nonempty) (hVfin : V.Finite) :
    ∃ R : MvPolynomial (UpperTriIdx N) ℝ, R ≠ 0 ∧
      ∀ u : UpperTriIdx N → ℝ, eval u R ≠ 0 →
        ∃! x : σ → ℝ, x ∈ V ∧
          ∀ y ∈ V, eval x (symmQuadPoly e c_fix (symmMatrixOfUpper u)) ≤
            eval y (symmQuadPoly e c_fix (symmMatrixOfUpper u)) := by
  classical
  let evalInUpper (x : σ → ℝ) : MvPolynomial (UpperTriIdx N) ℝ :=
    ∑ r : Fin N, ∑ s : Fin N,
      (if h : r ≤ s then X ⟨(r, s), h⟩ else X ⟨(s, r), le_of_not_ge h⟩) *
        C (affineLift e c_fix x r * affineLift e c_fix x s)
  have heval_upper : ∀ x u,
      eval u (evalInUpper x) = eval x (symmQuadPoly e c_fix (symmMatrixOfUpper u)) := by
    intro x u
    rw [eval_symmQuadPoly_of_isSymm e c_fix (symmMatrixOfUpper_isSymm u)]
    simp only [evalInUpper, map_sum, map_mul, eval_C, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : r ≤ s
    · simp only [dite_eq_left h, eval_X, symmMatrixOfUpper_apply_of_le u h]
      ring
    · simp only [dite_eq_right h, eval_X, symmMatrixOfUpper_apply_of_lt u (lt_of_not_ge h)]
      ring
  let diffPoly (x y : σ → ℝ) : MvPolynomial (UpperTriIdx N) ℝ := evalInUpper x - evalInUpper y
  have hdiff_ne : ∀ x y : σ → ℝ, x ≠ y → diffPoly x y ≠ 0 := by
    intro x y hxy
    have hex : ∃ i : σ, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨i, hi⟩ := hex
    let u₀ : UpperTriIdx N → ℝ := Function.update 0 (anchorPairIdx e k₀ i) 1
    intro h0
    have hval := congrArg (eval u₀) h0
    simp only [diffPoly, map_sub, map_zero, heval_upper, u₀,
      symmQuadPoly_single_anchorPairIdx e hk₀ hc_fix i 1, map_mul, eval_C, eval_X] at hval
    exact hi (by linarith)
  let R : MvPolynomial (UpperTriIdx N) ℝ :=
    ∏ p ∈ hVfin.toFinset.offDiag, diffPoly p.1 p.2
  refine ⟨R, Finset.prod_ne_zero_iff.mpr fun p hp ↦
      hdiff_ne p.1 p.2 (Finset.mem_offDiag.mp hp).2.2, fun u hu ↦ ?_⟩
  refine existsUnique_min_of_finite_of_injOn hVne hVfin fun x hx y hy hxy ↦ ?_
  have hmem : (x, y) ∈ hVfin.toFinset.offDiag :=
    Finset.mem_offDiag.mpr ⟨hVfin.mem_toFinset.mpr hx, hVfin.mem_toFinset.mpr hy, hxy⟩
  have hne0 : eval u (diffPoly x y) ≠ 0 := by
    intro h0
    exact hu (by rw [map_prod]; exact Finset.prod_eq_zero hmem h0)
  simp only [diffPoly, map_sub, heval_upper] at hne0
  exact sub_ne_zero.mp hne0

end FiniteUniqueMin

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

private lemma eval_polyOfCoeffs_fin_two_deg_one_sub (c : BoundedDegreeIndex (Fin 2) 1 → ℝ) :
    eval (![1, 0] : Fin 2 → ℝ) (polyOfCoeffs 1 c) -
        eval (![0, 0] : Fin 2 → ℝ) (polyOfCoeffs 1 c) =
      c ⟨Finsupp.single 0 1, by simp⟩ := by
  let α₀ : BoundedDegreeIndex (Fin 2) 1 := ⟨Finsupp.single 0 1, by simp⟩
  rw [eval_polyOfCoeffs, eval_polyOfCoeffs, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single α₀]
  · simp [α₀, monomialVec_apply, Fin.prod_univ_two]
  · intro α _ hα
    have hdeg_sum : α.1.degree = α.1 0 + α.1 1 := by
      rw [Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi),
        Fin.sum_univ_two]
    have hdeg : α.1 0 + α.1 1 ≤ 1 := hdeg_sum ▸ α.2
    have h0 : α.1 0 = 0 ∨ α.1 0 = 1 := by omega
    rcases h0 with ha0 | ha0
    · simp [monomialVec_apply, Fin.prod_univ_two, ha0]
    · have ha1 : α.1 1 = 0 := by omega
      exfalso
      apply hα
      ext i
      fin_cases i <;> simp [α₀, ha0, ha1]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- **Finite-set `Fin 2` positive witness**: on `V = {![0, 0], ![1, 0]} ⊆ Fin 2 → ℝ`, the explicit
nonzero polynomial `R = X ⟨Finsupp.single 0 1, _⟩` cuts out the Zariski-open set of degree-`≤ 1`
objectives attaining a unique global minimizer on `V`. -/
theorem uniqueMin_twoPoints_fin_two_of_eval_ne_zero :
    let α₀ : BoundedDegreeIndex (Fin 2) 1 := ⟨Finsupp.single 0 1, by simp⟩
    let R : MvPolynomial (BoundedDegreeIndex (Fin 2) 1) ℝ := X α₀
    R ≠ 0 ∧ ∀ c : BoundedDegreeIndex (Fin 2) 1 → ℝ, eval c R ≠ 0 →
      ∃! u : Fin 2 → ℝ, u ∈ ({![0, 0], ![1, 0]} : Set (Fin 2 → ℝ)) ∧
        ∀ x ∈ ({![0, 0], ![1, 0]} : Set (Fin 2 → ℝ)),
          eval u (polyOfCoeffs 1 c) ≤ eval x (polyOfCoeffs 1 c) := by
  let α₀ : BoundedDegreeIndex (Fin 2) 1 := ⟨Finsupp.single 0 1, by simp⟩
  let R : MvPolynomial (BoundedDegreeIndex (Fin 2) 1) ℝ := X α₀
  refine ⟨MvPolynomial.X_ne_zero α₀, fun c hc ↦ ?_⟩
  have hc0 : c α₀ ≠ 0 := by simpa [R] using hc
  have hdiff := eval_polyOfCoeffs_fin_two_deg_one_sub c
  have hne_val : eval (![1, 0] : Fin 2 → ℝ) (polyOfCoeffs 1 c) ≠
      eval (![0, 0] : Fin 2 → ℝ) (polyOfCoeffs 1 c) := fun h ↦ hc0 (by linarith)
  refine existsUnique_min_of_finite_of_injOn (V := {![0, 0], ![1, 0]})
    ⟨![0, 0], by simp⟩ (Set.toFinite _) fun x hx y hy hxy ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact (hxy rfl).elim
  · exact hne_val.symm
  · exact hne_val
  · exact (hxy rfl).elim

/-- **Finite-set `Fin 2` negative witness (sharpness of the Zariski-open condition)**: on
`V = {![0, 0], ![1, 0]} ⊆ Fin 2 → ℝ`, any degree-`≤ 1` coefficient vector `c` on the zero locus
`eval c (X α₀) = 0` fails to attain a unique global minimizer on `V`. -/
theorem not_uniqueMin_twoPoints_fin_two_of_eval_eq_zero :
    let α₀ : BoundedDegreeIndex (Fin 2) 1 := ⟨Finsupp.single 0 1, by simp⟩
    let R : MvPolynomial (BoundedDegreeIndex (Fin 2) 1) ℝ := X α₀
    ∀ c : BoundedDegreeIndex (Fin 2) 1 → ℝ, eval c R = 0 →
      ¬ ∃! u : Fin 2 → ℝ, u ∈ ({![0, 0], ![1, 0]} : Set (Fin 2 → ℝ)) ∧
        ∀ x ∈ ({![0, 0], ![1, 0]} : Set (Fin 2 → ℝ)),
          eval u (polyOfCoeffs 1 c) ≤ eval x (polyOfCoeffs 1 c) := by
  dsimp only
  intro c hc huniq
  have hc0 : c ⟨Finsupp.single 0 1, by simp⟩ = 0 := by simpa using hc
  have heq : eval (![1, 0] : Fin 2 → ℝ) (polyOfCoeffs 1 c) =
      eval (![0, 0] : Fin 2 → ℝ) (polyOfCoeffs 1 c) := by
    have hdiff := eval_polyOfCoeffs_fin_two_deg_one_sub c
    linarith
  obtain ⟨u, _, hu_uniq⟩ := huniq
  have hmin0 : (![0, 0] : Fin 2 → ℝ) ∈ ({![0, 0], ![1, 0]} : Set (Fin 2 → ℝ)) ∧
      ∀ x ∈ ({![0, 0], ![1, 0]} : Set (Fin 2 → ℝ)),
        eval (![0, 0] : Fin 2 → ℝ) (polyOfCoeffs 1 c) ≤ eval x (polyOfCoeffs 1 c) := by
    refine ⟨by simp, fun x hx ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact le_rfl
    · exact heq.ge
  have hmin1 : (![1, 0] : Fin 2 → ℝ) ∈ ({![0, 0], ![1, 0]} : Set (Fin 2 → ℝ)) ∧
      ∀ x ∈ ({![0, 0], ![1, 0]} : Set (Fin 2 → ℝ)),
        eval (![1, 0] : Fin 2 → ℝ) (polyOfCoeffs 1 c) ≤ eval x (polyOfCoeffs 1 c) := by
    refine ⟨by simp, fun x hx ↦ ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact heq.le
    · exact le_rfl
  have h01 : (![0, 0] : Fin 2 → ℝ) = ![1, 0] := (hu_uniq _ hmin0).trans (hu_uniq _ hmin1).symm
  have h01_0 : (0 : ℝ) = 1 := congrFun h01 0
  norm_num at h01_0

end Witnesses

end Optimization.SumOfSquares
