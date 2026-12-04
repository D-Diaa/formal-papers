module

public import PaperLib.NumericalAnalysis.Approximation.CompositeBernstein.Elevation
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On

import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Composite Bernstein Differentiation Matrices, Quadrature, and Uniform Convergence

Differentiation matrices (`bernsteinDiffMatrix`, `bernsteinSquareDiffMatrix`,
`compositeSquareDiffMatrix`) and control-point differentiation operators (`pieceDerivControlPoints`,
`pieceSquareDerivControlPoints`, `compositeSquareDerivFlat`) for composite Bernstein polynomials,
segment and global differentiation (`hasDerivAt_compositeBernsteinPiece`,
`hasDerivAt_compositeBernsteinPiece_square`, `hasDerivAt_compositeBernstein_of_mem_Ioo`),
piecewise-$C^1$ regularity (`isPiecewiseC1On_compositeBernstein`), equal-weight composite Bernstein
quadrature (`bernsteinQuadWeight`, `intervalIntegral_compositeBernsteinPiece`,
`intervalIntegral_compositeBernstein`) with convex Jensen and affine bounds and $L^2$ control-point
stability, and uniform Weierstrass convergence (`compositeBernsteinApprox`,
`tendstoUniformlyOn_compositeBernsteinApprox`).

## Main definitions

- `PaperLib.Polynomial.bernsteinDiffEntry`, `PaperLib.Polynomial.bernsteinDiffMatrix`,
  `PaperLib.Polynomial.pieceDerivControlPoints`, `PaperLib.Polynomial.bernsteinSquareDiffMatrix`,
  `PaperLib.Polynomial.pieceSquareDerivControlPoints`,
  `PaperLib.Polynomial.compositeSquareDiffMatrix`, `PaperLib.Polynomial.compositeSquareDerivFlat`:
  Bernstein differentiation matrices and segment/flattened derivative control points.
- `PaperLib.Polynomial.bernsteinQuadWeight`: equal-weight subinterval Bernstein quadrature weight.
- `PaperLib.Polynomial.compositeBernsteinApprox`: uniformly sampled composite Bernstein control
  points for `f : ℝ → ℝ`.

## Main results

- `PaperLib.Polynomial.pieceDerivControlPoints_eq`,
  `PaperLib.Polynomial.pieceSquareDerivControlPoints_succ_eq_elevateControlPoints`,
  `PaperLib.Polynomial.compositeSquareDerivFlat_finProdFinEquiv`: forward-difference,
  degree-elevated, and block-decoupled derivative control-point identities.
- `PaperLib.Polynomial.hasDerivAt_intervalBernstein`,
  `PaperLib.Polynomial.hasDerivAt_compositeBernsteinPiece`,
  `PaperLib.Polynomial.hasDerivAt_compositeBernsteinPiece_zero`,
  `PaperLib.Polynomial.hasDerivAt_compositeBernsteinPiece_square`,
  `PaperLib.Polynomial.contDiff_compositeBernsteinPiece`,
  `PaperLib.Polynomial.isPiecewiseC1On_compositeBernstein`,
  `PaperLib.Polynomial.hasDerivAt_compositeBernstein_of_mem_Ioo`: segmentwise and composite
  differentiation and `TauCeti.IsPiecewiseC1On` regularity on `[t 0, t (Fin.last K)]`.
- `PaperLib.Polynomial.sum_bernsteinQuadWeight`,
  `PaperLib.Polynomial.intervalIntegral_compositeBernsteinPiece`,
  `PaperLib.Polynomial.intervalIntegrable_compositeBernstein`,
  `PaperLib.Polynomial.intervalIntegral_compositeBernstein`,
  `PaperLib.Polynomial.intervalIntegral_comp_compositeBernstein_le`,
  `PaperLib.Polynomial.intervalIntegral_comp_compositeBernstein_affine`,
  `PaperLib.Polynomial.intervalIntegral_norm_sq_compositeBernstein_sub_le`: equal-weight composite
  Bernstein quadrature, convex functional bounds, exact affine integration, and $L^2$
  control-point stability.
- `PaperLib.Polynomial.isKnotContinuous_compositeBernsteinApprox`,
  `PaperLib.Polynomial.compositeBernsteinPiece_compositeBernsteinApprox`,
  `PaperLib.Polynomial.compositeBernstein_compositeBernsteinApprox_eqOn_Icc`,
  `PaperLib.Polynomial.tendstoUniformlyOn_compositeBernsteinApprox`: uniform Weierstrass
  convergence of composite Bernstein approximation on `[t 0, t (Fin.last K)]`.

## References

- R. T. Farouki, *The Bernstein polynomial basis: A centennial retrospective*, Computer Aided
  Geometric Design **29** (2012), 379–419, `doi:10.1016/j.cagd.2012.03.001`.
- C. de Boor, *A Practical Guide to Splines*, Applied Mathematical Sciences **27**, Springer,
  New York, 1978, `doi:10.1007/978-1-4612-6333-3`.
- L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, Philadelphia, PA,
  2013, ISBN `978-1-61197-239-9`.
-/

public section

namespace PaperLib.Polynomial

open _root_.Polynomial

section DiffMatrix

/-- Entry `(i, j)` of the Bernstein differentiation matrix mapping degree-`N` control points on
`[a, b]` to degree-`(N - 1)` derivative control points. -/
noncomputable def bernsteinDiffEntry (N : ℕ) (a b : ℝ) (i : Fin (N + 1)) (j : Fin N) : ℝ :=
  if i.val = j.val then -((N : ℝ) / (b - a))
  else if i.val = j.val + 1 then (N : ℝ) / (b - a)
  else 0

/-- Definitional unfolding of `PaperLib.Polynomial.bernsteinDiffEntry`. -/
lemma bernsteinDiffEntry_def (N : ℕ) (a b : ℝ) (i : Fin (N + 1)) (j : Fin N) :
    bernsteinDiffEntry N a b i j =
      if i.val = j.val then -((N : ℝ) / (b - a))
      else if i.val = j.val + 1 then (N : ℝ) / (b - a) else 0 := by rfl

/-- Diagonal entry `(j.castSucc, j)` of `PaperLib.Polynomial.bernsteinDiffEntry`. -/
@[simp, grind =]
theorem bernsteinDiffEntry_castSucc (N : ℕ) (a b : ℝ) (j : Fin N) :
    bernsteinDiffEntry N a b j.castSucc j = -((N : ℝ) / (b - a)) := by
  simp [bernsteinDiffEntry_def]

/-- Subdiagonal entry `(j.succ, j)` of `PaperLib.Polynomial.bernsteinDiffEntry`. -/
@[simp, grind =]
theorem bernsteinDiffEntry_succ (N : ℕ) (a b : ℝ) (j : Fin N) :
    bernsteinDiffEntry N a b j.succ j = (N : ℝ) / (b - a) := by
  rw [bernsteinDiffEntry_def]
  simp

/-- Off-band vanishing of `PaperLib.Polynomial.bernsteinDiffEntry`. -/
@[simp, grind =]
theorem bernsteinDiffEntry_eq_zero {N : ℕ} (a b : ℝ) {i : Fin (N + 1)} {j : Fin N}
    (h0 : i ≠ j.castSucc) (h1 : i ≠ j.succ) : bernsteinDiffEntry N a b i j = 0 := by
  have hv0 : (i : ℕ) ≠ (j : ℕ) := fun h ↦ h0 (Fin.ext (by simpa [Fin.val_castSucc] using h))
  have hv1 : (i : ℕ) ≠ (j : ℕ) + 1 := fun h ↦ h1 (Fin.ext (by simpa using h))
  simp [bernsteinDiffEntry_def, hv0, hv1]

/-- Bernstein differentiation matrix `D ∈ ℝ^{(N + 1) × N}` mapping degree-`N` control points on
`[a, b]` to degree-`(N - 1)` derivative control points. -/
noncomputable def bernsteinDiffMatrix (N : ℕ) (a b : ℝ) : Matrix (Fin (N + 1)) (Fin N) ℝ :=
  Matrix.of (bernsteinDiffEntry N a b)

/-- Definitional unfolding of `PaperLib.Polynomial.bernsteinDiffMatrix`. -/
lemma bernsteinDiffMatrix_def (N : ℕ) (a b : ℝ) :
    bernsteinDiffMatrix N a b = Matrix.of (bernsteinDiffEntry N a b) := by rfl

/-- Entrywise evaluation of `PaperLib.Polynomial.bernsteinDiffMatrix`. -/
@[simp, grind =]
theorem bernsteinDiffMatrix_apply (N : ℕ) (a b : ℝ) (i : Fin (N + 1)) (j : Fin N) :
    bernsteinDiffMatrix N a b i j = bernsteinDiffEntry N a b i j := by rfl

/-- Degree-`(N - 1)` derivative control points on `[a, b]` computed from `c : Fin (N + 1) → E`
using `bernsteinDiffEntry N a b`. -/
noncomputable def pieceDerivControlPoints {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N : ℕ) (a b : ℝ) (c : Fin (N + 1) → E) (j : Fin N) : E :=
  ∑ i : Fin (N + 1), bernsteinDiffEntry N a b i j • c i

/-- Function-level definitional unfolding of `PaperLib.Polynomial.pieceDerivControlPoints`. -/
lemma pieceDerivControlPoints_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N : ℕ) (a b : ℝ) (c : Fin (N + 1) → E) :
    pieceDerivControlPoints N a b c =
      fun j ↦ ∑ i : Fin (N + 1), bernsteinDiffEntry N a b i j • c i := by rfl

/-- Pointwise evaluation formula for `PaperLib.Polynomial.pieceDerivControlPoints`. -/
lemma pieceDerivControlPoints_apply {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N : ℕ) (a b : ℝ) (c : Fin (N + 1) → E) (j : Fin N) :
    pieceDerivControlPoints N a b c j = ∑ i : Fin (N + 1), bernsteinDiffEntry N a b i j • c i := by
  rfl

/-- Explicit forward-difference formula for `PaperLib.Polynomial.pieceDerivControlPoints`: for
every `j : Fin N` (requiring `1 ≤ N`), `pieceDerivControlPoints N a b c j` equals
`((N : ℝ) / (b - a)) • (c j.succ - c j.castSucc)`. -/
@[simp, grind =]
theorem pieceDerivControlPoints_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} (a b : ℝ) (c : Fin (N + 1) → E) (j : Fin N) :
    pieceDerivControlPoints N a b c j = ((N : ℝ) / (b - a)) • (c j.succ - c j.castSucc) := by
  rw [pieceDerivControlPoints_apply]
  have hsplit : ∑ i : Fin (N + 1), bernsteinDiffEntry N a b i j • c i =
      ∑ i : Fin (N + 1),
        ((if i = j.castSucc then (-((N : ℝ) / (b - a))) • c i else 0) +
          (if i = j.succ then ((N : ℝ) / (b - a)) • c i else 0)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi0 : i = j.castSucc
    · subst hi0
      have hne : j.castSucc ≠ j.succ := Fin.ne_of_lt Fin.castSucc_lt_succ
      simp [hne]
    · by_cases hi1 : i = j.succ
      · subst hi1
        simp [hi0]
      · simp [hi0, hi1]
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, neg_smul, smul_sub]
  abel

/-- Constant control points `fun _ ↦ v` have zero derivative control points. -/
theorem pieceDerivControlPoints_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : ℕ) (a b : ℝ) (v : E) (j : Fin N) :
    pieceDerivControlPoints N a b (fun _ ↦ v) j = 0 := by
  simp

/-- Square degree-`N` Bernstein differentiation matrix on `[a, b]`: `0` when `N = 0`, and
`bernsteinDiffMatrix N a b * bernsteinDegElevMatrix (N - 1) N` when `N ≥ 1`. -/
noncomputable def bernsteinSquareDiffMatrix (N : ℕ) (a b : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  match N with
  | 0 => 0
  | M + 1 => bernsteinDiffMatrix (M + 1) a b * bernsteinDegElevMatrix M (M + 1)

/-- Definitional unfolding of `PaperLib.Polynomial.bernsteinSquareDiffMatrix`. -/
lemma bernsteinSquareDiffMatrix_def (N : ℕ) (a b : ℝ) :
    bernsteinSquareDiffMatrix N a b = match N with
      | 0 => 0
      | M + 1 => bernsteinDiffMatrix (M + 1) a b * bernsteinDegElevMatrix M (M + 1) := by rfl

/-- At degree `N = 0`, `PaperLib.Polynomial.bernsteinSquareDiffMatrix` is the zero matrix. -/
@[simp, grind =]
theorem bernsteinSquareDiffMatrix_zero (a b : ℝ) : bernsteinSquareDiffMatrix 0 a b = 0 := by rfl

/-- At positive degree `M + 1`, `PaperLib.Polynomial.bernsteinSquareDiffMatrix` factors as
`bernsteinDiffMatrix (M + 1) a b * bernsteinDegElevMatrix M (M + 1)`. -/
@[simp, grind =]
theorem bernsteinSquareDiffMatrix_succ (M : ℕ) (a b : ℝ) :
    bernsteinSquareDiffMatrix (M + 1) a b =
      bernsteinDiffMatrix (M + 1) a b * bernsteinDegElevMatrix M (M + 1) := by rfl

/-- Degree-`N` derivative control points on `[a, b]` computed via `bernsteinSquareDiffMatrix`. -/
noncomputable def pieceSquareDerivControlPoints {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N : ℕ) (a b : ℝ) (c : Fin (N + 1) → E) (m : Fin (N + 1)) : E :=
  ∑ i : Fin (N + 1), bernsteinSquareDiffMatrix N a b i m • c i

/-- Function-level definitional unfolding of `PaperLib.Polynomial.pieceSquareDerivControlPoints`. -/
lemma pieceSquareDerivControlPoints_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N : ℕ) (a b : ℝ) (c : Fin (N + 1) → E) :
    pieceSquareDerivControlPoints N a b c =
      fun m ↦ ∑ i : Fin (N + 1), bernsteinSquareDiffMatrix N a b i m • c i := by rfl

/-- Pointwise evaluation formula for `PaperLib.Polynomial.pieceSquareDerivControlPoints`. -/
lemma pieceSquareDerivControlPoints_apply {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (N : ℕ) (a b : ℝ) (c : Fin (N + 1) → E) (m : Fin (N + 1)) :
    pieceSquareDerivControlPoints N a b c m =
      ∑ i : Fin (N + 1), bernsteinSquareDiffMatrix N a b i m • c i := by rfl

/-- At degree `N = 0`, `PaperLib.Polynomial.pieceSquareDerivControlPoints` vanishes
identically. -/
@[simp, grind =]
theorem pieceSquareDerivControlPoints_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a b : ℝ) (c : Fin 1 → E) (m : Fin 1) : pieceSquareDerivControlPoints 0 a b c m = 0 := by
  simp [pieceSquareDerivControlPoints_apply]

/-- At positive degree `M + 1`, `pieceSquareDerivControlPoints (M + 1) a b c` equals the degree
elevation of `pieceDerivControlPoints (M + 1) a b c` from degree `M` to `M + 1`. -/
theorem pieceSquareDerivControlPoints_succ_eq_elevateControlPoints
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (M : ℕ) (a b : ℝ) (c : Fin (M + 2) → E) :
    pieceSquareDerivControlPoints (M + 1) a b c =
      elevateControlPoints M (M + 1) (pieceDerivControlPoints (M + 1) a b c) := by
  funext m
  rw [pieceSquareDerivControlPoints_apply, elevateControlPoints_apply]
  simp_rw [bernsteinSquareDiffMatrix_succ, Matrix.mul_apply, bernsteinDiffMatrix_apply,
    bernsteinDegElevMatrix_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pieceDerivControlPoints_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, ← smul_smul]

/-- Constant control points `fun _ ↦ v` have zero square-matrix derivative control points. -/
@[simp]
theorem pieceSquareDerivControlPoints_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (N : ℕ) (a b : ℝ) (v : E) (m : Fin (N + 1)) :
    pieceSquareDerivControlPoints N a b (fun _ ↦ v) m = 0 := by
  cases N with
  | zero => simp
  | succ M =>
    rw [pieceSquareDerivControlPoints_succ_eq_elevateControlPoints, elevateControlPoints_apply]
    simp

/-- Block-diagonal composite square Bernstein differentiation matrix across segments `k : Fin K`
on knot grid `t : Fin (K + 1) → ℝ`, indexed by `finProdFinEquiv.symm`. -/
noncomputable def compositeSquareDiffMatrix {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ) :
    Matrix (Fin (K * (N + 1))) (Fin (K * (N + 1))) ℝ :=
  Matrix.of fun i m ↦
    let pi := finProdFinEquiv.symm i; let pm := finProdFinEquiv.symm m
    if pi.1 = pm.1 then bernsteinSquareDiffMatrix N (t pi.1.castSucc) (t pi.1.succ) pi.2 pm.2
    else 0

/-- Definitional unfolding of `PaperLib.Polynomial.compositeSquareDiffMatrix`. -/
lemma compositeSquareDiffMatrix_def {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ) :
    compositeSquareDiffMatrix t N = Matrix.of fun i m ↦
      let pi := finProdFinEquiv.symm i; let pm := finProdFinEquiv.symm m
      if pi.1 = pm.1 then bernsteinSquareDiffMatrix N (t pi.1.castSucc) (t pi.1.succ) pi.2 pm.2
      else 0 := by rfl

/-- Entrywise evaluation of `PaperLib.Polynomial.compositeSquareDiffMatrix`. -/
lemma compositeSquareDiffMatrix_apply {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ)
    (i m : Fin (K * (N + 1))) :
    compositeSquareDiffMatrix t N i m =
      let pi := finProdFinEquiv.symm i; let pm := finProdFinEquiv.symm m
      if pi.1 = pm.1 then bernsteinSquareDiffMatrix N (t pi.1.castSucc) (t pi.1.succ) pi.2 pm.2
      else 0 := by rfl

/-- Block-entry evaluation of `PaperLib.Polynomial.compositeSquareDiffMatrix` on paired indices
`finProdFinEquiv (k₁, i)` and `finProdFinEquiv (k₂, j)`. -/
@[simp, grind =]
theorem compositeSquareDiffMatrix_finProdFinEquiv {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ)
    (k₁ k₂ : Fin K) (i j : Fin (N + 1)) :
    compositeSquareDiffMatrix t N (finProdFinEquiv (k₁, i)) (finProdFinEquiv (k₂, j)) =
      if k₁ = k₂ then bernsteinSquareDiffMatrix N (t k₁.castSucc) (t k₁.succ) i j else 0 := by
  simp [compositeSquareDiffMatrix_apply]

/-- Off-diagonal blocks (`k₁ ≠ k₂`) of `PaperLib.Polynomial.compositeSquareDiffMatrix` vanish. -/
theorem compositeSquareDiffMatrix_finProdFinEquiv_of_ne {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ)
    {k₁ k₂ : Fin K} (h : k₁ ≠ k₂) (i j : Fin (N + 1)) :
    compositeSquareDiffMatrix t N (finProdFinEquiv (k₁, i)) (finProdFinEquiv (k₂, j)) = 0 := by
  simp [h]

/-- At degree `N = 0`, `PaperLib.Polynomial.compositeSquareDiffMatrix` is the zero matrix. -/
@[simp]
theorem compositeSquareDiffMatrix_zero {K : ℕ} (t : Fin (K + 1) → ℝ) :
    compositeSquareDiffMatrix t 0 = 0 := by
  ext i m; simp [compositeSquareDiffMatrix_apply]

/-- Flattened derivative control points `Fin (K * (N + 1)) → E` obtained by multiplying
`flatControlPoints c` with `compositeSquareDiffMatrix t N`. -/
noncomputable def compositeSquareDerivFlat {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ)
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (c : Fin K → Fin (N + 1) → E)
    (m : Fin (K * (N + 1))) : E :=
  ∑ i : Fin (K * (N + 1)), compositeSquareDiffMatrix t N i m • flatControlPoints c i

/-- Function-level definitional unfolding of `PaperLib.Polynomial.compositeSquareDerivFlat`. -/
lemma compositeSquareDerivFlat_def {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ)
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (c : Fin K → Fin (N + 1) → E) :
    compositeSquareDerivFlat t N c = fun m ↦
      ∑ i : Fin (K * (N + 1)), compositeSquareDiffMatrix t N i m • flatControlPoints c i := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.Polynomial.compositeSquareDerivFlat`. -/
lemma compositeSquareDerivFlat_apply {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ)
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (c : Fin K → Fin (N + 1) → E)
    (m : Fin (K * (N + 1))) :
    compositeSquareDerivFlat t N c m =
      ∑ i : Fin (K * (N + 1)), compositeSquareDiffMatrix t N i m • flatControlPoints c i := by
  rfl

/-- Block-decoupling identity: evaluating `compositeSquareDerivFlat t N c` at
`finProdFinEquiv (k, j)` recovers
`pieceSquareDerivControlPoints N (t k.castSucc) (t k.succ) (c k) j`. -/
@[simp, grind =]
theorem compositeSquareDerivFlat_finProdFinEquiv {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ)
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (c : Fin K → Fin (N + 1) → E)
    (k : Fin K) (j : Fin (N + 1)) :
    compositeSquareDerivFlat t N c (finProdFinEquiv (k, j)) =
      pieceSquareDerivControlPoints N (t k.castSucc) (t k.succ) (c k) j := by
  rw [compositeSquareDerivFlat_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp_rw [compositeSquareDiffMatrix_finProdFinEquiv, flatControlPoints_finProdFinEquiv]
  have hk : (∑ k₁ : Fin K, ∑ i : Fin (N + 1),
        (if k₁ = k then bernsteinSquareDiffMatrix N (t k₁.castSucc) (t k₁.succ) i j else 0) •
          c k₁ i) =
      ∑ k₁ : Fin K, if k₁ = k then
        ∑ i : Fin (N + 1), bernsteinSquareDiffMatrix N (t k₁.castSucc) (t k₁.succ) i j • c k₁ i
      else 0 := by
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    by_cases h : k₁ = k <;> simp [h]
  rw [hk, Finset.sum_ite_eq']
  simp [pieceSquareDerivControlPoints_apply]

/-- Unflattening `compositeSquareDerivFlat t N c` recovers the segmentwise square-matrix
derivative control points. -/
theorem unflattenControlPoints_compositeSquareDerivFlat {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ)
    {E : Type*} [AddCommMonoid E] [Module ℝ E] (c : Fin K → Fin (N + 1) → E) (k : Fin K) :
    unflattenControlPoints K N (compositeSquareDerivFlat t N c) k =
      pieceSquareDerivControlPoints N (t k.castSucc) (t k.succ) (c k) := by
  funext j
  rw [unflattenControlPoints_apply, compositeSquareDerivFlat_finProdFinEquiv]

end DiffMatrix

section Differentiation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise derivative of the degree-`(M + 1)` interval Bernstein basis polynomial on `[a, b]`
for `a < b`, expressed via `bernsteinDiffEntry (M + 1) a b` and degree-`M` basis functions. -/
theorem hasDerivAt_intervalBernstein {a b : ℝ} (hab : a < b) (M : ℕ) (i : Fin (M + 2)) (s : ℝ) :
    HasDerivAt (intervalBernstein a b (M + 1) i)
      (∑ j : Fin (M + 1), bernsteinDiffEntry (M + 1) a b i j * intervalBernstein a b M j s)
      s := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have hp : HasDerivAt (fun u ↦ (bernsteinPolynomial ℝ (M + 1) i.val).eval u)
      ((bernsteinPolynomial ℝ (M + 1) i.val).derivative.eval ((s - a) / (b - a)))
      ((s - a) / (b - a)) := (bernsteinPolynomial ℝ (M + 1) i.val).hasDerivAt _
  have hu : HasDerivAt (fun x ↦ (x - a) / (b - a)) (1 / (b - a)) s := by
    refine (((hasDerivAt_id s).sub_const a).div (hasDerivAt_const s (b - a)) hba).congr_deriv ?_
    field_simp [hba]; ring
  have hcomp : HasDerivAt (intervalBernstein a b (M + 1) i)
      ((bernsteinPolynomial ℝ (M + 1) i.val).derivative.eval ((s - a) / (b - a)) *
        (1 / (b - a))) s := by
    simpa [Function.comp_def, ← intervalBernstein_def] using hp.comp s hu
  refine hcomp.congr_deriv ?_
  rw [← bernsteinInt_natCast ℝ (M + 1) i.val, derivative_bernsteinInt ℝ (M + 1) i.val,
    Nat.add_sub_cancel, eval_mul, eval_natCast, eval_sub]
  have hsplit : ∑ j : Fin (M + 1),
      bernsteinDiffEntry (M + 1) a b i j * intervalBernstein a b M j s =
      (∑ j : Fin (M + 1),
        if i.val = j.val then -(((M + 1 : ℕ) : ℝ) / (b - a)) * intervalBernstein a b M j s else 0) +
      (∑ j : Fin (M + 1),
        if i.val = j.val + 1 then (((M + 1 : ℕ) : ℝ) / (b - a)) * intervalBernstein a b M j s
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [bernsteinDiffEntry_def]
    split_ifs
    · omega
    all_goals simp
  have hsum1 : (∑ j : Fin (M + 1),
      if i.val = j.val then -(((M + 1 : ℕ) : ℝ) / (b - a)) * intervalBernstein a b M j s else 0) =
      -(((M + 1 : ℕ) : ℝ) / (b - a)) *
        (bernsteinInt ℝ M (i.val : ℤ)).eval ((s - a) / (b - a)) := by
    by_cases hi : i.val < M + 1
    · let j₀ : Fin (M + 1) := ⟨i.val, hi⟩
      have heq : ∀ j : Fin (M + 1), (i.val = j.val) ↔ j = j₀ := fun j ↦
        ⟨fun h ↦ Fin.ext (by simp [j₀, h]), fun h ↦ by subst h; rfl⟩
      simp_rw [heq, Finset.sum_ite_eq']; simp [j₀, bernsteinInt_natCast, intervalBernstein_def]
    · have hzero : ∀ j : Fin (M + 1), i.val ≠ j.val := fun j ↦ by omega
      simp [hzero, bernsteinInt_of_gt ℝ (by omega : (M : ℤ) < (i.val : ℤ))]
  have hsum2 : (∑ j : Fin (M + 1),
      if i.val = j.val + 1 then (((M + 1 : ℕ) : ℝ) / (b - a)) * intervalBernstein a b M j s
      else 0) =
      (((M + 1 : ℕ) : ℝ) / (b - a)) *
        (bernsteinInt ℝ M ((i.val : ℤ) - 1)).eval ((s - a) / (b - a)) := by
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hne : ∀ j : Fin (M + 1), i.val ≠ j.val + 1 := fun j ↦ by omega
      simp [hne, bernsteinInt_of_neg ℝ M (by omega : (i.val : ℤ) - 1 < 0)]
    · let j₁ : Fin (M + 1) := ⟨i.val - 1, by omega⟩
      have heq : ∀ j : Fin (M + 1), (i.val = j.val + 1) ↔ j = j₁ := fun j ↦
        ⟨fun h ↦ Fin.ext (by simp [j₁]; omega), fun h ↦ by subst h; simp [j₁]; omega⟩
      simp_rw [heq, Finset.sum_ite_eq']
      simp [j₁, show ((i.val : ℤ) - 1) = ((i.val - 1 : ℕ) : ℤ) by omega,
        bernsteinInt_natCast, intervalBernstein_def]
  rw [hsplit, hsum1, hsum2]; ring

/-- Derivative of a single degree-`N` composite Bernstein segment when `1 ≤ N` and
`t k.castSucc < t k.succ`, expressed as a degree-`(N - 1)` Bernstein curve with control points
`pieceDerivControlPoints N (t k.castSucc) (t k.succ) c`. -/
theorem hasDerivAt_compositeBernsteinPiece {K N : ℕ} (hN : 1 ≤ N) {t : Fin (K + 1) → ℝ}
    (c : Fin (N + 1) → E) {k : Fin K} (htk : t k.castSucc < t k.succ) (s : ℝ) :
    HasDerivAt (compositeBernsteinPiece t N c k)
      (∑ j : Fin N, intervalBernstein (t k.castSucc) (t k.succ) (N - 1) j s •
        pieceDerivControlPoints N (t k.castSucc) (t k.succ) c j) s := by
  cases N with
  | zero => omega
  | succ M =>
    rw [compositeBernsteinPiece_def]
    have hsum := HasDerivAt.fun_sum fun (i : Fin (M + 2)) (_ : i ∈ Finset.univ) ↦
      (hasDerivAt_intervalBernstein htk M i s).smul_const (c i)
    refine hsum.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    simp_rw [pieceDerivControlPoints_apply, Finset.smul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, ← smul_smul]

/-- A degree-`0` Bernstein segment is constant, hence has derivative `0` everywhere on `ℝ`. -/
theorem hasDerivAt_compositeBernsteinPiece_zero {K : ℕ} (t : Fin (K + 1) → ℝ)
    (c : Fin 1 → E) (k : Fin K) (s : ℝ) :
    HasDerivAt (compositeBernsteinPiece t 0 c k) 0 s := by
  have hconst : compositeBernsteinPiece t 0 c k = fun _ ↦ c 0 := by
    funext x; rw [compositeBernsteinPiece_apply]; simp [intervalBernstein_def, bernsteinPolynomial]
  rw [hconst]; exact hasDerivAt_const s (c 0)

/-- Square-matrix derivative formula for a single degree-`N` Bernstein segment for every `N : ℕ`
when `t k.castSucc < t k.succ`: the derivative equals the degree-`N` Bernstein curve with control
points `pieceSquareDerivControlPoints N (t k.castSucc) (t k.succ) c`. -/
theorem hasDerivAt_compositeBernsteinPiece_square {K : ℕ} (N : ℕ) {t : Fin (K + 1) → ℝ}
    (c : Fin (N + 1) → E) {k : Fin K} (htk : t k.castSucc < t k.succ) (s : ℝ) :
    HasDerivAt (compositeBernsteinPiece t N c k)
      (∑ m : Fin (N + 1), intervalBernstein (t k.castSucc) (t k.succ) N m s •
        pieceSquareDerivControlPoints N (t k.castSucc) (t k.succ) c m) s := by
  cases N with
  | zero =>
    simp only [pieceSquareDerivControlPoints_zero, smul_zero, Finset.sum_const_zero]
    exact hasDerivAt_compositeBernsteinPiece_zero t c k s
  | succ M =>
    refine (hasDerivAt_compositeBernsteinPiece (by omega : 1 ≤ M + 1) c htk s).congr_deriv ?_
    have helev := compositeBernsteinPiece_elevateControlPoints (Nat.le_succ M) t
      (pieceDerivControlPoints (M + 1) (t k.castSucc) (t k.succ) c) k s
    rw [← pieceSquareDerivControlPoints_succ_eq_elevateControlPoints] at helev
    simpa [compositeBernsteinPiece_apply] using helev.symm

/-- Every degree-`N` Bernstein segment with `t k.castSucc < t k.succ` is `C¹` (in fact smooth) on
`ℝ`. -/
theorem contDiff_compositeBernsteinPiece {K : ℕ} (N : ℕ) {t : Fin (K + 1) → ℝ}
    (c : Fin (N + 1) → E) {k : Fin K} (htk : t k.castSucc < t k.succ) :
    ContDiff ℝ 1 (compositeBernsteinPiece t N c k) := by
  have hfun : compositeBernsteinPiece t N c k = fun s ↦
      ∑ j : Fin (N + 1), (((N.choose j.val : ℝ) * (s - t k.castSucc) ^ j.val *
        (t k.succ - s) ^ (N - j.val) / (t k.succ - t k.castSucc) ^ N)) • c j := by
    funext s; rw [compositeBernsteinPiece_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [intervalBernstein_apply htk]
  rw [hfun]
  refine ContDiff.sum fun j _ ↦ (((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow
    j.val)).mul ((contDiff_const.sub contDiff_id).pow (N - j.val))).div_const _).smul
    contDiff_const

/-- Every knot-continuous composite Bernstein curve over a strictly increasing knot grid
`t : Fin (K + 1) → ℝ` (`0 < K`) is piecewise `C¹` on `[t 0, t (Fin.last K)]`. -/
theorem isPiecewiseC1On_compositeBernstein {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ}
    (ht : StrictMono t) (N : ℕ) {c : Fin K → Fin (N + 1) → E} (hc : IsKnotContinuous N c) :
    TauCeti.IsPiecewiseC1On (compositeBernstein hK t N c) (t 0) (t (Fin.last K)) := by
  let τ : ℕ → ℝ := fun i ↦ if hi : i ≤ K then t ⟨i, Nat.lt_succ_of_le hi⟩ else t (Fin.last K)
  have hchain : ∀ i < K,
      TauCeti.IsPiecewiseC1On (compositeBernstein hK t N c) (τ i) (τ (i + 1)) := fun i hi ↦ by
    let k : Fin K := ⟨i, hi⟩
    have hτi : τ i = t k.castSucc := by simp [τ, show i ≤ K by omega, k]
    have hτi1 : τ (i + 1) = t k.succ := by simp [τ, show i + 1 ≤ K by omega, k]
    rw [hτi, hτi1]
    have htk : t k.castSucc < t k.succ := ht Fin.castSucc_lt_succ
    refine (TauCeti.IsPiecewiseC1On.of_contDiffOn
      (contDiff_compositeBernsteinPiece N (c k) htk).contDiffOn).congr ?_
    rw [Set.uIcc_of_le htk.le]
    exact compositeBernstein_eqOn_Icc hK ht N hc k
  have hτ0 : τ 0 = t 0 := by simp [τ]
  have hτK : τ K = t (Fin.last K) := by simp [τ]; rfl
  simpa only [hτ0, hτK] using TauCeti.IsPiecewiseC1On.trans_iterate hchain

/-- On each open subinterval `(t k.castSucc, t k.succ)`, the composite Bernstein curve is
differentiable (without requiring knot continuity) with derivative given by
`pieceSquareDerivControlPoints`. -/
theorem hasDerivAt_compositeBernstein_of_mem_Ioo {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ}
    (ht : StrictMono t) (N : ℕ) (c : Fin K → Fin (N + 1) → E) {k : Fin K} {s : ℝ}
    (hs : s ∈ Set.Ioo (t k.castSucc) (t k.succ)) :
    HasDerivAt (compositeBernstein hK t N c)
      (compositeBernsteinPiece t N
        (pieceSquareDerivControlPoints N (t k.castSucc) (t k.succ) (c k)) k s) s := by
  have hd := hasDerivAt_compositeBernsteinPiece_square N (c k)
    (ht (Fin.castSucc_lt_succ (i := k))) s
  rw [← compositeBernsteinPiece_apply] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
  exact compositeBernstein_eq_piece_of_mem_Ico hK ht N c ⟨hx.1.le, hx.2⟩

end Differentiation

section Quadrature

/-- Equal Bernstein quadrature weight `(t k.succ - t k.castSucc) / (N + 1)` on the `k`-th
subinterval for degree `N`. -/
noncomputable def bernsteinQuadWeight {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ) (k : Fin K) : ℝ :=
  (t k.succ - t k.castSucc) / ((N : ℝ) + 1)

/-- Definitional unfolding of `PaperLib.Polynomial.bernsteinQuadWeight`. -/
lemma bernsteinQuadWeight_def {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ) (k : Fin K) :
    bernsteinQuadWeight t N k = (t k.succ - t k.castSucc) / ((N : ℝ) + 1) := by rfl

/-- Pointwise evaluation formula for `PaperLib.Polynomial.bernsteinQuadWeight`. -/
@[grind =]
theorem bernsteinQuadWeight_apply {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ) (k : Fin K) :
    bernsteinQuadWeight t N k = (t k.succ - t k.castSucc) / ((N : ℝ) + 1) := by rfl

/-- Positivity of `PaperLib.Polynomial.bernsteinQuadWeight` when `t k.castSucc < t k.succ`. -/
theorem bernsteinQuadWeight_pos {K : ℕ} {t : Fin (K + 1) → ℝ} (N : ℕ) {k : Fin K}
    (htk : t k.castSucc < t k.succ) : 0 < bernsteinQuadWeight t N k := by
  rw [bernsteinQuadWeight_apply]; exact div_pos (sub_pos.mpr htk) (by positivity)

/-- Nonnegativity of `PaperLib.Polynomial.bernsteinQuadWeight` when `t k.castSucc ≤ t k.succ`. -/
theorem bernsteinQuadWeight_nonneg {K : ℕ} {t : Fin (K + 1) → ℝ} (N : ℕ) {k : Fin K}
    (htk : t k.castSucc ≤ t k.succ) : 0 ≤ bernsteinQuadWeight t N k := by
  rw [bernsteinQuadWeight_apply]; exact div_nonneg (sub_nonneg.mpr htk) (by positivity)

private lemma sum_fin_succ_sub_castSucc {K : ℕ} (t : Fin (K + 1) → ℝ) :
    ∑ k : Fin K, (t k.succ - t k.castSucc) = t (Fin.last K) - t 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [← Fin.castSucc_succ]
    rw [ih (fun i ↦ t i.castSucc)]
    have h0 : (0 : Fin (K + 1)).castSucc = (0 : Fin (K + 2)) := Fin.ext rfl
    have hlast_succ : (Fin.last K).succ = Fin.last (K + 1) := Fin.ext (by simp [Fin.val_last])
    rw [h0, hlast_succ]
    ring

/-- Telescoping sum of `PaperLib.Polynomial.bernsteinQuadWeight` over all `K` segments. -/
theorem sum_bernsteinQuadWeight {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ) :
    ∑ k : Fin K, bernsteinQuadWeight t N k = (t (Fin.last K) - t 0) / ((N : ℝ) + 1) := by
  simp_rw [bernsteinQuadWeight_apply, ← Finset.sum_div, sum_fin_succ_sub_castSucc]

private noncomputable def knotNatSeq {K : ℕ} (t : Fin (K + 1) → ℝ) (i : ℕ) : ℝ :=
  if hi : i ≤ K then t ⟨i, Nat.lt_succ_of_le hi⟩ else t (Fin.last K)

private lemma knotNatSeq_of_le {K : ℕ} (t : Fin (K + 1) → ℝ) {i : ℕ} (hi : i ≤ K) :
    knotNatSeq t i = t ⟨i, Nat.lt_succ_of_le hi⟩ := by
  simp [knotNatSeq, hi]

private lemma intervalIntegrable_knotCells_of_eqOn_Ioo {F : Type*} [NormedAddCommGroup F]
    {K : ℕ} {t : Fin (K + 1) → ℝ} (ht : StrictMono t)
    {f : ℝ → F} {g : Fin K → ℝ → F}
    (hint : ∀ k : Fin K, IntervalIntegrable (g k) MeasureTheory.volume (t k.castSucc) (t k.succ))
    (heq : ∀ k : Fin K, Set.EqOn f (g k) (Set.Ioo (t k.castSucc) (t k.succ))) :
    ∀ i < K, IntervalIntegrable f MeasureTheory.volume (knotNatSeq t i) (knotNatSeq t (i + 1)) := by
  intro i hi; let k : Fin K := ⟨i, hi⟩
  rw [knotNatSeq_of_le t (by omega : i ≤ K), knotNatSeq_of_le t (by omega : i + 1 ≤ K)]
  refine (hint k).congr_uIoo ?_
  rw [Set.uIoo_of_le (ht (Fin.castSucc_lt_succ (i := k))).le]
  exact (heq k).symm

private lemma intervalIntegrable_of_eqOn_Ioo {F : Type*} [NormedAddCommGroup F]
    {K : ℕ} {t : Fin (K + 1) → ℝ} (ht : StrictMono t) {f : ℝ → F} {g : Fin K → ℝ → F}
    (hint : ∀ k : Fin K, IntervalIntegrable (g k) MeasureTheory.volume (t k.castSucc) (t k.succ))
    (heq : ∀ k : Fin K, Set.EqOn f (g k) (Set.Ioo (t k.castSucc) (t k.succ))) :
    IntervalIntegrable f MeasureTheory.volume (t 0) (t (Fin.last K)) := by
  have ha0 : knotNatSeq t 0 = t 0 := knotNatSeq_of_le t (Nat.zero_le K)
  have haK : knotNatSeq t K = t (Fin.last K) := by rw [knotNatSeq_of_le t le_rfl]; rfl
  simpa only [ha0, haK] using
    IntervalIntegrable.trans_iterate (intervalIntegrable_knotCells_of_eqOn_Ioo ht hint heq)

private lemma intervalIntegral_eq_sum_pieces_of_eqOn_Ioo {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : ℕ} {t : Fin (K + 1) → ℝ} (ht : StrictMono t) {f : ℝ → F}
    {g : Fin K → ℝ → F}
    (hint : ∀ k : Fin K, IntervalIntegrable (g k) MeasureTheory.volume (t k.castSucc) (t k.succ))
    (heq : ∀ k : Fin K, Set.EqOn f (g k) (Set.Ioo (t k.castSucc) (t k.succ))) :
    ∫ s in t 0..t (Fin.last K), f s = ∑ k : Fin K, ∫ s in t k.castSucc..t k.succ, g k s := by
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (intervalIntegrable_knotCells_of_eqOn_Ioo ht hint heq)
  have ha0 : knotNatSeq t 0 = t 0 := knotNatSeq_of_le t (Nat.zero_le K)
  have haK : knotNatSeq t K = t (Fin.last K) := by rw [knotNatSeq_of_le t le_rfl]; rfl
  rw [← ha0, ← haK, ← hadj, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(knotNatSeq_of_le t k.isLt.le).trans (congrArg t (Fin.ext rfl)),
    (knotNatSeq_of_le t k.isLt).trans (congrArg t (Fin.ext rfl))]
  exact intervalIntegral.integral_congr_Ioo_of_le (ht (Fin.castSucc_lt_succ (i := k))).le (heq k)

private lemma intervalIntegral_sum_intervalBernstein_mul {K : ℕ} {t : Fin (K + 1) → ℝ}
    (N : ℕ) {k : Fin K} (htk : t k.castSucc < t k.succ) (w : Fin (N + 1) → ℝ) :
    ∫ s in t k.castSucc..t k.succ,
        ∑ j : Fin (N + 1), intervalBernstein (t k.castSucc) (t k.succ) N j s * w j =
      bernsteinQuadWeight t N k * ∑ j : Fin (N + 1), w j := by
  have hints : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
      IntervalIntegrable (fun s : ℝ ↦
        intervalBernstein (t k.castSucc) (t k.succ) N j s * w j)
        MeasureTheory.volume (t k.castSucc) (t k.succ) := fun j _ ↦
    ((continuous_intervalBernstein (t k.castSucc) (t k.succ) N j).mul
      continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hints, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_mul_const,
    integral_intervalBernstein htk (Nat.lt_succ_iff.mp j.isLt), bernsteinQuadWeight_apply]

/-- Exact quadrature of a single degree-`N` Bernstein segment over `[t k.castSucc, t k.succ]`. -/
theorem intervalIntegral_compositeBernsteinPiece {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : ℕ} {t : Fin (K + 1) → ℝ} (N : ℕ)
    (c : Fin (N + 1) → E) {k : Fin K} (htk : t k.castSucc < t k.succ) :
    ∫ s in t k.castSucc..t k.succ, compositeBernsteinPiece t N c k s =
      bernsteinQuadWeight t N k • ∑ j : Fin (N + 1), c j := by
  simp_rw [compositeBernsteinPiece_apply]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))),
      IntervalIntegrable (fun s : ℝ ↦
        intervalBernstein (t k.castSucc) (t k.succ) N j s • c j)
        MeasureTheory.volume (t k.castSucc) (t k.succ) := fun j _ ↦
    ((continuous_intervalBernstein (t k.castSucc) (t k.succ) N j).smul
      continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hint, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_smul_const,
    integral_intervalBernstein htk (Nat.lt_succ_iff.mp j.isLt), bernsteinQuadWeight_apply]

/-- Interval integrability of a composite Bernstein curve on `[t 0, t (Fin.last K)]` without
requiring knot continuity. -/
theorem intervalIntegrable_compositeBernstein {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ} (ht : StrictMono t) (N : ℕ)
    (c : Fin K → Fin (N + 1) → E) :
    IntervalIntegrable (compositeBernstein hK t N c) MeasureTheory.volume
      (t 0) (t (Fin.last K)) :=
  intervalIntegrable_of_eqOn_Ioo ht
    (fun k ↦ (continuous_compositeBernsteinPiece t N (c k) k).intervalIntegrable _ _)
    (fun _ _ hs ↦ compositeBernstein_eq_piece_of_mem_Ico hK ht N c ⟨hs.1.le, hs.2⟩)

/-- Exact equal-weight composite Bernstein quadrature over `[t 0, t (Fin.last K)]` without
requiring knot continuity. -/
theorem intervalIntegral_compositeBernstein {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ}
    (ht : StrictMono t) (N : ℕ) (c : Fin K → Fin (N + 1) → E) :
    ∫ s in t 0..t (Fin.last K), compositeBernstein hK t N c s =
      ∑ k : Fin K, bernsteinQuadWeight t N k • ∑ j : Fin (N + 1), c k j := by
  rw [intervalIntegral_eq_sum_pieces_of_eqOn_Ioo ht
    (fun k ↦ (continuous_compositeBernsteinPiece t N (c k) k).intervalIntegrable _ _)
    (fun _ _ hs ↦ compositeBernstein_eq_piece_of_mem_Ico hK ht N c ⟨hs.1.le, hs.2⟩)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact intervalIntegral_compositeBernsteinPiece N (c k) (ht Fin.castSucc_lt_succ)

private lemma sum_intervalBernstein_fin (a b : ℝ) (N : ℕ) (s : ℝ) :
    ∑ j : Fin (N + 1), intervalBernstein a b N j s = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ intervalBernstein a b N j s)]
  exact sum_intervalBernstein a b N s

/-- Convex functional integral bound for composite Bernstein curves (without requiring knot
continuity): if `F : E → ℝ` is convex and continuous on `S` and all control points `c k j` lie in
`S`, then `∫ s in t 0..t (Fin.last K), F (compositeBernstein hK t N c s)` is bounded above by the
Bernstein-weighted sum `∑ k, bernsteinQuadWeight t N k * ∑ j, F (c k j)`. -/
theorem intervalIntegral_comp_compositeBernstein_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ} (ht : StrictMono t)
    (N : ℕ) (c : Fin K → Fin (N + 1) → E) {S : Set E} {F : E → ℝ}
    (hf : ConvexOn ℝ S F) (hFc : ContinuousOn F S) (hc : ∀ k j, c k j ∈ S) :
    ∫ s in t 0..t (Fin.last K), F (compositeBernstein hK t N c s) ≤
      ∑ k : Fin K, bernsteinQuadWeight t N k * ∑ j : Fin (N + 1), F (c k j) := by
  have hint_piece : ∀ k : Fin K, IntervalIntegrable
      (fun s ↦ F (compositeBernsteinPiece t N (c k) k s))
      MeasureTheory.volume (t k.castSucc) (t k.succ) := fun k ↦ by
    have htk : t k.castSucc < t k.succ := ht Fin.castSucc_lt_succ
    have hmaps : Set.MapsTo (compositeBernsteinPiece t N (c k) k)
        (Set.Icc (t k.castSucc) (t k.succ)) S := fun s hs ↦
      (convexHull_min (Set.range_subset_iff.mpr (hc k)) hf.1)
        (compositeBernsteinPiece_mem_convexHull N (c k) htk hs)
    exact (hFc.comp (continuous_compositeBernsteinPiece t N (c k) k).continuousOn
      hmaps).intervalIntegrable_of_Icc htk.le
  have heq_Ioo : ∀ k : Fin K, Set.EqOn (fun s ↦ F (compositeBernstein hK t N c s))
      (fun s ↦ F (compositeBernsteinPiece t N (c k) k s)) (Set.Ioo (t k.castSucc) (t k.succ)) :=
    fun _ s hs ↦ by
      dsimp only; rw [compositeBernstein_eq_piece_of_mem_Ico hK ht N c ⟨hs.1.le, hs.2⟩]
  rw [intervalIntegral_eq_sum_pieces_of_eqOn_Ioo ht hint_piece heq_Ioo]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have htk : t k.castSucc < t k.succ := ht Fin.castSucc_lt_succ
  let h : ℝ → ℝ := fun s ↦
    ∑ j : Fin (N + 1), intervalBernstein (t k.castSucc) (t k.succ) N j s * F (c k j)
  have hint_h : IntervalIntegrable h MeasureTheory.volume (t k.castSucc) (t k.succ) := by
    dsimp [h]
    exact (continuous_finsetSum (Finset.univ : Finset (Fin (N + 1))) fun j _ ↦
      (continuous_intervalBernstein (t k.castSucc) (t k.succ) N j).mul
        continuous_const).intervalIntegrable (μ := MeasureTheory.volume) _ _
  have hle : ∀ s ∈ Set.Icc (t k.castSucc) (t k.succ),
      F (compositeBernsteinPiece t N (c k) k s) ≤ h s := fun s hs ↦ by
    rw [compositeBernsteinPiece_apply]
    simpa [h, smul_eq_mul] using hf.map_sum_le
      (fun (j : Fin (N + 1)) _ ↦ intervalBernstein_nonneg htk N j hs)
      (sum_intervalBernstein_fin (t k.castSucc) (t k.succ) N s) fun j _ ↦ hc k j
  exact (intervalIntegral.integral_mono_on htk.le (hint_piece k) hint_h hle).trans_eq
    (intervalIntegral_sum_intervalBernstein_mul N htk (fun j ↦ F (c k j)))

/-- Exact integration identity for an affine functional `x ↦ ℓ x + b` composed with a composite
Bernstein curve (without requiring knot continuity). -/
theorem intervalIntegral_comp_compositeBernstein_affine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ} (ht : StrictMono t)
    (N : ℕ) (c : Fin K → Fin (N + 1) → E) (ℓ : E →L[ℝ] ℝ) (b : ℝ) :
    ∫ s in t 0..t (Fin.last K), (ℓ (compositeBernstein hK t N c s) + b) =
      ∑ k : Fin K, bernsteinQuadWeight t N k * ∑ j : Fin (N + 1), (ℓ (c k j) + b) := by
  have hint_piece : ∀ k : Fin K, IntervalIntegrable
      (fun s ↦ ℓ (compositeBernsteinPiece t N (c k) k s) + b)
      MeasureTheory.volume (t k.castSucc) (t k.succ) := fun k ↦
    ((ℓ.continuous.comp (continuous_compositeBernsteinPiece t N (c k) k)).add
      continuous_const).intervalIntegrable _ _
  have heq_Ioo : ∀ k : Fin K, Set.EqOn (fun s ↦ ℓ (compositeBernstein hK t N c s) + b)
      (fun s ↦ ℓ (compositeBernsteinPiece t N (c k) k s) + b)
      (Set.Ioo (t k.castSucc) (t k.succ)) := fun _ s hs ↦ by
    dsimp only; rw [compositeBernstein_eq_piece_of_mem_Ico hK ht N c ⟨hs.1.le, hs.2⟩]
  rw [intervalIntegral_eq_sum_pieces_of_eqOn_Ioo ht hint_piece heq_Ioo]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have htk : t k.castSucc < t k.succ := ht Fin.castSucc_lt_succ
  have hexp : ∀ s : ℝ, ℓ (compositeBernsteinPiece t N (c k) k s) + b =
      ∑ j : Fin (N + 1), intervalBernstein (t k.castSucc) (t k.succ) N j s * (ℓ (c k j) + b) :=
    fun s ↦ by
    rw [compositeBernsteinPiece_apply, map_sum]
    simp_rw [map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      sum_intervalBernstein_fin, one_mul]
  simp_rw [hexp]
  exact intervalIntegral_sum_intervalBernstein_mul N htk (fun j ↦ ℓ (c k j) + b)

/-- Integral squared-norm control-point stability bound for composite Bernstein curves (without
requiring knot continuity). -/
theorem intervalIntegral_norm_sq_compositeBernstein_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℕ} (hK : 0 < K) {t : Fin (K + 1) → ℝ} (ht : StrictMono t)
    (N : ℕ) (c₁ c₂ : Fin K → Fin (N + 1) → E) :
    ∫ s in t 0..t (Fin.last K),
        ‖compositeBernstein hK t N c₁ s - compositeBernstein hK t N c₂ s‖ ^ 2 ≤
      ∑ k : Fin K, bernsteinQuadWeight t N k * ∑ j : Fin (N + 1), ‖c₁ k j - c₂ k j‖ ^ 2 := by
  have hsub : ∀ s : ℝ, compositeBernstein hK t N c₁ s - compositeBernstein hK t N c₂ s =
      compositeBernstein hK t N (fun k j ↦ c₁ k j - c₂ k j) s := fun s ↦ by
    simp_rw [compositeBernstein_apply, compositeBernsteinPiece_apply, ← Finset.sum_sub_distrib,
      ← smul_sub]
  have hconv : ConvexOn ℝ (Set.univ : Set E) (fun x : E ↦ ‖x‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
    have hsq1 := pow_le_pow_left₀ (norm_nonneg (a • x + b • y)) htri 2
    have hsq2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) := by
        rw [hab, one_mul]
      nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖)]
    simpa [smul_eq_mul] using hsq1.trans hsq2
  simpa only [hsub] using intervalIntegral_comp_compositeBernstein_le hK ht N
    (fun k j ↦ c₁ k j - c₂ k j) hconv (continuous_norm.pow 2).continuousOn fun _ _ ↦ Set.mem_univ _

end Quadrature

section UniformConvergence

/-- Uniformly sampled composite Bernstein control points for `f : ℝ → ℝ` over knot grid
`t : Fin (K + 1) → ℝ`: evaluates `f` at `t k.castSucc + (j / N) * (t k.succ - t k.castSucc)`
(and at `t k.castSucc` when `N = 0`). -/
noncomputable def compositeBernsteinApprox {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ)
    (f : ℝ → ℝ) (k : Fin K) (j : Fin (N + 1)) : ℝ :=
  f (if N = 0 then t k.castSucc
    else t k.castSucc + ((j : ℝ) / (N : ℝ)) * (t k.succ - t k.castSucc))

/-- Definitional unfolding of `PaperLib.Polynomial.compositeBernsteinApprox`. -/
lemma compositeBernsteinApprox_def {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ) (f : ℝ → ℝ) :
    compositeBernsteinApprox t N f = fun (k : Fin K) (j : Fin (N + 1)) ↦
      f (if N = 0 then t k.castSucc
        else t k.castSucc + ((j : ℝ) / (N : ℝ)) * (t k.succ - t k.castSucc)) := by rfl

/-- Pointwise evaluation formula for `PaperLib.Polynomial.compositeBernsteinApprox`. -/
lemma compositeBernsteinApprox_apply {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ) (f : ℝ → ℝ)
    (k : Fin K) (j : Fin (N + 1)) :
    compositeBernsteinApprox t N f k j =
      f (if N = 0 then t k.castSucc
        else t k.castSucc + ((j : ℝ) / (N : ℝ)) * (t k.succ - t k.castSucc)) := by rfl

/-- At degree `N = 0`, `compositeBernsteinApprox` evaluates `f` at `t k.castSucc`. -/
@[simp, grind =]
theorem compositeBernsteinApprox_zero {K : ℕ} (t : Fin (K + 1) → ℝ) (f : ℝ → ℝ)
    (k : Fin K) (j : Fin 1) : compositeBernsteinApprox t 0 f k j = f (t k.castSucc) := by
  simp [compositeBernsteinApprox_apply]

/-- At `j = 0`, `compositeBernsteinApprox` evaluates `f` at `t k.castSucc`. -/
@[simp, grind =]
theorem compositeBernsteinApprox_left {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ) (f : ℝ → ℝ)
    (k : Fin K) : compositeBernsteinApprox t N f k 0 = f (t k.castSucc) := by
  rw [compositeBernsteinApprox_apply]; split_ifs <;> simp

/-- At `j = Fin.last N` (`1 ≤ N`), `compositeBernsteinApprox` evaluates `f` at `t k.succ`. -/
@[simp, grind =]
theorem compositeBernsteinApprox_right {K N : ℕ} (hN : 1 ≤ N) (t : Fin (K + 1) → ℝ)
    (f : ℝ → ℝ) (k : Fin K) :
    compositeBernsteinApprox t N f k (Fin.last N) = f (t k.succ) := by
  have hN0 : N ≠ 0 := by omega
  rw [compositeBernsteinApprox_apply]
  simp [hN0, Fin.val_last]

/-- Constant functions yield constant control points under `compositeBernsteinApprox`. -/
@[simp]
theorem compositeBernsteinApprox_const {K : ℕ} (t : Fin (K + 1) → ℝ) (N : ℕ) (v : ℝ)
    (k : Fin K) (j : Fin (N + 1)) :
    compositeBernsteinApprox t N (fun _ ↦ v) k j = v := by
  rfl

/-- Uniformly sampled composite Bernstein control points satisfy `IsKnotContinuous` whenever
`1 ≤ N`. -/
theorem isKnotContinuous_compositeBernsteinApprox {K N : ℕ} (hN : 1 ≤ N)
    (t : Fin (K + 1) → ℝ) (f : ℝ → ℝ) :
    IsKnotContinuous N (compositeBernsteinApprox t N f) := by
  rw [isKnotContinuous_iff]
  intro k
  rw [compositeBernsteinApprox_right hN, compositeBernsteinApprox_left]
  exact congrArg (fun i ↦ f (t i)) (Fin.ext (by simp))

/-- On every segment, `compositeBernsteinPiece` with `compositeBernsteinApprox` control points
agrees identically with `intervalBernsteinApprox (t k.castSucc) (t k.succ) N f`. -/
theorem compositeBernsteinPiece_compositeBernsteinApprox {K : ℕ} (t : Fin (K + 1) → ℝ)
    (N : ℕ) (f : ℝ → ℝ) (k : Fin K) (s : ℝ) :
    compositeBernsteinPiece t N (compositeBernsteinApprox t N f k) k s =
      intervalBernsteinApprox (t k.castSucc) (t k.succ) N f s := by
  rw [compositeBernsteinPiece_apply, intervalBernsteinApprox_apply,
    ← Fin.sum_univ_eq_sum_range (fun ν : ℕ ↦
      f (if N = 0 then t k.castSucc
        else t k.castSucc + ((ν : ℝ) / (N : ℝ)) * (t k.succ - t k.castSucc)) *
        intervalBernstein (t k.castSucc) (t k.succ) N ν s)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [compositeBernsteinApprox_apply, smul_eq_mul, mul_comm]

/-- For `1 ≤ N` and `StrictMono t`, the composite Bernstein approximant agrees with
`intervalBernsteinApprox (t k.castSucc) (t k.succ) N f` on each closed subinterval
`[t k.castSucc, t k.succ]`. -/
theorem compositeBernstein_compositeBernsteinApprox_eqOn_Icc {K : ℕ} (hK : 0 < K)
    {t : Fin (K + 1) → ℝ} (ht : StrictMono t) {N : ℕ} (hN : 1 ≤ N) (f : ℝ → ℝ) (k : Fin K) :
    Set.EqOn (compositeBernstein hK t N (compositeBernsteinApprox t N f))
      (intervalBernsteinApprox (t k.castSucc) (t k.succ) N f)
      (Set.Icc (t k.castSucc) (t k.succ)) := by
  intro s hs
  rw [compositeBernstein_eqOn_Icc hK ht N (isKnotContinuous_compositeBernsteinApprox hN t f) k hs,
    compositeBernsteinPiece_compositeBernsteinApprox]

/-- Uniform Weierstrass convergence of composite Bernstein approximation on `[t 0, t (Fin.last K)]`:
for `0 < K`, `StrictMono t`, and `ContinuousOn f (Set.Icc (t 0) (t (Fin.last K)))`,
`compositeBernstein hK t N (compositeBernsteinApprox t N f)` converges uniformly to `f` on
`[t 0, t (Fin.last K)]` as `N → ∞`. -/
theorem tendstoUniformlyOn_compositeBernsteinApprox {K : ℕ} (hK : 0 < K)
    {t : Fin (K + 1) → ℝ} (ht : StrictMono t) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (t 0) (t (Fin.last K)))) :
    TendstoUniformlyOn (fun N ↦ compositeBernstein hK t N (compositeBernsteinApprox t N f))
      f Filter.atTop (Set.Icc (t 0) (t (Fin.last K))) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hpiece : ∀ k : Fin K, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ s ∈ Set.Icc (t k.castSucc) (t k.succ),
      dist (f s) (intervalBernsteinApprox (t k.castSucc) (t k.succ) N f s) < ε := fun k ↦ by
    have hsub : Set.Icc (t k.castSucc) (t k.succ) ⊆ Set.Icc (t 0) (t (Fin.last K)) :=
      Set.Icc_subset_Icc (ht.monotone (Fin.zero_le _)) (ht.monotone (Fin.le_last _))
    have htend := tendstoUniformlyOn_intervalBernsteinApprox (ht Fin.castSucc_lt_succ)
      (hf.mono hsub)
    exact Filter.eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp htend) ε hε)
  choose N₀ hN₀ using hpiece
  refine Filter.eventually_atTop.mpr ⟨max 1 (Finset.univ.sup N₀), fun N hN s hs ↦ ?_⟩
  have h1N : 1 ≤ N := (le_max_left 1 _).trans hN
  let k := compositeBernsteinIndex hK t s
  have hsk : s ∈ Set.Icc (t k.castSucc) (t k.succ) := mem_Icc_compositeBernsteinIndex hK ht hs
  have hNk : N₀ k ≤ N := (Finset.le_sup (Finset.mem_univ k)).trans ((le_max_right 1 _).trans hN)
  rw [compositeBernstein_compositeBernsteinApprox_eqOn_Icc hK ht h1N f k hsk]
  exact hN₀ k N hNk s hsk

end UniformConvergence

section Witnesses

private def planarVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then x else y

private lemma planarVec_ofLp_zero (x y : ℝ) : (planarVec x y).ofLp 0 = x := rfl

private lemma planarVec_ofLp_one (x y : ℝ) : (planarVec x y).ofLp 1 = y := rfl

/-- Nontrivial `K = 2, N = 2` witness in `EuclideanSpace ℝ (Fin 2)`: constructs a knot-continuous
two-segment quadratic trajectory over `t = ![0, 1, 2]` with a genuine corner at `t 1 = 1`
(different one-sided derivatives at `1`), verifies `IsKnotContinuous`, `TauCeti.IsPiecewiseC1On`,
the exact interior derivative at `1 / 4` via `bernsteinSquareDiffMatrix` equal to `(2, 2)`, and the
exact definite integral over `[0, 2]` via `bernsteinQuadWeight` equal to `(4, 1)`. -/
private theorem exists_compositeBernstein_calculus_witness :
    ∃ (t : Fin 3 → ℝ) (c : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2)),
      StrictMono t ∧ IsKnotContinuous 2 c ∧
        TauCeti.IsPiecewiseC1On (compositeBernstein (by omega) t 2 c) (t 0) (t (Fin.last 2)) ∧
        HasDerivAt (compositeBernstein (by omega) t 2 c)
          (∑ m : Fin 3,
            intervalBernstein (t 0) (t 1) 2 m (1 / 4) •
              ∑ i : Fin 3, bernsteinSquareDiffMatrix 2 (t 0) (t 1) i m • c 0 i)
          (1 / 4) ∧
        (∑ m : Fin 3,
          intervalBernstein (t 0) (t 1) 2 m (1 / 4) •
            ∑ i : Fin 3, bernsteinSquareDiffMatrix 2 (t 0) (t 1) i m • c 0 i) =
          WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 2) ∧
        (∫ s in t 0..t (Fin.last 2), compositeBernstein (by omega) t 2 c s) =
          ∑ k : Fin 2, bernsteinQuadWeight t 2 k • ∑ j : Fin 3, c k j ∧
        (∑ k : Fin 2, bernsteinQuadWeight t 2 k • ∑ j : Fin 3, c k j) =
          WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (4 : ℝ) else 1) := by
  let t : Fin 3 → ℝ := fun i ↦ (i : ℝ)
  let c : Fin 2 → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![![planarVec 0 0, planarVec 1 2, planarVec 2 0],
      ![planarVec 2 0, planarVec 3 1, planarVec 4 0]]
  have ht : StrictMono t := fun _ _ hij ↦ Nat.cast_lt.mpr hij
  have hc : IsKnotContinuous 2 c := by
    rw [isKnotContinuous_iff]; intro k; fin_cases k; rfl
  have hmem : (1 / 4 : ℝ) ∈ Set.Ioo (t (0 : Fin 2).castSucc) (t (0 : Fin 2).succ) := by
    simp only [t, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Nat.cast_zero, zero_add,
      Nat.cast_one]; exact ⟨by norm_num, by norm_num⟩
  have hderiv := hasDerivAt_compositeBernstein_of_mem_Ioo (by omega) ht 2 c hmem
  have hderiv_eq :
      compositeBernsteinPiece t 2
          (pieceSquareDerivControlPoints 2 (t (0 : Fin 2).castSucc) (t (0 : Fin 2).succ) (c 0)) 0
          (1 / 4) =
        ∑ m : Fin 3, intervalBernstein (t 0) (t 1) 2 m (1 / 4) •
          ∑ i : Fin 3, bernsteinSquareDiffMatrix 2 (t 0) (t 1) i m • c 0 i := by
    rw [compositeBernsteinPiece_apply]; simp_rw [pieceSquareDerivControlPoints_apply]; rfl
  rw [hderiv_eq] at hderiv
  have hderiv_val :
      (∑ m : Fin 3, intervalBernstein (t 0) (t 1) 2 m (1 / 4) •
        ∑ i : Fin 3, bernsteinSquareDiffMatrix 2 (t 0) (t 1) i m • c 0 i) =
        WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 2) := by
    have ht01 : t 0 < t 1 := ht (by decide : (0 : Fin 3) < 1)
    have h0 : t 0 = 0 := by simp [t]
    have h1 : t 1 = 1 := by simp [t]
    have hsq : ∀ m : Fin 3, pieceSquareDerivControlPoints 2 (t 0) (t 1) (c 0) m =
        ![planarVec 2 4, planarVec 2 0, planarVec 2 (-4)] m := fun m ↦ by
      fin_cases m <;> dsimp
      · rw [pieceSquareDerivControlPoints_succ_eq_elevateControlPoints, elevateControlPoints_left]
        ext i; fin_cases i
        · simp [c, h0, h1, planarVec_ofLp_zero]
        · simp [c, h0, h1, planarVec_ofLp_one]; norm_num
      · rw [pieceSquareDerivControlPoints_succ_eq_elevateControlPoints, elevateControlPoints_apply,
          Fin.sum_univ_two]
        ext i; fin_cases i <;>
          simp [bernsteinDegElevEntry_apply, c, h0, h1, planarVec_ofLp_zero, planarVec_ofLp_one]
      · rw [pieceSquareDerivControlPoints_succ_eq_elevateControlPoints]
        change elevateControlPoints 1 2 (pieceDerivControlPoints 2 (t 0) (t 1) (c 0))
          (Fin.last 2) = planarVec 2 (-4)
        rw [elevateControlPoints_right (by omega)]
        ext i; fin_cases i
        · simp [c, h0, h1, planarVec_ofLp_zero]; norm_num
        · simp [c, h0, h1, planarVec_ofLp_one]; norm_num
    have hsum_eq :
        (∑ m : Fin 3, intervalBernstein (t 0) (t 1) 2 m (1 / 4) •
          ∑ i : Fin 3, bernsteinSquareDiffMatrix 2 (t 0) (t 1) i m • c 0 i) =
          ∑ m : Fin 3, intervalBernstein (t 0) (t 1) 2 m (1 / 4) •
            pieceSquareDerivControlPoints 2 (t 0) (t 1) (c 0) m :=
      Finset.sum_congr rfl fun m _ ↦ by rw [pieceSquareDerivControlPoints_apply]
    rw [hsum_eq, Fin.sum_univ_three]
    simp only [hsq, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    simp_rw [intervalBernstein_apply ht01, h0, h1]
    ext i; fin_cases i <;> simp [planarVec_ofLp_zero, planarVec_ofLp_one] <;> norm_num
  have hint_eq := intervalIntegral_compositeBernstein (by omega) ht 2 c
  have hint_val :
      (∑ k : Fin 2, bernsteinQuadWeight t 2 k • ∑ j : Fin 3, c k j) =
        WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (4 : ℝ) else 1) := by
    have hw : ∀ k : Fin 2, bernsteinQuadWeight t 2 k = 1 / 3 := fun k ↦ by
      fin_cases k <;> { rw [bernsteinQuadWeight_apply]; simp [t]; norm_num }
    rw [Fin.sum_univ_two, hw 0, hw 1, Fin.sum_univ_three, Fin.sum_univ_three]
    ext i; fin_cases i <;> simp [c, planarVec_ofLp_zero, planarVec_ofLp_one] <;> norm_num
  exact ⟨t, c, ht, hc, isPiecewiseC1On_compositeBernstein (by omega) ht 2 hc,
    hderiv, hderiv_val, hint_eq, hint_val⟩

end Witnesses

end PaperLib.Polynomial
