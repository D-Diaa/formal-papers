module

public import PaperLib.Optimization.LinearProgramming.BoxQuadratic.Duality

import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.SemidefiniteCone

/-!
# Conic Slater Strong Duality and Semidefinite KKT Optimality for SDP-RLT

This module develops conic semidefinite duality, Slater strong duality, simultaneous primal–dual
attainment, and semidefinite Karush–Kuhn–Tucker (`KKT`) optimality for the `SDP-RLT` relaxation
`(RS)` of box-constrained quadratic programs over a finite index type `ι`:

1. **Dual arrow matrix and complementary-slackness orthogonality**:
   `PaperLib.Optimization.dualArrowMatrix`, trace pairing
   `PaperLib.Optimization.trace_unitArrowMatrix_mul_dualArrowMatrix`, matrix-product annihilation
   `PaperLib.Optimization.dualArrowMatrix_mul_unitArrowMatrix_eq_zero_of_trace_eq_zero`,
   `PaperLib.Optimization.trace_mul_sub_vecMulVec_eq_zero_of_trace_eq_zero`, and rank-one recovery
   `PaperLib.Optimization.eq_self_and_vecMulVec_of_posDef_trace_eq_zero` when `H` is positive
   definite.
2. **SDP-RLT dual `(RS-D)` and weak duality**: `PaperLib.Optimization.sdpRltDualObj`,
   `PaperLib.Optimization.IsSDPRLTDualFeasible`, `PaperLib.Optimization.sdpRltDualVal`,
   `PaperLib.Optimization.IsSDPRLTKKT`, exact conic Lagrangian gap identity
   `PaperLib.Optimization.sdpRlt_duality_gap_eq`, and weak duality
   `PaperLib.Optimization.sdpRlt_weak_duality`.
3. **Primal Slater strong duality, attainment, and semidefinite KKT characterization**:
   `PaperLib.Optimization.exists_sdpRltDualFeasible_eq_sdpRltVal`,
   `PaperLib.Optimization.isMinOn_sdpRltFeasibleSet_iff_kkt`,
   `PaperLib.Optimization.sdpRlt_strong_duality_and_attainment`,
   `PaperLib.Optimization.sdpRltDualVal_eq_sdpRltVal`, together with a `Fin 2` non-vacuity and
   strict-separation check.

## Main definitions

- `PaperLib.Optimization.dualArrowMatrix`, `PaperLib.Optimization.sdpRltDualObj`,
  `PaperLib.Optimization.IsSDPRLTDualFeasible`, `PaperLib.Optimization.sdpRltDualVal`,
  `PaperLib.Optimization.IsSDPRLTKKT`.

## Main results

- `PaperLib.Optimization.trace_unitArrowMatrix_mul_dualArrowMatrix`,
  `PaperLib.Optimization.dualArrowMatrix_mul_unitArrowMatrix_eq_zero_of_trace_eq_zero`,
  `PaperLib.Optimization.trace_mul_sub_vecMulVec_eq_zero_of_trace_eq_zero`,
  `PaperLib.Optimization.eq_self_and_vecMulVec_of_posDef_trace_eq_zero`.
- `PaperLib.Optimization.sdpRlt_duality_gap_eq`, `PaperLib.Optimization.sdpRlt_weak_duality`.
- `PaperLib.Optimization.exists_sdpRltDualFeasible_eq_sdpRltVal`,
  `PaperLib.Optimization.isMinOn_sdpRltFeasibleSet_iff_kkt`,
  `PaperLib.Optimization.sdpRlt_strong_duality_and_attainment`,
  `PaperLib.Optimization.sdpRltDualVal_eq_sdpRltVal`.

## References

- K. M. Anstreicher, *Semidefinite programming versus the reformulation-linearization technique
  for nonconvex quadratically constrained quadratic programming*, J. Global Optim. (2009),
  DOI: 10.1007/s10898-008-9372-0.
- S. Burer and D. Vandenbussche, *A finite branch-and-bound algorithm for nonconvex quadratic
  programming via semidefinite relaxations*, Math. Program. (2008),
  DOI: 10.1007/s10107-006-0080-6.
- A. Ben-Tal and A. Nemirovski, *Lectures on Modern Convex Optimization*, Society for Industrial
  and Applied Mathematics (2001), DOI: 10.1137/1.9780898718829.
- H. Wolkowicz, R. Saigal, and L. Vandenberghe, *Handbook of Semidefinite Programming*,
  Springer (2000), DOI: 10.1007/978-1-4615-4381-7.
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press (2004),
  DOI: 10.1017/cbo9780511804441.
-/

public section

open Matrix Set
open scoped BigOperators

namespace PaperLib.Optimization

/-! ### Dual Arrow Matrix and Complementary-Slackness Orthogonality -/

section DualArrowMatrix

variable {ι : Type*}

/-- Dual arrow symmetric block matrix $\begin{bmatrix} \beta & h^\top \\ h & H \end{bmatrix}$ on
`Unit ⊕ ι`. -/
@[expose] def dualArrowMatrix (β : ℝ) (h : ι → ℝ) (H : Matrix ι ι ℝ) :
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ β) (Matrix.replicateRow Unit h)
    (Matrix.replicateRow Unit h)ᵀ H

/-- Definitional formula for `PaperLib.Optimization.dualArrowMatrix`. -/
lemma dualArrowMatrix_def (β : ℝ) (h : ι → ℝ) (H : Matrix ι ι ℝ) :
    dualArrowMatrix β h H =
      Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ β) (Matrix.replicateRow Unit h)
        (Matrix.replicateRow Unit h)ᵀ H := rfl

/-- Top-left `(inl a, inl b)` entry of `PaperLib.Optimization.dualArrowMatrix β h H` is `β`. -/
@[simp, grind =] lemma dualArrowMatrix_inl_inl (β : ℝ) (h : ι → ℝ) (H : Matrix ι ι ℝ)
    (a b : Unit) :
    dualArrowMatrix β h H (Sum.inl a) (Sum.inl b) = β := by
  rw [Subsingleton.elim a (), Subsingleton.elim b ()]; simp [dualArrowMatrix_def]

/-- Top-right `(inl a, inr j)` entry of `PaperLib.Optimization.dualArrowMatrix β h H` is `h j`. -/
@[simp, grind =] lemma dualArrowMatrix_inl_inr (β : ℝ) (h : ι → ℝ) (H : Matrix ι ι ℝ)
    (a : Unit) (j : ι) :
    dualArrowMatrix β h H (Sum.inl a) (Sum.inr j) = h j := by
  simp [dualArrowMatrix_def]

/-- Bottom-left `(inr i, inl b)` entry of `PaperLib.Optimization.dualArrowMatrix β h H` is
`h i`. -/
@[simp, grind =] lemma dualArrowMatrix_inr_inl (β : ℝ) (h : ι → ℝ) (H : Matrix ι ι ℝ)
    (i : ι) (b : Unit) :
    dualArrowMatrix β h H (Sum.inr i) (Sum.inl b) = h i := by
  simp [dualArrowMatrix_def]

/-- Bottom-right `(inr i, inr j)` entry of `PaperLib.Optimization.dualArrowMatrix β h H` is
`H i j`. -/
@[simp, grind =] lemma dualArrowMatrix_inr_inr (β : ℝ) (h : ι → ℝ) (H : Matrix ι ι ℝ)
    (i j : ι) :
    dualArrowMatrix β h H (Sum.inr i) (Sum.inr j) = H i j := by
  simp [dualArrowMatrix_def]

/-- Symmetry of `PaperLib.Optimization.dualArrowMatrix β h H` is equivalent to symmetry of `H`. -/
@[simp] theorem isSymm_dualArrowMatrix_iff {β : ℝ} {h : ι → ℝ} {H : Matrix ι ι ℝ} :
    (dualArrowMatrix β h H).IsSymm ↔ H.IsSymm := by
  rw [dualArrowMatrix_def, Matrix.isSymm_fromBlocks_iff]
  simp only [Matrix.transpose_replicateRow, Matrix.transpose_replicateCol, true_and,
    and_iff_right_iff_imp]
  intro _
  ext
  rfl

variable [Fintype ι]

/-- Frobenius inner product of `unitArrowMatrix x X` and `dualArrowMatrix β h H`:
`((unitArrowMatrix x X)ᵀ * dualArrowMatrix β h H).trace = β + 2 * (x ⬝ᵥ h) + (Xᵀ * H).trace`. -/
theorem trace_unitArrowMatrix_mul_dualArrowMatrix (x : ι → ℝ) (X : Matrix ι ι ℝ)
    (β : ℝ) (h : ι → ℝ) (H : Matrix ι ι ℝ) :
    ((unitArrowMatrix x X)ᵀ * dualArrowMatrix β h H).trace =
      β + 2 * (x ⬝ᵥ h) + (Xᵀ * H).trace := by
  rw [trace_transpose_mul_eq_sum, trace_transpose_mul_eq_sum]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
    Finset.sum_singleton, unitArrowMatrix_inl_inl, dualArrowMatrix_inl_inl, one_mul,
    unitArrowMatrix_inl_inr, dualArrowMatrix_inl_inr, unitArrowMatrix_inr_inl,
    dualArrowMatrix_inr_inl, unitArrowMatrix_inr_inr, dualArrowMatrix_inr_inr, dotProduct,
    Finset.sum_add_distrib]
  ring

/-- When both `unitArrowMatrix x X` and `dualArrowMatrix β h H` are positive semidefinite and their
trace inner product vanishes, their matrix product vanishes, yielding `h = -(H *ᵥ x)`,
`β = -(h ⬝ᵥ x)`, and `H * (X - Matrix.vecMulVec x x) = 0`. -/
theorem dualArrowMatrix_mul_unitArrowMatrix_eq_zero_of_trace_eq_zero
    {x : ι → ℝ} {X : Matrix ι ι ℝ} {β : ℝ} {h : ι → ℝ} {H : Matrix ι ι ℝ}
    (hP : (unitArrowMatrix x X).PosSemidef) (hD : (dualArrowMatrix β h H).PosSemidef)
    (htr : ((unitArrowMatrix x X)ᵀ * dualArrowMatrix β h H).trace = 0) :
    h = -(H *ᵥ x) ∧ β = -(h ⬝ᵥ x) ∧ H * (X - Matrix.vecMulVec x x) = 0 := by
  have hPsym : (unitArrowMatrix x X).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hDsym : (dualArrowMatrix β h H).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hD.isHermitian
  let Ps : Matrix.SymmFrobenius (Unit ⊕ ι) :=
    Matrix.SymmFrobenius.ofIsSymm (unitArrowMatrix x X) hPsym
  let Ds : Matrix.SymmFrobenius (Unit ⊕ ι) :=
    Matrix.SymmFrobenius.ofIsSymm (dualArrowMatrix β h H) hDsym
  have hPs_mem : Ps ∈ ProperCone.psdCone (Unit ⊕ ι) :=
    ProperCone.mem_psdCone_iff.mpr hP
  have hDs_mem : Ds ∈ ProperCone.psdCone (Unit ⊕ ι) :=
    ProperCone.mem_psdCone_iff.mpr hD
  have hinner0 : inner ℝ Ps Ds = 0 := by
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, ← hPsym.eq]
    exact htr
  have hmul0 : dualArrowMatrix β h H * unitArrowMatrix x X = 0 := by
    have hcomm := (ProperCone.inner_eq_zero_iff_comm_mul_eq_zero_of_mem_psdCone
      hPs_mem hDs_mem).mp hinner0
    simpa only [Ps, Ds, Matrix.SymmFrobenius.toMatrix_ofIsSymm] using hcomm
  have hh : h = -(H *ᵥ x) := by
    ext i
    have hi := congrFun (congrFun hmul0 (Sum.inr i)) (Sum.inl ())
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, dualArrowMatrix_inr_inl,
      unitArrowMatrix_inl_inl, mul_one, dualArrowMatrix_inr_inr, unitArrowMatrix_inr_inl,
      Matrix.zero_apply] at hi
    simp only [Pi.neg_apply, mulVec, dotProduct]
    linarith
  have hβ : β = -(h ⬝ᵥ x) := by
    have h00 := congrFun (congrFun hmul0 (Sum.inl ())) (Sum.inl ())
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, dualArrowMatrix_inl_inl,
      unitArrowMatrix_inl_inl, mul_one, dualArrowMatrix_inl_inr, unitArrowMatrix_inr_inl,
      Matrix.zero_apply] at h00
    simp only [dotProduct]
    linarith
  have hHdiff : H * (X - Matrix.vecMulVec x x) = 0 := by
    ext i j
    have hij := congrFun (congrFun hmul0 (Sum.inr i)) (Sum.inr j)
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, dualArrowMatrix_inr_inl,
      unitArrowMatrix_inl_inr, dualArrowMatrix_inr_inr, unitArrowMatrix_inr_inr,
      Matrix.zero_apply] at hij
    have hhi : h i = -∑ k : ι, H i k * x k := by
      have := congrFun hh i
      simpa only [Pi.neg_apply, mulVec, dotProduct] using this
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, mul_sub,
      Finset.sum_sub_distrib, Matrix.zero_apply]
    have hsum : ∑ k : ι, H i k * (x k * x j) = (∑ k : ι, H i k * x k) * x j := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hhi' : ∑ k : ι, H i k * x k = -h i := by linarith
    rw [hsum, hhi']
    linarith
  exact ⟨hh, hβ, hHdiff⟩

/-- Trace orthogonality `(Hᵀ * (X - Matrix.vecMulVec x x)).trace = 0` under PSD complementary
slackness of `unitArrowMatrix x X` and `dualArrowMatrix β h H`. -/
theorem trace_mul_sub_vecMulVec_eq_zero_of_trace_eq_zero
    {x : ι → ℝ} {X : Matrix ι ι ℝ} {β : ℝ} {h : ι → ℝ} {H : Matrix ι ι ℝ}
    (hP : (unitArrowMatrix x X).PosSemidef) (hD : (dualArrowMatrix β h H).PosSemidef)
    (htr : ((unitArrowMatrix x X)ᵀ * dualArrowMatrix β h H).trace = 0) :
    (Hᵀ * (X - Matrix.vecMulVec x x)).trace = 0 := by
  have hDsym : (dualArrowMatrix β h H).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp hD.isHermitian
  have hHsym : H.IsSymm := isSymm_dualArrowMatrix_iff.mp hDsym
  obtain ⟨_, _, hmul⟩ :=
    dualArrowMatrix_mul_unitArrowMatrix_eq_zero_of_trace_eq_zero hP hD htr
  rw [hHsym.eq, hmul, Matrix.trace_zero]

/-- When `H` is positive definite, `h = -(H *ᵥ xhat)`, `β = -(h ⬝ᵥ xhat)`, and
`(unitArrowMatrix x X)ᵀ * dualArrowMatrix β h H` has zero trace with
`(unitArrowMatrix x X).PosSemidef`, we must have `x = xhat` and
`X = Matrix.vecMulVec xhat xhat`. -/
theorem eq_self_and_vecMulVec_of_posDef_trace_eq_zero
    {x xhat : ι → ℝ} {X : Matrix ι ι ℝ} {β : ℝ} {h : ι → ℝ} {H : Matrix ι ι ℝ}
    (hH : H.PosDef) (hP : (unitArrowMatrix x X).PosSemidef)
    (hh : h = -(H *ᵥ xhat)) (hβ : β = -(h ⬝ᵥ xhat))
    (htr : ((unitArrowMatrix x X)ᵀ * dualArrowMatrix β h H).trace = 0) :
    x = xhat ∧ X = Matrix.vecMulVec xhat xhat := by
  have hHsym : H.IsSymm := Matrix.isHermitian_iff_isSymm.mp hH.isHermitian
  have hD : (dualArrowMatrix β h H).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_dualArrowMatrix_iff.mpr hHsym)) fun w ↦ ?_
    let a : ℝ := w (.inl ())
    let v : ι → ℝ := fun i ↦ w (.inr i)
    let u : ι → ℝ := v - a • xhat
    have hquad : star w ⬝ᵥ (dualArrowMatrix β h H *ᵥ w) = u ⬝ᵥ (H *ᵥ u) := by
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique,
        PUnit.default_eq_unit, Finset.sum_singleton, star_trivial]
      have hunit : w (Sum.inl default) = w (Sum.inl ()) := rfl
      rw [hunit]
      simp only [dualArrowMatrix_inl_inl, dualArrowMatrix_inl_inr, dualArrowMatrix_inr_inl,
        dualArrowMatrix_inr_inr, hh, hβ, dotProduct, mulVec, Pi.neg_apply, u, v, a,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      simp only [mul_add, mul_sub, sub_mul, mul_neg, neg_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      have hsym : ∑ x : ι, ∑ i : ι, w (.inl ()) * (H x i * (xhat i * w (.inr x))) =
          ∑ x : ι, ∑ x_1 : ι, w (.inl ()) * (xhat x * (H x x_1 * w (.inr x_1))) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
          rw [hHsym.apply x y]; ring
      have h1 : ∀ x y : ι, w (.inr x) * (H x y * (xhat y * w (.inl ()))) =
          w (.inr x) * (H x y * (w (.inl ()) * xhat y)) := fun _ _ ↦ by ring
      have h2 : ∀ x y : ι, w (.inl ()) * (H x y * (xhat y * (xhat x * w (.inl ())))) =
          w (.inl ()) * (xhat x * (H x y * (w (.inl ()) * xhat y))) := fun _ _ ↦ by ring
      rw [hsym]
      simp_rw [h1, h2]
      ring
    rw [hquad]
    simpa only [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg u
  obtain ⟨hhx, _, hHdiff⟩ :=
    dualArrowMatrix_mul_unitArrowMatrix_eq_zero_of_trace_eq_zero hP hD htr
  have hx_eq : x = xhat := by
    have hmul_eq : H *ᵥ (x - xhat) = 0 := by
      rw [mulVec_sub]
      have h1 : H *ᵥ x = -h := by rw [hhx, neg_neg]
      have h2 : H *ᵥ xhat = -h := by rw [hh, neg_neg]
      rw [h1, h2, sub_self]
    by_contra hne
    have hpos := hH.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    rw [hmul_eq, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  subst hx_eq
  refine ⟨rfl, ?_⟩
  ext i j
  simp only [Matrix.vecMulVec_apply]
  by_contra hij
  let col : ι → ℝ := fun k ↦ (X - Matrix.vecMulVec x x) k j
  have hcol_ne : col ≠ 0 := fun h0 ↦ hij (sub_eq_zero.mp (congrFun h0 i))
  have hcol_zero : H *ᵥ col = 0 := by
    ext k
    have hk := congrFun (congrFun hHdiff k) j
    simpa [mulVec, dotProduct, Matrix.mul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, col]
      using hk
  have hpos := hH.dotProduct_mulVec_pos hcol_ne
  rw [hcol_zero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

end DualArrowMatrix

/-! ### SDP-RLT Dual `(RS-D)`, Weak Duality, and Conic Slater Strong Duality -/

section SDPRLTDuality

variable {ι : Type*} [Fintype ι]

/-- Dual objective $-e^\top u - \frac{1}{2} e^\top W e - \frac{1}{2} \beta$ of the SDP-RLT dual
`(RS-D)`. -/
@[expose] noncomputable def sdpRltDualObj (u : ι → ℝ) (W : Matrix ι ι ℝ) (β : ℝ) : ℝ :=
  rltDualObj u W - (1 / 2 : ℝ) * β

/-- Definitional formula for `PaperLib.Optimization.sdpRltDualObj`. -/
lemma sdpRltDualObj_def (u : ι → ℝ) (W : Matrix ι ι ℝ) (β : ℝ) :
    sdpRltDualObj u W β = rltDualObj u W - (1 / 2 : ℝ) * β := rfl

/-- Coordinate sum formula for `PaperLib.Optimization.sdpRltDualObj`. -/
@[simp, grind =] theorem sdpRltDualObj_eq_sum (u : ι → ℝ) (W : Matrix ι ι ℝ) (β : ℝ) :
    sdpRltDualObj u W β =
      -(∑ i : ι, u i) - (1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, W i j) - (1 / 2 : ℝ) * β := by
  rw [sdpRltDualObj_def, rltDualObj_eq_sum]

/-- Dual feasibility predicate for `(RS-D)`: `W, Z, H` are symmetric,
`-u + v - W e + Yᵀ e + h = c`, `W - Y - Yᵀ + Z + H = Q`, `u, v, W, Y, Z ≥ 0`, and
`dualArrowMatrix β h H succeq 0`. -/
@[expose] def IsSDPRLTDualFeasible (Q : Matrix ι ι ℝ) (c u v : ι → ℝ) (W Y Z : Matrix ι ι ℝ)
    (β : ℝ) (h : ι → ℝ) (H : Matrix ι ι ℝ) : Prop :=
  W.IsSymm ∧ Z.IsSymm ∧ H.IsSymm ∧
    -u + v - W *ᵥ (fun _ ↦ 1) + Yᵀ *ᵥ (fun _ ↦ 1) + h = c ∧
    W - Y - Yᵀ + Z + H = Q ∧
    (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧
    (∀ i j, 0 ≤ W i j) ∧ (∀ i j, 0 ≤ Y i j) ∧ (∀ i j, 0 ≤ Z i j) ∧
    (dualArrowMatrix β h H).PosSemidef

/-- Definitional equality for `PaperLib.Optimization.IsSDPRLTDualFeasible`. -/
lemma isSDPRLTDualFeasible_def (Q : Matrix ι ι ℝ) (c u v : ι → ℝ) (W Y Z : Matrix ι ι ℝ)
    (β : ℝ) (h : ι → ℝ) (H : Matrix ι ι ℝ) :
    IsSDPRLTDualFeasible Q c u v W Y Z β h H =
      (W.IsSymm ∧ Z.IsSymm ∧ H.IsSymm ∧
        -u + v - W *ᵥ (fun _ ↦ 1) + Yᵀ *ᵥ (fun _ ↦ 1) + h = c ∧
        W - Y - Yᵀ + Z + H = Q ∧
        (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧
        (∀ i j, 0 ≤ W i j) ∧ (∀ i j, 0 ≤ Y i j) ∧ (∀ i j, 0 ≤ Z i j) ∧
        (dualArrowMatrix β h H).PosSemidef) := rfl

/-- Characterization of `PaperLib.Optimization.IsSDPRLTDualFeasible`. -/
@[grind =] lemma isSDPRLTDualFeasible_iff {Q : Matrix ι ι ℝ} {c u v : ι → ℝ}
    {W Y Z : Matrix ι ι ℝ} {β : ℝ} {h : ι → ℝ} {H : Matrix ι ι ℝ} :
    IsSDPRLTDualFeasible Q c u v W Y Z β h H ↔
      W.IsSymm ∧ Z.IsSymm ∧ H.IsSymm ∧
        -u + v - W *ᵥ (fun _ ↦ 1) + Yᵀ *ᵥ (fun _ ↦ 1) + h = c ∧
        W - Y - Yᵀ + Z + H = Q ∧
        (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧
        (∀ i j, 0 ≤ W i j) ∧ (∀ i j, 0 ≤ Y i j) ∧ (∀ i j, 0 ≤ Z i j) ∧
        (dualArrowMatrix β h H).PosSemidef := .rfl

/-- Dual optimal value of the SDP-RLT dual `(RS-D)`. -/
@[expose] noncomputable def sdpRltDualVal (Q : Matrix ι ι ℝ) (c : ι → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (u v : ι → ℝ) (W Y Z : Matrix ι ι ℝ) (β : ℝ) (h : ι → ℝ) (H : Matrix ι ι ℝ),
    IsSDPRLTDualFeasible Q c u v W Y Z β h H ∧ r = sdpRltDualObj u W β}

/-- Definitional formula for `PaperLib.Optimization.sdpRltDualVal`. -/
lemma sdpRltDualVal_def (Q : Matrix ι ι ℝ) (c : ι → ℝ) :
    sdpRltDualVal Q c =
      sSup {r : ℝ | ∃ (u v : ι → ℝ) (W Y Z : Matrix ι ι ℝ) (β : ℝ) (h : ι → ℝ)
        (H : Matrix ι ι ℝ),
        IsSDPRLTDualFeasible Q c u v W Y Z β h H ∧ r = sdpRltDualObj u W β} := rfl

/-- Primal–dual semidefinite KKT optimality conditions for `(RS)` and `(RS-D)`. -/
@[expose] def IsSDPRLTKKT (Q : Matrix ι ι ℝ) (c x : ι → ℝ) (X : Matrix ι ι ℝ)
    (u v : ι → ℝ) (W Y Z : Matrix ι ι ℝ) (β : ℝ) (h : ι → ℝ) (H : Matrix ι ι ℝ) : Prop :=
  (x, X) ∈ sdpRltFeasibleSet ι ∧
    IsSDPRLTDualFeasible Q c u v W Y Z β h H ∧
    u ⬝ᵥ (fun i ↦ 1 - x i) = 0 ∧
    v ⬝ᵥ x = 0 ∧
    (Wᵀ * (X - Matrix.vecMulVec x (fun _ ↦ 1) - Matrix.vecMulVec (fun _ ↦ 1) x +
      Matrix.of (fun _ _ : ι ↦ (1 : ℝ)))).trace = 0 ∧
    (Yᵀ * (Matrix.vecMulVec (fun _ ↦ 1) x - X)).trace = 0 ∧
    (Zᵀ * X).trace = 0 ∧
    ((unitArrowMatrix x X)ᵀ * dualArrowMatrix β h H).trace = 0

/-- Definitional equality for `PaperLib.Optimization.IsSDPRLTKKT`. -/
lemma isSDPRLTKKT_def (Q : Matrix ι ι ℝ) (c x : ι → ℝ) (X : Matrix ι ι ℝ)
    (u v : ι → ℝ) (W Y Z : Matrix ι ι ℝ) (β : ℝ) (h : ι → ℝ) (H : Matrix ι ι ℝ) :
    IsSDPRLTKKT Q c x X u v W Y Z β h H =
      ((x, X) ∈ sdpRltFeasibleSet ι ∧
        IsSDPRLTDualFeasible Q c u v W Y Z β h H ∧
        u ⬝ᵥ (fun i ↦ 1 - x i) = 0 ∧
        v ⬝ᵥ x = 0 ∧
        (Wᵀ * (X - Matrix.vecMulVec x (fun _ ↦ 1) - Matrix.vecMulVec (fun _ ↦ 1) x +
          Matrix.of (fun _ _ : ι ↦ (1 : ℝ)))).trace = 0 ∧
        (Yᵀ * (Matrix.vecMulVec (fun _ ↦ 1) x - X)).trace = 0 ∧
        (Zᵀ * X).trace = 0 ∧
        ((unitArrowMatrix x X)ᵀ * dualArrowMatrix β h H).trace = 0) := rfl

/-- Characterization of `PaperLib.Optimization.IsSDPRLTKKT`. -/
@[grind =] lemma isSDPRLTKKT_iff {Q : Matrix ι ι ℝ} {c x : ι → ℝ} {X : Matrix ι ι ℝ}
    {u v : ι → ℝ} {W Y Z : Matrix ι ι ℝ} {β : ℝ} {h : ι → ℝ} {H : Matrix ι ι ℝ} :
    IsSDPRLTKKT Q c x X u v W Y Z β h H ↔
      (x, X) ∈ sdpRltFeasibleSet ι ∧
        IsSDPRLTDualFeasible Q c u v W Y Z β h H ∧
        u ⬝ᵥ (fun i ↦ 1 - x i) = 0 ∧
        v ⬝ᵥ x = 0 ∧
        (Wᵀ * (X - Matrix.vecMulVec x (fun _ ↦ 1) - Matrix.vecMulVec (fun _ ↦ 1) x +
          Matrix.of (fun _ _ : ι ↦ (1 : ℝ)))).trace = 0 ∧
        (Yᵀ * (Matrix.vecMulVec (fun _ ↦ 1) x - X)).trace = 0 ∧
        (Zᵀ * X).trace = 0 ∧
        ((unitArrowMatrix x X)ᵀ * dualArrowMatrix β h H).trace = 0 := .rfl

/-- Exact conic Lagrangian duality gap identity between `(RS)` and `(RS-D)`. -/
theorem sdpRlt_duality_gap_eq {Q : Matrix ι ι ℝ} {c : ι → ℝ} (x : ι → ℝ) {X : Matrix ι ι ℝ}
    (hX : X.IsSymm) {u v : ι → ℝ} {W Y Z : Matrix ι ι ℝ} (β : ℝ) {h : ι → ℝ}
    {H : Matrix ι ι ℝ} (hW : W.IsSymm)
    (hc : -u + v - W *ᵥ (fun _ ↦ 1) + Yᵀ *ᵥ (fun _ ↦ 1) + h = c)
    (hQ : W - Y - Yᵀ + Z + H = Q) :
    liftedQuadObj Q c x X - sdpRltDualObj u W β =
      u ⬝ᵥ (fun i ↦ 1 - x i) +
      v ⬝ᵥ x +
      (1 / 2 : ℝ) * (Wᵀ * (X - Matrix.vecMulVec x (fun _ ↦ 1) -
        Matrix.vecMulVec (fun _ ↦ 1) x + Matrix.of (fun _ _ : ι ↦ (1 : ℝ)))).trace +
      (Yᵀ * (Matrix.vecMulVec (fun _ ↦ 1) x - X)).trace +
      (1 / 2 : ℝ) * (Zᵀ * X).trace +
      (1 / 2 : ℝ) * ((unitArrowMatrix x X)ᵀ * dualArrowMatrix β h H).trace := by
  have hc' : -u + v - W *ᵥ (fun _ ↦ 1) + Yᵀ *ᵥ (fun _ ↦ 1) = c - h := by
    rw [← hc]; abel
  have hQ' : W - Y - Yᵀ + Z = Q - H := by
    rw [← hQ]; abel
  have hrlt := rlt_duality_gap_eq x hX hW hc' hQ'
  have htr := trace_unitArrowMatrix_mul_dualArrowMatrix x X β h H
  have hobj : liftedQuadObj (Q - H) (c - h) x X =
      liftedQuadObj Q c x X - ((1 / 2 : ℝ) * (Xᵀ * H).trace + x ⬝ᵥ h) := by
    simp only [liftedQuadObj_eq_sum, Matrix.sub_apply, Pi.sub_apply, dotProduct, sub_mul,
      Finset.sum_sub_distrib]
    have hxh : ∑ i : ι, x i * h i = ∑ i : ι, h i * x i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hXH : ∑ i : ι, ∑ j : ι, H i j * X i j = ∑ i : ι, ∑ j : ι, X i j * H i j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [trace_transpose_mul_eq_sum, hxh, hXH]
    ring
  rw [sdpRltDualObj_def]
  linarith

/-- Weak conic duality between `(RS)` and `(RS-D)`: for any primal feasible `(x, X)` and dual
feasible `(u, v, W, Y, Z, β, h, H)`, `sdpRltDualObj u W β ≤ liftedQuadObj Q c x X`. -/
theorem sdpRlt_weak_duality {Q : Matrix ι ι ℝ} {c x : ι → ℝ} {X : Matrix ι ι ℝ}
    (hp : (x, X) ∈ sdpRltFeasibleSet ι) {u v : ι → ℝ} {W Y Z : Matrix ι ι ℝ}
    {β : ℝ} {h : ι → ℝ} {H : Matrix ι ι ℝ}
    (hd : IsSDPRLTDualFeasible Q c u v W Y Z β h H) :
    sdpRltDualObj u W β ≤ liftedQuadObj Q c x X := by
  obtain ⟨hWsymm, hZsymm, hHsymm, hc, hQ, hu, hv, hW, hY, hZ, hpsd⟩ := hd
  have hXsymm : X.IsSymm := (mem_rltFeasibleSet_iff_matrix_ineq.mp hp.1).2.1
  have hc' : -u + v - W *ᵥ (fun _ ↦ 1) + Yᵀ *ᵥ (fun _ ↦ 1) = c - h := by
    rw [← hc]; abel
  have hQ' : W - Y - Yᵀ + Z = Q - H := by
    rw [← hQ]; abel
  have hd_rlt : IsRLTDualFeasible (Q - H) (c - h) u v W Y Z :=
    ⟨hWsymm, hZsymm, hc', hQ', hu, hv, hW, hY, hZ⟩
  have hrlt_weak := rlt_weak_duality hp.1 hd_rlt
  have hobj : liftedQuadObj (Q - H) (c - h) x X =
      liftedQuadObj Q c x X - ((1 / 2 : ℝ) * (Xᵀ * H).trace + x ⬝ᵥ h) := by
    simp only [liftedQuadObj_eq_sum, Matrix.sub_apply, Pi.sub_apply, dotProduct, sub_mul,
      Finset.sum_sub_distrib]
    have hxh : ∑ i : ι, x i * h i = ∑ i : ι, h i * x i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hXH : ∑ i : ι, ∑ j : ι, H i j * X i j = ∑ i : ι, ∑ j : ι, X i j * H i j :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [trace_transpose_mul_eq_sum, hxh, hXH]
    ring
  have hPsym : (unitArrowMatrix x X).IsSymm := isSymm_unitArrowMatrix_iff.mpr hXsymm
  have hDsym : (dualArrowMatrix β h H).IsSymm := isSymm_dualArrowMatrix_iff.mpr hHsymm
  let Ps : Matrix.SymmFrobenius (Unit ⊕ ι) :=
    Matrix.SymmFrobenius.ofIsSymm (unitArrowMatrix x X) hPsym
  let Ds : Matrix.SymmFrobenius (Unit ⊕ ι) :=
    Matrix.SymmFrobenius.ofIsSymm (dualArrowMatrix β h H) hDsym
  have hinner_nn : 0 ≤ inner ℝ Ps Ds :=
    ProperCone.inner_nonneg_of_mem_psdCone
      (ProperCone.mem_psdCone_iff.mpr (posSemidef_unitArrowMatrix_iff.mpr hp.2))
      (ProperCone.mem_psdCone_iff.mpr hpsd)
  have htr_nn : 0 ≤ ((unitArrowMatrix x X)ᵀ * dualArrowMatrix β h H).trace := by
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      Matrix.SymmFrobenius.toMatrix_ofIsSymm, ← hPsym.eq] at hinner_nn
    exact hinner_nn
  have htr := trace_unitArrowMatrix_mul_dualArrowMatrix x X β h H
  rw [sdpRltDualObj_def]
  linarith

end SDPRLTDuality

section SDPRLTConicHelpers

private inductive SDPRLTIneqIdx (ι : Type*)
  | upper (i : ι)
  | lower (i : ι)
  | mccLower (p : ι × ι)
  | mccUpper (p : ι × ι)
  | nonnegX (p : ι × ι)
  deriving Fintype, DecidableEq

private def sdpRltIneqRHS {ι : Type*} : SDPRLTIneqIdx ι → ℝ
  | .upper _ => -1
  | .lower _ => 0
  | .mccLower _ => -1
  | .mccUpper _ => 0
  | .nonnegX _ => 0

private def sdpRltIneqEval {ι : Type*} (x : ι → ℝ) (X : Matrix ι ι ℝ) :
    SDPRLTIneqIdx ι → ℝ
  | .upper i => -x i
  | .lower i => x i
  | .mccLower (i, j) => X i j - x i - x j
  | .mccUpper (i, j) => x j - X i j
  | .nonnegX (i, j) => X i j

private lemma sum_sdpRltIneqIdx {α : Type*} [Fintype α] (f : SDPRLTIneqIdx α → ℝ) :
    (∑ r : SDPRLTIneqIdx α, f r) =
      (∑ i : α, f (.upper i)) + (∑ i : α, f (.lower i)) +
      (∑ p : α × α, f (.mccLower p)) + (∑ p : α × α, f (.mccUpper p)) +
      (∑ p : α × α, f (.nonnegX p)) := by
  let toSum : SDPRLTIneqIdx α → α ⊕ α ⊕ (α × α) ⊕ (α × α) ⊕ (α × α)
    | .upper i => .inl i
    | .lower i => .inr (.inl i)
    | .mccLower p => .inr (.inr (.inl p))
    | .mccUpper p => .inr (.inr (.inr (.inl p)))
    | .nonnegX p => .inr (.inr (.inr (.inr p)))
  let ofSum : α ⊕ α ⊕ (α × α) ⊕ (α × α) ⊕ (α × α) → SDPRLTIneqIdx α
    | .inl i => .upper i
    | .inr (.inl i) => .lower i
    | .inr (.inr (.inl p)) => .mccLower p
    | .inr (.inr (.inr (.inl p))) => .mccUpper p
    | .inr (.inr (.inr (.inr p))) => .nonnegX p
  have hleft : Function.LeftInverse ofSum toSum := by
    rintro (i | i | p | p | p) <;> rfl
  have hright : Function.RightInverse ofSum toSum := by
    rintro (i | i | p | p | p) <;> rfl
  let e : SDPRLTIneqIdx α ≃ α ⊕ α ⊕ (α × α) ⊕ (α × α) ⊕ (α × α) :=
    ⟨toSum, ofSum, hleft, hright⟩
  rw [Fintype.sum_equiv e f (fun s ↦ f (ofSum s)) (fun r ↦ congrArg f (hleft r).symm)]
  simp only [Fintype.sum_sum_type, ofSum]
  ring

private abbrev SDPRLTPrimalSpace (ι : Type*) :=
  WithLp 2 (WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ×
    WithLp 2 (Matrix.SymmFrobenius (Unit ⊕ ι) × EuclideanSpace ℝ (SDPRLTIneqIdx ι)))

private abbrev SDPRLTConstraintSpace (ι : Type*) :=
  WithLp 2 (ℝ × WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ (SDPRLTIneqIdx ι)))

private lemma primalSpace_ext {ι : Type*} {z₁ z₂ : SDPRLTPrimalSpace ι}
    (h1 : ∀ i : ι, z₁.fst.fst.ofLp i = z₂.fst.fst.ofLp i)
    (h2 : ∀ i : ι, z₁.fst.snd.ofLp i = z₂.fst.snd.ofLp i)
    (h3 : z₁.snd.fst = z₂.snd.fst)
    (h4 : ∀ row : SDPRLTIneqIdx ι, z₁.snd.snd.ofLp row = z₂.snd.snd.ofLp row) :
    z₁ = z₂ :=
  (WithLp.equiv 2 _).injective <| Prod.ext
    ((WithLp.equiv 2 _).injective (Prod.ext (PiLp.ext h1) (PiLp.ext h2)))
    ((WithLp.equiv 2 _).injective (Prod.ext h3 (PiLp.ext h4)))

private lemma constraintSpace_ext {ι : Type*} {w₁ w₂ : SDPRLTConstraintSpace ι}
    (h1 : w₁.fst = w₂.fst)
    (h2 : ∀ i : ι, w₁.snd.fst.ofLp i = w₂.snd.fst.ofLp i)
    (h3 : ∀ row : SDPRLTIneqIdx ι, w₁.snd.snd.ofLp row = w₂.snd.snd.ofLp row) :
    w₁ = w₂ :=
  (WithLp.equiv 2 _).injective <| Prod.ext h1 <|
    (WithLp.equiv 2 _).injective <| Prod.ext (PiLp.ext h2) (PiLp.ext h3)

private noncomputable def mkSDPRLTPrimal {ι : Type*}
    (xp xm : ι → ℝ) (M : Matrix.SymmFrobenius (Unit ⊕ ι))
    (s : SDPRLTIneqIdx ι → ℝ) : SDPRLTPrimalSpace ι :=
  WithLp.toLp 2 (WithLp.toLp 2 (WithLp.toLp 2 xp, WithLp.toLp 2 xm),
    WithLp.toLp 2 (M, WithLp.toLp 2 s))

@[simp] private lemma mkSDPRLTPrimal_fst_fst {ι : Type*}
    (xp xm : ι → ℝ) (M : Matrix.SymmFrobenius (Unit ⊕ ι))
    (s : SDPRLTIneqIdx ι → ℝ) :
    (mkSDPRLTPrimal xp xm M s).fst.fst.ofLp = xp := rfl

@[simp] private lemma mkSDPRLTPrimal_fst_snd {ι : Type*}
    (xp xm : ι → ℝ) (M : Matrix.SymmFrobenius (Unit ⊕ ι))
    (s : SDPRLTIneqIdx ι → ℝ) :
    (mkSDPRLTPrimal xp xm M s).fst.snd.ofLp = xm := rfl

@[simp] private lemma mkSDPRLTPrimal_snd_fst {ι : Type*}
    (xp xm : ι → ℝ) (M : Matrix.SymmFrobenius (Unit ⊕ ι))
    (s : SDPRLTIneqIdx ι → ℝ) :
    (mkSDPRLTPrimal xp xm M s).snd.fst = M := rfl

@[simp] private lemma mkSDPRLTPrimal_snd_snd {ι : Type*}
    (xp xm : ι → ℝ) (M : Matrix.SymmFrobenius (Unit ⊕ ι))
    (s : SDPRLTIneqIdx ι → ℝ) :
    (mkSDPRLTPrimal xp xm M s).snd.snd.ofLp = s := rfl

private noncomputable def sdpRltPrimalCone (ι : Type*) [Fintype ι] :
    ProperCone ℝ (SDPRLTPrimalSpace ι) :=
  ((ProperCone.nonnegOrthant ι).prodLp (ProperCone.nonnegOrthant ι)).prodLp
    ((ProperCone.psdCone (Unit ⊕ ι)).prodLp (ProperCone.nonnegOrthant (SDPRLTIneqIdx ι)))

private lemma isSelfDual_sdpRltPrimalCone (ι : Type*) [Fintype ι] :
    (sdpRltPrimalCone ι).IsSelfDual := by
  rw [sdpRltPrimalCone, ProperCone.isSelfDual_prodLp_iff, ProperCone.isSelfDual_prodLp_iff,
    ProperCone.isSelfDual_prodLp_iff]
  exact ⟨⟨ProperCone.isSelfDual_nonnegOrthant ι, ProperCone.isSelfDual_nonnegOrthant ι⟩,
    ⟨ProperCone.isSelfDual_psdCone (Unit ⊕ ι), ProperCone.isSelfDual_nonnegOrthant _⟩⟩

private noncomputable def sdpRltLinearMap (ι : Type*) :
    SDPRLTPrimalSpace ι →ₗ[ℝ] SDPRLTConstraintSpace ι where
  toFun z :=
    let xp : ι → ℝ := z.fst.fst.ofLp
    let xm : ι → ℝ := z.fst.snd.ofLp
    let x : ι → ℝ := xp - xm
    let M : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := z.snd.fst.toMatrix
    let X : Matrix ι ι ℝ := Matrix.of fun i j ↦ M (.inr i) (.inr j)
    let s : SDPRLTIneqIdx ι → ℝ := z.snd.snd.ofLp
    WithLp.toLp 2
      (M (.inl ()) (.inl ()),
       WithLp.toLp 2
         (WithLp.toLp 2 (fun i ↦ M (.inr i) (.inl ()) - x i),
          WithLp.toLp 2 (fun row ↦ sdpRltIneqEval x X row - s row)))
  map_add' z₁ z₂ := by
    refine constraintSpace_ext ?_ (fun i ↦ ?_) (fun row ↦ ?_)
    · simp [Matrix.add_apply]
    · simp [Matrix.add_apply, Pi.sub_apply]
      ring
    · rcases row with i | i | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ <;>
        simp [sdpRltIneqEval, Matrix.add_apply, Matrix.of_apply, Pi.sub_apply] <;> ring
  map_smul' r z := by
    refine constraintSpace_ext ?_ (fun i ↦ ?_) (fun row ↦ ?_)
    · simp [Matrix.smul_apply, smul_eq_mul]
    · simp [Matrix.smul_apply, smul_eq_mul, Pi.sub_apply]
      ring
    · rcases row with i | i | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ <;>
        simp [sdpRltIneqEval, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Pi.sub_apply] <;>
        ring

private noncomputable def sdpRltCLM (ι : Type*) [Fintype ι] :
    SDPRLTPrimalSpace ι →L[ℝ] SDPRLTConstraintSpace ι where
  toLinearMap := sdpRltLinearMap ι
  cont := LinearMap.continuous_of_finiteDimensional (sdpRltLinearMap ι)

private noncomputable def sdpRltRHS (ι : Type*) : SDPRLTConstraintSpace ι :=
  WithLp.toLp 2
    ((1 : ℝ),
     WithLp.toLp 2
       ((0 : EuclideanSpace ℝ ι),
        WithLp.toLp 2 (sdpRltIneqRHS (ι := ι))))

private noncomputable def sdpRltCostVec {ι : Type*} {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (c : ι → ℝ) :
    SDPRLTPrimalSpace ι :=
  let M_Q : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
    dualArrowMatrix 0 0 ((1 / 2 : ℝ) • Q)
  let hM_Q : M_Q.IsSymm := isSymm_dualArrowMatrix_iff.mpr (hQ.smul (1 / 2 : ℝ))
  WithLp.toLp 2
    (WithLp.toLp 2 (WithLp.toLp 2 c, WithLp.toLp 2 (-c)),
     WithLp.toLp 2 (Matrix.SymmFrobenius.ofIsSymm M_Q hM_Q, 0))

private lemma inner_sdpRltCostVec_eq {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    (c : ι → ℝ) (z : SDPRLTPrimalSpace ι) :
    inner ℝ (sdpRltCostVec hQ c) z =
      liftedQuadObj Q c (z.fst.fst.ofLp - z.fst.snd.ofLp)
        (Matrix.of fun i j ↦ z.snd.fst.toMatrix (.inr i) (.inr j)) := by
  classical
  let xp : ι → ℝ := z.fst.fst.ofLp
  let xm : ι → ℝ := z.fst.snd.ofLp
  let M : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := z.snd.fst.toMatrix
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [sdpRltCostVec, WithLp.ofLp_toLp, inner_zero_left, add_zero]
  change inner ℝ (WithLp.toLp 2 c : EuclideanSpace ℝ ι) z.fst.fst +
      inner ℝ (WithLp.toLp 2 (-c) : EuclideanSpace ℝ ι) z.fst.snd +
      inner ℝ
        (Matrix.SymmFrobenius.ofIsSymm (dualArrowMatrix 0 0 ((1 / 2 : ℝ) • Q))
          (isSymm_dualArrowMatrix_iff.mpr (hQ.smul (1 / 2 : ℝ))))
        z.snd.fst =
    liftedQuadObj Q c (xp - xm) (Matrix.of fun i j ↦ M (.inr i) (.inr j))
  have h1 : inner ℝ (WithLp.toLp 2 c : EuclideanSpace ℝ ι) z.fst.fst = c ⬝ᵥ xp := by
    simp [PiLp.inner_apply, dotProduct, mul_comm, xp]
  have h2 : inner ℝ (WithLp.toLp 2 (-c) : EuclideanSpace ℝ ι) z.fst.snd = -(c ⬝ᵥ xm) := by
    simp [PiLp.inner_apply, dotProduct, mul_comm, xm]
  have hMQ_sym : (dualArrowMatrix 0 0 ((1 / 2 : ℝ) • Q)).IsSymm :=
    isSymm_dualArrowMatrix_iff.mpr (hQ.smul (1 / 2 : ℝ))
  have h3 : inner ℝ
      (Matrix.SymmFrobenius.ofIsSymm (dualArrowMatrix 0 0 ((1 / 2 : ℝ) • Q)) hMQ_sym)
      z.snd.fst =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, Q i j * M (.inr i) (.inr j) := by
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
      ← hMQ_sym.eq, trace_transpose_mul_eq_sum]
    simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, dualArrowMatrix_inl_inl, dualArrowMatrix_inl_inr,
      dualArrowMatrix_inr_inl, dualArrowMatrix_inr_inr, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.smul_apply, smul_eq_mul, M, mul_assoc,
      ← Finset.mul_sum]
  rw [h1, h2, h3, liftedQuadObj_eq_sum]
  simp only [dotProduct, Matrix.of_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, xp, xm]
  ring

private lemma hasPrimalSlater_sdpRlt (ι : Type*) [Fintype ι] :
    (sdpRltPrimalCone ι).HasPrimalSlater (sdpRltCLM ι) (sdpRltRHS ι) := by
  classical
  let xp₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let xm₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)
  let x₀ : ι → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let X₀ : Matrix ι ι ℝ :=
    Matrix.of fun i j ↦ (1 / 4 : ℝ) + (if i = j then (1 / 8 : ℝ) else 0)
  let M₀_mat : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := unitArrowMatrix x₀ X₀
  have hM₀_symm : M₀_mat.IsSymm :=
    isSymm_unitArrowMatrix_iff.mpr (by ext i j; simp [X₀, eq_comm])
  let M₀ : Matrix.SymmFrobenius (Unit ⊕ ι) :=
    Matrix.SymmFrobenius.ofIsSymm M₀_mat hM₀_symm
  let s₀ : EuclideanSpace ℝ (SDPRLTIneqIdx ι) :=
    WithLp.toLp 2 fun row ↦ sdpRltIneqEval x₀ X₀ row - sdpRltIneqRHS row
  let z₀ : SDPRLTPrimalSpace ι := mkSDPRLTPrimal xp₀ xm₀ M₀ s₀
  refine ⟨z₀, ?_, ?_⟩
  · rw [sdpRltPrimalCone, ProperCone.mem_interior_prodLp_iff,
      ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_prodLp_iff,
      ProperCone.mem_interior_nonnegOrthant_iff, ProperCone.mem_interior_nonnegOrthant_iff,
      ProperCone.mem_interior_psdCone_iff, ProperCone.mem_interior_nonnegOrthant_iff]
    refine ⟨⟨fun _ ↦ by simp [z₀, xp₀], fun i ↦ by norm_num [z₀, xm₀]⟩, ⟨?_, fun row ↦ ?_⟩⟩
    · simp only [z₀, mkSDPRLTPrimal_snd_fst, M₀, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (Matrix.isHermitian_iff_isSymm.mpr hM₀_symm) fun w hw ↦ ?_
      let α : ℝ := w (.inl ())
      let v : ι → ℝ := fun i ↦ w (.inr i)
      have hquad : star w ⬝ᵥ (M₀_mat *ᵥ w) =
          (α + ∑ i : ι, (1 / 2 : ℝ) * v i) ^ 2 + (1 / 8 : ℝ) * ∑ i : ι, (v i) ^ 2 := by
        simp only [dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique,
          PUnit.default_eq_unit, Finset.sum_singleton, star_trivial]
        have hunit : w (Sum.inl default) = w (Sum.inl ()) := rfl
        rw [hunit]
        simp only [M₀_mat, unitArrowMatrix_inl_inl, unitArrowMatrix_inl_inr,
          unitArrowMatrix_inr_inl, unitArrowMatrix_inr_inr, one_mul, x₀, X₀, Matrix.of_apply,
          add_mul, mul_add, ite_mul, zero_mul, Finset.sum_add_distrib]
        simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        have hsq : (∑ i : ι, (1 / 2 : ℝ) * w (.inr i)) ^ 2 =
            ∑ i : ι, ∑ j : ι, (1 / 4 : ℝ) * w (.inr j) * w (.inr i) := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        have hlin : ∑ x : ι, w (.inr x) * ∑ i : ι, (1 / 4 : ℝ) * w (.inr i) =
            ∑ i : ι, ∑ j : ι, (1 / 4 : ℝ) * w (.inr j) * w (.inr i) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        have hα0 : ∑ x : ι, (1 / 2 : ℝ) * w (.inr x) = (1 / 2 : ℝ) * ∑ i : ι, w (.inr i) :=
          (Finset.mul_sum _ _ _).symm
        have hα2 : ∑ x : ι, w (.inr x) * ((1 / 2 : ℝ) * w (.inl ())) =
            (1 / 2 : ℝ) * w (.inl ()) * ∑ i : ι, w (.inr i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        have hdiag : ∑ x : ι, w (.inr x) * ((1 / 8 : ℝ) * w (.inr x)) =
            (1 / 8 : ℝ) * ∑ i : ι, (w (.inr i)) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        simp only [α, v]
        rw [add_sq, hsq, hlin, hα0, hα2, hdiag]
        ring
      rw [hquad]
      rcases eq_or_ne v 0 with hv | hv
      · have hα : α ≠ 0 := fun hα0 ↦ hw (funext fun k ↦ by
          rcases k with ⟨⟨⟩⟩ | i
          · exact hα0
          · exact congrFun hv i)
        simp only [hv, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
      · obtain ⟨i₀, hi₀⟩ : ∃ i : ι, v i ≠ 0 := by
          by_contra! h0; exact hv (funext h0)
        have hv_pos : 0 < (1 / 8 : ℝ) * ∑ i : ι, (v i) ^ 2 := by
          refine mul_pos (by norm_num) (Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
            ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩)
        linarith [sq_nonneg (α + ∑ i : ι, (1 / 2 : ℝ) * v i)]
    · rw [mkSDPRLTPrimal_snd_snd]
      rcases row with i | i | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩
      · simp [s₀, sdpRltIneqEval, sdpRltIneqRHS, x₀]; norm_num
      · simp [s₀, sdpRltIneqEval, sdpRltIneqRHS, x₀]
      · by_cases hij : i = j <;>
          simp [s₀, sdpRltIneqEval, sdpRltIneqRHS, x₀, X₀, hij] <;> norm_num
      · by_cases hij : i = j <;>
          simp [s₀, sdpRltIneqEval, sdpRltIneqRHS, x₀, X₀, hij] <;> norm_num
      · by_cases hij : i = j <;>
          simp [s₀, sdpRltIneqEval, sdpRltIneqRHS, X₀, hij]; norm_num
  · refine constraintSpace_ext ?_ (fun i ↦ ?_) (fun row ↦ ?_)
    · simp [sdpRltCLM, sdpRltLinearMap, sdpRltRHS, z₀, M₀, M₀_mat]
    · simp [sdpRltCLM, sdpRltLinearMap, sdpRltRHS, z₀, M₀, M₀_mat, x₀, xp₀, xm₀]
      norm_num
    · have hx0 : xp₀.ofLp - xm₀.ofLp = x₀ := by
        ext i; simp [xp₀, xm₀, x₀]; norm_num
      have hX0 : (Matrix.of fun i j : ι ↦ X₀ i j) = X₀ := rfl
      simp [sdpRltCLM, sdpRltLinearMap, sdpRltRHS, z₀, M₀, M₀_mat, s₀, hx0, hX0]

end SDPRLTConicHelpers

section SDPRLTDuality

variable {ι : Type*} [Fintype ι]

/-- **Slater dual attainment for `(RS-D)`**: for symmetric `Q` and `c : ι → ℝ`, there exists an
SDP-RLT dual feasible tuple attaining `sdpRltVal Q c`. -/
theorem exists_sdpRltDualFeasible_eq_sdpRltVal {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (c : ι → ℝ) :
    ∃ (u v : ι → ℝ) (W Y Z : Matrix ι ι ℝ) (β : ℝ) (h : ι → ℝ) (H : Matrix ι ι ℝ),
      IsSDPRLTDualFeasible Q c u v W Y Z β h H ∧ sdpRltDualObj u W β = sdpRltVal Q c := by
  classical
  let K := sdpRltPrimalCone ι
  let A := sdpRltCLM ι
  let b := sdpRltRHS ι
  let cost := sdpRltCostVec hQ c
  have hP : K.HasPrimalSlater A b := hasPrimalSlater_sdpRlt ι
  have hmem_feas : ∀ z : SDPRLTPrimalSpace ι, z ∈ K.primalFeasible A b →
      (z.fst.fst.ofLp - z.fst.snd.ofLp,
       Matrix.of fun i j ↦ z.snd.fst.toMatrix (.inr i) (.inr j)) ∈ sdpRltFeasibleSet ι := by
    intro z ⟨⟨⟨_hxp, _hxm⟩, ⟨hMpsd, hs⟩⟩, hAz⟩
    let x : ι → ℝ := z.fst.fst.ofLp - z.fst.snd.ofLp
    let M : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ := z.snd.fst.toMatrix
    let X : Matrix ι ι ℝ := Matrix.of fun i j ↦ M (.inr i) (.inr j)
    have h00 : M (.inl ()) (.inl ()) = 1 :=
      congrArg (fun w : SDPRLTConstraintSpace ι ↦ w.fst) hAz
    have hcol : ∀ i : ι, M (.inr i) (.inl ()) = x i := fun i ↦ by
      have hi := congrArg (fun w : SDPRLTConstraintSpace ι ↦ w.snd.fst.ofLp i) hAz
      simp only [A, sdpRltCLM, ContinuousLinearMap.coe_mk', sdpRltLinearMap, LinearMap.coe_mk,
        AddHom.coe_mk] at hi
      have hi' : M (.inr i) (.inl ()) - x i = 0 := hi
      linarith
    have hineq : ∀ row : SDPRLTIneqIdx ι, sdpRltIneqRHS row ≤ sdpRltIneqEval x X row := by
      intro row
      have hr := congrArg (fun w : SDPRLTConstraintSpace ι ↦ w.snd.snd.ofLp row) hAz
      simp only [A, sdpRltCLM, ContinuousLinearMap.coe_mk', sdpRltLinearMap, LinearMap.coe_mk,
        AddHom.coe_mk] at hr
      have hr' : sdpRltIneqEval x X row - z.snd.snd.ofLp row = sdpRltIneqRHS row := hr
      have hsr : 0 ≤ z.snd.snd.ofLp row := hs row
      linarith
    have hXsym : X.IsSymm := by
      ext i j
      exact z.snd.fst.toMatrix_apply_comm (.inr j) (.inr i)
    have hrlt : (x, X) ∈ rltFeasibleSet ι := by
      rw [mem_rltFeasibleSet_iff_matrix_ineq]
      refine ⟨fun i ↦ ⟨?_, ?_⟩, hXsym, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
      · simpa [sdpRltIneqEval, sdpRltIneqRHS] using hineq (.lower i)
      · have hi := hineq (.upper i); simp [sdpRltIneqEval, sdpRltIneqRHS] at hi; linarith
      · have hij := hineq (.mccLower (i, j)); simp [sdpRltIneqEval, sdpRltIneqRHS] at hij; linarith
      · have hij := hineq (.mccUpper (i, j)); simp [sdpRltIneqEval, sdpRltIneqRHS] at hij; linarith
      · simpa [sdpRltIneqEval, sdpRltIneqRHS] using hineq (.nonnegX (i, j))
    have hM_eq : M = unitArrowMatrix x X := by
      ext (⟨⟨⟩⟩ | i) (⟨⟨⟩⟩ | j)
      · simpa using h00
      · rw [unitArrowMatrix_inl_inr, ← hcol j]
        exact z.snd.fst.toMatrix_apply_comm (.inl ()) (.inr j)
      · rw [unitArrowMatrix_inr_inl, ← hcol i]
      · rfl
    refine ⟨hrlt, posSemidef_unitArrowMatrix_iff.mp ?_⟩
    rw [← hM_eq]
    exact ProperCone.mem_psdCone_iff.mp hMpsd
  have hprimal_eq : K.primalOptVal A b cost = (sdpRltVal Q c : EReal) := by
    refine le_antisymm ?_ ?_
    · obtain ⟨⟨x, X⟩, hp, hmin⟩ := exists_isMinOn_sdpRltFeasibleSet Q c
      rw [← (isMinOn_sdpRltFeasibleSet_iff_eq_sdpRltVal hp).mp hmin]
      let xp : ι → ℝ := fun i ↦ max (x i) 0
      let xm : ι → ℝ := fun i ↦ max (-x i) 0
      let M : Matrix.SymmFrobenius (Unit ⊕ ι) :=
        Matrix.SymmFrobenius.ofIsSymm (unitArrowMatrix x X)
          (isSymm_unitArrowMatrix_iff.mpr (mem_rltFeasibleSet_iff_matrix_ineq.mp hp.1).2.1)
      let s : SDPRLTIneqIdx ι → ℝ := fun row ↦ sdpRltIneqEval x X row - sdpRltIneqRHS row
      let z : SDPRLTPrimalSpace ι := mkSDPRLTPrimal xp xm M s
      have hx_eq : xp - xm = x := by
        ext i
        simp only [Pi.sub_apply, xp, xm]
        by_cases hxi : 0 ≤ x i <;> simp [hxi]
      have hz_feas : z ∈ K.primalFeasible A b := by
        obtain ⟨hbox, _, h1, h2, h3⟩ := mem_rltFeasibleSet_iff_matrix_ineq.mp hp.1
        refine ⟨⟨⟨fun i ↦ le_max_right _ _, fun i ↦ le_max_right _ _⟩,
          ⟨ProperCone.mem_psdCone_iff.mpr (posSemidef_unitArrowMatrix_iff.mpr hp.2),
           fun row ↦ ?_⟩⟩, ?_⟩
        · rcases row with i | i | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ <;>
            simp only [z, mkSDPRLTPrimal_snd_snd, s, sdpRltIneqEval, sdpRltIneqRHS]
          · linarith [(hbox i).2]
          · linarith [(hbox i).1]
          · linarith [h1 i j]
          · linarith [h2 i j]
          · linarith [h3 i j]
        · have hX_eta : (Matrix.of fun i j ↦ X i j) = X := rfl
          refine constraintSpace_ext ?_ (fun i ↦ ?_) (fun row ↦ ?_)
          · simp [A, sdpRltCLM, sdpRltLinearMap, b, sdpRltRHS, z, mkSDPRLTPrimal, M]
          · simp [A, sdpRltCLM, sdpRltLinearMap, b, sdpRltRHS, z, mkSDPRLTPrimal, M]
            simp [← hx_eq]
          · simp [A, sdpRltCLM, sdpRltLinearMap, b, sdpRltRHS, z, mkSDPRLTPrimal, M, hx_eq,
              hX_eta, s]
      have hle := ProperCone.primalOptVal_le_of_mem (c := cost) hz_feas
      have hcost_z : inner ℝ cost z = liftedQuadObj Q c x X := by
        rw [inner_sdpRltCostVec_eq]
        have hx_z : z.fst.fst.ofLp - z.fst.snd.ofLp = x := hx_eq
        have hX_eq : (Matrix.of fun i j ↦ z.snd.fst.toMatrix (.inr i) (.inr j)) = X := by
          ext i j; simp [z, M]
        rw [hx_z, hX_eq]
      simpa [hcost_z] using hle
    · rw [ProperCone.le_primalOptVal_iff]
      intro z hz
      rw [inner_sdpRltCostVec_eq]
      exact EReal.coe_le_coe_iff.mpr (sdpRltVal_le_of_mem (hmem_feas z hz))
  have hbot : ⊥ < K.primalOptVal A b cost := hprimal_eq ▸ EReal.bot_lt_coe (sdpRltVal Q c)
  obtain ⟨ystar, hystar_opt, hystar_eq⟩ :=
    hP.exists_isDualOptimal_of_bot_lt_primalOptVal hbot
  have hystar_feas : cost - A.adjoint ystar ∈ K := by
    have hmem := hystar_opt.1
    rw [ProperCone.mem_dualFeasible_iff, (isSelfDual_sdpRltPrimalCone ι).innerDual_eq] at hmem
    exact hmem
  have hystar_nonneg : ∀ z ∈ K, 0 ≤ inner ℝ z (cost - A.adjoint ystar) := fun z hz ↦ by
    rw [real_inner_comm]
    exact (isSelfDual_sdpRltPrimalCone ι).mem_iff_forall_inner_nonneg.mp hystar_feas z hz
  let β₀ : ℝ := ystar.fst
  let h₀ : ι → ℝ := ystar.snd.fst.ofLp
  let y_ineq : SDPRLTIneqIdx ι → ℝ := ystar.snd.snd.ofLp
  let u : ι → ℝ := fun i ↦ y_ineq (.upper i)
  let v : ι → ℝ := fun i ↦ y_ineq (.lower i)
  let W : Matrix ι ι ℝ := Matrix.of fun i j ↦ y_ineq (.mccLower (i, j)) + y_ineq (.mccLower (j, i))
  let Y : Matrix ι ι ℝ := Matrix.of fun i j ↦ y_ineq (.mccUpper (i, j))
  let Z : Matrix ι ι ℝ := Matrix.of fun i j ↦ y_ineq (.nonnegX (i, j)) + y_ineq (.nonnegX (j, i))
  let β : ℝ := -2 * β₀
  let h : ι → ℝ := -h₀
  let H : Matrix ι ι ℝ := Q - W + Y + Yᵀ - Z
  have hAz_inner : ∀ z : SDPRLTPrimalSpace ι, inner ℝ (A z) ystar =
      β₀ * z.snd.fst.toMatrix (.inl ()) (.inl ()) +
      (∑ i : ι, h₀ i * (z.snd.fst.toMatrix (.inr i) (.inl ()) -
        (z.fst.fst.ofLp i - z.fst.snd.ofLp i))) +
      (∑ row : SDPRLTIneqIdx ι, y_ineq row *
        (sdpRltIneqEval (z.fst.fst.ofLp - z.fst.snd.ofLp)
          (Matrix.of fun i j ↦ z.snd.fst.toMatrix (.inr i) (.inr j)) row -
          z.snd.snd.ofLp row)) := by
    intro z
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [A, sdpRltCLM, ContinuousLinearMap.coe_mk', sdpRltLinearMap, LinearMap.coe_mk,
      AddHom.coe_mk, PiLp.inner_apply, WithLp.ofLp_toLp, Pi.sub_apply, RCLike.inner_apply,
      RCLike.conj_to_real]
    exact (add_assoc _ _ _).symm
  have hslack_inner : ∀ z : SDPRLTPrimalSpace ι,
      inner ℝ z (cost - A.adjoint ystar) = inner ℝ cost z - inner ℝ (A z) ystar := by
    intro z
    rw [inner_sub_right, A.adjoint_inner_right, real_inner_comm z cost]
  have h0M : (0 : Matrix.SymmFrobenius (Unit ⊕ ι)).toMatrix = 0 := by ext a b; simp
  have hy_nn : ∀ row : SDPRLTIneqIdx ι, 0 ≤ y_ineq row := by
    intro row
    let z_s : SDPRLTPrimalSpace ι := mkSDPRLTPrimal 0 0 0 (Pi.single row 1)
    have hz_mem : z_s ∈ K := by
      refine ⟨⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩,
        ⟨(ProperCone.psdCone (Unit ⊕ ι)).zero_mem, fun r ↦ ?_⟩⟩
      by_cases hr : r = row <;> simp [z_s, mkSDPRLTPrimal, hr]
    have hnn := hystar_nonneg z_s hz_mem
    have heq : inner ℝ z_s (cost - A.adjoint ystar) = y_ineq row := by
      rw [hslack_inner, inner_sdpRltCostVec_eq, hAz_inner]
      simp only [z_s, mkSDPRLTPrimal_fst_fst, mkSDPRLTPrimal_fst_snd, mkSDPRLTPrimal_snd_fst,
        mkSDPRLTPrimal_snd_snd, h0M, Matrix.zero_apply, sub_self,
        liftedQuadObj_eq_sum, dotProduct, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_add]
      have hineq0 : ∀ r : SDPRLTIneqIdx ι,
          sdpRltIneqEval (0 : ι → ℝ) (Matrix.of fun _ _ : ι ↦ (0 : ℝ)) r = 0 := by
        rintro (_ | _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩) <;> simp [sdpRltIneqEval]
      have hof0 : ∀ a b : ι, (Matrix.of fun _ _ : ι ↦ (0 : ℝ)) a b = 0 := fun _ _ ↦ rfl
      have hrow : ∑ x : SDPRLTIneqIdx ι, y_ineq x * (0 - (Pi.single row (1 : ℝ) :
          SDPRLTIneqIdx ι → ℝ) x) = -y_ineq row := by
        simp [Pi.single_apply]
      simp only [hineq0, hof0, mul_zero, Finset.sum_const_zero, zero_add]
      rw [hrow]
      ring
    rwa [← heq]
  have hc_eq : -u + v - W *ᵥ (fun _ ↦ 1) + Yᵀ *ᵥ (fun _ ↦ 1) + h = c := by
    ext k
    let z_p : SDPRLTPrimalSpace ι := mkSDPRLTPrimal (Pi.single k 1) 0 0 0
    let z_m : SDPRLTPrimalSpace ι := mkSDPRLTPrimal 0 (Pi.single k 1) 0 0
    have hzp_mem : z_p ∈ K :=
      ⟨⟨fun i ↦ by by_cases hi : i = k <;> simp [z_p, mkSDPRLTPrimal, hi], fun _ ↦ le_rfl⟩,
        ⟨(ProperCone.psdCone (Unit ⊕ ι)).zero_mem, fun _ ↦ le_rfl⟩⟩
    have hzm_mem : z_m ∈ K :=
      ⟨⟨fun _ ↦ le_rfl, fun i ↦ by by_cases hi : i = k <;> simp [z_m, mkSDPRLTPrimal, hi]⟩,
        ⟨(ProperCone.psdCone (Unit ⊕ ι)).zero_mem, fun _ ↦ le_rfl⟩⟩
    have hp_nn := hystar_nonneg z_p hzp_mem
    have hm_nn := hystar_nonneg z_m hzm_mem
    have heval_dir : ∀ (s : ℝ) (xp xm : ι → ℝ),
        (∀ i, xp i - xm i = s * (Pi.single k (1 : ℝ) : ι → ℝ) i) →
        inner ℝ (mkSDPRLTPrimal xp xm 0 0) (cost - A.adjoint ystar) =
        s * (c k + h₀ k + u k - v k +
          (∑ j : ι, (y_ineq (.mccLower (k, j)) + y_ineq (.mccLower (j, k)))) -
          (∑ i : ι, y_ineq (.mccUpper (i, k)))) := by
      intro s xp xm hdiff
      have hdiff' : xp - xm = fun i ↦ s * (Pi.single k (1 : ℝ) : ι → ℝ) i := funext hdiff
      rw [hslack_inner, inner_sdpRltCostVec_eq, hAz_inner]
      simp only [mkSDPRLTPrimal_fst_fst, mkSDPRLTPrimal_fst_snd, mkSDPRLTPrimal_snd_fst,
        mkSDPRLTPrimal_snd_snd, h0M, hdiff', liftedQuadObj_eq_sum, dotProduct,
        Matrix.zero_apply, mul_zero, zero_add]
      rw [sum_sdpRltIneqIdx]
      simp only [sdpRltIneqEval]
      have hof0 : ∀ a b : ι, (Matrix.of fun _ _ : ι ↦ (0 : ℝ)) a b = 0 := fun _ _ ↦ rfl
      simp only [hof0, Pi.zero_apply, mul_zero, sub_zero, zero_sub,
        mul_neg, mul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
        Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
      have hsingle : ∀ (f : ι → ℝ) (a : ι),
          (∑ x : ι, f x * (s * (Pi.single a (1 : ℝ) : ι → ℝ) x)) = s * f a := by
        intro f a
        simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        ring
      have hh0 : ∑ x : ι, h₀ x * xp x - ∑ x : ι, h₀ x * xm x = s * h₀ k := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [← mul_sub, hdiff]
        exact hsingle h₀ k
      have hml1 : ∑ i : ι, ∑ j : ι,
          y_ineq (.mccLower (i, j)) * (s * (Pi.single k (1 : ℝ) : ι → ℝ) i) =
          s * ∑ j : ι, y_ineq (.mccLower (k, j)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ hsingle (fun i ↦ y_ineq (.mccLower (i, j))) k
      have hml2 : ∑ i : ι, ∑ j : ι,
          y_ineq (.mccLower (i, j)) * (s * (Pi.single k (1 : ℝ) : ι → ℝ) j) =
          s * ∑ j : ι, y_ineq (.mccLower (j, k)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hsingle (fun j ↦ y_ineq (.mccLower (i, j))) k
      have hmu : ∑ i : ι, ∑ j : ι,
          y_ineq (.mccUpper (i, j)) * (s * (Pi.single k (1 : ℝ) : ι → ℝ) j) =
          s * ∑ i : ι, y_ineq (.mccUpper (i, k)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hsingle (fun j ↦ y_ineq (.mccUpper (i, j))) k
      rw [hsingle c k, hh0, hsingle u k, hsingle v k, hml1, hml2, hmu,
        Finset.sum_add_distrib]
      ring
    have heval : inner ℝ z_p (cost - A.adjoint ystar) =
        c k + h₀ k + u k - v k +
          (∑ j : ι, (y_ineq (.mccLower (k, j)) + y_ineq (.mccLower (j, k)))) -
          (∑ i : ι, y_ineq (.mccUpper (i, k))) := by
      have h1 := heval_dir 1 (Pi.single k 1) 0 fun i ↦ by simp
      simpa [z_p] using h1
    have heval_m : inner ℝ z_m (cost - A.adjoint ystar) =
        -(c k + h₀ k + u k - v k +
          (∑ j : ι, (y_ineq (.mccLower (k, j)) + y_ineq (.mccLower (j, k)))) -
          (∑ i : ι, y_ineq (.mccUpper (i, k)))) := by
      have h1 := heval_dir (-1) 0 (Pi.single k 1) fun i ↦ by simp
      simpa [z_m] using h1
    have hzero : c k + h₀ k + u k - v k +
        (∑ j : ι, (y_ineq (.mccLower (k, j)) + y_ineq (.mccLower (j, k)))) -
        (∑ i : ι, y_ineq (.mccUpper (i, k))) = 0 := by
      linarith [hp_nn, hm_nn]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, mulVec, dotProduct, W, Y,
      Matrix.transpose_apply, Matrix.of_apply, mul_one, h]
    linarith [hzero]
  have hQ_eq : W - Y - Yᵀ + Z + H = Q := by
    ext i j; simp [H]
  have hWsym : W.IsSymm := by ext i j; simp [W, add_comm]
  have hZsym : Z.IsSymm := by ext i j; simp [Z, add_comm]
  have hHsym : H.IsSymm := by
    ext i j
    simp only [H, Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply]
    rw [hQ.apply i j, hWsym.apply i j, hZsym.apply i j]
    ring
  have hD_psd : (dualArrowMatrix β h H).PosSemidef := by
    let Dsym : Matrix.SymmFrobenius (Unit ⊕ ι) :=
      Matrix.SymmFrobenius.ofIsSymm (dualArrowMatrix β h H) (isSymm_dualArrowMatrix_iff.mpr hHsym)
    suffices hmem : Dsym ∈ ProperCone.psdCone (Unit ⊕ ι) by
      simpa [Dsym] using ProperCone.mem_psdCone_iff.mp hmem
    rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]
    intro M hM
    let z_M : SDPRLTPrimalSpace ι := mkSDPRLTPrimal 0 0 M 0
    have hzM_mem : z_M ∈ K :=
      ⟨⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩, ⟨hM, fun _ ↦ le_rfl⟩⟩
    have hnn := hystar_nonneg z_M hzM_mem
    have hinner_eq : inner ℝ z_M (cost - A.adjoint ystar) = (1 / 2 : ℝ) * inner ℝ M Dsym := by
      rw [hslack_inner, inner_sdpRltCostVec_eq, hAz_inner, Matrix.SymmFrobenius.inner_eq_trace_mul,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      simp only [z_M, mkSDPRLTPrimal_fst_fst, mkSDPRLTPrimal_fst_snd, mkSDPRLTPrimal_snd_fst,
        mkSDPRLTPrimal_snd_snd, sub_self, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        liftedQuadObj_eq_sum, dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        add_zero, Matrix.of_apply]
      rw [sum_sdpRltIneqIdx]
      simp only [sdpRltIneqEval, Pi.zero_apply, sub_zero, zero_sub, mul_zero,
        Finset.sum_const_zero, Fintype.sum_prod_type, mul_neg, Finset.sum_neg_distrib,
        add_zero]
      have hcomm_M : ∀ a b : Unit ⊕ ι, M.toMatrix a b = M.toMatrix b a :=
        M.toMatrix_apply_comm
      simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
        Finset.sum_singleton, dualArrowMatrix_inl_inl, dualArrowMatrix_inl_inr,
        dualArrowMatrix_inr_inl, dualArrowMatrix_inr_inr, β, h, H, W, Y, Z,
        Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
        Pi.neg_apply]
      have h01 : ∑ i : ι, M.toMatrix (.inl ()) (.inr i) * -h₀ i =
          -∑ i : ι, h₀ i * M.toMatrix (.inr i) (.inl ()) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [hcomm_M (.inl ()) (.inr i)]; ring
      have h10 : ∑ i : ι, M.toMatrix (.inr i) (.inl ()) * -h₀ i =
          -∑ i : ι, h₀ i * M.toMatrix (.inr i) (.inl ()) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hcomm_prod : ∀ g : ι → ι → ℝ,
          ∑ i : ι, ∑ j : ι, M.toMatrix (.inr i) (.inr j) * g i j =
          ∑ i : ι, ∑ j : ι, g i j * M.toMatrix (.inr i) (.inr j) := fun g ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      have hswap_prod : ∀ g : ι → ι → ℝ,
          ∑ i : ι, ∑ j : ι, M.toMatrix (.inr i) (.inr j) * g j i =
          ∑ i : ι, ∑ j : ι, g i j * M.toMatrix (.inr i) (.inr j) := by
        intro g
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hcomm_M (.inr j) (.inr i), mul_comm]
      have hQ_swap : ∑ i : ι, ∑ j : ι, M.toMatrix (.inr i) (.inr j) * Q j i =
          ∑ i : ι, ∑ j : ι, Q i j * M.toMatrix (.inr i) (.inr j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hcomm_M (.inr j) (.inr i), hQ.apply j i, mul_comm]
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [h01, h10, hQ_swap,
        hswap_prod (fun a b ↦ y_ineq (.mccLower (a, b))),
        hcomm_prod (fun a b ↦ y_ineq (.mccLower (a, b))),
        hswap_prod (fun a b ↦ y_ineq (.mccUpper (a, b))),
        hcomm_prod (fun a b ↦ y_ineq (.mccUpper (a, b))),
        hswap_prod (fun a b ↦ y_ineq (.nonnegX (a, b))),
        hcomm_prod (fun a b ↦ y_ineq (.nonnegX (a, b)))]
      ring
    rw [hinner_eq] at hnn
    rw [real_inner_comm]
    linarith
  have hd_feas : IsSDPRLTDualFeasible Q c u v W Y Z β h H :=
    ⟨hWsym, hZsym, hHsym, hc_eq, hQ_eq, fun i ↦ hy_nn (.upper i), fun i ↦ hy_nn (.lower i),
      fun i j ↦ add_nonneg (hy_nn (.mccLower (i, j))) (hy_nn (.mccLower (j, i))),
      fun i j ↦ hy_nn (.mccUpper (i, j)),
      fun i j ↦ add_nonneg (hy_nn (.nonnegX (i, j))) (hy_nn (.nonnegX (j, i))), hD_psd⟩
  have hobj_eq : sdpRltDualObj u W β = inner ℝ b ystar := by
    rw [sdpRltDualObj_eq_sum, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [b, sdpRltRHS, PiLp.inner_apply, WithLp.ofLp_toLp, PiLp.zero_apply,
      RCLike.inner_apply, RCLike.conj_to_real]
    change -(∑ i : ι, u i) - (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, W i j - (1 / 2 : ℝ) * β =
      ystar.fst * 1 + ((∑ x : ι, ystar.snd.fst.ofLp x * 0) +
        ∑ x : SDPRLTIneqIdx ι, ystar.snd.snd.ofLp x * sdpRltIneqRHS x)
    rw [sum_sdpRltIneqIdx]
    simp only [sdpRltIneqRHS, mul_neg, mul_one, mul_zero, Finset.sum_neg_distrib,
      Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]
    have hWsum : ∑ i : ι, ∑ j : ι, W i j =
        2 * ∑ i : ι, ∑ j : ι, y_ineq (.mccLower (i, j)) := by
      simp only [W, Matrix.of_apply, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j ↦ y_ineq (.mccLower (j, i)))]
      ring
    rw [hWsum]
    simp only [u, y_ineq, β, β₀]
    ring
  have hval_eq : sdpRltDualObj u W β = sdpRltVal Q c := by
    rw [hobj_eq]
    exact EReal.coe_eq_coe_iff.mp (hystar_eq.trans hprimal_eq)
  exact ⟨u, v, W, Y, Z, β, h, H, hd_feas, hval_eq⟩

/-- **Semidefinite KKT optimality characterization for `(RS)` and `(RS-D)`**: for symmetric `Q`,
`(x, X) ∈ sdpRltFeasibleSet ι` is an optimal solution of `(RS)` iff there exist multipliers
`(u, v, W, Y, Z, β, h, H)` satisfying `PaperLib.Optimization.IsSDPRLTKKT`. -/
theorem isMinOn_sdpRltFeasibleSet_iff_kkt {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (c : ι → ℝ)
    {x : ι → ℝ} {X : Matrix ι ι ℝ} (hp : (x, X) ∈ sdpRltFeasibleSet ι) :
    IsMinOn (fun q : (ι → ℝ) × Matrix ι ι ℝ ↦ liftedQuadObj Q c q.1 q.2)
        (sdpRltFeasibleSet ι) (x, X) ↔
      ∃ (u v : ι → ℝ) (W Y Z : Matrix ι ι ℝ) (β : ℝ) (h : ι → ℝ) (H : Matrix ι ι ℝ),
        IsSDPRLTKKT Q c x X u v W Y Z β h H := by
  have hXsymm : X.IsSymm := (mem_rltFeasibleSet_iff_matrix_ineq.mp hp.1).2.1
  refine ⟨fun hmin ↦ ?_, fun ⟨u, v, W, Y, Z, β, h, H, hkkt⟩ q hy ↦ ?_⟩
  · obtain ⟨u, v, W, Y, Z, β, h, H, hd, hdval⟩ := exists_sdpRltDualFeasible_eq_sdpRltVal hQ c
    obtain ⟨hWsymm, _, hHsymm, hc, hQeq, hu, hv, hW, hY, hZ, hpsd⟩ := id hd
    have hpval : liftedQuadObj Q c x X = sdpRltVal Q c :=
      (isMinOn_sdpRltFeasibleSet_iff_eq_sdpRltVal hp).mp hmin
    have hgap := sdpRlt_duality_gap_eq x hXsymm β hWsymm hc hQeq
    rw [hpval, hdval, sub_self] at hgap
    obtain ⟨hxbox, _, h1, h2, h3⟩ := mem_rltFeasibleSet_iff_matrix_ineq.mp hp.1
    have ht1 : 0 ≤ u ⬝ᵥ (fun i ↦ 1 - x i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu i) (sub_nonneg.mpr (hxbox i).2)
    have ht2 : 0 ≤ v ⬝ᵥ x :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv i) (hxbox i).1
    have ht3 : 0 ≤ (Wᵀ * (X - Matrix.vecMulVec x (fun _ ↦ 1) -
        Matrix.vecMulVec (fun _ ↦ 1) x + Matrix.of (fun _ _ : ι ↦ (1 : ℝ)))).trace := by
      rw [trace_transpose_mul_eq_sum]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hW i j) (by simpa [Matrix.vecMulVec_apply] using h1 i j)
    have ht4 : 0 ≤ (Yᵀ * (Matrix.vecMulVec (fun _ ↦ 1) x - X)).trace := by
      rw [trace_transpose_mul_eq_sum]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hY i j) (by simpa [Matrix.vecMulVec_apply] using h2 i j)
    have ht5 : 0 ≤ (Zᵀ * X).trace := by
      rw [trace_transpose_mul_eq_sum]
      exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hZ i j) (h3 i j)
    have hPsym : (unitArrowMatrix x X).IsSymm := isSymm_unitArrowMatrix_iff.mpr hXsymm
    have hDsym : (dualArrowMatrix β h H).IsSymm := isSymm_dualArrowMatrix_iff.mpr hHsymm
    let Ps : Matrix.SymmFrobenius (Unit ⊕ ι) :=
      Matrix.SymmFrobenius.ofIsSymm (unitArrowMatrix x X) hPsym
    let Ds : Matrix.SymmFrobenius (Unit ⊕ ι) :=
      Matrix.SymmFrobenius.ofIsSymm (dualArrowMatrix β h H) hDsym
    have ht6 : 0 ≤ ((unitArrowMatrix x X)ᵀ * dualArrowMatrix β h H).trace := by
      have hinner_nn : 0 ≤ inner ℝ Ps Ds :=
        ProperCone.inner_nonneg_of_mem_psdCone
          (ProperCone.mem_psdCone_iff.mpr (posSemidef_unitArrowMatrix_iff.mpr hp.2))
          (ProperCone.mem_psdCone_iff.mpr hpsd)
      rw [Matrix.SymmFrobenius.inner_eq_trace_mul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm, ← hPsym.eq] at hinner_nn
      exact hinner_nn
    refine ⟨u, v, W, Y, Z, β, h, H, hp, hd,
      by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · change liftedQuadObj Q c x X ≤ liftedQuadObj Q c q.1 q.2
    obtain ⟨_, hd, hc1, hc2, hc3, hc4, hc5, hc6⟩ := hkkt
    have hgap_x := sdpRlt_duality_gap_eq x hXsymm β hd.1 hd.2.2.2.1 hd.2.2.2.2.1
    rw [hc1, hc2, hc3, hc4, hc5, hc6] at hgap_x
    have hgap0 : liftedQuadObj Q c x X = sdpRltDualObj u W β := by linarith
    exact hgap0.trans_le (sdpRlt_weak_duality hy hd)

/-- **Strong conic duality and simultaneous primal–dual attainment for `(RS)` and `(RS-D)`**:
for symmetric `Q` and `c : ι → ℝ`, primal and dual optimal solutions are attained and
`sdpRltDualVal Q c = sdpRltVal Q c`. -/
theorem sdpRlt_strong_duality_and_attainment {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (c : ι → ℝ) :
    ∃ (x : ι → ℝ) (X : Matrix ι ι ℝ) (u v : ι → ℝ) (W Y Z : Matrix ι ι ℝ)
      (β : ℝ) (h : ι → ℝ) (H : Matrix ι ι ℝ),
      IsSDPRLTKKT Q c x X u v W Y Z β h H ∧
        liftedQuadObj Q c x X = sdpRltVal Q c ∧
        sdpRltDualObj u W β = sdpRltVal Q c := by
  obtain ⟨⟨x, X⟩, hp, hmin⟩ := exists_isMinOn_sdpRltFeasibleSet Q c
  obtain ⟨u, v, W, Y, Z, β, h, H, hkkt⟩ := (isMinOn_sdpRltFeasibleSet_iff_kkt hQ c hp).mp hmin
  have hval : liftedQuadObj Q c x X = sdpRltVal Q c :=
    (isMinOn_sdpRltFeasibleSet_iff_eq_sdpRltVal hp).mp hmin
  have hXsymm : X.IsSymm := (mem_rltFeasibleSet_iff_matrix_ineq.mp hp.1).2.1
  obtain ⟨_, hd, hc1, hc2, hc3, hc4, hc5, hc6⟩ := id hkkt
  have hgap := sdpRlt_duality_gap_eq x hXsymm β hd.1 hd.2.2.2.1 hd.2.2.2.2.1
  rw [hc1, hc2, hc3, hc4, hc5, hc6] at hgap
  exact ⟨x, X, u, v, W, Y, Z, β, h, H, hkkt, hval, by linarith⟩

/-- Strong conic duality equality `sdpRltDualVal Q c = sdpRltVal Q c` for symmetric `Q`. -/
theorem sdpRltDualVal_eq_sdpRltVal {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (c : ι → ℝ) :
    sdpRltDualVal Q c = sdpRltVal Q c := by
  obtain ⟨x, X, u, v, W, Y, Z, β, h, H, hkkt, _, hd⟩ := sdpRlt_strong_duality_and_attainment hQ c
  refine le_antisymm ?_ (hd ▸ le_csSup ?_ ⟨u, v, W, Y, Z, β, h, H, hkkt.2.1, rfl⟩)
  · refine csSup_le ⟨sdpRltDualObj u W β, ⟨u, v, W, Y, Z, β, h, H, hkkt.2.1, rfl⟩⟩ ?_
    rintro _ ⟨u', v', W', Y', Z', β', h', H', hd', rfl⟩
    exact (sdpRlt_weak_duality hkkt.1 hd').trans_eq
      ((isMinOn_sdpRltFeasibleSet_iff_eq_sdpRltVal hkkt.1).mp
        ((isMinOn_sdpRltFeasibleSet_iff_kkt hQ c hkkt.1).mpr
          ⟨u, v, W, Y, Z, β, h, H, hkkt⟩))
  · exact ⟨liftedQuadObj Q c x X,
      by rintro _ ⟨u', v', W', Y', Z', β', h', H', hd', rfl⟩
         exact sdpRlt_weak_duality hkkt.1 hd'⟩

end SDPRLTDuality

/-! ### Non-Vacuity and Sharpness Witness on `Fin 2` -/

section DualityWitness

/-- Concrete strictly convex `Fin 2` KKT witness exhibiting primal–dual optimality for both `(R)`
(`rltVal Q c = -1`) and `(RS)` (`sdpRltVal Q c = -1/2 = boxQuadVal Q c`). -/
private theorem exists_rlt_and_sdpRlt_kkt_witness_fin2 :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2 → ℝ)
      (xR : Fin 2 → ℝ) (XR : Matrix (Fin 2) (Fin 2) ℝ)
      (uR vR : Fin 2 → ℝ) (WR YR ZR : Matrix (Fin 2) (Fin 2) ℝ)
      (xS : Fin 2 → ℝ) (XS : Matrix (Fin 2) (Fin 2) ℝ)
      (uS vS : Fin 2 → ℝ) (WS YS ZS : Matrix (Fin 2) (Fin 2) ℝ)
      (βS : ℝ) (hS : Fin 2 → ℝ) (HS : Matrix (Fin 2) (Fin 2) ℝ),
      IsRLTKKT Q c xR XR uR vR WR YR ZR ∧
      IsSDPRLTKKT Q c xS XS uS vS WS YS ZS βS hS HS ∧
      rltVal Q c < sdpRltVal Q c ∧
      sdpRltVal Q c = boxQuadVal Q c := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hQsymm : Q.IsSymm := Matrix.isSymm_one.smul (2 : ℝ)
  let c : Fin 2 → ℝ := fun _ ↦ -1
  let x : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hx : x ∈ unitHypercube (Fin 2) := fun _ ↦ ⟨by norm_num [x], by norm_num [x]⟩
  have hR_feas : (x, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ rltFeasibleSet (Fin 2) := by
    refine ⟨hx, Matrix.isSymm_zero, fun i j ↦ ?_⟩
    simp only [Matrix.zero_apply, x]
    norm_num
  have hR_dual : IsRLTDualFeasible Q c 0 0 1 0 1 := by
    refine ⟨Matrix.isSymm_one, Matrix.isSymm_one, ?_, ?_,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun i j ↦ ?_, fun _ _ ↦ le_rfl, fun i j ↦ ?_⟩
    · ext i; simp [c]
    · ext i j
      by_cases hij : i = j <;> simp [Q, hij]; ring
    · simp only [Matrix.one_apply]; split_ifs <;> norm_num
    · simp only [Matrix.one_apply]; split_ifs <;> norm_num
  have hR_kkt : IsRLTKKT Q c x 0 0 0 1 0 1 := by
    refine ⟨hR_feas, hR_dual, by simp, by simp, ?_, by simp, by simp⟩
    simp [x, Matrix.trace, Matrix.vecMulVec_apply]
    norm_num
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec x x
  have hS_feas : (x, X) ∈ sdpRltFeasibleSet (Fin 2) :=
    ⟨(vecMulVec_mem_rltSlice hx).1, by rw [sub_self]; exact Matrix.PosSemidef.zero⟩
  have hS_dual_psd : (dualArrowMatrix 1 c Q).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_dualArrowMatrix_iff.mpr hQsymm)) fun w ↦ ?_
    have hunit : w (Sum.inl default) = w (Sum.inl ()) := rfl
    have hquad : star w ⬝ᵥ (dualArrowMatrix 1 c Q *ᵥ w) =
        (w (.inl ()) - w (.inr 0) - w (.inr 1)) ^ 2 + (w (.inr 0) - w (.inr 1)) ^ 2 := by
      simp only [dotProduct, mulVec, Fintype.sum_sum_type, Finset.univ_unique,
        PUnit.default_eq_unit, Finset.sum_singleton, star_trivial]
      rw [hunit]
      simp [dualArrowMatrix_inl_inl, dualArrowMatrix_inl_inr, dualArrowMatrix_inr_inl,
        dualArrowMatrix_inr_inr, Fin.sum_univ_two, Q, c]
      ring
    rw [hquad]
    positivity
  have hS_dual : IsSDPRLTDualFeasible Q c 0 0 0 0 0 1 c Q :=
    ⟨Matrix.isSymm_zero, Matrix.isSymm_zero, hQsymm, by simp, by simp,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl,
      hS_dual_psd⟩
  have hS_kkt : IsSDPRLTKKT Q c x X 0 0 0 0 0 1 c Q := by
    refine ⟨hS_feas, hS_dual, by simp, by simp, by simp, by simp, by simp, ?_⟩
    rw [trace_unitArrowMatrix_mul_dualArrowMatrix, trace_transpose_mul_eq_sum]
    simp [Fin.sum_univ_two, Q, c, x, X, Matrix.vecMulVec_apply]
    norm_num
  have hrlt_val : rltVal Q c = -1 := by
    have hmin := (isMinOn_rltFeasibleSet_iff_kkt hQsymm c hR_feas).mpr ⟨0, 0, 1, 0, 1, hR_kkt⟩
    rw [← (isMinOn_rltFeasibleSet_iff_eq_rltVal hR_feas).mp hmin]
    simp [liftedQuadObj_eq_sum, c, x]
    norm_num
  have hsdp_val : sdpRltVal Q c = -(1 / 2 : ℝ) := by
    have hmin := (isMinOn_sdpRltFeasibleSet_iff_kkt hQsymm c hS_feas).mpr
      ⟨0, 0, 0, 0, 0, 1, c, Q, hS_kkt⟩
    rw [← (isMinOn_sdpRltFeasibleSet_iff_eq_sdpRltVal hS_feas).mp hmin]
    simp [liftedQuadObj_eq_sum, Fin.sum_univ_two, Q, c, x, X, Matrix.vecMulVec_apply]
    norm_num
  have hbox_val : boxQuadVal Q c = -(1 / 2 : ℝ) := by
    refine le_antisymm ?_ (le_boxQuadVal_iff.mpr fun y _ ↦ ?_)
    · have hle := boxQuadVal_le_of_mem (Q := Q) (c := c) hx
      have hval : boxQuadObj Q c x = -(1 / 2 : ℝ) := by
        simp [boxQuadObj_def, Q, c, x, dotProduct, mulVec]
        norm_num
      linarith
    · have hval : boxQuadObj Q c y =
          (y 0 - 1 / 2) ^ 2 + (y 1 - 1 / 2) ^ 2 - 1 / 2 := by
        simp [boxQuadObj_def, Q, c, dotProduct, mulVec, Fin.sum_univ_two]
        ring
      rw [hval]
      nlinarith [sq_nonneg (y 0 - 1 / 2), sq_nonneg (y 1 - 1 / 2)]
  exact ⟨Q, c, x, 0, 0, 0, 1, 0, 1, x, X, 0, 0, 0, 0, 0, 1, c, Q,
    hR_kkt, hS_kkt, by linarith, hsdp_val.trans hbox_val.symm⟩

end DualityWitness

end PaperLib.Optimization
