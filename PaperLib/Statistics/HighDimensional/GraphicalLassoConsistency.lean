/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Statistics.HighDimensional.GraphicalLassoKKT
public import PaperLib.LinearAlgebra.Matrix.KacMurdockSzego
public import Mathlib.Data.Nat.Dist

import PaperLib.LinearAlgebra.Matrix.KmsInverse
import PaperLib.NumericalAnalysis.LinearAlgebra.GohbergSemencul
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Graphical Lasso Non-Asymptotic Primal-Dual Consistency and Support Recovery

Non-asymptotic $\ell_\infty$ estimation error bounds and exact signed graph support recovery for
the Graphical Lasso precision-matrix estimator via primal-dual analysis under mutual incoherence,
together with large-penalty collapse on arbitrary correlation matrices and sharp small- vs.
large-penalty behavior on Kac--Murdock--Szegő $\mathrm{AR}(1)$ chains under standard Lean axioms:

1. **Primal-dual consistency & support recovery**:
   spectral-$\ell_1$ positive-definiteness perturbation, inverse $\ell_1$-operator stability and
   first-order inverse Taylor remainder bounds at general contraction threshold `c ∈ [0, 1)` (with
   corollaries at `c = 1 / 3`), Brouwer fixed-point deviation bound for edge-restricted KKT
   solutions, strict dual feasibility under mutual incoherence, and end-to-end global consistency
   and signed edge recovery `PaperLib.Matrix.graphicalLasso_consistency_and_support_recovery`.
2. **Large-penalty collapse & Kac--Murdock--Szegő $\mathrm{AR}(1)$ chains**:
   large-penalty collapse (`1 ≤ γ`) on arbitrary symmetric correlation matrices
   (`PaperLib.Matrix.graphicalLassoObj_corr_large_penalty`), loss of all active off-diagonal edges
   on positive-definite Kac--Murdock--Szegő chains
   (`PaperLib.Matrix.kacMurdockSzego_large_penalty_loses_edges`),
   and non-asymptotic $\ell_\infty$ estimation and exact signed tridiagonal support recovery on
   Kac--Murdock--Szegő $\mathrm{AR}(1)$ chains (`PaperLib.Matrix.kacMurdockSzego_support_recovery`).

## Main declarations

- `PaperLib.Matrix.posDef_add_of_mul_maxRowL1Norm_lt_one`,
  `PaperLib.Matrix.posDef_add_of_entryMaxNorm_le_of_lt_one`,
  `PaperLib.Matrix.posDef_add_of_entryMaxNorm_le`,
  `PaperLib.Matrix.maxRowL1Norm_inv_add_le_of_entryMaxNorm_le_of_lt_one`,
  `PaperLib.Matrix.maxRowL1Norm_inv_add_le_of_entryMaxNorm_le`,
  `PaperLib.Matrix.entryMaxNorm_inv_add_sub_le_of_lt_one`,
  `PaperLib.Matrix.entryMaxNorm_inv_add_sub_le`
- `PaperLib.Matrix.entryMaxNorm_restricted_sub_le_of_kkt`,
  `PaperLib.Matrix.graphicalLasso_primalDual_strictDualFeasible`,
  `PaperLib.Matrix.graphicalLasso_primalDual_recovery`,
  `PaperLib.Matrix.graphicalLasso_consistency_and_support_recovery`
- `PaperLib.Matrix.graphicalLassoObj_corr_large_penalty`,
  `PaperLib.Matrix.kacMurdockSzego_large_penalty_loses_edges`,
  `PaperLib.Matrix.kacMurdockSzego_support_recovery`

## References

- P. Ravikumar, M. J. Wainwright, G. Raskutti, and B. Yu, *High-dimensional covariance estimation by
  minimizing $\ell_1$-penalized log-determinant divergence*, Electron. J. Stat. **5** (2011),
  935–980, `doi:10.1214/11-ejs631`.
- M. J. Wainwright, *High-Dimensional Statistics*, Cambridge University Press, 2019,
  `doi:10.1017/9781108627771`.
- M. Kac, W. L. Murdock, and G. Szegő, *On the Eigen-Values of Certain Hermitian Forms*, J. Rational
  Mech. Anal. **2** (1953), 767–800, `doi:10.1512/iumj.1953.2.52034`.
-/

public section
noncomputable section
open _root_.Matrix
open scoped Kronecker Matrix

namespace PaperLib.Matrix

/-! ### 1. Primal-Dual Consistency and Exact Graph Support Recovery -/

section RavikumarPrimalDual

private lemma isSymm_of_posDef {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.PosDef) : A.IsSymm :=
  isHermitian_iff_isSymm.mp hA.isHermitian

private lemma isSymm_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) : A⁻¹.IsSymm := isSymm_of_posDef hA.inv

private lemma inv_mulVec_of_isUnit {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℝ}
    (hM : IsUnit M) (v : α → ℝ) : M⁻¹ *ᵥ (M *ᵥ v) = v := by
  rw [mulVec_mulVec, nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM), one_mulVec]

private lemma mulVec_inv_of_isUnit {α : Type*} [Fintype α] [DecidableEq α] {M : Matrix α α ℝ}
    (hM : IsUnit M) (v : α → ℝ) : M *ᵥ (M⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM), one_mulVec]

private lemma abs_mulVec_le_maxRowL1Norm_mul {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (x : β → ℝ) {c : ℝ} (hc : 0 ≤ c) (hx : ∀ j : β, |x j| ≤ c) (i : α) :
    |(M *ᵥ x) i| ≤ maxRowL1Norm M * c := by
  calc |(M *ᵥ x) i| ≤ ∑ j : β, |M i j| * |x j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ (abs_mul _ _).le)
    _ ≤ ∑ j : β, |M i j| * c :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
    _ = rowL1Norm M i * c := by simp only [rowL1Norm_def, Real.norm_eq_abs, Finset.sum_mul]
    _ ≤ maxRowL1Norm M * c := mul_le_mul_of_nonneg_right (rowL1Norm_le_maxRowL1Norm M i) hc

private lemma support_row_finset {ι : Type*} [Fintype ι] [DecidableEq ι] (S_set : Finset (ι × ι))
    {d : ℕ} (hdeg : ∀ i : ι, (Finset.univ.filter fun j : ι ↦ (i, j) ∈ S_set).card ≤ d)
    {M : Matrix ι ι ℝ} (hM : ∀ i j, (i, j) ∉ S_set → M i j = 0) (i : ι) :
    ∃ s : Finset ι, s.card ≤ d ∧ ∀ j : ι, j ∉ s → M i j = 0 :=
  ⟨Finset.univ.filter fun j : ι ↦ (i, j) ∈ S_set, hdeg i, fun j hj ↦ hM i j (by simpa using hj)⟩

private lemma kronecker_submatrix_mulVec_of_supp {ι α : Type*} [Fintype ι] {R Δ : Matrix ι ι ℝ}
    (hR : R.IsSymm) (S_set : Finset (ι × ι)) (hΔ : ∀ i j, (i, j) ∉ S_set → Δ i j = 0)
    (f : α → ι × ι) (a : α) :
    (((R ⊗ₖ R).submatrix f (Subtype.val : ↥S_set → ι × ι)) *ᵥ
      fun p : ↥S_set ↦ Δ p.1.1 p.1.2) a = (R * Δ * R) (f a).1 (f a).2 := by
  classical
  have hsum : ∑ q : ↥S_set, (R ⊗ₖ R) (f a) q.1 * Δ q.1.1 q.1.2 =
      ∑ q : ι × ι, (R ⊗ₖ R) (f a) q * Δ q.1 q.2 := by
    rw [← Finset.sum_subtype S_set (fun _ ↦ Iff.rfl) (fun q ↦ (R ⊗ₖ R) (f a) q * Δ q.1 q.2)]
    exact Finset.sum_subset (Finset.subset_univ S_set) fun q _ hq ↦ by simp [hΔ q.1 q.2 hq]
  exact hsum.trans (by
    change ((R ⊗ₖ R) *ᵥ Function.uncurry Δ) (f a) = _
    rw [kronecker_mulVec_uncurry R Δ, hR.eq]; rfl)

/-- **Spectral-$\ell_1$ positive-definiteness perturbation**: if `Θs.PosDef`, `Δ.IsSymm`, and
`maxRowL1Norm Θs⁻¹ * maxRowL1Norm Δ < 1`, then `(Θs + Δ).PosDef`. -/
theorem posDef_add_of_mul_maxRowL1Norm_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θs Δ : Matrix ι ι ℝ} (hΘ : Θs.PosDef) (hΔ : Δ.IsSymm)
    (hsmall : maxRowL1Norm Θs⁻¹ * maxRowL1Norm Δ < 1) : (Θs + Δ).PosDef := by
  let R := Θs⁻¹; let ev := hΘ.isHermitian.eigenvalues; rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hΘ.isHermitian.add (isHermitian_iff_isSymm.mpr hΔ), fun x hx ↦ ?_⟩
  simp only [star_trivial]
  open scoped Matrix.Norms.L2Operator in
  have hnormR : ‖R‖ ≤ maxRowL1Norm R := l2_opNorm_le_maxRowL1_of_isSymm (isSymm_inv hΘ)
  open scoped Matrix.Norms.L2Operator in
  have hnormΔ : ‖Δ‖ ≤ maxRowL1Norm Δ := l2_opNorm_le_maxRowL1_of_isSymm hΔ
  have heig : ∀ i : ι, 1 ≤ ev i * maxRowL1Norm R := fun i ↦ by
    let b := hΘ.isHermitian.eigenvectorBasis
    have hsm : b i = ev i • R.toEuclideanLin (b i) := by
      apply WithLp.ofLp_injective 2
      have hid : R *ᵥ (Θs *ᵥ ⇑(b i)) = ⇑(b i) := by
        rw [mulVec_mulVec, nonsing_inv_mul Θs (isUnit_iff_ne_zero.mpr hΘ.det_pos.ne'), one_mulVec]
      change ⇑(b i) = ev i • (R *ᵥ ⇑(b i))
      conv_lhs => rw [← hid, hΘ.isHermitian.mulVec_eigenvectorBasis i, mulVec_smul]
    have h1 := congrArg norm hsm
    rw [b.orthonormal.norm_eq_one i, norm_smul, Real.norm_eq_abs,
      abs_of_pos (hΘ.eigenvalues_pos i)] at h1
    open scoped Matrix.Norms.L2Operator in
    exact h1.le.trans (mul_le_mul_of_nonneg_left (((R.l2_opNorm_mulVec (b i)).trans
      (by rw [b.orthonormal.norm_eq_one i, mul_one])).trans hnormR) (hΘ.eigenvalues_pos i).le)
  let U := (hΘ.isHermitian.eigenvectorUnitary : Matrix ι ι ℝ); let y : ι → ℝ := Uᵀ *ᵥ x
  have hy_dot : y ⬝ᵥ y = x ⬝ᵥ x := by
    rw [dotProduct_mulVec y Uᵀ x, vecMul_transpose, mulVec_mulVec,
      show U * Uᵀ = 1 by simpa [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
        using Unitary.coe_mul_star_self hΘ.isHermitian.eigenvectorUnitary, one_mulVec]
  have hΘ_lb : x ⬝ᵥ x ≤ maxRowL1Norm R * (x ⬝ᵥ (Θs *ᵥ x)) := by
    have hspec : Θs = U * (diagonal ev * Uᵀ) := by
      rw [← mul_assoc]; simpa [U, ev, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
        conjTranspose_eq_transpose_of_trivial] using hΘ.isHermitian.spectral_theorem
    have hΘ_quad : x ⬝ᵥ (Θs *ᵥ x) = ∑ i : ι, ev i * y i ^ 2 := by
      conv_lhs =>
        rw [hspec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_transpose]
      simp only [dotProduct, mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [← hy_dot, hΘ_quad, Finset.mul_sum]
    calc ∑ i : ι, y i * y i = ∑ i : ι, 1 * y i ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i : ι, (ev i * maxRowL1Norm R) * y i ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig i) (sq_nonneg _)
      _ = ∑ i : ι, maxRowL1Norm R * (ev i * y i ^ 2) := Finset.sum_congr rfl fun _ _ ↦ by ring
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hu_sq : ‖u‖ ^ 2 = x ⬝ᵥ x := by
    rw [EuclideanSpace.norm_sq_eq]; simp [u, dotProduct, Real.norm_eq_abs, sq]
  open scoped Matrix.Norms.L2Operator in
  have hΔ_ub : |x ⬝ᵥ (Δ *ᵥ x)| ≤ maxRowL1Norm Δ * (x ⬝ᵥ x) := by
    rw [show x ⬝ᵥ (Δ *ᵥ x) = inner ℝ u (Δ.toEuclideanLin u) by
      simp [u, PiLp.inner_apply, dotProduct, mul_comm]]
    exact ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul_of_nonneg_left
      (Δ.l2_opNorm_mulVec u) (norm_nonneg _))).trans
        ((show ‖u‖ * (‖Δ‖ * ‖u‖) = ‖Δ‖ * ‖u‖ ^ 2 by ring).trans_le
          (hu_sq ▸ mul_le_mul_of_nonneg_right hnormΔ (sq_nonneg ‖u‖)))
  have hxx_pos : 0 < x ⬝ᵥ x := lt_of_not_ge fun hle ↦ hx (by
    have hu0 : u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖u‖]))
    exact funext fun i ↦ congrFun (congrArg WithLp.ofLp hu0) i)
  have hΔ_neg : -(maxRowL1Norm Δ * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (Δ *ᵥ x) := (abs_le.mp hΔ_ub).1
  exact pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (sub_pos.mpr hsmall) hxx_pos) (by
    rw [add_mulVec, dotProduct_add, mul_add]; nlinarith [maxRowL1Norm_nonneg R]))
    (maxRowL1Norm_nonneg R)

private lemma mul_maxRowL1Norm_le_of_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θs Δ : Matrix ι ι ℝ} (hΘ : Θs.PosDef) {d : ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hrow : ∀ i : ι, ∃ s : Finset ι, s.card ≤ d ∧ ∀ j : ι, j ∉ s → Δ i j = 0)
    (hbound : (d : ℝ) * entryMaxNorm Δ ≤ c * (maxRowL1Norm Θs⁻¹)⁻¹) :
    maxRowL1Norm Θs⁻¹ * maxRowL1Norm Δ ≤ c := by
  by_cases hι : IsEmpty ι
  · simpa [maxRowL1Norm_of_isEmpty] using hc0
  · let _ : Nonempty ι := not_isEmpty_iff.mp hι
    have hR_pos := maxRowL1Norm_pos_of_posDef hΘ.inv
    exact (mul_le_mul_of_nonneg_left
      ((maxRowL1Norm_le_rowSupportCard_mul_entryMaxNorm Δ hrow).trans hbound)
      hR_pos.le).trans_eq (by field_simp [hR_pos.ne'])

/-- **General-threshold row-sparse positive-definiteness perturbation**: if `Θs.PosDef`,
`Δ.IsSymm`, `0 ≤ c < 1`, every row of `Δ` has at most `d` nonzeros, and
`d * entryMaxNorm Δ ≤ c * (maxRowL1Norm Θs⁻¹)⁻¹`, then `(Θs + Δ).PosDef`. -/
theorem posDef_add_of_entryMaxNorm_le_of_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θs Δ : Matrix ι ι ℝ} (hΘ : Θs.PosDef) (hΔ : Δ.IsSymm) {d : ℕ} {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hrow : ∀ i : ι, ∃ s : Finset ι, s.card ≤ d ∧ ∀ j : ι, j ∉ s → Δ i j = 0)
    (hbound : (d : ℝ) * entryMaxNorm Δ ≤ c * (maxRowL1Norm Θs⁻¹)⁻¹) : (Θs + Δ).PosDef :=
  posDef_add_of_mul_maxRowL1Norm_lt_one hΘ hΔ
    ((mul_maxRowL1Norm_le_of_bound hΘ hc0 hrow hbound).trans_lt hc1)

/-- **Row-sparse positive-definiteness perturbation**: if `Θs.PosDef`, `Δ.IsSymm`, every row of
`Δ` has at most `d` nonzeros, and `d * entryMaxNorm Δ ≤ (3 * maxRowL1Norm Θs⁻¹)⁻¹`, then
`(Θs + Δ).PosDef`. -/
theorem posDef_add_of_entryMaxNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θs Δ : Matrix ι ι ℝ} (hΘ : Θs.PosDef) (hΔ : Δ.IsSymm) {d : ℕ}
    (hrow : ∀ i : ι, ∃ s : Finset ι, s.card ≤ d ∧ ∀ j : ι, j ∉ s → Δ i j = 0)
    (hbound : (d : ℝ) * entryMaxNorm Δ ≤ (3 * maxRowL1Norm Θs⁻¹)⁻¹) : (Θs + Δ).PosDef :=
  posDef_add_of_entryMaxNorm_le_of_lt_one hΘ hΔ (c := 1 / 3) (by norm_num) (by norm_num) hrow
    (hbound.trans_eq (by rw [mul_inv, one_div]))

private lemma resolvent_mul_inv_eq_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θs Δ : Matrix ι ι ℝ} (hΘ : Θs.PosDef) (hpd : (Θs + Δ).PosDef) :
    (Θs⁻¹ * Δ) * (Θs + Δ)⁻¹ = Θs⁻¹ - (Θs + Δ)⁻¹ := by
  calc (Θs⁻¹ * Δ) * (Θs + Δ)⁻¹ = Θs⁻¹ * (((Θs + Δ) - Θs) * (Θs + Δ)⁻¹) := by simp [mul_assoc]
    _ = Θs⁻¹ * (1 - Θs * (Θs + Δ)⁻¹) := by
        rw [sub_mul, mul_nonsing_inv (Θs + Δ) (isUnit_iff_ne_zero.mpr hpd.det_pos.ne')]
    _ = Θs⁻¹ - (Θs + Δ)⁻¹ := by
        rw [mul_sub, mul_one, ← mul_assoc,
          nonsing_inv_mul Θs (isUnit_iff_ne_zero.mpr hΘ.det_pos.ne'), one_mul]

/-- **General-threshold `ℓ₁` operator-norm bound on perturbed inverse**: under the perturbation
condition of `posDef_add_of_entryMaxNorm_le_of_lt_one` (`0 ≤ c < 1`),
`maxRowL1Norm (Θs + Δ)⁻¹ ≤ (1 - c)⁻¹ * maxRowL1Norm Θs⁻¹`. -/
theorem maxRowL1Norm_inv_add_le_of_entryMaxNorm_le_of_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θs Δ : Matrix ι ι ℝ} (hΘ : Θs.PosDef) (hΔ : Δ.IsSymm) {d : ℕ} {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hrow : ∀ i : ι, ∃ s : Finset ι, s.card ≤ d ∧ ∀ j : ι, j ∉ s → Δ i j = 0)
    (hbound : (d : ℝ) * entryMaxNorm Δ ≤ c * (maxRowL1Norm Θs⁻¹)⁻¹) :
    maxRowL1Norm (Θs + Δ)⁻¹ ≤ (1 - c)⁻¹ * maxRowL1Norm Θs⁻¹ := by
  have hpd := posDef_add_of_entryMaxNorm_le_of_lt_one hΘ hΔ hc0 hc1 hrow hbound
  have hid : (Θs + Δ)⁻¹ = Θs⁻¹ - (Θs⁻¹ * Δ) * (Θs + Δ)⁻¹ := by
    rw [resolvent_mul_inv_eq_sub hΘ hpd, sub_sub_cancel]
  have hmul_le : maxRowL1Norm ((Θs⁻¹ * Δ) * (Θs + Δ)⁻¹) ≤
      c * maxRowL1Norm (Θs + Δ)⁻¹ :=
    (maxRowL1Norm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_right (maxRowL1Norm_mul_le Θs⁻¹ Δ) (maxRowL1Norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (mul_maxRowL1Norm_le_of_bound hΘ hc0 hrow hbound)
          (maxRowL1Norm_nonneg _)))
  have hsub : maxRowL1Norm (Θs + Δ)⁻¹ ≤ maxRowL1Norm Θs⁻¹ + c * maxRowL1Norm (Θs + Δ)⁻¹ :=
    (congrArg maxRowL1Norm hid).trans_le
      ((maxRowL1Norm_sub_le _ _).trans (add_le_add_right hmul_le _))
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  exact (le_inv_mul_iff₀ h1c).mpr (by linarith)

/-- **`ℓ₁` operator-norm bound on perturbed inverse**: under the perturbation condition of
`posDef_add_of_entryMaxNorm_le`, `maxRowL1Norm (Θs + Δ)⁻¹ ≤ (3 / 2) * maxRowL1Norm Θs⁻¹`. -/
theorem maxRowL1Norm_inv_add_le_of_entryMaxNorm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θs Δ : Matrix ι ι ℝ} (hΘ : Θs.PosDef) (hΔ : Δ.IsSymm) {d : ℕ}
    (hrow : ∀ i : ι, ∃ s : Finset ι, s.card ≤ d ∧ ∀ j : ι, j ∉ s → Δ i j = 0)
    (hbound : (d : ℝ) * entryMaxNorm Δ ≤ (3 * maxRowL1Norm Θs⁻¹)⁻¹) :
    maxRowL1Norm (Θs + Δ)⁻¹ ≤ (3 / 2 : ℝ) * maxRowL1Norm Θs⁻¹ := by
  have h := maxRowL1Norm_inv_add_le_of_entryMaxNorm_le_of_lt_one hΘ hΔ (c := 1 / 3)
    (by norm_num) (by norm_num) hrow (hbound.trans_eq (by rw [mul_inv, one_div]))
  exact h.trans_eq (by norm_num)

/-- **General-threshold first-order inverse Taylor remainder bound**: if `Θs.PosDef`, `R = Θs⁻¹`,
`κ_R = maxRowL1Norm R`, `Δ.IsSymm` has at most `d` nonzeros per row, `0 ≤ c < 1`, and
`d * entryMaxNorm Δ ≤ c * κ_R⁻¹`, then
`entryMaxNorm ((Θs + Δ)⁻¹ - R + R * Δ * R) ≤ (1 - c)⁻¹ * d * entryMaxNorm Δ ^ 2 * κ_R ^ 3`. -/
theorem entryMaxNorm_inv_add_sub_le_of_lt_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θs Δ : Matrix ι ι ℝ} (hΘ : Θs.PosDef) (hΔ : Δ.IsSymm) {d : ℕ} {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hrow : ∀ i : ι, ∃ s : Finset ι, s.card ≤ d ∧ ∀ j : ι, j ∉ s → Δ i j = 0)
    (hbound : (d : ℝ) * entryMaxNorm Δ ≤ c * (maxRowL1Norm Θs⁻¹)⁻¹) :
    entryMaxNorm ((Θs + Δ)⁻¹ - Θs⁻¹ + Θs⁻¹ * Δ * Θs⁻¹) ≤
      (1 - c)⁻¹ * (d : ℝ) * entryMaxNorm Δ ^ 2 * maxRowL1Norm Θs⁻¹ ^ 3 := by
  let R := Θs⁻¹; let Θp := Θs + Δ
  have hpd := posDef_add_of_entryMaxNorm_le_of_lt_one hΘ hΔ hc0 hc1 hrow hbound
  have hres : (R * Δ) * Θp⁻¹ = R - Θp⁻¹ := resolvent_mul_inv_eq_sub hΘ hpd
  have hcol : maxColL1Norm Θp⁻¹ ≤ (1 - c)⁻¹ * maxRowL1Norm R := by
    rw [maxColL1Norm_eq_maxRowL1Norm_of_isSymm (isSymm_inv hpd)]
    exact maxRowL1Norm_inv_add_le_of_entryMaxNorm_le_of_lt_one hΘ hΔ hc0 hc1 hrow hbound
  have hid : Θp⁻¹ - R + R * Δ * R = (R * Δ) * (R * (Δ * Θp⁻¹)) := by
    rw [← mul_assoc R Δ Θp⁻¹, hres, mul_sub, hres]; abel
  rw [hid]
  have hnn : 0 ≤ maxRowL1Norm R * ((d : ℝ) * entryMaxNorm Δ) :=
    mul_nonneg (maxRowL1Norm_nonneg R) (mul_nonneg (Nat.cast_nonneg d) (entryMaxNorm_nonneg Δ))
  exact (entryMaxNorm_mul_le_maxRowL1Norm_mul_entryMaxNorm _ _).trans
    ((mul_le_mul ((maxRowL1Norm_mul_le R Δ).trans (mul_le_mul_of_nonneg_left
      (maxRowL1Norm_le_rowSupportCard_mul_entryMaxNorm Δ hrow) (maxRowL1Norm_nonneg R)))
      ((entryMaxNorm_mul_le_maxRowL1Norm_mul_entryMaxNorm R (Δ * Θp⁻¹)).trans
        (mul_le_mul_of_nonneg_left
          ((entryMaxNorm_mul_le_entryMaxNorm_mul_maxColL1Norm Δ Θp⁻¹).trans
            (mul_le_mul_of_nonneg_left hcol (entryMaxNorm_nonneg Δ)))
          (maxRowL1Norm_nonneg R)))
      (entryMaxNorm_nonneg _) hnn).trans_eq (by ring))

/-- **First-order inverse Taylor remainder bound**: if `Θs.PosDef`, `R = Θs⁻¹`,
`κ_R = maxRowL1Norm R`, `Δ.IsSymm` has at most `d` nonzeros per row, and
`d * entryMaxNorm Δ ≤ (3 * κ_R)⁻¹`, then
`entryMaxNorm ((Θs + Δ)⁻¹ - R + R * Δ * R) ≤ (3 / 2) * d * entryMaxNorm Δ ^ 2 * κ_R ^ 3`. -/
theorem entryMaxNorm_inv_add_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θs Δ : Matrix ι ι ℝ} (hΘ : Θs.PosDef) (hΔ : Δ.IsSymm) {d : ℕ}
    (hrow : ∀ i : ι, ∃ s : Finset ι, s.card ≤ d ∧ ∀ j : ι, j ∉ s → Δ i j = 0)
    (hbound : (d : ℝ) * entryMaxNorm Δ ≤ (3 * maxRowL1Norm Θs⁻¹)⁻¹) :
    entryMaxNorm ((Θs + Δ)⁻¹ - Θs⁻¹ + Θs⁻¹ * Δ * Θs⁻¹) ≤
      (3 / 2 : ℝ) * (d : ℝ) * entryMaxNorm Δ ^ 2 * maxRowL1Norm Θs⁻¹ ^ 3 := by
  have h := entryMaxNorm_inv_add_sub_le_of_lt_one hΘ hΔ (c := 1 / 3) (by norm_num) (by norm_num)
    hrow (hbound.trans_eq (by rw [mul_inv, one_div]))
  exact h.trans_eq (by norm_num)

private lemma eq_of_posDef_inv_eq_on_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_set : Finset (ι × ι)) {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hA_supp : ∀ i j, (i, j) ∉ S_set → A i j = 0) (hB_supp : ∀ i j, (i, j) ∉ S_set → B i j = 0)
    (hinv : ∀ p ∈ S_set, A⁻¹ p.1 p.2 = B⁻¹ p.1 p.2) : A = B := by
  by_contra hne
  have h1 := log_det_lt_add_trace_mul_sub hA hB hne
  have h2 := log_det_lt_add_trace_mul_sub hB hA (Ne.symm hne)
  have hsum : (A⁻¹ * (B - A)).trace + (B⁻¹ * (A - B)).trace = ((A⁻¹ - B⁻¹) * (B - A)).trace := by
    rw [show B⁻¹ * (A - B) = -(B⁻¹ * (B - A)) by rw [← mul_neg, neg_sub],
      trace_neg, sub_mul, trace_sub]; ring
  have htr0 : ((A⁻¹ - B⁻¹) * (B - A)).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : (i, j) ∈ S_set
    · rw [hinv (i, j) hij, sub_self, zero_mul]
    · rw [(isSymm_of_posDef hB).apply i j, (isSymm_of_posDef hA).apply i j,
        hB_supp i j hij, hA_supp i j hij, sub_self, mul_zero]
  linarith

/-- **Brouwer fixed-point deviation bound for restricted KKT solutions**: if `Θt.PosDef` is a
symmetric `S_set`-supported matrix solving `(Sh - Θt⁻¹ + γ • Zt) p.1 p.2 = 0` on `S_set` with
`‖Zt‖_∞ ≤ 1`, and `r := 2 * κ_Ψ * (entryMaxNorm (Sh - Θs⁻¹) + γ)` obeys
`r ≤ min ((3 * d * κ_Ψ * κ_R ^ 3)⁻¹) ((3 * d * κ_R)⁻¹)`, then `entryMaxNorm (Θt - Θs) ≤ r`. -/
theorem entryMaxNorm_restricted_sub_le_of_kkt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_set : Finset (ι × ι)) (hSsymm : ∀ i j, (i, j) ∈ S_set → (j, i) ∈ S_set)
    (hSdiag : ∀ i : ι, (i, i) ∈ S_set) {Θs Sh Θt Zt : Matrix ι ι ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hΘs : Θs.PosDef) (hΘs_supp : ∀ i j, (i, j) ∉ S_set → Θs i j = 0)
    {d : ℕ} (hdeg : ∀ i : ι, (Finset.univ.filter fun j : ι ↦ (i, j) ∈ S_set).card ≤ d)
    (hΘt_pd : Θt.PosDef) (hΘt_supp : ∀ i j, (i, j) ∉ S_set → Θt i j = 0)
    (hZnorm : entryMaxNorm Zt ≤ 1) (hkkt : ∀ p ∈ S_set, (Sh - Θt⁻¹ + γ • Zt) p.1 p.2 = 0)
    (hr : 2 * maxRowL1Norm (((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix (Subtype.val : ↥S_set → ι × ι)
        (Subtype.val : ↥S_set → ι × ι))⁻¹) * (entryMaxNorm (Sh - Θs⁻¹) + γ) ≤
      min ((3 * (d : ℝ) * maxRowL1Norm (((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix
          (Subtype.val : ↥S_set → ι × ι) (Subtype.val : ↥S_set → ι × ι))⁻¹) *
          maxRowL1Norm Θs⁻¹ ^ 3)⁻¹)
        ((3 * (d : ℝ) * maxRowL1Norm Θs⁻¹)⁻¹)) :
    entryMaxNorm (Θt - Θs) ≤
      2 * maxRowL1Norm (((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix (Subtype.val : ↥S_set → ι × ι)
        (Subtype.val : ↥S_set → ι × ι))⁻¹) * (entryMaxNorm (Sh - Θs⁻¹) + γ) := by
  by_cases hι : IsEmpty ι
  · rw [Subsingleton.elim (Θt - Θs) 0, entryMaxNorm_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (maxRowL1Norm_nonneg _))
      (add_nonneg (entryMaxNorm_nonneg _) hγ)
  let _ : Nonempty ι := not_isEmpty_iff.mp hι; obtain ⟨i₀⟩ := ‹Nonempty ι›
  let _ : Nonempty ↥S_set := ⟨⟨(i₀, i₀), hSdiag i₀⟩⟩
  let R := Θs⁻¹; let κ_R := maxRowL1Norm R; let Ψ := R ⊗ₖ R
  let Ψ_SS := Ψ.submatrix (Subtype.val : ↥S_set → ι × ι) (Subtype.val : ↥S_set → ι × ι)
  let κ_Ψ := maxRowL1Norm Ψ_SS⁻¹; let r : ℝ := 2 * κ_Ψ * (entryMaxNorm (Sh - R) + γ)
  have hr_nn : 0 ≤ r := mul_nonneg (mul_nonneg zero_le_two (maxRowL1Norm_nonneg _))
    (add_nonneg (entryMaxNorm_nonneg _) hγ)
  have hΨ_unit := isUnit_kronecker_submatrix hΘs.inv S_set
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr
    (lt_of_lt_of_le (Finset.card_pos.mpr ⟨i₀, by simp [hSdiag i₀]⟩) (hdeg i₀))
  have hκR_pos : 0 < κ_R := maxRowL1Norm_pos_of_posDef hΘs.inv
  have hκΨ_pos : 0 < κ_Ψ :=
    maxRowL1Norm_pos_of_posDef ((hΘs.inv.kronecker hΘs.inv).submatrix Subtype.coe_injective).inv
  have hR_symm : R.IsSymm := isSymm_inv hΘs
  let restrictSet : Matrix ι ι ℝ → (↥S_set → ℝ) := fun M p ↦ M p.1.1 p.1.2
  let extendSet : (↥S_set → ℝ) → Matrix ι ι ℝ := fun v ↦
    Matrix.of fun i j ↦ if h : (i, j) ∈ S_set then v ⟨(i, j), h⟩ else 0
  have hextend_supp : ∀ v i j, (i, j) ∉ S_set → extendSet v i j = 0 := fun v i j h ↦ by
    simp [extendSet, h]
  let W : Matrix ι ι ℝ := Sh - R + γ • Zt
  have hW_norm : entryMaxNorm W ≤ entryMaxNorm (Sh - R) + γ :=
    (entryMaxNorm_add_le _ _).trans (by
      rw [entryMaxNorm_smul, abs_of_nonneg hγ]; linarith [mul_le_of_le_one_right hγ hZnorm])
  let F_vec : (↥S_set → ℝ) → (↥S_set → ℝ) := fun v ↦
    let Δ := extendSet v; Ψ_SS⁻¹ *ᵥ restrictSet ((Θs + Δ)⁻¹ - R + R * Δ * R - W)
  let C_vec : Set (↥S_set → ℝ) := {v : ↥S_set → ℝ | (extendSet v).IsSymm ∧ ∀ p, |v p| ≤ r}
  have hext_cont : Continuous extendSet := continuous_matrix fun i j ↦ by
    by_cases h : (i, j) ∈ S_set
    · simp only [extendSet, Matrix.of_apply, h, ↓reduceDIte]; fun_prop
    · simp only [extendSet, Matrix.of_apply, h, ↓reduceDIte]; exact continuous_const
  have hC_comp : IsCompact C_vec := (isCompact_closedBall (0 : ↥S_set → ℝ) r).of_isClosed_subset
    (by
      rw [show C_vec = {v | (extendSet v)ᵀ = extendSet v} ∩ ⋂ p, {v | |v p| ≤ r} by
        ext v; simp [C_vec, IsSymm]]
      exact (isClosed_eq hext_cont.matrix_transpose hext_cont).inter
        (isClosed_iInter fun p ↦ isClosed_le (continuous_abs.comp (continuous_apply p))
          continuous_const))
    fun v hv ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr_nn]; exact hv.2
  have hC_conv : Convex ℝ C_vec := fun u hu v hv a b ha hb hab ↦ ⟨by
    have hext : extendSet (a • u + b • v) = a • extendSet u + b • extendSet v := by
      ext i j; by_cases h : (i, j) ∈ S_set <;> simp [extendSet, h]
    rw [hext, IsSymm, transpose_add, transpose_smul, transpose_smul, hu.1.eq, hv.1.eq],
    fun p ↦ ((abs_add_le _ _).trans_eq
      (by simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])).trans
        ((add_le_add (mul_le_mul_of_nonneg_left (hu.2 p) ha)
          (mul_le_mul_of_nonneg_left (hv.2 p) hb)).trans_eq (by rw [← add_mul, hab, one_mul]))⟩
  have hnorm_of_C : ∀ v ∈ C_vec, entryMaxNorm (extendSet v) ≤ r := fun v hv ↦ by
    rw [entryMaxNorm_le_iff]; refine ⟨hr_nn, fun i j ↦ ?_⟩
    by_cases hij : (i, j) ∈ S_set
    · simpa [extendSet, hij] using hv.2 ⟨(i, j), hij⟩
    · simp [extendSet, hij, hr_nn]
  have hbound_C : ∀ v ∈ C_vec,
      (d : ℝ) * entryMaxNorm (extendSet v) ≤ (3 * maxRowL1Norm Θs⁻¹)⁻¹ := fun v hv ↦
    (mul_le_mul_of_nonneg_left ((hnorm_of_C v hv).trans (hr.trans (min_le_right _ _)))
      hd_pos.le).trans_eq (by field_simp [hd_pos.ne', hκR_pos.ne'])
  have hC_pd : ∀ v ∈ C_vec, (Θs + extendSet v).PosDef := fun v hv ↦
    posDef_add_of_entryMaxNorm_le hΘs hv.1 (support_row_finset S_set hdeg (hextend_supp v))
      (hbound_C v hv)
  let σ : ↥S_set → ↥S_set := fun p ↦ ⟨(p.1.2, p.1.1), hSsymm p.1.1 p.1.2 p.2⟩
  have hF_maps : Set.MapsTo F_vec C_vec C_vec := fun v hv ↦ by
    let Δ := extendSet v; let R_rem := (Θs + Δ)⁻¹ - R + R * Δ * R
    let y : ↥S_set → ℝ := restrictSet (R_rem - W); let w : ↥S_set → ℝ := Ψ_SS⁻¹ *ᵥ y
    have hR_rem_symm : R_rem.IsSymm := ((isSymm_inv (hC_pd v hv)).sub hR_symm).add (by
      rw [IsSymm, transpose_mul, transpose_mul, hR_symm.eq, hv.1.eq, mul_assoc])
    have hw_swap : ∀ p : ↥S_set, w (σ p) = w p := by
      have hmul_eq : Ψ_SS *ᵥ (fun p ↦ w (σ p)) = Ψ_SS *ᵥ w := by
        ext p
        calc (Ψ_SS *ᵥ (fun q ↦ w (σ q))) p = ∑ q : ↥S_set, Ψ_SS (σ p) (σ q) * w (σ q) :=
              Finset.sum_congr rfl fun q _ ↦ by
                dsimp only [Ψ_SS, Ψ, σ]; rw [submatrix_apply, submatrix_apply,
                  kroneckerMap_apply, kroneckerMap_apply, mul_comm (R _ _) (R _ _)]
          _ = ∑ q : ↥S_set, Ψ_SS (σ p) q * w q :=
              Equiv.sum_comp (Function.Involutive.toPerm σ fun q ↦ by ext <;> rfl)
                (fun q ↦ Ψ_SS (σ p) q * w q)
          _ = y (σ p) := congrFun (mulVec_inv_of_isUnit hΨ_unit y) (σ p)
          _ = y p := by
              have h1 := hkkt p.1 p.2; have h2 := hkkt (p.1.2, p.1.1) (hSsymm p.1.1 p.1.2 p.2)
              dsimp only [y, restrictSet, σ, W]
              simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
                smul_eq_mul] at h1 h2 ⊢
              rw [(isSymm_inv hΘt_pd).apply p.1.1 p.1.2] at h2
              rw [hR_rem_symm.apply p.1.1 p.1.2, hR_symm.apply p.1.1 p.1.2]; linarith
          _ = (Ψ_SS *ᵥ w) p := (congrFun (mulVec_inv_of_isUnit hΨ_unit y) p).symm
      have hinv := congrArg (fun u ↦ Ψ_SS⁻¹ *ᵥ u) hmul_eq
      rw [inv_mulVec_of_isUnit hΨ_unit, inv_mulVec_of_isUnit hΨ_unit] at hinv
      exact fun p ↦ congrFun hinv p
    refine ⟨?_, fun p ↦ ?_⟩
    · ext i j; simp only [transpose_apply, extendSet, of_apply, F_vec]
      by_cases hij : (i, j) ∈ S_set
      · simp only [hij, hSsymm i j hij, ↓reduceDIte]; exact hw_swap ⟨(i, j), hij⟩
      · have hji : (j, i) ∉ S_set := fun h ↦ hij (hSsymm j i h); simp [hij, hji]
    · have hrem_norm : entryMaxNorm R_rem ≤ (3 / 2 : ℝ) * (d : ℝ) * r ^ 2 * κ_R ^ 3 :=
        (entryMaxNorm_inv_add_sub_le hΘs hv.1 (support_row_finset S_set hdeg (hextend_supp v))
          (hbound_C v hv)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (entryMaxNorm_nonneg Δ) (hnorm_of_C v hv) 2) (by positivity))
            (pow_nonneg hκR_pos.le 3))
      have hden : 0 < 3 * (d : ℝ) * κ_Ψ * κ_R ^ 3 := by positivity
      have hmul1 : 3 * (d : ℝ) * κ_Ψ * κ_R ^ 3 * r ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left (hr.trans (min_le_left _ _)) hden.le
        rwa [mul_inv_cancel₀ hden.ne'] at h1
      have hr_half : κ_Ψ * ((3 / 2 : ℝ) * (d : ℝ) * r ^ 2 * κ_R ^ 3) ≤ r / 2 := by
        have hmul2 := mul_le_mul_of_nonneg_right hmul1 hr_nn
        linarith [show κ_Ψ * ((3 / 2 : ℝ) * (d : ℝ) * r ^ 2 * κ_R ^ 3) =
          (3 * (d : ℝ) * κ_Ψ * κ_R ^ 3 * r * r) / 2 by ring]
      change |w p| ≤ r
      calc |w p| ≤ κ_Ψ * (entryMaxNorm R_rem + entryMaxNorm W) :=
            abs_mulVec_le_maxRowL1Norm_mul Ψ_SS⁻¹ y
              (add_nonneg (entryMaxNorm_nonneg R_rem) (entryMaxNorm_nonneg W))
              (fun q ↦ (abs_sub _ _).trans (add_le_add
                (abs_entry_le_entryMaxNorm R_rem q.1.1 q.1.2)
                (abs_entry_le_entryMaxNorm W q.1.1 q.1.2))) p
        _ ≤ κ_Ψ * ((3 / 2 : ℝ) * (d : ℝ) * r ^ 2 * κ_R ^ 3) + r / 2 := by
            rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_left hrem_norm hκΨ_pos.le)
              ((mul_le_mul_of_nonneg_left hW_norm hκΨ_pos.le).trans_eq (by dsimp [r]; ring))
        _ ≤ r := by linarith
  have hF_cont : ContinuousOn F_vec C_vec := by
    have hinv_cont : ContinuousOn (fun v : ↥S_set → ℝ ↦ (Θs + extendSet v)⁻¹) C_vec := by
      rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
      have hAdd_cont : Continuous fun x : ↥C_vec ↦ Θs + extendSet x.1 :=
        continuous_const.add (hext_cont.comp continuous_subtype_val)
      exact fun ⟨v, hv⟩ ↦ ContinuousAt.matrix_inv hAdd_cont.continuousAt (hC_pd v hv).det_pos.ne'
    have hrem_cont : ContinuousOn (fun v : ↥S_set → ℝ ↦
        (Θs + extendSet v)⁻¹ - R + R * extendSet v * R - W) C_vec :=
      ((hinv_cont.sub continuousOn_const).add
        ((continuous_const.mul hext_cont).mul continuous_const).continuousOn).sub continuousOn_const
    have hlin_cont : Continuous (fun M : Matrix ι ι ℝ ↦ Ψ_SS⁻¹ *ᵥ restrictSet M) := by
      dsimp [mulVec, dotProduct, restrictSet]; fun_prop
    exact hlin_cont.comp_continuousOn hrem_cont
  obtain ⟨vb, hvb_mem, hvb_fix⟩ := TauCeti.brouwerFixedPoint_compactConvex_continuousOn hC_comp
    hC_conv ⟨0, ⟨by ext i j; simp [extendSet], fun _ ↦ by simp [hr_nn]⟩⟩ hF_cont hF_maps
  let Δb := extendSet vb; let Θb := Θs + Δb
  have hfix_mul : Ψ_SS *ᵥ vb = restrictSet ((Θb⁻¹ - R + R * Δb * R) - W) := by
    have h1 := congrArg (fun u ↦ Ψ_SS *ᵥ u) hvb_fix.symm
    dsimp [F_vec, Δb, Θb] at h1; rwa [mulVec_inv_of_isUnit hΨ_unit] at h1
  have hΨ_vb : Ψ_SS *ᵥ vb = restrictSet (R * Δb * R) := by
    ext p; rw [show vb = restrictSet Δb by ext q; simp [restrictSet, Δb, extendSet, q.2]]
    exact kronecker_submatrix_mulVec_of_supp hR_symm S_set (hextend_supp vb) Subtype.val p
  have hΘb_eq_Θt : Θb = Θt := eq_of_posDef_inv_eq_on_support S_set (hC_pd vb hvb_mem) hΘt_pd
    (fun i j hij ↦ by simp [Θb, Δb, hΘs_supp i j hij, hextend_supp vb i j hij]) hΘt_supp
    fun p hp ↦ by
      have h1 := congrFun (hΨ_vb.symm.trans hfix_mul) ⟨p, hp⟩; have h2 := hkkt p hp
      simp only [restrictSet, Matrix.sub_apply, Matrix.add_apply, W, Matrix.smul_apply,
        smul_eq_mul] at h1 h2; linarith
  rw [show Θt - Θs = Δb by simp [← hΘb_eq_Θt, Θb]]; exact hnorm_of_C vb hvb_mem

/-- **Strict dual feasibility under mutual incoherence**: if `maxRowL1Norm (Ψ_{S^c, S} * Ψ_{S, S}⁻¹)
≤ 1 - η` (`0 < η`), `Θt.PosDef` is supported on `S_set` and solves the restricted KKT equation with
symmetric subgradient `Zt_S`, and both `entryMaxNorm (Sh - Θs⁻¹) ≤ γ * η / 8` and
`entryMaxNorm ((Θt⁻¹ - Θs⁻¹) + Θs⁻¹ * (Θt - Θs) * Θs⁻¹) ≤ γ * η / 8`, then extending `Zt` off
`S_set` by `Zt e = -γ⁻¹ * (Sh - Θt⁻¹) e` yields `|Zt i j| ≤ 1 - η / 2 < 1` for `(i, j) ∉ S_set`,
so `Θt` strictly minimizes `graphicalLassoObj Sh γ` over all positive-definite matrices. -/
theorem graphicalLasso_primalDual_strictDualFeasible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_set : Finset (ι × ι)) (hSsymm : ∀ i j, (i, j) ∈ S_set → (j, i) ∈ S_set)
    {Θs Sh Θt Zt_S : Matrix ι ι ℝ} {γ η : ℝ} (hγ : 0 < γ) (hη_pos : 0 < η)
    (hΘs : Θs.PosDef) (hΘs_supp : ∀ i j, (i, j) ∉ S_set → Θs i j = 0)
    (hSh : Sh.IsSymm) (hΘt_pd : Θt.PosDef) (hΘt_supp : ∀ i j, (i, j) ∉ S_set → Θt i j = 0)
    (hZ_symm : Zt_S.IsSymm) (hZ_sub : IsGraphicalLassoSubgrad Zt_S Θt)
    (hkkt : ∀ p ∈ S_set, (Sh - Θt⁻¹ + γ • Zt_S) p.1 p.2 = 0)
    (hinc : maxRowL1Norm
      (((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix (Subtype.val : ↥S_setᶜ → ι × ι) (Subtype.val : ↥S_set → ι × ι)) *
        ((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix (Subtype.val : ↥S_set → ι × ι)
          (Subtype.val : ↥S_set → ι × ι))⁻¹) ≤ 1 - η)
    (hW_err : entryMaxNorm (Sh - Θs⁻¹) ≤ γ * η / 8)
    (hrem_err : entryMaxNorm (Θt⁻¹ - Θs⁻¹ + Θs⁻¹ * (Θt - Θs) * Θs⁻¹) ≤ γ * η / 8) :
    ∃ Zt : Matrix ι ι ℝ, Zt.IsSymm ∧ IsGraphicalLassoSubgrad Zt Θt ∧
      (∀ i j, (i, j) ∉ S_set → |Zt i j| ≤ 1 - η / 2) ∧ Sh - Θt⁻¹ + γ • Zt = 0 ∧
      ∀ Θ : Matrix ι ι ℝ, Θ.PosDef → Θ ≠ Θt →
        graphicalLassoObj Sh γ Θt < graphicalLassoObj Sh γ Θ := by
  let R := Θs⁻¹; let Δ := Θt - Θs; let R_rem := Θt⁻¹ - R + R * Δ * R
  let W := Sh - R; let U := R_rem - W; let Ψ := R ⊗ₖ R
  let Ψ_SS := Ψ.submatrix (Subtype.val : ↥S_set → ι × ι) (Subtype.val : ↥S_set → ι × ι)
  let Ψ_ScS := Ψ.submatrix (Subtype.val : ↥S_setᶜ → ι × ι) (Subtype.val : ↥S_set → ι × ι)
  let Γ_mat := Ψ_ScS * Ψ_SS⁻¹
  have hΨ_unit := isUnit_kronecker_submatrix hΘs.inv S_set; have hR_symm := isSymm_inv hΘs
  have hΔ_supp : ∀ i j, (i, j) ∉ S_set → Δ i j = 0 := fun i j hij ↦ by
    simp [Δ, hΘt_supp i j hij, hΘs_supp i j hij]
  have hU_norm : entryMaxNorm U ≤ γ * η / 4 :=
    (entryMaxNorm_sub_le _ _).trans ((add_le_add hrem_err hW_err).trans_eq (by ring))
  let restrictS : Matrix ι ι ℝ → (↥S_set → ℝ) := fun M p ↦ M p.1.1 p.1.2
  have hSc_expand : Ψ_ScS *ᵥ restrictS Δ =
      Γ_mat *ᵥ restrictS U - γ • (Γ_mat *ᵥ restrictS Zt_S) := by
    have hkkt_S : Ψ_SS *ᵥ restrictS Δ = restrictS U - γ • restrictS Zt_S := by
      ext p; have h1 := hkkt p.1 p.2
      have h2 := kronecker_submatrix_mulVec_of_supp hR_symm S_set hΔ_supp Subtype.val p
      simp only [restrictS, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, U, R_rem, W,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply] at h1 h2 ⊢; linarith
    have hΔ_S : restrictS Δ = Ψ_SS⁻¹ *ᵥ (restrictS U - γ • restrictS Zt_S) := by
      have h := congrArg (fun v ↦ Ψ_SS⁻¹ *ᵥ v) hkkt_S
      rwa [inv_mulVec_of_isUnit hΨ_unit] at h
    rw [hΔ_S]; simp only [Γ_mat, mulVec_mulVec, mulVec_sub, mulVec_smul]
  let Zt : Matrix ι ι ℝ := Matrix.of fun i j ↦
    if (i, j) ∈ S_set then Zt_S i j else -γ⁻¹ * (Sh - Θt⁻¹) i j
  have hZt_off_bound : ∀ i j, (i, j) ∉ S_set → |Zt i j| ≤ 1 - η / 2 := fun i j hij ↦ by
    let e : ↥S_setᶜ := ⟨(i, j), Finset.mem_compl.mpr hij⟩
    have hform : Zt i j =
        -γ⁻¹ * ((Γ_mat *ᵥ restrictS U) e - U i j) + (Γ_mat *ᵥ restrictS Zt_S) e := by
      have h1 := (kronecker_submatrix_mulVec_of_supp hR_symm S_set hΔ_supp Subtype.val e).symm.trans
        (congrFun hSc_expand e)
      simp only [Zt, of_apply, hij, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        U, R_rem, W] at h1 ⊢
      have hdiff : (Sh - Θt⁻¹) i j = (R * Δ * R) i j -
          ((Θt⁻¹ - R + R * Δ * R) i j - (Sh - R) i j) := by
        simp only [Matrix.sub_apply, Matrix.add_apply]; ring
      rw [hdiff, h1]; simp only [Matrix.sub_apply]; field_simp [hγ.ne']; ring
    have hΓU : |(Γ_mat *ᵥ restrictS U) e| ≤ (1 - η) * (γ * η / 4) :=
      (abs_mulVec_le_maxRowL1Norm_mul Γ_mat (restrictS U) (by positivity)
        (fun p ↦ (abs_entry_le_entryMaxNorm U p.1.1 p.1.2).trans hU_norm) e).trans
        (mul_le_mul_of_nonneg_right hinc (by positivity))
    have hΓZ : |(Γ_mat *ᵥ restrictS Zt_S) e| ≤ 1 - η :=
      (abs_mulVec_le_maxRowL1Norm_mul Γ_mat (restrictS Zt_S) zero_le_one
        (fun p ↦ (abs_entry_le_entryMaxNorm Zt_S p.1.1 p.1.2).trans hZ_sub.entryMaxNorm_le_one)
        e).trans ((mul_one _).trans_le hinc)
    have hsub_u : |(Γ_mat *ᵥ restrictS U) e - U i j| ≤ (2 - η) * (γ * η / 4) :=
      ((abs_sub _ _).trans
        (add_le_add hΓU ((abs_entry_le_entryMaxNorm U i j).trans hU_norm))).trans_eq (by ring)
    have hterm1 : |-γ⁻¹ * ((Γ_mat *ᵥ restrictS U) e - U i j)| ≤ η / 2 := by
      have hub2 : (2 - η) * (γ * η / 4) ≤ 2 * (γ * η / 4) := by
        nlinarith [show 0 ≤ γ * η / 4 by positivity]
      rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hγ)]
      exact (mul_le_mul_of_nonneg_left (hsub_u.trans hub2) (inv_nonneg.mpr hγ.le)).trans_eq
        (by field_simp [hγ.ne']; ring)
    exact (congrArg abs hform).trans_le ((abs_add_le _ _).trans
      ((add_le_add hterm1 hΓZ).trans_eq (by ring)))
  have hZt_symm : Zt.IsSymm := by
    ext i j; simp only [transpose_apply, Zt, of_apply]
    by_cases hij : (i, j) ∈ S_set
    · simp [hij, hSsymm i j hij, hZ_symm.apply i j]
    · simp [hij, show (j, i) ∉ S_set from fun h ↦ hij (hSsymm j i h), hSh.apply i j,
        (isSymm_inv hΘt_pd).apply i j]
  have hZt_sub : IsGraphicalLassoSubgrad Zt Θt := by
    rw [isGraphicalLassoSubgrad_iff]; rw [isGraphicalLassoSubgrad_iff] at hZ_sub
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij hval ↦ ?_⟩
    · simp only [Zt, of_apply]; split_ifs with hmem
      · exact hZ_sub.1 i
      · exact False.elim (lt_irrefl 0 (by simpa [hΘt_supp i i hmem] using hΘt_pd.diag_pos (i := i)))
    · by_cases hmem : (i, j) ∈ S_set
      · simpa only [Zt, of_apply, hmem, ↓reduceIte] using hZ_sub.2.1 i j hij
      · exact (hZt_off_bound i j hmem).trans (by linarith : 1 - η / 2 ≤ 1)
    · have hmem : (i, j) ∈ S_set := by by_contra hnot; exact hval (hΘt_supp i j hnot)
      simp only [Zt, of_apply, hmem, ↓reduceIte]; exact hZ_sub.2.2 i j hij hval
  have hkkt_all : Sh - Θt⁻¹ + γ • Zt = 0 := by
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Zt,
      of_apply, Matrix.zero_apply]
    by_cases hij : (i, j) ∈ S_set
    · simp only [hij, ↓reduceIte]; exact hkkt (i, j) hij
    · simp only [hij, ↓reduceIte]; field_simp [hγ.ne']; ring
  exact ⟨Zt, hZt_symm, hZt_sub, hZt_off_bound, hkkt_all,
    isMinOn_graphicalLassoObj_of_kkt hγ.le hΘt_pd hZt_symm hZt_sub hkkt_all⟩

/-- **Primal-dual recovery for restricted KKT solutions**: combines the Brouwer deviation bound,
inverse Taylor remainder bound, and strict dual feasibility to show `Θt` is the strict unique
global Graphical Lasso minimizer, obeys `entryMaxNorm (Θt - Θs) ≤ r`, vanishes outside `S_set`,
and recovers the exact signed off-diagonal support when `r < |Θs j k|` on active edges. -/
theorem graphicalLasso_primalDual_recovery {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S_set : Finset (ι × ι)) (hSsymm : ∀ i j, (i, j) ∈ S_set → (j, i) ∈ S_set)
    (hSdiag : ∀ i : ι, (i, i) ∈ S_set) {Θs Sh Θt Zt_S : Matrix ι ι ℝ} {γ η : ℝ} (hγ : 0 < γ)
    (hη_pos : 0 < η) (hΘs : Θs.PosDef) (hΘs_supp : ∀ i j, (i, j) ∉ S_set → Θs i j = 0)
    (hSh : Sh.IsSymm) {d : ℕ}
    (hdeg : ∀ i : ι, (Finset.univ.filter fun j : ι ↦ (i, j) ∈ S_set).card ≤ d)
    (hΘt_pd : Θt.PosDef) (hΘt_supp : ∀ i j, (i, j) ∉ S_set → Θt i j = 0)
    (hZ_symm : Zt_S.IsSymm) (hZ_sub : IsGraphicalLassoSubgrad Zt_S Θt)
    (hkkt : ∀ p ∈ S_set, (Sh - Θt⁻¹ + γ • Zt_S) p.1 p.2 = 0)
    (hinc : maxRowL1Norm
      (((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix (Subtype.val : ↥S_setᶜ → ι × ι) (Subtype.val : ↥S_set → ι × ι)) *
        ((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix (Subtype.val : ↥S_set → ι × ι)
          (Subtype.val : ↥S_set → ι × ι))⁻¹) ≤ 1 - η)
    (hW_err : entryMaxNorm (Sh - Θs⁻¹) ≤ γ * η / 8)
    (hr : 2 * maxRowL1Norm (((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix (Subtype.val : ↥S_set → ι × ι)
        (Subtype.val : ↥S_set → ι × ι))⁻¹) * (entryMaxNorm (Sh - Θs⁻¹) + γ) ≤
      min ((3 * (d : ℝ) * maxRowL1Norm (((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix
          (Subtype.val : ↥S_set → ι × ι) (Subtype.val : ↥S_set → ι × ι))⁻¹) *
          maxRowL1Norm Θs⁻¹ ^ 3)⁻¹)
        ((3 * (d : ℝ) * maxRowL1Norm Θs⁻¹)⁻¹))
    (hrem_quad : 6 * (d : ℝ) * maxRowL1Norm (((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix
        (Subtype.val : ↥S_set → ι × ι) (Subtype.val : ↥S_set → ι × ι))⁻¹) ^ 2 *
      maxRowL1Norm Θs⁻¹ ^ 3 * (entryMaxNorm (Sh - Θs⁻¹) + γ) ^ 2 ≤ γ * η / 8) :
    (∀ Θ : Matrix ι ι ℝ, Θ.PosDef → Θ ≠ Θt →
      graphicalLassoObj Sh γ Θt < graphicalLassoObj Sh γ Θ) ∧
    (∀ i j, (i, j) ∉ S_set → Θt i j = 0) ∧
    entryMaxNorm (Θt - Θs) ≤
      2 * maxRowL1Norm (((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix (Subtype.val : ↥S_set → ι × ι)
        (Subtype.val : ↥S_set → ι × ι))⁻¹) * (entryMaxNorm (Sh - Θs⁻¹) + γ) ∧
    ((∀ i j, (i, j) ∈ S_set → i ≠ j → Θs i j ≠ 0) →
      (∀ j k, j ≠ k → Θs j k ≠ 0 →
        2 * maxRowL1Norm (((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix (Subtype.val : ↥S_set → ι × ι)
          (Subtype.val : ↥S_set → ι × ι))⁻¹) * (entryMaxNorm (Sh - Θs⁻¹) + γ) < |Θs j k|) →
      ∀ j k, j ≠ k →
        (Θt j k ≠ 0 ↔ Θs j k ≠ 0) ∧ (0 < Θt j k ↔ 0 < Θs j k) ∧ (Θt j k < 0 ↔ Θs j k < 0)) := by
  let R := Θs⁻¹; let κ_R := maxRowL1Norm R
  let κ_Ψ := maxRowL1Norm (((R ⊗ₖ R).submatrix (Subtype.val : ↥S_set → ι × ι)
    (Subtype.val : ↥S_set → ι × ι))⁻¹)
  let r := 2 * κ_Ψ * (entryMaxNorm (Sh - R) + γ)
  have hdev : entryMaxNorm (Θt - Θs) ≤ r := entryMaxNorm_restricted_sub_le_of_kkt S_set hSsymm
    hSdiag hγ.le hΘs hΘs_supp hdeg hΘt_pd hΘt_supp hZ_sub.entryMaxNorm_le_one hkkt hr
  have hrem_err : entryMaxNorm (Θt⁻¹ - R + R * (Θt - Θs) * R) ≤ γ * η / 8 := by
    by_cases hι : IsEmpty ι
    · rw [Subsingleton.elim (Θt⁻¹ - R + R * (Θt - Θs) * R) 0, entryMaxNorm_zero]; positivity
    let _ : Nonempty ι := not_isEmpty_iff.mp hι; obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr
      (lt_of_lt_of_le (Finset.card_pos.mpr ⟨i₀, by simp [hSdiag i₀]⟩) (hdeg i₀))
    have hκR_pos : 0 < κ_R := maxRowL1Norm_pos_of_posDef hΘs.inv
    have h5 := entryMaxNorm_inv_add_sub_le hΘs
      ((isSymm_of_posDef hΘt_pd).sub (isSymm_of_posDef hΘs))
      (support_row_finset S_set hdeg fun i j hij ↦ by simp [hΘt_supp i j hij, hΘs_supp i j hij])
      ((mul_le_mul_of_nonneg_left (hdev.trans (hr.trans (min_le_right _ _))) hd_pos.le).trans_eq
        (by field_simp [hd_pos.ne', hκR_pos.ne']))
    rw [add_sub_cancel Θs Θt] at h5
    exact h5.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (entryMaxNorm_nonneg _) hdev 2) (by positivity))
      (pow_nonneg (maxRowL1Norm_nonneg R) 3)).trans ((by dsimp [r]; ring :
        (3 / 2 : ℝ) * (d : ℝ) * r ^ 2 * κ_R ^ 3 =
          6 * (d : ℝ) * κ_Ψ ^ 2 * κ_R ^ 3 * (entryMaxNorm (Sh - R) + γ) ^ 2).le.trans hrem_quad))
  obtain ⟨_, _, _, _, _, hmin⟩ := graphicalLasso_primalDual_strictDualFeasible S_set hSsymm
    hγ hη_pos hΘs hΘs_supp hSh hΘt_pd hΘt_supp hZ_symm hZ_sub hkkt hinc hW_err hrem_err
  refine ⟨hmin, hΘt_supp, hdev, fun hS_exact hmin_sig j k hjk ↦ ?_⟩
  by_cases h0 : Θs j k = 0
  · simp [h0, hΘt_supp j k (fun hmem ↦ hS_exact j k hmem hjk h0)]
  · have hlt_pair := abs_lt.mp (lt_of_le_of_lt
      ((abs_entry_le_entryMaxNorm (Θt - Θs) j k).trans hdev) (hmin_sig j k hjk h0))
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · rw [abs_of_neg hneg, Matrix.sub_apply] at hlt_pair; have ht_neg : Θt j k < 0 := by linarith
      exact ⟨iff_of_true ht_neg.ne h0, iff_of_false ht_neg.not_gt hneg.not_gt,
        iff_of_true ht_neg hneg⟩
    · rw [abs_of_pos hpos, Matrix.sub_apply] at hlt_pair; have ht_pos : 0 < Θt j k := by linarith
      exact ⟨iff_of_true ht_pos.ne' h0, iff_of_true ht_pos hpos,
        iff_of_false (not_lt.mpr ht_pos.le) (not_lt.mpr hpos.le)⟩

/-- **End-to-end Graphical Lasso non-asymptotic consistency and exact support recovery**:
given `Θs.PosDef` with support `S_set := {(i, j) | i = j ∨ Θs i j ≠ 0}` of row degree `≤ d`,
`Sh.PosSemidef` (`∀ i, 0 < Sh i i`), and `γ, η > 0` satisfying mutual incoherence,
`entryMaxNorm (Sh - Θs⁻¹) ≤ γ * η / 8`, and the linear/quadratic radius bounds, the global
Graphical Lasso problem has a unique minimizer `Θh.PosDef` vanishing outside `S_set` with
`entryMaxNorm (Θh - Θs) ≤ r` and exact signed off-diagonal support recovery when `r < |Θs j k|`. -/
theorem graphicalLasso_consistency_and_support_recovery {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Θs Sh : Matrix ι ι ℝ} {γ η : ℝ} (hγ : 0 < γ) (hη_pos : 0 < η)
    (hΘs : Θs.PosDef) (hSh_psd : Sh.PosSemidef) (hSh_diag : ∀ i : ι, 0 < Sh i i) {d : ℕ}
    (hdeg : ∀ i : ι, (Finset.univ.filter fun j : ι ↦
      (i, j) ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 = p.2 ∨ Θs p.1 p.2 ≠ 0)).card ≤ d)
    (hinc : let S_set := Finset.univ.filter (fun p : ι × ι ↦ p.1 = p.2 ∨ Θs p.1 p.2 ≠ 0)
      maxRowL1Norm
        (((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix (Subtype.val : ↥S_setᶜ → ι × ι) (Subtype.val : ↥S_set → ι × ι)) *
          ((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix (Subtype.val : ↥S_set → ι × ι)
            (Subtype.val : ↥S_set → ι × ι))⁻¹) ≤ 1 - η)
    (hW_err : entryMaxNorm (Sh - Θs⁻¹) ≤ γ * η / 8)
    (hr : let S_set := Finset.univ.filter (fun p : ι × ι ↦ p.1 = p.2 ∨ Θs p.1 p.2 ≠ 0)
      2 * maxRowL1Norm (((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix (Subtype.val : ↥S_set → ι × ι)
          (Subtype.val : ↥S_set → ι × ι))⁻¹) * (entryMaxNorm (Sh - Θs⁻¹) + γ) ≤
        min ((3 * (d : ℝ) * maxRowL1Norm (((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix
            (Subtype.val : ↥S_set → ι × ι) (Subtype.val : ↥S_set → ι × ι))⁻¹) *
            maxRowL1Norm Θs⁻¹ ^ 3)⁻¹)
          ((3 * (d : ℝ) * maxRowL1Norm Θs⁻¹)⁻¹))
    (hrem_quad : let S_set := Finset.univ.filter (fun p : ι × ι ↦ p.1 = p.2 ∨ Θs p.1 p.2 ≠ 0)
      6 * (d : ℝ) * maxRowL1Norm (((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix (Subtype.val : ↥S_set → ι × ι)
          (Subtype.val : ↥S_set → ι × ι))⁻¹) ^ 2 *
        maxRowL1Norm Θs⁻¹ ^ 3 * (entryMaxNorm (Sh - Θs⁻¹) + γ) ^ 2 ≤ γ * η / 8) :
    let S_set := Finset.univ.filter (fun p : ι × ι ↦ p.1 = p.2 ∨ Θs p.1 p.2 ≠ 0)
    ∃! Θh : Matrix ι ι ℝ, Θh.PosDef ∧
      (∀ Θ : Matrix ι ι ℝ, Θ.PosDef → graphicalLassoObj Sh γ Θh ≤ graphicalLassoObj Sh γ Θ) ∧
      (∀ i j, (i, j) ∉ S_set → Θh i j = 0) ∧
      entryMaxNorm (Θh - Θs) ≤
        2 * maxRowL1Norm (((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix (Subtype.val : ↥S_set → ι × ι)
          (Subtype.val : ↥S_set → ι × ι))⁻¹) * (entryMaxNorm (Sh - Θs⁻¹) + γ) ∧
      ((∀ j k, j ≠ k → Θs j k ≠ 0 →
          2 * maxRowL1Norm (((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix (Subtype.val : ↥S_set → ι × ι)
            (Subtype.val : ↥S_set → ι × ι))⁻¹) * (entryMaxNorm (Sh - Θs⁻¹) + γ) < |Θs j k|) →
        (∀ j k, j ≠ k →
          (Θh j k ≠ 0 ↔ Θs j k ≠ 0) ∧ (0 < Θh j k ↔ 0 < Θs j k) ∧ (Θh j k < 0 ↔ Θs j k < 0))) := by
  intro S_set
  have hSsymm : ∀ i j, (i, j) ∈ S_set → (j, i) ∈ S_set := fun i j hij ↦ by
    simp only [S_set, Finset.mem_filter, Finset.mem_univ, true_and] at hij ⊢
    exact hij.elim (fun h ↦ Or.inl h.symm)
      (fun h ↦ Or.inr (by rwa [(isSymm_of_posDef hΘs).apply i j]))
  have hSdiag : ∀ i : ι, (i, i) ∈ S_set := fun i ↦ by simp [S_set]
  have hΘs_supp : ∀ i j, (i, j) ∉ S_set → Θs i j = 0 := fun i j hij ↦ by
    simp only [S_set, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_ne_iff] at hij
    exact hij.2
  obtain ⟨Θt, ⟨hΘt_supp, hΘt_pd, hΘt_min⟩, _⟩ :=
    existsUnique_isMinOn_graphicalLassoObj_restricted S_set hSdiag hSh_psd hSh_diag hγ
  have hSh_symm : Sh.IsSymm := isHermitian_iff_isSymm.mp hSh_psd.isHermitian
  obtain ⟨Zt_S, hZ_symm, _, hZ_sub, hkkt⟩ :=
    exists_kkt_of_isMinOn_graphicalLassoObj_restricted S_set hSsymm hSdiag hSh_symm hγ.le
      hΘt_pd hΘt_supp hΘt_min
  obtain ⟨hstrict, _, hdev, hsupp_rec⟩ :=
    graphicalLasso_primalDual_recovery S_set hSsymm hSdiag hγ hη_pos hΘs hΘs_supp hSh_symm hdeg
      hΘt_pd hΘt_supp hZ_symm hZ_sub hkkt hinc hW_err hr hrem_quad
  refine ⟨Θt, ⟨hΘt_pd, fun Θ hΘ ↦ ?_, hΘt_supp, hdev, hsupp_rec fun i j hij hne ↦ by
    simp only [S_set, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    exact hij.resolve_left hne⟩, fun Θ ⟨hΘ_pd, hΘ_min, _, _, _⟩ ↦ by
      by_contra hne; exact lt_irrefl _ ((hstrict Θ hΘ_pd hne).trans_le (hΘ_min Θt hΘt_pd))⟩
  by_cases heq : Θ = Θt
  · subst heq; exact le_rfl
  · exact (hstrict Θ hΘ heq).le

end RavikumarPrimalDual

/-! ### 2. Large-Penalty Collapse and Kac–Murdock–Szegő Markov Chains -/

section KacMurdockSzegoChains

/-- **Large-penalty collapse on correlation matrices**: for any finite index type `ι`, any
symmetric correlation matrix `Sh : Matrix ι ι ℝ` (`∀ i, Sh i i = 1`, `∀ i j, i ≠ j → |Sh i j| ≤ 1`),
and penalty `1 ≤ γ`, the identity matrix `1` strictly minimizes `graphicalLassoObj Sh γ` over the
positive-definite cone, so `1` is the unique global Graphical Lasso minimizer. -/
theorem graphicalLassoObj_corr_large_penalty {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Sh : Matrix ι ι ℝ} (hSymm : Sh.IsSymm) (hDiag : ∀ i : ι, Sh i i = 1)
    (hCorr : ∀ i j : ι, i ≠ j → |Sh i j| ≤ 1) {γ : ℝ} (hγ : 1 ≤ γ) :
    (∀ Θ : Matrix ι ι ℝ, Θ.PosDef → Θ ≠ 1 →
      graphicalLassoObj Sh γ 1 < graphicalLassoObj Sh γ Θ) ∧
    ∃! Θh : Matrix ι ι ℝ, Θh.PosDef ∧
      ∀ Θ : Matrix ι ι ℝ, Θ.PosDef →
        graphicalLassoObj Sh γ Θh ≤ graphicalLassoObj Sh γ Θ := by
  have hstrict := isMinOn_graphicalLassoObj_one_of_offDiag_le hSymm hDiag
    (zero_le_one.trans hγ) (fun i j hij ↦ (hCorr i j hij).trans hγ)
  refine ⟨hstrict, ⟨1, ⟨PosDef.one, fun Θ hΘ ↦ ?_⟩, fun Θ ⟨hΘ_pd, hΘ_min⟩ ↦ ?_⟩⟩
  · by_cases heq : Θ = 1
    · subst heq; exact le_rfl
    · exact (hstrict Θ hΘ heq).le
  · by_contra hne; exact lt_irrefl _ ((hstrict Θ hΘ_pd hne).trans_le (hΘ_min 1 PosDef.one))

/-- **Large-penalty collapse on Kac–Murdock–Szegő `AR(1)` chains**: for every `2 ≤ n`, `|ρ| < 1`,
and `1 ≤ γ`, `kacMurdockSzego n ρ` is positive definite with exact tridiagonal inverse entries
`-ρ * (1 - ρ ^ 2)⁻¹` on adjacent pairs and `0` for `1 < Nat.dist i.1 j.1`, yet `1` strictly
minimizes `graphicalLassoObj (kacMurdockSzego n ρ) γ` over all positive-definite matrices, losing
all active off-diagonal edges whenever `ρ ≠ 0`. -/
theorem kacMurdockSzego_large_penalty_loses_edges {n : ℕ} (hn : 2 ≤ n) {ρ γ : ℝ}
    (hρ : |ρ| < 1) (hγ : 1 ≤ γ) :
    (kacMurdockSzego n ρ).PosDef ∧
      (∀ i j : Fin n, i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 →
        (kacMurdockSzego n ρ)⁻¹ i j = -ρ * (1 - ρ ^ 2)⁻¹) ∧
      (∀ i j : Fin n, 1 < Nat.dist i.1 j.1 → (kacMurdockSzego n ρ)⁻¹ i j = 0) ∧
      (∀ Θ : Matrix (Fin n) (Fin n) ℝ, Θ.PosDef → Θ ≠ 1 →
        graphicalLassoObj (kacMurdockSzego n ρ) γ 1 <
          graphicalLassoObj (kacMurdockSzego n ρ) γ Θ) := by
  have hρ_sq : ρ ^ 2 ≠ 1 := by
    have hsq : ρ ^ 2 < 1 := by nlinarith [abs_lt.mp hρ]
    exact hsq.ne
  have hinv : (kacMurdockSzego n ρ)⁻¹ = (1 - ρ ^ 2)⁻¹ • kacMurdockSzegoInvNum n ρ :=
    kacMurdockSzego_inv hn hρ_sq
  have hpd : (kacMurdockSzego n ρ).PosDef := posDef_kacMurdockSzego n hρ
  have hcorr : ∀ i j : Fin n, i ≠ j → |kacMurdockSzego n ρ i j| ≤ 1 := fun i j _ ↦ by
    rw [kacMurdockSzego_apply, abs_pow]
    exact pow_le_one₀ (abs_nonneg ρ) hρ.le
  refine ⟨hpd, fun i j hij ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · rw [hinv, Matrix.smul_apply, smul_eq_mul, kacMurdockSzegoInvNum_apply_off_one ρ hij]; ring
  · rw [hinv, Matrix.smul_apply, smul_eq_mul, kacMurdockSzegoInvNum_apply_far ρ hij, mul_zero]
  · exact (graphicalLassoObj_corr_large_penalty (isSymm_kacMurdockSzego n ρ)
      (kacMurdockSzego_diag n ρ) hcorr hγ).1

private lemma maxRowL1Norm_kronecker_mul_le {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) :
    maxRowL1Norm (A ⊗ₖ B) ≤ maxRowL1Norm A * maxRowL1Norm B := by
  refine (maxRowL1Norm_le_iff _).mpr
    ⟨mul_nonneg (maxRowL1Norm_nonneg A) (maxRowL1Norm_nonneg B), fun ⟨i₁, i₂⟩ ↦ ?_⟩
  rw [rowL1Norm_def, Fintype.sum_prod_type]
  have hrow : ∀ j₁ : ι, ∑ j₂ : ι, ‖(A ⊗ₖ B) (i₁, i₂) (j₁, j₂)‖ = ‖A i₁ j₁‖ * rowL1Norm B i₂ := by
    intro j₁
    simp only [kroneckerMap_apply, norm_mul, ← Finset.mul_sum, rowL1Norm_def]
  simp_rw [hrow, ← Finset.sum_mul, ← rowL1Norm_def]
  exact mul_le_mul (rowL1Norm_le_maxRowL1Norm A i₁) (rowL1Norm_le_maxRowL1Norm B i₂)
    (rowL1Norm_nonneg B i₂) (maxRowL1Norm_nonneg A)

private lemma kronecker_sub_one_eq {ι : Type*} [DecidableEq ι] (R : Matrix ι ι ℝ) :
    R ⊗ₖ R - 1 =
      (R - 1) ⊗ₖ (R - 1) + ((R - 1) ⊗ₖ (1 : Matrix ι ι ℝ) + (1 : Matrix ι ι ℝ) ⊗ₖ (R - 1)) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, kroneckerMap_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2] <;> ring

private lemma maxRowL1Norm_kronecker_sub_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (R : Matrix ι ι ℝ) :
    maxRowL1Norm (R ⊗ₖ R - 1) ≤ 2 * maxRowL1Norm (R - 1) + maxRowL1Norm (R - 1) ^ 2 := by
  have h1 := maxRowL1Norm_kronecker_mul_le (R - 1) (R - 1)
  have h2 : maxRowL1Norm ((R - 1) ⊗ₖ (1 : Matrix ι ι ℝ)) ≤ maxRowL1Norm (R - 1) :=
    (maxRowL1Norm_kronecker_mul_le (R - 1) 1).trans_eq (by rw [maxRowL1Norm_one, mul_one])
  have h3 : maxRowL1Norm ((1 : Matrix ι ι ℝ) ⊗ₖ (R - 1)) ≤ maxRowL1Norm (R - 1) :=
    (maxRowL1Norm_kronecker_mul_le 1 (R - 1)).trans_eq (by rw [maxRowL1Norm_one, one_mul])
  calc maxRowL1Norm (R ⊗ₖ R - 1)
      = maxRowL1Norm ((R - 1) ⊗ₖ (R - 1) +
          ((R - 1) ⊗ₖ (1 : Matrix ι ι ℝ) + (1 : Matrix ι ι ℝ) ⊗ₖ (R - 1))) := by
        rw [kronecker_sub_one_eq R]
    _ ≤ maxRowL1Norm ((R - 1) ⊗ₖ (R - 1)) +
          maxRowL1Norm ((R - 1) ⊗ₖ (1 : Matrix ι ι ℝ) + (1 : Matrix ι ι ℝ) ⊗ₖ (R - 1)) :=
        maxRowL1Norm_add_le _ _
    _ ≤ maxRowL1Norm (R - 1) * maxRowL1Norm (R - 1) +
          (maxRowL1Norm ((R - 1) ⊗ₖ (1 : Matrix ι ι ℝ)) +
            maxRowL1Norm ((1 : Matrix ι ι ℝ) ⊗ₖ (R - 1))) :=
        add_le_add h1 (maxRowL1Norm_add_le _ _)
    _ ≤ maxRowL1Norm (R - 1) ^ 2 + (maxRowL1Norm (R - 1) + maxRowL1Norm (R - 1)) := by
        rw [sq]; exact add_le_add le_rfl (add_le_add h2 h3)
    _ = 2 * maxRowL1Norm (R - 1) + maxRowL1Norm (R - 1) ^ 2 := by ring

private lemma sum_geom_pow_succ_le (m : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    ∑ t ∈ Finset.range m, a ^ (t + 1) ≤ a / (1 - a) := by
  have hsum : ∑ t ∈ Finset.range m, a ^ (t + 1) = a * ∑ t ∈ Finset.range m, a ^ t := by
    simp only [pow_succ', Finset.mul_sum]
  rw [hsum, geom_sum_eq ha1.ne]
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hpow : 1 - a ^ m ≤ 1 := by linarith [pow_nonneg ha0 m]
  have hfrac : (a ^ m - 1) / (a - 1) = (1 - a ^ m) / (1 - a) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [hfrac, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hpow (inv_nonneg.mpr h1a.le)).trans_eq (one_mul _)) ha0

private lemma rowL1Norm_kacMurdockSzego_sub_one_le (n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1) (i : Fin n) :
    rowL1Norm (kacMurdockSzego n ρ - 1) i ≤ 2 * |ρ| / (1 - |ρ|) := by
  have hsplit : ∑ j : Fin n, ‖(kacMurdockSzego n ρ - 1) i j‖ =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1), |ρ| ^ (i.1 - j.1)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1), |ρ| ^ (j.1 - i.1) := by
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1))
        (Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1)) :=
      Finset.disjoint_filter.mpr fun j _ hj1 hj2 ↦ by omega
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n)) (fun j ↦ j.1 ≠ i.1)
      (fun j ↦ ‖(kacMurdockSzego n ρ - 1) i j‖)]
    have hdiag0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 ≠ i.1),
        ‖(kacMurdockSzego n ρ - 1) i j‖ = 0 := Finset.sum_eq_zero fun j hj ↦ by
      have hji : j = i := Fin.ext (by simpa using hj)
      subst hji; simp
    rw [hdiag0, add_zero]
    have hunion : Finset.univ.filter (fun j : Fin n ↦ j.1 ≠ i.1) =
        Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1) ∪
          Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt : j.1 < i.1 := (Finset.mem_filter.mp hj).2
      have hne : i ≠ j := fun h ↦ by subst h; omega
      simp only [Matrix.sub_apply, kacMurdockSzego_apply, Matrix.one_apply_ne hne, sub_zero,
        Real.norm_eq_abs, abs_pow]
      congr 1; omega
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt : i.1 < j.1 := (Finset.mem_filter.mp hj).2
      have hne : i ≠ j := fun h ↦ by subst h; omega
      simp only [Matrix.sub_apply, kacMurdockSzego_apply, Matrix.one_apply_ne hne, sub_zero,
        Real.norm_eq_abs, abs_pow]
      congr 1; omega
  have hleft : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1), |ρ| ^ (i.1 - j.1) =
      ∑ t ∈ Finset.range i.1, |ρ| ^ (t + 1) := by
    refine Finset.sum_bij (fun j _ ↦ i.1 - j.1 - 1)
      (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                     simp only [Finset.mem_range]; omega)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact Fin.ext (by omega))
      (fun t ht ↦ ⟨⟨i.1 - (t + 1), by simp only [Finset.mem_range] at ht; omega⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; simp at ht; omega,
        by simp only [Finset.mem_range] at ht; dsimp only; omega⟩)
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        congr 1; omega)
  have hright : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.1 < j.1), |ρ| ^ (j.1 - i.1) =
      ∑ t ∈ Finset.range (n - 1 - i.1), |ρ| ^ (t + 1) := by
    refine Finset.sum_bij (fun j _ ↦ j.1 - i.1 - 1)
      (fun j hj ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                     simp only [Finset.mem_range]; omega)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        exact Fin.ext (by omega))
      (fun t ht ↦ ⟨⟨i.1 + t + 1, by simp only [Finset.mem_range] at ht; omega⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; simp at ht; omega,
        by simp only [Finset.mem_range] at ht; dsimp only; omega⟩)
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        congr 1; omega)
  rw [rowL1Norm_def, hsplit, hleft, hright]
  have h1 := sum_geom_pow_succ_le i.1 (abs_nonneg ρ) hρ
  have h2 := sum_geom_pow_succ_le (n - 1 - i.1) (abs_nonneg ρ) hρ
  linarith [show 2 * |ρ| / (1 - |ρ|) = |ρ| / (1 - |ρ|) + |ρ| / (1 - |ρ|) by ring]

private lemma kacMurdockSzego_inv_row_card_le {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ}
    (hρ : |ρ| < 1) (i : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦
      (i, j) ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦
        p.1 = p.2 ∨ (kacMurdockSzego n ρ)⁻¹ p.1 p.2 ≠ 0)).card ≤ 3 := by
  have hρ_sq : ρ ^ 2 ≠ 1 := by
    have hsq : ρ ^ 2 < 1 := by nlinarith [abs_lt.mp hρ]
    exact hsq.ne
  have hinv : (kacMurdockSzego n ρ)⁻¹ = (1 - ρ ^ 2)⁻¹ • kacMurdockSzegoInvNum n ρ :=
    kacMurdockSzego_inv hn hρ_sq
  have hsub : (Finset.univ.filter fun j : Fin n ↦
      (i, j) ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦
        p.1 = p.2 ∨ (kacMurdockSzego n ρ)⁻¹ p.1 p.2 ≠ 0)) ⊆
      ({i, ⟨i.1 - 1, by omega⟩, ⟨min (i.1 + 1) (n - 1), by omega⟩} : Finset (Fin n)) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hclose : i.1 = j.1 ∨ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
      rcases hj with heq | hne
      · exact Or.inl (congrArg Fin.val heq)
      · by_contra hfar
        have hdist : 1 < Nat.dist i.1 j.1 := by rw [Nat.dist]; omega
        apply hne
        rw [hinv, Matrix.smul_apply, smul_eq_mul, kacMurdockSzegoInvNum_apply_far ρ hdist, mul_zero]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hclose with h0 | h1 | h2
    · exact Or.inl (Fin.ext h0.symm)
    · right; right; exact Fin.ext (by dsimp only; omega)
    · right; left; exact Fin.ext (by dsimp only; omega)
  exact (Finset.card_le_card hsub).trans (Finset.card_le_three)

/-- **Non-asymptotic support recovery on Kac–Murdock–Szegő `AR(1)` chains**: for every `2 ≤ n`,
`ρ ≠ 0` with `|ρ| ≤ 1 / 32`, `0 < γ ≤ min (1 / 600) (|ρ| / 3)`, and any positive-semidefinite
`Sh` with strictly positive diagonal satisfying
`entryMaxNorm (Sh - kacMurdockSzego n ρ) ≤ 5 * γ / 48`, the Graphical Lasso objective admits a
unique global minimizer `Θh.PosDef` obeying
`entryMaxNorm (Θh - (kacMurdockSzego n ρ)⁻¹) ≤ (7 / 3) * (entryMaxNorm (Sh - K) + γ)` (with
`K := kacMurdockSzego n ρ`), exact tridiagonal off-diagonal support recovery, and exact sign
preservation. -/
theorem kacMurdockSzego_support_recovery {n : ℕ} (hn : 2 ≤ n) {ρ γ : ℝ}
    {Sh : Matrix (Fin n) (Fin n) ℝ} (hρ_ne : ρ ≠ 0) (hρ_bound : |ρ| ≤ 1 / 32)
    (hγ_pos : 0 < γ) (hγ_ub : γ ≤ min (1 / 600) (|ρ| / 3))
    (hSh_psd : Sh.PosSemidef) (hSh_diag : ∀ i : Fin n, 0 < Sh i i)
    (hSh_err : entryMaxNorm (Sh - kacMurdockSzego n ρ) ≤ 5 * γ / 48) :
    ∃! Θh : Matrix (Fin n) (Fin n) ℝ, Θh.PosDef ∧
      (∀ Θ : Matrix (Fin n) (Fin n) ℝ, Θ.PosDef →
        graphicalLassoObj Sh γ Θh ≤ graphicalLassoObj Sh γ Θ) ∧
      entryMaxNorm (Θh - (kacMurdockSzego n ρ)⁻¹) ≤
        (7 / 3 : ℝ) * (entryMaxNorm (Sh - kacMurdockSzego n ρ) + γ) ∧
      ∀ j k : Fin n, j ≠ k →
        ((Θh j k ≠ 0 ↔ j.1 + 1 = k.1 ∨ k.1 + 1 = j.1) ∧
          (0 < Θh j k ↔ 0 < (kacMurdockSzego n ρ)⁻¹ j k) ∧
          (Θh j k < 0 ↔ (kacMurdockSzego n ρ)⁻¹ j k < 0)) := by
  have hρ_lt : |ρ| < 1 := hρ_bound.trans_lt (by norm_num)
  have hρ_sq : ρ ^ 2 ≠ 1 := by
    have hsq : ρ ^ 2 < 1 := by nlinarith [abs_lt.mp hρ_lt]
    exact hsq.ne
  let R := kacMurdockSzego n ρ
  let Θs := R⁻¹
  have hR_pd : R.PosDef := posDef_kacMurdockSzego n hρ_lt
  have hΘs_pd : Θs.PosDef := hR_pd.inv
  have hΘs_inv : Θs⁻¹ = R := Matrix.inv_eq_left_inv
    (Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR_pd.isUnit))
  have hR_sub_one : maxRowL1Norm (R - 1) ≤ 1 / 15 := by
    refine (maxRowL1Norm_le_iff (R - 1)).mpr ⟨by norm_num, fun i ↦ ?_⟩
    have h1 := rowL1Norm_kacMurdockSzego_sub_one_le n hρ_lt i
    have hden : (31 / 32 : ℝ) ≤ 1 - |ρ| := by linarith
    have hnum : 2 * |ρ| ≤ 2 * (1 / 32 : ℝ) := by linarith
    have hdiv : 2 * |ρ| / (1 - |ρ|) ≤ (2 * (1 / 32 : ℝ)) / (31 / 32 : ℝ) :=
      div_le_div₀ (by norm_num) hnum (by norm_num) hden
    exact h1.trans (hdiv.trans (by norm_num))
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hκR_le : maxRowL1Norm Θs⁻¹ ≤ 6 / 5 := by
    rw [hΘs_inv]
    have hid : R = 1 + (R - 1) := by abel
    have hsub : maxRowL1Norm R ≤ maxRowL1Norm (1 : Matrix (Fin n) (Fin n) ℝ) +
        maxRowL1Norm (R - 1) :=
      (congrArg maxRowL1Norm hid).trans_le (maxRowL1Norm_add_le _ _)
    rw [maxRowL1Norm_one] at hsub
    linarith
  have hΨ_err : maxRowL1Norm (R ⊗ₖ R - 1) ≤ 1 / 7 := by
    have h1 := maxRowL1Norm_kronecker_sub_one_le R
    nlinarith [maxRowL1Norm_nonneg (R - 1)]
  let S_set := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2 ∨ Θs p.1 p.2 ≠ 0)
  let Ψ := R ⊗ₖ R
  let Ψ_SS := Ψ.submatrix (Subtype.val : ↥S_set → Fin n × Fin n)
    (Subtype.val : ↥S_set → Fin n × Fin n)
  let Ψ_ScS := Ψ.submatrix (Subtype.val : ↥S_setᶜ → Fin n × Fin n)
    (Subtype.val : ↥S_set → Fin n × Fin n)
  have hΨ_SS_err : maxRowL1Norm (Ψ_SS - 1) ≤ 1 / 7 := by
    rw [show Ψ_SS - 1 = (Ψ - 1).submatrix (Subtype.val : ↥S_set → Fin n × Fin n)
      (Subtype.val : ↥S_set → Fin n × Fin n) by ext p q; by_cases hpq : p = q <;> simp [Ψ_SS, hpq]]
    exact (maxRowL1Norm_submatrix_le (Ψ - 1) Subtype.val Subtype.coe_injective).trans hΨ_err
  have hΨ_SS_unit := isUnit_kronecker_submatrix hR_pd S_set
  let _ : Nonempty ↥S_set := ⟨⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by simp [S_set]⟩⟩
  have hκΨ_bound : maxRowL1Norm Ψ_SS⁻¹ ≤ 7 / 6 := by
    have hid : Ψ_SS⁻¹ = 1 - (Ψ_SS - 1) * Ψ_SS⁻¹ := by
      rw [sub_mul, mul_nonsing_inv Ψ_SS ((Matrix.isUnit_iff_isUnit_det Ψ_SS).mp hΨ_SS_unit),
        one_mul, sub_sub_cancel]
    have hsub : maxRowL1Norm Ψ_SS⁻¹ ≤ 1 + (1 / 7 : ℝ) * maxRowL1Norm Ψ_SS⁻¹ :=
      (congrArg maxRowL1Norm hid).trans_le ((maxRowL1Norm_sub_le _ _).trans (by
        rw [maxRowL1Norm_one]; exact add_le_add_right ((maxRowL1Norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right hΨ_SS_err (maxRowL1Norm_nonneg _))) _))
    linarith
  have hΨ_ScS_err : maxRowL1Norm Ψ_ScS ≤ 1 / 7 := by
    rw [show Ψ_ScS = (Ψ - 1).submatrix (Subtype.val : ↥S_setᶜ → Fin n × Fin n)
      (Subtype.val : ↥S_set → Fin n × Fin n) by ext e p; simp [Ψ_ScS,
        Matrix.one_apply_ne (fun h : e.1 = p.1 ↦ Finset.mem_compl.mp e.2 (h ▸ p.2))]]
    exact (maxRowL1Norm_submatrix_le (Ψ - 1) Subtype.val Subtype.coe_injective).trans hΨ_err
  let κ_R := maxRowL1Norm Θs⁻¹
  let κ_Ψ := maxRowL1Norm (((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix
    (Subtype.val : ↥S_set → Fin n × Fin n) (Subtype.val : ↥S_set → Fin n × Fin n))⁻¹)
  have hκR_pos : 0 < κ_R := maxRowL1Norm_pos_of_posDef hΘs_pd.inv
  have hκΨ_pos : 0 < κ_Ψ := maxRowL1Norm_pos_of_posDef
    ((hΘs_pd.inv.kronecker hΘs_pd.inv).submatrix Subtype.coe_injective).inv
  have hκΨ_le : κ_Ψ ≤ 7 / 6 := by dsimp only [κ_Ψ]; rw [hΘs_inv]; exact hκΨ_bound
  have hinc_kms : maxRowL1Norm
      (((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix (Subtype.val : ↥S_setᶜ → Fin n × Fin n)
          (Subtype.val : ↥S_set → Fin n × Fin n)) *
        ((Θs⁻¹ ⊗ₖ Θs⁻¹).submatrix (Subtype.val : ↥S_set → Fin n × Fin n)
          (Subtype.val : ↥S_set → Fin n × Fin n))⁻¹) ≤ 1 - 5 / 6 := by
    rw [hΘs_inv]
    exact (maxRowL1Norm_mul_le Ψ_ScS Ψ_SS⁻¹).trans
      ((mul_le_mul hΨ_ScS_err hκΨ_bound (maxRowL1Norm_nonneg _) (by norm_num)).trans (by norm_num))
  have hW_err : entryMaxNorm (Sh - Θs⁻¹) ≤ γ * (5 / 6) / 8 := by
    rw [hΘs_inv]; exact hSh_err.trans_eq (by ring)
  have hsum_ub : entryMaxNorm (Sh - Θs⁻¹) + γ ≤ 53 / 48 * γ := by
    rw [hΘs_inv]; linarith
  have hγ_600 : γ ≤ 1 / 600 := hγ_ub.trans (min_le_left _ _)
  have hγ_ρ : γ ≤ |ρ| / 3 := hγ_ub.trans (min_le_right _ _)
  have hr_ub_gamma : 2 * κ_Ψ * (entryMaxNorm (Sh - Θs⁻¹) + γ) ≤ 371 / 144 * γ := by
    have h2κ : 2 * κ_Ψ ≤ 7 / 3 := by linarith
    have hmul := mul_le_mul h2κ hsum_ub (add_nonneg (entryMaxNorm_nonneg _) hγ_pos.le) (by norm_num)
    exact hmul.trans_eq (by ring)
  have hr_ub_const : 2 * κ_Ψ * (entryMaxNorm (Sh - Θs⁻¹) + γ) ≤ (30 : ℝ)⁻¹ :=
    hr_ub_gamma.trans (by linarith)
  have hr_kms : 2 * κ_Ψ * (entryMaxNorm (Sh - Θs⁻¹) + γ) ≤
      min ((3 * (3 : ℝ) * κ_Ψ * κ_R ^ 3)⁻¹) ((3 * (3 : ℝ) * κ_R)⁻¹) :=
    hr_ub_const.trans (le_min
      (inv_anti₀ (by positivity) (by nlinarith [pow_le_pow_left₀ hκR_pos.le hκR_le 3]))
      (inv_anti₀ (by positivity) (by linarith)))
  have hquad_kms : 6 * (3 : ℝ) * κ_Ψ ^ 2 * κ_R ^ 3 *
      (entryMaxNorm (Sh - Θs⁻¹) + γ) ^ 2 ≤ γ * (5 / 6) / 8 := by
    have hκΨ_sq : κ_Ψ ^ 2 ≤ (7 / 6) ^ 2 := pow_le_pow_left₀ hκΨ_pos.le hκΨ_le 2
    have hκR_cu : κ_R ^ 3 ≤ (6 / 5) ^ 3 := pow_le_pow_left₀ hκR_pos.le hκR_le 3
    have hsum_sq : (entryMaxNorm (Sh - Θs⁻¹) + γ) ^ 2 ≤ (53 / 48 * γ) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (entryMaxNorm_nonneg _) hγ_pos.le) hsum_ub 2
    have hcoeff : 6 * (3 : ℝ) * κ_Ψ ^ 2 * κ_R ^ 3 ≤ 6 * 3 * (7 / 6) ^ 2 * (6 / 5) ^ 3 := by
      gcongr
    have hprod := mul_le_mul hcoeff hsum_sq (sq_nonneg _) (by positivity)
    have hγsq : γ ^ 2 ≤ (1 / 600) * γ := by
      nlinarith [mul_le_mul_of_nonneg_right hγ_600 hγ_pos.le]
    nlinarith
  obtain ⟨Θh, ⟨hpd, hmin, _, hdev, hsig⟩, _⟩ :=
    graphicalLasso_consistency_and_support_recovery (Θs := Θs) (Sh := Sh) (γ := γ)
      (η := 5 / 6) hγ_pos (by norm_num) hΘs_pd hSh_psd hSh_diag (d := 3)
      (kacMurdockSzego_inv_row_card_le hn hρ_lt) hinc_kms hW_err hr_kms hquad_kms
  have hΘs_adj : ∀ j k : Fin n, j.1 + 1 = k.1 ∨ k.1 + 1 = j.1 →
      Θs j k = -ρ * (1 - ρ ^ 2)⁻¹ := fun j k hjk ↦ by
    dsimp [Θs, R]
    rw [kacMurdockSzego_inv hn hρ_sq, Matrix.smul_apply, smul_eq_mul,
      kacMurdockSzegoInvNum_apply_off_one ρ hjk]
    ring
  have hΘs_far : ∀ j k : Fin n, 1 < Nat.dist j.1 k.1 → Θs j k = 0 := fun j k hjk ↦ by
    dsimp [Θs, R]
    rw [kacMurdockSzego_inv hn hρ_sq, Matrix.smul_apply, smul_eq_mul,
      kacMurdockSzegoInvNum_apply_far ρ hjk, mul_zero]
  have hΘs_ne_iff : ∀ j k : Fin n, j ≠ k → (Θs j k ≠ 0 ↔ j.1 + 1 = k.1 ∨ k.1 + 1 = j.1) := by
    intro j k hjk
    constructor
    · intro hne
      by_contra hnot
      have hdist : 1 < Nat.dist j.1 k.1 := by
        rw [Nat.dist]
        have : j.1 ≠ k.1 := Fin.val_ne_of_ne hjk
        omega
      exact hne (hΘs_far j k hdist)
    · intro hadj
      rw [hΘs_adj j k hadj]
      have hden : 1 - ρ ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hρ_sq)
      exact mul_ne_zero (neg_ne_zero.mpr hρ_ne) (inv_ne_zero hden)
  have hrec := hsig fun j k hjk hne ↦ by
    have hadj : j.1 + 1 = k.1 ∨ k.1 + 1 = j.1 := (hΘs_ne_iff j k hjk).mp hne
    have hden_pos : 0 < 1 - ρ ^ 2 := sub_pos.mpr (by nlinarith [abs_lt.mp hρ_lt])
    have hden_le : 1 - ρ ^ 2 ≤ 1 := by linarith [sq_nonneg ρ]
    have h_entry_abs : |Θs j k| = |ρ| / (1 - ρ ^ 2) := by
      rw [hΘs_adj j k hadj, abs_mul, abs_neg, abs_inv, abs_of_pos hden_pos, div_eq_mul_inv]
    have h_lb : |ρ| ≤ |Θs j k| := by
      rw [h_entry_abs]
      exact (le_div_iff₀ hden_pos).mpr (by nlinarith [abs_nonneg ρ])
    linarith [hr_ub_gamma, hγ_ρ]
  have hdev_scaled : entryMaxNorm (Θh - Θs) ≤ (7 / 3 : ℝ) * (entryMaxNorm (Sh - R) + γ) := by
    have h1 := hdev
    rw [hΘs_inv] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith)
      (add_nonneg (entryMaxNorm_nonneg _) hγ_pos.le))
  refine ⟨Θh, ⟨hpd, hmin, hdev_scaled, fun j k hjk ↦ ?_⟩, fun Θ ⟨hΘ_pd, hΘ_min, _⟩ ↦ ?_⟩
  · have hrjk := hrec j k hjk
    exact ⟨hrjk.1.trans (hΘs_ne_iff j k hjk), hrjk.2.1, hrjk.2.2⟩
  · by_contra hne
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hstrict := (strictConvexOn_graphicalLassoObj_posDef Sh hγ_pos.le).2
      hΘ_pd hpd hne hhalf hhalf (by norm_num)
    have hmid := hΘ_min _ ((hΘ_pd.smul hhalf).add (hpd.smul hhalf))
    simp only [smul_eq_mul] at hstrict; linarith [hΘ_min Θh hpd, hmin Θ hΘ_pd]

example :
    (∃! Θh : Matrix (Fin 3) (Fin 3) ℝ, Θh.PosDef ∧
      (∀ Θ : Matrix (Fin 3) (Fin 3) ℝ, Θ.PosDef →
        graphicalLassoObj (kacMurdockSzego 3 (1 / 32)) (1 / 1000) Θh ≤
          graphicalLassoObj (kacMurdockSzego 3 (1 / 32)) (1 / 1000) Θ) ∧
      entryMaxNorm (Θh - (kacMurdockSzego 3 (1 / 32 : ℝ))⁻¹) ≤
        (7 / 3 : ℝ) * (entryMaxNorm (kacMurdockSzego 3 (1 / 32 : ℝ) -
          kacMurdockSzego 3 (1 / 32 : ℝ)) + (1 / 1000 : ℝ)) ∧
      ∀ j k : Fin 3, j ≠ k →
        ((Θh j k ≠ 0 ↔ j.1 + 1 = k.1 ∨ k.1 + 1 = j.1) ∧
          (0 < Θh j k ↔ 0 < (kacMurdockSzego 3 (1 / 32 : ℝ))⁻¹ j k) ∧
          (Θh j k < 0 ↔ (kacMurdockSzego 3 (1 / 32 : ℝ))⁻¹ j k < 0))) ∧
    ((kacMurdockSzego 3 (1 / 32 : ℝ)).PosDef ∧
      (∀ i j : Fin 3, i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 →
        (kacMurdockSzego 3 (1 / 32 : ℝ))⁻¹ i j = -(1 / 32) * (1 - (1 / 32 : ℝ) ^ 2)⁻¹) ∧
      (∀ i j : Fin 3, 1 < Nat.dist i.1 j.1 → (kacMurdockSzego 3 (1 / 32 : ℝ))⁻¹ i j = 0) ∧
      (∀ Θ : Matrix (Fin 3) (Fin 3) ℝ, Θ.PosDef → Θ ≠ 1 →
        graphicalLassoObj (kacMurdockSzego 3 (1 / 32 : ℝ)) 1 1 <
          graphicalLassoObj (kacMurdockSzego 3 (1 / 32 : ℝ)) 1 Θ)) := by
  have hpd := posDef_kacMurdockSzego (𝕜 := ℝ) 3 (r := 1 / 32) (by norm_num)
  refine ⟨kacMurdockSzego_support_recovery (n := 3) (ρ := 1 / 32) (γ := 1 / 1000) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hpd.posSemidef
    (fun i ↦ by simp only [kacMurdockSzego_diag]; norm_num)
    (by simp only [sub_self, entryMaxNorm_zero]; norm_num),
    kacMurdockSzego_large_penalty_loses_edges (n := 3) (ρ := 1 / 32) (γ := 1) (by decide)
      (by norm_num) le_rfl⟩

end KacMurdockSzegoChains

end PaperLib.Matrix
