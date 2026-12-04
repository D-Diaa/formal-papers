module

public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import PaperLib.Optimization.Control.UnknownInputObserver.Basic
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Cross-Covariance Filtering DARE, LQR Duality, and Arbitrary-PSD Convergence

Discrete-time Kalman filtering algebraic Riccati equations (filter DARE) with correlated process
and measurement noise (`Cov(w_k, v_k) = L`), reduction to the standard discrete-time LQR Riccati
operator via the shifted transition matrix $F_s := F - L V^{-1} H$ and Schur-complement process
covariance $W_s := W - L V^{-1} L^\top$, existence, uniqueness, automatic stabilization of every
positive-semidefinite fixed point, convergence from arbitrary positive-semidefinite initializations,
and non-trivial `Fin 2` non-vacuity and sharpness witnesses over $\mathbb{R}$, handling empty
index types (`IsEmpty nx`, `IsEmpty nz`) without extra hypotheses:

1. **Filtering Riccati operators**: innovation covariance `Matrix.filterInnovCov`, Kalman filter
   gain `Matrix.filterKalmanGain`, one-step covariance update `Matrix.filterRiccatiStep`, forward
   filter Riccati iteration `Matrix.filterRiccatiIter`, and stabilizing filter DARE predicate
   `Matrix.IsStabilizingFilterDARE`.
2. **Cross-covariance LQR duality**: exact reduction of `Matrix.filterKalmanGain`,
   `Matrix.filterRiccatiStep`, `Matrix.filterRiccatiIter`, and `Matrix.IsStabilizingFilterDARE`
   to `Matrix.lqrGain`, `Matrix.riccatiStep`, `Matrix.riccatiIter`, and `Matrix.IsStabilizingDARE`
   on `(F_s^\top, H^\top, W_s, V)`, together with the detectability-stabilizability shift
   equivalence `Matrix.isStabilizable_transpose_sub_iff` and block-covariance Schur-complement
   equivalence `Matrix.fromBlocks_posSemidef_iff_sub_posSemidef`.
3. **Existence, uniqueness, automatic stabilization, and arbitrary-PSD convergence**:
   `Matrix.existsUnique_isStabilizingFilterDARE`,
   `Matrix.existsUnique_isStabilizingFilterDARE_of_fromBlocks`,
   `Matrix.isStabilizingFilterDARE_of_posSemidef`, `Matrix.tendsto_filterRiccatiIter`, and
   `Matrix.tendsto_filterRiccatiIter_loewnerLim`.
4. **Concrete `Fin 2` witnesses**: positive stabilizing cross-covariance filter DARE witness
   (`Matrix.filterDARE_crossCovariance_fin_two_witness`) and sharpness witness showing that nonzero
   cross-covariance can destroy stabilizability of `(F_s, \sqrt{W_s})` and eliminate all
   stabilizing filter DARE solutions
   (`Matrix.filterDARE_crossCovariance_shift_sharpness_fin_two_witness`).

## Main declarations

- `Matrix.filterInnovCov`, `Matrix.filterKalmanGain`, `Matrix.filterRiccatiStep`,
  `Matrix.filterRiccatiIter`, `Matrix.IsStabilizingFilterDARE`.
- `Matrix.filterKalmanGain_eq_transpose_lqrGain_add`,
  `Matrix.filterClosedLoop_eq_transpose_lqrClosedLoop`,
  `Matrix.filterRiccatiStep_eq_riccatiStep`, `Matrix.filterRiccatiIter_eq_riccatiIter`,
  `Matrix.posSemidef_filterRiccatiStep`, `Matrix.posSemidef_filterRiccatiIter`,
  `Matrix.isStabilizingFilterDARE_iff_isStabilizingDARE`,
  `Matrix.isStabilizable_transpose_sub_iff`, `Matrix.fromBlocks_posSemidef_iff_sub_posSemidef`,
  `Matrix.posSemidef_schurSub_of_fromBlocks`.
- `Matrix.eq_of_isStabilizingFilterDARE`,
  `Matrix.isStabilizingFilterDARE_loewnerLim_filterRiccatiIter`,
  `Matrix.existsUnique_isStabilizingFilterDARE`,
  `Matrix.existsUnique_isStabilizingFilterDARE_of_fromBlocks`,
  `Matrix.isStabilizingFilterDARE_of_posSemidef`, `Matrix.tendsto_filterRiccatiIter`,
  `Matrix.tendsto_filterRiccatiIter_loewnerLim`.
- `Matrix.filterDARE_crossCovariance_fin_two_witness`,
  `Matrix.filterDARE_crossCovariance_shift_sharpness_fin_two_witness`.
-/

public section

open Filter
open scoped Matrix MatrixOrder Topology

namespace Matrix

/-! ### Private matrix positivity, Schur-bound, and sandwich helpers -/

section PrivateHelpers

private lemma tendsto_matrix_iff {ι m n R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix m n R} {M : Matrix m n R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)

private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma isSymm_mul_mul_transpose_real {n m : Type*} [Fintype m] (M : Matrix n m ℝ)
    {S : Matrix m m ℝ} (hS : S.IsSymm) : (M * S * Mᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]

private lemma posSemidef_transpose_mul_mul_real {n m : Type*} [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_mul_mul_transpose_real {n m : Type*} [Fintype m]
    (M : Matrix n m ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (M * S * Mᵀ).PosSemidef := by
  simpa only [transpose_transpose] using posSemidef_transpose_mul_mul_real Mᵀ hS

private lemma exists_pos_posSemidef_sub_smul_one_real {n : Type*} [Finite n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ (R - μ • (1 : Matrix n n ℝ)).PosSemidef := by
  have instFintype : Fintype n := Fintype.ofFinite n
  obtain ⟨μ, _, hμ, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ R) continuous_const fun _ ↦ hR
  refine ⟨μ, hμ, posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
    (hR.isHermitian.isSymm.sub (isSymm_one.smul μ)) fun x ↦ ?_⟩
  have hnorm_sq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  have hlo : μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (R *ᵥ x) := by
    simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hbds () (WithLp.toLp 2 x)).1
  simpa [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg] using hlo

private lemma exists_augmented_output_stein_real {n m p : Type*} [Fintype n] [Fintype m]
    [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) (K : Matrix m n ℝ) {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hR : R.PosDef) (hstein : steinLinearMap A P = Cᵀ * C + Kᵀ * R * K) :
    ∃ μ : ℝ, 0 < μ ∧ √μ ≠ 0 ∧
      (steinLinearMap A P - (fromRows C (√μ • K))ᵀ * fromRows C (√μ • K)).PosSemidef := by
  classical
  obtain ⟨μ, hμ_pos, hRμ⟩ := exists_pos_posSemidef_sub_smul_one_real hR
  refine ⟨μ, hμ_pos, (Real.sqrt_pos.mpr hμ_pos).ne', ?_⟩
  have hDTD : (fromRows C (√μ • K))ᵀ * fromRows C (√μ • K) = Cᵀ * C + μ • (Kᵀ * K) := by
    rw [transpose_fromRows, fromCols_mul_fromRows, transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hμ_pos.le]
  have hdiff : steinLinearMap A P - (fromRows C (√μ • K))ᵀ * fromRows C (√μ • K) =
      Kᵀ * (R - μ • 1) * K := by
    rw [hstein, hDTD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]
    abel
  rw [hdiff]
  exact posSemidef_transpose_mul_mul_real K hRμ

private lemma posSemidef_quad_two_abs_le {n : Type*} [Finite n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (i j : n) :
    -(M i i + M j j) / 2 ≤ M i j ∧ M i j ≤ (M i i + M j j) / 2 := by
  classical
  have instFintype : Fintype n := Fintype.ofFinite n
  have hsymm : M j i = M i j := by simpa using (hM.1.apply j i).symm
  have hadd : 0 ≤ M i i + 2 * M i j + M j j := by
    let u : n → ℝ := Pi.single i 1 + Pi.single j 1
    have hu : 0 ≤ u ⬝ᵥ (M *ᵥ u) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg u
    have hu_eq : u ⬝ᵥ (M *ᵥ u) = M i i + 2 * M i j + M j j := by
      simp only [u, mulVec_add, dotProduct_add, add_dotProduct, mulVec_single,
        single_dotProduct, Pi.smul_apply, col_apply, op_smul_eq_mul, one_mul, mul_one, hsymm]
      ring
    linarith
  have hsub : 0 ≤ M i i - 2 * M i j + M j j := by
    let v : n → ℝ := Pi.single i 1 - Pi.single j 1
    have hv : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
      simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v
    have hv_eq : v ⬝ᵥ (M *ᵥ v) = M i i - 2 * M i j + M j j := by
      simp only [v, mulVec_sub, dotProduct_sub, sub_dotProduct, mulVec_single,
        single_dotProduct, Pi.smul_apply, col_apply, op_smul_eq_mul, one_mul, mul_one, hsymm]
      ring
    linarith
  constructor <;> linarith

private lemma tendsto_zero_of_posSemidef_sandwich {n : Type*} [Finite n]
    {D H : ℕ → Matrix n n ℝ} (hD : ∀ k, (D k).PosSemidef)
    (hHD : ∀ k, (H k - D k).PosSemidef) (hH : Tendsto H atTop (𝓝 0)) :
    Tendsto D atTop (𝓝 0) := by
  rw [tendsto_matrix_iff]
  have hdiag : ∀ i : n, Tendsto (fun k ↦ D k i i) atTop (𝓝 0) := fun i ↦ by
    have hHi : Tendsto (fun k ↦ H k i i) atTop (𝓝 0) := by
      simpa using tendsto_matrix_iff.mp hH i i
    refine squeeze_zero (fun k ↦ (hD k).diag_nonneg) (fun k ↦ ?_) hHi
    have hdiff := (hHD k).diag_nonneg (i := i)
    simp only [Matrix.sub_apply] at hdiff
    linarith
  intro i j
  have hlo : Tendsto (fun k ↦ -(D k i i + D k j j) / 2) atTop (𝓝 0) := by
    simpa using (((hdiag i).add (hdiag j)).neg).div_const 2
  have hhi : Tendsto (fun k ↦ (D k i i + D k j j) / 2) atTop (𝓝 0) := by
    simpa using ((hdiag i).add (hdiag j)).div_const 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    (fun k ↦ (posSemidef_quad_two_abs_le (hD k) i j).1)
    (fun k ↦ (posSemidef_quad_two_abs_le (hD k) i j).2)

private lemma isUnit_cfcSqrt_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) : IsUnit (CFC.sqrt S) := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hdet_sq : (CFC.sqrt S).det * (CFC.sqrt S).det = S.det := by
    rw [← Matrix.det_mul, hsq]
  have hdet_ne : (CFC.sqrt S).det ≠ 0 := fun h ↦ by
    have hpos := hS.det_pos
    rw [← hdet_sq, h, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  exact (isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet_ne)

private lemma isStabilizable_of_isUnit_right {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) {B : Matrix n n ℝ} (hB : IsUnit B) : IsStabilizable A B := by
  refine ⟨B⁻¹ * A, ?_⟩
  have hBA : B * (B⁻¹ * A) = A := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv B ((isUnit_iff_isUnit_det _).mp hB),
      Matrix.one_mul]
  rw [hBA, sub_self]
  exact isSchurStable_zero

private lemma not_isSchurStable_diagonal_fin_two_of_zero_one {a : ℝ} (ha : 1 ≤ a) :
    ¬ (diagonal ![a, 1 / 2]).IsSchurStable := by
  rw [isSchurStable_iff, tendsto_matrix_iff]
  intro h
  have h00 : Tendsto (fun k : ℕ ↦ ((diagonal ![a, (1 / 2 : ℝ)]) ^ k) 0 0) atTop (𝓝 0) :=
    h 0 0
  have ha_lim : Tendsto (fun k : ℕ ↦ a ^ k) atTop (𝓝 0) :=
    h00.congr fun k ↦ by simp [diagonal_pow]
  have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto' ha_lim fun k ↦ one_le_pow₀ ha
  norm_num at h10

end PrivateHelpers

/-! ### 1. Filtering Riccati operators with process-measurement cross-covariance -/

section FilterDefinitions

section InnovCov
variable {nx nz : Type*} [Fintype nx]

/-- The **filter innovation covariance matrix**
$S_P(H, V, P) = H P H^\top + V \in M_{n_z}(\mathbb{R})$. -/
def filterInnovCov (H : Matrix nz nx ℝ) (V : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) :
    Matrix nz nz ℝ :=
  H * P * Hᵀ + V

/-- Definitional formula for `Matrix.filterInnovCov`. -/
theorem filterInnovCov_def (H : Matrix nz nx ℝ) (V : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) :
    filterInnovCov H V P = H * P * Hᵀ + V := by rfl

/-- Entrywise evaluation of `Matrix.filterInnovCov`. -/
@[simp, grind =]
lemma filterInnovCov_apply (H : Matrix nz nx ℝ) (V : Matrix nz nz ℝ) (P : Matrix nx nx ℝ)
    (i j : nz) : filterInnovCov H V P i j = (H * P * Hᵀ + V) i j := by rfl

/-- Symmetry of `Matrix.filterInnovCov H V P` when `V` and `P` are symmetric. -/
theorem isSymm_filterInnovCov (H : Matrix nz nx ℝ) {V : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hV : V.IsSymm) (hP : P.IsSymm) : (filterInnovCov H V P).IsSymm := by
  rw [filterInnovCov_def]
  exact (isSymm_mul_mul_transpose_real H hP).add hV

/-- When `V.PosDef` and `P.PosSemidef`, `filterInnovCov H V P` is positive definite. -/
theorem posDef_filterInnovCov (H : Matrix nz nx ℝ) {V : Matrix nz nz ℝ}
    {P : Matrix nx nx ℝ} (hV : V.PosDef) (hP : P.PosSemidef) :
    (filterInnovCov H V P).PosDef := by
  rw [filterInnovCov_def, add_comm]
  exact hV.add_posSemidef (posSemidef_mul_mul_transpose_real H hP)

/-- When `V.PosDef` and `P.PosSemidef`, `filterInnovCov H V P` is invertible (`IsUnit`). -/
theorem isUnit_filterInnovCov [Fintype nz] [DecidableEq nz] (H : Matrix nz nx ℝ)
    {V : Matrix nz nz ℝ} {P : Matrix nx nx ℝ} (hV : V.PosDef) (hP : P.PosSemidef) :
    IsUnit (filterInnovCov H V P) :=
  (posDef_filterInnovCov H hV hP).isUnit

/-- When `V.PosDef` and `P.PosSemidef`, `(filterInnovCov H V P)⁻¹` is positive definite. -/
theorem posDef_inv_filterInnovCov [Fintype nz] [DecidableEq nz] (H : Matrix nz nx ℝ)
    {V : Matrix nz nz ℝ} {P : Matrix nx nx ℝ} (hV : V.PosDef) (hP : P.PosSemidef) :
    (filterInnovCov H V P)⁻¹.PosDef :=
  (posDef_filterInnovCov H hV hP).inv

/-- Identification between `Matrix.filterInnovCov` and the dual `Matrix.lqrControlHessian`:
`filterInnovCov H V P = lqrControlHessian Hᵀ V P`. -/
theorem filterInnovCov_eq_lqrControlHessian (H : Matrix nz nx ℝ) (V : Matrix nz nz ℝ)
    (P : Matrix nx nx ℝ) :
    filterInnovCov H V P = lqrControlHessian Hᵀ V P := by
  rw [filterInnovCov_def, lqrControlHessian_def, transpose_transpose, add_comm]

end InnovCov

section KalmanGainAndRiccati
variable {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]

/-- The **Kalman filter gain** with cross-covariance $L$:
$K_f(F, H, L, V, P) = (F P H^\top + L) (H P H^\top + V)^{-1}$. -/
noncomputable def filterKalmanGain (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (L : Matrix nx nz ℝ)
    (V : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) : Matrix nx nz ℝ :=
  (F * P * Hᵀ + L) * (filterInnovCov H V P)⁻¹

/-- Definitional formula for `Matrix.filterKalmanGain`. -/
theorem filterKalmanGain_def (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (L : Matrix nx nz ℝ)
    (V : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) :
    filterKalmanGain F H L V P = (F * P * Hᵀ + L) * (filterInnovCov H V P)⁻¹ := by rfl

/-- Entrywise evaluation of `Matrix.filterKalmanGain`. -/
@[simp, grind =]
lemma filterKalmanGain_apply (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (L : Matrix nx nz ℝ)
    (V : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) (i : nx) (j : nz) :
    filterKalmanGain F H L V P i j =
      ((F * P * Hᵀ + L) * (filterInnovCov H V P)⁻¹) i j := by rfl

/-- Right multiplication `filterKalmanGain F H L V P * filterInnovCov H V P = F * P * Hᵀ + L`
whenever `filterInnovCov H V P` is invertible. -/
theorem filterKalmanGain_mul_filterInnovCov (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (L : Matrix nx nz ℝ) {V : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hS : IsUnit (filterInnovCov H V P)) :
    filterKalmanGain F H L V P * filterInnovCov H V P = F * P * Hᵀ + L := by
  rw [filterKalmanGain_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hS), Matrix.mul_one]

/-- The **cross-covariance filtering Riccati operator**:
$\mathcal{F}(F, H, W, L, V, P) = F P F^\top + W - K_f S_P K_f^\top$. -/
noncomputable def filterRiccatiStep (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (W : Matrix nx nx ℝ)
    (L : Matrix nx nz ℝ) (V : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) : Matrix nx nx ℝ :=
  F * P * Fᵀ + W -
    filterKalmanGain F H L V P * filterInnovCov H V P * (filterKalmanGain F H L V P)ᵀ

/-- Definitional formula for `Matrix.filterRiccatiStep`. -/
theorem filterRiccatiStep_def (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (W : Matrix nx nx ℝ)
    (L : Matrix nx nz ℝ) (V : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) :
    filterRiccatiStep F H W L V P = F * P * Fᵀ + W -
      filterKalmanGain F H L V P * filterInnovCov H V P *
        (filterKalmanGain F H L V P)ᵀ := by rfl

/-- Entrywise evaluation of `Matrix.filterRiccatiStep`. -/
@[simp, grind =]
lemma filterRiccatiStep_apply (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (W : Matrix nx nx ℝ)
    (L : Matrix nx nz ℝ) (V : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) (i j : nx) :
    filterRiccatiStep F H W L V P i j = (F * P * Fᵀ + W -
      filterKalmanGain F H L V P * filterInnovCov H V P *
        (filterKalmanGain F H L V P)ᵀ) i j := by rfl

/-- `Matrix.filterRiccatiStep` preserves symmetry whenever `W`, `V`, and `P` are symmetric. -/
theorem isSymm_filterRiccatiStep (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) {W : Matrix nx nx ℝ}
    (L : Matrix nx nz ℝ) {V : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hW : W.IsSymm) (hV : V.IsSymm) (hP : P.IsSymm) :
    (filterRiccatiStep F H W L V P).IsSymm := by
  rw [filterRiccatiStep_def]
  exact ((isSymm_mul_mul_transpose_real F hP).add hW).sub
    (isSymm_mul_mul_transpose_real (filterKalmanGain F H L V P) (isSymm_filterInnovCov H hV hP))

/-- **Forward cross-covariance filter Riccati iteration** initialized at `P₀`:
$P^{(0)} = P_0$ and $P^{(k+1)} = \mathcal{F}(F, H, W, L, V, P^{(k)})$. -/
noncomputable def filterRiccatiIter (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (W : Matrix nx nx ℝ)
    (L : Matrix nx nz ℝ) (V : Matrix nz nz ℝ) (P₀ : Matrix nx nx ℝ) : ℕ → Matrix nx nx ℝ
  | 0 => P₀
  | k + 1 => filterRiccatiStep F H W L V (filterRiccatiIter F H W L V P₀ k)

/-- Structural recursion characterization of `Matrix.filterRiccatiIter`. -/
theorem filterRiccatiIter_def (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (W : Matrix nx nx ℝ)
    (L : Matrix nx nz ℝ) (V : Matrix nz nz ℝ) (P₀ : Matrix nx nx ℝ) :
    filterRiccatiIter F H W L V P₀ =
      Nat.rec P₀ (fun _ Pk ↦ filterRiccatiStep F H W L V Pk) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (filterRiccatiStep F H W L V) ih

/-- At step `0`, `Matrix.filterRiccatiIter` equals the initial covariance `P₀`. -/
@[simp, grind =]
lemma filterRiccatiIter_zero (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (W : Matrix nx nx ℝ)
    (L : Matrix nx nz ℝ) (V : Matrix nz nz ℝ) (P₀ : Matrix nx nx ℝ) :
    filterRiccatiIter F H W L V P₀ 0 = P₀ := by rfl

/-- One-step recursion for `Matrix.filterRiccatiIter`. -/
@[simp, grind =]
lemma filterRiccatiIter_succ (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (W : Matrix nx nx ℝ)
    (L : Matrix nx nz ℝ) (V : Matrix nz nz ℝ) (P₀ : Matrix nx nx ℝ) (k : ℕ) :
    filterRiccatiIter F H W L V P₀ (k + 1) =
      filterRiccatiStep F H W L V (filterRiccatiIter F H W L V P₀ k) := by rfl

/-- A matrix `P : Matrix nx nx ℝ` is a **stabilizing cross-covariance filter DARE solution** for
`(F, H, W, L, V)` if `P.PosSemidef`, `filterRiccatiStep F H W L V P = P`, and the predictor
error transition matrix `F - filterKalmanGain F H L V P * H` is Schur stable. -/
def IsStabilizingFilterDARE [DecidableEq nx] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (W : Matrix nx nx ℝ) (L : Matrix nx nz ℝ) (V : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) : Prop :=
  P.PosSemidef ∧ filterRiccatiStep F H W L V P = P ∧
    (F - filterKalmanGain F H L V P * H).IsSchurStable

/-- Definitional unfolding of `Matrix.IsStabilizingFilterDARE`. -/
theorem isStabilizingFilterDARE_def [DecidableEq nx] (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (W : Matrix nx nx ℝ) (L : Matrix nx nz ℝ) (V : Matrix nz nz ℝ) (P : Matrix nx nx ℝ) :
    IsStabilizingFilterDARE F H W L V P =
      (P.PosSemidef ∧ filterRiccatiStep F H W L V P = P ∧
        (F - filterKalmanGain F H L V P * H).IsSchurStable) := by rfl

/-- Characterization of `Matrix.IsStabilizingFilterDARE`. -/
@[simp, grind =]
lemma isStabilizingFilterDARE_iff [DecidableEq nx] {F : Matrix nx nx ℝ} {H : Matrix nz nx ℝ}
    {W : Matrix nx nx ℝ} {L : Matrix nx nz ℝ} {V : Matrix nz nz ℝ} {P : Matrix nx nx ℝ} :
    IsStabilizingFilterDARE F H W L V P ↔
      P.PosSemidef ∧ filterRiccatiStep F H W L V P = P ∧
        (F - filterKalmanGain F H L V P * H).IsSchurStable := by
  rw [isStabilizingFilterDARE_def]

end KalmanGainAndRiccati
end FilterDefinitions

/-! ### 2. Cross-covariance reduction to the dual LQR DARE -/

section CrossCovarianceDuality

section GainAndStepDuality
variable {nx nz : Type*} [Fintype nx] [Fintype nz] [DecidableEq nz]

/-- **Kalman-gain / LQR-gain duality identity**: for `V.PosDef` and `P.PosSemidef`,
`filterKalmanGain F H L V P = (lqrGain (F - L * V⁻¹ * H)ᵀ Hᵀ V P)ᵀ + L * V⁻¹`. -/
theorem filterKalmanGain_eq_transpose_lqrGain_add (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (L : Matrix nx nz ℝ) {V : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hV : V.PosDef) (hP : P.PosSemidef) :
    filterKalmanGain F H L V P = (lqrGain (F - L * V⁻¹ * H)ᵀ Hᵀ V P)ᵀ + L * V⁻¹ := by
  let Fs := F - L * V⁻¹ * H
  let S := filterInnovCov H V P
  have hS_pos : S.PosDef := posDef_filterInnovCov H hV hP
  have hS_unit : IsUnit S := hS_pos.isUnit
  have hS_lqr : lqrControlHessian Hᵀ V P = S := (filterInnovCov_eq_lqrControlHessian H V P).symm
  have hS_lqr_unit : IsUnit (lqrControlHessian Hᵀ V P) := hS_lqr ▸ hS_unit
  have hV_unit : IsUnit V := hV.isUnit
  have hV_inv : V⁻¹ * V = 1 :=
    Matrix.nonsing_inv_mul V ((isUnit_iff_isUnit_det V).mp hV_unit)
  have hK_mul : (lqrGain Fsᵀ Hᵀ V P)ᵀ * S = Fs * P * Hᵀ := by
    rw [← hS_lqr]
    simpa [Fs, transpose_transpose] using
      transpose_lqrGain_mul_lqrControlHessian Fsᵀ Hᵀ hV.isHermitian.isSymm
        hP.isHermitian.isSymm hS_lqr_unit
  have hLV_mul : (L * V⁻¹) * S = L * V⁻¹ * H * P * Hᵀ + L := by
    change (L * V⁻¹) * (H * P * Hᵀ + V) = _
    rw [Matrix.mul_add, Matrix.mul_assoc L V⁻¹ V, hV_inv, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have hsum : ((lqrGain Fsᵀ Hᵀ V P)ᵀ + L * V⁻¹) * S = F * P * Hᵀ + L := by
    rw [Matrix.add_mul, hK_mul, hLV_mul]
    dsimp only [Fs]
    rw [Matrix.sub_mul, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  have hS_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp hS_unit)
  calc
    filterKalmanGain F H L V P
        = (F * P * Hᵀ + L) * S⁻¹ := filterKalmanGain_def F H L V P
    _ = (((lqrGain Fsᵀ Hᵀ V P)ᵀ + L * V⁻¹) * S) * S⁻¹ := by rw [hsum]
    _ = (lqrGain Fsᵀ Hᵀ V P)ᵀ + L * V⁻¹ := by rw [Matrix.mul_assoc, hS_inv, Matrix.mul_one]

/-- **Closed-loop duality identity**: for `V.PosDef` and `P.PosSemidef`, the predictor error
transition matrix equals the transpose of the dual LQR closed-loop matrix:
`F - filterKalmanGain F H L V P * H =`
`((F - L * V⁻¹ * H)ᵀ - Hᵀ * lqrGain (F - L * V⁻¹ * H)ᵀ Hᵀ V P)ᵀ`. -/
theorem filterClosedLoop_eq_transpose_lqrClosedLoop (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (L : Matrix nx nz ℝ) {V : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hV : V.PosDef) (hP : P.PosSemidef) :
    F - filterKalmanGain F H L V P * H =
      ((F - L * V⁻¹ * H)ᵀ - Hᵀ * lqrGain (F - L * V⁻¹ * H)ᵀ Hᵀ V P)ᵀ := by
  rw [filterKalmanGain_eq_transpose_lqrGain_add F H L hV hP, Matrix.add_mul]
  simp only [transpose_sub, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  abel

/-- **Riccati-step duality reduction**: for `V.PosDef` and `P.PosSemidef`,
`filterRiccatiStep F H W L V P = riccatiStep (F - L * V⁻¹ * H)ᵀ Hᵀ (W - L * V⁻¹ * Lᵀ) V P`. -/
theorem filterRiccatiStep_eq_riccatiStep (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (W : Matrix nx nx ℝ) (L : Matrix nx nz ℝ) {V : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hV : V.PosDef) (hP : P.PosSemidef) :
    filterRiccatiStep F H W L V P =
      riccatiStep (F - L * V⁻¹ * H)ᵀ Hᵀ (W - L * V⁻¹ * Lᵀ) V P := by
  let Fs := F - L * V⁻¹ * H
  let Ws := W - L * V⁻¹ * Lᵀ
  let S := filterInnovCov H V P
  let K := lqrGain Fsᵀ Hᵀ V P
  let Kf := filterKalmanGain F H L V P
  have hS_pos : S.PosDef := posDef_filterInnovCov H hV hP
  have hS_unit : IsUnit S := hS_pos.isUnit
  have hS_lqr : lqrControlHessian Hᵀ V P = S := (filterInnovCov_eq_lqrControlHessian H V P).symm
  have hS_lqr_unit : IsUnit (lqrControlHessian Hᵀ V P) := hS_lqr ▸ hS_unit
  have hV_unit : IsUnit V := hV.isUnit
  have hV_inv : V⁻¹ * V = 1 :=
    Matrix.nonsing_inv_mul V ((isUnit_iff_isUnit_det V).mp hV_unit)
  have hV_inv_symm : V⁻¹.IsSymm := hV.isHermitian.isSymm.inv
  have hKf : Kf = Kᵀ + L * V⁻¹ := filterKalmanGain_eq_transpose_lqrGain_add F H L hV hP
  have hF_eq : F = Fs + L * V⁻¹ * H := by dsimp only [Fs]; abel
  have hK_left : Kᵀ * S = Fs * P * Hᵀ := by
    rw [← hS_lqr]
    simpa [K, Fs, transpose_transpose] using
      transpose_lqrGain_mul_lqrControlHessian Fsᵀ Hᵀ hV.isHermitian.isSymm
        hP.isHermitian.isSymm hS_lqr_unit
  have hK_right : S * K = H * P * Fsᵀ := by
    rw [← hS_lqr]
    simpa [K, Fs, transpose_transpose] using
      lqrControlHessian_mul_lqrGain Fsᵀ Hᵀ hS_lqr_unit
  have hKSK : Kᵀ * S * K = Fs * P * Hᵀ * S⁻¹ * (H * P * Fsᵀ) := by
    rw [hK_left]
    dsimp only [K]
    rw [lqrGain_def, hS_lqr, transpose_transpose]
    simp only [Matrix.mul_assoc]
  have hFPFt : F * P * Fᵀ =
      Fs * P * Fsᵀ + Fs * P * Hᵀ * V⁻¹ * Lᵀ + L * V⁻¹ * H * P * Fsᵀ +
        L * V⁻¹ * H * P * Hᵀ * V⁻¹ * Lᵀ := by
    conv_lhs => rw [hF_eq]
    rw [transpose_add, transpose_mul, transpose_mul, hV_inv_symm.eq]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  have hKfSKf : Kf * S * Kfᵀ =
      Kᵀ * S * K + Fs * P * Hᵀ * V⁻¹ * Lᵀ + L * V⁻¹ * H * P * Fsᵀ +
        L * V⁻¹ * H * P * Hᵀ * V⁻¹ * Lᵀ + L * V⁻¹ * Lᵀ := by
    have hKf_tr : Kfᵀ = K + V⁻¹ * Lᵀ := by
      rw [hKf, transpose_add, transpose_transpose, transpose_mul, hV_inv_symm.eq]
    rw [hKf_tr, hKf]
    have h1 : (Kᵀ + L * V⁻¹) * S * (K + V⁻¹ * Lᵀ) =
        Kᵀ * S * K + Kᵀ * S * (V⁻¹ * Lᵀ) + L * V⁻¹ * (S * K) + L * V⁻¹ * S * (V⁻¹ * Lᵀ) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      abel
    have h2 : Kᵀ * S * (V⁻¹ * Lᵀ) = Fs * P * Hᵀ * V⁻¹ * Lᵀ := by
      rw [hK_left]
      simp only [Matrix.mul_assoc]
    have h3 : L * V⁻¹ * (S * K) = L * V⁻¹ * H * P * Fsᵀ := by
      rw [hK_right]
      simp only [Matrix.mul_assoc]
    have h4 : L * V⁻¹ * S * (V⁻¹ * Lᵀ) = L * V⁻¹ * H * P * Hᵀ * V⁻¹ * Lᵀ + L * V⁻¹ * Lᵀ := by
      have hS_def : S = H * P * Hᵀ + V := filterInnovCov_def H V P
      rw [hS_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc L V⁻¹ V, hV_inv,
        Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [h1, h2, h3, h4]
    abel
  rw [filterRiccatiStep_def]
  change F * P * Fᵀ + W - Kf * S * Kfᵀ = _
  rw [hFPFt, hKfSKf, hKSK]
  rw [riccatiStep_def, hS_lqr, transpose_transpose, transpose_transpose]
  change _ = Ws + Fs * P * Fsᵀ - Fs * P * Hᵀ * S⁻¹ * (H * P * Fsᵀ)
  dsimp only [Ws]
  abel

/-- `Matrix.filterRiccatiStep` preserves positive semidefiniteness when `V.PosDef` and
`(W - L * V⁻¹ * Lᵀ).PosSemidef`. -/
theorem posSemidef_filterRiccatiStep (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    {W : Matrix nx nx ℝ} (L : Matrix nx nz ℝ) {V : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hV : V.PosDef) (hWs : (W - L * V⁻¹ * Lᵀ).PosSemidef) (hP : P.PosSemidef) :
    (filterRiccatiStep F H W L V P).PosSemidef := by
  rw [filterRiccatiStep_eq_riccatiStep F H W L hV hP]
  exact posSemidef_riccatiStep (F - L * V⁻¹ * H)ᵀ Hᵀ hWs hV hP

/-- **Iterated Riccati duality reduction**: when `V.PosDef`, `(W - L * V⁻¹ * Lᵀ).PosSemidef`,
and `P₀.PosSemidef`, every iterate of `Matrix.filterRiccatiIter` agrees with the dual
`Matrix.riccatiIter`. -/
theorem filterRiccatiIter_eq_riccatiIter (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    {W : Matrix nx nx ℝ} (L : Matrix nx nz ℝ) {V : Matrix nz nz ℝ} {P₀ : Matrix nx nx ℝ}
    (hV : V.PosDef) (hWs : (W - L * V⁻¹ * Lᵀ).PosSemidef) (hP₀ : P₀.PosSemidef) (k : ℕ) :
    filterRiccatiIter F H W L V P₀ k =
      riccatiIter (F - L * V⁻¹ * H)ᵀ Hᵀ (W - L * V⁻¹ * Lᵀ) V P₀ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [filterRiccatiIter_succ, riccatiIter_succ, ih]
    exact filterRiccatiStep_eq_riccatiStep F H W L hV
      (posSemidef_riccatiIter (F - L * V⁻¹ * H)ᵀ Hᵀ hWs hV hP₀ k)

/-- Every iterate `filterRiccatiIter F H W L V P₀ k` is positive semidefinite when `V.PosDef`,
`(W - L * V⁻¹ * Lᵀ).PosSemidef`, and `P₀.PosSemidef`. -/
theorem posSemidef_filterRiccatiIter (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    {W : Matrix nx nx ℝ} (L : Matrix nx nz ℝ) {V : Matrix nz nz ℝ} {P₀ : Matrix nx nx ℝ}
    (hV : V.PosDef) (hWs : (W - L * V⁻¹ * Lᵀ).PosSemidef) (hP₀ : P₀.PosSemidef) (k : ℕ) :
    (filterRiccatiIter F H W L V P₀ k).PosSemidef := by
  rw [filterRiccatiIter_eq_riccatiIter F H L hV hWs hP₀ k]
  exact posSemidef_riccatiIter (F - L * V⁻¹ * H)ᵀ Hᵀ hWs hV hP₀ k

/-- **Stabilizing filter-DARE / LQR-DARE equivalence**: for `V.PosDef` and any `P`,
`IsStabilizingFilterDARE F H W L V P ↔`
`IsStabilizingDARE (F - L * V⁻¹ * H)ᵀ Hᵀ (W - L * V⁻¹ * Lᵀ) V P`. -/
theorem isStabilizingFilterDARE_iff_isStabilizingDARE [DecidableEq nx]
    (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ) (W : Matrix nx nx ℝ) (L : Matrix nx nz ℝ)
    {V : Matrix nz nz ℝ} (hV : V.PosDef) (P : Matrix nx nx ℝ) :
    IsStabilizingFilterDARE F H W L V P ↔
      IsStabilizingDARE (F - L * V⁻¹ * H)ᵀ Hᵀ (W - L * V⁻¹ * Lᵀ) V P := by
  rw [isStabilizingFilterDARE_iff, isStabilizingDARE_iff]
  refine ⟨fun ⟨hP, hfp, hstab⟩ ↦ ?_, fun ⟨hP, hfp, hstab⟩ ↦ ?_⟩
  · refine ⟨hP, ?_, ?_⟩
    · rwa [← filterRiccatiStep_eq_riccatiStep F H W L hV hP]
    · rw [filterClosedLoop_eq_transpose_lqrClosedLoop F H L hV hP] at hstab
      exact isSchurStable_transpose_iff.mp hstab
  · refine ⟨hP, ?_, ?_⟩
    · rwa [filterRiccatiStep_eq_riccatiStep F H W L hV hP]
    · rw [filterClosedLoop_eq_transpose_lqrClosedLoop F H L hV hP]
      exact isSchurStable_transpose_iff.mpr hstab

end GainAndStepDuality

section DetectableShift
variable {nx nz : Type*} [Fintype nx] [DecidableEq nx] [Fintype nz] [DecidableEq nz]

/-- **Detectability shift invariance and transpose duality**:
`IsStabilizable (F - L * V⁻¹ * H)ᵀ Hᵀ ↔ IsDetectable F H`. -/
theorem isStabilizable_transpose_sub_iff (F : Matrix nx nx ℝ) (H : Matrix nz nx ℝ)
    (L : Matrix nx nz ℝ) (V : Matrix nz nz ℝ) :
    IsStabilizable (F - L * V⁻¹ * H)ᵀ Hᵀ ↔ IsDetectable F H := by
  rw [← isDetectable_iff_isStabilizable_transpose, isDetectable_iff, isDetectable_iff]
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨L * V⁻¹ + K, ?_⟩, fun ⟨K, hK⟩ ↦ ⟨K - L * V⁻¹, ?_⟩⟩
  · simpa [Matrix.add_mul, sub_sub] using hK
  · simpa [Matrix.sub_mul, sub_sub] using hK

end DetectableShift

section BlockSchurComplement

/-- **Block-covariance Schur-complement equivalence**: when `V.PosDef`, the joint process and
measurement noise covariance block matrix `fromBlocks W L Lᵀ V` is positive semidefinite if and
only if the Schur complement `W - L * V⁻¹ * Lᵀ` is positive semidefinite. -/
theorem fromBlocks_posSemidef_iff_sub_posSemidef {nx nz : Type*} [Fintype nz]
    [DecidableEq nz] (W : Matrix nx nx ℝ) (L : Matrix nx nz ℝ) {V : Matrix nz nz ℝ}
    (hV : V.PosDef) :
    (Matrix.fromBlocks W L Lᵀ V).PosSemidef ↔ (W - L * V⁻¹ * Lᵀ).PosSemidef := by
  let instInv := hV.isUnit.invertible
  simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.fromBlocks₂₂ W L hV

/-- When `V.PosDef` and `(Matrix.fromBlocks W L Lᵀ V).PosSemidef`, the Schur complement
`W - L * V⁻¹ * Lᵀ` is positive semidefinite. -/
theorem posSemidef_schurSub_of_fromBlocks {nx nz : Type*} [Fintype nz]
    [DecidableEq nz] {W : Matrix nx nx ℝ} {L : Matrix nx nz ℝ} {V : Matrix nz nz ℝ}
    (hV : V.PosDef) (hcov : (Matrix.fromBlocks W L Lᵀ V).PosSemidef) :
    (W - L * V⁻¹ * Lᵀ).PosSemidef :=
  (fromBlocks_posSemidef_iff_sub_posSemidef W L hV).mp hcov

end BlockSchurComplement

end CrossCovarianceDuality

/-! ### 3. Existence, uniqueness, automatic stabilization, and arbitrary-PSD convergence -/

section FilterDAREExistenceAndConvergence

variable {nx nz : Type*} [Fintype nx] [DecidableEq nx] [Fintype nz] [DecidableEq nz]

private lemma isDetectable_transpose_cfcSqrt_of_isStabilizable {F : Matrix nx nx ℝ}
    {Ws : Matrix nx nx ℝ} (hstab : IsStabilizable F (CFC.sqrt Ws)) :
    IsDetectable Fᵀ (CFC.sqrt Ws) := by
  have hsymm : (CFC.sqrt Ws)ᵀ = CFC.sqrt Ws := by
    rw [← conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Ws)).isHermitian.eq]
  simpa only [hsymm] using isStabilizable_iff_isDetectable_transpose.mp hstab

/-- **Uniqueness of stabilizing cross-covariance filter DARE solutions**: when `V.PosDef` and
`(W - L * V⁻¹ * Lᵀ).PosSemidef`, at most one matrix satisfies
`IsStabilizingFilterDARE F H W L V`. -/
theorem eq_of_isStabilizingFilterDARE {F : Matrix nx nx ℝ} {H : Matrix nz nx ℝ}
    {W : Matrix nx nx ℝ} {L : Matrix nx nz ℝ} {V : Matrix nz nz ℝ} {P₁ P₂ : Matrix nx nx ℝ}
    (hV : V.PosDef) (hWs : (W - L * V⁻¹ * Lᵀ).PosSemidef)
    (h₁ : IsStabilizingFilterDARE F H W L V P₁) (h₂ : IsStabilizingFilterDARE F H W L V P₂) :
    P₁ = P₂ :=
  eq_of_isStabilizingDARE hWs hV
    ((isStabilizingFilterDARE_iff_isStabilizingDARE F H W L hV P₁).mp h₁)
    ((isStabilizingFilterDARE_iff_isStabilizingDARE F H W L hV P₂).mp h₂)

/-- **Zero-initialized Loewner limit stabilizes the filter DARE**: under `V.PosDef`,
`(W - L * V⁻¹ * Lᵀ).PosSemidef`, `IsDetectable F H`, and
`IsStabilizable (F - L * V⁻¹ * H) (CFC.sqrt (W - L * V⁻¹ * Lᵀ))`, the Loewner limit
`loewnerLim (filterRiccatiIter F H W L V 0)` satisfies `IsStabilizingFilterDARE F H W L V`. -/
theorem isStabilizingFilterDARE_loewnerLim_filterRiccatiIter {F : Matrix nx nx ℝ}
    {H : Matrix nz nx ℝ} {W : Matrix nx nx ℝ} {L : Matrix nx nz ℝ} {V : Matrix nz nz ℝ}
    (hV : V.PosDef) (hWs : (W - L * V⁻¹ * Lᵀ).PosSemidef)
    (hdet : IsDetectable F H)
    (hstab : IsStabilizable (F - L * V⁻¹ * H) (CFC.sqrt (W - L * V⁻¹ * Lᵀ))) :
    IsStabilizingFilterDARE F H W L V (loewnerLim (filterRiccatiIter F H W L V 0)) := by
  let Fs := F - L * V⁻¹ * H
  let Ws := W - L * V⁻¹ * Lᵀ
  let Cs := CFC.sqrt Ws
  have hCs : Csᵀ * Cs = Ws :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Ws)).isHermitian.isSymm.eq ▸
      CFC.sqrt_mul_sqrt_self Ws hWs.nonneg
  have hiter : filterRiccatiIter F H W L V 0 = riccatiIter Fsᵀ Hᵀ (Csᵀ * Cs) V 0 := by
    funext k
    rw [hCs]
    exact filterRiccatiIter_eq_riccatiIter F H L hV hWs PosSemidef.zero k
  rw [hiter, isStabilizingFilterDARE_iff_isStabilizingDARE F H W L hV,
    show W - L * V⁻¹ * Lᵀ = Csᵀ * Cs from hCs.symm]
  exact isStabilizingDARE_loewnerLim_riccatiIter hV
    ((isStabilizable_transpose_sub_iff F H L V).mpr hdet)
    (isDetectable_transpose_cfcSqrt_of_isStabilizable hstab)

/-- **Existence and uniqueness of the stabilizing cross-covariance filter DARE solution**:
assuming `V.PosDef`, `(W - L * V⁻¹ * Lᵀ).PosSemidef`, `IsDetectable F H`, and
`IsStabilizable (F - L * V⁻¹ * H) (CFC.sqrt (W - L * V⁻¹ * Lᵀ))`, there exists a unique matrix
`P` satisfying `IsStabilizingFilterDARE F H W L V P`. -/
theorem existsUnique_isStabilizingFilterDARE {F : Matrix nx nx ℝ} {H : Matrix nz nx ℝ}
    {W : Matrix nx nx ℝ} {L : Matrix nx nz ℝ} {V : Matrix nz nz ℝ}
    (hV : V.PosDef) (hWs : (W - L * V⁻¹ * Lᵀ).PosSemidef)
    (hdet : IsDetectable F H)
    (hstab : IsStabilizable (F - L * V⁻¹ * H) (CFC.sqrt (W - L * V⁻¹ * Lᵀ))) :
    ∃! P : Matrix nx nx ℝ, IsStabilizingFilterDARE F H W L V P :=
  ⟨loewnerLim (filterRiccatiIter F H W L V 0),
    isStabilizingFilterDARE_loewnerLim_filterRiccatiIter hV hWs hdet hstab,
    fun _ hP ↦ eq_of_isStabilizingFilterDARE hV hWs hP
      (isStabilizingFilterDARE_loewnerLim_filterRiccatiIter hV hWs hdet hstab)⟩

/-- **Existence and uniqueness under joint block covariance positivity**: variant of
`Matrix.existsUnique_isStabilizingFilterDARE` taking
`(Matrix.fromBlocks W L Lᵀ V).PosSemidef`. -/
theorem existsUnique_isStabilizingFilterDARE_of_fromBlocks {F : Matrix nx nx ℝ}
    {H : Matrix nz nx ℝ} {W : Matrix nx nx ℝ} {L : Matrix nx nz ℝ} {V : Matrix nz nz ℝ}
    (hV : V.PosDef) (hcov : (Matrix.fromBlocks W L Lᵀ V).PosSemidef)
    (hdet : IsDetectable F H)
    (hstab : IsStabilizable (F - L * V⁻¹ * H) (CFC.sqrt (W - L * V⁻¹ * Lᵀ))) :
    ∃! P : Matrix nx nx ℝ, IsStabilizingFilterDARE F H W L V P :=
  existsUnique_isStabilizingFilterDARE hV (posSemidef_schurSub_of_fromBlocks hV hcov)
    hdet hstab

/-- **Automatic stabilization (PSD uniqueness) for the cross-covariance filter DARE**:
under `V.PosDef`, `(W - L * V⁻¹ * Lᵀ).PosSemidef`, and
`IsStabilizable (F - L * V⁻¹ * H) (CFC.sqrt (W - L * V⁻¹ * Lᵀ))`, *any* positive-semidefinite
solution `P` of `filterRiccatiStep F H W L V P = P` automatically satisfies
`IsStabilizingFilterDARE F H W L V P` (and thus equals the unique stabilizing solution). -/
theorem isStabilizingFilterDARE_of_posSemidef {F : Matrix nx nx ℝ} {H : Matrix nz nx ℝ}
    {W : Matrix nx nx ℝ} {L : Matrix nx nz ℝ} {V : Matrix nz nz ℝ} {P : Matrix nx nx ℝ}
    (hV : V.PosDef) (hWs : (W - L * V⁻¹ * Lᵀ).PosSemidef)
    (hstab : IsStabilizable (F - L * V⁻¹ * H) (CFC.sqrt (W - L * V⁻¹ * Lᵀ)))
    (hP : P.PosSemidef) (hfp : filterRiccatiStep F H W L V P = P) :
    IsStabilizingFilterDARE F H W L V P := by
  let Fs := F - L * V⁻¹ * H
  let Ws := W - L * V⁻¹ * Lᵀ
  let Cs := CFC.sqrt Ws
  have hdare : riccatiStep Fsᵀ Hᵀ Ws V P = P := by
    rw [← filterRiccatiStep_eq_riccatiStep F H W L hV hP]
    exact hfp
  let K := lqrGain Fsᵀ Hᵀ V P
  let Acl := Fsᵀ - Hᵀ * K
  have hstein : steinLinearMap Acl P = Csᵀ * Cs + Kᵀ * V * K := by
    have hCs : Csᵀ * Cs = Ws := by
      rw [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Ws)).isHermitian.isSymm.eq]
      exact CFC.sqrt_mul_sqrt_self Ws hWs.nonneg
    rw [hCs]
    exact steinLinearMap_of_dare hWs hV hP hdare
  obtain ⟨μ, -, hsqrt_ne, hsteinD⟩ :=
    exists_augmented_output_stein_real Acl Cs K hV hstein
  obtain ⟨Laug, hLaug⟩ :=
    isDetectable_iff.mp (isDetectable_transpose_cfcSqrt_of_isStabilizable hstab)
  have hdetD : IsDetectable Acl (fromRows Cs (√μ • K)) := by
    rw [isDetectable_iff]
    refine ⟨fromCols Laug (-(√μ)⁻¹ • Hᵀ), ?_⟩
    have hLD : fromCols Laug (-(√μ)⁻¹ • Hᵀ) * fromRows Cs (√μ • K) =
        Laug * Cs - Hᵀ * K := by
      rw [fromCols_mul_fromRows, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul,
        inv_mul_cancel₀ hsqrt_ne, neg_one_smul, sub_eq_add_neg]
    have hcl : Acl - fromCols Laug (-(√μ)⁻¹ • Hᵀ) * fromRows Cs (√μ • K) =
        Fsᵀ - Laug * Cs := by
      rw [hLD]
      dsimp only [Acl]
      abel
    rwa [hcl]
  have hAcl_stab : Acl.IsSchurStable :=
    isSchurStable_of_posSemidef_steinLinearMap_sub_of_isDetectable hP hsteinD hdetD
  rw [isStabilizingFilterDARE_iff_isStabilizingDARE F H W L hV P, isStabilizingDARE_iff]
  exact ⟨hP, hdare, hAcl_stab⟩

/-- **Global convergence of filter Riccati iteration from arbitrary PSD initialization**:
for *any* `P₀.PosSemidef`, the forward filter Riccati iterates `filterRiccatiIter F H W L V P₀`
converge entrywise to any stabilizing solution `Pstar` (under `V.PosDef`,
`(W - L * V⁻¹ * Lᵀ).PosSemidef`, and
`IsStabilizable (F - L * V⁻¹ * H) (CFC.sqrt (W - L * V⁻¹ * Lᵀ))`). -/
theorem tendsto_filterRiccatiIter {F : Matrix nx nx ℝ} {H : Matrix nz nx ℝ}
    {W : Matrix nx nx ℝ} {L : Matrix nx nz ℝ} {V : Matrix nz nz ℝ}
    {Pstar P₀ : Matrix nx nx ℝ}
    (hV : V.PosDef) (hWs : (W - L * V⁻¹ * Lᵀ).PosSemidef)
    (hstab : IsStabilizable (F - L * V⁻¹ * H) (CFC.sqrt (W - L * V⁻¹ * Lᵀ)))
    (hPstar : IsStabilizingFilterDARE F H W L V Pstar) (hP₀ : P₀.PosSemidef) :
    Tendsto (filterRiccatiIter F H W L V P₀) atTop (𝓝 Pstar) := by
  let Fs := F - L * V⁻¹ * H
  let Ws := W - L * V⁻¹ * Lᵀ
  have hDARE : IsStabilizingDARE Fsᵀ Hᵀ Ws V Pstar :=
    (isStabilizingFilterDARE_iff_isStabilizingDARE F H W L hV Pstar).mp hPstar
  obtain ⟨hPstar_psd, hPstar_fp, hAcl_stab⟩ := isStabilizingDARE_iff.mp hDARE
  let Kstar := lqrGain Fsᵀ Hᵀ V Pstar
  let Acl := Fsᵀ - Hᵀ * Kstar
  let P0 : ℕ → Matrix nx nx ℝ := riccatiIter Fsᵀ Hᵀ Ws V 0
  let Pk : ℕ → Matrix nx nx ℝ := riccatiIter Fsᵀ Hᵀ Ws V P₀
  have hiter_eq : filterRiccatiIter F H W L V P₀ = Pk := by
    funext k
    exact filterRiccatiIter_eq_riccatiIter F H L hV hWs hP₀ k
  have hstab_dual : IsStabilizable Fsᵀ Hᵀ := ⟨Kstar, hAcl_stab⟩
  let Cs := CFC.sqrt Ws
  have hdet_dual : IsDetectable Fsᵀ Cs := isDetectable_transpose_cfcSqrt_of_isStabilizable hstab
  have hP0_stab : IsStabilizingDARE Fsᵀ Hᵀ Ws V (loewnerLim P0) := by
    have hCs : Csᵀ * Cs = Ws := by
      rw [(Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Ws)).isHermitian.isSymm.eq]
      exact CFC.sqrt_mul_sqrt_self Ws hWs.nonneg
    have h0 : P0 = riccatiIter Fsᵀ Hᵀ (Csᵀ * Cs) V 0 := by simp only [P0, hCs]
    rw [h0, ← hCs]
    exact isStabilizingDARE_loewnerLim_riccatiIter hV hstab_dual hdet_dual
  have hlim_eq : loewnerLim P0 = Pstar := eq_of_isStabilizingDARE hWs hV hP0_stab hDARE
  have hP0_lim : Tendsto P0 atTop (𝓝 Pstar) := by
    rw [← hlim_eq]
    exact tendsto_riccatiIter_zero hWs hV hstab_dual
  have hlo : ∀ k : ℕ, (Pk k - P0 k).PosSemidef := fun k ↦ by
    induction k with
    | zero => simpa [P0, Pk] using hP₀
    | succ k ih =>
      simp only [P0, Pk, riccatiIter_succ]
      exact posSemidef_riccatiStep_sub_riccatiStep Fsᵀ Hᵀ hWs hV
        (posSemidef_riccatiIter Fsᵀ Hᵀ hWs hV PosSemidef.zero k) ih
  have hstep_up : ∀ {P : Matrix nx nx ℝ}, P.PosSemidef →
      (Aclᵀ * (P - Pstar) * Acl - (riccatiStep Fsᵀ Hᵀ Ws V P - Pstar)).PosSemidef := by
    intro P hP
    have hjP := lqr_matrix_joseph_completion_of_squares Fsᵀ Hᵀ hWs hV hP Kstar
    have hjS := riccatiStep_eq_joseph Fsᵀ Hᵀ hWs hV hPstar_psd
    rw [hPstar_fp] at hjS
    have hdiff : Aclᵀ * (P - Pstar) * Acl - (riccatiStep Fsᵀ Hᵀ Ws V P - Pstar) =
        (Kstar - lqrGain Fsᵀ Hᵀ V P)ᵀ * lqrControlHessian Hᵀ V P *
          (Kstar - lqrGain Fsᵀ Hᵀ V P) := by
      have hjS_sub : Pstar - Aclᵀ * Pstar * Acl = Ws + Kstarᵀ * V * Kstar := by
        simpa only [Acl, Kstar, Ws] using (eq_sub_of_add_eq hjS.symm).symm
      have h1 : riccatiStep Fsᵀ Hᵀ Ws V P =
          Ws + Kstarᵀ * V * Kstar + Aclᵀ * P * Acl -
            (Kstar - lqrGain Fsᵀ Hᵀ V P)ᵀ * lqrControlHessian Hᵀ V P *
              (Kstar - lqrGain Fsᵀ Hᵀ V P) :=
        eq_sub_of_add_eq hjP.symm
      have h2 : Aclᵀ * (P - Pstar) * Acl = Aclᵀ * P * Acl - Aclᵀ * Pstar * Acl := by
        rw [Matrix.mul_sub Aclᵀ, Matrix.sub_mul]
      calc
        Aclᵀ * (P - Pstar) * Acl - (riccatiStep Fsᵀ Hᵀ Ws V P - Pstar)
            = Aclᵀ * P * Acl + (Pstar - Aclᵀ * Pstar * Acl) -
                riccatiStep Fsᵀ Hᵀ Ws V P := by rw [h2]; abel
        _ = Aclᵀ * P * Acl + (Ws + Kstarᵀ * V * Kstar) -
              (Ws + Kstarᵀ * V * Kstar + Aclᵀ * P * Acl -
                (Kstar - lqrGain Fsᵀ Hᵀ V P)ᵀ * lqrControlHessian Hᵀ V P *
                  (Kstar - lqrGain Fsᵀ Hᵀ V P)) := by rw [hjS_sub, h1]
        _ = (Kstar - lqrGain Fsᵀ Hᵀ V P)ᵀ * lqrControlHessian Hᵀ V P *
              (Kstar - lqrGain Fsᵀ Hᵀ V P) := by
            dsimp only [Acl, Kstar, Ws]
            abel
    rw [hdiff]
    exact posSemidef_transpose_mul_mul_real (Kstar - lqrGain Fsᵀ Hᵀ V P)
      (posDef_lqrControlHessian Hᵀ hV hP).posSemidef
  have hhi : ∀ k : ℕ,
      ((Acl ^ k)ᵀ * (P₀ - Pstar) * (Acl ^ k) - (Pk k - Pstar)).PosSemidef := fun k ↦ by
    induction k with
    | zero =>
      simp only [Pk, riccatiIter_zero, pow_zero, transpose_one, Matrix.one_mul, Matrix.mul_one,
        sub_self]
      exact PosSemidef.zero
    | succ k ih =>
      have hconj : (Acl ^ (k + 1))ᵀ * (P₀ - Pstar) * (Acl ^ (k + 1)) -
          Aclᵀ * (Pk k - Pstar) * Acl =
          Aclᵀ * ((Acl ^ k)ᵀ * (P₀ - Pstar) * (Acl ^ k) - (Pk k - Pstar)) * Acl := by
        rw [pow_succ Acl k, transpose_mul]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      have hsum :
          ((Acl ^ (k + 1))ᵀ * (P₀ - Pstar) * (Acl ^ (k + 1)) - (Pk (k + 1) - Pstar)) =
            (Aclᵀ * ((Acl ^ k)ᵀ * (P₀ - Pstar) * (Acl ^ k) - (Pk k - Pstar)) * Acl) +
              (Aclᵀ * (Pk k - Pstar) * Acl - (riccatiStep Fsᵀ Hᵀ Ws V (Pk k) - Pstar)) := by
        rw [← hconj]
        simp only [Pk, riccatiIter_succ]
        abel
      rw [hsum]
      exact (posSemidef_transpose_mul_mul_real Acl ih).add
        (hstep_up (posSemidef_riccatiIter Fsᵀ Hᵀ hWs hV hP₀ k))
  let D : ℕ → Matrix nx nx ℝ := fun k ↦ Pk k - P0 k
  let Hseq : ℕ → Matrix nx nx ℝ := fun k ↦
    (Pstar + (Acl ^ k)ᵀ * (P₀ - Pstar) * (Acl ^ k)) - P0 k
  have hHD : ∀ k : ℕ, (Hseq k - D k).PosSemidef := fun k ↦ by
    have heq : Hseq k - D k = (Acl ^ k)ᵀ * (P₀ - Pstar) * (Acl ^ k) - (Pk k - Pstar) := by
      dsimp only [Hseq, D]
      abel
    rw [heq]
    exact hhi k
  have hconj_lim : Tendsto (fun k : ℕ ↦ (Acl ^ k)ᵀ * (P₀ - Pstar) * (Acl ^ k)) atTop (𝓝 0) := by
    have hAcl_t : Tendsto (fun k : ℕ ↦ Aclᵀ ^ k) atTop (𝓝 0) :=
      isSchurStable_iff.mp hAcl_stab.transpose
    have hAcl_p : Tendsto (fun k : ℕ ↦ Acl ^ k) atTop (𝓝 0) := isSchurStable_iff.mp hAcl_stab
    simpa only [transpose_pow, Matrix.zero_mul, Matrix.mul_zero] using
      (hAcl_t.mul_const (P₀ - Pstar)).mul hAcl_p
  have hH_lim : Tendsto Hseq atTop (𝓝 0) := by
    simpa only [Hseq, add_zero, sub_self] using
      ((tendsto_const_nhds (x := Pstar)).add hconj_lim).sub hP0_lim
  have hD_lim : Tendsto D atTop (𝓝 0) :=
    tendsto_zero_of_posSemidef_sandwich hlo hHD hH_lim
  have hPk_lim : Tendsto Pk atTop (𝓝 Pstar) := by
    have hadd : Tendsto (fun k ↦ P0 k + D k) atTop (𝓝 (Pstar + 0)) := hP0_lim.add hD_lim
    rw [add_zero] at hadd
    exact hadd.congr fun k ↦ by simp only [D, add_sub_cancel]
  rwa [hiter_eq]

/-- **Global convergence to the canonical Loewner limit from arbitrary PSD initialization**:
under `V.PosDef`, `(W - L * V⁻¹ * Lᵀ).PosSemidef`, `IsDetectable F H`, and
`IsStabilizable (F - L * V⁻¹ * H) (CFC.sqrt (W - L * V⁻¹ * Lᵀ))`, `filterRiccatiIter F H W L V P₀`
converges to `loewnerLim (filterRiccatiIter F H W L V 0)` for every `P₀.PosSemidef`. -/
theorem tendsto_filterRiccatiIter_loewnerLim {F : Matrix nx nx ℝ} {H : Matrix nz nx ℝ}
    {W : Matrix nx nx ℝ} {L : Matrix nx nz ℝ} {V : Matrix nz nz ℝ} {P₀ : Matrix nx nx ℝ}
    (hV : V.PosDef) (hWs : (W - L * V⁻¹ * Lᵀ).PosSemidef)
    (hdet : IsDetectable F H)
    (hstab : IsStabilizable (F - L * V⁻¹ * H) (CFC.sqrt (W - L * V⁻¹ * Lᵀ)))
    (hP₀ : P₀.PosSemidef) :
    Tendsto (filterRiccatiIter F H W L V P₀) atTop
      (𝓝 (loewnerLim (filterRiccatiIter F H W L V 0))) :=
  tendsto_filterRiccatiIter hV hWs hstab
    (isStabilizingFilterDARE_loewnerLim_filterRiccatiIter hV hWs hdet hstab) hP₀

end FilterDAREExistenceAndConvergence

/-! ### 4. Concrete `Fin 2` non-vacuity and cross-covariance sharpness witnesses -/

section FinTwoWitnesses

/-- **Positive `Fin 2` cross-covariance filter DARE witness**: for the unstable plant
$F = \mathrm{diag}(2, 1/2)$, $H = \begin{bmatrix} 1 & 0 \end{bmatrix}$, nonzero cross-covariance
$L = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$, $W = \mathrm{diag}(3/2, 3/4)$, and $V = I_1$:
1. $F \ne 0$, $F$ is not Schur stable, $L \ne 0$, and the joint covariance block
   $\begin{bmatrix} W & L \\ L^\top & V \end{bmatrix}$ and Schur complement $W_s$ are PSD;
2. $(F, H)$ is detectable and $(F_s, \sqrt{W_s})$ is stabilizable;
3. $P^\star = I_2$ is the unique stabilizing filter DARE solution (`IsStabilizingFilterDARE`),
   and `filterRiccatiIter F H W L V P₀` converges to $I_2$ for every $P_0 \succeq 0$;
4. ignoring the cross-covariance shift ($L = 0$) violates the fixed-point equation at $I_2$. -/
theorem filterDARE_crossCovariance_fin_two_witness :
    let F : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1 / 2]
    let H : Matrix (Fin 1) (Fin 2) ℝ := of ![![1, 0]]
    let L : Matrix (Fin 2) (Fin 1) ℝ := of ![![1], ![0]]
    let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3 / 2, 3 / 4]
    let V : Matrix (Fin 1) (Fin 1) ℝ := 1
    F ≠ 0 ∧ ¬ F.IsSchurStable ∧ L ≠ 0 ∧
      V.PosDef ∧ (Matrix.fromBlocks W L Lᵀ V).PosSemidef ∧ (W - L * V⁻¹ * Lᵀ).PosSemidef ∧
      IsDetectable F H ∧
      IsStabilizable (F - L * V⁻¹ * H) (CFC.sqrt (W - L * V⁻¹ * Lᵀ)) ∧
      IsStabilizingFilterDARE F H W L V 1 ∧
      (∀ P₀ : Matrix (Fin 2) (Fin 2) ℝ, P₀.PosSemidef →
        Tendsto (filterRiccatiIter F H W L V P₀) atTop (𝓝 1)) ∧
      filterRiccatiStep F H W 0 V 1 ≠ 1 ∧ ¬ IsStabilizingFilterDARE F H W 0 V 1 := by
  intro F H L W V
  have hF_ne : F ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [F] at h00
  have hF_ns : ¬ F.IsSchurStable := not_isSchurStable_diagonal_fin_two_of_zero_one (by norm_num)
  have hL_ne : L ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [L] at h00
  have hV : V.PosDef := PosDef.one
  have hWs_eq : W - L * V⁻¹ * Lᵀ = diagonal ![1 / 2, 3 / 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, L, V, Matrix.vecHead, Function.swap]; norm_num
  have hWs_pos : (W - L * V⁻¹ * Lᵀ).PosDef := by
    rw [hWs_eq, posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hWs : (W - L * V⁻¹ * Lᵀ).PosSemidef := hWs_pos.posSemidef
  have hcov : (Matrix.fromBlocks W L Lᵀ V).PosSemidef :=
    (fromBlocks_posSemidef_iff_sub_posSemidef W L hV).mpr hWs
  have hdet : IsDetectable F H := by
    refine ⟨of ![![3 / 2], ![0]], ?_⟩
    have hcl : F - of ![![(3 / 2 : ℝ)], ![0]] * H = (1 / 2 : ℝ) • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [F, H]; norm_num
    rw [hcl]
    exact isSchurStable_smul_one (by norm_num)
  have hstab : IsStabilizable (F - L * V⁻¹ * H) (CFC.sqrt (W - L * V⁻¹ * Lᵀ)) :=
    isStabilizable_of_isUnit_right _ (isUnit_cfcSqrt_of_posDef hWs_pos)
  have hS1 : filterInnovCov H V 1 = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [filterInnovCov_def]
    ext i j
    fin_cases i; fin_cases j
    simp [H, V, Matrix.vecHead, Function.swap]
    norm_num
  have hS1_inv : (filterInnovCov H V 1)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hS1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
    norm_num
  have hK1 : filterKalmanGain F H L V 1 = of ![![3 / 2], ![0]] := by
    rw [filterKalmanGain_def, hS1_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [F, H, L, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num
  have hDARE1 : IsStabilizingFilterDARE F H W L V 1 := by
    rw [isStabilizingFilterDARE_iff]
    refine ⟨PosDef.one.posSemidef, ?_, ?_⟩
    · rw [filterRiccatiStep_def, hK1, hS1]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [F, W, Matrix.vecHead, Function.swap] <;> norm_num
    · have hcl : F - filterKalmanGain F H L V 1 * H = (1 / 2 : ℝ) • 1 := by
        rw [hK1]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [F, H]; norm_num
      rw [hcl]
      exact isSchurStable_smul_one (by norm_num)
  have hconv : ∀ P₀ : Matrix (Fin 2) (Fin 2) ℝ, P₀.PosSemidef →
      Tendsto (filterRiccatiIter F H W L V P₀) atTop (𝓝 1) :=
    fun P₀ hP₀ ↦ tendsto_filterRiccatiIter hV hWs hstab hDARE1 hP₀
  have hK0 : filterKalmanGain F H 0 V 1 = of ![![1], ![0]] := by
    rw [filterKalmanGain_def, hS1_inv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [F, H, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hstep0_ne : filterRiccatiStep F H W 0 V 1 ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    rw [filterRiccatiStep_def, hK0, hS1] at h00
    simp [F, W, Matrix.vecHead, Function.swap] at h00
    norm_num at h00
  have hnDARE0 : ¬ IsStabilizingFilterDARE F H W 0 V 1 := fun h ↦
    hstep0_ne (isStabilizingFilterDARE_iff.mp h).2.1
  exact ⟨hF_ne, hF_ns, hL_ne, hV, hcov, hWs, hdet, hstab, hDARE1, hconv, hstep0_ne, hnDARE0⟩

/-- **Sharpness `Fin 2` witness showing cross-covariance shift can destroy stabilizability**:
for $F = \mathrm{diag}(2, 1/2)$, $H = \begin{bmatrix} 1 & 0 \end{bmatrix}$,
$L = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$, $W = \mathrm{diag}(1, 3/4)$, and $V = I_1$:
1. $V \succ 0$, the joint covariance block $\begin{bmatrix} W & L \\ L^\top & V \end{bmatrix}$ and
   Schur complement $W_s = \mathrm{diag}(0, 3/4)$ are PSD, $(F, H)$ is detectable, and the
   unshifted pair $(F, \sqrt{W})$ is stabilizable so a stabilizing filter DARE solution exists
   when $L = 0$;
2. under the nonzero cross-covariance $L$, $(F_s, \sqrt{W_s})$ fails to be stabilizable;
3. $P_{\mathrm{fp}} = \mathrm{diag}(0, 1) \succeq 0$ solves the algebraic fixed-point equation
   `filterRiccatiStep F H W L V P_fp = P_fp`, yet is not stabilizing;
4. no matrix $P \in M_2(\mathbb{R})$ satisfies `IsStabilizingFilterDARE F H W L V P`. -/
theorem filterDARE_crossCovariance_shift_sharpness_fin_two_witness :
    let F : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 1 / 2]
    let H : Matrix (Fin 1) (Fin 2) ℝ := of ![![1, 0]]
    let L : Matrix (Fin 2) (Fin 1) ℝ := of ![![1], ![0]]
    let W : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 3 / 4]
    let V : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Pfp : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
    V.PosDef ∧ (Matrix.fromBlocks W L Lᵀ V).PosSemidef ∧ (W - L * V⁻¹ * Lᵀ).PosSemidef ∧
      IsDetectable F H ∧ IsStabilizable F (CFC.sqrt W) ∧
      (∃ Pu : Matrix (Fin 2) (Fin 2) ℝ, IsStabilizingFilterDARE F H W 0 V Pu) ∧
      ¬ IsStabilizable (F - L * V⁻¹ * H) (CFC.sqrt (W - L * V⁻¹ * Lᵀ)) ∧
      Pfp.PosSemidef ∧ filterRiccatiStep F H W L V Pfp = Pfp ∧
      ¬ IsStabilizingFilterDARE F H W L V Pfp ∧
      ∀ P : Matrix (Fin 2) (Fin 2) ℝ, ¬ IsStabilizingFilterDARE F H W L V P := by
  intro F H L W V Pfp
  have hV : V.PosDef := PosDef.one
  have hW_pos : W.PosDef := by
    rw [posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hWs_eq : W - L * V⁻¹ * Lᵀ = diagonal ![0, 3 / 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W, L, V, Matrix.vecHead, Function.swap]
  have hFs_eq : F - L * V⁻¹ * H = diagonal ![1, 1 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [F, H, L, V]; norm_num
  have hWs : (W - L * V⁻¹ * Lᵀ).PosSemidef := by
    rw [hWs_eq, posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hcov : (Matrix.fromBlocks W L Lᵀ V).PosSemidef :=
    (fromBlocks_posSemidef_iff_sub_posSemidef W L hV).mpr hWs
  have hdet : IsDetectable F H := by
    refine ⟨of ![![3 / 2], ![0]], ?_⟩
    have hcl : F - of ![![(3 / 2 : ℝ)], ![0]] * H = (1 / 2 : ℝ) • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [F, H]; norm_num
    rw [hcl]
    exact isSchurStable_smul_one (by norm_num)
  have hstab_unshifted : IsStabilizable F (CFC.sqrt W) :=
    isStabilizable_of_isUnit_right F (isUnit_cfcSqrt_of_posDef hW_pos)
  have hex_unshifted : ∃ Pu : Matrix (Fin 2) (Fin 2) ℝ, IsStabilizingFilterDARE F H W 0 V Pu := by
    have hW0 : (W - (0 : Matrix (Fin 2) (Fin 1) ℝ) * V⁻¹ * 0ᵀ).PosSemidef := by
      simpa using hW_pos.posSemidef
    have hstab0 : IsStabilizable (F - (0 : Matrix (Fin 2) (Fin 1) ℝ) * V⁻¹ * H)
        (CFC.sqrt (W - (0 : Matrix (Fin 2) (Fin 1) ℝ) * V⁻¹ * 0ᵀ)) := by
      simpa using hstab_unshifted
    exact (existsUnique_isStabilizingFilterDARE hV hW0 hdet hstab0).exists
  have hn_stab : ¬ IsStabilizable (F - L * V⁻¹ * H) (CFC.sqrt (W - L * V⁻¹ * Lᵀ)) := by
    rw [isStabilizable_iff]
    rintro ⟨K, hK⟩
    let Cs := CFC.sqrt (W - L * V⁻¹ * Lᵀ)
    have hCs_symm : Csᵀ = Cs := by
      rw [← conjTranspose_eq_transpose_of_trivial,
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian.eq]
    have hCs : Csᵀ * Cs = W - L * V⁻¹ * Lᵀ := by
      rw [hCs_symm]
      exact CFC.sqrt_mul_sqrt_self _ hWs.nonneg
    let e₀ : Fin 2 → ℝ := Pi.single 0 1
    have hCs_e0 : Cs *ᵥ e₀ = 0 := by
      have hdot : (Cs *ᵥ e₀) ⬝ᵥ (Cs *ᵥ e₀) = 0 := by
        calc
          (Cs *ᵥ e₀) ⬝ᵥ (Cs *ᵥ e₀)
              = e₀ ⬝ᵥ ((Csᵀ * Cs) *ᵥ e₀) := by
                rw [← mulVec_mulVec, dotProduct_mulVec e₀ Csᵀ, vecMul_transpose]
          _ = (W - L * V⁻¹ * Lᵀ) 0 0 := by
                rw [hCs]
                simp [e₀, mulVec_single, single_dotProduct]
          _ = 0 := by rw [hWs_eq]; simp
      exact dotProduct_self_eq_zero.mp hdot
    have hCsT_e0 : Csᵀ *ᵥ e₀ = 0 := by rw [hCs_symm]; exact hCs_e0
    have hcl_e0 : ((F - L * V⁻¹ * H - Cs * K)ᵀ) *ᵥ e₀ = e₀ := by
      rw [transpose_sub, transpose_mul, sub_mulVec, hFs_eq, ← mulVec_mulVec, hCsT_e0,
        mulVec_zero, sub_zero]
      ext i
      fin_cases i <;> simp [e₀, mulVec_single]
    have hpow_e0 : ∀ k : ℕ, (((F - L * V⁻¹ * H - Cs * K)ᵀ) ^ k) *ᵥ e₀ = e₀ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, hcl_e0]
    have htend := isSchurStable_iff.mp hK.transpose
    have hlim : Tendsto (fun k : ℕ ↦ (((F - L * V⁻¹ * H - Cs * K)ᵀ) ^ k) *ᵥ e₀)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mulVec] using
        ((by fun_prop : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M *ᵥ e₀).tendsto 0).comp
          htend
    have he0_zero : e₀ = 0 :=
      (tendsto_nhds_unique (hlim.congr fun k ↦ hpow_e0 k) (tendsto_const_nhds (x := e₀))).symm
    have h0 : (1 : ℝ) = 0 := by simpa [e₀] using congrFun he0_zero 0
    exact one_ne_zero h0
  have hPfp_psd : Pfp.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hSfp : filterInnovCov H V Pfp = 1 := by
    rw [filterInnovCov_def]
    ext i j
    fin_cases i; fin_cases j
    simp [H, V, Pfp, Matrix.vecMul, dotProduct, Function.swap]
  have hKfp : filterKalmanGain F H L V Pfp = L := by
    rw [filterKalmanGain_def, hSfp, inv_one, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [F, H, L, Pfp, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  have hfp_eq : filterRiccatiStep F H W L V Pfp = Pfp := by
    rw [filterRiccatiStep_def, hKfp, hSfp, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [F, W, L, Pfp, Matrix.vecHead, Function.swap]; norm_num
  have hn_fp : ¬ IsStabilizingFilterDARE F H W L V Pfp := by
    rw [isStabilizingFilterDARE_iff]
    rintro ⟨-, -, hstab⟩
    have hcl_eq : F - filterKalmanGain F H L V Pfp * H = F - L * V⁻¹ * H := by
      rw [hKfp]
      simp [V]
    rw [hcl_eq, hFs_eq] at hstab
    exact not_isSchurStable_diagonal_fin_two_of_zero_one le_rfl hstab
  have hno_sol : ∀ P : Matrix (Fin 2) (Fin 2) ℝ, ¬ IsStabilizingFilterDARE F H W L V P := by
    intro P hP
    have hDARE := (isStabilizingFilterDARE_iff_isStabilizingDARE F H W L hV P).mp hP
    obtain ⟨hP_psd, hP_fp, hP_stab⟩ := isStabilizingDARE_iff.mp hDARE
    have hP_symm : P.IsSymm := hP_psd.isHermitian.isSymm
    let s : ℝ := P 0 0 + 1
    have hs_pos : 0 < s := by
      have h00 : 0 ≤ P 0 0 := hP_psd.diag_nonneg
      dsimp only [s]
      linarith
    have hS : lqrControlHessian Hᵀ V P = s • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [lqrControlHessian_def]
      ext i j
      fin_cases i; fin_cases j
      simp [H, V, s, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
      linarith
    have hS_inv : (lqrControlHessian Hᵀ V P)⁻¹ = s⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hS, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs_pos.ne',
        one_smul, Matrix.one_mul]
    have hfp00 := congrFun (congrFun hP_fp 0) 0
    rw [riccatiStep_def, hS_inv, hWs_eq, hFs_eq] at hfp00
    simp only [transpose_transpose, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      diagonal_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      H, of_apply, Matrix.cons_val_zero] at hfp00
    norm_num at hfp00
    have hP00_zero : P 0 0 = 0 := by
      rcases hfp00 with (h0 | hs0) | h0
      · exact h0
      · exact absurd hs0 hs_pos.ne'
      · exact h0
    let e₀ : Fin 2 → ℝ := Pi.single 0 1
    have hP_e0 : P *ᵥ e₀ = 0 := by
      refine hP_psd.dotProduct_mulVec_zero_iff.mp ?_
      simpa [e₀, mulVec_single, single_dotProduct] using hP00_zero
    have hHP : H * P = 0 := by
      ext i j
      fin_cases i
      have h0j : (P *ᵥ e₀) j = 0 := congrFun hP_e0 j
      have hsymm0j : P 0 j = P j 0 := by simpa using (hP_symm.apply 0 j).symm
      simp only [H, Matrix.mul_apply, of_apply, Fin.sum_univ_two, Matrix.zero_apply]
      simpa [e₀, mulVec_single, hsymm0j] using h0j
    have hK_zero : lqrGain (F - L * V⁻¹ * H)ᵀ Hᵀ V P = 0 := by
      rw [lqrGain_def, transpose_transpose, hHP, Matrix.zero_mul, Matrix.mul_zero]
    rw [hK_zero, Matrix.mul_zero, sub_zero, isSchurStable_transpose_iff, hFs_eq] at hP_stab
    exact not_isSchurStable_diagonal_fin_two_of_zero_one le_rfl hP_stab
  exact ⟨hV, hcov, hWs, hdet, hstab_unshifted, hex_unshifted, hn_stab, hPfp_psd, hfp_eq, hn_fp,
    hno_sol⟩

end FinTwoWitnesses

end Matrix
