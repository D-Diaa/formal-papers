module

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Topology.Grassmannian.ChordalMetric
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Euclidean Ball Packing, Stiefel Local Charts, and Gilbert--Varshamov Codes

This module establishes finite packing lower bounds and local orthogonal-frame chart estimates
used in minimax lower bounds on Stiefel and Grassmannian manifolds:

1. **Euclidean Closed-Ball Packing (`Metric.exists_finset_closedBall_packing_card_ge`)**: in any
   `D`-dimensional real inner-product space `E`, a closed ball of radius `R > 0` contains a
   `(c * R)`-separated finite subset (`0 < c ≤ 1`) of cardinality at least `(1 / c) ^ D`.
2. **Stiefel Local Chart (`Matrix.stiefelChart`)**: for `M : Matrix (Fin m) (Fin r) ℝ` with
   `Matrix.spectralNorm M < 1`, stacking `stiefelSqrt M = CFC.sqrt (1 - Mᵀ * M)` above `M` yields
   an orthonormal-column frame `stiefelChart M : Matrix (Fin (r + m)) (Fin r) ℝ` whose anchor
   projector distance satisfies `‖P_M - P_0‖_F ^ 2 = 2 * ‖M‖_F ^ 2`, whose pairwise projector
   spectral gap satisfies `((3 / 8) / √r) * ‖M₁ - M₂‖_F ≤ spectralNorm (P_{M₁} - P_{M₂})` on
   `‖M_i‖_F ≤ ε ≤ 1 / 4`, and which yields an explicit `2 ^ (m * r)`-point Stiefel packing,
   together with its `TauCeti.finiteGrassmannian.chordalDist` bridge.
3. **Gilbert--Varshamov Binary Hamming Packing (`Finset.exists_finset_hamming_packing`)**: for every
   `r ≥ 8`, `{0, 1}^r` admits a binary code of size at least `2 ^ (r / 8)` with pairwise Hamming
   distance at least `r / 8`.

## Main declarations

* `Metric.exists_finset_closedBall_packing_card_ge`: Euclidean closed-ball packing lower bound.
* `Matrix.stiefelSqrt`, `Matrix.stiefelChart`, `Matrix.stiefelChart_castAdd`,
  `Matrix.stiefelChart_natAdd`, `Matrix.transpose_mul_stiefelChart_eq_one`,
  `Matrix.isOrthonormalCols_stiefelChart`, `Matrix.frobenius_norm_sq_stiefelChart_sub_anchor`,
  `Matrix.spectralNorm_stiefelChart_sub_ge`, `Matrix.exists_finset_stiefel_packing`: Stiefel
  local chart, anchor Frobenius identity, spectral separation, and packing existence.
* `TauCeti.finiteGrassmannian.stiefelChartSubspace`,
  `TauCeti.finiteGrassmannian.chordalDist_stiefelChartSubspace_anchor`: Grassmannian bridge.
* `Finset.exists_finset_hamming_packing`: Gilbert--Varshamov binary Hamming packing bound.
* `Matrix.stiefelChart_one_one_witness`, `Finset.hamming_packing_eight_witness`: concrete
  non-vacuity witnesses.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

/-! ### 1. Euclidean Closed-Ball Volume Packing -/

namespace Metric

open MeasureTheory
open scoped ENNReal

private lemma exists_finset_euclideanSpace_closedBall_packing {D : ℕ} (hD : 0 < D)
    {R c : ℝ} (hR : 0 < R) (hc0 : 0 < c) :
    ∃ S : Finset (EuclideanSpace ℝ (Fin D)),
      (∀ x ∈ S, ‖x‖ ≤ R) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c * R ≤ ‖x - y‖) ∧
      (1 / c) ^ D ≤ (S.card : ℝ) := by
  classical
  let V := EuclideanSpace ℝ (Fin D)
  have hneD : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  have hδ : 0 < c * R := mul_pos hc0 hR
  obtain ⟨t0, ht0_fin, ht0_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_closedBall (0 : V) R).totallyBounded
      (c * R / 2) (half_pos hδ)
  let t : Finset V := ht0_fin.toFinset
  have ht : Metric.closedBall (0 : V) R ⊆ ⋃ y ∈ t, Metric.ball y (c * R / 2) := by
    intro x hx
    have hx' := ht0_cov hx
    simp only [Set.mem_iUnion] at hx' ⊢
    obtain ⟨y, hy, hyx⟩ := hx'
    exact ⟨y, ht0_fin.mem_toFinset.mpr hy, hyx⟩
  have hcard_le : ∀ A : Finset V, (∀ x ∈ A, ‖x‖ ≤ R) →
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → c * R ≤ ‖x - y‖) → A.card ≤ t.card := by
    intro A hA_ball hA_sep
    have hinj : ∀ x ∈ A, ∃ i ∈ t, x ∈ Metric.ball i (c * R / 2) := fun x hx ↦ by
      have hx' : x ∈ Metric.closedBall (0 : V) R := by simpa [Metric.closedBall] using hA_ball x hx
      simpa [Set.mem_iUnion] using ht hx'
    let f : V → V := fun x ↦ if hx : x ∈ A then (hinj x hx).choose else 0
    have hf_eq : ∀ x (hx : x ∈ A), f x = (hinj x hx).choose := fun x hx ↦ by
      dsimp only [f]; split_ifs; rfl
    refine Finset.card_le_card_of_injOn f (fun x hx ↦ by
      rw [hf_eq x hx]; exact (hinj x hx).choose_spec.1) fun x hx y hy hxy ↦ ?_
    by_contra hne
    have hdist : dist x y < c * R := by
      have h1 : dist x (f x) < c * R / 2 := by
        rw [hf_eq x hx]; exact Metric.mem_ball.mp (hinj x hx).choose_spec.2
      have h2 : dist y (f y) < c * R / 2 := by
        rw [hf_eq y hy]; exact Metric.mem_ball.mp (hinj y hy).choose_spec.2
      rw [hxy] at h1
      linarith [dist_triangle_right x y (f y)]
    rw [dist_eq_norm] at hdist
    linarith [hA_sep x hx y hy hne]
  let P : ℕ → Prop := fun n ↦ ∀ A : Finset V, (∀ x ∈ A, ‖x‖ ≤ R) →
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → c * R ≤ ‖x - y‖) → A.card ≤ n
  have hP_ex : ∃ n, P n := ⟨t.card, hcard_le⟩
  let n₀ := Nat.find hP_ex
  have hn₀_spec : P n₀ := Nat.find_spec hP_ex
  obtain ⟨S, hS_ball, hS_sep, hS_card⟩ :
      ∃ S : Finset V, (∀ x ∈ S, ‖x‖ ≤ R) ∧
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c * R ≤ ‖x - y‖) ∧ S.card = n₀ := by
    by_cases hn0 : n₀ = 0
    · exact ⟨∅, by simp, by simp, hn0.symm⟩
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hnot : ¬ P m := Nat.find_min hP_ex (by omega)
      dsimp only [P] at hnot
      push Not at hnot
      obtain ⟨S, hSb, hSs, hSc⟩ := hnot
      have hSle := hn₀_spec S hSb hSs
      exact ⟨S, hSb, hSs, by omega⟩
  have hcover : Metric.closedBall (0 : V) R ⊆ ⋃ x ∈ S, Metric.closedBall x (c * R) := by
    intro z hz
    by_contra hnot
    simp only [Set.mem_iUnion, Metric.mem_closedBall, not_exists, not_le] at hnot
    have hz_not : z ∉ S := fun hzS ↦ by
      have hlt := hnot z hzS
      rw [dist_self] at hlt
      linarith
    have hS1_ball : ∀ x ∈ insert z S, ‖x‖ ≤ R := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · simpa [Metric.closedBall] using hz
      · exact hS_ball x hxS
    have hS1_sep : ∀ x ∈ insert z S, ∀ y ∈ insert z S, x ≠ y → c * R ≤ ‖x - y‖ := by
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxS <;>
        rcases Finset.mem_insert.mp hy with rfl | hyS
      · exact (hxy rfl).elim
      · rw [← dist_eq_norm]; exact (hnot y hyS).le
      · rw [← dist_eq_norm, dist_comm]; exact (hnot x hxS).le
      · exact hS_sep x hxS y hyS hxy
    have hle := hn₀_spec (insert z S) hS1_ball hS1_sep
    rw [Finset.card_insert_of_notMem hz_not, hS_card] at hle
    omega
  have hvol_le : volume (Metric.closedBall (0 : V) R) ≤
      ∑ x ∈ S, volume (Metric.closedBall x (c * R)) :=
    (measure_mono hcover).trans (measure_biUnion_finset_le S fun x ↦ Metric.closedBall x (c * R))
  let C : ℝ≥0∞ := ENNReal.ofReal (√Real.pi ^ D / Real.Gamma (D / 2 + 1))
  have hC_pos : 0 < C := ENNReal.ofReal_pos.mpr <|
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) D)
      (Real.Gamma_pos_of_pos (by positivity))
  have hC_top : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hvol0 : volume (Metric.closedBall (0 : V) R) = ENNReal.ofReal R ^ D * C := by
    simpa [V, C] using EuclideanSpace.volume_closedBall (Fin D) (0 : V) R
  have hvolx : ∀ x : V, volume (Metric.closedBall x (c * R)) =
      ENNReal.ofReal c ^ D * (ENNReal.ofReal R ^ D * C) := fun x ↦ by
    rw [EuclideanSpace.volume_closedBall (Fin D) x (c * R), ENNReal.ofReal_mul hc0.le, mul_pow]
    simp only [Fintype.card_fin, C, mul_assoc]
  rw [hvol0, Finset.sum_congr rfl fun x _ ↦ hvolx x, Finset.sum_const, nsmul_eq_mul] at hvol_le
  have hR_pos : 0 < ENNReal.ofReal R ^ D := ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hR) D
  have hR_top : ENNReal.ofReal R ^ D ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hRC_pos : 0 < ENNReal.ofReal R ^ D * C := ENNReal.mul_pos hR_pos.ne' hC_pos.ne'
  have hRC_top : ENNReal.ofReal R ^ D * C ≠ ⊤ := ENNReal.mul_ne_top hR_top hC_top
  have hone_le : (1 : ℝ≥0∞) ≤ (S.card : ℝ≥0∞) * ENNReal.ofReal c ^ D := by
    have hmul : 1 * (ENNReal.ofReal R ^ D * C) ≤
        ((S.card : ℝ≥0∞) * ENNReal.ofReal c ^ D) * (ENNReal.ofReal R ^ D * C) := by
      rw [one_mul, mul_assoc]
      exact hvol_le
    exact (ENNReal.mul_le_mul_iff_left hRC_pos.ne' hRC_top).mp hmul
  have hone_real : (1 : ℝ) ≤ (S.card : ℝ) * c ^ D := by
    have h1 : ENNReal.ofReal (1 : ℝ) ≤ ENNReal.ofReal ((S.card : ℝ) * c ^ D) := by
      simpa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow hc0.le] using hone_le
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  refine ⟨S, hS_ball, hS_sep, ?_⟩
  rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ (pow_pos hc0 D)]
  exact hone_real

/-- **Euclidean Closed-Ball Packing Lower Bound**: in any `D`-dimensional real inner-product space
`E`, for every radius `R > 0` and separation ratio `0 < c ≤ 1`, there exists a finite subset
`S : Finset E` contained in the closed ball of radius `R` around `0` whose distinct elements are
pair-wise separated by at least `c * R`, with `(1 / c) ^ D ≤ S.card`. -/
theorem exists_finset_closedBall_packing_card_ge
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R c : ℝ} (hR : 0 < R) (hc0 : 0 < c) (_hc1 : c ≤ 1) :
    ∃ S : Finset E,
      (∀ x ∈ S, ‖x‖ ≤ R) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → c * R ≤ ‖x - y‖) ∧
      (1 / c) ^ (Module.finrank ℝ E) ≤ (S.card : ℝ) := by
  classical
  set D : ℕ := Module.finrank ℝ E
  by_cases hD : D = 0
  · refine ⟨{0}, fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton.mp hx, norm_zero]; exact hR.le
    · rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy; exact (hxy rfl).elim
    · simp [hD]
  · obtain ⟨S₀, hS₀_ball, hS₀_sep, hS₀_card⟩ :=
      exists_finset_euclideanSpace_closedBall_packing (Nat.pos_of_ne_zero hD) hR hc0
    let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) := (stdOrthonormalBasis ℝ E).repr
    refine ⟨S₀.image e.symm, fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, ?_⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      rw [e.symm.norm_map]; exact hS₀_ball z hz
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      have hzw : z ≠ w := fun h ↦ hxy (congrArg e.symm h)
      rw [← map_sub, e.symm.norm_map]; exact hS₀_sep z hz w hw hzw
    · rw [Finset.card_image_of_injective S₀ e.symm.injective]; exact hS₀_card

end Metric

/-! ### 2. Stiefel Manifold Local Chart and Packing -/

namespace Matrix

open scoped Matrix.Norms.Frobenius MatrixOrder

section PrivateHelpers

private theorem toEuclideanLin_coord {m n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) (i : m) :
    (A.toEuclideanLin x).ofLp i = (A *ᵥ x.ofLp) i := rfl

private theorem mul_toEuclideanLin_eq {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private theorem one_toEuclideanLin_apply {m : Type*} [Fintype m] [DecidableEq m]
    (x : EuclideanSpace ℝ m) : (1 : Matrix m m ℝ).toEuclideanLin x = x := by
  ext i; exact congrFun (Matrix.one_mulVec x.ofLp) i

private theorem inner_toEuclideanLin_transpose {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) (y : EuclideanSpace ℝ m) :
    ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ := by
  have hconj : Aᵀ = Aᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
  rw [hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private theorem frobenius_norm_sq_eq_sum_sq_local {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private theorem frobenius_norm_sq_eq_trace_local {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [frobenius_norm_sq_eq_sum_sq_local, Finset.sum_comm]; simp [Matrix.trace, Matrix.mul_apply, sq]

private theorem posSemidef_one_sub_transpose_mul_self {m r : ℕ}
    {M : Matrix (Fin m) (Fin r) ℝ} (hM : spectralNorm M < 1) :
    (1 - Mᵀ * M : Matrix (Fin r) (Fin r) ℝ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
             simp [transpose_sub, transpose_mul], fun x ↦ ?_⟩
  let vx : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 x
  have hdot : star x ⬝ᵥ ((1 - Mᵀ * M) *ᵥ x) = ‖vx‖ ^ 2 - ‖M.toEuclideanLin vx‖ ^ 2 := by
    have h1 : star x ⬝ᵥ ((1 - Mᵀ * M) *ᵥ x) = ⟪vx, (1 - Mᵀ * M).toEuclideanLin vx⟫_ℝ := by
      simp only [vx, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, star_trivial,
        toEuclideanLin_coord]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [h1, map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply, inner_sub_right,
      real_inner_self_eq_norm_sq, mul_toEuclideanLin_eq, ← inner_toEuclideanLin_transpose,
      real_inner_self_eq_norm_sq]
  have hnorm : ‖M.toEuclideanLin vx‖ ≤ 1 * ‖vx‖ :=
    (norm_toEuclideanLin_le_spectralNorm M vx).trans
      (mul_le_mul_of_nonneg_right hM.le (norm_nonneg vx))
  have hsq : ‖M.toEuclideanLin vx‖ ^ 2 ≤ ‖vx‖ ^ 2 := by
    simpa [one_mul] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  linarith

private lemma posSemidef_orth_diag_local {k : ℕ} {P : Matrix (Fin k) (Fin k) ℝ}
    (hP : P.PosSemidef) : ∃ (Qm : Matrix (Fin k) (Fin k) ℝ) (d : Fin k → ℝ),
      Qmᵀ * Qm = 1 ∧ Qm * Qmᵀ = 1 ∧ (∀ i, 0 ≤ d i) ∧ P = Qm * diagonal d * Qmᵀ := by
  let U := hP.isHermitian.eigenvectorUnitary
  refine ⟨U, hP.isHermitian.eigenvalues,
    by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp U.property,
    by simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff.mp U.property,
    hP.eigenvalues_nonneg, ?_⟩
  simpa only [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp,
    Matrix.mul_assoc] using hP.isHermitian.spectral_theorem

end PrivateHelpers

/-- Canonical symmetric square root `(1 - Mᵀ * M)^{1/2}` for the Stiefel local chart. -/
noncomputable def stiefelSqrt {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  CFC.sqrt (1 - Mᵀ * M)

/-- Definitional expansion of `Matrix.stiefelSqrt`. -/
theorem stiefelSqrt_def {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) :
    stiefelSqrt M = CFC.sqrt (1 - Mᵀ * M) := rfl

/-- `Matrix.stiefelSqrt 0 = 1`. -/
@[simp] theorem stiefelSqrt_zero (m r : ℕ) :
    stiefelSqrt (0 : Matrix (Fin m) (Fin r) ℝ) = 1 := by
  simp [stiefelSqrt_def]

/-- `Matrix.stiefelSqrt M` is always symmetric. -/
@[simp] theorem transpose_stiefelSqrt {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) :
    (stiefelSqrt M)ᵀ = stiefelSqrt M := by
  rw [stiefelSqrt_def, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - Mᵀ * M))).isHermitian.eq

private theorem stiefelSqrt_apply_comm {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) (i j : Fin r) :
    stiefelSqrt M i j = stiefelSqrt M j i := by
  rw [← transpose_apply (stiefelSqrt M) j i, transpose_stiefelSqrt M]

/-- When `spectralNorm M < 1`, `stiefelSqrt M * stiefelSqrt M = 1 - Mᵀ * M`. -/
theorem stiefelSqrt_mul_self {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℝ}
    (hM : spectralNorm M < 1) :
    stiefelSqrt M * stiefelSqrt M = 1 - Mᵀ * M :=
  CFC.sqrt_mul_sqrt_self (1 - Mᵀ * M) (posSemidef_one_sub_transpose_mul_self hM).nonneg

/-- Quadratic and norm lower bounds for `stiefelSqrt M` under `‖M‖ ≤ ε < 1`. -/
private theorem stiefelSqrt_quad_and_norm_ge {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℝ}
    {ε : ℝ} (hM : ‖M‖ ≤ ε) (hε1 : ε < 1) :
    let α := Real.sqrt (1 - ε ^ 2)
    (∀ v : EuclideanSpace ℝ (Fin r), α * ‖v‖ ^ 2 ≤ ⟪v, (stiefelSqrt M).toEuclideanLin v⟫_ℝ) ∧
    (∀ v : EuclideanSpace ℝ (Fin r), α * ‖v‖ ≤ ‖(stiefelSqrt M).toEuclideanLin v‖) := by
  intro α
  have hspec : spectralNorm M < 1 := (spectralNorm_le_frobenius_norm M).trans_lt (hM.trans_lt hε1)
  have hS_psd : (stiefelSqrt M).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - Mᵀ * M))
  obtain ⟨Qm, d, hQl, hQr, hd_nn, hS_eq⟩ := posSemidef_orth_diag_local hS_psd
  have hQorth : Qm.IsOrthonormalCols := isOrthonormalCols_iff.mpr hQl
  have hQTorth : Qmᵀ.IsOrthonormalCols := isOrthonormalCols_iff.mpr (by simpa using hQr)
  have h1M_eq : (1 - Mᵀ * M : Matrix (Fin r) (Fin r) ℝ) =
      Qm * diagonal (fun i ↦ d i ^ 2) * Qmᵀ := by
    rw [← stiefelSqrt_mul_self hspec]
    conv_lhs => rw [hS_eq]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qmᵀ, ← Matrix.mul_assoc Qmᵀ, hQl, Matrix.one_mul,
      Matrix.mul_assoc Qm, ← Matrix.mul_assoc (diagonal d), diagonal_mul_diagonal,
      ← Matrix.mul_assoc, show (fun i ↦ d i * d i) = (fun i ↦ d i ^ 2) from
        funext fun i ↦ (sq (d i)).symm]
  have h1ε_nn : 0 ≤ 1 - ε ^ 2 := by nlinarith [norm_nonneg M]
  have hα_nn : 0 ≤ α := Real.sqrt_nonneg _
  have hd_ge : ∀ i, α ≤ d i := fun i ↦ by
    let e := Qm.toEuclideanLin (EuclideanSpace.single i 1)
    have he_norm : ‖e‖ = 1 := by rw [hQorth.norm_toEuclideanLin]; simp
    have hdiag_e : (diagonal (fun j ↦ d j ^ 2)).toEuclideanLin (EuclideanSpace.single i 1) =
        d i ^ 2 • EuclideanSpace.single i 1 := by
      ext j; by_cases hji : j = i <;> simp [hji, toEuclideanLin_coord, Matrix.mulVec_diagonal]
    have h1Me : (1 - Mᵀ * M).toEuclideanLin e = d i ^ 2 • e := by
      dsimp only [e]
      rw [h1M_eq, mul_toEuclideanLin_eq, mul_toEuclideanLin_eq, ← mul_toEuclideanLin_eq Qmᵀ Qm,
        hQl, one_toEuclideanLin_apply, hdiag_e, map_smul]
    have hq1 : ⟪e, (1 - Mᵀ * M).toEuclideanLin e⟫_ℝ = d i ^ 2 := by
      rw [h1Me, inner_smul_right, real_inner_self_eq_norm_sq, he_norm, one_pow, mul_one]
    have hq2 : 1 - ε ^ 2 ≤ ⟪e, (1 - Mᵀ * M).toEuclideanLin e⟫_ℝ := by
      rw [map_sub, LinearMap.sub_apply, one_toEuclideanLin_apply, inner_sub_right,
        real_inner_self_eq_norm_sq, mul_toEuclideanLin_eq, ← inner_toEuclideanLin_transpose,
        real_inner_self_eq_norm_sq, he_norm, one_pow]
      have hMe : ‖M.toEuclideanLin e‖ ≤ ε := by
        simpa [he_norm] using (norm_toEuclideanLin_le_spectralNorm M e).trans
          (mul_le_mul_of_nonneg_right ((spectralNorm_le_frobenius_norm M).trans hM)
            (norm_nonneg e))
      nlinarith [norm_nonneg (M.toEuclideanLin e), norm_nonneg M]
    rw [← Real.sqrt_sq (hd_nn i)]
    exact Real.sqrt_le_sqrt (hq1 ▸ hq2)
  have hdiag_inner : ∀ (f : Fin r → ℝ) (w : EuclideanSpace ℝ (Fin r)),
      ⟪w, (diagonal f).toEuclideanLin w⟫_ℝ = ∑ i, f i * (w.ofLp i) ^ 2 := fun f w ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_coord,
      Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
  · let w := Qmᵀ.toEuclideanLin v
    have hv_norm : ‖w‖ = ‖v‖ := hQTorth.norm_toEuclideanLin v
    have hinner : ⟪v, (stiefelSqrt M).toEuclideanLin v⟫_ℝ = ∑ i, d i * (w.ofLp i) ^ 2 := by
      have hcomm : ⟪v, (Qm * diagonal d * Qmᵀ).toEuclideanLin v⟫_ℝ =
          ⟪w, (diagonal d).toEuclideanLin w⟫_ℝ := by
        simp only [w, Matrix.mul_assoc, mul_toEuclideanLin_eq]
        nth_rewrite 1 [← transpose_transpose Qm]
        rw [inner_toEuclideanLin_transpose]
      rw [hS_eq, hcomm, hdiag_inner]
    rw [hinner, ← hv_norm, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (hd_ge i) (sq_nonneg _)
  · let w := Qmᵀ.toEuclideanLin v
    have hv_norm : ‖w‖ = ‖v‖ := hQTorth.norm_toEuclideanLin v
    rw [show ‖(stiefelSqrt M).toEuclideanLin v‖ = ‖(diagonal d).toEuclideanLin w‖ by
      simp only [hS_eq, Matrix.mul_assoc, mul_toEuclideanLin_eq]; rw [hQorth.norm_toEuclideanLin]]
    refine (sq_le_sq₀ (mul_nonneg hα_nn (norm_nonneg v)) (norm_nonneg _)).mp ?_
    rw [mul_pow, ← hv_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [toEuclideanLin_coord, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hα_nn (hd_ge i) 2) (sq_nonneg _)

/-- When `spectralNorm M < 1`, `spectralNorm (1 - stiefelSqrt M) ≤ spectralNorm M ^ 2`. -/
theorem spectralNorm_one_sub_stiefelSqrt_le {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℝ}
    (hM : spectralNorm M < 1) :
    spectralNorm (1 - stiefelSqrt M) ≤ spectralNorm M ^ 2 := by
  let S₁ : Matrix (Fin r) (Fin r) ℝ := 1 + stiefelSqrt M
  have hS₁_symm : S₁ᵀ = S₁ := by simp [S₁]
  have hS_psd : (stiefelSqrt M).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1 - Mᵀ * M))
  have hS₁_quad : ∀ x : EuclideanSpace ℝ (Fin r),
      (1 : ℝ) ^ 2 * ‖x‖ ^ 2 ≤ ⟪x, S₁.toEuclideanLin x⟫_ℝ := fun x ↦ by
    have hnn : 0 ≤ ⟪x, (stiefelSqrt M).toEuclideanLin x⟫_ℝ := by
      have hdot := hS_psd.dotProduct_mulVec_nonneg x.ofLp
      have heq : star x.ofLp ⬝ᵥ ((stiefelSqrt M) *ᵥ x.ofLp) =
          ⟪x, (stiefelSqrt M).toEuclideanLin x⟫_ℝ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, star_trivial,
          toEuclideanLin_coord]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      exact heq ▸ hdot
    rw [one_pow, one_mul, map_add, LinearMap.add_apply, one_toEuclideanLin_apply, inner_add_right,
      real_inner_self_eq_norm_sq]
    linarith
  obtain ⟨R_sqrt, R_inv_sqrt, R_inv, _, _, hR_mul, hRinv_mul, hRs_mul, _, _, _, hRinv_norm, _⟩ :=
    exists_sqrt_inv_of_quad_ge zero_lt_one hS₁_symm hS₁_quad
  have hRinv_eq : R_inv = R_inv_sqrt * R_inv_sqrt := by
    calc R_inv = R_inv * 1 := (Matrix.mul_one R_inv).symm
      _ = R_inv * (R_sqrt * R_inv_sqrt) := by rw [hRs_mul]
      _ = (R_inv * R_sqrt) * R_inv_sqrt := (Matrix.mul_assoc _ _ _).symm
      _ = R_inv_sqrt * R_inv_sqrt := by rw [hRinv_mul]
  have hS₁_inv : S₁ * R_inv = 1 := by
    calc S₁ * R_inv = S₁ * (R_inv_sqrt * R_inv_sqrt) := by rw [hRinv_eq]
      _ = (S₁ * R_inv_sqrt) * R_inv_sqrt := (Matrix.mul_assoc _ _ _).symm
      _ = R_sqrt * R_inv_sqrt := by rw [hR_mul]
      _ = 1 := hRs_mul
  have hfac : 1 - stiefelSqrt M = (Mᵀ * M) * R_inv := by
    calc 1 - stiefelSqrt M = (1 - stiefelSqrt M) * (S₁ * R_inv) := by rw [hS₁_inv, Matrix.mul_one]
      _ = ((1 - stiefelSqrt M) * (1 + stiefelSqrt M)) * R_inv := by
          simp only [S₁, Matrix.mul_assoc]
      _ = (1 - stiefelSqrt M * stiefelSqrt M) * R_inv := by
          congr 1
          rw [Matrix.mul_add, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
          simp only [Matrix.one_mul]
          abel
      _ = (Mᵀ * M) * R_inv := by rw [stiefelSqrt_mul_self hM, sub_sub_cancel]
  rw [hfac]
  refine (spectralNorm_mul_le _ _).trans ?_
  rw [spectralNorm_transpose_mul_self]
  simpa using mul_le_mul_of_nonneg_left hRinv_norm (sq_nonneg (spectralNorm M))

/-- Stiefel local chart `Matrix.stiefelChart M : Matrix (Fin (r + m)) (Fin r) ℝ` stacking
`stiefelSqrt M` over `M`. -/
noncomputable def stiefelChart {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) :
    Matrix (Fin (r + m)) (Fin r) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ stiefelSqrt M i₁ j) (fun i₂ ↦ M i₂ j) i

/-- Definitional expansion of `Matrix.stiefelChart`. -/
theorem stiefelChart_def {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) :
    stiefelChart M =
      Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ stiefelSqrt M i₁ j) (fun i₂ ↦ M i₂ j) i :=
  rfl

/-- Top `r × r` block of `Matrix.stiefelChart M`. -/
@[simp] theorem stiefelChart_castAdd {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ)
    (i : Fin r) (j : Fin r) :
    stiefelChart M (Fin.castAdd m i) j = stiefelSqrt M i j := by
  simp [stiefelChart_def]

/-- Bottom `m × r` block of `Matrix.stiefelChart M`. -/
@[simp] theorem stiefelChart_natAdd {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℝ)
    (i : Fin m) (j : Fin r) :
    stiefelChart M (Fin.natAdd r i) j = M i j := by
  simp [stiefelChart_def]

/-- Exact Stiefel orthogonality `(stiefelChart M)ᵀ * stiefelChart M = 1` when
`spectralNorm M < 1`. -/
theorem transpose_mul_stiefelChart_eq_one {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℝ}
    (hM : spectralNorm M < 1) :
    (stiefelChart M)ᵀ * stiefelChart M = 1 := by
  ext j k
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp only [transpose_apply, stiefelChart_castAdd, stiefelChart_natAdd]
  have h1 : ∑ i : Fin r, stiefelSqrt M i j * stiefelSqrt M i k =
      (stiefelSqrt M * stiefelSqrt M) j k := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [stiefelSqrt_apply_comm M i j]
  have h2 : ∑ i : Fin m, M i j * M i k = (Mᵀ * M) j k := by
    simp [Matrix.mul_apply, transpose_apply]
  rw [h1, h2, stiefelSqrt_mul_self hM, Matrix.sub_apply, sub_add_cancel]

/-- `Matrix.stiefelChart M` has orthonormal columns when `spectralNorm M < 1`. -/
theorem isOrthonormalCols_stiefelChart {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℝ}
    (hM : spectralNorm M < 1) :
    (stiefelChart M).IsOrthonormalCols :=
  isOrthonormalCols_iff.mpr (transpose_mul_stiefelChart_eq_one hM)

/-- Exact anchor projector Frobenius distance identity:
`‖stiefelChart M * (stiefelChart M)ᵀ - stiefelChart 0 * (stiefelChart 0)ᵀ‖_F ^ 2 =
  2 * ‖M‖_F ^ 2`. -/
theorem frobenius_norm_sq_stiefelChart_sub_anchor {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℝ}
    (hM : spectralNorm M < 1) :
    ‖stiefelChart M * (stiefelChart M)ᵀ - stiefelChart 0 * (stiefelChart 0)ᵀ‖ ^ 2 =
      2 * ‖M‖ ^ 2 := by
  set U := stiefelChart M
  set U₀ := stiefelChart (0 : Matrix (Fin m) (Fin r) ℝ)
  have hU : Uᵀ * U = 1 := transpose_mul_stiefelChart_eq_one hM
  have hU₀ : U₀ᵀ * U₀ = 1 := transpose_mul_stiefelChart_eq_one (by simp)
  set P := U * Uᵀ
  set P₀ := U₀ * U₀ᵀ
  have hPT : Pᵀ = P := by simp [P, transpose_mul]
  have hP₀T : P₀ᵀ = P₀ := by simp [P₀, transpose_mul]
  have hPP : P * P = P := by
    calc P * P = U * (Uᵀ * U) * Uᵀ := by simp only [P, Matrix.mul_assoc]
      _ = P := by rw [hU, Matrix.mul_one]
  have hP₀P₀ : P₀ * P₀ = P₀ := by
    calc P₀ * P₀ = U₀ * (U₀ᵀ * U₀) * U₀ᵀ := by simp only [P₀, Matrix.mul_assoc]
      _ = P₀ := by rw [hU₀, Matrix.mul_one]
  have htrP : P.trace = (r : ℝ) := by
    rw [show P.trace = (Uᵀ * U).trace from Matrix.trace_mul_comm U Uᵀ, hU]
    simp
  have htrP₀ : P₀.trace = (r : ℝ) := by
    rw [show P₀.trace = (U₀ᵀ * U₀).trace from Matrix.trace_mul_comm U₀ U₀ᵀ, hU₀]
    simp
  have htrPP₀ : (P * P₀).trace = ‖Uᵀ * U₀‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_local, transpose_mul, transpose_transpose]
    calc (P * P₀).trace = (U * (Uᵀ * U₀ * U₀ᵀ)).trace := by simp only [P, P₀, Matrix.mul_assoc]
      _ = (Uᵀ * U₀ * U₀ᵀ * U).trace := Matrix.trace_mul_comm U _
      _ = (U₀ᵀ * U * (Uᵀ * U₀)).trace := by
          simpa only [Matrix.mul_assoc] using
            Matrix.trace_mul_comm (Uᵀ * U₀) (U₀ᵀ * U)
  have htrP₀P : (P₀ * P).trace = ‖Uᵀ * U₀‖ ^ 2 := by
    rw [Matrix.trace_mul_comm, htrPP₀]
  have hdiff_sq : ‖P - P₀‖ ^ 2 = 2 * ((r : ℝ) - ‖Uᵀ * U₀‖ ^ 2) := by
    rw [frobenius_norm_sq_eq_trace_local, transpose_sub, hPT, hP₀T, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, hPP, hP₀P₀]
    simp only [Matrix.trace_sub, htrP, htrP₀, htrPP₀, htrP₀P]
    ring
  have hUU₀ : Uᵀ * U₀ = stiefelSqrt M := by
    ext j k
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    simp only [U, U₀, transpose_apply, stiefelChart_castAdd, stiefelChart_natAdd, stiefelSqrt_zero,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Matrix.one_apply, mul_ite,
      mul_one]
    rw [Finset.sum_ite_eq' Finset.univ k (fun x ↦ stiefelSqrt M x j)]
    split_ifs
    · exact stiefelSqrt_apply_comm M k j
    · rename_i h; exact (h (Finset.mem_univ k)).elim
  have hS_norm : ‖stiefelSqrt M‖ ^ 2 = (r : ℝ) - ‖M‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace_local, transpose_stiefelSqrt, stiefelSqrt_mul_self hM,
      Matrix.trace_sub, frobenius_norm_sq_eq_trace_local]
    simp
  rw [hdiff_sq, hUU₀, hS_norm]
  ring

/-- Sylvester/Lyapunov Lipschitz bound for `stiefelSqrt`: when `‖M₁‖ ≤ ε`, `‖M₂‖ ≤ ε`, and
`ε < 1`, `√(1 - ε ^ 2) * ‖stiefelSqrt M₁ - stiefelSqrt M₂‖ ≤ ε * ‖M₁ - M₂‖`. -/
private theorem stiefelSqrt_lipschitz_le {m r : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin r) ℝ}
    {ε : ℝ} (hM₁ : ‖M₁‖ ≤ ε) (hM₂ : ‖M₂‖ ≤ ε) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    Real.sqrt (1 - ε ^ 2) * ‖stiefelSqrt M₁ - stiefelSqrt M₂‖ ≤ ε * ‖M₁ - M₂‖ := by
  set S₁ := stiefelSqrt M₁
  set S₂ := stiefelSqrt M₂
  set Δ := S₁ - S₂
  set α := Real.sqrt (1 - ε ^ 2)
  have hspec₁ : spectralNorm M₁ < 1 :=
    (spectralNorm_le_frobenius_norm M₁).trans_lt (hM₁.trans_lt hε1)
  have hspec₂ : spectralNorm M₂ < 1 :=
    (spectralNorm_le_frobenius_norm M₂).trans_lt (hM₂.trans_lt hε1)
  have hΔT : Δᵀ = Δ := by
    dsimp only [Δ]
    rw [transpose_sub, transpose_stiefelSqrt, transpose_stiefelSqrt]
  have hΔ_comm : ∀ a b : Fin r, Δ a b = Δ b a := fun a b ↦ by
    rw [← transpose_apply Δ b a, hΔT]
  have hq₁ := (stiefelSqrt_quad_and_norm_ge hM₁ hε1).1
  have hq₂ := (stiefelSqrt_quad_and_norm_ge hM₂ hε1).1
  have htr_ge : ∀ S : Matrix (Fin r) (Fin r) ℝ,
      (∀ v : EuclideanSpace ℝ (Fin r), α * ‖v‖ ^ 2 ≤ ⟪v, S.toEuclideanLin v⟫_ℝ) →
      α * ‖Δ‖ ^ 2 ≤ (Δ * S * Δ).trace := by
    intro S hq
    have h1 : (Δ * S * Δ).trace = ∑ j : Fin r,
        ⟪WithLp.toLp 2 (Δ.col j), S.toEuclideanLin (WithLp.toLp 2 (Δ.col j))⟫_ℝ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, toEuclideanLin_coord, Matrix.mulVec, dotProduct,
        Matrix.col_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hΔ_comm j i]
      ring
    have h2 : ∑ j : Fin r, ‖(WithLp.toLp 2 (Δ.col j) : EuclideanSpace ℝ (Fin r))‖ ^ 2 =
        ‖Δ‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq_local, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Real.norm_eq_abs, sq_abs, Matrix.col_apply]
    rw [h1, ← h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ hq _
  have hsylv : S₁ * Δ + Δ * S₂ = (M₂ - M₁)ᵀ * M₂ + M₁ᵀ * (M₂ - M₁) := by
    calc S₁ * (S₁ - S₂) + (S₁ - S₂) * S₂ = S₁ * S₁ - S₂ * S₂ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]; abel
      _ = (1 - M₁ᵀ * M₁) - (1 - M₂ᵀ * M₂) := by
          rw [stiefelSqrt_mul_self hspec₁, stiefelSqrt_mul_self hspec₂]
      _ = M₂ᵀ * M₂ - M₁ᵀ * M₁ := by abel
      _ = (M₂ - M₁)ᵀ * M₂ + M₁ᵀ * (M₂ - M₁) := by
          rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
  have hinner_ge : 2 * α * ‖Δ‖ ^ 2 ≤ ⟪Δ, S₁ * Δ + Δ * S₂⟫_ℝ := by
    have hinner_eq : ⟪Δ, S₁ * Δ + Δ * S₂⟫_ℝ = (Δ * S₁ * Δ).trace + (Δ * S₂ * Δ).trace := by
      rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
      simp only [Matrix.conjTranspose_eq_transpose_of_trivial, hΔT, Matrix.mul_add,
        Matrix.trace_add, Matrix.mul_assoc]
      congr 1
      rw [Matrix.trace_mul_comm Δ (Δ * S₂), ← Matrix.mul_assoc]
    rw [hinner_eq]
    linarith [htr_ge S₁ hq₁, htr_ge S₂ hq₂]
  have hinner_le : ⟪Δ, S₁ * Δ + Δ * S₂⟫_ℝ ≤ ‖Δ‖ * (2 * ε * ‖M₁ - M₂‖) := by
    rw [hsylv]
    refine (real_inner_le_norm Δ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg Δ))
    have h1 : ‖(M₂ - M₁)ᵀ * M₂‖ ≤ ‖M₁ - M₂‖ * ε := by
      refine (frobenius_norm_mul_le_mul_spectralNorm _ _).trans ?_
      rw [Matrix.frobenius_norm_transpose, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left ((spectralNorm_le_frobenius_norm M₂).trans hM₂)
        (norm_nonneg _)
    have h2 : ‖M₁ᵀ * (M₂ - M₁)‖ ≤ ε * ‖M₁ - M₂‖ := by
      refine (frobenius_norm_mul_le_spectralNorm_mul _ _).trans ?_
      rw [spectralNorm_transpose, norm_sub_rev]
      exact mul_le_mul_of_nonneg_right ((spectralNorm_le_frobenius_norm M₁).trans hM₁)
        (norm_nonneg _)
    linarith [norm_add_le ((M₂ - M₁)ᵀ * M₂) (M₁ᵀ * (M₂ - M₁))]
  by_cases hΔ0 : ‖Δ‖ = 0
  · rw [hΔ0, mul_zero]; positivity
  · have hΔ_pos : 0 < ‖Δ‖ := lt_of_le_of_ne (norm_nonneg Δ) (Ne.symm hΔ0)
    have hcomb : 2 * α * ‖Δ‖ ^ 2 ≤ ‖Δ‖ * (2 * ε * ‖M₁ - M₂‖) := hinner_ge.trans hinner_le
    nlinarith

/-- Spectral norm separation lower bound on the Stiefel chart: for `‖M₁‖_F ≤ ε`, `‖M₂‖_F ≤ ε`
with `0 ≤ ε ≤ 1 / 4` and `0 < r`,
`((3 / 8 : ℝ) / √r) * ‖M₁ - M₂‖_F ≤ spectralNorm (stiefelChart M₁ * (stiefelChart M₁)ᵀ -
stiefelChart M₂ * (stiefelChart M₂)ᵀ)`. -/
theorem spectralNorm_stiefelChart_sub_ge {m r : ℕ} {M₁ M₂ : Matrix (Fin m) (Fin r) ℝ}
    {ε : ℝ} (hM₁ : ‖M₁‖ ≤ ε) (hM₂ : ‖M₂‖ ≤ ε) (hε0 : 0 ≤ ε) (hε14 : ε ≤ 1 / 4) (hr : 0 < r) :
    ((3 / 8 : ℝ) / Real.sqrt r) * ‖M₁ - M₂‖ ≤
      spectralNorm (stiefelChart M₁ * (stiefelChart M₁)ᵀ -
        stiefelChart M₂ * (stiefelChart M₂)ᵀ) := by
  have hε1 : ε < 1 := by linarith
  have hspec₁ : spectralNorm M₁ < 1 :=
    (spectralNorm_le_frobenius_norm M₁).trans_lt (hM₁.trans_lt hε1)
  have hspec₂ : spectralNorm M₂ < 1 :=
    (spectralNorm_le_frobenius_norm M₂).trans_lt (hM₂.trans_lt hε1)
  set U₁ := stiefelChart M₁
  set U₂ := stiefelChart M₂
  have hU₁ : U₁.IsOrthonormalCols := isOrthonormalCols_stiefelChart hspec₁
  have hU₂ : U₂.IsOrthonormalCols := isOrthonormalCols_stiefelChart hspec₂
  set P₁ := U₁ * U₁ᵀ
  set P₂ := U₂ * U₂ᵀ
  set D := P₁ - P₂
  have hDT : Dᵀ = D := by simp [D, P₁, P₂, transpose_mul]
  have hP₁T : P₁ᵀ = P₁ := by simp [P₁, transpose_mul]
  have hP₁P₁ : P₁ * P₁ = P₁ := by
    calc P₁ * P₁ = U₁ * (U₁ᵀ * U₁) * U₁ᵀ := by simp only [P₁, Matrix.mul_assoc]
      _ = P₁ := by rw [isOrthonormalCols_iff.mp hU₁, Matrix.mul_one]
  have hP₁_one_sub : P₁ * (1 - P₁) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP₁P₁, sub_self]
  have hD_frob_le : ‖D‖ ^ 2 ≤ 2 * (r : ℝ) * spectralNorm D ^ 2 := by
    have hD_split : D = D * P₁ + D * (1 - P₁) := by
      rw [← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
    have hDP₁_orth : (D * P₁) * (D * (1 - P₁))ᵀ = 0 := by
      rw [transpose_mul, hDT, transpose_sub, transpose_one, hP₁T, Matrix.mul_assoc D P₁,
        ← Matrix.mul_assoc P₁, hP₁_one_sub, Matrix.zero_mul, Matrix.mul_zero]
    have hpyth : ‖D‖ ^ 2 = ‖D * P₁‖ ^ 2 + ‖D * (1 - P₁)‖ ^ 2 := by
      have hsq_tr : ∀ X : Matrix (Fin (r + m)) (Fin (r + m)) ℝ, ‖X‖ ^ 2 = (X * Xᵀ).trace :=
        fun X ↦ by
          rw [← Matrix.frobenius_norm_transpose, frobenius_norm_sq_eq_trace_local,
            transpose_transpose]
      rw [hsq_tr D, hsq_tr (D * P₁), hsq_tr (D * (1 - P₁))]
      conv_lhs => rw [hD_split]
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hDP₁_orth,
        show (D * (1 - P₁)) * (D * P₁)ᵀ = 0 by
          simpa only [transpose_mul, transpose_transpose, transpose_zero] using
            congrArg transpose hDP₁_orth,
        add_zero, zero_add, Matrix.trace_add]
    have hU₁_norm : ‖U₁‖ ^ 2 = (r : ℝ) := by
      rw [frobenius_norm_sq_eq_trace_local, isOrthonormalCols_iff.mp hU₁]
      simp
    have hU₂_norm : ‖U₂ᵀ‖ ^ 2 = (r : ℝ) := by
      rw [Matrix.frobenius_norm_transpose, frobenius_norm_sq_eq_trace_local,
        isOrthonormalCols_iff.mp hU₂]
      simp
    have hterm1 : ‖D * P₁‖ ^ 2 ≤ (r : ℝ) * spectralNorm D ^ 2 := by
      rw [show D * P₁ = (D * U₁) * U₁ᵀ by simp only [P₁, Matrix.mul_assoc],
        hU₁.frobenius_norm_mul_transpose_right]
      have hle := pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_mul_le_spectralNorm_mul D U₁) 2
      rw [mul_pow, hU₁_norm, mul_comm] at hle
      exact hle
    have hterm2 : ‖D * (1 - P₁)‖ ^ 2 ≤ (r : ℝ) * spectralNorm D ^ 2 := by
      have hP₂P₂ : P₂ * P₂ = P₂ := by
        calc P₂ * P₂ = U₂ * (U₂ᵀ * U₂) * U₂ᵀ := by simp only [P₂, Matrix.mul_assoc]
          _ = P₂ := by rw [isOrthonormalCols_iff.mp hU₂, Matrix.mul_one]
      have hrew : D * (1 - P₁) = U₂ * (U₂ᵀ * D) := by
        calc (P₁ - P₂) * (1 - P₁) = P₁ * (1 - P₁) - P₂ * (1 - P₁) := Matrix.sub_mul _ _ _
          _ = - (P₂ * (1 - P₁)) := by rw [hP₁_one_sub, zero_sub]
          _ = P₂ * P₁ - P₂ * P₂ := by rw [Matrix.mul_sub, Matrix.mul_one, hP₂P₂, neg_sub]
          _ = U₂ * (U₂ᵀ * (P₁ - P₂)) := by
              simp only [P₂, Matrix.mul_sub, Matrix.mul_assoc]
      rw [hrew, hU₂.frobenius_norm_mul_left_eq]
      have hle := pow_le_pow_left₀ (norm_nonneg _)
        (frobenius_norm_mul_le_mul_spectralNorm U₂ᵀ D) 2
      rw [mul_pow, hU₂_norm] at hle
      exact hle
    linarith
  have hD_block : 2 * ‖M₁ * stiefelSqrt M₁ - M₂ * stiefelSqrt M₂‖ ^ 2 ≤ ‖D‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_sq_local, frobenius_norm_sq_eq_sum_sq_local]
    rw [Fin.sum_univ_add]
    simp_rw [Fin.sum_univ_add, Finset.sum_add_distrib]
    have hbl : ∀ i : Fin m, ∀ j : Fin r,
        D (Fin.natAdd r i) (Fin.castAdd m j) = (M₁ * stiefelSqrt M₁ - M₂ * stiefelSqrt M₂) i j :=
      fun i j ↦ by
        simp only [D, P₁, P₂, U₁, U₂, Matrix.sub_apply, Matrix.mul_apply, transpose_apply,
          stiefelChart_castAdd, stiefelChart_natAdd]
        congr 1
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [stiefelSqrt_apply_comm M₁ j k]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [stiefelSqrt_apply_comm M₂ j k]
    have htr : ∀ j : Fin r, ∀ i : Fin m,
        D (Fin.castAdd m j) (Fin.natAdd r i) = (M₁ * stiefelSqrt M₁ - M₂ * stiefelSqrt M₂) i j :=
      fun j i ↦ by rw [← hDT, transpose_apply, hbl i j]
    have hsum_bl : ∑ i : Fin m, ∑ j : Fin r, D (Fin.natAdd r i) (Fin.castAdd m j) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin r, (M₁ * stiefelSqrt M₁ - M₂ * stiefelSqrt M₂) i j ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hbl i j]
    have hsum_tr : ∑ j : Fin r, ∑ i : Fin m, D (Fin.castAdd m j) (Fin.natAdd r i) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin r, (M₁ * stiefelSqrt M₁ - M₂ * stiefelSqrt M₂) i j ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [htr j i]
    have hnn1 : 0 ≤ ∑ x : Fin r, ∑ x_1 : Fin r, D (Fin.castAdd m x) (Fin.castAdd m x_1) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∑ x : Fin m, ∑ x_1 : Fin m, D (Fin.natAdd r x) (Fin.natAdd r x_1) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  set α := Real.sqrt (1 - ε ^ 2)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by nlinarith)
  have hα_le_one : α ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
  have htermA : α * ‖M₁ - M₂‖ ≤ ‖(M₁ - M₂) * stiefelSqrt M₁‖ := by
    have hnorm_ge := (stiefelSqrt_quad_and_norm_ge hM₁ hε1).2
    refine (sq_le_sq₀ (mul_nonneg hα_pos.le (norm_nonneg _)) (norm_nonneg _)).mp ?_
    rw [mul_pow, ← Matrix.frobenius_norm_transpose (M₁ - M₂),
      ← Matrix.frobenius_norm_transpose ((M₁ - M₂) * stiefelSqrt M₁),
      transpose_mul, transpose_stiefelSqrt]
    rw [frobenius_norm_sq_eq_sum_sq_local, frobenius_norm_sq_eq_sum_sq_local, Finset.sum_comm]
    nth_rewrite 2 [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let v : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun j ↦ (M₁ - M₂)ᵀ j i
    have hv : ‖v‖ ^ 2 = ∑ j : Fin r, (M₁ - M₂)ᵀ j i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [v, Real.norm_eq_abs, sq_abs]
    have hSv : ‖(stiefelSqrt M₁).toEuclideanLin v‖ ^ 2 =
        ∑ j : Fin r, (stiefelSqrt M₁ * (M₁ - M₂)ᵀ) j i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [v, Matrix.mulVec, dotProduct, Matrix.mul_apply, Real.norm_eq_abs, sq_abs]
    rw [← hv, ← hSv, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hα_pos.le (norm_nonneg v)) (hnorm_ge v) 2
  have htermB : ‖M₂ * (stiefelSqrt M₁ - stiefelSqrt M₂)‖ ≤ (ε ^ 2 / α) * ‖M₁ - M₂‖ := by
    refine (frobenius_norm_mul_le_spectralNorm_mul _ _).trans ?_
    have hlip := stiefelSqrt_lipschitz_le hM₁ hM₂ hε0 hε1
    have hS_diff : ‖stiefelSqrt M₁ - stiefelSqrt M₂‖ ≤ (ε / α) * ‖M₁ - M₂‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀' hα_pos]; exact hlip
    calc spectralNorm M₂ * ‖stiefelSqrt M₁ - stiefelSqrt M₂‖
        ≤ ε * ((ε / α) * ‖M₁ - M₂‖) :=
          mul_le_mul ((spectralNorm_le_frobenius_norm M₂).trans hM₂) hS_diff
            (norm_nonneg _) hε0
      _ = (ε ^ 2 / α) * ‖M₁ - M₂‖ := by ring
  have hblock_ge : (3 / 8 : ℝ) * ‖M₁ - M₂‖ ≤ ‖M₁ * stiefelSqrt M₁ - M₂ * stiefelSqrt M₂‖ := by
    have htri : ‖(M₁ - M₂) * stiefelSqrt M₁‖ ≤
        ‖M₁ * stiefelSqrt M₁ - M₂ * stiefelSqrt M₂‖ +
          ‖M₂ * (stiefelSqrt M₁ - stiefelSqrt M₂)‖ := by
      have hid : (M₁ - M₂) * stiefelSqrt M₁ =
          (M₁ * stiefelSqrt M₁ - M₂ * stiefelSqrt M₂) -
            M₂ * (stiefelSqrt M₁ - stiefelSqrt M₂) := by
        rw [Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [hid]
      exact norm_sub_le _ _
    have hcoeff : (3 / 8 : ℝ) + ε ^ 2 / α ≤ α := by
      have hα_sq : α ^ 2 = 1 - ε ^ 2 := Real.sq_sqrt (by nlinarith)
      have hmul : (3 / 8 + ε ^ 2 / α) * α = 3 / 8 * α + ε ^ 2 := by field_simp
      have hle_mul : (3 / 8 + ε ^ 2 / α) * α ≤ α * α := by
        rw [hmul, ← sq, hα_sq]
        nlinarith
      exact le_of_mul_le_mul_right hle_mul hα_pos
    have hdiff_nn : 0 ≤ ‖M₁ - M₂‖ := norm_nonneg _
    have hmul_le : (3 / 8 + ε ^ 2 / α) * ‖M₁ - M₂‖ ≤ α * ‖M₁ - M₂‖ :=
      mul_le_mul_of_nonneg_right hcoeff hdiff_nn
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  refine (sq_le_sq₀ (by positivity) (spectralNorm_nonneg D)).mp ?_
  rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hr_pos.le, div_mul_eq_mul_div, div_le_iff₀ hr_pos]
  have hsq1 : 2 * ((3 / 8 : ℝ) * ‖M₁ - M₂‖) ^ 2 ≤
      2 * ‖M₁ * stiefelSqrt M₁ - M₂ * stiefelSqrt M₂‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hblock_ge 2) zero_le_two
  nlinarith

/-- **Stiefel Local-Chart Packing Theorem**: for `0 < ε ≤ 1 / 4` and `0 < m`, `0 < r`, there exists
`S : Finset (Matrix (Fin m) (Fin r) ℝ)` with `2 ^ (m * r) ≤ S.card` such that every `M ∈ S`
satisfies `‖M‖_F ≤ ε` and `‖P_M - P_0‖_F ^ 2 ≤ 2 * ε ^ 2`, and every distinct pair `M₁ ≠ M₂` in
`S` satisfies `(3 / 16 : ℝ) * ε / √r ≤ spectralNorm (P_{M₁} - P_{M₂})`. -/
theorem exists_finset_stiefel_packing {m r : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε14 : ε ≤ 1 / 4) (_hm : 0 < m) (hr : 0 < r) :
    ∃ S : Finset (Matrix (Fin m) (Fin r) ℝ),
      2 ^ (m * r) ≤ S.card ∧
      (∀ M ∈ S, ‖M‖ ≤ ε ∧
        ‖stiefelChart M * (stiefelChart M)ᵀ - stiefelChart 0 * (stiefelChart 0)ᵀ‖ ^ 2 ≤
          2 * ε ^ 2) ∧
      (∀ M₁ ∈ S, ∀ M₂ ∈ S, M₁ ≠ M₂ →
        (3 / 16 : ℝ) * ε / Real.sqrt r ≤
          spectralNorm (stiefelChart M₁ * (stiefelChart M₁)ᵀ -
            stiefelChart M₂ * (stiefelChart M₂)ᵀ)) := by
  let V := EuclideanSpace ℝ (Fin m × Fin r)
  let toMat : V → Matrix (Fin m) (Fin r) ℝ := fun v ↦ Matrix.of fun i j ↦ v.ofLp (i, j)
  have htoMat_inj : Function.Injective toMat := fun u v huv ↦ by
    ext ⟨i, j⟩
    exact congrFun (congrFun huv i) j
  have htoMat_norm : ∀ v : V, ‖toMat v‖ = ‖v‖ := fun v ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_sum_sq_local, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [toMat, Real.norm_eq_abs, sq_abs]
  have htoMat_sub : ∀ u v : V, toMat u - toMat v = toMat (u - v) := fun u v ↦ rfl
  obtain ⟨S₀, hS₀_ball, hS₀_sep, hS₀_card⟩ := Metric.exists_finset_closedBall_packing_card_ge
    (E := V) hε0 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hdim : Module.finrank ℝ V = m * r := by simp [V]
  have hcard : 2 ^ (m * r) ≤ (S₀.image toMat).card := by
    rw [Finset.card_image_of_injective S₀ htoMat_inj]
    rw [hdim, show (1 / (1 / 2 : ℝ)) = 2 by norm_num] at hS₀_card
    exact_mod_cast hS₀_card
  have hε1 : ε < 1 := by linarith
  refine ⟨S₀.image toMat, hcard, fun M hM ↦ ?_, fun M₁ hM₁ M₂ hM₂ hne ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hM
    have hMn : ‖toMat v‖ ≤ ε := (htoMat_norm v).symm ▸ hS₀_ball v hv
    have hspec : spectralNorm (toMat v) < 1 :=
      (spectralNorm_le_frobenius_norm (toMat v)).trans_lt (hMn.trans_lt hε1)
    refine ⟨hMn, ?_⟩
    rw [frobenius_norm_sq_stiefelChart_sub_anchor hspec]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hMn 2) zero_le_two
  · obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hM₁
    obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hM₂
    have hvne : v₁ ≠ v₂ := fun h ↦ hne (congrArg toMat h)
    have hMn₁ : ‖toMat v₁‖ ≤ ε := (htoMat_norm v₁).symm ▸ hS₀_ball v₁ hv₁
    have hMn₂ : ‖toMat v₂‖ ≤ ε := (htoMat_norm v₂).symm ▸ hS₀_ball v₂ hv₂
    have hsep := spectralNorm_stiefelChart_sub_ge hMn₁ hMn₂ hε0.le hε14 hr
    have hdist : (1 / 2 : ℝ) * ε ≤ ‖toMat v₁ - toMat v₂‖ := by
      rw [htoMat_sub, htoMat_norm]; exact hS₀_sep v₁ hv₁ v₂ hv₂ hvne
    have hcoeff_nn : 0 ≤ (3 / 8 : ℝ) / Real.sqrt r := by positivity
    calc (3 / 16 : ℝ) * ε / Real.sqrt r
        = ((3 / 8 : ℝ) / Real.sqrt r) * ((1 / 2 : ℝ) * ε) := by ring
      _ ≤ ((3 / 8 : ℝ) / Real.sqrt r) * ‖toMat v₁ - toMat v₂‖ :=
          mul_le_mul_of_nonneg_left hdist hcoeff_nn
      _ ≤ spectralNorm (stiefelChart (toMat v₁) * (stiefelChart (toMat v₁))ᵀ -
            stiefelChart (toMat v₂) * (stiefelChart (toMat v₂))ᵀ) := hsep

end Matrix

/-! ### 3. Grassmannian Chordal-Metric Bridge -/

namespace TauCeti.finiteGrassmannian

open scoped Matrix.Norms.Frobenius

/-- Subspace in `TauCeti.finiteGrassmannian ℝ r (r + m)` spanned by the columns of
`Matrix.stiefelChart M` when `Matrix.spectralNorm M < 1`. -/
noncomputable def stiefelChartSubspace {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℝ}
    (hM : Matrix.spectralNorm M < 1) : finiteGrassmannian ℝ r (r + m) :=
  ofOrthonormalCols (Matrix.stiefelChart M)
    (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.transpose_mul_stiefelChart_eq_one hM)

/-- The Grassmannian chordal distance from `stiefelChartSubspace hM` to the anchor subspace
`stiefelChartSubspace h0` equals `‖M‖_F`. -/
theorem chordalDist_stiefelChartSubspace_anchor {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℝ}
    (hM : Matrix.spectralNorm M < 1) :
    chordalDist (stiefelChartSubspace hM)
        (stiefelChartSubspace (by simp : Matrix.spectralNorm (0 : Matrix (Fin m) (Fin r) ℝ) < 1)) =
      ‖M‖ := by
  have h0 : Matrix.spectralNorm (0 : Matrix (Fin m) (Fin r) ℝ) < 1 := by simp
  have hU : (Matrix.stiefelChart M)ᴴ * Matrix.stiefelChart M = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.transpose_mul_stiefelChart_eq_one hM
  have hU₀ : (Matrix.stiefelChart (0 : Matrix (Fin m) (Fin r) ℝ))ᴴ *
      Matrix.stiefelChart (0 : Matrix (Fin m) (Fin r) ℝ) = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.transpose_mul_stiefelChart_eq_one h0
  refine (sq_eq_sq₀ (chordalDist_nonneg _ _) (norm_nonneg M)).mp ?_
  rw [stiefelChartSubspace, stiefelChartSubspace,
    sq_chordalDist_ofOrthonormalCols_eq_half_sum_proj_sub hU hU₀]
  have hfrob :
      (∑ i : Fin (r + m), ∑ j : Fin (r + m),
        ‖(Matrix.stiefelChart M * (Matrix.stiefelChart M)ᴴ -
          Matrix.stiefelChart (0 : Matrix (Fin m) (Fin r) ℝ) *
            (Matrix.stiefelChart (0 : Matrix (Fin m) (Fin r) ℝ))ᴴ) i j‖ ^ 2) =
      ‖Matrix.stiefelChart M * (Matrix.stiefelChart M)ᵀ -
        Matrix.stiefelChart (0 : Matrix (Fin m) (Fin r) ℝ) *
          (Matrix.stiefelChart (0 : Matrix (Fin m) (Fin r) ℝ))ᵀ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Real.norm_eq_abs, sq]
  rw [hfrob, Matrix.frobenius_norm_sq_stiefelChart_sub_anchor hM]
  ring

end TauCeti.finiteGrassmannian

/-! ### 4. Gilbert--Varshamov Binary Hamming Packing -/

private lemma sum_choose_le_two_pow_sub (r : ℕ) :
    ∑ j ∈ Finset.range (r / 8 + 1), Nat.choose r j ≤ 2 ^ (r - r / 8) := by
  set k : ℕ := r / 8
  set rem : ℕ := r % 8
  have hr_eq : r = 8 * k + rem := (Nat.div_add_mod r 8).symm
  have hk_le : k ≤ r := Nat.div_le_self r 8
  have hsub_eq : r - k = 7 * k + rem := by omega
  suffices hreal :
      (∑ j ∈ Finset.range (k + 1), (Nat.choose r j : ℝ)) ≤ (2 : ℝ) ^ (r - k) by
    exact_mod_cast hreal
  have hbinom : (∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) * (1 / 3 : ℝ) ^ j) =
      (4 / 3 : ℝ) ^ r := by
    have h := add_pow (1 / 3 : ℝ) (1 : ℝ) r
    rw [show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num] at h
    simp only [one_pow, mul_one] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsub_range : Finset.range (k + 1) ⊆ Finset.range (r + 1) :=
    Finset.range_mono (by omega)
  have hterm_le : ∀ j ∈ Finset.range (k + 1),
      (Nat.choose r j : ℝ) * (1 / 3 : ℝ) ^ k ≤ (Nat.choose r j : ℝ) * (1 / 3 : ℝ) ^ j :=
    fun j hj ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      (Nat.cast_nonneg _)
  have hsum_le : (∑ j ∈ Finset.range (k + 1), (Nat.choose r j : ℝ)) * (1 / 3 : ℝ) ^ k ≤
      (4 / 3 : ℝ) ^ r := by
    rw [Finset.sum_mul]
    calc (∑ j ∈ Finset.range (k + 1), (Nat.choose r j : ℝ) * (1 / 3 : ℝ) ^ k)
        ≤ ∑ j ∈ Finset.range (k + 1), (Nat.choose r j : ℝ) * (1 / 3 : ℝ) ^ j :=
          Finset.sum_le_sum hterm_le
      _ ≤ ∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℝ) * (1 / 3 : ℝ) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun _ _ _ ↦ by positivity
      _ = (4 / 3 : ℝ) ^ r := hbinom
  have hpow_le : (4 / 3 : ℝ) ^ r * (3 : ℝ) ^ k ≤ (2 : ℝ) ^ (r - k) := by
    rw [hsub_eq, hr_eq, pow_add, pow_mul, mul_right_comm _ ((4 / 3 : ℝ) ^ rem) _, ← mul_pow,
      pow_add, pow_mul]
    have hk_base : ((4 / 3 : ℝ) ^ 8 * 3) ^ k ≤ ((2 : ℝ) ^ 7) ^ k :=
      pow_le_pow_left₀ (by positivity) (by norm_num) k
    have hrem_base : (4 / 3 : ℝ) ^ rem ≤ (2 : ℝ) ^ rem :=
      pow_le_pow_left₀ (by positivity) (by norm_num) rem
    exact mul_le_mul hk_base hrem_base (by positivity) (by positivity)
  calc (∑ j ∈ Finset.range (k + 1), (Nat.choose r j : ℝ))
      = ((∑ j ∈ Finset.range (k + 1), (Nat.choose r j : ℝ)) * (1 / 3 : ℝ) ^ k) * (3 : ℝ) ^ k := by
          rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ (4 / 3 : ℝ) ^ r * (3 : ℝ) ^ k := mul_le_mul_of_nonneg_right hsum_le (by positivity)
    _ ≤ (2 : ℝ) ^ (r - k) := hpow_le

private lemma card_hammingBall_lt (r d : ℕ) (u : Fin r → Bool) :
    (Finset.univ.filter fun w : Fin r → Bool ↦
      (Finset.univ.filter fun i ↦ u i ≠ w i).card < d).card =
      ∑ j ∈ Finset.range d, Nat.choose r j := by
  let φ : (Fin r → Bool) → Finset (Fin r) := fun w ↦ Finset.univ.filter fun i ↦ u i ≠ w i
  let ψ : Finset (Fin r) → (Fin r → Bool) := fun s i ↦ if i ∈ s then !(u i) else u i
  have hψφ : ∀ w, ψ (φ w) = w := fun w ↦ funext fun i ↦ by
    simp only [ψ, φ, Finset.mem_filter, Finset.mem_univ, true_and]
    cases u i <;> cases w i <;> simp
  have hφψ : ∀ s, φ (ψ s) = s := fun s ↦ by
    ext i
    simp only [φ, ψ, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hi : i ∈ s <;> cases u i <;> simp [hi]
  have hbij : (Finset.univ.filter fun w : Fin r → Bool ↦ (φ w).card < d).card =
      (Finset.univ.filter fun s : Finset (Fin r) ↦ s.card < d).card := by
    refine Finset.card_bij (fun w _ ↦ φ w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact hw
    · intro w₁ _ w₂ _ h
      calc w₁ = ψ (φ w₁) := (hψφ w₁).symm
        _ = ψ (φ w₂) := congrArg ψ h
        _ = w₂ := hψφ w₂
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact ⟨ψ s, by simpa [hφψ s] using hs, hφψ s⟩
  have hpart : (Finset.univ.filter fun s : Finset (Fin r) ↦ s.card < d) =
      (Finset.range d).biUnion fun j ↦ (Finset.univ : Finset (Fin r)).powersetCard j := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun hs ↦ ⟨s.card, hs, rfl⟩, fun ⟨j, hj, hcard⟩ ↦ hcard ▸ hj⟩
  rw [hbij, hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [Finset.mem_powersetCard] at hxi hxj
    exact hij (hxi.2.symm.trans hxj.2)

/-- **Gilbert--Varshamov Binary Hamming Packing**: for every `r ≥ 8`, there exists a binary code
`H : Finset (Fin r → Bool)` with `2 ^ (r / 8) ≤ H.card` such that every two distinct codewords
`u ≠ v` in `H` differ in at least `r / 8` coordinates. -/
theorem Finset.exists_finset_hamming_packing {r : ℕ} (hr : 8 ≤ r) :
    ∃ H : Finset (Fin r → Bool),
      2 ^ (r / 8) ≤ H.card ∧
      ∀ u ∈ H, ∀ v ∈ H, u ≠ v → r / 8 ≤ (Finset.univ.filter fun i ↦ u i ≠ v i).card := by
  let d : ℕ := r / 8
  have hd_pos : 0 < d := Nat.div_pos hr (by norm_num)
  let distH : (Fin r → Bool) → (Fin r → Bool) → ℕ :=
    fun u v ↦ (Finset.univ.filter fun i ↦ u i ≠ v i).card
  let valid : Finset (Fin r → Bool) → Prop :=
    fun H ↦ ∀ u ∈ H, ∀ v ∈ H, u ≠ v → d ≤ distH u v
  let families : Finset (Finset (Fin r → Bool)) := Finset.univ.filter valid
  have hempty : (∅ : Finset (Fin r → Bool)) ∈ families := by simp [families, valid]
  obtain ⟨H, hH_mem, hH_max⟩ := Finset.exists_max_image families Finset.card ⟨∅, hempty⟩
  have hH_valid : valid H := (Finset.mem_filter.mp hH_mem).2
  have hcover : (Finset.univ : Finset (Fin r → Bool)) ⊆
      H.biUnion fun u ↦ Finset.univ.filter fun w ↦ distH u w < d := by
    intro w _
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and, not_lt] at hnot
    have hw_not : w ∉ H := fun hwH ↦ by
      have h0 : distH w w = 0 := by simp [distH]
      have hge := hnot w hwH
      omega
    have hwH_valid : valid (insert w H) := by
      intro u hu v hv huv
      have hsym : ∀ a b : Fin r → Bool, distH a b = distH b a := fun a b ↦ by
        simp only [distH]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ne_comm
      rcases Finset.mem_insert.mp hu with huw | huH
      · subst huw
        rcases Finset.mem_insert.mp hv with hvw | hvH
        · exact (huv hvw.symm).elim
        · rw [hsym]; exact hnot v hvH
      · rcases Finset.mem_insert.mp hv with hvw | hvH
        · subst hvw
          exact hnot u huH
        · exact hH_valid u huH v hvH huv
    have hle := hH_max (insert w H) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwH_valid⟩)
    rw [Finset.card_insert_of_notMem hw_not] at hle
    omega
  have hball_le : ∀ u : Fin r → Bool,
      (Finset.univ.filter fun w ↦ distH u w < d).card ≤ 2 ^ (r - d) := fun u ↦ by
    rw [card_hammingBall_lt]
    exact (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ d))).trans
      (sum_choose_le_two_pow_sub r)
  have huniv_le : 2 ^ r ≤ H.card * 2 ^ (r - d) := by
    calc 2 ^ r = (Finset.univ : Finset (Fin r → Bool)).card := by simp
      _ ≤ (H.biUnion fun u ↦ Finset.univ.filter fun w ↦ distH u w < d).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ u ∈ H, (Finset.univ.filter fun w ↦ distH u w < d).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ H, 2 ^ (r - d) := Finset.sum_le_sum fun u _ ↦ hball_le u
      _ = H.card * 2 ^ (r - d) := by rw [Finset.sum_const, smul_eq_mul]
  have hd_le_r : d ≤ r := Nat.div_le_self r 8
  have hpow_eq : 2 ^ d * 2 ^ (r - d) = 2 ^ r := by
    rw [← pow_add, Nat.add_sub_of_le hd_le_r]
  exact ⟨H, Nat.le_of_mul_le_mul_right (hpow_eq.symm ▸ huniv_le) (by positivity), hH_valid⟩

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

open scoped Matrix.Norms.Frobenius MatrixOrder

/-- Concrete `1 × 1` Stiefel local chart witness at `M = !![3 / 5]`: `stiefelSqrt M = !![4 / 5]`,
`(stiefelChart M)ᵀ * stiefelChart M = 1`, and
`‖stiefelChart M * (stiefelChart M)ᵀ - stiefelChart 0 * (stiefelChart 0)ᵀ‖_F ^ 2 = 2 * (9 / 25)`.
-/
theorem Matrix.stiefelChart_one_one_witness :
    let M : Matrix (Fin 1) (Fin 1) ℝ := !![(3 / 5 : ℝ)]
    Matrix.spectralNorm M < 1 ∧
    Matrix.stiefelSqrt M = !![(4 / 5 : ℝ)] ∧
    (Matrix.stiefelChart M)ᵀ * Matrix.stiefelChart M = 1 ∧
    ‖Matrix.stiefelChart M * (Matrix.stiefelChart M)ᵀ -
      Matrix.stiefelChart 0 * (Matrix.stiefelChart 0)ᵀ‖ ^ 2 = 2 * (9 / 25 : ℝ) := by
  intro M
  have hMfrob : ‖M‖ = 3 / 5 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_two, Fin.sum_univ_one, M, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, norm_div, Real.norm_ofNat]
    exact Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 5)
  have hspec : Matrix.spectralNorm M < 1 :=
    (Matrix.spectralNorm_le_frobenius_norm M).trans_lt (by rw [hMfrob]; norm_num)
  have h1M : (1 - Mᵀ * M : Matrix (Fin 1) (Fin 1) ℝ) = !![(16 / 25 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j
    simp [M, Matrix.mul_apply]; norm_num
  have hsqrt_eq : Matrix.stiefelSqrt M = !![(4 / 5 : ℝ)] := by
    have h45 : (0 : Matrix (Fin 1) (Fin 1) ℝ) ≤ !![(4 / 5 : ℝ)] := by
      rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; fin_cases i; fin_cases j; simp, fun x ↦ ?_⟩
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, star_trivial]
      nlinarith [sq_nonneg (x 0)]
    have hsq : (!![(4 / 5 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ) * !![(4 / 5 : ℝ)] = 1 - Mᵀ * M := by
      rw [h1M]
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply]; norm_num
    rw [Matrix.stiefelSqrt_def, ← hsq]
    exact CFC.sqrt_mul_self _ h45
  refine ⟨hspec, hsqrt_eq, Matrix.transpose_mul_stiefelChart_eq_one hspec, ?_⟩
  rw [Matrix.frobenius_norm_sq_stiefelChart_sub_anchor hspec, hMfrob]
  norm_num

/-- Concrete Gilbert--Varshamov witness for `r = 8`: the antipodal pair `{fun _ ↦ false,
fun _ ↦ true}` has cardinality `2 = 2 ^ (8 / 8)` and Hamming distance `8 ≥ 8 / 8`. -/
theorem Finset.hamming_packing_eight_witness :
    ∃ H : Finset (Fin 8 → Bool),
      2 ^ (8 / 8) ≤ H.card ∧
      ∀ u ∈ H, ∀ v ∈ H, u ≠ v → 8 / 8 ≤ (Finset.univ.filter fun i ↦ u i ≠ v i).card := by
  let u₀ : Fin 8 → Bool := fun _ ↦ false
  let u₁ : Fin 8 → Bool := fun _ ↦ true
  refine ⟨{u₀, u₁}, ?_, fun u hu v hv huv ↦ ?_⟩
  · rw [Finset.card_pair (fun h ↦ by simpa [u₀, u₁] using congrFun h 0)]
    norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv rfl).elim
    · simp [u₀, u₁]
    · simp [u₀, u₁]
    · exact (huv rfl).elim

end Witnesses

end
