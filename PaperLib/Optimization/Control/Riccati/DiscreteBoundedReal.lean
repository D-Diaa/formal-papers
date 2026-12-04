module

public import PaperLib.Optimization.Control.Riccati.BoundedRealParseval
public import PaperLib.Optimization.Control.Riccati.GameRiccati

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order

/-!
# Real Discrete-Time Bounded Real Riccati Fixed-Point and KYP Lemma

Strict real discrete-time bounded real lemma, game-theoretic algebraic Riccati fixed-point
convergence via finite-horizon dynamic programming and Loewner monotone limits, and explicit
quantitative conditioning bounds over arbitrary (possibly empty) finite index types.

## Main declarations

- `Matrix.exists_discreteBoundedReal_riccati_kyp_quantitative`,
  `Matrix.exists_discreteBoundedReal_riccati_kyp`.
- `Matrix.exists_discreteBoundedReal_riccati`,
  `Matrix.exists_discreteBoundedReal_kyp_quantitative`,
  `Matrix.exists_discreteBoundedReal_kyp`.
-/

@[expose] public section

open Filter
open scoped Matrix Topology

namespace Matrix

/-! ### Private real quadratic-form helpers -/

section PrivateHelpers

private lemma psd_of_isSymm_quad {n : Type*} [Fintype n] {S : Matrix n n ℝ} (hS : S.IsSymm)
    (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun x ↦ by simpa using h x

private lemma psd_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma isSymm_tr_mul_self {n p : Type*} [Fintype p] (M : Matrix p n ℝ) :
    (Mᵀ * M).IsSymm := by rw [IsSymm, transpose_mul, transpose_transpose]

private lemma psd_tr_mul_mul {n m : Type*} [Finite n] [Fintype m] (M : Matrix m n ℝ)
    {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M

private lemma psd_tr_mul_self {n p : Type*} [Finite n] [Fintype p] (M : Matrix p n ℝ) :
    (Mᵀ * M).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M

private lemma dot_tr_mul_mulVec {n p : Type*} [Fintype n] [Fintype p]
    (M : Matrix p n ℝ) (x : n → ℝ) : x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma real_young_add_sq {n : Type*} [Fintype n] {α : ℝ} (hα : 0 < α) (a b : n → ℝ) :
    (a + b) ⬝ᵥ (a + b) ≤ (1 + α⁻¹) * (a ⬝ᵥ a) + (1 + α) * (b ⬝ᵥ b) := by
  have hnn : 0 ≤ (a - α • b) ⬝ᵥ (a - α • b) := dotProduct_self_star_nonneg _
  have hexp : (a - α • b) ⬝ᵥ (a - α • b) = a ⬝ᵥ a - 2 * α * (a ⬝ᵥ b) + α ^ 2 * (b ⬝ᵥ b) := by
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_comm b a]; ring
  have hcross : 2 * (a ⬝ᵥ b) ≤ α⁻¹ * (a ⬝ᵥ a) + α * (b ⬝ᵥ b) := by
    have hmul := mul_le_mul_of_nonneg_left (show 2 * α * (a ⬝ᵥ b) ≤ a ⬝ᵥ a + α ^ 2 * (b ⬝ᵥ b)
      by linarith) (inv_nonneg.mpr hα.le)
    calc 2 * (a ⬝ᵥ b) = α⁻¹ * (2 * α * (a ⬝ᵥ b)) := by field_simp [hα.ne']
      _ ≤ α⁻¹ * (a ⬝ᵥ a + α ^ 2 * (b ⬝ᵥ b)) := hmul
      _ = α⁻¹ * (a ⬝ᵥ a) + α * (b ⬝ᵥ b) := by field_simp [hα.ne']
  have hsum : (a + b) ⬝ᵥ (a + b) = a ⬝ᵥ a + 2 * (a ⬝ᵥ b) + b ⬝ᵥ b := by
    simp only [dotProduct_add, add_dotProduct, dotProduct_comm b a]; ring
  linarith

end PrivateHelpers

/-! ### Finite-horizon game-cost bounds and Loewner Riccati convergence -/

section GameHorizonConvergence

private structure DbrFreqBounds {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (γ K_C K_B K_I : ℝ) : Prop where
  hγ₀ : 0 ≤ γ
  hγ₁ : γ < 1
  hK_C : 0 ≤ K_C
  hK_B : 0 ≤ K_B
  hK_I : 0 ≤ K_I
  hG : ∀ (θ : ℝ) (u : m → ℂ),
    ∑ i : p, ‖(discreteTransferMatrix (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)
        (C.map Complex.ofRealHom) (D.map Complex.ofRealHom) θ *ᵥ u) i‖ ^ 2 ≤
      γ ^ 2 * ∑ j : m, ‖u j‖ ^ 2
  hC : ∀ (θ : ℝ) (v : n → ℂ),
    ∑ i : p, ‖((C.map Complex.ofRealHom * (Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) -
        A.map Complex.ofRealHom)⁻¹) *ᵥ v) i‖ ^ 2 ≤ K_C ^ 2 * ∑ j : n, ‖v j‖ ^ 2
  hB : ∀ (θ : ℝ) (u : m → ℂ),
    ∑ i : n, ‖(((Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) -
        A.map Complex.ofRealHom)⁻¹ * B.map Complex.ofRealHom) *ᵥ u) i‖ ^ 2 ≤
      K_B ^ 2 * ∑ j : m, ‖u j‖ ^ 2
  hI : ∀ (θ : ℝ) (v : n → ℂ),
    ∑ i : n, ‖((Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) -
        A.map Complex.ofRealHom)⁻¹ *ᵥ v) i‖ ^ 2 ≤ K_I ^ 2 * ∑ j : n, ‖v j‖ ^ 2

private def gameCost {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (ε : ℝ) (k : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) : ℝ :=
  ∑ j ∈ Finset.range k,
    ((C *ᵥ controlTrajectory A B x₀ u j + D *ᵥ u j) ⬝ᵥ
        (C *ᵥ controlTrajectory A B x₀ u j + D *ᵥ u j) +
      ε * (controlTrajectory A B x₀ u j ⬝ᵥ controlTrajectory A B x₀ u j) -
      (1 - ε) * (u j ⬝ᵥ u j))

private lemma sum_young_range_le {q : Type*} [Fintype q] {α : ℝ} (hα : 0 < α)
    (k : ℕ) (a b : ℕ → q → ℝ) {A0 B0 : ℝ}
    (ha : ∑ j ∈ Finset.range k, (a j ⬝ᵥ a j) ≤ A0)
    (hb : ∑ j ∈ Finset.range k, (b j ⬝ᵥ b j) ≤ B0) :
    ∑ j ∈ Finset.range k, ((a j + b j) ⬝ᵥ (a j + b j)) ≤ (1 + α⁻¹) * A0 + (1 + α) * B0 := by
  have h1 : 0 ≤ 1 + α⁻¹ := by positivity
  have h2 : 0 ≤ 1 + α := by positivity
  calc ∑ j ∈ Finset.range k, ((a j + b j) ⬝ᵥ (a j + b j))
      ≤ ∑ j ∈ Finset.range k, ((1 + α⁻¹) * (a j ⬝ᵥ a j) + (1 + α) * (b j ⬝ᵥ b j)) :=
        Finset.sum_le_sum fun j _ ↦ real_young_add_sq hα (a j) (b j)
    _ = (1 + α⁻¹) * ∑ j ∈ Finset.range k, (a j ⬝ᵥ a j) +
          (1 + α) * ∑ j ∈ Finset.range k, (b j ⬝ᵥ b j) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (1 + α⁻¹) * A0 + (1 + α) * B0 := by gcongr

private lemma game_horizon_bound {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [Fintype p] {A : Matrix n n ℝ} (hA : A.IsSchurStable) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) {γ K_C K_B K_I : ℝ}
    (hb : DbrFreqBounds A B C D γ K_C K_B K_I) :
    let η₀ : ℝ := 1 - γ ^ 2
    let α : ℝ := η₀ / (2 * (γ ^ 2 + 1))
    let ε : ℝ := min (η₀ / (4 * (K_B ^ 2 * (1 + α) + 2))) (1 / 2)
    let M_ub : ℝ := (1 + α⁻¹) * (K_C ^ 2 + ε * K_I ^ 2)
    0 < ε ∧ ε ≤ 1 / 2 ∧ 0 ≤ M_ub ∧
      ∀ (k : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ),
        gameCost A B C D ε k x₀ u ≤ M_ub * (x₀ ⬝ᵥ x₀) - ε * ∑ j ∈ Finset.range k, (u j ⬝ᵥ u j) := by
  intro η₀ α ε M_ub
  have hη₀_pos : 0 < η₀ := by dsimp only [η₀]; nlinarith [hb.hγ₀, hb.hγ₁]
  have hα_pos : 0 < α := div_pos hη₀_pos (by positivity)
  have hKB_den : 0 < 4 * (K_B ^ 2 * (1 + α) + 2) := by positivity
  have hε_pos : 0 < ε := lt_min (div_pos hη₀_pos hKB_den) (by norm_num)
  refine ⟨hε_pos, min_le_right _ _, mul_nonneg (by positivity) (by positivity), fun k x₀ u ↦ ?_⟩
  have hα_gamma : (1 + α) * γ ^ 2 ≤ 1 - η₀ / 2 := by
    have hfrac : γ ^ 2 / (γ ^ 2 + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hmul : η₀ * (γ ^ 2 / (γ ^ 2 + 1)) < η₀ := by nlinarith
    have hα_eq : α * γ ^ 2 = (η₀ * (γ ^ 2 / (γ ^ 2 + 1))) / 2 := by dsimp only [α]; field_simp
    dsimp only [η₀] at hmul ⊢; linarith
  have hε_KB : ε * (K_B ^ 2 * (1 + α) + 2) ≤ η₀ / 4 := by
    have hle := mul_le_mul_of_nonneg_right (min_le_left _ _ :
      ε ≤ η₀ / (4 * (K_B ^ 2 * (1 + α) + 2))) hKB_den.le
    have hid : η₀ / (4 * (K_B ^ 2 * (1 + α) + 2)) * (4 * (K_B ^ 2 * (1 + α) + 2)) = η₀ := by
      field_simp [hKB_den.ne']
    linarith
  have hcoeff_u : (1 + α) * (γ ^ 2 + ε * K_B ^ 2) - (1 - ε) ≤ -ε := by nlinarith
  let U := ∑ j ∈ Finset.range k, (u j ⬝ᵥ u j)
  have hU_nn : 0 ≤ U := Finset.sum_nonneg fun _ _ ↦ dotProduct_self_star_nonneg _
  have hY₁ := sum_forced_norm_sq_le hA B C D hb.hγ₀ (fun θ v ↦ by
    simpa only [discreteTransferMatrix_def] using hb.hG θ v) k u
  have hX₁ : ∑ j ∈ Finset.range k,
      controlTrajectory A B 0 u j ⬝ᵥ controlTrajectory A B 0 u j ≤ K_B ^ 2 * U := by
    simpa [U] using sum_forced_norm_sq_le hA B (1 : Matrix n n ℝ) (0 : Matrix n m ℝ) hb.hK_B
      (fun θ v ↦ by simpa using hb.hB θ v) k u
  have hY₀ := sum_unforced_norm_sq_le hA C hb.hK_C hb.hC k x₀
  have hX₀ : ∑ j ∈ Finset.range k, ((A ^ j) *ᵥ x₀) ⬝ᵥ ((A ^ j) *ᵥ x₀) ≤ K_I ^ 2 * (x₀ ⬝ᵥ x₀) := by
    simpa using sum_unforced_norm_sq_le hA (1 : Matrix n n ℝ) hb.hK_I
      (fun θ v ↦ by simpa using hb.hI θ v) k x₀
  have hy_sum := sum_young_range_le hα_pos k (fun j ↦ C *ᵥ ((A ^ j) *ᵥ x₀))
    (fun j ↦ C *ᵥ controlTrajectory A B 0 u j + D *ᵥ u j) hY₀ hY₁
  have hx_sum := sum_young_range_le hα_pos k (fun j ↦ (A ^ j) *ᵥ x₀)
    (fun j ↦ controlTrajectory A B 0 u j) hX₀ hX₁
  have hy_eq : ∀ j, C *ᵥ controlTrajectory A B x₀ u j + D *ᵥ u j =
      C *ᵥ ((A ^ j) *ᵥ x₀) + (C *ᵥ controlTrajectory A B 0 u j + D *ᵥ u j) := fun j ↦ by
    rw [controlTrajectory_eq_zero_control_add_zero_init, controlTrajectory_zero_control,
      mulVec_add, add_assoc]
  have hx_eq : ∀ j, controlTrajectory A B x₀ u j =
      (A ^ j) *ᵥ x₀ + controlTrajectory A B 0 u j := fun j ↦ by
    rw [controlTrajectory_eq_zero_control_add_zero_init, controlTrajectory_zero_control]
  simp_rw [← hy_eq] at hy_sum; simp_rw [← hx_eq] at hx_sum
  have hsplit : gameCost A B C D ε k x₀ u =
      (∑ j ∈ Finset.range k, (C *ᵥ controlTrajectory A B x₀ u j + D *ᵥ u j) ⬝ᵥ
          (C *ᵥ controlTrajectory A B x₀ u j + D *ᵥ u j)) +
        ε * (∑ j ∈ Finset.range k, controlTrajectory A B x₀ u j ⬝ᵥ controlTrajectory A B x₀ u j) -
        (1 - ε) * U := by
    simp only [gameCost, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, U]
  have hx_mul := mul_le_mul_of_nonneg_left hx_sum hε_pos.le
  dsimp only [M_ub]
  have hcomb : gameCost A B C D ε k x₀ u ≤ ((1 + α⁻¹) * (K_C ^ 2 + ε * K_I ^ 2)) * (x₀ ⬝ᵥ x₀) +
      ((1 + α) * (γ ^ 2 + ε * K_B ^ 2) - (1 - ε)) * U := by rw [hsplit]; linarith
  exact hcomb.trans (by nlinarith)

private lemma game_stage_eq_completion {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) {X : Matrix n n ℝ} (ε : ℝ) (hX : X.IsSymm)
    (hH : (riccatiGameHessian B D (1 - ε) X).PosDef) (x : n → ℝ) (u : m → ℝ) :
    (C *ᵥ x + D *ᵥ u) ⬝ᵥ (C *ᵥ x + D *ᵥ u) + ε * (x ⬝ᵥ x) - (1 - ε) * (u ⬝ᵥ u) +
        (A *ᵥ x + B *ᵥ u) ⬝ᵥ (X *ᵥ (A *ᵥ x + B *ᵥ u)) =
      x ⬝ᵥ (riccatiGameStep A B C D (Cᵀ * C + ε • (1 : Matrix n n ℝ)) (1 - ε) X *ᵥ x) -
        (u - riccatiGameGain A B C D (1 - ε) X *ᵥ x) ⬝ᵥ
          (riccatiGameHessian B D (1 - ε) X *ᵥ (u - riccatiGameGain A B C D (1 - ε) X *ᵥ x)) := by
  have hcomp := riccatiGame_completion_of_squares A B C D (Cᵀ * C + ε • (1 : Matrix n n ℝ))
    (1 - ε) hX hH x u
  have hQ : x ⬝ᵥ ((Cᵀ * C + ε • (1 : Matrix n n ℝ)) *ᵥ x) =
      (C *ᵥ x) ⬝ᵥ (C *ᵥ x) + ε * (x ⬝ᵥ x) := by
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      dot_tr_mul_mulVec]
  have hCD : (C *ᵥ x + D *ᵥ u) ⬝ᵥ (C *ᵥ x + D *ᵥ u) =
      (C *ᵥ x) ⬝ᵥ (C *ᵥ x) + 2 * ((C *ᵥ x) ⬝ᵥ (D *ᵥ u)) + (D *ᵥ u) ⬝ᵥ (D *ᵥ u) := by
    simp only [dotProduct_add, add_dotProduct, dotProduct_comm (D *ᵥ u) (C *ᵥ x)]; ring
  linarith

private lemma gameCost_shift_head {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    (ε : ℝ) (k : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) :
    gameCost A B C D ε (k + 1) x₀ u =
      ((C *ᵥ x₀ + D *ᵥ u 0) ⬝ᵥ (C *ᵥ x₀ + D *ᵥ u 0) + ε * (x₀ ⬝ᵥ x₀) - (1 - ε) * (u 0 ⬝ᵥ u 0)) +
        gameCost A B C D ε k (A *ᵥ x₀ + B *ᵥ u 0) (fun i ↦ u (i + 1)) := by
  dsimp only [gameCost]; rw [Finset.sum_range_succ']
  have h1 : controlTrajectory A B x₀ u 1 = A *ᵥ x₀ + B *ᵥ u 0 := by simp
  have hshift : ∀ j : ℕ, controlTrajectory A B x₀ u (j + 1) =
      controlTrajectory A B (A *ᵥ x₀ + B *ᵥ u 0) (fun i ↦ u (i + 1)) j := fun j ↦ by
    have h := controlTrajectory_add_time A B x₀ u 1 j
    rwa [Nat.add_comm 1 j, h1, show (fun j ↦ u (1 + j)) = fun i ↦ u (i + 1) from
      funext fun i ↦ congrArg u (Nat.add_comm 1 i)] at h
  simp_rw [hshift, controlTrajectory_zero]; rw [add_comm]

private lemma tendsto_riccatiGameStep_of_tendsto {n m p : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (D : Matrix p m ℝ) (Q : Matrix n n ℝ) (r : ℝ) {P : ℕ → Matrix n n ℝ} {Pstar : Matrix n n ℝ}
    (hH : (riccatiGameHessian B D r Pstar).PosDef) (hlim : Tendsto P atTop (𝓝 Pstar)) :
    Tendsto (fun k ↦ riccatiGameStep A B C D Q r (P k)) atTop
      (𝓝 (riccatiGameStep A B C D Q r Pstar)) := by
  have hHinv : ContinuousAt (fun M ↦ (riccatiGameHessian B D r M)⁻¹) Pstar := by
    simp only [riccatiGameHessian_def]
    have hcont : Continuous fun M : Matrix n n ℝ ↦ r • (1 : Matrix m m ℝ) - Dᵀ * D - Bᵀ * M * B :=
      continuous_const.sub ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
    exact ContinuousAt.comp (g := Inv.inv)
      (continuousAt_matrix_inv (r • (1 : Matrix m m ℝ) - Dᵀ * D - Bᵀ * Pstar * B)
        (NormedRing.inverse_continuousAt (IsUnit.mk0 _ hH.det_pos.ne').unit))
      hcont.continuousAt
  have hg : Continuous fun q : Matrix n n ℝ × Matrix m m ℝ ↦
      Q + Aᵀ * q.1 * A + (Aᵀ * q.1 * B + Cᵀ * D) * q.2 * (Bᵀ * q.1 * A + Dᵀ * C) := by fun_prop
  simpa only [Function.comp_def, riccatiGameStep_def] using
    (hg.tendsto (Pstar, (riccatiGameHessian B D r Pstar)⁻¹)).comp
      (hlim.prodMk_nhds (hHinv.tendsto.comp hlim))

private lemma riccatiGameIter_inductive_bounds {n m p : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] [Fintype p] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix p n ℝ) (D : Matrix p m ℝ) {ε : ℝ} (hε_pos : 0 < ε)
    (hJ_zero_init : ∀ (k : ℕ) (u : ℕ → m → ℝ),
      gameCost A B C D ε k 0 u ≤ -ε * ∑ j ∈ Finset.range k, (u j ⬝ᵥ u j)) (k : ℕ) :
    let X := riccatiGameIter A B C D (Cᵀ * C + ε • (1 : Matrix n n ℝ)) (1 - ε)
    (X k).IsSymm ∧ (X k).PosSemidef ∧
      ((riccatiGameHessian B D (1 - ε) (X k) - ε • (1 : Matrix m m ℝ)).PosSemidef) ∧
      (∀ (x₀ : n → ℝ) (u : ℕ → m → ℝ), gameCost A B C D ε k x₀ u ≤ x₀ ⬝ᵥ (X k *ᵥ x₀)) ∧
      (∀ x₀ : n → ℝ, ∃ u : ℕ → m → ℝ, gameCost A B C D ε k x₀ u = x₀ ⬝ᵥ (X k *ᵥ x₀)) := by
  let Q : Matrix n n ℝ := Cᵀ * C + ε • 1; let r : ℝ := 1 - ε
  let X := riccatiGameIter A B C D Q r
  have hQsymm : Q.IsSymm := (isSymm_tr_mul_self C).add (isSymm_one.smul ε)
  induction k with
  | zero =>
    have hH0 : (riccatiGameHessian B D r 0 - ε • (1 : Matrix m m ℝ)).PosSemidef := by
      refine psd_of_isSymm_quad ((isSymm_riccatiGameHessian B D r isSymm_zero).sub
        (isSymm_one.smul ε)) fun u₀ ↦ ?_
      have h1 := hJ_zero_init 1 (fun _ ↦ u₀)
      simp only [gameCost, Finset.range_one, Finset.sum_singleton, controlTrajectory_zero,
        mulVec_zero, zero_add, dotProduct_zero, mul_zero, add_zero] at h1
      simp only [riccatiGameHessian_def, r, Matrix.mul_zero, Matrix.zero_mul, sub_zero,
        sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        dot_tr_mul_mulVec]; linarith
    exact ⟨isSymm_zero, PosSemidef.zero, hH0, fun _ _ ↦ by simp [gameCost],
      fun _ ↦ ⟨0, by simp [gameCost]⟩⟩
  | succ k ih =>
    rcases ih with ⟨hXk_symm, hXk_psd, hHk_lb, hJk_le, hJk_att⟩
    have hHk_pos : (riccatiGameHessian B D r (X k)).PosDef :=
      posDef_of_posDef_of_posSemidef_sub (PosDef.one.smul hε_pos) hHk_lb
    have hX_succ_symm : (X (k + 1)).IsSymm := isSymm_riccatiGameStep A B C D r hQsymm hXk_symm
    have hX_succ_psd : (X (k + 1)).PosSemidef := by
      rw [show X (k + 1) = riccatiGameStep A B C D Q r (X k) from rfl, riccatiGameStep_def]
      have htr : (Bᵀ * X k * A + Dᵀ * C)ᵀ = Aᵀ * X k * B + Cᵀ * D := by
        rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hXk_symm.eq,
          transpose_mul, transpose_transpose, ← Matrix.mul_assoc]
      refine (((psd_tr_mul_self C).add ((PosDef.one.smul hε_pos).posSemidef)).add
        (psd_tr_mul_mul A hXk_psd)).add ?_
      rw [← htr]; exact psd_tr_mul_mul _ hHk_pos.inv.posSemidef
    have hJ_succ_le : ∀ (x₀ : n → ℝ) (u : ℕ → m → ℝ),
        gameCost A B C D ε (k + 1) x₀ u ≤ x₀ ⬝ᵥ (X (k + 1) *ᵥ x₀) := fun x₀ u ↦ by
      rw [gameCost_shift_head A B C D ε k x₀ u]
      have ih_step := hJk_le (A *ᵥ x₀ + B *ᵥ u 0) (fun i ↦ u (i + 1))
      have hcomp := game_stage_eq_completion A B C D ε hXk_symm hHk_pos x₀ (u 0)
      have hpen := psd_quad_nonneg hHk_pos.posSemidef
        (u 0 - riccatiGameGain A B C D r (X k) *ᵥ x₀)
      dsimp only [X, riccatiGameIter_succ, Q, r] at ih_step hcomp hpen ⊢; linarith
    have hJ_succ_att : ∀ x₀ : n → ℝ,
        ∃ u : ℕ → m → ℝ, gameCost A B C D ε (k + 1) x₀ u = x₀ ⬝ᵥ (X (k + 1) *ᵥ x₀) := fun x₀ ↦ by
      let u₀ := riccatiGameGain A B C D r (X k) *ᵥ x₀
      obtain ⟨v, hv⟩ := hJk_att (A *ᵥ x₀ + B *ᵥ u₀)
      let u : ℕ → m → ℝ := fun j ↦ match j with | 0 => u₀ | i + 1 => v i
      refine ⟨u, ?_⟩
      rw [gameCost_shift_head A B C D ε k x₀ u]
      have hcomp := game_stage_eq_completion A B C D ε hXk_symm hHk_pos x₀ u₀
      rw [sub_self u₀, mulVec_zero, dotProduct_zero, sub_zero] at hcomp
      have hv' : gameCost A B C D ε k (A *ᵥ x₀ + B *ᵥ u 0) (fun i ↦ u (i + 1)) =
          (A *ᵥ x₀ + B *ᵥ u₀) ⬝ᵥ (X k *ᵥ (A *ᵥ x₀ + B *ᵥ u₀)) := by simpa [u] using hv
      dsimp only [X, riccatiGameIter_succ, Q, r, u] at hv' hcomp ⊢; linarith
    have hH_succ_lb :
        (riccatiGameHessian B D r (X (k + 1)) - ε • (1 : Matrix m m ℝ)).PosSemidef := by
      refine psd_of_isSymm_quad ((isSymm_riccatiGameHessian B D r hX_succ_symm).sub
        (isSymm_one.smul ε)) fun u₀ ↦ ?_
      obtain ⟨v, hv⟩ := hJ_succ_att (B *ᵥ u₀)
      let u : ℕ → m → ℝ := fun j ↦ match j with | 0 => u₀ | i + 1 => v i
      have hJ_val : gameCost A B C D ε (k + 2) 0 u =
          (D *ᵥ u₀) ⬝ᵥ (D *ᵥ u₀) - (1 - ε) * (u₀ ⬝ᵥ u₀) +
            (B *ᵥ u₀) ⬝ᵥ (X (k + 1) *ᵥ (B *ᵥ u₀)) := by
        rw [gameCost_shift_head A B C D ε (k + 1) 0 u]
        have hv' : gameCost A B C D ε (k + 1) (A *ᵥ 0 + B *ᵥ u 0) (fun i ↦ u (i + 1)) =
            (B *ᵥ u₀) ⬝ᵥ (X (k + 1) *ᵥ (B *ᵥ u₀)) := by simpa [u, mulVec_zero] using hv
        rw [hv']; simp [u]
      have hu_sum : u₀ ⬝ᵥ u₀ ≤ ∑ j ∈ Finset.range (k + 2), (u j ⬝ᵥ u j) := by
        rw [Finset.sum_range_succ']
        exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦ dotProduct_self_star_nonneg _)
          (by simp [u])
      have hJ_le : gameCost A B C D ε (k + 2) 0 u ≤ -ε * (u₀ ⬝ᵥ u₀) :=
        (hJ_zero_init (k + 2) u).trans (by nlinarith [hε_pos, hu_sum])
      simp only [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, riccatiGameHessian_def, dot_tr_mul_mulVec]
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec u₀ Bᵀ (X (k + 1) *ᵥ (B *ᵥ u₀)), vecMul_transpose]
      linarith [hJ_val, hJ_le]
    exact ⟨hX_succ_symm, hX_succ_psd, hH_succ_lb, hJ_succ_le, hJ_succ_att⟩

end GameHorizonConvergence

/-! ### Real discrete-time bounded real Riccati and KYP theorems -/

section RealBoundedReal

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]

omit [DecidableEq m] in
private lemma forall_three_freq_bounds {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hG : ∀ (θ : ℝ) (u : m → ℂ),
      ∑ i : p, ‖(discreteTransferMatrix (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)
          (C.map Complex.ofRealHom) (D.map Complex.ofRealHom) θ *ᵥ u) i‖ ^ 2 ≤
        γ ^ 2 * ∑ j : m, ‖u j‖ ^ 2) :
    ∃ K_C K_B K_I : ℝ, DbrFreqBounds A B C D γ K_C K_B K_I := by
  obtain ⟨K_C, hK_C, hC⟩ :=
    forall_freq_bound_of_compact hA (C.map Complex.ofRealHom) (1 : Matrix n n ℂ)
  obtain ⟨K_B, hK_B, hB⟩ :=
    forall_freq_bound_of_compact hA (1 : Matrix n n ℂ) (B.map Complex.ofRealHom)
  obtain ⟨K_I, hK_I, hI⟩ :=
    forall_freq_bound_of_compact hA (1 : Matrix n n ℂ) (1 : Matrix n n ℂ)
  exact ⟨K_C, K_B, K_I, hγ₀, hγ₁, hK_C, hK_B, hK_I, hG,
    fun θ v ↦ by simpa using hC θ v, fun θ u ↦ by simpa using hB θ u,
    fun θ v ↦ by simpa using hI θ v⟩

/-- **Quantitative real discrete-time bounded real Riccati and KYP lemma**: given explicit
frequency-response bounds `K_C`, `K_B`, `K_I` on $C(e^{i\theta} I - A)^{-1}$,
$(e^{i\theta} I - A)^{-1} B$, and $(e^{i\theta} I - A)^{-1}$ together with
$\sup_\theta \|G(e^{i\theta})\|_2 \le \gamma < 1$, returns explicit algebraic constants
`ε ∈ (0, 1/2]` and `M_ub ≥ 0` in `(γ, K_C, K_B, K_I)` and a single symmetric matrix `X`
simultaneously satisfying:
(a) `X.PosDef` and `ε • 1 ⪯ X ⪯ M_ub • 1`,
(b) the game Riccati fixed-point equation and `(riccatiGameHessian B D (1 - ε) X).PosDef`,
(c) the strict KYP block LMI, and
(d) trajectory dissipation with margin `ε`. -/
theorem exists_discreteBoundedReal_riccati_kyp_quantitative {A : Matrix n n ℝ}
    (hA : A.IsSchurStable) (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ)
    {γ K_C K_B K_I : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hK_C : 0 ≤ K_C) (hK_B : 0 ≤ K_B) (hK_I : 0 ≤ K_I)
    (hG : ∀ (θ : ℝ) (u : m → ℂ),
      ∑ i : p, ‖(discreteTransferMatrix (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)
          (C.map Complex.ofRealHom) (D.map Complex.ofRealHom) θ *ᵥ u) i‖ ^ 2 ≤
        γ ^ 2 * ∑ j : m, ‖u j‖ ^ 2)
    (hbound_C : ∀ (θ : ℝ) (v : n → ℂ),
      ∑ i : p, ‖((C.map Complex.ofRealHom * (Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) -
          A.map Complex.ofRealHom)⁻¹) *ᵥ v) i‖ ^ 2 ≤ K_C ^ 2 * ∑ j : n, ‖v j‖ ^ 2)
    (hbound_B : ∀ (θ : ℝ) (u : m → ℂ),
      ∑ i : n, ‖(((Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) -
          A.map Complex.ofRealHom)⁻¹ * B.map Complex.ofRealHom) *ᵥ u) i‖ ^ 2 ≤
        K_B ^ 2 * ∑ j : m, ‖u j‖ ^ 2)
    (hbound_I : ∀ (θ : ℝ) (v : n → ℂ),
      ∑ i : n, ‖((Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) -
          A.map Complex.ofRealHom)⁻¹ *ᵥ v) i‖ ^ 2 ≤ K_I ^ 2 * ∑ j : n, ‖v j‖ ^ 2) :
    let η₀ : ℝ := 1 - γ ^ 2
    let α : ℝ := η₀ / (2 * (γ ^ 2 + 1))
    let ε : ℝ := min (η₀ / (4 * (K_B ^ 2 * (1 + α) + 2))) (1 / 2)
    let M_ub : ℝ := (1 + α⁻¹) * (K_C ^ 2 + ε * K_I ^ 2)
    0 < ε ∧ ε ≤ 1 / 2 ∧ 0 ≤ M_ub ∧
      ∃ X : Matrix n n ℝ,
        X.IsSymm ∧ X.PosDef ∧ (X - ε • (1 : Matrix n n ℝ)).PosSemidef ∧
          (M_ub • (1 : Matrix n n ℝ) - X).PosSemidef ∧
          riccatiGameStep A B C D (Cᵀ * C + ε • (1 : Matrix n n ℝ)) (1 - ε) X = X ∧
          (riccatiGameHessian B D (1 - ε) X).PosDef ∧
          (-(fromBlocks
            (Aᵀ * X * A - X + Cᵀ * C + ε • (1 : Matrix n n ℝ)) (Aᵀ * X * B + Cᵀ * D)
            (Bᵀ * X * A + Dᵀ * C)
            (Bᵀ * X * B + Dᵀ * D - (1 - ε) • (1 : Matrix m m ℝ)))).PosSemidef ∧
          (∀ (x : n → ℝ) (u : m → ℝ),
            (A *ᵥ x + B *ᵥ u) ⬝ᵥ (X *ᵥ (A *ᵥ x + B *ᵥ u)) - x ⬝ᵥ (X *ᵥ x) +
              (C *ᵥ x + D *ᵥ u) ⬝ᵥ (C *ᵥ x + D *ᵥ u) - u ⬝ᵥ u ≤
              -ε * (x ⬝ᵥ x + u ⬝ᵥ u)) := by
  intro η₀ α ε M_ub
  obtain ⟨hε_pos, hε_half, hM_nn, hJ_bound⟩ := game_horizon_bound hA B C D
    ⟨hγ₀, hγ₁, hK_C, hK_B, hK_I, hG, hbound_C, hbound_B, hbound_I⟩
  let Q : Matrix n n ℝ := Cᵀ * C + ε • 1; let r : ℝ := 1 - ε
  let X : ℕ → Matrix n n ℝ := riccatiGameIter A B C D Q r
  have hJ_zero_init : ∀ (k : ℕ) (u : ℕ → m → ℝ),
      gameCost A B C D ε k 0 u ≤ -ε * ∑ j ∈ Finset.range k, (u j ⬝ᵥ u j) := fun k u ↦ by
    simpa [ε] using hJ_bound k 0 u
  have hInd := riccatiGameIter_inductive_bounds A B C D hε_pos hJ_zero_init
  have hmono : ∀ k : ℕ, (X (k + 1) - X k).PosSemidef := fun k ↦ by
    refine psd_of_isSymm_quad ((hInd (k + 1)).1.sub (hInd k).1) fun x₀ ↦ ?_
    rw [sub_mulVec, dotProduct_sub, sub_nonneg]
    obtain ⟨v, hv⟩ := (hInd k).2.2.2.2 x₀
    let v' : ℕ → m → ℝ := fun j ↦ if j < k then v j else 0
    have hJk_v' : gameCost A B C D ε k x₀ v' = gameCost A B C D ε k x₀ v :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hjk : j < k := Finset.mem_range.mp hj
        have htr : controlTrajectory A B x₀ v' j = controlTrajectory A B x₀ v j :=
          controlTrajectory_congr fun i hi ↦ by simp [v', lt_trans hi hjk]
        simp [htr, v', hjk]
    have hJ_succ_ge : gameCost A B C D ε k x₀ v' ≤ gameCost A B C D ε (k + 1) x₀ v' := by
      dsimp only [gameCost]; rw [Finset.sum_range_succ]
      have hterm : 0 ≤ (C *ᵥ controlTrajectory A B x₀ v' k + D *ᵥ v' k) ⬝ᵥ
          (C *ᵥ controlTrajectory A B x₀ v' k + D *ᵥ v' k) +
          ε * (controlTrajectory A B x₀ v' k ⬝ᵥ controlTrajectory A B x₀ v' k) -
          (1 - ε) * (v' k ⬝ᵥ v' k) := by
        rw [show v' k = 0 by simp [v'], mulVec_zero, add_zero, dotProduct_zero, mul_zero, sub_zero]
        exact add_nonneg (dotProduct_self_star_nonneg _)
          (mul_nonneg hε_pos.le (dotProduct_self_star_nonneg _))
      linarith
    linarith [(hInd (k + 1)).2.2.2.1 x₀ v']
  have hbdd : ∀ k : ℕ, (M_ub • (1 : Matrix n n ℝ) - X k).PosSemidef := fun k ↦ by
    refine psd_of_isSymm_quad ((isSymm_one.smul M_ub).sub (hInd k).1) fun x₀ ↦ ?_
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      sub_nonneg]
    obtain ⟨v, hv⟩ := (hInd k).2.2.2.2 x₀
    have hU_nn : 0 ≤ ∑ j ∈ Finset.range k, (v j ⬝ᵥ v j) :=
      Finset.sum_nonneg fun _ _ ↦ dotProduct_self_star_nonneg _
    linarith [hJ_bound k x₀ v, mul_nonneg hε_pos.le hU_nn]
  let Xinf := loewnerLim X
  have hlim : Tendsto X atTop (𝓝 Xinf) := tendsto_loewnerLim hmono hbdd
  have hX1_lb : (X 1 - ε • (1 : Matrix n n ℝ)).PosSemidef := by
    have hH0_pos : (riccatiGameHessian B D r (X 0)).PosDef :=
      posDef_of_posDef_of_posSemidef_sub (PosDef.one.smul hε_pos) (hInd 0).2.2.1
    have hX1_eq : X 1 - ε • (1 : Matrix n n ℝ) =
        Cᵀ * C + (Cᵀ * D) * (riccatiGameHessian B D r (X 0))⁻¹ * (Dᵀ * C) := by
      dsimp only [X]; rw [riccatiGameIter_succ, riccatiGameIter_zero, riccatiGameStep_def]
      simp only [Q, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; abel
    have htr : (Dᵀ * C)ᵀ = Cᵀ * D := by rw [transpose_mul, transpose_transpose]
    rw [hX1_eq]; refine (psd_tr_mul_self C).add ?_
    rw [← htr]; exact psd_tr_mul_mul (Dᵀ * C) hH0_pos.inv.posSemidef
  have hXinf_lb : (Xinf - ε • (1 : Matrix n n ℝ)).PosSemidef := by
    rw [show Xinf - ε • (1 : Matrix n n ℝ) = (Xinf - X 1) + (X 1 - ε • (1 : Matrix n n ℝ)) by abel]
    exact (posSemidef_loewnerLim_sub hmono hbdd 1).add hX1_lb
  have hH_lim : Tendsto (fun k ↦ riccatiGameHessian B D r (X k) - ε • (1 : Matrix m m ℝ)) atTop
      (𝓝 (riccatiGameHessian B D r Xinf - ε • (1 : Matrix m m ℝ))) := by
    have hcont : Continuous fun M : Matrix n n ℝ ↦
        riccatiGameHessian B D r M - ε • (1 : Matrix m m ℝ) := by
      simp only [riccatiGameHessian_def]
      exact (continuous_const.sub ((continuous_const.matrix_mul continuous_id).matrix_mul
        continuous_const)).sub continuous_const
    exact (hcont.tendsto Xinf).comp hlim
  have hHinf_pos : (riccatiGameHessian B D r Xinf).PosDef :=
    posDef_of_posDef_of_posSemidef_sub (PosDef.one.smul hε_pos)
      (isClosed_setOfPred_posSemidef.mem_of_tendsto hH_lim
        (Eventually.of_forall fun k ↦ (hInd k).2.2.1))
  have hXinf_symm : Xinf.IsSymm := isSymm_loewnerLim (isSymm_one.smul M_ub) hmono hbdd
  have hdare : riccatiGameStep A B C D Q r Xinf = Xinf :=
    tendsto_nhds_unique (tendsto_riccatiGameStep_of_tendsto A B C D Q r hHinf_pos hlim)
      (hlim.comp (tendsto_add_atTop_nat 1))
  have htraj : ∀ (x : n → ℝ) (u : m → ℝ),
      (A *ᵥ x + B *ᵥ u) ⬝ᵥ (Xinf *ᵥ (A *ᵥ x + B *ᵥ u)) - x ⬝ᵥ (Xinf *ᵥ x) +
        (C *ᵥ x + D *ᵥ u) ⬝ᵥ (C *ᵥ x + D *ᵥ u) - u ⬝ᵥ u ≤ -ε * (x ⬝ᵥ x + u ⬝ᵥ u) := fun x u ↦ by
    have hcomp := game_stage_eq_completion A B C D ε hXinf_symm hHinf_pos x u
    dsimp only [Q, r] at hdare; rw [hdare] at hcomp
    have hpen := psd_quad_nonneg hHinf_pos.posSemidef
      (u - riccatiGameGain A B C D (1 - ε) Xinf *ᵥ x)
    linarith
  exact ⟨hε_pos, hε_half, hM_nn, Xinf, hXinf_symm,
    posDef_of_posDef_of_posSemidef_sub (PosDef.one.smul hε_pos) hXinf_lb, hXinf_lb,
    posSemidef_sub_loewnerLim hmono hbdd, hdare, hHinf_pos,
    (real_kypBlock_posSemidef_iff A B C D hXinf_symm ε).mpr htraj, htraj⟩


/-- **Qualitative real discrete-time bounded real Riccati and KYP lemma**: if `A` is Schur stable
and $\sup_\theta \|G(e^{i\theta})\|_2 \le \gamma < 1$, then there exist `ε > 0`, `M_ub ≥ 0`, and
a single symmetric matrix `X` simultaneously satisfying `X.PosDef`, `ε • 1 ⪯ X ⪯ M_ub • 1`, the
game Riccati fixed-point system with positive-definite Hessian, the strict KYP block LMI, and
trajectory dissipation with margin `ε`. -/
theorem exists_discreteBoundedReal_riccati_kyp {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hG : ∀ (θ : ℝ) (u : m → ℂ),
      ∑ i : p, ‖(discreteTransferMatrix (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)
          (C.map Complex.ofRealHom) (D.map Complex.ofRealHom) θ *ᵥ u) i‖ ^ 2 ≤
        γ ^ 2 * ∑ j : m, ‖u j‖ ^ 2) :
    ∃ (ε : ℝ), 0 < ε ∧ ∃ (M_ub : ℝ), 0 ≤ M_ub ∧ ∃ X : Matrix n n ℝ,
      X.IsSymm ∧ X.PosDef ∧ (X - ε • (1 : Matrix n n ℝ)).PosSemidef ∧
        (M_ub • (1 : Matrix n n ℝ) - X).PosSemidef ∧
        riccatiGameStep A B C D (Cᵀ * C + ε • (1 : Matrix n n ℝ)) (1 - ε) X = X ∧
        (riccatiGameHessian B D (1 - ε) X).PosDef ∧
        (-(fromBlocks
          (Aᵀ * X * A - X + Cᵀ * C + ε • (1 : Matrix n n ℝ)) (Aᵀ * X * B + Cᵀ * D)
          (Bᵀ * X * A + Dᵀ * C)
          (Bᵀ * X * B + Dᵀ * D - (1 - ε) • (1 : Matrix m m ℝ)))).PosSemidef ∧
        (∀ (x : n → ℝ) (u : m → ℝ),
          (A *ᵥ x + B *ᵥ u) ⬝ᵥ (X *ᵥ (A *ᵥ x + B *ᵥ u)) - x ⬝ᵥ (X *ᵥ x) +
            (C *ᵥ x + D *ᵥ u) ⬝ᵥ (C *ᵥ x + D *ᵥ u) - u ⬝ᵥ u ≤
            -ε * (x ⬝ᵥ x + u ⬝ᵥ u)) := by
  obtain ⟨_, _, _, hb⟩ := forall_three_freq_bounds hA B C D hγ₀ hγ₁ hG
  obtain ⟨hε, _, hM, X, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_discreteBoundedReal_riccati_kyp_quantitative hA B C D
      hb.hγ₀ hb.hγ₁ hb.hK_C hb.hK_B hb.hK_I hb.hG hb.hC hb.hB hb.hI
  exact ⟨_, hε, _, hM, X, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **Real discrete-time bounded real Riccati fixed-point theorem**: if `A` is Schur stable and
$\sup_\theta \|G(e^{i\theta})\|_2 \le \gamma < 1$, then there exist `ε > 0`, `M_ub ≥ 0`, and a
symmetric matrix `X` satisfying `ε • 1 ⪯ X ⪯ M_ub • 1`, `X.PosDef`,
`riccatiGameStep A B C D (Cᵀ * C + ε • 1) (1 - ε) X = X`, and
`(riccatiGameHessian B D (1 - ε) X).PosDef`. -/
theorem exists_discreteBoundedReal_riccati {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hG : ∀ (θ : ℝ) (u : m → ℂ),
      ∑ i : p, ‖(discreteTransferMatrix (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)
          (C.map Complex.ofRealHom) (D.map Complex.ofRealHom) θ *ᵥ u) i‖ ^ 2 ≤
        γ ^ 2 * ∑ j : m, ‖u j‖ ^ 2) :
    ∃ (ε : ℝ), 0 < ε ∧ ∃ (M_ub : ℝ), 0 ≤ M_ub ∧ ∃ X : Matrix n n ℝ,
      X.IsSymm ∧ X.PosDef ∧ (X - ε • (1 : Matrix n n ℝ)).PosSemidef ∧
        (M_ub • (1 : Matrix n n ℝ) - X).PosSemidef ∧
        riccatiGameStep A B C D (Cᵀ * C + ε • (1 : Matrix n n ℝ)) (1 - ε) X = X ∧
        (riccatiGameHessian B D (1 - ε) X).PosDef := by
  obtain ⟨ε, hε, M_ub, hM, X, h1, h2, h3, h4, h5, h6, _, _⟩ :=
    exists_discreteBoundedReal_riccati_kyp hA B C D hγ₀ hγ₁ hG
  exact ⟨ε, hε, M_ub, hM, X, h1, h2, h3, h4, h5, h6⟩

/-- **Quantitative real discrete-time bounded real KYP lemma**: given explicit frequency-response
bounds `K_C`, `K_B`, `K_I` on $C(e^{i\theta} I - A)^{-1}$, $(e^{i\theta} I - A)^{-1} B$, and
$(e^{i\theta} I - A)^{-1}$ together with $\sup_\theta \|G(e^{i\theta})\|_2 \le \gamma < 1$, returns
explicit algebraic constants `ε > 0` and `M_ub ≥ 0` in `(γ, K_C, K_B, K_I)` and a symmetric KYP
solution `X` with `ε • 1 ⪯ X ⪯ M_ub • 1`, the block LMI, and trajectory dissipation with margin
`ε`. -/
theorem exists_discreteBoundedReal_kyp_quantitative {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) {γ K_C K_B K_I : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hK_C : 0 ≤ K_C) (hK_B : 0 ≤ K_B) (hK_I : 0 ≤ K_I)
    (hG : ∀ (θ : ℝ) (u : m → ℂ),
      ∑ i : p, ‖(discreteTransferMatrix (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)
          (C.map Complex.ofRealHom) (D.map Complex.ofRealHom) θ *ᵥ u) i‖ ^ 2 ≤
        γ ^ 2 * ∑ j : m, ‖u j‖ ^ 2)
    (hbound_C : ∀ (θ : ℝ) (v : n → ℂ),
      ∑ i : p, ‖((C.map Complex.ofRealHom * (Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) -
          A.map Complex.ofRealHom)⁻¹) *ᵥ v) i‖ ^ 2 ≤ K_C ^ 2 * ∑ j : n, ‖v j‖ ^ 2)
    (hbound_B : ∀ (θ : ℝ) (u : m → ℂ),
      ∑ i : n, ‖(((Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) -
          A.map Complex.ofRealHom)⁻¹ * B.map Complex.ofRealHom) *ᵥ u) i‖ ^ 2 ≤
        K_B ^ 2 * ∑ j : m, ‖u j‖ ^ 2)
    (hbound_I : ∀ (θ : ℝ) (v : n → ℂ),
      ∑ i : n, ‖((Complex.exp (Complex.I * θ) • (1 : Matrix n n ℂ) -
          A.map Complex.ofRealHom)⁻¹ *ᵥ v) i‖ ^ 2 ≤ K_I ^ 2 * ∑ j : n, ‖v j‖ ^ 2) :
    let η₀ : ℝ := 1 - γ ^ 2
    let α : ℝ := η₀ / (2 * (γ ^ 2 + 1))
    let ε : ℝ := min (η₀ / (4 * (K_B ^ 2 * (1 + α) + 2))) (1 / 2)
    let M_ub : ℝ := (1 + α⁻¹) * (K_C ^ 2 + ε * K_I ^ 2)
    0 < ε ∧ ε ≤ 1 / 2 ∧ 0 ≤ M_ub ∧
      ∃ X : Matrix n n ℝ,
        X.IsSymm ∧ X.PosDef ∧ (X - ε • (1 : Matrix n n ℝ)).PosSemidef ∧
          (M_ub • (1 : Matrix n n ℝ) - X).PosSemidef ∧
          (-(fromBlocks
            (Aᵀ * X * A - X + Cᵀ * C + ε • (1 : Matrix n n ℝ)) (Aᵀ * X * B + Cᵀ * D)
            (Bᵀ * X * A + Dᵀ * C)
            (Bᵀ * X * B + Dᵀ * D - (1 - ε) • (1 : Matrix m m ℝ)))).PosSemidef ∧
          (∀ (x : n → ℝ) (u : m → ℝ),
            (A *ᵥ x + B *ᵥ u) ⬝ᵥ (X *ᵥ (A *ᵥ x + B *ᵥ u)) - x ⬝ᵥ (X *ᵥ x) +
              (C *ᵥ x + D *ᵥ u) ⬝ᵥ (C *ᵥ x + D *ᵥ u) - u ⬝ᵥ u ≤
              -ε * (x ⬝ᵥ x + u ⬝ᵥ u)) := by
  intro η₀ α ε M_ub
  obtain ⟨hε_pos, hε_half, hM_nn, X, h1, h2, h3, h4, _, _, h7, h8⟩ :=
    exists_discreteBoundedReal_riccati_kyp_quantitative hA B C D hγ₀ hγ₁ hK_C hK_B hK_I hG
      hbound_C hbound_B hbound_I
  exact ⟨hε_pos, hε_half, hM_nn, X, h1, h2, h3, h4, h7, h8⟩

/-- **Real discrete-time bounded real KYP lemma**: if `A` is Schur stable and
$\sup_\theta \|G(e^{i\theta})\|_2 \le \gamma < 1$, then there exist `ε > 0`, `M_ub ≥ 0`, and a
symmetric positive-definite matrix `X` satisfying `ε • 1 ⪯ X ⪯ M_ub • 1`, the strict KYP block
LMI, and trajectory dissipation with margin `ε`. -/
theorem exists_discreteBoundedReal_kyp {A : Matrix n n ℝ} (hA : A.IsSchurStable)
    (B : Matrix n m ℝ) (C : Matrix p n ℝ) (D : Matrix p m ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hG : ∀ (θ : ℝ) (u : m → ℂ),
      ∑ i : p, ‖(discreteTransferMatrix (A.map Complex.ofRealHom) (B.map Complex.ofRealHom)
          (C.map Complex.ofRealHom) (D.map Complex.ofRealHom) θ *ᵥ u) i‖ ^ 2 ≤
        γ ^ 2 * ∑ j : m, ‖u j‖ ^ 2) :
    ∃ (ε : ℝ), 0 < ε ∧ ∃ (M_ub : ℝ), 0 ≤ M_ub ∧ ∃ X : Matrix n n ℝ,
      X.IsSymm ∧ X.PosDef ∧ (X - ε • (1 : Matrix n n ℝ)).PosSemidef ∧
        (M_ub • (1 : Matrix n n ℝ) - X).PosSemidef ∧
        (-(fromBlocks
          (Aᵀ * X * A - X + Cᵀ * C + ε • (1 : Matrix n n ℝ)) (Aᵀ * X * B + Cᵀ * D)
          (Bᵀ * X * A + Dᵀ * C)
          (Bᵀ * X * B + Dᵀ * D - (1 - ε) • (1 : Matrix m m ℝ)))).PosSemidef ∧
        (∀ (x : n → ℝ) (u : m → ℝ),
          (A *ᵥ x + B *ᵥ u) ⬝ᵥ (X *ᵥ (A *ᵥ x + B *ᵥ u)) - x ⬝ᵥ (X *ᵥ x) +
            (C *ᵥ x + D *ᵥ u) ⬝ᵥ (C *ᵥ x + D *ᵥ u) - u ⬝ᵥ u ≤
            -ε * (x ⬝ᵥ x + u ⬝ᵥ u)) := by
  obtain ⟨ε, hε, M_ub, hM, X, h1, h2, h3, h4, _, _, h7, h8⟩ :=
    exists_discreteBoundedReal_riccati_kyp hA B C D hγ₀ hγ₁ hG
  exact ⟨ε, hε, M_ub, hM, X, h1, h2, h3, h4, h7, h8⟩

end RealBoundedReal

end Matrix
