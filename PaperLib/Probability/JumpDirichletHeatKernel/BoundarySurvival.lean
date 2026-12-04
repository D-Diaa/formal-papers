module

public import PaperLib.Probability.JumpDirichletHeatKernel.BarrierGreen
public import PaperLib.Probability.JumpDirichletHeatKernel.SpectralEigenvalue

/-!
# Upper Boundary Survival Estimates on Uniform $C^{1,\eta}$ Open Sets

Combines the $C^{1,\eta}$ tangent-barrier generator asymptotics (`TangentBarrier`), the unified
barrier Green's identity (`BarrierGreen`), and the elliptic barrier comparison principles
(`EllipticComparison`) to prove the sharp small-time Dirichlet boundary survival upper bound on
uniform $C^{1,\eta}$ open sets ($\alpha / 2 < \eta \le 1$):

1. `exists_c1Holder_upper_barrier_for_comparison`: explicit localized superharmonic barrier package
   `(W, w)` near any boundary point, exported for both the survival upper bound and the off-diagonal
   heat-kernel upper bound in `BoundaryUpper`.
2. `exists_c1Holder_survivalProb_upper`: uniform small-time upper bound
   $P_t^D 1(x) \le C\,(1 \wedge \delta_D(x) / t^{1/\alpha})^{\alpha / 2}$.
-/

@[expose] public section

open MeasureTheory Set Filter Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### Superharmonic Upper Barrier and Small-Time Survival Upper Bound -/

section UpperBarrierAndSurvival

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Pointwise superharmonicity of the localized upper barrier
$w_+(z) = 2 h^{-\alpha/2}(u_{\alpha/2}(z) - A u_p(z))\chi_{8 K_1 h}(z) +
(1 - \chi_{K_1 h}(z))$ inside the collar cylinder $W$. -/
private lemma upperBarrier_generator_le (hd : 1 ≤ d)
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {η Λ₀ ε₀ C_err C_dr C_bump L₃ M_cap A₀ K₁ c_main c_neg h ε δ₀ : ℝ}
    {Q n z : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (hη_lo : α / 2 < η) (hη_hi : η ≤ 1) (hΛ₀ : 0 < Λ₀)
    (hε₀ : 0 < ε₀) (hε₀_p : α / 2 + ε₀ < α) (hε₀_1 : α / 2 + ε₀ < 1)
    (hL₃ : 0 < L₃)
    (hC_err : 0 ≤ C_err)
    (hM_cap : 4 ≤ M_cap) (hA₀ : A₀ = (1 / 2 : ℝ) * M_cap ^ (-ε₀))
    (hK₁ : 2 ≤ K₁) (hh_pos : 0 < h) (hMh : M_cap * h ≤ 1) (hK₁h : K₁ * h ≤ 1)
    (hε_pos : 0 < ε) (hε1 : ε ≤ 1) (hδ₀_pos : 0 < δ₀)
    (hc_main : c_main = (1 / 2 : ℝ) * L₃⁻¹ * sliceConst d α *
      oneDimFractionalConst α (α / 2 + ε₀))
    (hc_neg : c_neg = A₀ * c_main * (2 : ℝ) ^ (α / 2 + ε₀ - α))
    (hcap : C_err * M_cap ^ (α / 2 + ε₀ - α) ≤
      (1 / 4 : ℝ) * c_main * (2 : ℝ) ^ (α / 2 + ε₀ - α))
    (hbmp_K₁ : C_bump * K₁ ^ (-α) ≤ (1 / 4 : ℝ) * c_neg)
    (hh_t1c : 2 * (3 * C_err + C_dr) * h ^ (α / 2) ≤ (1 / 8 : ℝ) * c_neg)
    (hh_t1d : C_err * (2 * h) ^ ε₀ * h ^ ε₀ ≤ (1 / 8 : ℝ) * A₀ * c_main)
    (hh_t2b : C_err * (2 * h) ^ ε₀ ≤ (1 / 8 : ℝ) * c_main)
    (hh_t2c : (2 * C_err + C_dr) * (2 * h) ^ (α - (α / 2 + ε₀)) ≤ (1 / 8 : ℝ) * c_main)
    (hz_far : ∀ y ∈ Metric.ball z (K₁ * h), unitQuinticBump Q (8 * K₁ * h) y = 1)
    (hs_lo : 2 * δ₀ ≤ tangentHeight Q n η Λ₀ ε 1 z)
    (hs_hi : tangentHeight Q n η Λ₀ ε 1 z ≤ 2 * h)
    (hδ_kill : δ₀ ^ (α / 2) * (tangentHeight Q n η Λ₀ ε 1 z) ^ (-α) ≤ 1)
    (hu₁_gen :
      let s := tangentHeight Q n η Λ₀ ε 1
      let u₁ := clampedTangentRpow Q n η Λ₀ ε 1 δ₀ (M_cap * h) (α / 2)
      Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          (u₁ (z + v) + u₁ (z - v) - 2 * u₁ z) *
            stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
        Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          (u₁ (z + v) - u₁ z) * (κ z (z + v) - κ z z) *
            stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
        (1 / 2 : ℝ) * κ z z * (∫ v, (u₁ (z + v) + u₁ (z - v) - 2 * u₁ z) *
            stableLikeRadialProfile β d α ψ ‖v‖) +
          ∫ v, (u₁ (z + v) - u₁ z) * (κ z (z + v) - κ z z) *
            stableLikeRadialProfile β d α ψ ‖v‖ ≤
          C_err * ((s z) ^ (α / 2 + η - α) + (s z) ^ (α / 2 + 2 * ε₀ - α) +
            δ₀ ^ (α / 2) * (s z) ^ (-α) + 1) + C_dr)
    (hu₂_gen :
      let s := tangentHeight Q n η Λ₀ ε 1
      let u₂ := clampedTangentRpow Q n η Λ₀ ε 1 δ₀ (M_cap * h) (α / 2 + ε₀)
      Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          (u₂ (z + v) + u₂ (z - v) - 2 * u₂ z) *
            stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
        Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          (u₂ (z + v) - u₂ z) * (κ z (z + v) - κ z z) *
            stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
        c_main * (s z) ^ (α / 2 + ε₀ - α) -
          C_err * ((s z) ^ (α / 2 + ε₀ + η - α) + (s z) ^ (α / 2 + 2 * ε₀ - α) +
            (M_cap * h) ^ (α / 2 + ε₀ - α) + 1) - C_dr ≤
          (1 / 2 : ℝ) * κ z z * (∫ v, (u₂ (z + v) + u₂ (z - v) - 2 * u₂ z) *
            stableLikeRadialProfile β d α ψ ‖v‖) +
          ∫ v, (u₂ (z + v) - u₂ z) * (κ z (z + v) - κ z z) *
            stableLikeRadialProfile β d α ψ ‖v‖)
    (hbmp_gen :
      Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          (unitQuinticBump Q (K₁ * h) (z + v) + unitQuinticBump Q (K₁ * h) (z - v) -
            2 * unitQuinticBump Q (K₁ * h) z) *
            stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
        Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
          (unitQuinticBump Q (K₁ * h) (z + v) - unitQuinticBump Q (K₁ * h) z) *
            (κ z (z + v) - κ z z) * stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
        |nonlocalGenerator β α ψ κ (unitQuinticBump Q (K₁ * h)) z| ≤
          C_bump * (K₁ * h) ^ (-α)) :
    let u₁ := clampedTangentRpow Q n η Λ₀ ε 1 δ₀ (M_cap * h) (α / 2)
    let u₂ := clampedTangentRpow Q n η Λ₀ ε 1 δ₀ (M_cap * h) (α / 2 + ε₀)
    let A := A₀ * h ^ (-ε₀)
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      2 * h ^ (-(α / 2)) * (u₁ y - A * u₂ y) * unitQuinticBump Q (8 * K₁ * h) y +
        (1 - unitQuinticBump Q (K₁ * h) y)
    nonlocalGenerator β α ψ κ w z ≤ -(3 / 8 : ℝ) * c_neg * h ^ (-α) := by
  intro u₁ u₂ A w
  have hα₀ : 0 < α := hadm.alpha_pos
  have hα₂ : α < 2 := hadm.alpha_lt_two
  have hη₀ : 0 < η := (half_pos hα₀).trans hη_lo
  have hM_pos : 0 < M_cap := by linarith
  have hH_pos : 0 < M_cap * h := mul_pos hM_pos hh_pos
  have hK₁h_pos : 0 < K₁ * h := mul_pos (by linarith) hh_pos
  have h2h_le1 : 2 * h ≤ 1 := by nlinarith only [hM_cap, hh_pos, hMh]
  have hs_pos : 0 < tangentHeight Q n η Λ₀ ε 1 z := by linarith only [hs_lo, hδ₀_pos]
  have hδH : δ₀ ≤ M_cap * h := by nlinarith only [hs_lo, hs_hi, hM_cap, hh_pos, hδ₀_pos]
  have hA₀_pos : 0 < A₀ := by rw [hA₀]; positivity
  have hA_pos : 0 < A := mul_pos hA₀_pos (Real.rpow_pos_of_pos hh_pos _)
  have hc_main_pos : 0 < c_main := by
    rw [hc_main]
    have hsl := sliceConst_pos hd hα₀
    have h1d := oneDimFractionalConst_pos_of_half_lt hα₀ hα₂
      (by linarith only [hε₀]) hε₀_p
    positivity
  have hc_neg_pos : 0 < c_neg := by rw [hc_neg]; positivity
  -- Nonnegativity of `g(y) := u₁(y) - A * u₂(y)` everywhere on `ℝᵈ`.
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ u₁ y - A * u₂ y
  have hAH : A * (M_cap * h) ^ ε₀ = 1 / 2 := by
    dsimp only [A]
    rw [hA₀, Real.mul_rpow hM_pos.le hh_pos.le]
    have hm : M_cap ^ (-ε₀) * M_cap ^ ε₀ = 1 := by
      rw [← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero]
    have hh : h ^ (-ε₀) * h ^ ε₀ = 1 := by
      rw [← Real.rpow_add hh_pos, neg_add_cancel, Real.rpow_zero]
    calc (1 / 2 : ℝ) * M_cap ^ (-ε₀) * h ^ (-ε₀) * (M_cap ^ ε₀ * h ^ ε₀)
        = (1 / 2 : ℝ) * (M_cap ^ (-ε₀) * M_cap ^ ε₀) * (h ^ (-ε₀) * h ^ ε₀) := by ring
      _ = 1 / 2 := by rw [hm, hh]; ring
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ by
    dsimp only [g, u₁, u₂]
    rw [clampedTangentRpow_def, clampedTangentRpow_def]
    set r : ℝ := min (max (tangentHeight Q n η Λ₀ ε 1 y) δ₀) (M_cap * h)
    have hr_pos : 0 < r := lt_min (lt_of_lt_of_le hδ₀_pos (le_max_right _ _)) hH_pos
    have hr_le : r ≤ M_cap * h := min_le_right _ _
    have hrp : r ^ (α / 2 + ε₀) = r ^ (α / 2) * r ^ ε₀ := Real.rpow_add hr_pos _ _
    rw [hrp]
    have hAr : A * r ^ ε₀ ≤ 1 / 2 := by
      calc A * r ^ ε₀ ≤ A * (M_cap * h) ^ ε₀ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr_pos.le hr_le hε₀.le) hA_pos.le
        _ = 1 / 2 := hAH
    nlinarith only [hAr, Real.rpow_nonneg hr_pos.le (α / 2)]
  -- Decompose `w = 2 * h ^ (-(α/2)) * g + d_far + (1 - χ_bump)` with `d_far ≤ 0`.
  let d_far : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    2 * h ^ (-(α / 2)) * g y * (unitQuinticBump Q (8 * K₁ * h) y - 1)
  have hu₁_b := clampedTangentRpow_bounds (Q := Q) (σ := 1) hn hη₀ hη_hi hΛ₀.le hε_pos
    hε1 (by norm_num) hδ₀_pos hδH (half_pos hα₀) (by linarith)
  have hu₂_b := clampedTangentRpow_bounds (Q := Q) (σ := 1) hn hη₀ hη_hi hΛ₀.le hε_pos
    hε1 (by norm_num) hδ₀_pos hδH (by linarith) hε₀_1.le
  have hd_meas : Measurable d_far := by
    have hg_meas : Measurable g :=
      hu₁_b.2.1.continuous.measurable.sub (measurable_const.mul hu₂_b.2.1.continuous.measurable)
    have hbm :=
      (lipschitzWith_unitQuinticBump Q (by positivity : 0 < 8 * K₁ * h)).continuous.measurable
    exact (measurable_const.mul hg_meas).mul (hbm.sub measurable_const)
  have hd_np : ∀ y, d_far y ≤ 0 := fun y ↦
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (hg_nn y))
      (sub_nonpos.mpr (unitQuinticBump_le_one Q (8 * K₁ * h) y))
  have hd_bd : ∀ y, |d_far y| ≤ 2 * h ^ (-(α / 2)) * (M_cap * h) ^ (α / 2) := fun y ↦ by
    rw [abs_of_nonpos (hd_np y)]
    have hg_le : g y ≤ (M_cap * h) ^ (α / 2) := by
      dsimp only [g]
      linarith [(hu₁_b.1 y).2, mul_nonneg hA_pos.le (hu₂_b.1 y).1]
    have h1 : 0 ≤ 1 - unitQuinticBump Q (8 * K₁ * h) y :=
      sub_nonneg.mpr (unitQuinticBump_le_one _ _ _)
    have h2 : 1 - unitQuinticBump Q (8 * K₁ * h) y ≤ 1 :=
      sub_le_self 1 (unitQuinticBump_nonneg _ _ _)
    have hneg :
        -d_far y = 2 * h ^ (-(α / 2)) * g y * (1 - unitQuinticBump Q (8 * K₁ * h) y) := by
      dsimp only [d_far]; ring
    rw [hneg]
    exact (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity) (hg_nn y))).trans
      (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hg_le (by positivity))
  have hd_zero : ∀ y ∈ Metric.ball z (K₁ * h), d_far y = 0 := fun y hy ↦ by
    dsimp only [d_far]; rw [hz_far y hy, sub_self, mul_zero]
  obtain ⟨hd_i0, hd_i1, hd_gen_np⟩ := nonlocalGenerator_nonpos_of_nonpos_of_eq_zero_ball hadm
    hd_meas (by positivity) hK₁h_pos hK₁h hd_bd hd_np hd_zero
  -- Linearity of `nonlocalGenerator` on `w`.
  let c_sc : ℝ := 2 * h ^ (-(α / 2))
  have hc_sc_pos : 0 < c_sc := by dsimp only [c_sc]; positivity
  have hw_eq : w = fun y ↦ c_sc * u₁ y + (-(c_sc * A)) * u₂ y + 1 * d_far y +
      (-1) * unitQuinticBump Q (K₁ * h) y + 1 := by
    ext y; dsimp only [w, g, d_far, c_sc]; ring
  have hgen_split : nonlocalGenerator β α ψ κ w z =
      c_sc * nonlocalGenerator β α ψ κ u₁ z -
        (c_sc * A) * nonlocalGenerator β α ψ κ u₂ z +
        nonlocalGenerator β α ψ κ d_far z -
        nonlocalGenerator β α ψ κ (unitQuinticBump Q (K₁ * h)) z := by
    rw [hw_eq, nonlocalGenerator_barrier_decomp hu₁_gen.1 hu₁_gen.2.1 hu₂_gen.1 hu₂_gen.2.1
      hd_i0 hd_i1 hbmp_gen.1 hbmp_gen.2.1]
    ring
  -- Combine all algebraic inequalities.
  set s := tangentHeight Q n η Λ₀ ε 1 z
  have hs_le1 : s ≤ 1 := hs_hi.trans h2h_le1
  have h1a : s ^ (α / 2 + η - α) ≤ 1 := Real.rpow_le_one hs_pos.le hs_le1 (by linarith)
  have h2a : s ^ (α / 2 + ε₀ + η - α) ≤ 1 := Real.rpow_le_one hs_pos.le hs_le1 (by linarith)
  have hs_p_ge : (2 * h) ^ (α / 2 + ε₀ - α) ≤ s ^ (α / 2 + ε₀ - α) :=
    Real.rpow_le_rpow_of_nonpos hs_pos hs_hi (by linarith)
  have hpow_θ : s ^ (α / 2 + 2 * ε₀ - α) = s ^ ε₀ * s ^ (α / 2 + ε₀ - α) := by
    rw [← Real.rpow_add hs_pos]; congr 1; ring
  have hsε_le : s ^ ε₀ ≤ (2 * h) ^ ε₀ := Real.rpow_le_rpow hs_pos.le hs_hi hε₀.le
  -- Bound the four error contributions.
  have hcap_bd : C_err * (M_cap * h) ^ (α / 2 + ε₀ - α) ≤
      (1 / 4 : ℝ) * c_main * s ^ (α / 2 + ε₀ - α) := by
    rw [Real.mul_rpow hM_pos.le hh_pos.le]
    have h2 : (2 * h) ^ (α / 2 + ε₀ - α) =
        (2 : ℝ) ^ (α / 2 + ε₀ - α) * h ^ (α / 2 + ε₀ - α) :=
      Real.mul_rpow zero_le_two hh_pos.le
    calc C_err * (M_cap ^ (α / 2 + ε₀ - α) * h ^ (α / 2 + ε₀ - α))
        = (C_err * M_cap ^ (α / 2 + ε₀ - α)) * h ^ (α / 2 + ε₀ - α) := by ring
      _ ≤ ((1 / 4 : ℝ) * c_main * (2 : ℝ) ^ (α / 2 + ε₀ - α)) *
            h ^ (α / 2 + ε₀ - α) :=
          mul_le_mul_of_nonneg_right hcap (Real.rpow_nonneg hh_pos.le _)
      _ = (1 / 4 : ℝ) * c_main * (2 * h) ^ (α / 2 + ε₀ - α) := by rw [h2]; ring
      _ ≤ (1 / 4 : ℝ) * c_main * s ^ (α / 2 + ε₀ - α) :=
          mul_le_mul_of_nonneg_left hs_p_ge (by positivity)
  have ht2b_bd : C_err * s ^ (α / 2 + 2 * ε₀ - α) ≤
      (1 / 8 : ℝ) * c_main * s ^ (α / 2 + ε₀ - α) := by
    rw [hpow_θ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hsε_le hC_err).trans hh_t2b) (Real.rpow_nonneg hs_pos.le _)
  have ht2c_bd : 2 * C_err + C_dr ≤ (1 / 8 : ℝ) * c_main * s ^ (α / 2 + ε₀ - α) := by
    have hinv : (2 * h) ^ (α - (α / 2 + ε₀)) * (2 * h) ^ (α / 2 + ε₀ - α) = 1 := by
      rw [← Real.rpow_add (by positivity : 0 < 2 * h),
        show α - (α / 2 + ε₀) + (α / 2 + ε₀ - α) = 0 by ring, Real.rpow_zero]
    calc 2 * C_err + C_dr
        = (2 * C_err + C_dr) * (2 * h) ^ (α - (α / 2 + ε₀)) *
            (2 * h) ^ (α / 2 + ε₀ - α) := by
          rw [mul_assoc, hinv, mul_one]
      _ ≤ ((1 / 8 : ℝ) * c_main) * (2 * h) ^ (α / 2 + ε₀ - α) :=
          mul_le_mul_of_nonneg_right hh_t2c (Real.rpow_nonneg (by positivity) _)
      _ ≤ (1 / 8 : ℝ) * c_main * s ^ (α / 2 + ε₀ - α) :=
          mul_le_mul_of_nonneg_left hs_p_ge (by positivity)
  have ht1d_bd : C_err * s ^ (α / 2 + 2 * ε₀ - α) ≤
      (1 / 8 : ℝ) * A * c_main * s ^ (α / 2 + ε₀ - α) := by
    rw [hpow_θ, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs_pos.le _)
    have hh_cancel : h ^ ε₀ * h ^ (-ε₀) = 1 := by
      rw [← Real.rpow_add hh_pos, add_neg_cancel, Real.rpow_zero]
    calc C_err * s ^ ε₀
        ≤ C_err * (2 * h) ^ ε₀ := mul_le_mul_of_nonneg_left hsε_le hC_err
      _ = (C_err * (2 * h) ^ ε₀ * h ^ ε₀) * h ^ (-ε₀) := by
          rw [mul_assoc (C_err * (2 * h) ^ ε₀), hh_cancel, mul_one]
      _ ≤ ((1 / 8 : ℝ) * A₀ * c_main) * h ^ (-ε₀) :=
          mul_le_mul_of_nonneg_right hh_t1d (Real.rpow_nonneg hh_pos.le _)
      _ = (1 / 8 : ℝ) * A * c_main := by dsimp only [A]; ring
  have hmain_h : 2 * c_neg * h ^ (-α) ≤ c_sc * A * c_main * s ^ (α / 2 + ε₀ - α) := by
    have hpow_h : h ^ (-(α / 2)) * h ^ (-ε₀) * h ^ (α / 2 + ε₀ - α) = h ^ (-α) := by
      rw [← Real.rpow_add hh_pos, ← Real.rpow_add hh_pos]; congr 1; ring
    have h2 : (2 * h) ^ (α / 2 + ε₀ - α) =
        (2 : ℝ) ^ (α / 2 + ε₀ - α) * h ^ (α / 2 + ε₀ - α) :=
      Real.mul_rpow zero_le_two hh_pos.le
    calc 2 * c_neg * h ^ (-α)
        = 2 * (A₀ * c_main * (2 : ℝ) ^ (α / 2 + ε₀ - α)) *
            (h ^ (-(α / 2)) * h ^ (-ε₀) * h ^ (α / 2 + ε₀ - α)) := by rw [hc_neg, hpow_h]
      _ = c_sc * A * c_main * (2 * h) ^ (α / 2 + ε₀ - α) := by
            dsimp only [c_sc, A]; rw [h2]; ring
      _ ≤ c_sc * A * c_main * s ^ (α / 2 + ε₀ - α) :=
          mul_le_mul_of_nonneg_left hs_p_ge (by positivity)
  have ht1c_bd : c_sc * (3 * C_err + C_dr) ≤ (1 / 8 : ℝ) * c_neg * h ^ (-α) := by
    have hpow : h ^ (α / 2) * h ^ (-α) = h ^ (-(α / 2)) := by
      rw [← Real.rpow_add hh_pos]; congr 1; ring
    calc c_sc * (3 * C_err + C_dr)
        = (2 * (3 * C_err + C_dr) * h ^ (α / 2)) * h ^ (-α) := by
          dsimp only [c_sc]; rw [← hpow]; ring
      _ ≤ ((1 / 8 : ℝ) * c_neg) * h ^ (-α) :=
          mul_le_mul_of_nonneg_right hh_t1c (Real.rpow_nonneg hh_pos.le _)
      _ = (1 / 8 : ℝ) * c_neg * h ^ (-α) := by ring
  have hbmp_bd : |nonlocalGenerator β α ψ κ (unitQuinticBump Q (K₁ * h)) z| ≤
      (1 / 4 : ℝ) * c_neg * h ^ (-α) := by
    refine hbmp_gen.2.2.trans ?_
    rw [Real.mul_rpow (by linarith : (0 : ℝ) ≤ K₁) hh_pos.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbmp_K₁ (Real.rpow_nonneg hh_pos.le _)
  -- Assemble all inequalities.
  have hu₁_bd : nonlocalGenerator β α ψ κ u₁ z ≤
      C_err * s ^ (α / 2 + 2 * ε₀ - α) + (3 * C_err + C_dr) := by
    rw [nonlocalGenerator_def]
    have h := hu₁_gen.2.2
    have h1a' := mul_le_mul_of_nonneg_left h1a hC_err
    have hδ' := mul_le_mul_of_nonneg_left hδ_kill hC_err
    linarith only [h, h1a', hδ']
  have hu₂_bd : (1 / 2 : ℝ) * c_main * s ^ (α / 2 + ε₀ - α) ≤
      nonlocalGenerator β α ψ κ u₂ z := by
    rw [nonlocalGenerator_def]
    have h := hu₂_gen.2.2
    have h2a' := mul_le_mul_of_nonneg_left h2a hC_err
    linarith only [h, h2a', hcap_bd, ht2b_bd, ht2c_bd]
  have hc1 := mul_le_mul_of_nonneg_left (hu₁_bd.trans (add_le_add ht1d_bd le_rfl)) hc_sc_pos.le
  have hc2 := mul_le_mul_of_nonneg_left hu₂_bd (mul_nonneg hc_sc_pos.le hA_pos.le)
  have hbmp_neg : -nonlocalGenerator β α ψ κ (unitQuinticBump Q (K₁ * h)) z ≤
      (1 / 4 : ℝ) * c_neg * h ^ (-α) := by linarith only [(abs_le.mp hbmp_bd).1]
  rw [hgen_split]
  linarith only [hc1, hc2, hmain_h, ht1c_bd, hbmp_neg, hd_gen_np]

/-- **Localized $C^{1,\eta}$ Superharmonic Upper Barrier Package**: for every uniform $C^{1,\eta}$
geometry $(\eta, r_0, \Lambda_0)$ ($\alpha / 2 < \eta \le 1$), there exist scale constants
$h_0 > 0$, $K_{\mathrm{rad}} \ge 1$, $C_{\mathrm{bar}} \ge 1$, and $c_t > 0$ depending only on the
jump kernel and $(\eta, r_0, \Lambda_0)$ such that for every $C^{1,\eta}$ open set $D$ with
nonempty complement, every scale $h \in (0, h_0]$, and every $x \in D$ with $\delta_D(x) < h / 2$,
there exist a bounded open collar cylinder $W \subseteq D \cap B(x, K_{\mathrm{rad}} h)$
containing $x$ and a barrier $w \in \mathcal{F}(\mathbb{R}^d)$ satisfying all hypotheses of
elliptic barrier comparison with $w(x) \le C_{\mathrm{bar}} (\delta_D(x) / h)^{\alpha / 2}$ and
$c_t h^{-\alpha} \int_W \varphi \le \frac{1}{2}\mathcal{E}_{\mathbb{R}^d}(w, \varphi)$. -/
theorem exists_c1Holder_upper_barrier_for_comparison (hd : 1 ≤ d)
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {η r₀ Λ₀ : ℝ} (hη_lo : α / 2 < η) (hη_hi : η ≤ 1)
    (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) :
    ∃ h₀ > (0 : ℝ), ∃ K_rad ≥ (1 : ℝ), ∃ C_bar ≥ (1 : ℝ), ∃ c_t > (0 : ℝ),
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
      IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
      ∀ {h : ℝ}, h ∈ Ioc 0 h₀ →
      ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ D → boundaryDist D x < h / 2 →
        ∃ (W : Set (EuclideanSpace ℝ (Fin d))) (w : EuclideanSpace ℝ (Fin d) → ℝ),
          HasLocalInwardTranslation W ∧ W ⊆ D ∧ Bornology.IsBounded W ∧
          x ∈ W ∧ W ⊆ Metric.ball x (K_rad * h) ∧
          w ∈ nonlocalEuclideanDirichletDomain β α ψ κ Set.univ ∧
          ContinuousOn w W ∧ (∀ z, 0 ≤ w z) ∧ (∀ z ∈ D \ W, 1 ≤ w z) ∧
          w x ≤ C_bar * (boundaryDist D x / h) ^ (α / 2) ∧
          ∀ {K : ℝ≥0} {φ : EuclideanSpace ℝ (Fin d) → ℝ},
            HasCompactSupport φ → tsupport φ ⊆ W → LipschitzWith K φ →
            (∀ z, 0 ≤ φ z) →
            c_t * h ^ (-α) * ∫ z in W, φ z ≤
              (1 / 2 : ℝ) * nonlocalEuclideanDirichletForm β α ψ κ Set.univ w φ := by
  have hα₀ : 0 < α := hadm.alpha_pos
  have hα₂ : α < 2 := hadm.alpha_lt_two
  have hη₀ : 0 < η := (half_pos hα₀).trans hη_lo
  obtain ⟨L₃, _, _, hκ⟩ :=
    (hasEllipticHolderJumpCoeff_iff α κ).mp hadm.hasEllipticHolderJumpCoeff
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  -- Step 1: Exponents `ε₀, p = α/2 + ε₀, θ = α/2 + 2ε₀` and generator constants.
  set ε₀ : ℝ := (1 / 4 : ℝ) * min (α * η / 2) (min (α / 2) (1 - α / 2))
  have hε₀_pos : 0 < ε₀ := by
    dsimp only [ε₀]
    have h1 : 0 < α * η / 2 := by positivity
    have h2 : 0 < min (α / 2) (1 - α / 2) := lt_min (half_pos hα₀) (by linarith)
    positivity
  have hε₀_η : 2 * ε₀ ≤ α * η / 2 := by
    have h1 : ε₀ ≤ (1 / 4 : ℝ) * (α * η / 2) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    linarith
  have hε₀_α : 4 * ε₀ ≤ α / 2 := by
    have h1 : ε₀ ≤ (1 / 4 : ℝ) * (α / 2) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
    linarith
  have hε₀_1 : 4 * ε₀ ≤ 1 - α / 2 := by
    have h1 : ε₀ ≤ (1 / 4 : ℝ) * (1 - α / 2) :=
      mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
    linarith
  set p : ℝ := α / 2 + ε₀
  set θ : ℝ := α / 2 + 2 * ε₀
  have hp_lt_α : p < α := by dsimp only [p]; linarith
  have hp_lt_1 : p < 1 := by dsimp only [p]; linarith
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_lt_α : θ < α := by dsimp only [θ]; linarith
  have hθ_le1 : θ ≤ (α / 2) * (1 + η) := by dsimp only [θ]; linarith
  have hθ_le2 : θ ≤ p * (1 + η) :=
    hθ_le1.trans (by dsimp only [p]; nlinarith only [hε₀_pos, hη₀])
  obtain ⟨C_e1, hCe1, C_d1, hCd1, hgen1⟩ := clampedTangentRpow_generator_approx hd hadm
    hη_lo hη_hi hΛ₀ le_rfl (by linarith) (by linarith) hθ_pos hθ_le1 hθ_lt_α
  obtain ⟨C_e2, hCe2, C_d2, hCd2, hgen2⟩ := clampedTangentRpow_generator_approx hd hadm
    hη_lo hη_hi hΛ₀ (by dsimp only [p]; linarith) hp_lt_α hp_lt_1 hθ_pos hθ_le2 hθ_lt_α
  obtain ⟨C_bump, hCbump, hbmp_bd⟩ := exists_unitQuinticBump_generator_bound hadm
  set C_err : ℝ := (1 / 2 : ℝ) * L₃ * max C_e1 C_e2 + 1
  set C_dr : ℝ := max C_d1 C_d2 + 1
  have hC_err_pos : 0 < C_err := by
    have : 0 ≤ max C_e1 C_e2 := hCe1.trans (le_max_left _ _)
    positivity
  have hC_dr_pos : 0 < C_dr := by
    have : 0 ≤ max C_d1 C_d2 := hCd1.trans (le_max_left _ _)
    positivity
  have hCe1_le : (1 / 2 : ℝ) * L₃ * C_e1 ≤ C_err := by
    dsimp only [C_err]; nlinarith only [hL₃, le_max_left C_e1 C_e2]
  have hCe2_le : (1 / 2 : ℝ) * L₃ * C_e2 ≤ C_err := by
    dsimp only [C_err]; nlinarith only [hL₃, le_max_right C_e1 C_e2]
  have hCd1_le : C_d1 ≤ C_dr := by dsimp only [C_dr]; linarith only [le_max_left C_d1 C_d2]
  have hCd2_le : C_d2 ≤ C_dr := by dsimp only [C_dr]; linarith only [le_max_right C_d1 C_d2]
  set c_main : ℝ := (1 / 2 : ℝ) * L₃⁻¹ * sliceConst d α * oneDimFractionalConst α p
  have hc_main_def : c_main = (1 / 2 : ℝ) * L₃⁻¹ * sliceConst d α *
      oneDimFractionalConst α (α / 2 + ε₀) := rfl
  have hc_main_pos : 0 < c_main := by
    have hsl := sliceConst_pos hd hα₀
    have h1d := oneDimFractionalConst_pos_of_half_lt hα₀ hα₂
      (by dsimp only [p]; linarith only [hε₀_pos]) hp_lt_α
    positivity
  clear_value C_err C_dr c_main
  -- Step 2: Choose `M_cap ≥ 4`, `A₀`, `c_neg`, `K₁ ≥ 2`, and `h₀ > 0`.
  set M_cap : ℝ := max 4 ((4 * C_err / (c_main * (2 : ℝ) ^ (p - α))) ^ (1 / (α - p)))
  have hM_cap : 4 ≤ M_cap := le_max_left _ _
  have hM_pos : 0 < M_cap := by linarith only [hM_cap]
  have hcap : C_err * M_cap ^ (p - α) ≤ (1 / 4 : ℝ) * c_main * (2 : ℝ) ^ (p - α) := by
    have hbase : 0 < 4 * C_err / (c_main * (2 : ℝ) ^ (p - α)) := by positivity
    have hM_ge : (4 * C_err / (c_main * (2 : ℝ) ^ (p - α))) ^ (1 / (α - p)) ≤ M_cap :=
      le_max_right _ _
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase.le _) hM_ge
      (by linarith only [hp_lt_α] : 0 ≤ α - p)
    rw [← Real.rpow_mul hbase.le,
      one_div_mul_cancel (by linarith only [hp_lt_α] : α - p ≠ 0), Real.rpow_one] at hpow
    have h1 := (div_le_iff₀ (by positivity : 0 < c_main * (2 : ℝ) ^ (p - α))).mp hpow
    have hmul : M_cap ^ (p - α) * M_cap ^ (α - p) = 1 := by
      rw [← Real.rpow_add hM_pos, show p - α + (α - p) = 0 by ring, Real.rpow_zero]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hM_pos.le (p - α))
    calc C_err * M_cap ^ (p - α)
        = (1 / 4 : ℝ) * (M_cap ^ (p - α) * (4 * C_err)) := by ring
      _ ≤ (1 / 4 : ℝ) *
            (M_cap ^ (p - α) * (M_cap ^ (α - p) * (c_main * (2 : ℝ) ^ (p - α)))) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (1 / 4 : ℝ) * c_main * (2 : ℝ) ^ (p - α) := by
          rw [← mul_assoc (M_cap ^ (p - α)), hmul, one_mul]; ring
  clear_value M_cap
  set A₀ : ℝ := (1 / 2 : ℝ) * M_cap ^ (-ε₀)
  have hA₀_def : A₀ = (1 / 2 : ℝ) * M_cap ^ (-ε₀) := rfl
  have hA₀_pos : 0 < A₀ := by positivity
  set c_neg : ℝ := A₀ * c_main * (2 : ℝ) ^ (p - α)
  have hc_neg_def : c_neg = A₀ * c_main * (2 : ℝ) ^ (α / 2 + ε₀ - α) := rfl
  have hc_neg_pos : 0 < c_neg := by positivity
  clear_value A₀ c_neg
  set K₁ : ℝ := max 2 ((4 * max C_bump 1 / c_neg) ^ (1 / α))
  have hK₁ : 2 ≤ K₁ := le_max_left _ _
  have hK₁_pos : 0 < K₁ := by linarith only [hK₁]
  have hbmp_K₁ : C_bump * K₁ ^ (-α) ≤ (1 / 4 : ℝ) * c_neg := by
    have hbase : 0 < 4 * max C_bump 1 / c_neg := by
      have : 0 < max C_bump 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      positivity
    have hK_ge : (4 * max C_bump 1 / c_neg) ^ (1 / α) ≤ K₁ := le_max_right _ _
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase.le _) hK_ge hα₀.le
    rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hα₀.ne', Real.rpow_one] at hpow
    have h1 := (div_le_iff₀ hc_neg_pos).mp hpow
    have hinv : K₁ ^ (-α) * K₁ ^ α = 1 := by
      rw [← Real.rpow_add hK₁_pos, neg_add_cancel, Real.rpow_zero]
    have h2 : 4 * C_bump ≤ K₁ ^ α * c_neg :=
      (mul_le_mul_of_nonneg_left (le_max_left C_bump 1) (by norm_num)).trans h1
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hK₁_pos.le (-α))
    calc C_bump * K₁ ^ (-α) = (1 / 4 : ℝ) * (K₁ ^ (-α) * (4 * C_bump)) := by ring
      _ ≤ (1 / 4 : ℝ) * (K₁ ^ (-α) * (K₁ ^ α * c_neg)) :=
          mul_le_mul_of_nonneg_left h3 (by norm_num)
      _ = (1 / 4 : ℝ) * c_neg := by rw [← mul_assoc (K₁ ^ (-α)), hinv, one_mul]
  clear_value K₁
  -- Choose `h₀ > 0` small enough for all geometric and error inequalities.
  set h_g1 : ℝ := min (1 / M_cap) (min (1 / K₁) (r₀ / ((2 + Λ₀) * K₁ + 2)))
  set h_g2 : ℝ := (1 / (8 * Λ₀ * K₁ ^ (1 + η))) ^ (1 / η)
  set h_e1 : ℝ := (c_neg / (16 * (3 * C_err + C_dr))) ^ (2 / α)
  set h_e2 : ℝ := (A₀ * c_main / (8 * C_err * (2 : ℝ) ^ ε₀)) ^ (1 / (2 * ε₀))
  set h_e3 : ℝ := (1 / 2 : ℝ) * (c_main / (8 * C_err)) ^ (1 / ε₀)
  set h_e4 : ℝ := (1 / 2 : ℝ) * (c_main / (8 * (2 * C_err + C_dr))) ^ (1 / (α - p))
  set h₀ : ℝ := min (min h_g1 h_g2) (min (min h_e1 h_e2) (min h_e3 h_e4))
  have hh₀_pos : 0 < h₀ := by
    have h1 : 0 < h_g1 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have h2 : 0 < h_g2 := Real.rpow_pos_of_pos (by positivity) _
    have h3 : 0 < h_e1 := Real.rpow_pos_of_pos (by positivity) _
    have h4 : 0 < h_e2 := Real.rpow_pos_of_pos (by positivity) _
    have h5 : 0 < h_e3 := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    have h6 : 0 < h_e4 := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    exact lt_min (lt_min h1 h2) (lt_min (lt_min h3 h4) (lt_min h5 h6))
  refine ⟨h₀, hh₀_pos, 3 * K₁, by linarith only [hK₁], 2 * (2 : ℝ) ^ (α / 2),
    by linarith only [Real.one_le_rpow one_le_two (half_pos hα₀).le],
    (3 / 8 : ℝ) * c_neg, by positivity, ?_⟩
  intro D hD hDc h hh x hxD hdist_lt
  have hh_pos : 0 < h := hh.1
  have hh_le : h ≤ h₀ := hh.2
  have hh_g1 : h ≤ h_g1 := hh_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hh_g2 : h ≤ h_g2 := hh_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hh_e1 : h ≤ h_e1 :=
    hh_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hh_e2 : h ≤ h_e2 :=
    hh_le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hh_e3 : h ≤ h_e3 :=
    hh_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh_e4 : h ≤ h_e4 :=
    hh_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hMh : M_cap * h ≤ 1 := by
    have h1 : h ≤ 1 / M_cap := hh_g1.trans (min_le_left _ _)
    rwa [le_div_iff₀ hM_pos, mul_comm] at h1
  have hK₁h : K₁ * h ≤ 1 := by
    have h1 : h ≤ 1 / K₁ := hh_g1.trans ((min_le_right _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ hK₁_pos, mul_comm] at h1
  have hhr₀ : ((2 + Λ₀) * K₁ + 2) * h ≤ r₀ := by
    have h1 : h ≤ r₀ / ((2 + Λ₀) * K₁ + 2) :=
      hh_g1.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ (by positivity), mul_comm] at h1
  have h4Λ : 4 * Λ₀ * K₁ ^ (1 + η) * h ^ η ≤ 1 / 2 := by
    have h1 := Real.rpow_le_rpow hh_pos.le hh_g2 hη₀.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη₀.ne', Real.rpow_one] at h1
    linarith only [(le_div_iff₀ (by positivity : 0 < 8 * Λ₀ * K₁ ^ (1 + η))).mp h1]
  have hh_t1c : 2 * (3 * C_err + C_dr) * h ^ (α / 2) ≤ (1 / 8 : ℝ) * c_neg := by
    have h1 := Real.rpow_le_rpow hh_pos.le hh_e1 (half_pos hα₀).le
    rw [← Real.rpow_mul (by positivity),
      show (2 / α) * (α / 2) = 1 by field_simp [hα₀.ne'], Real.rpow_one] at h1
    linarith only [(le_div_iff₀ (by positivity : 0 < 16 * (3 * C_err + C_dr))).mp h1]
  have hh_t1d : C_err * (2 * h) ^ ε₀ * h ^ ε₀ ≤ (1 / 8 : ℝ) * A₀ * c_main := by
    have h1 := Real.rpow_le_rpow hh_pos.le hh_e2 (by positivity : 0 ≤ 2 * ε₀)
    rw [← Real.rpow_mul (by positivity),
      one_div_mul_cancel (by positivity : 2 * ε₀ ≠ 0), Real.rpow_one] at h1
    have h2 := (le_div_iff₀ (by positivity : 0 < 8 * C_err * (2 : ℝ) ^ ε₀)).mp h1
    have h3 : (2 * h) ^ ε₀ * h ^ ε₀ = (2 : ℝ) ^ ε₀ * h ^ (2 * ε₀) := by
      rw [Real.mul_rpow zero_le_two hh_pos.le, mul_assoc, ← Real.rpow_add hh_pos, two_mul]
    rw [mul_assoc, h3]; linarith only [h2]
  have hh_t2b : C_err * (2 * h) ^ ε₀ ≤ (1 / 8 : ℝ) * c_main := by
    dsimp only [h_e3] at hh_e3
    have h1 := Real.rpow_le_rpow (by positivity : 0 ≤ 2 * h)
      (by linarith only [hh_e3] : 2 * h ≤ (c_main / (8 * C_err)) ^ (1 / ε₀)) hε₀_pos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hε₀_pos.ne', Real.rpow_one] at h1
    linarith only [(le_div_iff₀ (by positivity : 0 < 8 * C_err)).mp h1]
  have hh_t2c : (2 * C_err + C_dr) * (2 * h) ^ (α - p) ≤ (1 / 8 : ℝ) * c_main := by
    dsimp only [h_e4] at hh_e4
    have h1 := Real.rpow_le_rpow (by positivity : 0 ≤ 2 * h)
      (by linarith only [hh_e4] : 2 * h ≤ (c_main / (8 * (2 * C_err + C_dr))) ^ (1 / (α - p)))
      (by linarith only [hp_lt_α] : 0 ≤ α - p)
    rw [← Real.rpow_mul (by positivity),
      one_div_mul_cancel (by linarith only [hp_lt_α] : α - p ≠ 0), Real.rpow_one] at h1
    linarith only [(le_div_iff₀ (by positivity : 0 < 8 * (2 * C_err + C_dr))).mp h1]
  clear_value h_g1 h_g2 h_e1 h_e2 h_e3 h_e4 h₀
  have hdist_r₀ : boundaryDist D x < r₀ := by
    have hcoef : (1 / 2 : ℝ) ≤ (2 + Λ₀) * K₁ + 2 := by nlinarith only [hΛ₀, hK₁]
    have hle : h / 2 ≤ ((2 + Λ₀) * K₁ + 2) * h := by nlinarith only [hcoef, hh_pos]
    linarith only [hdist_lt, hle, hhr₀]
  obtain ⟨Q, _, n, φ, hn, hφ0, hdiff, hfd0, hinv, hbd, hhol, hchart, hxQ_norm, hx_eq⟩ :=
    exists_nearest_frontier_point_normal hD hDc hxD hdist_r₀
  have hδx_pos : 0 < boundaryDist D x := boundaryDist_pos_of_isOpen hD.isOpen hDc hxD
  -- Step 3: Choose `ε` small relative to `δ_D(x)` and `h`, then `δ₀` tiny relative to `s_min`.
  set ε : ℝ := min 1 (min (K₁ * h) ((boundaryDist D x / (2 * Λ₀)) ^ (1 / (1 + η))))
  have hε_pos : 0 < ε := lt_min zero_lt_one (lt_min (mul_pos hK₁_pos hh_pos)
    (Real.rpow_pos_of_pos (by positivity) _))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε_Kh : ε ≤ K₁ * h := (min_le_right _ _).trans (min_le_left _ _)
  have hε_δx : 2 * Λ₀ * ε ^ (1 + η) ≤ boundaryDist D x := by
    have h1 : ε ≤ (boundaryDist D x / (2 * Λ₀)) ^ (1 / (1 + η)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have h2 := Real.rpow_le_rpow hε_pos.le h1 (by linarith : 0 ≤ 1 + η)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : (1 : ℝ) + η ≠ 0),
      Real.rpow_one] at h2
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * Λ₀)).mp h2]
  clear_value ε
  set s_min : ℝ := (1 / 4 : ℝ) * Λ₀ * ε ^ (1 + η)
  have hs_min_pos : 0 < s_min := by positivity
  set δ₀ : ℝ := min (s_min / 2) (s_min ^ 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hs_min_pos) (sq_pos_of_pos hs_min_pos)
  have h2δ₀_le : 2 * δ₀ ≤ s_min := by linarith [min_le_left (s_min / 2) (s_min ^ 2)]
  have hδ₀_kill_min : δ₀ ^ (α / 2) * s_min ^ (-α) ≤ 1 := by
    have h1 : δ₀ ^ (α / 2) ≤ (s_min ^ 2) ^ (α / 2) :=
      Real.rpow_le_rpow hδ₀_pos.le (min_le_right _ _) (half_pos hα₀).le
    have h2 : (s_min ^ 2) ^ (α / 2) = s_min ^ α := by
      rw [← Real.rpow_two, ← Real.rpow_mul hs_min_pos.le]; congr 1; ring
    have h3 : s_min ^ α * s_min ^ (-α) = 1 := by
      rw [← Real.rpow_add hs_min_pos, add_neg_cancel, Real.rpow_zero]
    calc δ₀ ^ (α / 2) * s_min ^ (-α)
        ≤ s_min ^ α * s_min ^ (-α) :=
          mul_le_mul_of_nonneg_right (h1.trans_eq h2) (Real.rpow_nonneg hs_min_pos.le _)
      _ = 1 := h3
  clear_value δ₀
  -- Step 4: Cylinder `W` and geometric inclusions.
  let W : Set (EuclideanSpace ℝ (Fin d)) := c1HolderCylinder Q n φ (K₁ * h) h
  have hW_inward : HasLocalInwardTranslation W :=
    hasLocalInwardTranslation_c1HolderCylinder hn hdiff hinv hbd hΛ₀.le
      (mul_pos hK₁_pos hh_pos) hh_pos
  have hW_ballQ : W ⊆ Metric.ball Q r₀ :=
    (c1HolderCylinder_subset_ball hn hφ0 hdiff hinv hbd hΛ₀.le).trans
      (Metric.ball_subset_ball (by nlinarith only [hhr₀, hΛ₀, hK₁, hh_pos]))
  have hW_sub_D : W ⊆ D := fun z hz ↦ (hchart z (hW_ballQ hz)).mpr hz.2.1
  have hW_bdd : Bornology.IsBounded W := Metric.isBounded_ball.subset hW_ballQ
  have hx_in_W : x ∈ W := by
    have hxsub : x - Q = boundaryDist D x • n := (eq_sub_of_add_eq' hx_eq.symm).symm
    have hdot : ⟪x - Q, n⟫_ℝ = boundaryDist D x := by
      rw [hxsub, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    have hφx : φ (x - Q) = 0 := by
      rw [hxsub, show boundaryDist D x • n = 0 + boundaryDist D x • n by abel, hinv, hφ0]
    refine ⟨?_, by rw [hφx, hdot]; exact hδx_pos,
      by rw [hφx, hdot]; linarith only [hdist_lt, hh_pos]⟩
    rw [hdot, hxsub, sub_self, norm_zero]; positivity
  -- Bounds on `ψ_ε(z - Q)` and `s_+(z)` for `z ∈ W`.
  have hψ_W : ∀ z ∈ W, tangentGraph η Λ₀ n ε (z - Q) ≤ h / 2 := by
    intro z hz
    have h1 := tangentGraph_le_rpow (ε := ε) hη₀ hΛ₀.le n (z - Q)
    have hsq : ‖(z - Q) - ⟪z - Q, n⟫_ℝ • n‖ ^ 2 + ε ^ 2 ≤ 2 * (K₁ * h) ^ 2 := by
      nlinarith only [hz.1, norm_nonneg ((z - Q) - ⟪z - Q, n⟫_ℝ • n), hε_Kh, hε_pos]
    have h2 : (‖(z - Q) - ⟪z - Q, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ ((1 + η) / 2) ≤
        2 * (K₁ * h) ^ (1 + η) := by
      have h2p : (2 : ℝ) ^ ((1 + η) / 2) ≤ 2 := by
        calc (2 : ℝ) ^ ((1 + η) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [hη_hi])
          _ = 2 := Real.rpow_one 2
      calc (‖(z - Q) - ⟪z - Q, n⟫_ℝ • n‖ ^ 2 + ε ^ 2) ^ ((1 + η) / 2)
          ≤ (2 * (K₁ * h) ^ 2) ^ ((1 + η) / 2) :=
            Real.rpow_le_rpow (by positivity) hsq (by positivity)
        _ = (2 : ℝ) ^ ((1 + η) / 2) * ((K₁ * h) ^ 2) ^ ((1 + η) / 2) :=
            Real.mul_rpow zero_le_two (sq_nonneg _)
        _ = (2 : ℝ) ^ ((1 + η) / 2) * (K₁ * h) ^ (1 + η) := by
            rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]; congr 2; ring
        _ ≤ 2 * (K₁ * h) ^ (1 + η) :=
            mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg (by positivity) _)
    have hpow : (K₁ * h) ^ (1 + η) = K₁ ^ (1 + η) * (h ^ η * h) := by
      rw [Real.mul_rpow hK₁_pos.le hh_pos.le, Real.rpow_add hh_pos, Real.rpow_one]; ring
    calc tangentGraph η Λ₀ n ε (z - Q)
        ≤ 2 * Λ₀ * (2 * (K₁ * h) ^ (1 + η)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (4 * Λ₀ * K₁ ^ (1 + η) * h ^ η) * h := by rw [hpow]; ring
      _ ≤ (1 / 2 : ℝ) * h := mul_le_mul_of_nonneg_right h4Λ hh_pos.le
      _ = h / 2 := by ring
  have hW_ballQ2 : ∀ z ∈ W, ‖z - Q‖ < 2 * K₁ * h := fun z hz ↦ by
    have hdom := abs_chart_add_le_tangentGraph hη₀ hη_hi hΛ₀ hε_pos hε1 hφ0 hdiff hfd0
      hinv hbd hhol (z - Q)
    have hφ_le : |φ (z - Q)| ≤ h / 2 := by
      have := hψ_W z hz
      have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) * Λ₀ * ε ^ (1 + η) := by positivity
      linarith only [hdom, this, hnn]
    have hdot_le : |⟪z - Q, n⟫_ℝ| ≤ (3 / 2 : ℝ) * h := by
      rw [abs_le]
      exact ⟨by linarith only [hz.2.1, (abs_le.mp hφ_le).1, hh_pos],
        by linarith only [hz.2.2, (abs_le.mp hφ_le).2]⟩
    have hdec : z - Q = ((z - Q) - ⟪z - Q, n⟫_ℝ • n) + ⟪z - Q, n⟫_ℝ • n := by abel
    rw [hdec]
    calc ‖((z - Q) - ⟪z - Q, n⟫_ℝ • n) + ⟪z - Q, n⟫_ℝ • n‖
        ≤ ‖(z - Q) - ⟪z - Q, n⟫_ℝ • n‖ + ‖⟪z - Q, n⟫_ℝ • n‖ :=
          norm_add_le _ _
      _ = ‖(z - Q) - ⟪z - Q, n⟫_ℝ • n‖ + |⟪z - Q, n⟫_ℝ| := by
          rw [norm_smul, Real.norm_eq_abs, hn, mul_one]
      _ < K₁ * h + (3 / 2 : ℝ) * h := by linarith only [hz.1, hdot_le]
      _ ≤ 2 * K₁ * h := by nlinarith only [hK₁, hh_pos]
  have hW_ballx : W ⊆ Metric.ball x (3 * K₁ * h) := fun z hz ↦ by
    rw [Metric.mem_ball, dist_eq_norm, show z - x = (z - Q) - (x - Q) by abel]
    have h1 := (norm_sub_le (z - Q) (x - Q)).trans_lt (add_lt_add (hW_ballQ2 z hz)
      (by rw [hxQ_norm]; exact hdist_lt))
    linarith only [h1, show h / 2 ≤ K₁ * h by nlinarith only [hK₁, hh_pos]]
  have hs_W : ∀ z ∈ W, s_min ≤ tangentHeight Q n η Λ₀ ε 1 z ∧
      tangentHeight Q n η Λ₀ ε 1 z ≤ 2 * h := fun z hz ↦ by
    have hdom := abs_chart_add_le_tangentGraph hη₀ hη_hi hΛ₀ hε_pos hε1 hφ0 hdiff hfd0
      hinv hbd hhol (z - Q)
    have hψz := hψ_W z hz
    rw [tangentHeight_def, one_mul]
    have hφ_abs := abs_le.mp (le_rfl : |φ (z - Q)| ≤ |φ (z - Q)|)
    have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) * Λ₀ * ε ^ (1 + η) := by positivity
    dsimp only [s_min]
    exact ⟨by linarith only [hz.2.1, hdom, hφ_abs.1],
      by linarith only [hz.2.2, hdom, hψz, hφ_abs.2, hnn]⟩
  -- Step 5: Define the barrier `w` and verify all properties.
  set H : ℝ := M_cap * h
  set A : ℝ := A₀ * h ^ (-ε₀)
  have hH_pos : 0 < H := mul_pos hM_pos hh_pos
  have h2h_lt_H : 2 * h < H := by dsimp only [H]; nlinarith only [hM_cap, hh_pos]
  have hδH : δ₀ ≤ H := by
    have hsx := hs_W x hx_in_W; linarith only [h2δ₀_le, hsx.1, hsx.2, h2h_lt_H, hδ₀_pos]
  let u₁ := clampedTangentRpow Q n η Λ₀ ε 1 δ₀ H (α / 2)
  let u₂ := clampedTangentRpow Q n η Λ₀ ε 1 δ₀ H p
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    2 * h ^ (-(α / 2)) * (1 * u₁ z + (-A) * u₂ z - 0) * unitQuinticBump Q (8 * K₁ * h) z +
      1 * (1 - unitQuinticBump Q (K₁ * h) z)
  obtain ⟨hw_dom, hw_cont, hw_green⟩ := barrier_domain_and_green (σ := 1)
    (R_far := 8 * K₁ * h) (r_bump := K₁ * h) (c_sc := 2 * h ^ (-(α / 2)))
    (a₁ := 1) (a₂ := -A) (c₀ := 0) (c_b := 1)
    hadm hn hη₀ hη_hi hΛ₀.le hε_pos hε1 (by norm_num) hδ₀_pos hδH
    (half_pos hα₀) (by linarith only [hα₂])
    (by dsimp only [p]; linarith only [hα₀, hε₀_pos]) hp_lt_1.le
    (by positivity) (by positivity) (W := W)
    (fun z hz ↦ ⟨by linarith only [(hs_W z hz).1, h2δ₀_le, hδ₀_pos],
      by linarith only [(hs_W z hz).2, h2h_lt_H]⟩)
    (fun z hz ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      have hKh : 0 < K₁ * h := mul_pos hK₁_pos hh_pos
      exact (hW_ballQ2 z hz).trans_le (by linarith only [hKh]))
  have hAH : A * H ^ ε₀ = 1 / 2 := by
    dsimp only [A, H]
    rw [hA₀_def, Real.mul_rpow hM_pos.le hh_pos.le]
    have hm : M_cap ^ (-ε₀) * M_cap ^ ε₀ = 1 := by
      rw [← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero]
    have hh_c : h ^ (-ε₀) * h ^ ε₀ = 1 := by
      rw [← Real.rpow_add hh_pos, neg_add_cancel, Real.rpow_zero]
    calc (1 / 2 : ℝ) * M_cap ^ (-ε₀) * h ^ (-ε₀) * (M_cap ^ ε₀ * h ^ ε₀)
        = (1 / 2 : ℝ) * (M_cap ^ (-ε₀) * M_cap ^ ε₀) * (h ^ (-ε₀) * h ^ ε₀) := by ring
      _ = 1 / 2 := by rw [hm, hh_c]; ring
  have hg_half : ∀ z, (1 / 2 : ℝ) * u₁ z ≤ u₁ z - A * u₂ z := fun z ↦ by
    dsimp only [u₁, u₂]
    rw [clampedTangentRpow_def, clampedTangentRpow_def]
    set r : ℝ := min (max (tangentHeight Q n η Λ₀ ε 1 z) δ₀) H
    have hr_pos : 0 < r := lt_min (lt_of_lt_of_le hδ₀_pos (le_max_right _ _)) hH_pos
    rw [Real.rpow_add hr_pos]
    have hAr : A * r ^ ε₀ ≤ 1 / 2 := by
      calc A * r ^ ε₀ ≤ A * H ^ ε₀ := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hr_pos.le (min_le_right _ _) hε₀_pos.le) (by positivity)
        _ = 1 / 2 := hAH
    nlinarith only [hAr, Real.rpow_nonneg hr_pos.le (α / 2)]
  have hw_nn : ∀ z, 0 ≤ w z := fun z ↦ by
    dsimp only [w]
    have hu1_nn : 0 ≤ u₁ z :=
      Real.rpow_nonneg (hδ₀_pos.le.trans (le_min (le_max_right _ _) hδH)) _
    have h1 : 0 ≤ 1 * u₁ z + (-A) * u₂ z - 0 := by linarith only [hu1_nn, hg_half z]
    have h2 : 0 ≤ 1 - unitQuinticBump Q (K₁ * h) z :=
      sub_nonneg.mpr (unitQuinticBump_le_one _ _ _)
    have h3 : 0 ≤ unitQuinticBump Q (8 * K₁ * h) z := unitQuinticBump_nonneg _ _ _
    have h4 : 0 ≤ 2 * h ^ (-(α / 2)) := by positivity
    linarith only [h2, mul_nonneg (mul_nonneg h4 h1) h3]
  have hw_DW : ∀ z ∈ D \ W, 1 ≤ w z := fun z ⟨hzD, hznotW⟩ ↦ by
    by_cases hnorm : K₁ * h ≤ ‖z - Q‖
    · have hb0 : unitQuinticBump Q (K₁ * h) z = 0 :=
        unitQuinticBump_eq_zero_of_le_norm (mul_pos hK₁_pos hh_pos)
          (by linarith only [hnorm, mul_pos hK₁_pos hh_pos])
      dsimp only [w]
      have hu1_nn : 0 ≤ u₁ z :=
        Real.rpow_nonneg (hδ₀_pos.le.trans (le_min (le_max_right _ _) hδH)) _
      have hterm : 0 ≤ 2 * h ^ (-(α / 2)) * (1 * u₁ z + (-A) * u₂ z - 0) *
          unitQuinticBump Q (8 * K₁ * h) z :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith only [hu1_nn, hg_half z]))
          (unitQuinticBump_nonneg _ _ _)
      rw [hb0]; linarith only [hterm]
    · push Not at hnorm
      have hz_ball : z ∈ Metric.ball Q r₀ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hcoef : K₁ ≤ (2 + Λ₀) * K₁ + 2 := by nlinarith only [hΛ₀, hK₁_pos]
        exact hnorm.trans_le (by nlinarith only [hcoef, hhr₀, hh_pos])
      have hz_epi : φ (z - Q) < ⟪z - Q, n⟫_ℝ := (hchart z hz_ball).mp hzD
      have hz_proj : ‖(z - Q) - ⟪z - Q, n⟫_ℝ • n‖ < K₁ * h := by
        have hsq : ‖(z - Q) - ⟪z - Q, n⟫_ℝ • n‖ ^ 2 +
            ⟪z - Q, n⟫_ℝ ^ 2 = ‖z - Q‖ ^ 2 := by
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs,
            real_inner_smul_right]; ring
        have hle : ‖(z - Q) - ⟪z - Q, n⟫_ℝ • n‖ ≤ ‖z - Q‖ := by
          nlinarith only [hsq, norm_nonneg ((z - Q) - ⟪z - Q, n⟫_ℝ • n),
            norm_nonneg (z - Q), sq_nonneg ⟪z - Q, n⟫_ℝ]
        exact hle.trans_lt hnorm
      have hz_top : φ (z - Q) + h ≤ ⟪z - Q, n⟫_ℝ := by
        by_contra hlt; push Not at hlt; exact hznotW ⟨hz_proj, hz_epi, hlt⟩
      have hdom := abs_chart_add_le_tangentGraph hη₀ hη_hi hΛ₀ hε_pos hε1 hφ0 hdiff
        hfd0 hinv hbd hhol (z - Q)
      have hs_ge : h ≤ tangentHeight Q n η Λ₀ ε 1 z := by
        rw [tangentHeight_def, one_mul]
        have hnn : 0 ≤ (1 / 4 : ℝ) * Λ₀ * ε ^ (1 + η) := by positivity
        linarith only [hz_top, hdom, hnn, (abs_le.mp (le_rfl : |φ (z - Q)| ≤ |φ (z - Q)|)).1]
      have hu₁_ge : h ^ (α / 2) ≤ u₁ z := by
        dsimp only [u₁]; rw [clampedTangentRpow_def]
        refine Real.rpow_le_rpow hh_pos.le ?_ (half_pos hα₀).le
        exact le_min (hs_ge.trans (le_max_left _ _)) (by linarith only [h2h_lt_H, hh_pos])
      have hfar1 : unitQuinticBump Q (8 * K₁ * h) z = 1 :=
        unitQuinticBump_eq_one_of_norm_le (by positivity)
          (by linarith only [hnorm, mul_pos hK₁_pos hh_pos])
      have hcancel : h ^ (-(α / 2)) * h ^ (α / 2) = 1 := by
        rw [← Real.rpow_add hh_pos, neg_add_cancel, Real.rpow_zero]
      have hterm : 1 ≤ 2 * h ^ (-(α / 2)) * (1 * u₁ z + (-A) * u₂ z - 0) *
          unitQuinticBump Q (8 * K₁ * h) z := by
        rw [hfar1, mul_one]
        calc (1 : ℝ) = 2 * h ^ (-(α / 2)) * ((1 / 2 : ℝ) * h ^ (α / 2)) := by
              rw [show 2 * h ^ (-(α / 2)) * ((1 / 2 : ℝ) * h ^ (α / 2)) =
                h ^ (-(α / 2)) * h ^ (α / 2) by ring, hcancel]
          _ ≤ 2 * h ^ (-(α / 2)) * (1 * u₁ z + (-A) * u₂ z - 0) :=
              mul_le_mul_of_nonneg_left (by linarith only [hg_half z, hu₁_ge]) (by positivity)
      dsimp only [w]
      linarith only [hterm, sub_nonneg.mpr (unitQuinticBump_le_one Q (K₁ * h) z)]
  have hwx : w x ≤ 2 * (2 : ℝ) ^ (α / 2) * (boundaryDist D x / h) ^ (α / 2) := by
    have hbmp1 : unitQuinticBump Q (K₁ * h) x = 1 :=
      unitQuinticBump_eq_one_of_norm_le (mul_pos hK₁_pos hh_pos)
        (by rw [hxQ_norm]; nlinarith only [hdist_lt, hK₁, hh_pos])
    have hfar1 : unitQuinticBump Q (8 * K₁ * h) x = 1 :=
      unitQuinticBump_eq_one_of_norm_le (by positivity)
        (by rw [hxQ_norm]; nlinarith only [hdist_lt, hK₁, hh_pos])
    have hsx_eq :
        tangentHeight Q n η Λ₀ ε 1 x = boundaryDist D x + 2 * Λ₀ * ε ^ (1 + η) := by
      have hxsub : x - Q = boundaryDist D x • n := (eq_sub_of_add_eq' hx_eq.symm).symm
      rw [tangentHeight_def, one_mul, hxsub, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hn, one_pow, mul_one, show boundaryDist D x • n = 0 + boundaryDist D x • n by abel,
        tangentGraph_add_smul hn, tangentGraph_zero hε_pos]
    have hu₁_le : u₁ x ≤ (2 * boundaryDist D x) ^ (α / 2) := by
      dsimp only [u₁]; rw [clampedTangentRpow_def]
      rw [max_eq_left (by linarith only [(hs_W x hx_in_W).1, h2δ₀_le, hδ₀_pos])]
      exact Real.rpow_le_rpow
        (le_min (by linarith only [(hs_W x hx_in_W).1, hs_min_pos]) hH_pos.le)
        ((min_le_left _ _).trans (by linarith only [hsx_eq, hε_δx])) (half_pos hα₀).le
    have hu₂_nn : 0 ≤ u₂ x :=
      Real.rpow_nonneg (hδ₀_pos.le.trans (le_min (le_max_right _ _) hδH)) _
    dsimp only [w]
    rw [hbmp1, hfar1, sub_self, mul_zero, add_zero, mul_one]
    calc 2 * h ^ (-(α / 2)) * (1 * u₁ x + (-A) * u₂ x - 0)
        ≤ 2 * h ^ (-(α / 2)) * (2 * boundaryDist D x) ^ (α / 2) :=
          mul_le_mul_of_nonneg_left
            (by linarith only [hu₁_le, mul_nonneg (by positivity : 0 ≤ A) hu₂_nn])
            (by positivity)
      _ = 2 * (2 : ℝ) ^ (α / 2) * (boundaryDist D x / h) ^ (α / 2) := by
          rw [Real.mul_rpow zero_le_two hδx_pos.le, Real.div_rpow hδx_pos.le hh_pos.le,
            Real.rpow_neg hh_pos.le]
          ring
  -- Step 6: Pointwise generator upper bound on `W` → variational superharmonicity.
  have hgen_W : ∀ z ∈ W,
      nonlocalGenerator β α ψ κ w z ≤ -((3 / 8 : ℝ) * c_neg) * h ^ (-α) := by
    intro z hz
    have hsz := hs_W z hz
    have hs_lo : 2 * δ₀ ≤ tangentHeight Q n η Λ₀ ε 1 z := h2δ₀_le.trans hsz.1
    have hδ_kill : δ₀ ^ (α / 2) * (tangentHeight Q n η Λ₀ ε 1 z) ^ (-α) ≤ 1 := by
      have hanti : (tangentHeight Q n η Λ₀ ε 1 z) ^ (-α) ≤ s_min ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hs_min_pos hsz.1 (by linarith only [hα₀])
      exact (mul_le_mul_of_nonneg_left hanti (Real.rpow_nonneg hδ₀_pos.le _)).trans
        hδ₀_kill_min
    have h1 := hgen1 (σ := 1) hn hε_pos hε1 (by norm_num) hδ₀_pos hMh (x := z)
      (by linarith only [hs_lo, hδ₀_pos])
      (by dsimp only [H]; nlinarith only [hsz.2, hM_cap, hh_pos])
    have h2 := hgen2 (σ := 1) hn hε_pos hε1 (by norm_num) hδ₀_pos hMh (x := z)
      (by linarith only [hs_lo, hδ₀_pos])
      (by dsimp only [H]; nlinarith only [hsz.2, hM_cap, hh_pos])
    have hκ_z := hκ.2.2.2.2.2.1 z z
    have hκ_nn : 0 ≤ κ z z := (inv_pos.mpr hL₃).le.trans hκ_z.1
    have hu₁_gen :
        Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            (u₁ (z + v) + u₁ (z - v) - 2 * u₁ z) *
              stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
          Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            (u₁ (z + v) - u₁ z) * (κ z (z + v) - κ z z) *
              stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
          (1 / 2 : ℝ) * κ z z * (∫ v, (u₁ (z + v) + u₁ (z - v) - 2 * u₁ z) *
              stableLikeRadialProfile β d α ψ ‖v‖) +
            ∫ v, (u₁ (z + v) - u₁ z) * (κ z (z + v) - κ z z) *
              stableLikeRadialProfile β d α ψ ‖v‖ ≤
            C_err * ((tangentHeight Q n η Λ₀ ε 1 z) ^ (α / 2 + η - α) +
              (tangentHeight Q n η Λ₀ ε 1 z) ^ (α / 2 + 2 * ε₀ - α) +
              δ₀ ^ (α / 2) * (tangentHeight Q n η Λ₀ ε 1 z) ^ (-α) + 1) + C_dr := by
      refine ⟨h1.1, h1.2.1, ?_⟩
      have hup := h1.2.2.2.1 hs_lo
      rw [oneDimFractionalConst_half_eq_zero hα₀ hα₂, mul_zero, zero_mul, zero_add] at hup
      have hdr := (abs_le.mp h1.2.2.2.2).2
      have hmul := mul_le_mul_of_nonneg_left hup (by positivity : 0 ≤ (1 / 2 : ℝ) * κ z z)
      have hbr_nn : 0 ≤ (tangentHeight Q n η Λ₀ ε 1 z) ^ (α / 2 + η - α) +
          (tangentHeight Q n η Λ₀ ε 1 z) ^ (α / 2 + 2 * ε₀ - α) +
          δ₀ ^ (α / 2) * (tangentHeight Q n η Λ₀ ε 1 z) ^ (-α) + 1 := by
        have hsp : 0 ≤ tangentHeight Q n η Λ₀ ε 1 z := by linarith only [hs_lo, hδ₀_pos]
        positivity
      have hcoeff : (1 / 2 : ℝ) * κ z z * C_e1 ≤ C_err :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ_z.2 (by norm_num)) hCe1).trans
          hCe1_le
      calc _ ≤ (1 / 2 : ℝ) * κ z z * (C_e1 * _) + C_d1 := add_le_add hmul hdr
        _ = ((1 / 2 : ℝ) * κ z z * C_e1) * _ + C_d1 := by ring
        _ ≤ C_err * _ + C_dr := add_le_add (mul_le_mul_of_nonneg_right hcoeff hbr_nn) hCd1_le
    have hu₂_gen :
        Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            (u₂ (z + v) + u₂ (z - v) - 2 * u₂ z) *
              stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
          Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            (u₂ (z + v) - u₂ z) * (κ z (z + v) - κ z z) *
              stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
          c_main * (tangentHeight Q n η Λ₀ ε 1 z) ^ (α / 2 + ε₀ - α) -
            C_err * ((tangentHeight Q n η Λ₀ ε 1 z) ^ (α / 2 + ε₀ + η - α) +
              (tangentHeight Q n η Λ₀ ε 1 z) ^ (α / 2 + 2 * ε₀ - α) +
              (M_cap * h) ^ (α / 2 + ε₀ - α) + 1) - C_dr ≤
            (1 / 2 : ℝ) * κ z z * (∫ v, (u₂ (z + v) + u₂ (z - v) - 2 * u₂ z) *
              stableLikeRadialProfile β d α ψ ‖v‖) +
            ∫ v, (u₂ (z + v) - u₂ z) * (κ z (z + v) - κ z z) *
              stableLikeRadialProfile β d α ψ ‖v‖ := by
      refine ⟨h2.1, h2.2.1, ?_⟩
      have hlo := h2.2.2.1
      have hdr := (abs_le.mp h2.2.2.2.2).1
      have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ (1 / 2 : ℝ) * κ z z)
      have hL_ge1 : 1 ≤ ‖n + (1 : ℝ) • tangentGraphGrad η Λ₀ n ε (z - Q)‖ := by
        have horth : ⟪tangentGraphGrad η Λ₀ n ε (z - Q), n⟫_ℝ = 0 := by
          have hd1 : HasFDerivAt (tangentGraph η Λ₀ n ε)
              (innerSL ℝ (tangentGraphGrad η Λ₀ n ε (z - Q))) ((z - Q) + (0 : ℝ) • n) := by
            simpa using hasFDerivAt_tangentGraph (η := η) (Λ₀ := Λ₀) hn hε_pos (z - Q)
          have hlin : HasDerivAt (fun t : ℝ ↦ (z - Q) + t • n) n 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).smul_const n |>.const_add (z - Q)
          have hcomp := hd1.comp_hasDerivAt (0 : ℝ) hlin
          have hconst : (tangentGraph η Λ₀ n ε ∘ fun t : ℝ ↦ (z - Q) + t • n) =
              fun _ ↦ tangentGraph η Λ₀ n ε (z - Q) :=
            funext fun t ↦ tangentGraph_add_smul hn _ t
          rw [hconst] at hcomp
          simpa only [innerSL_apply_apply] using hcomp.unique (hasDerivAt_const (0 : ℝ) _)
        have hsq : ‖n + (1 : ℝ) • tangentGraphGrad η Λ₀ n ε (z - Q)‖ ^ 2 =
            1 + ‖tangentGraphGrad η Λ₀ n ε (z - Q)‖ ^ 2 := by
          rw [one_smul, norm_add_sq_real, hn, one_pow,
            real_inner_comm (tangentGraphGrad η Λ₀ n ε (z - Q)) n, horth, mul_zero, add_zero]
        nlinarith only [hsq, norm_nonneg (n + (1 : ℝ) • tangentGraphGrad η Λ₀ n ε (z - Q)),
          sq_nonneg ‖tangentGraphGrad η Λ₀ n ε (z - Q)‖]
      have hLα : 1 ≤ ‖n + (1 : ℝ) • tangentGraphGrad η Λ₀ n ε (z - Q)‖ ^ α :=
        Real.one_le_rpow hL_ge1 hα₀.le
      have hmain_ge : c_main ≤ (1 / 2 : ℝ) * κ z z *
          (‖n + (1 : ℝ) • tangentGraphGrad η Λ₀ n ε (z - Q)‖ ^ α *
            sliceConst d α * oneDimFractionalConst α p) := by
        rw [hc_main_def]
        have hsl := sliceConst_pos hd hα₀
        have h1d := oneDimFractionalConst_pos_of_half_lt hα₀ hα₂
          (by dsimp only [p]; linarith only [hε₀_pos]) hp_lt_α
        calc (1 / 2 : ℝ) * L₃⁻¹ * sliceConst d α * oneDimFractionalConst α (α / 2 + ε₀)
            ≤ (1 / 2 : ℝ) * κ z z * (1 * sliceConst d α * oneDimFractionalConst α p) := by
              nlinarith only [hκ_z.1, mul_pos hsl h1d]
          _ ≤ (1 / 2 : ℝ) * κ z z *
                (‖n + (1 : ℝ) • tangentGraphGrad η Λ₀ n ε (z - Q)‖ ^ α *
                  sliceConst d α * oneDimFractionalConst α p) := by
              have hprod : 0 ≤ sliceConst d α * oneDimFractionalConst α p := by positivity
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_right hLα hprod
      have hbr_nn : 0 ≤ (tangentHeight Q n η Λ₀ ε 1 z) ^ (α / 2 + ε₀ + η - α) +
          (tangentHeight Q n η Λ₀ ε 1 z) ^ (α / 2 + 2 * ε₀ - α) +
          (M_cap * h) ^ (α / 2 + ε₀ - α) + 1 := by
        have hsp : 0 ≤ tangentHeight Q n η Λ₀ ε 1 z := by linarith only [hs_lo, hδ₀_pos]
        positivity
      have hcoeff : (1 / 2 : ℝ) * κ z z * C_e2 ≤ C_err :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ_z.2 (by norm_num)) hCe2).trans
          hCe2_le
      have hsp_nn : 0 ≤ (tangentHeight Q n η Λ₀ ε 1 z) ^ (α / 2 + ε₀ - α) :=
        Real.rpow_nonneg (by linarith only [hs_lo, hδ₀_pos]) _
      have hm1 := mul_le_mul_of_nonneg_right hmain_ge hsp_nn
      have hm2 := mul_le_mul_of_nonneg_right hcoeff hbr_nn
      dsimp only [p, θ] at hmul hm1 ⊢
      linarith only [hmul, hdr, hm1, hm2, hCd2_le]
    have hbmp_gen :
        Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            (unitQuinticBump Q (K₁ * h) (z + v) + unitQuinticBump Q (K₁ * h) (z - v) -
              2 * unitQuinticBump Q (K₁ * h) z) *
              stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
          Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
            (unitQuinticBump Q (K₁ * h) (z + v) - unitQuinticBump Q (K₁ * h) z) *
              (κ z (z + v) - κ z z) * stableLikeRadialProfile β d α ψ ‖v‖) volume ∧
          |nonlocalGenerator β α ψ κ (unitQuinticBump Q (K₁ * h)) z| ≤
            C_bump * (K₁ * h) ^ (-α) := by
        obtain ⟨_, _, _, _, _, _, hgb⟩ := nonlocalGenerator_integrable_and_bound hadm hκ
        have hbm :=
          (lipschitzWith_unitQuinticBump Q (mul_pos hK₁_pos hh_pos)).continuous.measurable
        have hi := hgb hbm zero_le_one (by positivity) (by positivity) (mul_pos hK₁_pos hh_pos)
          hK₁h (x := z) (abs_unitQuinticBump_le_one Q (K₁ * h))
          (fun v _ ↦ (unitQuinticBump_diff_bounds Q (mul_pos hK₁_pos hh_pos) z v).1)
          (fun v _ ↦ (unitQuinticBump_diff_bounds Q (mul_pos hK₁_pos hh_pos) z v).2)
        exact ⟨hi.1, hi.2.1, hbmp_bd Q (mul_pos hK₁_pos hh_pos) hK₁h z⟩
    have hz_far : ∀ y ∈ Metric.ball z (K₁ * h), unitQuinticBump Q (8 * K₁ * h) y = 1 :=
      fun y hy ↦ unitQuinticBump_eq_one_of_norm_le (by positivity) (by
        rw [Metric.mem_ball, dist_eq_norm] at hy
        rw [show y - Q = (y - z) + (z - Q) by abel]
        have := (norm_add_le (y - z) (z - Q)).trans_lt (add_lt_add hy (hW_ballQ2 z hz))
        linarith only [this, mul_pos hK₁_pos hh_pos])
    have hweq : w = fun y ↦ 2 * h ^ (-(α / 2)) * (u₁ y - A * u₂ y) *
        unitQuinticBump Q (8 * K₁ * h) y + (1 - unitQuinticBump Q (K₁ * h) y) := by
      ext y; dsimp only [w]; ring
    rw [hweq]
    have hres := upperBarrier_generator_le hd hadm hn hη_lo hη_hi hΛ₀ hε₀_pos hp_lt_α
      hp_lt_1 hL₃ hC_err_pos.le hM_cap hA₀_def hK₁ hh_pos hMh hK₁h hε_pos hε1 hδ₀_pos
      hc_main_def hc_neg_def hcap hbmp_K₁ hh_t1c hh_t1d hh_t2b hh_t2c hz_far hs_lo hsz.2
      hδ_kill hu₁_gen hu₂_gen hbmp_gen
    linarith only [hres]
  refine ⟨W, w, hW_inward, hW_sub_D, hW_bdd, hx_in_W, hW_ballx, hw_dom, hw_cont.continuousOn,
    hw_nn, hw_DW, hwx, ?_⟩
  intro K φ hφ_supp hφ_W hφ_lip hφ_nn
  obtain ⟨hint_prod, hgreen⟩ := hw_green hφ_supp hφ_W hφ_lip
  rw [hgreen]
  have hφ_int : IntegrableOn φ W volume :=
    (hφ_lip.continuous.integrable_of_hasCompactSupport hφ_supp).integrableOn
  have hmono : ∫ z in W, φ z * nonlocalGenerator β α ψ κ w z ≤
      ∫ z in W, -((3 / 8 : ℝ) * c_neg * h ^ (-α) * φ z) := by
    refine setIntegral_mono_on hint_prod (hφ_int.const_mul _).neg
      hW_inward.isOpen.measurableSet fun z hz ↦ ?_
    linarith only [mul_le_mul_of_nonneg_left (hgen_W z hz) (hφ_nn z)]
  rw [integral_neg, integral_const_mul] at hmono
  linarith only [hmono]

/-- **Small-Time Boundary Survival Upper Bound**: on every uniform $C^{1,\eta}$ open set
$D \subseteq \mathbb{R}^d$ ($\alpha / 2 < \eta \le 1$) with nonempty complement,
$$P_t^D 1(x) \le C\,\bigl(1 \wedge \delta_D(x) / t^{1/\alpha}\bigr)^{\alpha / 2}$$
uniformly for $t \in (0, T]$ and $x \in D$. -/
theorem exists_c1Holder_survivalProb_upper (hd : 1 ≤ d)
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    {η r₀ Λ₀ T : ℝ} (hη_lo : α / 2 < η) (hη_hi : η ≤ 1)
    (hr₀ : 0 < r₀) (hΛ₀ : 0 < Λ₀) (hT : 0 < T) :
    ∃ C ≥ (1 : ℝ), ∀ {D : Set (EuclideanSpace ℝ (Fin d))},
      IsC1HolderOpenSet η r₀ Λ₀ D → Dᶜ.Nonempty →
      ∀ t ∈ Ioc 0 T, ∀ x ∈ D,
        survivalProb (pD D) D t x volume ≤ C * dirichletBoundaryFactor α D t x := by
  have hα₀ : 0 < α := hsys.admissible.alpha_pos
  obtain ⟨h₀, hh₀_pos, _, _, C_bar, hC_bar, c_t, hc_t, hbar⟩ :=
    exists_c1Holder_upper_barrier_for_comparison hd hsys.admissible hη_lo hη_hi hr₀ hΛ₀
  set M_h : ℝ := max 1 (max (c_t ^ (-α⁻¹)) (T ^ α⁻¹ / h₀))
  have hM_h_ge1 : 1 ≤ M_h := le_max_left _ _
  have hM_h_pos : 0 < M_h := by linarith
  set m_h : ℝ := min 1 ((1 / 2 : ℝ) * min (h₀ / T ^ α⁻¹) (c_t ^ α⁻¹))
  have hm_h_pos : 0 < m_h :=
    lt_min zero_lt_one (mul_pos (by norm_num) (lt_min (by positivity) (by positivity)))
  set C : ℝ := max 1 (max (C_bar * M_h ^ (α / 2)) (m_h ^ (-(α / 2))))
  refine ⟨C, le_max_left _ _, fun {D} hD hDc t ht x hxD ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have ht_le : t ≤ T := ht.2
  have hδ_nn : 0 ≤ boundaryDist D x := boundaryDist_nonneg D x
  set h : ℝ := min h₀ ((c_t * t) ^ α⁻¹)
  have hh_pos : 0 < h := lt_min hh₀_pos (Real.rpow_pos_of_pos (mul_pos hc_t ht_pos) _)
  have hh_le_h₀ : h ≤ h₀ := min_le_left _ _
  have htα_pos : 0 < t ^ α⁻¹ := Real.rpow_pos_of_pos ht_pos _
  rw [dirichletBoundaryFactor_of_pos α D ht_pos x]
  by_cases hdist : boundaryDist D x < h / 2
  · obtain ⟨W, w, hW_inward, hW_sub_D, hW_bdd, hxW, _, hw_dom, hw_cont, hw_nn, hw_DW, hwx,
        hw_super⟩ := hbar hD hDc ⟨hh_pos, hh_le_h₀⟩ hxD hdist
    have hct_ge : t⁻¹ ≤ c_t * h ^ (-α) := by
      have h1 : ((c_t * t) ^ α⁻¹) ^ (-α) ≤ h ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hh_pos (min_le_right _ _) (by linarith)
      have h2 : ((c_t * t) ^ α⁻¹) ^ (-α) = (c_t * t)⁻¹ := by
        rw [← Real.rpow_mul (mul_pos hc_t ht_pos).le,
          show α⁻¹ * -α = -1 by field_simp [hα₀.ne'], Real.rpow_neg_one]
      have h3 := mul_le_mul_of_nonneg_left (h2 ▸ h1) hc_t.le
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hc_t.ne', one_mul] at h3
      exact h3
    have hsurv_le : survivalProb (pD D) D t x volume ≤ w x :=
      survivalProb_le_of_barrier hsys hD.hasLocalInwardTranslation hW_inward hW_sub_D hW_bdd
        ht_pos hw_dom hw_cont (ae_of_all _ hw_nn) (ae_of_all _ hw_DW)
        (fun {K} {φ} hφ_supp hφ_W hφ_lip hφ_nn ↦ by
          have hint_nn : 0 ≤ ∫ z in W, φ z :=
            setIntegral_nonneg hW_inward.isOpen.measurableSet fun z _ ↦ hφ_nn z
          exact (mul_le_mul_of_nonneg_right hct_ge hint_nn).trans
            (hw_super hφ_supp hφ_W hφ_lip hφ_nn)) x hxW
    have hratio : t ^ α⁻¹ / h ≤ M_h := by
      rcases le_total h₀ ((c_t * t) ^ α⁻¹) with hle | hle
      · rw [show h = h₀ from min_eq_left hle]
        have hpow_le := Real.rpow_le_rpow ht_pos.le ht_le (inv_nonneg.mpr hα₀.le)
        exact (div_le_div_of_nonneg_right hpow_le hh₀_pos.le).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      · rw [show h = (c_t * t) ^ α⁻¹ from min_eq_right hle, Real.mul_rpow hc_t.le ht_pos.le,
          mul_comm (c_t ^ α⁻¹), div_mul_eq_div_div, div_self htα_pos.ne', one_div,
          ← Real.rpow_neg hc_t.le]
        exact (le_max_left _ _).trans (le_max_right _ _)
    have hmin_le : boundaryDist D x / h ≤ M_h * min 1 (boundaryDist D x / t ^ α⁻¹) := by
      rcases le_total 1 (boundaryDist D x / t ^ α⁻¹) with hle | hle
      · rw [min_eq_left hle, mul_one]
        exact ((div_le_one hh_pos).mpr (by linarith)).trans hM_h_ge1
      · rw [min_eq_right hle, show boundaryDist D x / h =
            (t ^ α⁻¹ / h) * (boundaryDist D x / t ^ α⁻¹) by
              field_simp [hh_pos.ne', htα_pos.ne']]
        exact mul_le_mul_of_nonneg_right hratio (div_nonneg hδ_nn htα_pos.le)
    have hpow := Real.rpow_le_rpow (div_nonneg hδ_nn hh_pos.le) hmin_le (half_pos hα₀).le
    rw [Real.mul_rpow hM_h_pos.le (le_min zero_le_one (div_nonneg hδ_nn htα_pos.le))] at hpow
    have hC1 : C_bar * M_h ^ (α / 2) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc survivalProb (pD D) D t x volume
        ≤ C_bar * (boundaryDist D x / h) ^ (α / 2) := hsurv_le.trans hwx
      _ ≤ C_bar * (M_h ^ (α / 2) * (min 1 (boundaryDist D x / t ^ α⁻¹)) ^ (α / 2)) :=
          mul_le_mul_of_nonneg_left hpow (by linarith)
      _ = (C_bar * M_h ^ (α / 2)) * (min 1 (boundaryDist D x / t ^ α⁻¹)) ^ (α / 2) := by ring
      _ ≤ C * (min 1 (boundaryDist D x / t ^ α⁻¹)) ^ (α / 2) :=
          mul_le_mul_of_nonneg_right hC1
            (Real.rpow_nonneg (le_min zero_le_one (div_nonneg hδ_nn htα_pos.le)) _)
  · push Not at hdist
    have h1 : survivalProb (pD D) D t x volume ≤ 1 :=
      (hsys.killedFamily.isSymmetricSubMarkovDensity hD.isOpen).survivalProb_le_one ht_pos x
    have hratio : min (h₀ / T ^ α⁻¹) (c_t ^ α⁻¹) ≤ h / t ^ α⁻¹ := by
      have ha : h₀ / T ^ α⁻¹ ≤ h₀ / t ^ α⁻¹ :=
        div_le_div_of_nonneg_left hh₀_pos.le htα_pos
          (Real.rpow_le_rpow ht_pos.le ht_le (inv_nonneg.mpr hα₀.le))
      have hb : (c_t * t) ^ α⁻¹ / t ^ α⁻¹ = c_t ^ α⁻¹ := by
        rw [Real.mul_rpow hc_t.le ht_pos.le, mul_div_cancel_right₀ _ htα_pos.ne']
      rw [show h / t ^ α⁻¹ = min (h₀ / t ^ α⁻¹) ((c_t * t) ^ α⁻¹ / t ^ α⁻¹) from
        (min_div_div_right htα_pos.le h₀ ((c_t * t) ^ α⁻¹)).symm, hb]
      exact min_le_min ha le_rfl
    have hm_le : m_h ≤ min 1 (boundaryDist D x / t ^ α⁻¹) := by
      refine min_le_min le_rfl ?_
      calc (1 / 2 : ℝ) * min (h₀ / T ^ α⁻¹) (c_t ^ α⁻¹)
          ≤ (1 / 2 : ℝ) * (h / t ^ α⁻¹) := mul_le_mul_of_nonneg_left hratio (by norm_num)
        _ = (h / 2) / t ^ α⁻¹ := by ring
        _ ≤ boundaryDist D x / t ^ α⁻¹ := div_le_div_of_nonneg_right hdist htα_pos.le
    have hpow := Real.rpow_le_rpow hm_h_pos.le hm_le (half_pos hα₀).le
    have hcancel : m_h ^ (-(α / 2)) * m_h ^ (α / 2) = 1 := by
      rw [← Real.rpow_add hm_h_pos, neg_add_cancel, Real.rpow_zero]
    have hC2 : m_h ^ (-(α / 2)) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    calc survivalProb (pD D) D t x volume
        ≤ 1 := h1
      _ = m_h ^ (-(α / 2)) * m_h ^ (α / 2) := hcancel.symm
      _ ≤ m_h ^ (-(α / 2)) * (min 1 (boundaryDist D x / t ^ α⁻¹)) ^ (α / 2) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hm_h_pos.le _)
      _ ≤ C * (min 1 (boundaryDist D x / t ^ α⁻¹)) ^ (α / 2) :=
          mul_le_mul_of_nonneg_right hC2
            (Real.rpow_nonneg (le_min zero_le_one (div_nonneg hδ_nn htα_pos.le)) _)

end UpperBarrierAndSurvival

end ProbabilityTheory
