/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.KrylovSafonov.PowerDecay
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Euclidean
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.MetricSpace.Holder

/-!
# Krylov–Safonov and Abstract Evans–Krylov Interior Oscillation Decay

This file establishes interior Hölder regularity in Euclidean space for non-divergence-form
uniformly elliptic operators directly from the Krylov–Safonov `L^ε` power decay estimate
(`TauCeti.PDE.exists_volume_setOf_le_inter_dyadicCube_le_rpow_mul`):

## Main results

- `TauCeti.SmoothTwoForm.IsKahler.exists_krylovSafonov_holderOnWith`:
  interior `C^{0,α₀}` Hölder bound for `C²` solutions of `|∑ a^{ij} ∂_i∂_j u| ≤ M_f`.
- `TauCeti.SmoothTwoForm.IsKahler.exists_evansKrylov_holderOnWith`:
  abstract union-bound Evans–Krylov interior `C^{0,α₁}` Hölder bound for a finite family of
  `C²` subsolutions `∑ a^{ij} ∂_i∂_j w_s ≥ -C_sub` satisfying a uniformly positive linear
  concavity inequality `-C_g dist(x, y)^{α₀} ≤ ∑_s β_s(x) (w_s(y) - w_s(x))`.
-/

public section
noncomputable section

open Metric MeasureTheory Set TauCeti.PDE
open scoped ENNReal NNReal

namespace TauCeti.SmoothTwoForm.IsKahler

/-! ### Section 1: Geometric Oscillation Decay and Hölder Extraction -/

section GeomDecay

private lemma geom_decay_of_step {W : ℝ → ℝ} {R γ θ β A : ℝ}
    (hR : 0 < R) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hθ1 : θ < 1) (hβ : 0 < β)
    (hW_nn : ∀ ρ, 0 < ρ → ρ ≤ R → 0 ≤ W ρ)
    (hW_mono : ∀ ρ₁ ρ₂, 0 < ρ₁ → ρ₁ ≤ ρ₂ → ρ₂ ≤ R → W ρ₁ ≤ W ρ₂)
    (hstep : ∀ ρ, 0 < ρ → ρ ≤ R → W (γ * ρ) ≤ θ * W ρ + A * ρ ^ β) :
    let μ : ℝ := max θ (γ ^ β)
    let η : ℝ := (1 + μ) / 2
    let α₁ : ℝ := Real.log η / Real.log γ
    let B : ℝ := max (W R) (A * R ^ β / (η - μ))
    0 < α₁ ∧ α₁ < β ∧
      ∀ ρ, 0 < ρ → ρ ≤ R → W ρ ≤ B * γ ^ (-α₁) * R ^ (-α₁) * ρ ^ α₁ := by
  intro μ η α₁ B
  have hγβ_lt1 : γ ^ β < 1 := Real.rpow_lt_one hγ0.le hγ1 hβ
  have hγβ_pos : 0 < γ ^ β := Real.rpow_pos_of_pos hγ0 β
  have hμ_lt1 : μ < 1 := max_lt hθ1 hγβ_lt1
  have hμ_pos : 0 < μ := hγβ_pos.trans_le (le_max_right _ _)
  have hη_gt_μ : μ < η := by simp only [η]; linarith
  have hη_lt1 : η < 1 := by simp only [η]; linarith
  have hη_pos : 0 < η := hμ_pos.trans hη_gt_μ
  have hlogγ_neg : Real.log γ < 0 := Real.log_neg hγ0 hγ1
  have hlogη_neg : Real.log η < 0 := Real.log_neg hη_pos hη_lt1
  have hα₁_pos : 0 < α₁ := div_pos_of_neg_of_neg hlogη_neg hlogγ_neg
  have hα₁_lt_β : α₁ < β := by
    have hlog_lt : Real.log (γ ^ β) < Real.log η :=
      Real.log_lt_log hγβ_pos ((le_max_right _ _).trans_lt hη_gt_μ)
    rw [Real.log_rpow hγ0] at hlog_lt
    exact (div_lt_iff_of_neg hlogγ_neg).2 (by linarith)
  have hγ_rpow_α₁ : γ ^ α₁ = η := by
    rw [Real.rpow_def_of_pos hγ0]
    have hne : Real.log γ ≠ 0 := hlogγ_neg.ne
    have : Real.log γ * α₁ = Real.log η := by simp only [α₁]; field_simp [hne]
    rw [this, Real.exp_log hη_pos]
  have hB_nn : 0 ≤ B := (hW_nn R hR le_rfl).trans (le_max_left _ _)
  have hiter (j : ℕ) : W (γ ^ j * R) ≤ B * η ^ j := by
    induction j with
    | zero =>
      rw [pow_zero, one_mul, pow_zero, mul_one]
      exact le_max_left (W R) (A * R ^ β / (η - μ))
    | succ j ih =>
      have hρ_pos : 0 < γ ^ j * R := mul_pos (pow_pos hγ0 j) hR
      have hρ_le : γ ^ j * R ≤ R := by
        calc γ ^ j * R ≤ 1 * R := mul_le_mul_of_nonneg_right (pow_le_one₀ hγ0.le hγ1.le) hR.le
          _ = R := one_mul R
      have h1 := hstep (γ ^ j * R) hρ_pos hρ_le
      have hrew : γ * (γ ^ j * R) = γ ^ (j + 1) * R := by rw [pow_succ']; ring
      rw [hrew] at h1
      have hterm1 : θ * W (γ ^ j * R) ≤ μ * (B * η ^ j) := by
        calc θ * W (γ ^ j * R) ≤ μ * W (γ ^ j * R) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (hW_nn _ hρ_pos hρ_le)
          _ ≤ μ * (B * η ^ j) := mul_le_mul_of_nonneg_left ih hμ_pos.le
      have hterm2 : A * (γ ^ j * R) ^ β ≤ (η - μ) * (B * η ^ j) := by
        have hpow_eq : (γ ^ j * R) ^ β = (γ ^ β) ^ j * R ^ β := by
          rw [Real.mul_rpow (pow_nonneg hγ0.le j) hR.le, ← Real.rpow_natCast,
            ← Real.rpow_mul hγ0.le, mul_comm (j : ℝ) β, Real.rpow_mul hγ0.le, Real.rpow_natCast]
        have hpow_le : (γ ^ β) ^ j ≤ η ^ j :=
          pow_le_pow_left₀ hγβ_pos.le ((le_max_right _ _).trans hη_gt_μ.le) j
        have hAR : A * R ^ β ≤ (η - μ) * B := by
          have hsub : 0 < η - μ := sub_pos.2 hη_gt_μ
          have hleB : A * R ^ β / (η - μ) ≤ B := le_max_right (W R) (A * R ^ β / (η - μ))
          have h := (div_le_iff₀ hsub).1 hleB
          linarith
        calc A * (γ ^ j * R) ^ β = (A * R ^ β) * (γ ^ β) ^ j := by rw [hpow_eq]; ring
          _ ≤ ((η - μ) * B) * η ^ j :=
              mul_le_mul hAR hpow_le (pow_nonneg hγβ_pos.le j) (mul_nonneg (by linarith) hB_nn)
          _ = (η - μ) * (B * η ^ j) := by ring
      calc W (γ ^ (j + 1) * R) ≤ θ * W (γ ^ j * R) + A * (γ ^ j * R) ^ β := h1
        _ ≤ μ * (B * η ^ j) + (η - μ) * (B * η ^ j) := add_le_add hterm1 hterm2
        _ = B * η ^ (j + 1) := by rw [pow_succ]; ring
  refine ⟨hα₁_pos, hα₁_lt_β, fun ρ hρ0 hρR ↦ ?_⟩
  let x : ℝ := Real.log (ρ / R) / Real.log γ
  have hx_nn : 0 ≤ x := by
    have hlog_np : Real.log (ρ / R) ≤ 0 :=
      Real.log_nonpos (div_pos hρ0 hR).le ((div_le_one hR).2 hρR)
    exact div_nonneg_of_nonpos hlog_np hlogγ_neg.le
  let j : ℕ := ⌊x⌋₊
  have hj_le : (j : ℝ) ≤ x := Nat.floor_le hx_nn
  have hx_lt : x < (j : ℝ) + 1 := Nat.lt_floor_add_one x
  have hρ_le_pow : ρ ≤ γ ^ j * R := by
    have hlog_ge : (j : ℝ) * Real.log γ ≥ Real.log (ρ / R) := by
      have := (le_div_iff_of_neg hlogγ_neg).1 hj_le; linarith
    have hexp := Real.exp_le_exp.2 hlog_ge
    rw [Real.exp_log (div_pos hρ0 hR), mul_comm, ← Real.rpow_def_of_pos hγ0,
      Real.rpow_natCast] at hexp
    exact (div_le_iff₀ hR).1 hexp
  have hpow_lt_ρ : γ ^ (j + 1) * R < ρ := by
    have hlog_lt : Real.log (ρ / R) > ((j : ℝ) + 1) * Real.log γ := by
      have := (div_lt_iff_of_neg hlogγ_neg).1 hx_lt; linarith
    have hexp := Real.exp_lt_exp.2 hlog_lt
    rw [Real.exp_log (div_pos hρ0 hR), mul_comm, ← Real.rpow_def_of_pos hγ0,
      ← Nat.cast_add_one, Real.rpow_natCast] at hexp
    exact (lt_div_iff₀ hR).1 hexp
  have hηj : η ^ j ≤ γ ^ (-α₁) * R ^ (-α₁) * ρ ^ α₁ := by
    have hη_eq : η ^ j = γ ^ (-α₁) * (γ ^ (j + 1)) ^ α₁ := by
      rw [← hγ_rpow_α₁, ← Real.rpow_natCast, ← Real.rpow_mul hγ0.le,
        ← Real.rpow_natCast γ (j + 1), ← Real.rpow_mul hγ0.le, ← Real.rpow_add hγ0]
      congr 1; push_cast; ring
    have hγj1_lt : γ ^ (j + 1) < ρ / R := (lt_div_iff₀ hR).2 hpow_lt_ρ
    have hrpow : (γ ^ (j + 1)) ^ α₁ ≤ (ρ / R) ^ α₁ :=
      Real.rpow_le_rpow (pow_nonneg hγ0.le _) hγj1_lt.le hα₁_pos.le
    rw [Real.div_rpow hρ0.le hR.le, div_eq_mul_inv, ← Real.rpow_neg hR.le] at hrpow
    calc η ^ j = γ ^ (-α₁) * (γ ^ (j + 1)) ^ α₁ := hη_eq
      _ ≤ γ ^ (-α₁) * (ρ ^ α₁ * R ^ (-α₁)) :=
          mul_le_mul_of_nonneg_left hrpow (Real.rpow_pos_of_pos hγ0 _).le
      _ = γ ^ (-α₁) * R ^ (-α₁) * ρ ^ α₁ := by ring
  calc W ρ ≤ W (γ ^ j * R) := hW_mono ρ (γ ^ j * R) hρ0 hρ_le_pow
        (by calc γ ^ j * R ≤ 1 * R := mul_le_mul_of_nonneg_right (pow_le_one₀ hγ0.le hγ1.le) hR.le
              _ = R := one_mul R)
    _ ≤ B * η ^ j := hiter j
    _ ≤ B * (γ ^ (-α₁) * R ^ (-α₁) * ρ ^ α₁) := mul_le_mul_of_nonneg_left hηj hB_nn
    _ = B * γ ^ (-α₁) * R ^ (-α₁) * ρ ^ α₁ := by ring

private lemma holderOnWith_of_osc_decay {X : Type*} [PseudoMetricSpace X]
    {s : Set X} {u : X → ℝ} {α : ℝ≥0} {R_step C_osc M_u : ℝ}
    (hα : 0 < (α : ℝ)) (hR : 0 < R_step) (hC : 0 ≤ C_osc) (hM : 0 ≤ M_u)
    (hbd : ∀ x ∈ s, |u x| ≤ M_u)
    (hosc : ∀ x₀ ∈ s, ∀ ρ, 0 < ρ → ρ ≤ R_step →
      ∀ y ∈ ball x₀ ρ, |u y - u x₀| ≤ C_osc * ρ ^ (α : ℝ)) :
    HolderOnWith
      (max (C_osc * (3 / 2 : ℝ) ^ (α : ℝ)) (2 * M_u * (2 * R_step / 3) ^ (-(α : ℝ)))).toNNReal
      α u s := by
  let K_r : ℝ := max (C_osc * (3 / 2 : ℝ) ^ (α : ℝ)) (2 * M_u * (2 * R_step / 3) ^ (-(α : ℝ)))
  have hK_nn : 0 ≤ K_r :=
    (mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)).trans (le_max_left _ _)
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal K_r hK_nn, Real.dist_eq]
  rcases eq_or_ne (dist x y) 0 with h0 | hne
  · have hxy : dist x y = 0 := h0
    have hle : ∀ ε > 0, |u x - u y| ≤ ε := fun ε hε ↦ by
      let ρ := min R_step ((ε / (C_osc + 1)) ^ (1 / (α : ℝ)))
      have hρ_pos : 0 < ρ := lt_min hR (Real.rpow_pos_of_pos (div_pos hε (by linarith)) _)
      have hy_ball : y ∈ ball x ρ := by rw [mem_ball, dist_comm, hxy]; exact hρ_pos
      have h1 := hosc x hx ρ hρ_pos (min_le_left _ _) y hy_ball
      rw [abs_sub_comm] at h1
      have hρ_rpow : ρ ^ (α : ℝ) ≤ ε / (C_osc + 1) := by
        calc ρ ^ (α : ℝ) ≤ ((ε / (C_osc + 1)) ^ (1 / (α : ℝ))) ^ (α : ℝ) :=
              Real.rpow_le_rpow hρ_pos.le (min_le_right _ _) hα.le
          _ = ε / (C_osc + 1) := by
              rw [← Real.rpow_mul (div_pos hε (by linarith)).le, one_div_mul_cancel hα.ne',
                Real.rpow_one]
      have h2 : C_osc * (ε / (C_osc + 1)) ≤ ε := by
        have hpos : 0 < C_osc + 1 := by linarith
        rw [← mul_div_assoc, div_le_iff₀ hpos]; nlinarith
      exact (h1.trans (mul_le_mul_of_nonneg_left hρ_rpow hC)).trans h2
    have hzero : |u x - u y| = 0 := le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
      simpa using hle ε hε) (abs_nonneg _)
    rw [hzero]; positivity
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg hne.symm
    by_cases hsmall : (3 / 2 : ℝ) * dist x y ≤ R_step
    · have hρ_pos : 0 < (3 / 2 : ℝ) * dist x y := by positivity
      have hy_mem : y ∈ ball x ((3 / 2 : ℝ) * dist x y) := by
        rw [mem_ball, dist_comm]; linarith
      have h1 := hosc x hx ((3 / 2 : ℝ) * dist x y) hρ_pos hsmall y hy_mem
      rw [abs_sub_comm, Real.mul_rpow (by norm_num) hpos.le, ← mul_assoc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hpos.le _))
    · push Not at hsmall
      have hdist_ge : 2 * R_step / 3 ≤ dist x y := by linarith
      have h2M : |u x - u y| ≤ 2 * M_u := by
        have h1 := (abs_le.1 (hbd x hx))
        have h2 := (abs_le.1 (hbd y hy))
        rw [abs_le]; constructor <;> linarith
      have hpow_ge : (2 * R_step / 3) ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) :=
        Real.rpow_le_rpow (by positivity) hdist_ge hα.le
      have hscale : 1 ≤ (2 * R_step / 3) ^ (-(α : ℝ)) * dist x y ^ (α : ℝ) := by
        rw [Real.rpow_neg (by positivity), inv_mul_eq_div]
        exact (one_le_div (Real.rpow_pos_of_pos (by positivity) _)).2 hpow_ge
      calc |u x - u y| ≤ 2 * M_u * 1 := by linarith
        _ ≤ 2 * M_u * ((2 * R_step / 3) ^ (-(α : ℝ)) * dist x y ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left hscale (by positivity)
        _ = (2 * M_u * (2 * R_step / 3) ^ (-(α : ℝ))) * dist x y ^ (α : ℝ) := by ring
        _ ≤ K_r * dist x y ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hpos.le _)

end GeomDecay

/-! ### Section 2: Dyadic Cube Setup and Constant-RHS Power Decay in a Ball -/

section PowerDecayBall

variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Nonempty ι] in
private lemma volume_ball_le_ofReal_pow (c : EuclideanSpace ℝ ι) {R : ℝ} (hR : 0 ≤ R) :
    volume (ball c R) ≤ ENNReal.ofReal ((2 * R) ^ Fintype.card ι) := by
  let box : Set (ι → ℝ) := univ.pi fun i ↦ Ioo (c.ofLp i - R) (c.ofLp i + R)
  have hsub : ball c R ⊆ WithLp.ofLp ⁻¹' box := by
    intro y hy i _
    have hi : |y.ofLp i - c.ofLp i| < R := by
      have h1 : ‖(y - c).ofLp i‖ ≤ ‖y - c‖ := PiLp.norm_apply_le (y - c) i
      rw [mem_ball, dist_eq_norm] at hy
      have h2 : ‖(y - c).ofLp i‖ = |y.ofLp i - c.ofLp i| := by
        simp [Real.norm_eq_abs]
      linarith
    rw [abs_lt] at hi
    exact ⟨by linarith, by linarith⟩
  have hmeas : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hvol_box : volume (WithLp.ofLp ⁻¹' box : Set (EuclideanSpace ℝ ι)) =
      ENNReal.ofReal ((2 * R) ^ Fintype.card ι) := by
    rw [(PiLp.volume_preserving_ofLp ι).measure_preimage hmeas.nullMeasurableSet]
    simp only [box, Real.volume_pi_Ioo]
    have hlen (i : ι) : (c.ofLp i + R) - (c.ofLp i - R) = 2 * R := by ring
    simp only [hlen, Finset.prod_const, Finset.card_univ]
    exact (ENNReal.ofReal_pow (by positivity) _).symm
  exact (measure_mono hsub).trans hvol_box.le

private lemma ofReal_mul_eLpNorm_const_posPart_le (c : EuclideanSpace ℝ ι) {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) :
    ENNReal.ofReal R * eLpNorm (fun _ : EuclideanSpace ℝ ι ↦ M⁺) (Fintype.card ι)
      (volume.restrict (ball c R)) ≤ ENNReal.ofReal (2 * M * R ^ 2) := by
  have hn_pos : 0 < Fintype.card ι := Fintype.card_pos
  have hn_ne : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hn_top : (Fintype.card ι : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hposM : M⁺ = M := posPart_eq_self.2 hM
  simp_rw [hposM]
  rw [eLpNorm_const' M hn_ne hn_top]
  simp only [Measure.restrict_apply_univ, Real.eNorm_eq_ofReal hM, ENNReal.toReal_natCast]
  have hvol_rpow : (volume (ball c R)) ^ (1 / (Fintype.card ι : ℝ)) ≤ ENNReal.ofReal (2 * R) := by
    calc (volume (ball c R)) ^ (1 / (Fintype.card ι : ℝ))
        ≤ (ENNReal.ofReal ((2 * R) ^ Fintype.card ι)) ^ (1 / (Fintype.card ι : ℝ)) :=
          ENNReal.rpow_le_rpow (volume_ball_le_ofReal_pow c hR.le) (by positivity)
      _ = ENNReal.ofReal (((2 * R) ^ Fintype.card ι) ^ (1 / (Fintype.card ι : ℝ))) :=
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
      _ = ENNReal.ofReal (2 * R) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel (Nat.cast_ne_zero.2 hn_pos.ne'), Real.rpow_one]
  calc ENNReal.ofReal R * (ENNReal.ofReal M * (volume (ball c R)) ^ (1 / (Fintype.card ι : ℝ)))
      ≤ ENNReal.ofReal R * (ENNReal.ofReal M * ENNReal.ofReal (2 * R)) := by gcongr
    _ = ENNReal.ofReal (2 * M * R ^ 2) := by
        rw [← ENNReal.ofReal_mul hM, ← ENNReal.ofReal_mul hR.le]
        congr 1; ring

private lemma powerDecay_in_ball [DecidableEq ι] {κ : ℝ} (hκ : 0 < κ) :
    ∃ C ε ε₀ : ℝ, 0 < C ∧ 0 < ε ∧ 0 < ε₀ ∧
      let sN : ℝ := √(Fintype.card ι : ℝ)
      let γN : ℝ := (24 * sN)⁻¹
      ∀ ⦃lam Lam ρ M_f D t : ℝ⦄ ⦃x₀ : EuclideanSpace ℝ ι⦄
        ⦃a : EuclideanSpace ℝ ι → Matrix ι ι ℝ⦄ ⦃u : EuclideanSpace ℝ ι → ℝ⦄,
        0 < ρ → 0 ≤ M_f → 0 < D → 0 < t →
        UniformlyEllipticOn (ball x₀ ρ) a lam Lam → Lam ≤ κ * lam →
        ContDiffOn ℝ 2 u (ball x₀ ρ) →
        (∀ x ∈ ball x₀ ρ, 0 ≤ u x) →
        (∀ x ∈ ball x₀ ρ, ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ M_f) →
        2 * M_f * ρ ^ 2 ≤ ε₀ * lam * D →
        (∃ y ∈ ball x₀ (γN * ρ), u y ≤ D) →
        let k₀ : ℤ := ⌊Real.logb 2 (ρ / (12 * sN))⌋
        let m₀ : ι → ℤ := dyadicIndex k₀ x₀.ofLp
        let Q₀ : Set (EuclideanSpace ℝ ι) := WithLp.ofLp ⁻¹' dyadicCube k₀ m₀
        Q₀ ⊆ ball x₀ ρ ∧ 0 < volume Q₀ ∧ volume Q₀ ≠ ∞ ∧
        volume ({x | t * D ≤ u x} ∩ Q₀) ≤ ENNReal.ofReal (C * t ^ (-ε)) * volume Q₀ := by
  obtain ⟨C, ε, ε₀, hC, hε, hε₀, hPD⟩ :=
    exists_volume_setOf_le_inter_dyadicCube_le_rpow_mul (ι := ι) hκ
  refine ⟨C, ε, ε₀, hC, hε, hε₀, ?_⟩
  intro sN γN lam Lam ρ M_f D t x₀ a u hρ hMf hD ht ha hLam hu hnn hsup hsmall hy k₀ m₀ Q₀
  have hsN_ge1 : 1 ≤ sN := Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
  have hsN_pos : 0 < sN := zero_lt_one.trans_le hsN_ge1
  have harg_pos : 0 < ρ / (12 * sN) := by positivity
  have h2k_le : (2 : ℝ) ^ k₀ ≤ ρ / (12 * sN) := by
    have hfl : (k₀ : ℝ) ≤ Real.logb 2 (ρ / (12 * sN)) := Int.floor_le _
    rw [← Real.rpow_intCast]
    exact (Real.rpow_le_rpow_left_iff one_lt_two).2 hfl |>.trans_eq
      (Real.rpow_logb two_pos one_lt_two.ne' harg_pos)
  have h2k_gt : ρ / (24 * sN) < (2 : ℝ) ^ k₀ := by
    have hfl : Real.logb 2 (ρ / (12 * sN)) < (k₀ : ℝ) + 1 := Int.lt_floor_add_one _
    have hpow := (Real.rpow_lt_rpow_left_iff one_lt_two).2 hfl
    rw [Real.rpow_logb two_pos one_lt_two.ne' harg_pos, Real.rpow_add two_pos,
      Real.rpow_intCast, Real.rpow_one] at hpow
    have hhalf : ρ / (12 * sN) = 2 * (ρ / (24 * sN)) := by ring
    linarith
  have h2k_pos : (0 : ℝ) < 2 ^ k₀ := zpow_pos two_pos k₀
  let c₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ ((m₀ i : ℝ) + 2⁻¹) * 2 ^ k₀
  let R₀ : ℝ := 4 * 2 ^ k₀ * sN
  have hR₀_pos : 0 < R₀ := by positivity
  have hR₀_le : R₀ ≤ ρ / 3 := by
    have := mul_le_mul_of_nonneg_right h2k_le (show 0 ≤ 4 * sN by positivity)
    have hcancel : ρ / (12 * sN) * (4 * sN) = ρ / 3 := by field_simp; ring
    linarith
  have hdist_x₀c₀ : dist x₀ c₀ < 2 ^ k₀ * sN := by
    have hx_mem : x₀.ofLp ∈ dyadicCube k₀ m₀ := mem_dyadicCube_dyadicIndex k₀ x₀.ofLp
    have hc_mem : (fun i ↦ ((m₀ i : ℝ) + 2⁻¹) * 2 ^ k₀) ∈ dyadicCube k₀ m₀ :=
      centre_mem_dyadicCube k₀ m₀
    simpa [c₀, sN] using dist_toLp_lt_of_mem_dyadicCube hx_mem hc_mem
  have hcl_sub : closedBall c₀ R₀ ⊆ ball x₀ ρ := by
    intro z hz
    rw [mem_ball]
    have h1 : dist z c₀ ≤ R₀ := mem_closedBall.1 hz
    have h2 : dist c₀ x₀ < 2 ^ k₀ * sN := by rwa [dist_comm]
    have h3 : 2 ^ k₀ * sN ≤ ρ / 12 := by
      have := mul_le_mul_of_nonneg_right h2k_le hsN_pos.le
      have : ρ / (12 * sN) * sN = ρ / 12 := by field_simp
      linarith
    linarith [dist_triangle z c₀ x₀]
  have hQ₀_sub : Q₀ ⊆ ball x₀ ρ := by
    intro z hz
    have h1 : dist z c₀ < 2 ^ k₀ * sN := by
      simpa [c₀, sN] using dist_toLp_lt_of_mem_dyadicCube hz (centre_mem_dyadicCube k₀ m₀)
    have h2 : z ∈ closedBall c₀ R₀ := by
      rw [mem_closedBall]; simp only [R₀]; nlinarith
    exact hcl_sub h2
  have hvol_eq : volume Q₀ = volume (dyadicCube k₀ m₀) :=
    (PiLp.volume_preserving_ofLp ι).measure_preimage
      (measurableSet_dyadicCube k₀ m₀).nullMeasurableSet
  have hy_in_mid : ∃ y ∈ ball c₀ (2 * 2 ^ k₀ * √(Fintype.card ι : ℝ)), D⁻¹ * u y ≤ 1 := by
    obtain ⟨y, hy_ball, huy⟩ := hy
    refine ⟨y, ?_, ?_⟩
    · rw [mem_ball] at hy_ball ⊢
      have h1 : γN * ρ < 2 ^ k₀ * sN := by
        have : γN * ρ = ρ / (24 * sN) := by simp only [γN, div_eq_inv_mul]
        rw [this]
        nlinarith [h2k_gt, hsN_ge1]
      linarith [dist_triangle y x₀ c₀]
    · rw [inv_mul_le_iff₀ hD]; linarith
  have hball_sub : ball c₀ R₀ ⊆ ball x₀ ρ := ball_subset_closedBall.trans hcl_sub
  have hu_cont : ContinuousOn (fun x ↦ D⁻¹ * u x) (closedBall c₀ R₀) :=
    continuousOn_const.mul ((hu.continuousOn).mono hcl_sub)
  have hu_cd : ContDiffOn ℝ 2 (fun x ↦ D⁻¹ * u x) (ball c₀ R₀) :=
    contDiffOn_const.mul (hu.mono hball_sub)
  have hu_nn : ∀ x ∈ closedBall c₀ R₀, 0 ≤ D⁻¹ * u x := fun x hx ↦
    mul_nonneg (inv_nonneg.2 hD.le) (hnn x (hcl_sub hx))
  have hu_sup : ∀ x ∈ ball c₀ R₀, ∑ i, ∑ j, a x i j *
      fderiv ℝ (fderiv ℝ (fun y ↦ D⁻¹ * u y)) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ D⁻¹ * M_f := by
    intro x hx
    rw [sum_mul_fderiv_fderiv_const_mul]
    exact mul_le_mul_of_nonneg_left (hsup x (hball_sub hx)) (inv_nonneg.2 hD.le)
  have heLp : ENNReal.ofReal R₀ * eLpNorm (fun _ : EuclideanSpace ℝ ι ↦ (D⁻¹ * M_f)⁺)
      (Fintype.card ι) (volume.restrict (ball c₀ R₀)) ≤ ENNReal.ofReal (ε₀ * lam) := by
    refine (ofReal_mul_eLpNorm_const_posPart_le c₀ hR₀_pos
      (mul_nonneg (inv_nonneg.2 hD.le) hMf)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hR2 : R₀ ^ 2 ≤ ρ ^ 2 := by nlinarith
    have h1 : 2 * (D⁻¹ * M_f) * R₀ ^ 2 ≤ 2 * (D⁻¹ * M_f) * ρ ^ 2 :=
      mul_le_mul_of_nonneg_left hR2 (by positivity)
    have h2 : 2 * (D⁻¹ * M_f) * ρ ^ 2 ≤ ε₀ * lam := by
      have : 2 * (D⁻¹ * M_f) * ρ ^ 2 = (2 * M_f * ρ ^ 2) / D := by field_simp
      rw [this, div_le_iff₀ hD]
      exact hsmall
    exact h1.trans h2
  have hdec := hPD (c := c₀) (R := R₀) (k := k₀) (m := m₀) rfl le_rfl
    (ha.mono_set hball_sub) hLam hu_cont hu_cd hu_nn hu_sup heLp hy_in_mid ht
  have hset_eq : {x | t * D ≤ u x} = {x | t ≤ D⁻¹ * u x} := by
    ext x; simp only [mem_ofPred_eq, le_inv_mul_iff₀ hD, mul_comm D t]
  rw [hset_eq]
  exact ⟨hQ₀_sub, hvol_eq ▸ volume_dyadicCube_pos k₀ m₀,
    hvol_eq ▸ volume_dyadicCube_ne_top k₀ m₀, hdec⟩

end PowerDecayBall

/-! ### Section 3: Krylov–Safonov Interior `C^{0,α₀}` Hölder Estimate -/

section KrylovSafonov

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma sum_fderiv_fderiv_sub_const {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : X → ℝ} {x : X} (c : ℝ) (v w : X) :
    fderiv ℝ (fderiv ℝ (fun y ↦ u y - c)) x v w = fderiv ℝ (fderiv ℝ u) x v w := by
  have h1 : fderiv ℝ (fun y ↦ u y - c) = fderiv ℝ u := by
    ext y z
    rw [fderiv_sub_const]
  rw [h1]

private lemma sum_fderiv_fderiv_const_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : X → ℝ} {x : X} (c : ℝ) (v w : X) :
    fderiv ℝ (fderiv ℝ (fun y ↦ c - u y)) x v w = -(fderiv ℝ (fderiv ℝ u) x v w) := by
  have h1 : fderiv ℝ (fun y ↦ c - u y) = -(fderiv ℝ u) := by
    ext y z
    rw [fderiv_const_sub, Pi.neg_apply, FunLike.coe_neg, Pi.neg_apply]
  rw [h1, fderiv_neg]
  rfl

/-- **Krylov–Safonov interior `C^{0,α₀}` Hölder estimate** for `C²` functions satisfying
`|∑_{i,j} a^{ij} ∂_i∂_j u| ≤ M_f` on `ball c (r + R_gap)` with uniformly elliptic coefficients
`lam ≤ a ≤ Lam`. The exponent `α₀ ∈ (0, 1)` and Hölder constant `K₀` depend only on
`(ι, lam, Lam, R_gap, M_u, M_f)`. -/
theorem exists_krylovSafonov_holderOnWith
    {lam Lam R_gap M_u M_f : ℝ}
    (hlam : 0 < lam) (hle : lam ≤ Lam) (hR : 0 < R_gap) (hMu : 0 ≤ M_u) (hMf : 0 ≤ M_f) :
    ∃ (α₀ : ℝ≥0) (K₀ : ℝ≥0), 0 < α₀ ∧ α₀ < 1 ∧
      ∀ {c : EuclideanSpace ℝ ι} {r : ℝ}
        {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {u : EuclideanSpace ℝ ι → ℝ},
        0 < r →
        UniformlyEllipticOn (ball c (r + R_gap)) a lam Lam →
        ContDiffOn ℝ 2 u (ball c (r + R_gap)) →
        (∀ x ∈ ball c (r + R_gap), |u x| ≤ M_u) →
        (∀ x ∈ ball c (r + R_gap), |∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ M_f) →
        HolderOnWith K₀ α₀ u (closedBall c r) := by
  let κ : ℝ := Lam / lam
  have hκ : 0 < κ := div_pos (hlam.trans_le hle) hlam
  have hLam_le : Lam ≤ κ * lam := by simp only [κ]; rw [div_mul_cancel₀ _ hlam.ne']
  obtain ⟨C, ε, ε₀, hC, hε, hε₀, hPD⟩ := powerDecay_in_ball (ι := ι) hκ
  let sN : ℝ := √(Fintype.card ι : ℝ)
  have hsN_ge1 : 1 ≤ sN := Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
  let γN : ℝ := (24 * sN)⁻¹
  have hγ0 : 0 < γN := by positivity
  have hγ1 : γN < 1 := by simp only [γN]; rw [inv_lt_one_iff₀]; right; linarith
  let t₀ : ℝ := (3 * C) ^ (1 / ε)
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos (by positivity) _
  have hCt₀ : C * t₀ ^ (-ε) = (3 : ℝ)⁻¹ := by
    have hexp : (1 / ε) * (-ε) = -1 := by field_simp [hε.ne']
    simp only [t₀]
    rw [← Real.rpow_mul (by positivity), hexp, Real.rpow_neg_one]
    field_simp [hC.ne']
  let θ : ℝ := 1 - (2 * t₀)⁻¹
  have hθ1 : θ < 1 := by simp only [θ]; linarith [inv_pos.2 (mul_pos two_pos ht₀_pos)]
  let θ' : ℝ := max 0 θ
  have hθ'1 : θ' < 1 := max_lt zero_lt_one hθ1
  let A_f : ℝ := 2 * M_f * R_gap / (ε₀ * lam)
  let μ : ℝ := max θ' (γN ^ (1 : ℝ))
  let η : ℝ := (1 + μ) / 2
  let α₀_r : ℝ := Real.log η / Real.log γN
  have hγ1_lt : γN ^ (1 : ℝ) < 1 := by simpa using hγ1
  have hμ_lt1 : μ < 1 := max_lt hθ'1 hγ1_lt
  have hμ_pos : 0 < μ := (by simpa using hγ0 : (0 : ℝ) < γN ^ (1 : ℝ)).trans_le (le_max_right _ _)
  have hη_gt_μ : μ < η := by simp only [η]; linarith
  have hη_lt1 : η < 1 := by simp only [η]; linarith
  have hη_pos : 0 < η := hμ_pos.trans hη_gt_μ
  have hlogγ_neg : Real.log γN < 0 := Real.log_neg hγ0 hγ1
  have hlogη_neg : Real.log η < 0 := Real.log_neg hη_pos hη_lt1
  have hα₀_pos : 0 < α₀_r := div_pos_of_neg_of_neg hlogη_neg hlogγ_neg
  have hα₀_lt1 : α₀_r < 1 := by
    have hlog_lt : Real.log γN < Real.log η := by
      have hγ_le_μ : γN ≤ μ := by
        calc γN = γN ^ (1 : ℝ) := (Real.rpow_one γN).symm
          _ ≤ μ := le_max_right θ' (γN ^ (1 : ℝ))
      exact Real.log_lt_log hγ0 (hγ_le_μ.trans_lt hη_gt_μ)
    exact (div_lt_one_of_neg hlogγ_neg).2 hlog_lt
  let B₀ : ℝ := max (2 * M_u) (A_f * R_gap ^ (1 : ℝ) / (η - μ))
  have hB₀_nn : 0 ≤ B₀ := (by positivity : (0 : ℝ) ≤ 2 * M_u).trans (le_max_left _ _)
  let C_osc : ℝ := B₀ * γN ^ (-α₀_r) * R_gap ^ (-α₀_r)
  have hC_osc_nn : 0 ≤ C_osc := by positivity
  let α₀ : ℝ≥0 := α₀_r.toNNReal
  have hα₀_coe : (α₀ : ℝ) = α₀_r := Real.coe_toNNReal α₀_r hα₀_pos.le
  let K₀ : ℝ≥0 :=
    (max (C_osc * (3 / 2 : ℝ) ^ (α₀ : ℝ)) (2 * M_u * (2 * R_gap / 3) ^ (-(α₀ : ℝ)))).toNNReal
  refine ⟨α₀, K₀, by exact_mod_cast (hα₀_coe.symm ▸ hα₀_pos),
    by exact_mod_cast (hα₀_coe.symm ▸ hα₀_lt1), ?_⟩
  intro c r a u hr ha hu hu_bd hLu_bd
  have hosc_at (x₀ : EuclideanSpace ℝ ι) (hx₀ : x₀ ∈ closedBall c r) :
      ∀ ρ, 0 < ρ → ρ ≤ R_gap → ∀ y ∈ ball x₀ ρ, |u y - u x₀| ≤ C_osc * ρ ^ (α₀ : ℝ) := by
    have hsub_R (ρ : ℝ) (hρ : ρ ≤ R_gap) : ball x₀ ρ ⊆ ball c (r + R_gap) := by
      intro z hz
      rw [mem_ball] at hz ⊢
      have hx₀' : dist x₀ c ≤ r := mem_closedBall.1 hx₀
      linarith [dist_triangle z x₀ c]
    let M_of (ρ : ℝ) : ℝ := sSup (u '' ball x₀ ρ)
    let m_of (ρ : ℝ) : ℝ := sInf (u '' ball x₀ ρ)
    let W (ρ : ℝ) : ℝ := M_of ρ - m_of ρ
    have hbddA (ρ : ℝ) (hρ : ρ ≤ R_gap) : BddAbove (u '' ball x₀ ρ) :=
      ⟨M_u, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.1 (hu_bd z (hsub_R ρ hρ hz))).2⟩
    have hbddB (ρ : ℝ) (hρ : ρ ≤ R_gap) : BddBelow (u '' ball x₀ ρ) :=
      ⟨-M_u, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.1 (hu_bd z (hsub_R ρ hρ hz))).1⟩
    have hne (ρ : ℝ) (hρ0 : 0 < ρ) : (u '' ball x₀ ρ).Nonempty := ⟨u x₀, x₀, mem_ball_self hρ0, rfl⟩
    have hW_nn (ρ : ℝ) (hρ0 : 0 < ρ) (hρR : ρ ≤ R_gap) : 0 ≤ W ρ := by
      have h1 : m_of ρ ≤ u x₀ := csInf_le (hbddB ρ hρR) ⟨x₀, mem_ball_self hρ0, rfl⟩
      have h2 : u x₀ ≤ M_of ρ := le_csSup (hbddA ρ hρR) ⟨x₀, mem_ball_self hρ0, rfl⟩
      simp only [W]; linarith
    have hW_mono (ρ₁ ρ₂ : ℝ) (h1 : 0 < ρ₁) (h12 : ρ₁ ≤ ρ₂) (h2 : ρ₂ ≤ R_gap) : W ρ₁ ≤ W ρ₂ := by
      have hsub : u '' ball x₀ ρ₁ ⊆ u '' ball x₀ ρ₂ := image_mono (ball_subset_ball h12)
      have hM : M_of ρ₁ ≤ M_of ρ₂ := csSup_le_csSup (hbddA ρ₂ h2) (hne ρ₁ h1) hsub
      have hm : m_of ρ₂ ≤ m_of ρ₁ := csInf_le_csInf (hbddB ρ₂ h2) (hne ρ₁ h1) hsub
      simp only [W]; linarith
    have hW_R : W R_gap ≤ 2 * M_u := by
      have hM : M_of R_gap ≤ M_u := csSup_le (hne R_gap hR) <| by
        rintro _ ⟨z, hz, rfl⟩; exact (abs_le.1 (hu_bd z (hsub_R R_gap le_rfl hz))).2
      have hm : -M_u ≤ m_of R_gap := le_csInf (hne R_gap hR) <| by
        rintro _ ⟨z, hz, rfl⟩; exact (abs_le.1 (hu_bd z (hsub_R R_gap le_rfl hz))).1
      simp only [W]; linarith
    have hstep (ρ : ℝ) (hρ0 : 0 < ρ) (hρR : ρ ≤ R_gap) :
        W (γN * ρ) ≤ θ' * W ρ + A_f * ρ ^ (1 : ℝ) := by
      let mid : ℝ := (M_of ρ + m_of ρ) / 2
      let k₀ : ℤ := ⌊Real.logb 2 (ρ / (12 * sN))⌋
      let m₀ : ι → ℤ := dyadicIndex k₀ x₀.ofLp
      let Q₀ : Set (EuclideanSpace ℝ ι) := WithLp.ofLp ⁻¹' dyadicCube k₀ m₀
      have hvol_eq : volume Q₀ = volume (dyadicCube k₀ m₀) :=
        (PiLp.volume_preserving_ofLp ι).measure_preimage
          (measurableSet_dyadicCube k₀ m₀).nullMeasurableSet
      have hvol_pos : 0 < volume Q₀ := hvol_eq ▸ volume_dyadicCube_pos k₀ m₀
      have hvol_top : volume Q₀ ≠ ∞ := hvol_eq ▸ volume_dyadicCube_ne_top k₀ m₀
      have hcover : Q₀ ⊆ ({x | mid ≤ u x} ∩ Q₀) ∪ ({x | u x ≤ mid} ∩ Q₀) := fun x hx ↦ by
        rcases le_total mid (u x) with h | h
        · exact Or.inl ⟨h, hx⟩
        · exact Or.inr ⟨h, hx⟩
      have hadd_vol : volume Q₀ ≤
          volume ({x | mid ≤ u x} ∩ Q₀) + volume ({x | u x ≤ mid} ∩ Q₀) :=
        (measure_mono hcover).trans (measure_union_le _ _)
      have hhalf_or : ENNReal.ofReal (2⁻¹ : ℝ) * volume Q₀ ≤ volume ({x | mid ≤ u x} ∩ Q₀) ∨
          ENNReal.ofReal (2⁻¹ : ℝ) * volume Q₀ ≤ volume ({x | u x ≤ mid} ∩ Q₀) := by
        by_contra h
        push Not at h
        have hlt : volume ({x | mid ≤ u x} ∩ Q₀) + volume ({x | u x ≤ mid} ∩ Q₀) <
            ENNReal.ofReal (2⁻¹ : ℝ) * volume Q₀ + ENNReal.ofReal (2⁻¹ : ℝ) * volume Q₀ :=
          ENNReal.add_lt_add h.1 h.2
        have hsum : ENNReal.ofReal (2⁻¹ : ℝ) * volume Q₀ +
            ENNReal.ofReal (2⁻¹ : ℝ) * volume Q₀ = volume Q₀ := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          norm_num
        rw [hsum] at hlt
        exact (hadd_vol.trans_lt hlt).false
      have hρ_sq : 2 * M_f * ρ ^ 2 / (ε₀ * lam) ≤ A_f * ρ := by
        have h1 : 2 * M_f * ρ ^ 2 / (ε₀ * lam) = (2 * M_f * ρ / (ε₀ * lam)) * ρ := by ring
        have h2 : 2 * M_f * ρ / (ε₀ * lam) ≤ A_f := by
          simp only [A_f]; gcongr
        rw [h1]; exact mul_le_mul_of_nonneg_right h2 hρ0.le
      have hcontra_half (v : EuclideanSpace ℝ ι → ℝ) (hcd_v : ContDiffOn ℝ 2 v (ball x₀ ρ))
          (hnn_v : ∀ x ∈ ball x₀ ρ, 0 ≤ v x)
          (hsup_v : ∀ x ∈ ball x₀ ρ, ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ v) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ M_f)
          (hbig : ENNReal.ofReal (2⁻¹ : ℝ) * volume Q₀ ≤ volume ({x | W ρ / 2 ≤ v x} ∩ Q₀)) :
          ∀ y ∈ ball x₀ (γN * ρ), W ρ / (2 * t₀) - 2 * M_f * ρ ^ 2 / (ε₀ * lam) ≤ v y := by
        intro y hy
        have hfor_eta (δ : ℝ) (hδ : 0 < δ) :
            W ρ / 2 ≤ t₀ * (v y + 2 * M_f * ρ ^ 2 / (ε₀ * lam) + δ) := by
          let D : ℝ := v y + 2 * M_f * ρ ^ 2 / (ε₀ * lam) + δ
          have hy_big : y ∈ ball x₀ ρ := ball_subset_ball (by nlinarith) hy
          have hvy_nn : 0 ≤ v y := hnn_v y hy_big
          have hD_pos : 0 < D := by positivity
          have hD_small : 2 * M_f * ρ ^ 2 ≤ ε₀ * lam * D := by
            have hle_D : 2 * M_f * ρ ^ 2 / (ε₀ * lam) ≤ D := by simp only [D]; linarith
            exact (div_le_iff₀ (mul_pos hε₀ hlam)).1 hle_D |> fun h ↦ by linarith
          have hvy_le_D : v y ≤ D := by
            simp only [D]
            linarith [show 0 ≤ 2 * M_f * ρ ^ 2 / (ε₀ * lam) by positivity]
          have hdec := (hPD hρ0 hMf hD_pos ht₀_pos (ha.mono_set (hsub_R ρ hρR)) hLam_le
            hcd_v hnn_v hsup_v hD_small ⟨y, hy, hvy_le_D⟩).2.2.2
          rw [hCt₀] at hdec
          by_contra hlt
          push Not at hlt
          have hsub_set : {x | W ρ / 2 ≤ v x} ∩ Q₀ ⊆ {x | t₀ * D ≤ v x} ∩ Q₀ :=
            inter_subset_inter_left _ fun x hx ↦ hlt.le.trans hx
          have hvol_le : ENNReal.ofReal (2⁻¹ : ℝ) * volume Q₀ ≤
              ENNReal.ofReal (3⁻¹ : ℝ) * volume Q₀ :=
            hbig.trans ((measure_mono hsub_set).trans hdec)
          have hlt_vol : ENNReal.ofReal (3⁻¹ : ℝ) * volume Q₀ <
              ENNReal.ofReal (2⁻¹ : ℝ) * volume Q₀ := by
            rw [mul_comm _ (volume Q₀), mul_comm _ (volume Q₀)]
            exact ENNReal.mul_lt_mul_right hvol_pos.ne' hvol_top
              ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by norm_num))
          exact (hvol_le.trans_lt hlt_vol).false
        have hlim : W ρ / 2 ≤ t₀ * (v y + 2 * M_f * ρ ^ 2 / (ε₀ * lam)) := by
          by_contra hlt
          push Not at hlt
          let δ : ℝ := (W ρ / 2 - t₀ * (v y + 2 * M_f * ρ ^ 2 / (ε₀ * lam))) / (2 * t₀)
          have hδ : 0 < δ := div_pos (by linarith) (by positivity)
          have h1 := hfor_eta δ hδ
          have h2 : t₀ * δ = (W ρ / 2 - t₀ * (v y + 2 * M_f * ρ ^ 2 / (ε₀ * lam))) / 2 := by
            simp only [δ]; field_simp [ht₀_pos.ne']
          linarith
        have hdiv : W ρ / (2 * t₀) ≤ v y + 2 * M_f * ρ ^ 2 / (ε₀ * lam) := by
          rw [div_le_iff₀ (mul_pos two_pos ht₀_pos)]
          linarith
        linarith
      rcases hhalf_or with hge | hle
      · have hv_cd : ContDiffOn ℝ 2 (fun x ↦ u x - m_of ρ) (ball x₀ ρ) :=
          (hu.mono (hsub_R ρ hρR)).sub contDiffOn_const
        have hv_nn : ∀ x ∈ ball x₀ ρ, 0 ≤ u x - m_of ρ := fun x hx ↦
          sub_nonneg.2 (csInf_le (hbddB ρ hρR) ⟨x, hx, rfl⟩)
        have hv_sup : ∀ x ∈ ball x₀ ρ, ∑ i, ∑ j, a x i j *
            fderiv ℝ (fderiv ℝ (fun y ↦ u y - m_of ρ)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ M_f := fun x hx ↦ by
          simp_rw [sum_fderiv_fderiv_sub_const]
          exact (abs_le.1 (hLu_bd x (hsub_R ρ hρR hx))).2
        have hbig' : ENNReal.ofReal (2⁻¹ : ℝ) * volume Q₀ ≤
            volume ({x | W ρ / 2 ≤ u x - m_of ρ} ∩ Q₀) := by
          convert hge using 3; ext x
          simp only [mem_ofPred_eq, mid, W]; constructor <;> intro h <;> linarith
        have hlow := hcontra_half (fun x ↦ u x - m_of ρ) hv_cd hv_nn hv_sup hbig'
        have hm'_ge : m_of ρ + W ρ / (2 * t₀) - 2 * M_f * ρ ^ 2 / (ε₀ * lam) ≤ m_of (γN * ρ) :=
          le_csInf (hne (γN * ρ) (mul_pos hγ0 hρ0)) <| by
            rintro _ ⟨y, hy, rfl⟩; linarith [hlow y hy]
        have hM'_le : M_of (γN * ρ) ≤ M_of ρ :=
          csSup_le_csSup (hbddA ρ hρR) (hne (γN * ρ) (mul_pos hγ0 hρ0))
            (image_mono (ball_subset_ball (by nlinarith)))
        have hθ_le : θ * W ρ ≤ θ' * W ρ :=
          mul_le_mul_of_nonneg_right (le_max_right 0 θ) (hW_nn ρ hρ0 hρR)
        have h1 : W (γN * ρ) ≤ θ * W ρ + A_f * ρ := by
          simp only [W, θ] at hm'_ge hM'_le ⊢
          have : W ρ / (2 * t₀) = (2 * t₀)⁻¹ * (M_of ρ - m_of ρ) := by simp only [W, div_eq_inv_mul]
          linarith
        simpa [Real.rpow_one] using h1.trans (by linarith)
      · have hv_cd : ContDiffOn ℝ 2 (fun x ↦ M_of ρ - u x) (ball x₀ ρ) :=
          contDiffOn_const.sub (hu.mono (hsub_R ρ hρR))
        have hv_nn : ∀ x ∈ ball x₀ ρ, 0 ≤ M_of ρ - u x := fun x hx ↦
          sub_nonneg.2 (le_csSup (hbddA ρ hρR) ⟨x, hx, rfl⟩)
        have hv_sup : ∀ x ∈ ball x₀ ρ, ∑ i, ∑ j, a x i j *
            fderiv ℝ (fderiv ℝ (fun y ↦ M_of ρ - u y)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ M_f := fun x hx ↦ by
          simp_rw [sum_fderiv_fderiv_const_sub, mul_neg, Finset.sum_neg_distrib]
          linarith [(abs_le.1 (hLu_bd x (hsub_R ρ hρR hx))).1]
        have hbig' : ENNReal.ofReal (2⁻¹ : ℝ) * volume Q₀ ≤
            volume ({x | W ρ / 2 ≤ M_of ρ - u x} ∩ Q₀) := by
          convert hle using 3; ext x
          simp only [mem_ofPred_eq, mid, W]; constructor <;> intro h <;> linarith
        have hlow := hcontra_half (fun x ↦ M_of ρ - u x) hv_cd hv_nn hv_sup hbig'
        have hM'_le : M_of (γN * ρ) ≤ M_of ρ - W ρ / (2 * t₀) + 2 * M_f * ρ ^ 2 / (ε₀ * lam) :=
          csSup_le (hne (γN * ρ) (mul_pos hγ0 hρ0)) <| by
            rintro _ ⟨y, hy, rfl⟩; linarith [hlow y hy]
        have hm'_ge : m_of ρ ≤ m_of (γN * ρ) :=
          csInf_le_csInf (hbddB ρ hρR) (hne (γN * ρ) (mul_pos hγ0 hρ0))
            (image_mono (ball_subset_ball (by nlinarith)))
        have hθ_le : θ * W ρ ≤ θ' * W ρ :=
          mul_le_mul_of_nonneg_right (le_max_right 0 θ) (hW_nn ρ hρ0 hρR)
        have h1 : W (γN * ρ) ≤ θ * W ρ + A_f * ρ := by
          simp only [W, θ] at hm'_ge hM'_le ⊢
          have : W ρ / (2 * t₀) = (2 * t₀)⁻¹ * (M_of ρ - m_of ρ) := by simp only [W, div_eq_inv_mul]
          linarith
        simpa [Real.rpow_one] using h1.trans (by linarith)
    obtain ⟨-, -, hdec⟩ :=
      geom_decay_of_step hR hγ0 hγ1 hθ'1 one_pos hW_nn hW_mono hstep
    intro ρ hρ0 hρR y hy
    have hB_le : max (W R_gap) (A_f * R_gap ^ (1 : ℝ) / (η - μ)) ≤ B₀ :=
      max_le_max hW_R le_rfl
    have hW_bd : W ρ ≤ C_osc * ρ ^ (α₀ : ℝ) := by
      have h1 := hdec ρ hρ0 hρR
      rw [hα₀_coe]
      exact h1.trans (by
        simp only [C_osc]
        gcongr)
    have h1 : m_of ρ ≤ u y := csInf_le (hbddB ρ hρR) ⟨y, hy, rfl⟩
    have h2 : u y ≤ M_of ρ := le_csSup (hbddA ρ hρR) ⟨y, hy, rfl⟩
    have h3 : m_of ρ ≤ u x₀ := csInf_le (hbddB ρ hρR) ⟨x₀, mem_ball_self hρ0, rfl⟩
    have h4 : u x₀ ≤ M_of ρ := le_csSup (hbddA ρ hρR) ⟨x₀, mem_ball_self hρ0, rfl⟩
    have habs : |u y - u x₀| ≤ W ρ := by
      simp only [W]; rw [abs_le]; constructor <;> linarith
    exact habs.trans hW_bd
  have hbd_cl : ∀ x ∈ closedBall c r, |u x| ≤ M_u := fun x hx ↦
    hu_bd x (closedBall_subset_ball (by linarith) hx)
  exact holderOnWith_of_osc_decay (hα₀_coe.symm ▸ hα₀_pos) hR hC_osc_nn hMu hbd_cl hosc_at

end KrylovSafonov

/-! ### Section 4: Union-Bound Evans–Krylov Interior `C^{0,α₁}` Hölder Estimate -/

section EvansKrylov

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private lemma evansKrylov_osc_step
    {S : Type*} [Fintype S] [Nonempty S]
    {lam c_star C_star C_sub C_g M_w R_gap ρ ε₀ t₀ : ℝ} {α₀ : ℝ≥0}
    (hlam : 0 < lam) (hc : 0 < c_star) (hCstar : 0 < C_star)
    (hCsub : 0 ≤ C_sub) (hCg : 0 ≤ C_g) (hρ0 : 0 < ρ) (hρR : ρ ≤ R_gap)
    (hε₀ : 0 < ε₀) (ht₀ : 0 < t₀) (hα₀0 : (0 : ℝ) < α₀) (hα₀1 : (α₀ : ℝ) ≤ 1)
    {x₀ : EuclideanSpace ℝ ι}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {w β : S → EuclideanSpace ℝ ι → ℝ}
    (hw : ∀ s, ContDiffOn ℝ 2 (w s) (ball x₀ ρ))
    (hw_bd : ∀ s, ∀ x ∈ ball x₀ ρ, |w s x| ≤ M_w)
    (hsub_w : ∀ s, ∀ x ∈ ball x₀ ρ, -C_sub ≤ ∑ i, ∑ j, a x i j *
      fderiv ℝ (fderiv ℝ (w s)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (hβ_bd : ∀ s, ∀ x ∈ ball x₀ ρ, c_star ≤ β s x ∧ β s x ≤ C_star)
    (hconc : ∀ x ∈ ball x₀ ρ, ∀ y ∈ ball x₀ ρ,
      -C_g * dist x y ^ (α₀ : ℝ) ≤ ∑ s : S, β s x * (w s y - w s x))
    (hPD_at :
      let γN : ℝ := (24 * √(Fintype.card ι : ℝ))⁻¹
      let k₀ : ℤ := ⌊Real.logb 2 (ρ / (12 * √(Fintype.card ι : ℝ)))⌋
      let m₀ : ι → ℤ := dyadicIndex k₀ x₀.ofLp
      let Q₀ : Set (EuclideanSpace ℝ ι) := WithLp.ofLp ⁻¹' dyadicCube k₀ m₀
      ∀ ⦃D : ℝ⦄ ⦃u : EuclideanSpace ℝ ι → ℝ⦄,
        0 < D → ContDiffOn ℝ 2 u (ball x₀ ρ) →
        (∀ x ∈ ball x₀ ρ, 0 ≤ u x) →
        (∀ x ∈ ball x₀ ρ, ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ C_sub) →
        2 * C_sub * ρ ^ 2 ≤ ε₀ * lam * D →
        (∃ y ∈ ball x₀ (γN * ρ), u y ≤ D) →
        Q₀ ⊆ ball x₀ ρ ∧ 0 < volume Q₀ ∧ volume Q₀ ≠ ∞ ∧
        volume ({x | t₀ * D ≤ u x} ∩ Q₀) ≤
          ENNReal.ofReal ((2 * (Fintype.card S : ℝ))⁻¹) * volume Q₀) :
    let γN : ℝ := (24 * √(Fintype.card ι : ℝ))⁻¹
    let N₀ : ℝ := Fintype.card S
    let K_rat : ℝ := N₀ * C_star * t₀ / c_star
    let C_err1 : ℝ := (N₀ * C_star * t₀ / c_star) *
      (N₀ * 2 * C_sub * R_gap ^ (2 - (α₀ : ℝ)) / (ε₀ * lam)) +
      N₀ * C_g * (2 : ℝ) ^ (α₀ : ℝ) / c_star
    ∑ s : S, (sSup (w s '' ball x₀ (γN * ρ)) - sInf (w s '' ball x₀ (γN * ρ))) ≤
      (K_rat / (1 + K_rat)) *
        (∑ s : S, (sSup (w s '' ball x₀ ρ) - sInf (w s '' ball x₀ ρ))) +
      (C_err1 / (1 + K_rat)) * ρ ^ (α₀ : ℝ) := by
  intro γN N₀ K_rat C_err1
  have hN₀_pos : 0 < N₀ := Nat.cast_pos.2 Fintype.card_pos
  have hsN_ge1 : 1 ≤ √(Fintype.card ι : ℝ) :=
    Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
  have hγ0 : 0 < γN := by positivity
  have hγ1 : γN < 1 := by simp only [γN]; rw [inv_lt_one_iff₀]; right; linarith
  have hρ'_pos : 0 < γN * ρ := mul_pos hγ0 hρ0
  have hρ'_le : γN * ρ ≤ ρ := by nlinarith
  have hKrat_pos : 0 < K_rat := by positivity
  let M_of (s : S) (r' : ℝ) : ℝ := sSup (w s '' ball x₀ r')
  let m_of (s : S) (r' : ℝ) : ℝ := sInf (w s '' ball x₀ r')
  let W (r' : ℝ) : ℝ := ∑ s : S, (M_of s r' - m_of s r')
  have hbddA (s : S) : BddAbove (w s '' ball x₀ ρ) :=
    ⟨M_w, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.1 (hw_bd s z hz)).2⟩
  have hbddB (s : S) : BddBelow (w s '' ball x₀ ρ) :=
    ⟨-M_w, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.1 (hw_bd s z hz)).1⟩
  have hne (s : S) (r' : ℝ) (hr' : 0 < r') : (w s '' ball x₀ r').Nonempty :=
    ⟨w s x₀, x₀, mem_ball_self hr', rfl⟩
  let k₀ : ℤ := ⌊Real.logb 2 (ρ / (12 * √(Fintype.card ι : ℝ)))⌋
  let m₀ : ι → ℤ := dyadicIndex k₀ x₀.ofLp
  let Q₀ : Set (EuclideanSpace ℝ ι) := WithLp.ofLp ⁻¹' dyadicCube k₀ m₀
  have hfor_eta (δ : ℝ) (hδ : 0 < δ) :
      ∃ x_star ∈ ball x₀ ρ, ∀ s : S,
        M_of s ρ - w s x_star <
          t₀ * ((M_of s ρ - M_of s (γN * ρ)) + 2 * C_sub * ρ ^ 2 / (ε₀ * lam) + δ) := by
    let D (s : S) : ℝ := (M_of s ρ - M_of s (γN * ρ)) + 2 * C_sub * ρ ^ 2 / (ε₀ * lam) + δ
    have hM_diff_nn (s : S) : 0 ≤ M_of s ρ - M_of s (γN * ρ) := sub_nonneg.2 <|
      csSup_le_csSup (hbddA s) (hne s (γN * ρ) hρ'_pos) (image_mono (ball_subset_ball hρ'_le))
    have hvol_s (s : S) : Q₀ ⊆ ball x₀ ρ ∧ 0 < volume Q₀ ∧ volume Q₀ ≠ ∞ ∧
        volume ({x | t₀ * D s ≤ M_of s ρ - w s x} ∩ Q₀) ≤
          ENNReal.ofReal ((2 * N₀)⁻¹) * volume Q₀ := by
      have hD_pos : 0 < D s := by have := hM_diff_nn s; positivity
      have hD_small : 2 * C_sub * ρ ^ 2 ≤ ε₀ * lam * D s := by
        have hle_D : 2 * C_sub * ρ ^ 2 / (ε₀ * lam) ≤ D s := by
          simp only [D]; linarith [hM_diff_nn s]
        exact (div_le_iff₀ (mul_pos hε₀ hlam)).1 hle_D |> fun h ↦ by linarith
      have hy_ex : ∃ y ∈ ball x₀ (γN * ρ), M_of s ρ - w s y ≤ D s := by
        have hlt : M_of s (γN * ρ) - δ < sSup (w s '' ball x₀ (γN * ρ)) := by
          simp only [M_of]; linarith
        obtain ⟨_, ⟨y, hy, rfl⟩, hwy⟩ := exists_lt_of_lt_csSup (hne s (γN * ρ) hρ'_pos) hlt
        refine ⟨y, hy, ?_⟩
        have hcs : 0 ≤ 2 * C_sub * ρ ^ 2 / (ε₀ * lam) := by positivity
        simp only [D]; linarith
      have hu_cd : ContDiffOn ℝ 2 (fun x ↦ M_of s ρ - w s x) (ball x₀ ρ) :=
        contDiffOn_const.sub (hw s)
      have hu_nn : ∀ x ∈ ball x₀ ρ, 0 ≤ M_of s ρ - w s x := fun x hx ↦
        sub_nonneg.2 (le_csSup (hbddA s) ⟨x, hx, rfl⟩)
      have hu_sup : ∀ x ∈ ball x₀ ρ, ∑ i, ∑ j, a x i j *
          fderiv ℝ (fderiv ℝ (fun y ↦ M_of s ρ - w s y)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ C_sub := fun x hx ↦ by
        simp_rw [sum_fderiv_fderiv_const_sub, mul_neg, Finset.sum_neg_distrib]
        linarith [hsub_w s x hx]
      exact hPD_at hD_pos hu_cd hu_nn hu_sup hD_small hy_ex
    let s_any : S := Classical.arbitrary S
    have hQ₀_sub : Q₀ ⊆ ball x₀ ρ := (hvol_s s_any).1
    have hvol_pos : 0 < volume Q₀ := (hvol_s s_any).2.1
    have hvol_top : volume Q₀ ≠ ∞ := (hvol_s s_any).2.2.1
    let U : Set (EuclideanSpace ℝ ι) :=
      ⋃ s : S, ({x | t₀ * D s ≤ M_of s ρ - w s x} ∩ Q₀)
    have hvol_U : volume U ≤ ENNReal.ofReal (2⁻¹ : ℝ) * volume Q₀ := by
      calc volume U ≤ ∑ s : S, volume ({x | t₀ * D s ≤ M_of s ρ - w s x} ∩ Q₀) :=
            measure_iUnion_fintype_le _ _
        _ ≤ ∑ _s : S, ENNReal.ofReal ((2 * N₀)⁻¹) * volume Q₀ :=
            Finset.sum_le_sum fun s _ ↦ (hvol_s s).2.2.2
        _ = (Fintype.card S : ℝ≥0∞) * (ENNReal.ofReal ((2 * N₀)⁻¹) * volume Q₀) := by
            simp [Finset.sum_const]
        _ = ENNReal.ofReal (2⁻¹ : ℝ) * volume Q₀ := by
            rw [← mul_assoc]; congr 1
            have hN_eq : (Fintype.card S : ℝ≥0∞) = ENNReal.ofReal N₀ := by simp [N₀]
            rw [hN_eq, ← ENNReal.ofReal_mul hN₀_pos.le]
            congr 1; field_simp [hN₀_pos.ne']
    have hlt_U : volume U < volume Q₀ := by
      refine hvol_U.trans_lt ?_
      have h1 : ENNReal.ofReal (2⁻¹ : ℝ) < 1 := ENNReal.ofReal_lt_one.2 (by norm_num)
      rw [mul_comm _ (volume Q₀)]
      simpa only [mul_one] using ENNReal.mul_lt_mul_right hvol_pos.ne' hvol_top h1
    have hnot_sub : ¬ Q₀ ⊆ U := fun hsub ↦ (measure_mono hsub |>.trans_lt hlt_U).false
    obtain ⟨x_star, hxQ, hxU⟩ := not_subset.1 hnot_sub
    refine ⟨x_star, hQ₀_sub hxQ, fun s ↦ ?_⟩
    have hnot_in : x_star ∉ {x | t₀ * D s ≤ M_of s ρ - w s x} ∩ Q₀ :=
      fun hmem ↦ hxU (mem_iUnion.2 ⟨s, hmem⟩)
    exact not_le.1 fun hle_x ↦ hnot_in ⟨hle_x, hxQ⟩
  let S_diff : ℝ := ∑ s : S, (M_of s ρ - M_of s (γN * ρ))
  let E_sub : ℝ := N₀ * 2 * C_sub * ρ ^ 2 / (ε₀ * lam)
  let RHS_r : ℝ := (C_star * t₀ / c_star) * (S_diff + E_sub) + C_g * (2 * ρ) ^ (α₀ : ℝ) / c_star
  have hosc_r_bound (r_idx : S) : M_of r_idx (γN * ρ) - m_of r_idx (γN * ρ) ≤ RHS_r := by
    have hy_bound (y : EuclideanSpace ℝ ι) (hy : y ∈ ball x₀ (γN * ρ)) :
        M_of r_idx ρ - w r_idx y ≤ RHS_r := by
      have hy_big : y ∈ ball x₀ ρ := ball_subset_ball hρ'_le hy
      have hfor_delta (δ : ℝ) (hδ : 0 < δ) :
          c_star * (M_of r_idx ρ - w r_idx y) ≤
            C_star * t₀ * (S_diff + E_sub + N₀ * δ) + C_g * (2 * ρ) ^ (α₀ : ℝ) := by
        obtain ⟨x_star, hx_ball, hx_lt⟩ := hfor_eta δ hδ
        have hdist_le : dist x_star y ≤ 2 * ρ := by
          have h1 : dist x_star x₀ < ρ := mem_ball.1 hx_ball
          have h2 : dist x₀ y < ρ := by rw [dist_comm]; exact mem_ball.1 hy_big
          linarith [dist_triangle x_star x₀ y]
        have hconc_xy := hconc x_star hx_ball y hy_big
        have hdist_pow : dist x_star y ^ (α₀ : ℝ) ≤ (2 * ρ) ^ (α₀ : ℝ) :=
          Real.rpow_le_rpow dist_nonneg hdist_le hα₀0.le
        have hsplit : ∑ s : S, β s x_star * (w s y - w s x_star) =
            (∑ s : S, β s x_star * (M_of s ρ - w s x_star)) -
            ∑ s : S, β s x_star * (M_of s ρ - w s y) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
        have hterm_nn (s : S) : 0 ≤ β s x_star * (M_of s ρ - w s y) :=
          mul_nonneg (hc.le.trans (hβ_bd s x_star hx_ball).1)
            (sub_nonneg.2 (le_csSup (hbddA s) ⟨y, hy_big, rfl⟩))
        have hsingle : c_star * (M_of r_idx ρ - w r_idx y) ≤
            ∑ s : S, β s x_star * (M_of s ρ - w s y) := by
          calc c_star * (M_of r_idx ρ - w r_idx y)
              ≤ β r_idx x_star * (M_of r_idx ρ - w r_idx y) :=
                mul_le_mul_of_nonneg_right (hβ_bd r_idx x_star hx_ball).1
                  (sub_nonneg.2 (le_csSup (hbddA r_idx) ⟨y, hy_big, rfl⟩))
            _ ≤ ∑ s : S, β s x_star * (M_of s ρ - w s y) :=
                Finset.single_le_sum (fun s _ ↦ hterm_nn s) (Finset.mem_univ r_idx)
        have hsum_x : ∑ s : S, β s x_star * (M_of s ρ - w s x_star) ≤
            C_star * t₀ * (S_diff + E_sub + N₀ * δ) := by
          calc ∑ s : S, β s x_star * (M_of s ρ - w s x_star)
              ≤ ∑ s : S, C_star * (t₀ * ((M_of s ρ - M_of s (γN * ρ)) +
                  2 * C_sub * ρ ^ 2 / (ε₀ * lam) + δ)) := Finset.sum_le_sum fun s _ ↦
                mul_le_mul (hβ_bd s x_star hx_ball).2 (hx_lt s).le
                  (sub_nonneg.2 (le_csSup (hbddA s) ⟨x_star, hx_ball, rfl⟩)) hCstar.le
            _ = C_star * t₀ * ∑ s : S, ((M_of s ρ - M_of s (γN * ρ)) +
                  2 * C_sub * ρ ^ 2 / (ε₀ * lam) + δ) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
            _ = C_star * t₀ * (S_diff + E_sub + N₀ * δ) := by
                congr 1
                simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  nsmul_eq_mul, S_diff, E_sub, N₀]
                ring
        have hCg_bd : -C_g * (2 * ρ) ^ (α₀ : ℝ) ≤ -C_g * dist x_star y ^ (α₀ : ℝ) := by
          nlinarith [mul_le_mul_of_nonneg_left hdist_pow hCg]
        linarith
      have hlim : c_star * (M_of r_idx ρ - w r_idx y) ≤
          C_star * t₀ * (S_diff + E_sub) + C_g * (2 * ρ) ^ (α₀ : ℝ) := by
        by_contra hlt
        push Not at hlt
        let K_δ : ℝ := C_star * t₀ * N₀
        have hKδ_pos : 0 < K_δ := by positivity
        let L_val : ℝ := C_star * t₀ * (S_diff + E_sub) + C_g * (2 * ρ) ^ (α₀ : ℝ)
        let δ : ℝ := (c_star * (M_of r_idx ρ - w r_idx y) - L_val) / (2 * K_δ)
        have hδ : 0 < δ := div_pos (by linarith) (by positivity)
        have h1 := hfor_delta δ hδ
        have h2 : C_star * t₀ * (S_diff + E_sub + N₀ * δ) + C_g * (2 * ρ) ^ (α₀ : ℝ) =
            L_val + K_δ * δ := by simp only [L_val, K_δ]; ring
        have h3 : K_δ * δ = (c_star * (M_of r_idx ρ - w r_idx y) - L_val) / 2 := by
          simp only [δ]; field_simp [hKδ_pos.ne']
        linarith
      have hdiv : M_of r_idx ρ - w r_idx y ≤
          (C_star * t₀ * (S_diff + E_sub) + C_g * (2 * ρ) ^ (α₀ : ℝ)) / c_star :=
        (le_div_iff₀ hc).2 (by linarith)
      refine hdiv.trans_eq ?_
      simp only [RHS_r]; ring
    have hm'_ge : M_of r_idx ρ - RHS_r ≤ m_of r_idx (γN * ρ) :=
      le_csInf (hne r_idx (γN * ρ) hρ'_pos) <| by
        rintro _ ⟨y, hy, rfl⟩; linarith [hy_bound y hy]
    have hM'_le : M_of r_idx (γN * ρ) ≤ M_of r_idx ρ :=
      csSup_le_csSup (hbddA r_idx) (hne r_idx (γN * ρ) hρ'_pos)
        (image_mono (ball_subset_ball hρ'_le))
    linarith
  have hM_diff_le_osc : S_diff ≤ W ρ - W (γN * ρ) := by
    simp only [S_diff, W, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hm_le : m_of s ρ ≤ m_of s (γN * ρ) :=
      csInf_le_csInf (hbddB s) (hne s (γN * ρ) hρ'_pos) (image_mono (ball_subset_ball hρ'_le))
    linarith
  have hρ2_le : ρ ^ 2 ≤ R_gap ^ (2 - (α₀ : ℝ)) * ρ ^ (α₀ : ℝ) := by
    have hpow : ρ ^ (2 : ℝ) = ρ ^ (2 - (α₀ : ℝ)) * ρ ^ (α₀ : ℝ) := by
      rw [← Real.rpow_add hρ0]; congr 1; ring
    have hle' : ρ ^ (2 - (α₀ : ℝ)) ≤ R_gap ^ (2 - (α₀ : ℝ)) :=
      Real.rpow_le_rpow hρ0.le hρR (by linarith)
    calc ρ ^ 2 = ρ ^ (2 : ℝ) := (Real.rpow_two ρ).symm
      _ = ρ ^ (2 - (α₀ : ℝ)) * ρ ^ (α₀ : ℝ) := hpow
      _ ≤ R_gap ^ (2 - (α₀ : ℝ)) * ρ ^ (α₀ : ℝ) :=
          mul_le_mul_of_nonneg_right hle' (Real.rpow_nonneg hρ0.le _)
  have hE_sub : E_sub ≤
      (N₀ * 2 * C_sub * R_gap ^ (2 - (α₀ : ℝ)) / (ε₀ * lam)) * ρ ^ (α₀ : ℝ) := by
    have : (N₀ * 2 * C_sub * R_gap ^ (2 - (α₀ : ℝ)) / (ε₀ * lam)) * ρ ^ (α₀ : ℝ) =
        N₀ * 2 * C_sub * (R_gap ^ (2 - (α₀ : ℝ)) * ρ ^ (α₀ : ℝ)) / (ε₀ * lam) := by ring
    rw [this]; simp only [E_sub]; gcongr
  have hW_le_NR : W (γN * ρ) ≤ N₀ * RHS_r := by
    calc W (γN * ρ) ≤ ∑ _r : S, RHS_r := Finset.sum_le_sum fun r_idx _ ↦ hosc_r_bound r_idx
      _ = N₀ * RHS_r := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N₀]
  have h2ρ : (2 * ρ) ^ (α₀ : ℝ) = (2 : ℝ) ^ (α₀ : ℝ) * ρ ^ (α₀ : ℝ) :=
    Real.mul_rpow zero_le_two hρ0.le
  have hNR_le : N₀ * RHS_r ≤ K_rat * (W ρ - W (γN * ρ)) + C_err1 * ρ ^ (α₀ : ℝ) := by
    have h1 : N₀ * RHS_r = K_rat * S_diff + K_rat * E_sub +
        (N₀ * C_g * (2 : ℝ) ^ (α₀ : ℝ) / c_star) * ρ ^ (α₀ : ℝ) := by
      simp only [RHS_r, K_rat]; rw [h2ρ]; ring
    rw [h1]
    have h2 : K_rat * S_diff ≤ K_rat * (W ρ - W (γN * ρ)) :=
      mul_le_mul_of_nonneg_left hM_diff_le_osc hKrat_pos.le
    have h3 : K_rat * E_sub ≤
        K_rat * (N₀ * 2 * C_sub * R_gap ^ (2 - (α₀ : ℝ)) / (ε₀ * lam)) * ρ ^ (α₀ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hE_sub hKrat_pos.le
      linarith
    have h4 : K_rat * (N₀ * 2 * C_sub * R_gap ^ (2 - (α₀ : ℝ)) / (ε₀ * lam)) * ρ ^ (α₀ : ℝ) +
        (N₀ * C_g * (2 : ℝ) ^ (α₀ : ℝ) / c_star) * ρ ^ (α₀ : ℝ) = C_err1 * ρ ^ (α₀ : ℝ) := by
      simp only [C_err1, K_rat]; ring
    linarith
  have hdiv : W (γN * ρ) ≤ (K_rat * W ρ + C_err1 * ρ ^ (α₀ : ℝ)) / (1 + K_rat) :=
    (le_div_iff₀ (by linarith)).2 (by linarith)
  refine hdiv.trans_eq ?_
  ring

/-- **Abstract union-bound Evans–Krylov interior Hölder estimate**: for a finite family
`w : S → EuclideanSpace ℝ ι → ℝ` of `C²` uniformly bounded subsolutions
`∑ a^{ij} ∂_i∂_j w_s ≥ -C_sub` satisfying a uniformly positive concavity inequality
`-C_g dist(x, y)^{α₀} ≤ ∑_s β_s(x) (w_s(y) - w_s(x))` with `0 < c_* ≤ β_s ≤ C_*`,
every `w_s` is uniformly `α₁`-Hölder on `closedBall c r` with exponent `α₁ ∈ (0, α₀)` and constant
`K₁` depending only on the structural constants. -/
theorem exists_evansKrylov_holderOnWith
    {S : Type*} [Fintype S] [Nonempty S]
    {lam Lam c_star C_star C_sub C_g M_w R_gap : ℝ} {α₀ : ℝ≥0}
    (hlam : 0 < lam) (hle : lam ≤ Lam) (hc : 0 < c_star) (hcC : c_star ≤ C_star)
    (hCsub : 0 ≤ C_sub) (hCg : 0 ≤ C_g) (hMw : 0 ≤ M_w) (hR : 0 < R_gap)
    (hα₀0 : 0 < α₀) (hα₀1 : α₀ ≤ 1) :
    ∃ (α₁ : ℝ≥0) (K₁ : ℝ≥0), 0 < α₁ ∧ α₁ < 1 ∧ α₁ ≤ α₀ ∧
      ∀ {c : EuclideanSpace ℝ ι} {r : ℝ}
        {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
        {w β : S → EuclideanSpace ℝ ι → ℝ},
        0 < r →
        UniformlyEllipticOn (ball c (r + R_gap)) a lam Lam →
        (∀ s, ContDiffOn ℝ 2 (w s) (ball c (r + R_gap))) →
        (∀ s, ∀ x ∈ ball c (r + R_gap), |w s x| ≤ M_w) →
        (∀ s, ∀ x ∈ ball c (r + R_gap), -C_sub ≤ ∑ i, ∑ j, a x i j *
          fderiv ℝ (fderiv ℝ (w s)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) →
        (∀ s, ∀ x ∈ ball c (r + R_gap), c_star ≤ β s x ∧ β s x ≤ C_star) →
        (∀ x ∈ ball c (r + R_gap), ∀ y ∈ ball c (r + R_gap),
          -C_g * dist x y ^ (α₀ : ℝ) ≤ ∑ s : S, β s x * (w s y - w s x)) →
        ∀ s : S, HolderOnWith K₁ α₁ (w s) (closedBall c r) := by
  let κ : ℝ := Lam / lam
  have hκ : 0 < κ := div_pos (hlam.trans_le hle) hlam
  have hLam_le : Lam ≤ κ * lam := by simp only [κ]; rw [div_mul_cancel₀ _ hlam.ne']
  obtain ⟨C, ε, ε₀, hC, hε, hε₀, hPD⟩ := powerDecay_in_ball (ι := ι) hκ
  let N₀ : ℝ := Fintype.card S
  have hN₀_pos : 0 < N₀ := Nat.cast_pos.2 Fintype.card_pos
  let sN : ℝ := √(Fintype.card ι : ℝ)
  have hsN_ge1 : 1 ≤ sN := Real.one_le_sqrt.2 (Nat.one_le_cast.2 Fintype.card_pos)
  let γN : ℝ := (24 * sN)⁻¹
  have hγ0 : 0 < γN := by positivity
  have hγ1 : γN < 1 := by simp only [γN]; rw [inv_lt_one_iff₀]; right; linarith
  let t₀ : ℝ := (2 * N₀ * C) ^ (1 / ε)
  have ht₀_pos : 0 < t₀ := Real.rpow_pos_of_pos (by positivity) _
  have hCt₀ : C * t₀ ^ (-ε) = (2 * N₀)⁻¹ := by
    have hexp : (1 / ε) * (-ε) = -1 := by field_simp [hε.ne']
    simp only [t₀]
    rw [← Real.rpow_mul (by positivity), hexp, Real.rpow_neg_one]
    field_simp [hC.ne', hN₀_pos.ne']
  have hCstar_pos : 0 < C_star := hc.trans_le hcC
  let K_rat : ℝ := N₀ * C_star * t₀ / c_star
  have hKrat_pos : 0 < K_rat := by positivity
  let θ : ℝ := K_rat / (1 + K_rat)
  have hθ1 : θ < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have hα₀_pos : (0 : ℝ) < α₀ := NNReal.coe_pos.2 hα₀0
  have hα₀_le1 : (α₀ : ℝ) ≤ 1 := hα₀1
  let C_err1 : ℝ := (N₀ * C_star * t₀ / c_star) * (N₀ * 2 * C_sub * R_gap ^ (2 - (α₀ : ℝ)) /
    (ε₀ * lam)) + N₀ * C_g * (2 : ℝ) ^ (α₀ : ℝ) / c_star
  let A_err : ℝ := C_err1 / (1 + K_rat)
  let μ : ℝ := max θ (γN ^ (α₀ : ℝ))
  let η : ℝ := (1 + μ) / 2
  let α₁_r : ℝ := Real.log η / Real.log γN
  have hγα_lt1 : γN ^ (α₀ : ℝ) < 1 := Real.rpow_lt_one hγ0.le hγ1 hα₀_pos
  have hγα_pos : 0 < γN ^ (α₀ : ℝ) := Real.rpow_pos_of_pos hγ0 _
  have hμ_lt1 : μ < 1 := max_lt hθ1 hγα_lt1
  have hμ_pos : 0 < μ := hγα_pos.trans_le (le_max_right _ _)
  have hη_gt_μ : μ < η := by simp only [η]; linarith
  have hη_lt1 : η < 1 := by simp only [η]; linarith
  have hη_pos : 0 < η := hμ_pos.trans hη_gt_μ
  have hlogγ_neg : Real.log γN < 0 := Real.log_neg hγ0 hγ1
  have hlogη_neg : Real.log η < 0 := Real.log_neg hη_pos hη_lt1
  have hα₁_pos : 0 < α₁_r := div_pos_of_neg_of_neg hlogη_neg hlogγ_neg
  have hα₁_lt_α₀ : α₁_r < (α₀ : ℝ) := by
    have hlog_lt : Real.log (γN ^ (α₀ : ℝ)) < Real.log η :=
      Real.log_lt_log hγα_pos ((le_max_right _ _).trans_lt hη_gt_μ)
    rw [Real.log_rpow hγ0] at hlog_lt
    exact (div_lt_iff_of_neg hlogγ_neg).2 (by linarith)
  have hα₁_lt1 : α₁_r < 1 := hα₁_lt_α₀.trans_le hα₀_le1
  let B₀ : ℝ := max (2 * N₀ * M_w) (A_err * R_gap ^ (α₀ : ℝ) / (η - μ))
  have hB₀_nn : 0 ≤ B₀ := (by positivity : (0 : ℝ) ≤ 2 * N₀ * M_w).trans (le_max_left _ _)
  let C_osc : ℝ := B₀ * γN ^ (-α₁_r) * R_gap ^ (-α₁_r)
  have hC_osc_nn : 0 ≤ C_osc := by positivity
  let α₁ : ℝ≥0 := α₁_r.toNNReal
  have hα₁_coe : (α₁ : ℝ) = α₁_r := Real.coe_toNNReal α₁_r hα₁_pos.le
  let K₁ : ℝ≥0 :=
    (max (C_osc * (3 / 2 : ℝ) ^ (α₁ : ℝ)) (2 * M_w * (2 * R_gap / 3) ^ (-(α₁ : ℝ)))).toNNReal
  refine ⟨α₁, K₁, by exact_mod_cast (hα₁_coe.symm ▸ hα₁_pos),
    by exact_mod_cast (hα₁_coe.symm ▸ hα₁_lt1),
    by exact_mod_cast (hα₁_coe.symm ▸ hα₁_lt_α₀.le), ?_⟩
  intro c r a w β hr ha hw hw_bd hsub_w hβ_bd hconc s₀
  have hosc_at (x₀ : EuclideanSpace ℝ ι) (hx₀ : x₀ ∈ closedBall c r) :
      ∀ ρ, 0 < ρ → ρ ≤ R_gap → ∀ y ∈ ball x₀ ρ, |w s₀ y - w s₀ x₀| ≤ C_osc * ρ ^ (α₁ : ℝ) := by
    have hsub_R (ρ : ℝ) (hρ : ρ ≤ R_gap) : ball x₀ ρ ⊆ ball c (r + R_gap) := by
      intro z hz
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle z x₀ c, mem_closedBall.1 hx₀]
    let M_of (s : S) (ρ : ℝ) : ℝ := sSup (w s '' ball x₀ ρ)
    let m_of (s : S) (ρ : ℝ) : ℝ := sInf (w s '' ball x₀ ρ)
    let osc (s : S) (ρ : ℝ) : ℝ := M_of s ρ - m_of s ρ
    let W (ρ : ℝ) : ℝ := ∑ s : S, osc s ρ
    have hbddA (s : S) (ρ : ℝ) (hρ : ρ ≤ R_gap) : BddAbove (w s '' ball x₀ ρ) :=
      ⟨M_w, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.1 (hw_bd s z (hsub_R ρ hρ hz))).2⟩
    have hbddB (s : S) (ρ : ℝ) (hρ : ρ ≤ R_gap) : BddBelow (w s '' ball x₀ ρ) :=
      ⟨-M_w, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.1 (hw_bd s z (hsub_R ρ hρ hz))).1⟩
    have hne (s : S) (ρ : ℝ) (hρ0 : 0 < ρ) : (w s '' ball x₀ ρ).Nonempty :=
      ⟨w s x₀, x₀, mem_ball_self hρ0, rfl⟩
    have hosc_nn (s : S) (ρ : ℝ) (hρ0 : 0 < ρ) (hρR : ρ ≤ R_gap) : 0 ≤ osc s ρ := by
      have h1 : m_of s ρ ≤ w s x₀ := csInf_le (hbddB s ρ hρR) ⟨x₀, mem_ball_self hρ0, rfl⟩
      have h2 : w s x₀ ≤ M_of s ρ := le_csSup (hbddA s ρ hρR) ⟨x₀, mem_ball_self hρ0, rfl⟩
      simp only [osc]; linarith
    have hW_nn (ρ : ℝ) (hρ0 : 0 < ρ) (hρR : ρ ≤ R_gap) : 0 ≤ W ρ :=
      Finset.sum_nonneg fun s _ ↦ hosc_nn s ρ hρ0 hρR
    have hW_mono (ρ₁ ρ₂ : ℝ) (h1 : 0 < ρ₁) (h12 : ρ₁ ≤ ρ₂) (h2 : ρ₂ ≤ R_gap) : W ρ₁ ≤ W ρ₂ := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hsub : w s '' ball x₀ ρ₁ ⊆ w s '' ball x₀ ρ₂ := image_mono (ball_subset_ball h12)
      have hM : M_of s ρ₁ ≤ M_of s ρ₂ := csSup_le_csSup (hbddA s ρ₂ h2) (hne s ρ₁ h1) hsub
      have hm : m_of s ρ₂ ≤ m_of s ρ₁ := csInf_le_csInf (hbddB s ρ₂ h2) (hne s ρ₁ h1) hsub
      simp only [osc]; linarith
    have hW_R : W R_gap ≤ 2 * N₀ * M_w := by
      calc ∑ s : S, osc s R_gap ≤ ∑ _s : S, 2 * M_w := Finset.sum_le_sum fun s _ ↦ by
            have hM : M_of s R_gap ≤ M_w := csSup_le (hne s R_gap hR) <| by
              rintro _ ⟨z, hz, rfl⟩; exact (abs_le.1 (hw_bd s z (hsub_R R_gap le_rfl hz))).2
            have hm : -M_w ≤ m_of s R_gap := le_csInf (hne s R_gap hR) <| by
              rintro _ ⟨z, hz, rfl⟩; exact (abs_le.1 (hw_bd s z (hsub_R R_gap le_rfl hz))).1
            simp only [osc]; linarith
        _ = 2 * N₀ * M_w := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N₀]; ring
    have hstep (ρ : ℝ) (hρ0 : 0 < ρ) (hρR : ρ ≤ R_gap) :
        W (γN * ρ) ≤ θ * W ρ + A_err * ρ ^ (α₀ : ℝ) := by
      refine evansKrylov_osc_step hlam hc hCstar_pos hCsub hCg hρ0 hρR hε₀ ht₀_pos
        hα₀_pos hα₀_le1 (fun s ↦ (hw s).mono (hsub_R ρ hρR))
        (fun s x hx ↦ hw_bd s x (hsub_R ρ hρR hx))
        (fun s x hx ↦ hsub_w s x (hsub_R ρ hρR hx))
        (fun s x hx ↦ hβ_bd s x (hsub_R ρ hρR hx))
        (fun x hx y hy ↦ hconc x (hsub_R ρ hρR hx) y (hsub_R ρ hρR hy)) ?_
      intro _ _ _ _ D u hD hu_cd hu_nn hu_sup hD_sm hy_ex
      have h1 := hPD hρ0 hCsub hD ht₀_pos (ha.mono_set (hsub_R ρ hρR)) hLam_le
        hu_cd hu_nn hu_sup hD_sm hy_ex
      rwa [hCt₀] at h1
    obtain ⟨-, -, hdec⟩ :=
      geom_decay_of_step hR hγ0 hγ1 hθ1 hα₀_pos hW_nn hW_mono hstep
    intro ρ hρ0 hρR y hy
    have hB_le : max (W R_gap) (A_err * R_gap ^ (α₀ : ℝ) / (η - μ)) ≤ B₀ :=
      max_le_max hW_R le_rfl
    have hosc_bd : osc s₀ ρ ≤ C_osc * ρ ^ (α₁ : ℝ) := by
      have hsingle : osc s₀ ρ ≤ W ρ :=
        Finset.single_le_sum (fun s _ ↦ hosc_nn s ρ hρ0 hρR) (Finset.mem_univ s₀)
      have h1 := hsingle.trans (hdec ρ hρ0 hρR)
      rw [hα₁_coe]
      exact h1.trans (by simp only [C_osc]; gcongr)
    have h1 : m_of s₀ ρ ≤ w s₀ y := csInf_le (hbddB s₀ ρ hρR) ⟨y, hy, rfl⟩
    have h2 : w s₀ y ≤ M_of s₀ ρ := le_csSup (hbddA s₀ ρ hρR) ⟨y, hy, rfl⟩
    have h3 : m_of s₀ ρ ≤ w s₀ x₀ := csInf_le (hbddB s₀ ρ hρR) ⟨x₀, mem_ball_self hρ0, rfl⟩
    have h4 : w s₀ x₀ ≤ M_of s₀ ρ := le_csSup (hbddA s₀ ρ hρR) ⟨x₀, mem_ball_self hρ0, rfl⟩
    have habs : |w s₀ y - w s₀ x₀| ≤ osc s₀ ρ := by
      simp only [osc]; rw [abs_le]; constructor <;> linarith
    exact habs.trans hosc_bd
  have hbd_cl : ∀ x ∈ closedBall c r, |w s₀ x| ≤ M_w := fun x hx ↦
    hw_bd s₀ x (closedBall_subset_ball (by linarith) hx)
  exact holderOnWith_of_osc_decay (hα₁_coe.symm ▸ hα₁_pos) hR hC_osc_nn hMw hbd_cl hosc_at

end EvansKrylov

end TauCeti.SmoothTwoForm.IsKahler
