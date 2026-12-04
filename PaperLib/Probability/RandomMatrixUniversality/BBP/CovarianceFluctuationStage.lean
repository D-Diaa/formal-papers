module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.CovarianceFluctuationTail

/-!
# Phase 2B: One-Stage Fluctuation-Averaging Vertical-Lattice Upgrade

Under standard Lean axioms, vertical-lattice self-improvement stage upgrading an entrywise local
Marchenko--Pastur
law with excess exponent `r_in ≥ 0` to:
1. Halved entrywise excess exponent `r_in / 2`,
2. Optimal averaged bound `‖m₁(w_k) - m(w_k)‖ ≤ n ^ (2 ε₀ + r_in) / (n Im w_k)`,
3. Stability-weighted / outside-the-spectrum averaged bound
   `‖m₁(w_k) - m(w_k)‖ ≤ n ^ (2 ε₀ + r_in) * Ψ(w_k)² / d(w_k)` whenever
   `25 γ C_e n ^ (3 ε₀ / 2 + r_in) Ψ(w_k)² ≤ d(w_k)²`.
-/

public section
noncomputable section

open Complex Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

section FluctuationStage

/-- Monotonicity of the `quadratic_stability_both_bounds` averaged-error constant in
`γ ∈ [γMin, γMax]`. -/
private lemma cAvg_mono_gamma {γMin γMax γ C_e C_Ψ : ℝ} (hγMin : 0 < γMin)
    (hγ_lo : γMin ≤ γ) (hγ_hi : γ ≤ γMax) (hCe : 0 < C_e) (hCΨ : 0 < C_Ψ) :
    max (2 * (C_e * C_Ψ) + 2 * (C_e * C_Ψ) / (5 * Real.sqrt (γ * C_e)))
      (6 * Real.sqrt (C_e * C_Ψ * (25 * γ * (C_e * C_Ψ) + 2) / γ)) ≤
    max (2 * (C_e * C_Ψ) + 2 * (C_e * C_Ψ) / (5 * Real.sqrt (γMin * C_e)))
      (6 * Real.sqrt (C_e * C_Ψ * (25 * γMax * (C_e * C_Ψ) + 2) / γMin)) := by
  refine max_le_max ?_ ?_
  · exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hγ_lo hCe.le))
        (by norm_num)))
  · have hγMax : 0 < γMax := hγMin.trans_le (hγ_lo.trans hγ_hi)
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
    refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) hγMin hγ_lo
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγ_hi (by norm_num))
      (by positivity)) le_rfl

/-- Deterministic Phase-2 closure at a single `w`: given `X ∈ G_in(w)`, fluctuation-averaged
bounds, and the two-branch condition `d² < 25 γ e ∨ γ x ≤ d / 2`, establishes ALL FOUR
conclusions simultaneously: entrywise (`r_in / 2`), averaged (`(n Im w)⁻¹`),
outside-the-spectrum (`Ψ² / d`), and the branch condition for the next step. -/
private lemma strong_stage_det_at_point {p n q_FA : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {γMin γMax τ ε₀ r_in : ℝ} (hγMin : 0 < γMin) (hγ_lo : γMin ≤ (p : ℝ) / n)
    (hγ_hi : (p : ℝ) / n ≤ γMax) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hε₀ : 0 < ε₀) (hr_nn : 0 ≤ r_in)
    {w : ℂ} (hη_lo : (n : ℝ) ^ (-(1 : ℝ) + τ) ≤ w.im)
    (hw_lo : τ ≤ ‖w‖) (hw_hi : ‖w‖ ≤ mpMaxNorm γMax τ)
    (hsmall_m : 8 * ((2 * q_FA + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-τ / 8) ≤ mpMinStieltjes γMax τ / 4)
    (hN_coarse : (n : ℝ) ^ (-τ / 8) ≤ mpCoarseThresh γMin γMax τ)
    (hN_tr : let W := mpMaxNorm γMax τ
      let C_m := mpMaxStieltjes γMin τ
      let c_m := mpMinStieltjes γMax τ
      let C_tr := (2 / c_m) * ((c_m⁻¹ ^ 2 / γMin) * (C_m + 1) + W)
      C_tr * (n : ℝ) ^ (-τ) ≤ 1)
    (hN_diag : let W := mpMaxNorm γMax τ
      let C_m := mpMaxStieltjes γMin τ
      let c_m := mpMinStieltjes γMax τ
      let C_tr := (2 / c_m) * ((c_m⁻¹ ^ 2 / γMin) * (C_m + 1) + W)
      let C_e := W * (2 * C_m * (C_tr + 1) + 8 * C_m ^ 2 * (C_tr + 1))
      (2 * C_m ^ 2 * (γMax * (6 * Real.sqrt (C_e / γMin)) + C_tr + 1)) *
        (n : ℝ) ^ (-(ε₀ / 4)) ≤ 1)
    (hN_avg : let W := mpMaxNorm γMax τ
      let C_m := mpMaxStieltjes γMin τ
      let c_m := mpMinStieltjes γMax τ
      let C_tr := (2 / c_m) * ((c_m⁻¹ ^ 2 / γMin) * (C_m + 1) + W)
      let C_e := W * (2 * C_m * (C_tr + 1) + 8 * C_m ^ 2 * (C_tr + 1))
      let K := C_e * (2 * C_m ^ 2 + 2)
      let C_avg := max (2 * K + 2 * K / (5 * Real.sqrt (γMin * C_e)))
        (6 * Real.sqrt (K * (25 * γMax * K + 2) / γMin))
      ((C_avg + 2 * C_e) / τ) * (n : ℝ) ^ (-(ε₀ / 2)) ≤ 1)
    (X : Fin p → Fin n → ℂ)
    (hgood : ∀ a b : Fin p,
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl a) (Sum.inl b) -
        (if a = b then mpStieltjesScaled 1 ((p : ℝ) / n) w else 0)‖ ≤
        min ((n : ℝ) ^ (-τ / 8)) ((n : ℝ) ^ (ε₀ + r_in) * mpControl 1 ((p : ℝ) / n) n w))
    (hZ_avg : ‖((p : ℂ)⁻¹) * ∑ i : Fin p, centeredRowQuadForm ∅ w i X‖ ≤
      (n : ℝ) ^ (3 * ε₀ / 2 + r_in) * mpControl 1 ((p : ℝ) / n) n w ^ 2)
    (hZ_max : ∀ i : Fin p, ‖centeredRowQuadForm ∅ w i X‖ ≤
      (n : ℝ) ^ (ε₀ / 8) * min ((n : ℝ) ^ (-τ / 2))
        ((n : ℝ) ^ ((ε₀ + r_in) / 2) * mpControl 1 ((p : ℝ) / n) n w))
    (hoff : ∀ i j : Fin p, i ≠ j →
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl j)‖ ≤
      (n : ℝ) ^ (ε₀ / 8) * min ((n : ℝ) ^ (-τ / 2))
        ((n : ℝ) ^ ((ε₀ + r_in) / 2) * mpControl 1 ((p : ℝ) / n) n w))
    (hbranch : let γ : ℝ := (p : ℝ) / n
      let W := mpMaxNorm γMax τ
      let C_m := mpMaxStieltjes γMin τ
      let c_m := mpMinStieltjes γMax τ
      let C_tr := (2 / c_m) * ((c_m⁻¹ ^ 2 / γMin) * (C_m + 1) + W)
      let C_e := W * (2 * C_m * (C_tr + 1) + 8 * C_m ^ 2 * (C_tr + 1))
      let Ψ := mpControl 1 γ n w
      let d := ‖mpStabilityDenom 1 γ w‖
      let x := ‖w * (((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w).trace -
        mpStieltjesScaled 1 γ w)‖
      d ^ 2 < 25 * γ * (C_e * (n : ℝ) ^ (3 * ε₀ / 2 + r_in) * Ψ ^ 2) ∨ γ * x ≤ d / 2) :
    let γ : ℝ := (p : ℝ) / n
    let W := mpMaxNorm γMax τ
    let C_m := mpMaxStieltjes γMin τ
    let c_m := mpMinStieltjes γMax τ
    let C_tr := (2 / c_m) * ((c_m⁻¹ ^ 2 / γMin) * (C_m + 1) + W)
    let C_e := W * (2 * C_m * (C_tr + 1) + 8 * C_m ^ 2 * (C_tr + 1))
    let Ψ := mpControl 1 γ n w
    let d := ‖mpStabilityDenom 1 γ w‖
    let m₁ := ((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) w).trace
    let m := mpStieltjesScaled 1 γ w
    (∀ i j : Fin p,
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl j) -
        (if i = j then m else 0)‖ ≤
        min ((n : ℝ) ^ (-τ / 8)) ((n : ℝ) ^ (ε₀ + r_in / 2) * Ψ)) ∧
    ‖m₁ - m‖ ≤ (n : ℝ) ^ (2 * ε₀ + r_in) / ((n : ℝ) * w.im) ∧
    (25 * γ * (C_e * (n : ℝ) ^ (3 * ε₀ / 2 + r_in) * Ψ ^ 2) ≤ d ^ 2 →
      γ * ‖w * (m₁ - m)‖ ≤ (2 / 25) * d ∧
      ‖m₁ - m‖ ≤ (n : ℝ) ^ (2 * ε₀ + r_in) * Ψ ^ 2 / d) := by
  intro γ W C_m c_m C_tr C_e Ψ d m₁ m
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hγ : 0 < γ := hγMin.trans_le hγ_lo
  have hγMax : 0 < γMax := hγ.trans_le hγ_hi
  have hw_im : 0 < w.im := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hη_lo
  have hW_pos : 0 < W := mpMaxNorm_pos hγMax hτ.1
  have hCm_pos : 0 < C_m := mpMaxStieltjes_pos hγMin hτ.1
  have hcm_pos : 0 < c_m := mpMinStieltjes_pos hγMax hτ.1
  have hCtr_pos : 0 < C_tr := by dsimp only [C_tr]; positivity
  have hCe_pos : 0 < C_e := by dsimp only [C_e]; positivity
  have hdom := mpDomainBounds hγMin hγ_lo hγ_hi hτ hn hw_im hw_lo hw_hi
  have hΨ_pos : 0 < Ψ := lt_of_lt_of_le (by positivity) hdom.2.2.2.2.2.2.1
  have hvb := strong_stage_var_and_trace_bounds hn hγMin hγ_lo hγ_hi hτ hε₀ hr_nn
    hη_lo hw_lo hw_hi hsmall_m X hgood
  set V_bd := min ((n : ℝ) ^ (-τ)) ((n : ℝ) ^ (ε₀ + r_in) * Ψ ^ 2)
  set Φ₀ := (n : ℝ) ^ (ε₀ / 8) * min ((n : ℝ) ^ (-τ / 2)) ((n : ℝ) ^ ((ε₀ + r_in) / 2) * Ψ)
  set M_err : ℝ := (n : ℝ) ^ (3 * ε₀ / 2 + r_in)
  have hM_ge1 : 1 ≤ M_err := Real.one_le_rpow hn_ge1 (by linarith)
  have hcoarse (i : Fin p) :
      ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i) - m‖ ≤
        mpCoarseThresh γMin γMax τ := by
    have h := hgood i i; simp only [↓reduceIte] at h
    exact h.trans ((min_le_left _ _).trans hN_coarse)
  have hcl := mp_selfConsistent_closure_coarse hp hn hγMin hγ_lo hγ_hi hτ
    hw_im hw_lo hw_hi X hcoarse hZ_avg hZ_max hvb.2.2.2
  have hT_le_MΨ2 : C_tr * V_bd ≤ C_tr * M_err * Ψ ^ 2 := by
    have h1 : V_bd ≤ (n : ℝ) ^ (ε₀ + r_in) * Ψ ^ 2 := min_le_right _ _
    have h2 : (n : ℝ) ^ (ε₀ + r_in) ≤ M_err :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    calc C_tr * V_bd ≤ C_tr * ((n : ℝ) ^ (ε₀ + r_in) * Ψ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hCtr_pos.le
      _ ≤ C_tr * (M_err * Ψ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) hCtr_pos.le
      _ = C_tr * M_err * Ψ ^ 2 := by ring
  have hT_le1 : C_tr * V_bd ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hCtr_pos.le).trans hN_tr
  have hΦ₀_le_Ψ : Φ₀ ≤ (n : ℝ) ^ (5 * ε₀ / 8 + r_in / 2) * Ψ := by
    dsimp only [Φ₀]
    calc _ ≤ (n : ℝ) ^ (ε₀ / 8) * ((n : ℝ) ^ ((ε₀ + r_in) / 2) * Ψ) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg hn_pos.le _)
      _ = ((n : ℝ) ^ (ε₀ / 8) * (n : ℝ) ^ ((ε₀ + r_in) / 2)) * Ψ := by ring
      _ = (n : ℝ) ^ (5 * ε₀ / 8 + r_in / 2) * Ψ := by
          rw [← Real.rpow_add hn_pos]; congr 2; ring
  have hΦ₀_sq : Φ₀ ^ 2 ≤ M_err * Ψ ^ 2 := by
    calc Φ₀ ^ 2 ≤ ((n : ℝ) ^ (5 * ε₀ / 8 + r_in / 2) * Ψ) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hn_pos.le _)
            (le_min (Real.rpow_nonneg hn_pos.le _) (by positivity))) hΦ₀_le_Ψ 2
      _ = (n : ℝ) ^ (5 * ε₀ / 4 + r_in) * Ψ ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le]
          congr 2; push_cast; ring
      _ ≤ M_err * Ψ ^ 2 := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) (sq_nonneg _)
  have hres_le : W * (2 * C_m * (C_tr * V_bd + M_err * Ψ ^ 2) +
      4 * C_m ^ 2 * (C_tr * V_bd + Φ₀) ^ 2) ≤ C_e * M_err * Ψ ^ 2 := by
    have hV_nn : 0 ≤ C_tr * V_bd := mul_nonneg hCtr_pos.le
      (le_min (Real.rpow_nonneg hn_pos.le _) (by positivity))
    have hsq : (C_tr * V_bd + Φ₀) ^ 2 ≤ 2 * ((C_tr * V_bd) ^ 2 + Φ₀ ^ 2) := by
      nlinarith [sq_nonneg (C_tr * V_bd - Φ₀)]
    have hT2_step : (C_tr * V_bd) ^ 2 ≤ C_tr * V_bd := by
      rw [sq]; exact (mul_le_mul_of_nonneg_right hT_le1 hV_nn).trans_eq (one_mul _)
    have hT2 : (C_tr * V_bd) ^ 2 ≤ C_tr * M_err * Ψ ^ 2 := hT2_step.trans hT_le_MΨ2
    have hsq_le : (C_tr * V_bd + Φ₀) ^ 2 ≤ 2 * (C_tr + 1) * (M_err * Ψ ^ 2) := by linarith
    have hlin : C_tr * V_bd + M_err * Ψ ^ 2 ≤ (C_tr + 1) * (M_err * Ψ ^ 2) := by linarith
    have hmid : 2 * C_m * (C_tr * V_bd + M_err * Ψ ^ 2) + 4 * C_m ^ 2 * (C_tr * V_bd + Φ₀) ^ 2 ≤
        (2 * C_m * (C_tr + 1) + 8 * C_m ^ 2 * (C_tr + 1)) * (M_err * Ψ ^ 2) :=
      (add_le_add (mul_le_mul_of_nonneg_left hlin (by positivity))
        (mul_le_mul_of_nonneg_left hsq_le (by positivity))).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hmid hW_pos.le).trans_eq (by dsimp only [C_e]; ring)
  set x := ‖w * (m₁ - m)‖
  have hd_pos : 0 < d := by
    dsimp only [d]; rw [norm_mpStabilityDenom one_pos hγ.le hw_im]
    have h1 (a : ℝ) : w.im ≤ ‖w - (a : ℂ)‖ := by simpa using Complex.im_le_norm (w - (a : ℂ))
    have hsq := mul_le_mul (h1 (1 ^ 2 * marchenkoPasturLowerEdge γ))
      (h1 (1 ^ 2 * marchenkoPasturUpperEdge γ)) hw_im.le (hw_im.le.trans (h1 _))
    exact hw_im.trans_le ((Real.sqrt_sq hw_im.le).symm.le.trans (Real.sqrt_le_sqrt (by linarith)))
  have hq1 : x * (d - γ * x) ≤ C_e * M_err * Ψ ^ 2 := hcl.1.trans hres_le
  have hq2 : x * (γ * x - d) ≤ C_e * M_err * Ψ ^ 2 := hcl.2.1.trans hres_le
  have hboth := quadratic_stability_both_bounds (a := γ) (d := d) (x := x) (M_err := M_err)
    (Ψ := Ψ) (nη := (n : ℝ) * w.im) (C_e := C_e) (C_Ψ := 2 * C_m ^ 2 + 2)
    hγ hd_pos (norm_nonneg _) hM_ge1 (mul_pos hn_pos hw_im) hCe_pos (by positivity)
    hdom.2.2.2.2.2.2.1 hdom.2.2.2.2.2.2.2 hq1 hq2 hbranch
  have hCavg_mono := cAvg_mono_gamma hγMin hγ_lo hγ_hi hCe_pos
    (by positivity : 0 < 2 * C_m ^ 2 + 2)
  set K_s := C_e * (2 * C_m ^ 2 + 2)
  set C_avg := max (2 * K_s + 2 * K_s / (5 * Real.sqrt (γMin * C_e)))
    (6 * Real.sqrt (K_s * (25 * γMax * K_s + 2) / γMin))
  have hm1_diff_eq : ‖m₁ - m‖ = x / ‖w‖ := by
    dsimp only [x]
    rw [norm_mul, mul_div_cancel_left₀ _ (ne_of_gt (hτ.1.trans_le hw_lo))]
  refine ⟨fun i j ↦ ?_, ?_, fun hsep ↦ ?_⟩
  · refine le_min ((hgood i j).trans (min_le_left _ _)) ?_
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hx_le : x ≤ 6 * Real.sqrt (C_e / γMin) * (n : ℝ) ^ (3 * ε₀ / 4 + r_in / 2) * Ψ := by
        refine hboth.1.trans ?_
        have h1 : Real.sqrt (C_e / γ) ≤ Real.sqrt (C_e / γMin) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hCe_pos.le hγMin hγ_lo)
        have h2 : Real.sqrt M_err = (n : ℝ) ^ (3 * ε₀ / 4 + r_in / 2) := by
          dsimp only [M_err]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (by norm_num)) (Real.rpow_nonneg hn_pos.le _)) hΨ_pos.le
      have hT_le_r2 : C_tr * V_bd ≤ C_tr * (n : ℝ) ^ (3 * ε₀ / 4 + r_in / 2) * Ψ := by
        have hsq : C_tr * V_bd ≤ C_tr * Real.sqrt V_bd := by
          have hV_le1 : V_bd ≤ 1 := (min_le_left _ _).trans
            (Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith [hτ.1]))
          have hV_nn : 0 ≤ V_bd := le_min (Real.rpow_nonneg hn_pos.le _) (by positivity)
          have hVsq : V_bd ^ 2 ≤ V_bd := by
            rw [sq]; exact (mul_le_mul_of_nonneg_right hV_le1 hV_nn).trans_eq (one_mul _)
          exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hVsq) hCtr_pos.le
        have hrt : Real.sqrt V_bd ≤ (n : ℝ) ^ (3 * ε₀ / 4 + r_in / 2) * Ψ := by
          calc Real.sqrt V_bd ≤ Real.sqrt ((n : ℝ) ^ (ε₀ + r_in) * Ψ ^ 2) :=
                Real.sqrt_le_sqrt (min_le_right _ _)
            _ = (n : ℝ) ^ ((ε₀ + r_in) / 2) * Ψ := by
                rw [Real.sqrt_mul (Real.rpow_nonneg hn_pos.le _), Real.sqrt_sq hΨ_pos.le,
                  Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 2; ring
            _ ≤ (n : ℝ) ^ (3 * ε₀ / 4 + r_in / 2) * Ψ :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) hΨ_pos.le
        exact hsq.trans ((mul_le_mul_of_nonneg_left hrt hCtr_pos.le).trans_eq (by ring))
      have hΦ_le_r2 : Φ₀ ≤ (n : ℝ) ^ (3 * ε₀ / 4 + r_in / 2) * Ψ :=
        hΦ₀_le_Ψ.trans (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) hΨ_pos.le)
      set C_d2 := 2 * C_m ^ 2 * (γMax * (6 * Real.sqrt (C_e / γMin)) + C_tr + 1)
      have hinner : γMax * x + C_tr * V_bd + Φ₀ ≤
          (γMax * (6 * Real.sqrt (C_e / γMin)) + C_tr + 1) *
            ((n : ℝ) ^ (3 * ε₀ / 4 + r_in / 2) * Ψ) := by
        have h1 := mul_le_mul_of_nonneg_left hx_le hγMax.le
        linarith
      calc ‖linearizedResolvent (Matrix.of X) w (Sum.inl i) (Sum.inl i) - m‖
          ≤ 2 * C_m ^ 2 * (γMax * x + C_tr * V_bd + Φ₀) := hcl.2.2 i
        _ ≤ C_d2 * ((n : ℝ) ^ (3 * ε₀ / 4 + r_in / 2) * Ψ) :=
            (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq (by dsimp only [C_d2]; ring)
        _ = (C_d2 * (n : ℝ) ^ (-(ε₀ / 4))) * ((n : ℝ) ^ (ε₀ + r_in / 2) * Ψ) := by
            rw [mul_assoc C_d2, ← mul_assoc ((n : ℝ) ^ _), ← Real.rpow_add hn_pos,
              show -(ε₀ / 4) + (ε₀ + r_in / 2) = 3 * ε₀ / 4 + r_in / 2 by ring]
        _ ≤ 1 * ((n : ℝ) ^ (ε₀ + r_in / 2) * Ψ) :=
            mul_le_mul_of_nonneg_right hN_diag (by positivity)
        _ = (n : ℝ) ^ (ε₀ + r_in / 2) * Ψ := one_mul _
    · simp only [hij, ↓reduceIte, sub_zero]
      exact (hoff i j hij).trans (hΦ₀_le_Ψ.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) hΨ_pos.le))
  · have hx_avg : x ≤ C_avg * M_err / ((n : ℝ) * w.im) :=
      hboth.2.1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCavg_mono (by positivity)) (mul_pos hn_pos hw_im).le)
    rw [hm1_diff_eq]
    calc x / ‖w‖ ≤ (C_avg * M_err / ((n : ℝ) * w.im)) / τ :=
          div_le_div₀ (by dsimp only [C_avg, K_s]; positivity) hx_avg hτ.1 hw_lo
      _ = ((C_avg / τ) * (n : ℝ) ^ (-(ε₀ / 2))) *
            ((n : ℝ) ^ (2 * ε₀ + r_in) / ((n : ℝ) * w.im)) := by
          dsimp only [M_err]
          have hrew : (n : ℝ) ^ (-(ε₀ / 2)) * (n : ℝ) ^ (2 * ε₀ + r_in) =
              (n : ℝ) ^ (3 * ε₀ / 2 + r_in) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
          rw [← hrew]; ring
      _ ≤ 1 * ((n : ℝ) ^ (2 * ε₀ + r_in) / ((n : ℝ) * w.im)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hle : C_avg / τ ≤ (C_avg + 2 * C_e) / τ :=
            div_le_div_of_nonneg_right (by linarith) hτ.1.le
          exact (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hn_pos.le _)).trans hN_avg
      _ = (n : ℝ) ^ (2 * ε₀ + r_in) / ((n : ℝ) * w.im) := one_mul _
  · have hax := hboth.2.2 hsep
    refine ⟨hax, ?_⟩
    have hx_2ed : x ≤ 2 * (C_e * M_err * Ψ ^ 2) / d :=
      quadratic_stability_small_branch hd_pos (norm_nonneg _) hq1 (by linarith)
    rw [hm1_diff_eq]
    calc x / ‖w‖ ≤ (2 * (C_e * M_err * Ψ ^ 2) / d) / τ :=
          div_le_div₀ (by positivity) hx_2ed hτ.1 hw_lo
      _ = ((2 * C_e / τ) * (n : ℝ) ^ (-(ε₀ / 2))) * ((n : ℝ) ^ (2 * ε₀ + r_in) * Ψ ^ 2 / d) := by
          dsimp only [M_err]
          have hrew : (n : ℝ) ^ (-(ε₀ / 2)) * (n : ℝ) ^ (2 * ε₀ + r_in) =
              (n : ℝ) ^ (3 * ε₀ / 2 + r_in) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
          rw [← hrew]; ring
      _ ≤ 1 * ((n : ℝ) ^ (2 * ε₀ + r_in) * Ψ ^ 2 / d) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hCavg_nn : 0 ≤ C_avg := by dsimp only [C_avg, K_s]; positivity
          have hle : 2 * C_e / τ ≤ (C_avg + 2 * C_e) / τ :=
            div_le_div_of_nonneg_right (by linarith) hτ.1.le
          exact (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hn_pos.le _)).trans hN_avg
      _ = (n : ℝ) ^ (2 * ε₀ + r_in) * Ψ ^ 2 / d := one_mul _

/-- **Phase 2 One-Stage Fluctuation-Averaging Self-Improvement on Vertical Lattices.**
Given an entrywise local law on the vertical lattice `w_k = mpVerticalGrid w.re w.im γMax τ n k`
with excess exponent `r_in ≥ 0` and failure probability `≤ n ^ (-D_in)` (for an explicit
`D_in` determined by `γMin, γMax, τ, ε₀, D_out`), upgrades to:
1. Halved entrywise excess exponent `r_in / 2` along the entire vertical lattice,
2. Optimal averaged bound `‖m₁(w_k) - m(w_k)‖ ≤ n ^ (2 ε₀ + r_in) / (n Im w_k)`,
3. Stability-weighted / outside-the-spectrum averaged bound
   `‖m₁(w_k) - m(w_k)‖ ≤ n ^ (2 ε₀ + r_in) * Ψ(w_k)² / d(w_k)` whenever
   `25 γ C_e n ^ (3 ε₀ / 2 + r_in) Ψ(w_k)² ≤ d(w_k)²`,
with failure probability `≤ n ^ (-D_out)`. -/
theorem strong_local_law_stage_step
    {γMin γMax τ ε₀ r_in D_out : ℝ} (hγMin : 0 < γMin) (hγ_le : γMin ≤ γMax)
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hε₀ : 0 < ε₀) (hε₀_le : ε₀ ≤ τ / 32)
    (hr_nn : 0 ≤ r_in) (hD_out : 0 < D_out) (μ : ℕ → ℝ) :
    let q_FA : ℕ := Nat.ceil ((D_out + 10) / (ε₀ / 2)) + 1
    let D_in : ℝ := 4 * (q_FA : ℝ) ^ 2 + 14 * (q_FA : ℝ) + 2 * D_out + 20
    let W := mpMaxNorm γMax τ
    let C_m := mpMaxStieltjes γMin τ
    let c_m := mpMinStieltjes γMax τ
    let C_tr := (2 / c_m) * ((c_m⁻¹ ^ 2 / γMin) * (C_m + 1) + W)
    let C_e := W * (2 * C_m * (C_tr + 1) + 8 * C_m ^ 2 * (C_tr + 1))
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n p : ℕ), N₀ ≤ n → 1 ≤ p →
      γMin ≤ (p : ℝ) / n → (p : ℝ) / n ≤ γMax →
      ∀ (ν : Fin p → Fin n → Measure ℂ) [∀ i μ', IsProbabilityMeasure (ν i μ')],
      (∀ i μ', ∫ z, z ∂(ν i μ') = 0) →
      (∀ i μ', ∫ z, ‖z‖ ^ 2 ∂(ν i μ') = (n : ℝ)⁻¹) →
      (∀ i μ' (r : ℕ), 1 ≤ r →
        Integrable (fun z : ℂ ↦ ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r) (ν i μ') ∧
        ∫ z : ℂ, ‖((Real.sqrt n : ℝ) : ℂ) * z‖ ^ r ∂(ν i μ') ≤ μ r) →
      ∀ {w : ℂ}, 0 < w.im → τ ≤ ‖w‖ → ‖w‖ ≤ τ⁻¹ →
        (n : ℝ) ^ (-(1 : ℝ) + τ) ≤ w.im → w.im ≤ τ⁻¹ →
      let P := Measure.pi (entryRowMeasure ν)
      let K := mpVerticalSteps γMax τ n
      let w_g := mpVerticalGrid w.re w.im γMax τ n
      let γ : ℝ := (p : ℝ) / n
      P.real {X : Fin p → Fin n → ℂ |
        ∀ k ≤ K, ∀ i j : Fin p,
          ‖linearizedResolvent (Matrix.of X) (w_g k) (Sum.inl i) (Sum.inl j) -
            (if i = j then mpStieltjesScaled 1 γ (w_g k) else 0)‖ ≤
            min ((n : ℝ) ^ (-τ / 8))
              ((n : ℝ) ^ (ε₀ + r_in) * mpControl 1 γ n (w_g k))}ᶜ ≤ (n : ℝ) ^ (-D_in) →
      P.real {X : Fin p → Fin n → ℂ |
        ∀ k ≤ K,
          (∀ i j : Fin p,
            ‖linearizedResolvent (Matrix.of X) (w_g k) (Sum.inl i) (Sum.inl j) -
              (if i = j then mpStieltjesScaled 1 γ (w_g k) else 0)‖ ≤
              min ((n : ℝ) ^ (-τ / 8))
                ((n : ℝ) ^ (ε₀ + r_in / 2) * mpControl 1 γ n (w_g k))) ∧
          ‖((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) (w_g k)).trace -
            mpStieltjesScaled 1 γ (w_g k)‖ ≤
              (n : ℝ) ^ (2 * ε₀ + r_in) / ((n : ℝ) * (w_g k).im) ∧
          (25 * γ * (C_e * (n : ℝ) ^ (3 * ε₀ / 2 + r_in) * mpControl 1 γ n (w_g k) ^ 2) ≤
              ‖mpStabilityDenom 1 γ (w_g k)‖ ^ 2 →
            ‖((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) (w_g k)).trace -
              mpStieltjesScaled 1 γ (w_g k)‖ ≤
              (n : ℝ) ^ (2 * ε₀ + r_in) * mpControl 1 γ n (w_g k) ^ 2 /
                ‖mpStabilityDenom 1 γ (w_g k)‖)}ᶜ ≤ (n : ℝ) ^ (-D_out) := by
  intro q_FA D_in W C_m c_m C_tr C_e
  have hγMax : 0 < γMax := hγMin.trans_le hγ_le
  set η_top := mpTopIm γMax τ
  set c_coarse := mpCoarseThresh γMin γMax τ
  have htop_pos : 0 < η_top := mpTopIm_pos hγMax hτ.1
  have hW_ge1 : 1 ≤ W := one_le_mpMaxNorm hγMax hτ.1
  have hW_pos : 0 < W := mpMaxNorm_pos hγMax hτ.1
  have hCm_pos : 0 < C_m := mpMaxStieltjes_pos hγMin hτ.1
  have hcm_pos : 0 < c_m := mpMinStieltjes_pos hγMax hτ.1
  have hc_coarse_pos : 0 < c_coarse := mpCoarseThresh_pos hγMin hγMax hτ.1
  obtain ⟨N_pt, _, hN_pt⟩ := strong_stage_point_prob hγMin hγ_le hτ hε₀ hε₀_le hr_nn hD_out μ
  set K_s := C_e * (2 * C_m ^ 2 + 2)
  set C_avg := max (2 * K_s + 2 * K_s / (5 * Real.sqrt (γMin * C_e)))
    (6 * Real.sqrt (K_s * (25 * γMax * K_s + 2) / γMin))
  obtain ⟨N₁, _, hN₁⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 8 * ((2 * q_FA + 1 : ℕ) : ℝ) / (c_m / 4)) (α := τ / 8) (by linarith [hτ.1])
  obtain ⟨N₂, _, hN₂⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := c_coarse⁻¹) (α := τ / 8) (by linarith [hτ.1])
  obtain ⟨N₃, _, hN₃⟩ := exists_nat_const_mul_rpow_neg_le_one (C := C_tr) (α := τ) hτ.1
  obtain ⟨N₄, _, hN₄⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 2 * C_m ^ 2 * (γMax * (6 * Real.sqrt (C_e / γMin)) + C_tr + 1)) (α := ε₀ / 4)
    (by linarith)
  obtain ⟨N₅, _, hN₅⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := (C_avg + 2 * C_e) / τ) (α := ε₀ / 2) (by linarith)
  obtain ⟨N₆, _, hN₆⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 10 * γMax * (W * (W ^ 2 + 1) + 2 * C_m)) (α := 1) one_pos
  obtain ⟨N₇, _, hN₇⟩ := exists_nat_const_mul_rpow_neg_le_one
    (C := 2) (α := τ / 2 - ε₀ / 8) (by linarith [hτ.1, hε₀_le])
  obtain ⟨N₈, _, hN₈⟩ := exists_nat_const_mul_rpow_neg_le_one (C := η_top + 4) (α := 1) one_pos
  set N₀ : ℕ := max 2 (max (max (max N_pt N₁) (max N₂ N₃))
    (max (max N₄ N₅) (max (max N₆ N₇) N₈)))
  refine ⟨N₀, by omega, fun n p hn hp hγ_lo hγ_hi ν _ hmean hvar hmom w hw_im hw_lo hw_hi
    hη_lo hη_hi ↦ ?_⟩
  intro P K w_g γ hGin_all
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hγ : 0 < γ := hγMin.trans_le hγ_lo
  have hE : |w.re| ≤ τ⁻¹ := (Complex.abs_re_le_norm w).trans hw_hi
  have hw_eq : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
  have hgrid := mpVerticalGrid_props hγMax hτ hn1 hE hη_lo hη_hi (by rwa [hw_eq])
  dsimp only at hgrid
  have hsmall_m : 8 * ((2 * q_FA + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-τ / 8) ≤ c_m / 4 := by
    have h := hN₁ n (by omega)
    rw [← neg_div, div_mul_eq_mul_div, div_le_one (by positivity : 0 < c_m / 4)] at h; exact h
  have hN_coarse : (n : ℝ) ^ (-τ / 8) ≤ c_coarse := by
    have h := hN₂ n (by omega)
    rw [← neg_div, inv_mul_eq_div, div_le_one hc_coarse_pos] at h; exact h
  have hN_tr : C_tr * (n : ℝ) ^ (-τ) ≤ 1 := hN₃ n (by omega)
  have hN_diag : (2 * C_m ^ 2 * (γMax * (6 * Real.sqrt (C_e / γMin)) + C_tr + 1)) *
      (n : ℝ) ^ (-(ε₀ / 4)) ≤ 1 := hN₄ n (by omega)
  have hN_avg : ((C_avg + 2 * C_e) / τ) * (n : ℝ) ^ (-(ε₀ / 2)) ≤ 1 := hN₅ n (by omega)
  have hN_jump : (10 * γMax * (W * (W ^ 2 + 1) + 2 * C_m)) * (n : ℝ) ^ (-(1 : ℝ)) ≤ 1 :=
    hN₆ n (by omega)
  let G_in_all : Set (Fin p → Fin n → ℂ) := {X | ∀ k ≤ K, ∀ i j : Fin p,
    ‖linearizedResolvent (Matrix.of X) (w_g k) (Sum.inl i) (Sum.inl j) -
      (if i = j then mpStieltjesScaled 1 γ (w_g k) else 0)‖ ≤
      min ((n : ℝ) ^ (-τ / 8)) ((n : ℝ) ^ (ε₀ + r_in) * mpControl 1 γ n (w_g k))}
  let Bad_pt (k : ℕ) : Set (Fin p → Fin n → ℂ) := {X |
    (n : ℝ) ^ (3 * ε₀ / 2 + r_in) * mpControl 1 γ n (w_g k) ^ 2 <
      ‖((p : ℂ)⁻¹) * ∑ i : Fin p, centeredRowQuadForm ∅ (w_g k) i X‖ ∨
    (∃ i : Fin p,
      (n : ℝ) ^ (ε₀ / 8) * min ((n : ℝ) ^ (-τ / 2))
        ((n : ℝ) ^ ((ε₀ + r_in) / 2) * mpControl 1 γ n (w_g k)) <
        ‖centeredRowQuadForm ∅ (w_g k) i X‖) ∨
    (∃ i j : Fin p, i ≠ j ∧
      (n : ℝ) ^ (ε₀ / 8) * min ((n : ℝ) ^ (-τ / 2))
        ((n : ℝ) ^ ((ε₀ + r_in) / 2) * mpControl 1 γ n (w_g k)) <
        ‖linearizedResolvent (Matrix.of X) (w_g k) (Sum.inl i) (Sum.inl j)‖)}
  have hdet (X : Fin p → Fin n → ℂ) (hX_in : X ∈ G_in_all)
      (hX_pt : ∀ k ≤ K, X ∉ Bad_pt k) :
      ∀ k ≤ K,
        (∀ i j : Fin p,
          ‖linearizedResolvent (Matrix.of X) (w_g k) (Sum.inl i) (Sum.inl j) -
            (if i = j then mpStieltjesScaled 1 γ (w_g k) else 0)‖ ≤
            min ((n : ℝ) ^ (-τ / 8)) ((n : ℝ) ^ (ε₀ + r_in / 2) * mpControl 1 γ n (w_g k))) ∧
        ‖((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) (w_g k)).trace -
          mpStieltjesScaled 1 γ (w_g k)‖ ≤
            (n : ℝ) ^ (2 * ε₀ + r_in) / ((n : ℝ) * (w_g k).im) ∧
        (25 * γ * (C_e * (n : ℝ) ^ (3 * ε₀ / 2 + r_in) * mpControl 1 γ n (w_g k) ^ 2) ≤
            ‖mpStabilityDenom 1 γ (w_g k)‖ ^ 2 →
          γ * ‖w_g k * (((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) (w_g k)).trace -
            mpStieltjesScaled 1 γ (w_g k))‖ ≤ (2 / 25) * ‖mpStabilityDenom 1 γ (w_g k)‖ ∧
          ‖((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) (w_g k)).trace -
            mpStieltjesScaled 1 γ (w_g k)‖ ≤
            (n : ℝ) ^ (2 * ε₀ + r_in) * mpControl 1 γ n (w_g k) ^ 2 /
              ‖mpStabilityDenom 1 γ (w_g k)‖) := by
    intro k hk
    induction k with
    | zero =>
      have hgk := hgrid.2.2.1 0 (Nat.zero_le K)
      have hpt0 := hX_pt 0 (Nat.zero_le K)
      simp only [Bad_pt, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hpt0
      have hw0_im : (w_g 0).im = η_top := by
        dsimp only [w_g]; rw [mpVerticalGrid_zero]; simp [η_top]
      have hΦ0_nn : 0 ≤ (n : ℝ) ^ (ε₀ / 8) * min ((n : ℝ) ^ (-τ / 2))
          ((n : ℝ) ^ ((ε₀ + r_in) / 2) * mpControl 1 γ n (w_g 0)) := by
        have h0im : 0 < (w_g 0).im := hw0_im ▸ htop_pos
        have hΨ0_nn : 0 ≤ mpControl 1 γ n (w_g 0) := by
          rw [mpControl_def]; positivity
        exact mul_nonneg (Real.rpow_nonneg hn_pos.le _)
          (le_min (Real.rpow_nonneg hn_pos.le _)
            (mul_nonneg (Real.rpow_nonneg hn_pos.le _) hΨ0_nn))
      have hΦ0_le1 : (n : ℝ) ^ (ε₀ / 8) * min ((n : ℝ) ^ (-τ / 2))
          ((n : ℝ) ^ ((ε₀ + r_in) / 2) * mpControl 1 γ n (w_g 0)) ≤ 1 := by
        have h1 : (n : ℝ) ^ (ε₀ / 8) * min ((n : ℝ) ^ (-τ / 2))
            ((n : ℝ) ^ ((ε₀ + r_in) / 2) * mpControl 1 γ n (w_g 0)) ≤
            (n : ℝ) ^ (-(τ / 2 - ε₀ / 8)) := by
          calc _ ≤ (n : ℝ) ^ (ε₀ / 8) * (n : ℝ) ^ (-τ / 2) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg hn_pos.le _)
            _ = (n : ℝ) ^ (-(τ / 2 - ε₀ / 8)) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
        have h2 := hN₇ n (by omega)
        linarith
      have hcl0 := mp_selfConsistent_closure_large_im hp hn1 hγMin hγ_lo hγ_hi hτ
        hw0_im hgk.2.2.2 X hΦ0_nn hΦ0_le1 hpt0.2.1
      have hbr0 : γ * ‖w_g 0 * (((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) (w_g 0)).trace -
          mpStieltjesScaled 1 γ (w_g 0))‖ ≤ ‖mpStabilityDenom 1 γ (w_g 0)‖ / 2 :=
        hcl0.2.1.trans (by linarith [norm_nonneg (mpStabilityDenom 1 γ (w_g 0))])
      exact strong_stage_det_at_point hp hn1 hγMin hγ_lo hγ_hi hτ hε₀ hr_nn
        (hη_lo.trans hgk.1) hgk.2.2.1 hgk.2.2.2 hsmall_m hN_coarse hN_tr hN_diag hN_avg X
        (hX_in 0 (Nat.zero_le K)) hpt0.1 hpt0.2.1 hpt0.2.2 (Or.inr hbr0)
    | succ k ih =>
      have hk_lt : k < K := Nat.lt_of_succ_le hk
      have hprev := ih hk_lt.le
      have hgk := hgrid.2.2.1 k hk_lt.le
      have hgk1 := hgrid.2.2.1 (k + 1) hk
      have hstep := hgrid.2.2.2 k hk_lt
      have hpt1 := hX_pt (k + 1) hk
      simp only [Bad_pt, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt] at hpt1
      set d₂ := ‖mpStabilityDenom 1 γ (w_g (k + 1))‖
      set Ψ₂ := mpControl 1 γ n (w_g (k + 1))
      set e₂ := C_e * (n : ℝ) ^ (3 * ε₀ / 2 + r_in) * Ψ₂ ^ 2
      have hbr_step : d₂ ^ 2 < 25 * γ * e₂ ∨
          γ * ‖w_g (k + 1) * (((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) (w_g (k + 1))).trace -
            mpStieltjesScaled 1 γ (w_g (k + 1)))‖ ≤ d₂ / 2 := by
        by_cases hsep : 25 * γ * e₂ ≤ d₂ ^ 2
        · refine Or.inr ?_
          have hη2_inv : (n : ℝ)⁻¹ ≤ (w_g (k + 1)).im :=
            (Real.rpow_neg_one n).symm.trans_le
              ((Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith [hτ.1])).trans
                (hη_lo.trans hgk1.1))
          have hη1_inv : (n : ℝ)⁻¹ ≤ (w_g k).im := hη2_inv.trans (by linarith [hstep.1])
          have hw₂_im : 0 < (w_g (k + 1)).im := lt_of_lt_of_le (inv_pos.mpr hn_pos) hη2_inv
          have hw₁_im : 0 < (w_g k).im := lt_of_lt_of_le (inv_pos.mpr hn_pos) hη1_inv
          have hw1_eq : w_g k = (w.re : ℂ) + ((w_g k).im : ℂ) * I := by
            apply Complex.ext <;> simp [w_g]
          have hw2_eq : w_g (k + 1) = (w.re : ℂ) + ((w_g (k + 1)).im : ℂ) * I := by
            apply Complex.ext <;> simp [w_g]
          have him_le : (w_g (k + 1)).im ≤ (w_g k).im := by linarith [hstep.1]
          have hd_mono : d₂ ≤ ‖mpStabilityDenom 1 γ (w_g k)‖ := by
            have h := norm_mpStabilityDenom_monotone_im one_pos hγ.le w.re hw₂_im him_le
            rwa [← hw1_eq, ← hw2_eq] at h
          have hΨ_mono : mpControl 1 γ n (w_g k) ≤ Ψ₂ := by
            have h := mpControl_antitone_im (γ := γ) n w.re hw₂_im him_le
            rwa [← hw1_eq, ← hw2_eq] at h
          have hsep1 : 25 * γ * (C_e * (n : ℝ) ^ (3 * ε₀ / 2 + r_in) *
              mpControl 1 γ n (w_g k) ^ 2) ≤ ‖mpStabilityDenom 1 γ (w_g k)‖ ^ 2 := by
            have h1 : mpControl 1 γ n (w_g k) ^ 2 ≤ Ψ₂ ^ 2 :=
              pow_le_pow_left₀ (by rw [mpControl_def]; positivity) hΨ_mono 2
            have he_le : C_e * (n : ℝ) ^ (3 * ε₀ / 2 + r_in) * mpControl 1 γ n (w_g k) ^ 2 ≤ e₂ :=
              mul_le_mul_of_nonneg_left h1 (by dsimp only [C_e, C_tr]; positivity)
            exact (mul_le_mul_of_nonneg_left he_le (by positivity)).trans
              (hsep.trans (pow_le_pow_left₀ (norm_nonneg _) hd_mono 2))
          have hprev_br := (hprev.2.2 hsep1).1
          have hd_step : ‖mpStabilityDenom 1 γ (w_g k)‖ ≤ 2 * d₂ := by
            have hs := norm_mpStabilityDenom_step_le hγ.le w.re hw₂_im him_le
            rw [← hw1_eq, ← hw2_eq] at hs
            have hrat : ((w_g k).im - (w_g (k + 1)).im) / (w_g (k + 1)).im ≤ 1 := by
              rw [div_le_one hw₂_im]
              have hinv41 : ((n : ℝ) ^ 4)⁻¹ ≤ (n : ℝ)⁻¹ :=
                inv_anti₀ hn_pos (by simpa using pow_le_pow_right₀ hn_ge1 (by norm_num : 1 ≤ 4))
              linarith [hstep.2]
            exact hs.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
          have hdw : ‖w_g k - w_g (k + 1)‖ ≤ ((n : ℝ) ^ 4)⁻¹ := by
            have hre0 : (w_g k - w_g (k + 1)).re = 0 := by simp [w_g]
            have hnorm : ‖w_g k - w_g (k + 1)‖ = |(w_g k).im - (w_g (k + 1)).im| := by
              rw [← Real.sqrt_sq_eq_abs, Complex.norm_def, Complex.normSq_apply, hre0]; simp [sq]
            rw [hnorm, abs_of_nonneg hstep.1]; exact hstep.2
          set Δ₂ := ((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) (w_g (k + 1))).trace -
            mpStieltjesScaled 1 γ (w_g (k + 1))
          set Δ₁ := ((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) (w_g k)).trace -
            mpStieltjesScaled 1 γ (w_g k)
          have hΔ_lip : ‖Δ₂ - Δ₁‖ ≤ (W ^ 2 + 1) * ((n : ℝ) ^ 2)⁻¹ := by
            have hrew : Δ₂ - Δ₁ = ((p : ℂ)⁻¹) * ∑ i : Fin p,
                ((linearizedResolvent (Matrix.of X) (w_g (k + 1)) (Sum.inl i) (Sum.inl i) -
                  mpStieltjesScaled 1 γ (w_g (k + 1))) -
                 (linearizedResolvent (Matrix.of X) (w_g k) (Sum.inl i) (Sum.inl i) -
                  mpStieltjesScaled 1 γ (w_g k))) := by
              dsimp only [Δ₂, Δ₁, Matrix.trace]
              simp_rw [Matrix.diag_apply, ← linearizedResolvent_inl_inl (Matrix.of X) hw₂_im.ne',
                ← linearizedResolvent_inl_inl (Matrix.of X) hw₁_im.ne', Finset.sum_sub_distrib,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
              field_simp [Nat.cast_ne_zero.mpr (by omega : p ≠ 0)]
            rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
            calc (p : ℝ)⁻¹ * ‖∑ i : Fin p, _‖
                ≤ (p : ℝ)⁻¹ * ∑ i : Fin p, ‖_‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
              _ ≤ (p : ℝ)⁻¹ * ∑ _i : Fin p, ((W ^ 2 + 1) * ((n : ℝ) ^ 2)⁻¹) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
                    simpa only [↓reduceIte] using vertical_step_entry_diff_le hn1 hW_ge1 hη1_inv
                      hη2_inv hgk.2.2.2 hgk1.2.2.2 hdw X i i (γ := γ)) (by positivity)
              _ = (W ^ 2 + 1) * ((n : ℝ) ^ 2)⁻¹ := by simp [hp_pos.ne']
          have hΔ₁_le : ‖Δ₁‖ ≤ 2 * C_m := by
            have hrew : Δ₁ = ((p : ℂ)⁻¹) * ∑ i : Fin p,
                (linearizedResolvent (Matrix.of X) (w_g k) (Sum.inl i) (Sum.inl i) -
                  mpStieltjesScaled 1 γ (w_g k)) := by
              dsimp only [Δ₁, Matrix.trace]
              simp_rw [Matrix.diag_apply, ← linearizedResolvent_inl_inl (Matrix.of X) hw₁_im.ne',
                Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_sub]
              field_simp [Nat.cast_ne_zero.mpr (by omega : p ≠ 0)]
            rw [hrew, norm_mul, norm_inv, Complex.norm_natCast]
            have hdom1 := mpDomainBounds hγMin hγ_lo hγ_hi hτ hn1 hw₁_im hgk.2.2.1 hgk.2.2.2
            have hcm_le_Cm : c_m ≤ C_m := hdom1.2.1.trans hdom1.1
            have hcc : c_coarse ≤ c_m / 2 := by
              dsimp only [c_coarse]; rw [mpCoarseThresh_def]
              linarith [min_le_left (c_m / 2) ((2 * C_m * γMax * W)⁻¹), hcm_pos]
            calc (p : ℝ)⁻¹ * ‖∑ i : Fin p, _‖
                ≤ (p : ℝ)⁻¹ * ∑ i : Fin p, ‖_‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
              _ ≤ (p : ℝ)⁻¹ * ∑ _i : Fin p, (2 * C_m) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
                    have h := hX_in k hk_lt.le i i; simp only [↓reduceIte] at h
                    linarith [h.trans ((min_le_left _ _).trans hN_coarse)]) (by positivity)
              _ = 2 * C_m := by simp [hp_pos.ne']
          set C_x := W * (W ^ 2 + 1) + 2 * C_m
          have hx_jump : ‖w_g (k + 1) * Δ₂‖ ≤ ‖w_g k * Δ₁‖ + C_x * ((n : ℝ) ^ 2)⁻¹ := by
            have hid : w_g (k + 1) * Δ₂ - w_g k * Δ₁ =
                w_g (k + 1) * (Δ₂ - Δ₁) + (w_g (k + 1) - w_g k) * Δ₁ := by ring
            have hdiff_bd : ‖w_g (k + 1) * Δ₂ - w_g k * Δ₁‖ ≤ C_x * ((n : ℝ) ^ 2)⁻¹ := by
              rw [hid]
              refine (norm_add_le _ _).trans ?_
              rw [norm_mul, norm_mul, norm_sub_rev (w_g (k + 1)) (w_g k)]
              have hinv42 : ((n : ℝ) ^ 4)⁻¹ ≤ ((n : ℝ) ^ 2)⁻¹ :=
                inv_anti₀ (sq_pos_of_pos hn_pos) (pow_le_pow_right₀ hn_ge1 (by norm_num))
              have h1 := mul_le_mul hgk1.2.2.2 hΔ_lip (norm_nonneg _) hW_pos.le
              have h2 := mul_le_mul (hdw.trans hinv42) hΔ₁_le (norm_nonneg _) (by positivity)
              dsimp only [C_x]; linarith
            have htri := norm_sub_norm_le (w_g (k + 1) * Δ₂) (w_g k * Δ₁)
            linarith
          have hd₂_ge : (w_g (k + 1)).im ≤ d₂ := by
            dsimp only [d₂]; rw [norm_mpStabilityDenom one_pos hγ.le hw₂_im]
            have h1 (a : ℝ) : (w_g (k + 1)).im ≤ ‖w_g (k + 1) - (a : ℂ)‖ := by
              simpa using Complex.im_le_norm (w_g (k + 1) - (a : ℂ))
            have hsq := mul_le_mul (h1 (1 ^ 2 * marchenkoPasturLowerEdge γ))
              (h1 (1 ^ 2 * marchenkoPasturUpperEdge γ)) hw₂_im.le (hw₂_im.le.trans (h1 _))
            exact (Real.sqrt_sq hw₂_im.le).symm.le.trans (Real.sqrt_le_sqrt (by linarith))
          have hCx_nn : 0 ≤ C_x := by dsimp only [C_x]; positivity
          have hjump_le : γ * (C_x * ((n : ℝ) ^ 2)⁻¹) ≤ (1 / 10) * d₂ := by
            have h1 : γ * C_x * (n : ℝ)⁻¹ ≤ 1 / 10 := by
              have hle : γ * C_x * (n : ℝ)⁻¹ ≤ γMax * C_x * (n : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hγ_hi hCx_nn)
                  (inv_nonneg.mpr hn_pos.le)
              have hN : 10 * (γMax * C_x * (n : ℝ)⁻¹) ≤ 1 := by
                rw [Real.rpow_neg_one] at hN_jump
                simpa only [C_x, mul_assoc] using hN_jump
              linarith
            exact (mul_le_mul h1 (hη2_inv.trans hd₂_ge) (inv_nonneg.mpr hn_pos.le)
              (by norm_num)).trans_eq' (by rw [sq, mul_inv]; ring)
          have hmulx : γ * ‖w_g (k + 1) * Δ₂‖ ≤ γ * ‖w_g k * Δ₁‖ + γ * (C_x * ((n : ℝ) ^ 2)⁻¹) :=
            (mul_le_mul_of_nonneg_left hx_jump hγ.le).trans_eq (mul_add _ _ _)
          have hbr2 : (2 / 25) * ‖mpStabilityDenom 1 γ (w_g k)‖ ≤ (2 / 25) * (2 * d₂) :=
            mul_le_mul_of_nonneg_left hd_step (by norm_num)
          linarith [hprev_br, hbr2, hjump_le, hw₂_im.trans_le hd₂_ge]
        · exact Or.inl (not_le.mp hsep)
      exact strong_stage_det_at_point hp hn1 hγMin hγ_lo hγ_hi hτ hε₀ hr_nn
        (hη_lo.trans hgk1.1) hgk1.2.2.1 hgk1.2.2.2 hsmall_m hN_coarse hN_tr hN_diag hN_avg X
        (hX_in (k + 1) hk) hpt1.1 hpt1.2.1 hpt1.2.2 hbr_step
  have hBad_pt_prob (k : ℕ) (hk : k ≤ K) : P.real (Bad_pt k) ≤ (n : ℝ) ^ (-(D_out + 6)) := by
    have hgk := hgrid.2.2.1 k hk
    have hsub_k : {X : Fin p → Fin n → ℂ | ∀ a b : Fin p,
        ‖linearizedResolvent (Matrix.of X) (w_g k) (Sum.inl a) (Sum.inl b) -
          (if a = b then mpStieltjesScaled 1 γ (w_g k) else 0)‖ ≤
          min ((n : ℝ) ^ (-τ / 8)) ((n : ℝ) ^ (ε₀ + r_in) * mpControl 1 γ n (w_g k))}ᶜ ⊆
        G_in_allᶜ := fun X hX hAll ↦ hX (hAll k hk)
    have hGin_k := (measureReal_mono hsub_k (measure_ne_top P _)).trans hGin_all
    exact hN_pt n p (by omega) hp hγ_lo hγ_hi ν hmean hvar hmom
      (hη_lo.trans hgk.1) hgk.2.2.1 hgk.2.2.2 hGin_k
  have hsub_all : {X : Fin p → Fin n → ℂ |
      ∀ k ≤ K,
        (∀ i j : Fin p,
          ‖linearizedResolvent (Matrix.of X) (w_g k) (Sum.inl i) (Sum.inl j) -
            (if i = j then mpStieltjesScaled 1 γ (w_g k) else 0)‖ ≤
            min ((n : ℝ) ^ (-τ / 8)) ((n : ℝ) ^ (ε₀ + r_in / 2) * mpControl 1 γ n (w_g k))) ∧
        ‖((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) (w_g k)).trace -
          mpStieltjesScaled 1 γ (w_g k)‖ ≤
            (n : ℝ) ^ (2 * ε₀ + r_in) / ((n : ℝ) * (w_g k).im) ∧
        (25 * γ * (C_e * (n : ℝ) ^ (3 * ε₀ / 2 + r_in) * mpControl 1 γ n (w_g k) ^ 2) ≤
            ‖mpStabilityDenom 1 γ (w_g k)‖ ^ 2 →
          ‖((p : ℂ)⁻¹) * (sampleCovResolvent (Matrix.of X) (w_g k)).trace -
            mpStieltjesScaled 1 γ (w_g k)‖ ≤
            (n : ℝ) ^ (2 * ε₀ + r_in) * mpControl 1 γ n (w_g k) ^ 2 /
              ‖mpStabilityDenom 1 γ (w_g k)‖)}ᶜ ⊆
      G_in_allᶜ ∪ (⋃ k ∈ Finset.range (K + 1), Bad_pt k) := by
    intro X hX; by_cases hG : X ∈ G_in_all
    · refine Or.inr ?_; by_contra hnot
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and] at hnot
      refine hX fun k hk ↦ ?_
      have hd := hdet X hG (fun k' hk' ↦ hnot k' (Nat.lt_succ_of_le hk')) k hk
      exact ⟨hd.1, hd.2.1, fun hsep ↦ (hd.2.2 hsep).2⟩
    · exact Or.inl hG
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ (η_top + 3) * (n : ℝ) ^ 4 := by
    dsimp only [K]; rw [mpVerticalSteps_def]; push_cast
    have h1 : (Nat.ceil (η_top * (n : ℝ) ^ 4) : ℝ) ≤ η_top * (n : ℝ) ^ 4 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn_ge1
    linarith [show (η_top + 3) * (n : ℝ) ^ 4 = η_top * (n : ℝ) ^ 4 + 3 * (n : ℝ) ^ 4 by ring]
  have hsum_pt : P.real (⋃ k ∈ Finset.range (K + 1), Bad_pt k) ≤
      (η_top + 3) * (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-D_out) := by
    refine (measureReal_le_sum_of_subset_biUnion subset_rfl).trans ?_
    calc ∑ k ∈ Finset.range (K + 1), P.real (Bad_pt k)
        ≤ ∑ _k ∈ Finset.range (K + 1), (n : ℝ) ^ (-(D_out + 6)) :=
          Finset.sum_le_sum fun k hk ↦ hBad_pt_prob k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      _ = ((K + 1 : ℕ) : ℝ) * (n : ℝ) ^ (-(D_out + 6)) := by simp
      _ ≤ ((η_top + 3) * (n : ℝ) ^ 4) * (n : ℝ) ^ (-(D_out + 6)) :=
          mul_le_mul_of_nonneg_right hK1_le (Real.rpow_nonneg hn_pos.le _)
      _ = (η_top + 3) * ((n : ℝ) ^ (4 : ℝ) * (n : ℝ) ^ (-(D_out + 6))) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ ≤ (η_top + 3) * ((n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-D_out)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
      _ = (η_top + 3) * (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-D_out) := by ring
  have hGin_le : P.real G_in_allᶜ ≤ (n : ℝ) ^ (-(1 : ℝ)) * (n : ℝ) ^ (-D_out) := by
    refine hGin_all.trans ?_
    rw [← Real.rpow_add hn_pos]
    refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
    dsimp only [D_in]
    linarith [sq_nonneg (q_FA : ℝ), Nat.cast_nonneg (α := ℝ) q_FA, hD_out]
  have hN8 := hN₈ n (by omega)
  calc P.real _ ≤ P.real G_in_allᶜ + P.real (⋃ k ∈ Finset.range (K + 1), Bad_pt k) :=
        (measureReal_mono hsub_all (measure_ne_top P _)).trans (measureReal_union_le _ _)
    _ ≤ ((η_top + 4) * (n : ℝ) ^ (-(1 : ℝ))) * (n : ℝ) ^ (-D_out) :=
        (add_le_add hGin_le hsum_pt).trans_eq (by ring)
    _ ≤ 1 * (n : ℝ) ^ (-D_out) :=
        mul_le_mul_of_nonneg_right hN8 (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (-D_out) := one_mul _

end FluctuationStage

end ProbabilityTheory
