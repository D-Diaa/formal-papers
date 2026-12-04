module

public import PaperLib.Geometry.Contact.TransitionModel

/-!
# Near-Peak Polynomial Approximation on the Rescaled Unit Cube

This module proves `exists_near_peak_poly_approx`, approximating the rescaled 1-jet
`jetMap (scaledQuot U k q (peak_j U k p))` on `unitCube` for any near peak `p`
(`U.distY q p < L / √k`) by explicit `CpxPoly` polynomials of degree `≤ 2 * n + 3`.

The proof decomposes the strict contact chart transition `ψ = U.chart p ∘ (U.chart q).symm` via
`strictContact_transition_decomp`, isolates the exact degree-`≤ 2` quadratic model exponent `P₂`
with `(P₂.eval x).re ≤ 1` (preventing any `exp(L²)` amplification of the `O(L⁴ / √k)` transition
error), applies `nearPeak_error_bounds`, and expands `exp P₂` via
`CpxPoly.norm_exp_sub_eval_expTaylor_le`.

## References
* S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*, J. Differential Geom.
  44 (1996), no. 4, 666–705. DOI: 10.4310/jdg/1214459407.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter TauCeti

public section

namespace PaperLib.Contact

section NearPeakPolyApprox

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  {α : SmoothForm 𝓘(ℝ, E) Y ℝ 1} (U : UniformContactAtlas α)

/-- Pure complex-algebra error combination for the 0-th and 1-st order peak jet approximations. -/
private theorem nearPeak_error_combine
    {c₀ p2 dp2 q1 dq1 eΦ deΦ eW deW ePoly u : ℂ} {B L E₀ T : ℝ}
    (hB : 1 ≤ B) (hL : 1 ≤ L) (hE₀_nn : 0 ≤ E₀) (hE₀_le1 : E₀ ≤ 1) (hT_nn : 0 ≤ T)
    (hc₀ : ‖c₀‖ = 1) (hp2_re : p2.re ≤ 1) (hu : ‖u‖ ≤ 2)
    (hdp2 : ‖dp2‖ ≤ 3 * B ^ 2 * L) (hq1 : ‖q1‖ ≤ B * L) (hdq1 : ‖dq1‖ ≤ B)
    (heΦ : ‖eΦ‖ ≤ E₀) (hdeΦ : ‖deΦ‖ ≤ E₀) (heW : ‖eW‖ ≤ E₀) (hdeW : ‖deW‖ ≤ E₀)
    (hTaylor : ‖Complex.exp p2 - ePoly‖ ≤ T) :
    let H0 := c₀ * Complex.exp (p2 + eΦ)
    let D0 := (dp2 + deΦ) * H0
    let H1 := (q1 + eW) * H0
    let D1 := (dq1 + deW + (q1 + eW) * (dp2 + deΦ)) * H0
    let H0p := c₀ * ePoly
    let D0p := c₀ * (dp2 * ePoly)
    let H1p := c₀ * (q1 * ePoly)
    let D1p := c₀ * ((dq1 + q1 * dp2) * ePoly)
    ‖(H0 - u * D0) - (H0p - u * D0p)‖ ≤ 81 * B ^ 3 * L ^ 2 * E₀ + 7 * B ^ 3 * L ^ 2 * T ∧
    ‖D0 - D0p‖ ≤ 36 * B ^ 3 * L ^ 2 * E₀ + 3 * B ^ 3 * L ^ 2 * T ∧
    ‖(H1 - u * D1) - (H1p - u * D1p)‖ ≤ 198 * B ^ 3 * L ^ 2 * E₀ + 9 * B ^ 3 * L ^ 2 * T ∧
    ‖D1 - D1p‖ ≤ 90 * B ^ 3 * L ^ 2 * E₀ + 4 * B ^ 3 * L ^ 2 * T := by
  intro H0 D0 H1 D1 H0p D0p H1p D1p
  have hL_pos : 0 < L := by linarith
  have hB_pos : 0 < B := by linarith
  have h1_B2 : 1 ≤ B ^ 2 := one_le_pow₀ hB
  have h1_B3 : 1 ≤ B ^ 3 := one_le_pow₀ hB
  have hB_B3 : B ≤ B ^ 3 := by simpa using pow_le_pow_right₀ hB (show 1 ≤ 3 by omega)
  have hB2_B3 : B ^ 2 ≤ B ^ 3 := pow_le_pow_right₀ hB (show 2 ≤ 3 by omega)
  have h1_L2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hL_L2 : L ≤ L ^ 2 := by simpa using pow_le_pow_right₀ hL (show 1 ≤ 2 by omega)
  have h1_B3L2 : 1 ≤ B ^ 3 * L ^ 2 := one_le_mul_of_one_le_of_one_le h1_B3 h1_L2
  have hBL_B3L2 : B * L ≤ B ^ 3 * L ^ 2 := mul_le_mul hB_B3 hL_L2 hL_pos.le (by positivity)
  have hB2L_B3L2 : B ^ 2 * L ≤ B ^ 3 * L ^ 2 := mul_le_mul hB2_B3 hL_L2 hL_pos.le (by positivity)
  have hexp_p2 : ‖Complex.exp p2‖ ≤ 3 := by
    rw [Complex.norm_exp]; exact (Real.exp_le_exp.mpr hp2_re).trans exp_one_le_three
  have hexp_eΦ_sub1 : ‖Complex.exp eΦ - 1‖ ≤ 3 * E₀ := by
    have h2 : Real.exp ‖eΦ‖ ≤ 3 :=
      (Real.exp_le_exp.mpr (heΦ.trans hE₀_le1)).trans exp_one_le_three
    calc ‖Complex.exp eΦ - 1‖ ≤ ‖eΦ‖ * Real.exp ‖eΦ‖ := norm_exp_sub_one_le eΦ
      _ ≤ E₀ * 3 := mul_le_mul heΦ h2 (Real.exp_pos _).le hE₀_nn
      _ = 3 * E₀ := mul_comm _ _
  have hexp_eΦ : ‖Complex.exp eΦ‖ ≤ 3 := by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (heΦ.trans hE₀_le1))).trans
      exp_one_le_three
  have hH0_norm : ‖H0‖ ≤ 9 := by
    dsimp only [H0]; rw [Complex.exp_add, norm_mul, norm_mul, hc₀, one_mul]
    exact (mul_le_mul hexp_p2 hexp_eΦ (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hErr_H0 : ‖H0 - H0p‖ ≤ 9 * E₀ + T := by
    have heq : H0 - H0p = c₀ * (Complex.exp p2 * (Complex.exp eΦ - 1) +
        (Complex.exp p2 - ePoly)) := by
      dsimp only [H0, H0p]; rw [Complex.exp_add]; ring
    rw [heq, norm_mul, hc₀, one_mul]
    have ht1 : ‖Complex.exp p2 * (Complex.exp eΦ - 1)‖ ≤ 9 * E₀ := by
      rw [norm_mul]
      exact (mul_le_mul hexp_p2 hexp_eΦ_sub1 (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    exact (norm_add_le _ _).trans (add_le_add ht1 hTaylor)
  have hErr_D0 : ‖D0 - D0p‖ ≤ 36 * B ^ 2 * L * E₀ + 3 * B ^ 2 * L * T := by
    have heq : D0 - D0p = deΦ * H0 + dp2 * (H0 - H0p) := by dsimp only [D0, D0p, H0p]; ring
    rw [heq]
    have ht1 : ‖deΦ * H0‖ ≤ 9 * E₀ := by
      rw [norm_mul]
      exact (mul_le_mul hdeΦ hH0_norm (norm_nonneg _) hE₀_nn).trans_eq (mul_comm _ _)
    have ht2 : ‖dp2 * (H0 - H0p)‖ ≤ (3 * B ^ 2 * L) * (9 * E₀ + T) := by
      rw [norm_mul]; exact mul_le_mul hdp2 hErr_H0 (norm_nonneg _) (by positivity)
    have hB2L : 1 ≤ B ^ 2 * L := one_le_mul_of_one_le_of_one_le h1_B2 hL
    have htri := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    have h9 : 9 * E₀ ≤ 9 * B ^ 2 * L * E₀ := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hB2L (by norm_num : (0 : ℝ) ≤ 9)) hE₀_nn
      linarith
    linarith
  have hErr_H1 : ‖H1 - H1p‖ ≤ 18 * B * L * E₀ + B * L * T := by
    have heq : H1 - H1p = eW * H0 + q1 * (H0 - H0p) := by dsimp only [H1, H1p, H0p]; ring
    rw [heq]
    have ht1 : ‖eW * H0‖ ≤ 9 * E₀ := by
      rw [norm_mul]
      exact (mul_le_mul heW hH0_norm (norm_nonneg _) hE₀_nn).trans_eq (mul_comm _ _)
    have ht2 : ‖q1 * (H0 - H0p)‖ ≤ (B * L) * (9 * E₀ + T) := by
      rw [norm_mul]; exact mul_le_mul hq1 hErr_H0 (norm_nonneg _) (by positivity)
    have hBL : 1 ≤ B * L := one_le_mul_of_one_le_of_one_le hB hL
    have htri := (norm_add_le _ _).trans (add_le_add ht1 ht2)
    have h9 : 9 * E₀ ≤ 9 * B * L * E₀ := by
      have := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hBL (by norm_num : (0 : ℝ) ≤ 9)) hE₀_nn
      linarith
    linarith
  have hErr_D1 : ‖D1 - D1p‖ ≤ 90 * B ^ 3 * L ^ 2 * E₀ + 4 * B ^ 3 * L ^ 2 * T := by
    let A1 : ℂ := dq1 + q1 * dp2
    let ΔA1 : ℂ := deW + eW * dp2 + (q1 + eW) * deΦ
    have heq : D1 - D1p = ΔA1 * H0 + A1 * (H0 - H0p) := by
      dsimp only [D1, D1p, H0p, A1, ΔA1]; ring
    have hA1_norm : ‖A1‖ ≤ 4 * B ^ 3 * L ^ 2 := by
      dsimp only [A1]
      have hp : ‖q1 * dp2‖ ≤ 3 * B ^ 3 * L ^ 2 := by
        rw [norm_mul]
        exact (mul_le_mul hq1 hdp2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have hB_le : B ≤ B ^ 3 * L ^ 2 :=
        hB_B3.trans ((mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left h1_L2 (by positivity)))
      exact (norm_add_le _ _).trans (by linarith)
    have hΔA1_norm : ‖ΔA1‖ ≤ 6 * B ^ 2 * L * E₀ := by
      dsimp only [ΔA1]
      have ht1 : ‖eW * dp2‖ ≤ 3 * B ^ 2 * L * E₀ := by
        rw [norm_mul]
        exact (mul_le_mul heW hdp2 (norm_nonneg _) hE₀_nn).trans_eq (mul_comm _ _)
      have ht2 : ‖(q1 + eW) * deΦ‖ ≤ 2 * B * L * E₀ := by
        rw [norm_mul]
        have hQE : ‖q1 + eW‖ ≤ 2 * B * L :=
          (norm_add_le _ _).trans
            (by linarith [heW.trans hE₀_le1, one_le_mul_of_one_le_of_one_le hB hL])
        exact mul_le_mul hQE hdeΦ (norm_nonneg _) (by positivity)
      have hB2L : 1 ≤ B ^ 2 * L := one_le_mul_of_one_le_of_one_le h1_B2 hL
      have hBL_B2L : B * L ≤ B ^ 2 * L := by
        have hB_B2 : B ≤ B ^ 2 := by simpa using pow_le_pow_right₀ hB (show 1 ≤ 2 by omega)
        exact mul_le_mul_of_nonneg_right hB_B2 hL_pos.le
      have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add hdeW ht1)) ht2)
      have h1e : E₀ ≤ B ^ 2 * L * E₀ := by
        simpa using mul_le_mul_of_nonneg_right hB2L hE₀_nn
      have h2e : 2 * B * L * E₀ ≤ 2 * B ^ 2 * L * E₀ := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBL_B2L (by norm_num : (0 : ℝ) ≤ 2)) hE₀_nn
        linarith
      linarith
    rw [heq]
    have ht1 : ‖ΔA1 * H0‖ ≤ 54 * B ^ 3 * L ^ 2 * E₀ := by
      rw [norm_mul]
      have h1 : ‖ΔA1‖ * ‖H0‖ ≤ (6 * B ^ 2 * L * E₀) * 9 :=
        mul_le_mul hΔA1_norm hH0_norm (norm_nonneg _) (by positivity)
      have h54 : 54 * (B ^ 2 * L) * E₀ ≤ 54 * (B ^ 3 * L ^ 2) * E₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB2L_B3L2 (by norm_num)) hE₀_nn
      linarith
    have ht2 : ‖A1 * (H0 - H0p)‖ ≤ (4 * B ^ 3 * L ^ 2) * (9 * E₀ + T) := by
      rw [norm_mul]; exact mul_le_mul hA1_norm hErr_H0 (norm_nonneg _) (by positivity)
    exact (norm_add_le _ _).trans (by linarith)
  have h1_E : E₀ ≤ B ^ 3 * L ^ 2 * E₀ := by simpa using mul_le_mul_of_nonneg_right h1_B3L2 hE₀_nn
  have h1_T : T ≤ B ^ 3 * L ^ 2 * T := by simpa using mul_le_mul_of_nonneg_right h1_B3L2 hT_nn
  have hBL_E : B * L * E₀ ≤ B ^ 3 * L ^ 2 * E₀ := mul_le_mul_of_nonneg_right hBL_B3L2 hE₀_nn
  have hBL_T : B * L * T ≤ B ^ 3 * L ^ 2 * T := mul_le_mul_of_nonneg_right hBL_B3L2 hT_nn
  have hB2L_E : B ^ 2 * L * E₀ ≤ B ^ 3 * L ^ 2 * E₀ := mul_le_mul_of_nonneg_right hB2L_B3L2 hE₀_nn
  have hB2L_T : B ^ 2 * L * T ≤ B ^ 3 * L ^ 2 * T := mul_le_mul_of_nonneg_right hB2L_B3L2 hT_nn
  refine ⟨?_, ?_, ?_, hErr_D1⟩
  · have heq : (H0 - u * D0) - (H0p - u * D0p) = (H0 - H0p) - u * (D0 - D0p) := by ring
    rw [heq]
    have hp : ‖u * (D0 - D0p)‖ ≤ 2 * ‖D0 - D0p‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    have htri := (norm_sub_le (H0 - H0p) (u * (D0 - D0p))).trans (add_le_add le_rfl hp)
    linarith
  · linarith
  · have heq : (H1 - u * D1) - (H1p - u * D1p) = (H1 - H1p) - u * (D1 - D1p) := by ring
    rw [heq]
    have hp : ‖u * (D1 - D1p)‖ ≤ 2 * ‖D1 - D1p‖ := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    have htri := (norm_sub_le (H1 - H1p) (u * (D1 - D1p))).trans (add_le_add le_rfl hp)
    linarith

/-- Pure complex-algebra identity splitting `gaussPhase k z_p - gaussPhase k z` into the
constant phase, quadratic model polynomial, and remainder phase. -/
private theorem nearPeak_phase_sub_eq {k : ℝ}
    {z_p z : ℂ × ℝ} {Q1v EW uC : ℂ} {s₀ u2 ES z02 kh ωA ωE : ℝ}
    (hW_nsq : k * (z_p.1.re ^ 2 + z_p.1.im ^ 2) = ‖Q1v + EW‖ ^ 2)
    (hz1_nsq : k * (z.1.re ^ 2 + z.1.im ^ 2) = ‖uC‖ ^ 2)
    (hS_sq : k * z_p.2 ^ 2 = (s₀ + u2 + ES) ^ 2)
    (hz2_sq : k * z.2 ^ 2 = u2 ^ 2)
    (hkdiff : k * z_p.2 - k * z.2 = kh + k * z02 - (1 / 2 : ℝ) * (ωA + ωE)) :
    gaussPhase k z_p - gaussPhase k z =
      Complex.I * ((k * z02 : ℝ) : ℂ) +
      (Complex.I * ((-(1 / 2 : ℝ) * ωA : ℝ) : ℂ) -
        (((1 / 4 : ℝ) * (‖Q1v‖ ^ 2 - ‖uC‖ ^ 2) +
          (1 / 2 : ℝ) * ((s₀ + u2) ^ 2 - u2 ^ 2) : ℝ) : ℂ)) +
      (((-(1 / 4 : ℝ) * (2 * (Q1v.re * EW.re + Q1v.im * EW.im) + EW.re ^ 2 + EW.im ^ 2) +
          -(1 / 2 : ℝ) * (2 * (s₀ + u2) * ES + ES ^ 2) : ℝ) : ℂ) +
        Complex.I * ((kh - (1 / 2 : ℝ) * ωE : ℝ) : ℂ)) := by
  have hk4 : ((k : ℂ) / 4) = ((k / 4 : ℝ) : ℂ) := by push_cast; rfl
  have hk2 : ((k : ℂ) / 2) = ((k / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hre_W : ‖Q1v + EW‖ ^ 2 =
      ‖Q1v‖ ^ 2 + 2 * (Q1v.re * EW.re + Q1v.im * EW.im) + EW.re ^ 2 + EW.im ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im]; ring
  apply Complex.ext
  · simp only [gaussPhase_def, hk4, hk2, Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    have hdiv4 : k / 4 * (z_p.1.re ^ 2 + z_p.1.im ^ 2) =
        (1 / 4 : ℝ) * (k * (z_p.1.re ^ 2 + z_p.1.im ^ 2)) := by ring
    have hdiv4' : k / 4 * (z.1.re ^ 2 + z.1.im ^ 2) =
        (1 / 4 : ℝ) * (k * (z.1.re ^ 2 + z.1.im ^ 2)) := by ring
    have hdiv2 : k / 2 * z_p.2 ^ 2 = (1 / 2 : ℝ) * (k * z_p.2 ^ 2) := by ring
    have hdiv2' : k / 2 * z.2 ^ 2 = (1 / 2 : ℝ) * (k * z.2 ^ 2) := by ring
    rw [hdiv4, hdiv4', hdiv2, hdiv2', hW_nsq, hz1_nsq, hS_sq, hz2_sq, hre_W]
    ring
  · simp only [gaussPhase_def, hk4, hk2, Complex.sub_im, Complex.add_im, Complex.mul_im,
      Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, one_mul, zero_mul, mul_zero,
      add_zero, sub_zero]
    linarith

/-- Core quotient-factorization identity for `peak0` and `peak1` in rescaled coordinates `u`. -/
private theorem nearPeak_quot_eq_core {k : ℝ} (hk_pos : 0 < k)
    {z₀ : ℂ × ℝ} {g : ℂ → ℂ} {h : ℂ → ℝ} {A : ℂ →L[ℝ] ℂ} {ψ : ℂ × ℝ → ℂ × ℝ}
    {u : Fin 3 → ℝ} {val0 val1 : ℂ}
    (hp0_eq : val0 = gauss k (ψ (scaleCube k u)))
    (hp1_eq : val1 = (Real.sqrt k : ℂ) * (ψ (scaleCube k u)).1 * gauss k (ψ (scaleCube k u)))
    (hsplit : ψ (scaleCube k u) =
      (g (scaleCube k u).1 + z₀.1,
       (scaleCube k u).2 + h (scaleCube k u).1 + z₀.2 -
         (1 / 2 : ℝ) * cpxOmega z₀.1 (g (scaleCube k u).1))) :
    let u₀ : ℂ := (Real.sqrt k : ℂ) * z₀.1
    let s₀ : ℝ := Real.sqrt k * z₀.2
    let polys := nearPeakModelPolys u₀ s₀ A
    let E_W : ℂ := (Real.sqrt k : ℂ) * (g (uScaledCLM k u) - A (uScaledCLM k u))
    let E_S : ℝ := Real.sqrt k * (h (uScaledCLM k u) -
      (1 / 2 : ℝ) * cpxOmega z₀.1 (g (uScaledCLM k u)))
    let E_W2 : ℝ := -(1 / 4 : ℝ) * (2 * ((polys.2.2.1.eval u).re * E_W.re +
      (polys.2.2.1.eval u).im * E_W.im) + E_W.re ^ 2 + E_W.im ^ 2)
    let E_S2 : ℝ := -(1 / 2 : ℝ) * (2 * (s₀ + u 2) * E_S + E_S ^ 2)
    let E_im : ℝ := k * h (uScaledCLM k u) - (1 / 2 : ℝ) * cpxOmega u₀ E_W
    let E_Φ : ℂ := ((E_W2 + E_S2 : ℝ) : ℂ) + Complex.I * (E_im : ℂ)
    val0 / gauss k (scaleCube k u) =
      Complex.exp (Complex.I * ((k * z₀.2 : ℝ) : ℂ)) *
        Complex.exp (polys.1.eval u + E_Φ) ∧
    val1 / gauss k (scaleCube k u) =
      (polys.2.2.1.eval u + E_W) * (val0 / gauss k (scaleCube k u)) := by
  intro u₀ s₀ polys E_W E_S E_W2 E_S2 E_im E_Φ
  set z := scaleCube k u
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hsqk_sq : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk_pos.le
  have hz1_eq : z.1 = uScaledCLM k u := by
    rw [uScaledCLM_apply]
    apply Complex.ext
    · simp only [z, scaleCube_def, uCoord_def, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, div_eq_inv_mul]
    · simp only [z, scaleCube_def, uCoord_def, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, div_eq_inv_mul]
  have hQ1_ev : polys.2.2.1.eval u = u₀ + A (uCoord u) := (nearPeakModelPolys_eval u₀ s₀ A u).1
  have hP2_ev := (nearPeakModelPolys_eval u₀ s₀ A u).2.1
  have hA_sc : (Real.sqrt k : ℂ) * A (uScaledCLM k u) = A (uCoord u) := by
    rw [uScaledCLM_apply, map_smul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hsqk_pos.ne', Complex.ofReal_one, one_mul]
  have hW_eq : (Real.sqrt k : ℂ) * (ψ z).1 = polys.2.2.1.eval u + E_W := by
    rw [hsplit, hz1_eq, hQ1_ev]
    calc (Real.sqrt k : ℂ) * (g (uScaledCLM k u) + z₀.1)
        = (Real.sqrt k : ℂ) * z₀.1 + (Real.sqrt k : ℂ) * A (uScaledCLM k u) +
          (Real.sqrt k : ℂ) * (g (uScaledCLM k u) - A (uScaledCLM k u)) := by ring
      _ = u₀ + A (uCoord u) + E_W := by rw [hA_sc]
  have hS_eq : Real.sqrt k * (ψ z).2 = s₀ + u 2 + E_S := by
    rw [hsplit, hz1_eq]
    have h1 : Real.sqrt k * (u 2 / Real.sqrt k) = u 2 := by field_simp [hsqk_pos.ne']
    change Real.sqrt k * (u 2 / Real.sqrt k + h (uScaledCLM k u) + z₀.2 -
      (1 / 2 : ℝ) * cpxOmega z₀.1 (g (uScaledCLM k u))) = _
    dsimp only [E_S, s₀]; linarith
  have hW_nsq : k * ((ψ z).1.re ^ 2 + (ψ z).1.im ^ 2) = ‖polys.2.2.1.eval u + E_W‖ ^ 2 := by
    have h1 : ‖(Real.sqrt k : ℂ) * (ψ z).1‖ ^ 2 = k * ((ψ z).1.re ^ 2 + (ψ z).1.im ^ 2) := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqk_pos,
        hsqk_sq, Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← h1, hW_eq]
  have hz1_nsq : k * (z.1.re ^ 2 + z.1.im ^ 2) = ‖uCoord u‖ ^ 2 := by
    have h1 : ‖uCoord u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only [uCoord_def]; ring
    rw [h1]; dsimp only [z, scaleCube_def]
    rw [div_pow, div_pow, hsqk_sq]; field_simp [hk_pos.ne']
  have hS_sq : k * (ψ z).2 ^ 2 = (s₀ + u 2 + E_S) ^ 2 := by rw [← hS_eq, mul_pow, hsqk_sq]
  have hz2_sq : k * z.2 ^ 2 = (u 2) ^ 2 := by
    dsimp only [z, scaleCube_def]; rw [div_pow, hsqk_sq]; field_simp [hk_pos.ne']
  have hω_split : k * cpxOmega z₀.1 (g (uScaledCLM k u)) =
      cpxOmega u₀ (A (uCoord u)) + cpxOmega u₀ E_W := by
    have h1 : (Real.sqrt k : ℂ) * g (uScaledCLM k u) = A (uCoord u) + E_W := by
      calc (Real.sqrt k : ℂ) * g (uScaledCLM k u)
          = (Real.sqrt k : ℂ) * A (uScaledCLM k u) +
            (Real.sqrt k : ℂ) * (g (uScaledCLM k u) - A (uScaledCLM k u)) := by ring
        _ = A (uCoord u) + E_W := by rw [hA_sc]
    have h2 : cpxOmega u₀ ((Real.sqrt k : ℂ) * g (uScaledCLM k u)) =
        k * cpxOmega z₀.1 (g (uScaledCLM k u)) := by
      have hmul_k : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk_pos.le
      have hc : ∀ (r : ℝ) (a b : ℂ), cpxOmega ((r : ℂ) * a) ((r : ℂ) * b) =
          (r * r) * cpxOmega a b := fun r a b ↦ by
        dsimp only [cpxOmega_def]
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero]
        ring
      rw [show u₀ = (Real.sqrt k : ℂ) * z₀.1 from rfl, hc, hmul_k]
    rw [← h2, h1, cpxOmega_add_right]
  have hdiff : (ψ z).2 - z.2 =
      h (uScaledCLM k u) + z₀.2 - (1 / 2 : ℝ) * cpxOmega z₀.1 (g (uScaledCLM k u)) := by
    rw [hsplit, hz1_eq]; ring
  have hkdiff : k * (ψ z).2 - k * z.2 =
      k * h (uScaledCLM k u) + k * z₀.2 -
      (1 / 2 : ℝ) * (cpxOmega u₀ (A (uCoord u)) + cpxOmega u₀ E_W) := by
    calc k * (ψ z).2 - k * z.2 = k * ((ψ z).2 - z.2) := by ring
      _ = k * (h (uScaledCLM k u) + z₀.2 -
            (1 / 2 : ℝ) * cpxOmega z₀.1 (g (uScaledCLM k u))) := by rw [hdiff]
      _ = k * h (uScaledCLM k u) + k * z₀.2 -
            (1 / 2 : ℝ) * (k * cpxOmega z₀.1 (g (uScaledCLM k u))) := by ring
      _ = k * h (uScaledCLM k u) + k * z₀.2 -
            (1 / 2 : ℝ) * (cpxOmega u₀ (A (uCoord u)) + cpxOmega u₀ E_W) := by rw [hω_split]
  have hphase_eq : gaussPhase k (ψ z) - gaussPhase k z =
      Complex.I * ((k * z₀.2 : ℝ) : ℂ) + polys.1.eval u + E_Φ := by
    have hP2_u : polys.1.eval u =
        Complex.I * ((-(1 / 2 : ℝ) * cpxOmega u₀ (A (uCoord u)) : ℝ) : ℂ) -
          (((1 / 4 : ℝ) * (‖polys.2.2.1.eval u‖ ^ 2 - ‖uCoord u‖ ^ 2) +
            (1 / 2 : ℝ) * ((s₀ + u 2) ^ 2 - (u 2) ^ 2) : ℝ) : ℂ) := by
      rw [hP2_ev, hQ1_ev]
    rw [hP2_u]
    exact nearPeak_phase_sub_eq hW_nsq hz1_nsq hS_sq hz2_sq hkdiff
  refine ⟨?_, ?_⟩
  · rw [hp0_eq]; dsimp only [gauss_def]
    rw [← Complex.exp_sub, hphase_eq, add_assoc, Complex.exp_add]
  · rw [hp1_eq, hp0_eq, mul_div_assoc, hW_eq]

/-- Uniform bounds on the near-peak quadratic model polynomials `P2`, `dP2`, `Q1`, `dQ1`
on `unitCube`. -/
private theorem nearPeak_modelPoly_bounds
    {u₀ : ℂ} {s₀ L cLip CTr : ℝ} {A : ℂ →L[ℝ] ℂ}
    (hc_lip : 0 < cLip) (hC_tr : 0 < CTr) (hL : 1 ≤ L)
    (hu₀_norm : ‖u₀‖ ≤ L / cLip) (hs₀_abs : |s₀| ≤ L / cLip) (hA_norm : ‖A‖ ≤ CTr) :
    let M_c : ℝ := 1 / cLip + 2 * CTr + 1
    let B : ℝ := M_c + CTr + 1
    let C_R : ℝ := 4 * M_c ^ 2 + 4
    let polys := nearPeakModelPolys u₀ s₀ A
    (∀ x ∈ unitCube, ‖u₀ + A (uCoord x)‖ ≤ M_c * L) ∧
    (∀ x ∈ unitCube, ‖polys.1.eval x‖ ≤ C_R * L ^ 2 ∧ (polys.1.eval x).re ≤ 1) ∧
    (∀ x : Fin 3 → ℝ, ‖polys.2.2.2.eval x‖ ≤ B) ∧
    (∀ x ∈ unitCube, ‖polys.2.1.eval x‖ ≤ 3 * B ^ 2 * L) := by
  intro M_c B C_R polys
  set P2 := polys.1
  set dP2 := polys.2.1
  set Q1 := polys.2.2.1
  set dQ1 := polys.2.2.2
  have hL_pos : 0 < L := by linarith
  have hMc_ge : 1 ≤ M_c := by
    dsimp only [M_c]; linarith [div_pos one_pos hc_lip]
  have hB_ge : 1 ≤ B := by dsimp only [B]; linarith
  have h1_le_L2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hA_M : ‖u₀‖ ≤ M_c * L ∧ |s₀| ≤ M_c * L := by
    have h1 : L / cLip ≤ M_c * L := by
      have : 1 / cLip ≤ M_c := by dsimp only [M_c]; linarith
      calc L / cLip = (1 / cLip) * L := by ring
        _ ≤ M_c * L := mul_le_mul_of_nonneg_right this hL_pos.le
    exact ⟨hu₀_norm.trans h1, hs₀_abs.trans h1⟩
  have hWlin_bound : ∀ x ∈ unitCube, ‖u₀ + A (uCoord x)‖ ≤ M_c * L := by
    intro x hx
    have hAu : ‖A (uCoord x)‖ ≤ 2 * CTr := by
      calc ‖A (uCoord x)‖ ≤ ‖A‖ * ‖uCoord x‖ := A.le_opNorm _
        _ ≤ CTr * 2 := mul_le_mul hA_norm (norm_uCoord_le hx) (norm_nonneg _) hC_tr.le
        _ = 2 * CTr := mul_comm _ _
    have hsum : L / cLip + 2 * CTr ≤ M_c * L := by
      have h1 : 2 * CTr ≤ 2 * CTr * L :=
        (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hL (by linarith))
      have h2 : M_c * L = L / cLip + 2 * CTr * L + L := by dsimp only [M_c]; ring
      linarith
    exact (norm_add_le _ _).trans (by linarith)
  have hP2_bound : ∀ x ∈ unitCube, ‖P2.eval x‖ ≤ C_R * L ^ 2 ∧ (P2.eval x).re ≤ 1 := by
    intro x hx
    obtain ⟨_, hP2_ev, _, _, _, _⟩ := nearPeakModelPolys_eval u₀ s₀ A x
    have hAu : ‖A (uCoord x)‖ ≤ 2 * CTr := by
      calc ‖A (uCoord x)‖ ≤ ‖A‖ * ‖uCoord x‖ := A.le_opNorm _
        _ ≤ CTr * 2 := mul_le_mul hA_norm (norm_uCoord_le hx) (norm_nonneg _) hC_tr.le
        _ = 2 * CTr := mul_comm _ _
    have hW := hWlin_bound x hx
    have hre_eq : (P2.eval x).re =
        -((1 / 4 : ℝ) * (‖u₀ + A (uCoord x)‖ ^ 2 - ‖uCoord x‖ ^ 2) +
          (1 / 2 : ℝ) * ((s₀ + x 2) ^ 2 - (x 2) ^ 2)) := by
      change ((nearPeakModelPolys u₀ s₀ A).1.eval x).re = _
      rw [hP2_ev]
      simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, zero_sub]
    have him_eq : (P2.eval x).im = -(1 / 2 : ℝ) * cpxOmega u₀ (A (uCoord x)) := by
      change ((nearPeakModelPolys u₀ s₀ A).1.eval x).im = _
      rw [hP2_ev]
      simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, one_mul, mul_zero, zero_add, sub_zero]
    have hx_sq : ∀ i : Fin 3, (x i) ^ 2 ≤ 1 := fun i ↦ by
      rw [← sq_abs (x i)]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hx i) 2).trans_eq (one_pow 2)
    have hu2 : ‖uCoord x‖ ^ 2 ≤ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only [uCoord_def]
      linarith [hx_sq 0, hx_sq 1, show x 0 * x 0 = (x 0) ^ 2 by ring,
        show x 1 * x 1 = (x 1) ^ 2 by ring]
    have hs2 : (x 2) ^ 2 ≤ 1 := hx_sq 2
    have hre_le1 : (P2.eval x).re ≤ 1 := by
      rw [hre_eq]
      linarith [sq_nonneg ‖u₀ + A (uCoord x)‖, sq_nonneg (s₀ + x 2)]
    have hre_abs : |(P2.eval x).re| ≤ 2 * M_c ^ 2 * L ^ 2 + 2 := by
      rw [hre_eq, abs_neg]
      have h1 : ‖u₀ + A (uCoord x)‖ ^ 2 ≤ M_c ^ 2 * L ^ 2 := by
        calc _ ≤ (M_c * L) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hW 2
          _ = M_c ^ 2 * L ^ 2 := mul_pow _ _ _
      have h2 : (s₀ + x 2) ^ 2 ≤ 2 * M_c ^ 2 * L ^ 2 + 2 := by
        have hs0 : s₀ ^ 2 ≤ M_c ^ 2 * L ^ 2 := by
          rw [← sq_abs s₀]
          calc |s₀| ^ 2 ≤ (M_c * L) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hA_M.2 2
            _ = M_c ^ 2 * L ^ 2 := mul_pow _ _ _
        have h2sq : (s₀ + x 2) ^ 2 + (s₀ - x 2) ^ 2 = 2 * s₀ ^ 2 + 2 * (x 2) ^ 2 := by ring
        linarith [sq_nonneg (s₀ - x 2)]
      rw [abs_le]
      constructor <;> linarith [sq_nonneg ‖u₀ + A (uCoord x)‖, sq_nonneg (s₀ + x 2),
        sq_nonneg ‖uCoord x‖, sq_nonneg (x 2), mul_nonneg (sq_nonneg M_c) (sq_nonneg L)]
    have him_abs : |(P2.eval x).im| ≤ M_c ^ 2 * L ^ 2 := by
      rw [him_eq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hω := abs_cpxOmega_le u₀ (A (uCoord x))
      have hAuL : ‖A (uCoord x)‖ ≤ M_c * L := by
        have h1 : 2 * CTr ≤ 2 * CTr * L :=
          (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left hL (by linarith))
        have h2 : M_c * L = L / cLip + 2 * CTr * L + L := by dsimp only [M_c]; ring
        have h3 : 0 ≤ L / cLip := div_nonneg hL_pos.le hc_lip.le
        linarith
      have hprod : ‖u₀‖ * ‖A (uCoord x)‖ ≤ (M_c * L) * (M_c * L) :=
        mul_le_mul hA_M.1 hAuL (norm_nonneg _) (mul_nonneg (by linarith) hL_pos.le)
      have hsq : (M_c * L) * (M_c * L) = M_c ^ 2 * L ^ 2 := by ring
      linarith
    have hnorm_le : ‖P2.eval x‖ ≤ C_R * L ^ 2 := by
      have hle : ‖P2.eval x‖ ≤ |(P2.eval x).re| + |(P2.eval x).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      have hCR_eq : C_R * L ^ 2 = 4 * M_c ^ 2 * L ^ 2 + 4 * L ^ 2 := by dsimp only [C_R]; ring
      linarith [mul_nonneg (sq_nonneg M_c) (sq_nonneg L)]
    exact ⟨hnorm_le, hre_le1⟩
  have ha1_le : ‖A 1‖ ≤ CTr := by
    simpa using (A.le_opNorm 1).trans (by rw [norm_one, mul_one]; exact hA_norm)
  have ha2_le : ‖A Complex.I‖ ≤ CTr := by
    simpa using (A.le_opNorm Complex.I).trans (by rw [Complex.norm_I, mul_one]; exact hA_norm)
  have hdQ1_bound : ∀ x : Fin 3 → ℝ, ‖dQ1.eval x‖ ≤ B := fun x ↦ by
    rw [show dQ1.eval x = (1 / 2 : ℂ) * (A 1 - Complex.I * A Complex.I) from CpxPoly.eval_const _ _,
      norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
    have hsub : ‖A 1 - Complex.I * A Complex.I‖ ≤ 2 * CTr := by
      calc _ ≤ ‖A 1‖ + ‖Complex.I * A Complex.I‖ := norm_sub_le _ _
        _ = ‖A 1‖ + ‖A Complex.I‖ := by rw [norm_mul, Complex.norm_I, one_mul]
        _ ≤ 2 * CTr := by linarith
    dsimp only [B]; linarith
  have hdP2_bound : ∀ x ∈ unitCube, ‖dP2.eval x‖ ≤ 3 * B ^ 2 * L := by
    intro x hx
    obtain ⟨hQ1_ev, _, _, _, _, _⟩ := nearPeakModelPolys_eval u₀ s₀ A x
    have hW := hWlin_bound x hx
    have hWre_eq : MvPolynomial.eval x Q1.re = (u₀ + A (uCoord x)).re := by
      rw [← hQ1_ev]; rfl
    have hWim_eq : MvPolynomial.eval x Q1.im = (u₀ + A (uCoord x)).im := by
      rw [← hQ1_ev]; rfl
    have hcomp : ∀ (a : ℂ) (xi : ℝ), ‖a‖ ≤ CTr → |xi| ≤ 1 →
        ‖(⟨-(1 / 2 : ℝ) * (a.re * (u₀ + A (uCoord x)).re + a.im * (u₀ + A (uCoord x)).im - xi),
          -(1 / 2 : ℝ) * cpxOmega u₀ a⟩ : ℂ)‖ ≤ 3 * B ^ 2 * L := by
      intro a xi ha hxi
      have hre_a : |a.re| ≤ CTr := (Complex.abs_re_le_norm a).trans ha
      have him_a : |a.im| ≤ CTr := (Complex.abs_im_le_norm a).trans ha
      have hre_W : |(u₀ + A (uCoord x)).re| ≤ M_c * L := (Complex.abs_re_le_norm _).trans hW
      have him_W : |(u₀ + A (uCoord x)).im| ≤ M_c * L := (Complex.abs_im_le_norm _).trans hW
      have h1 : |a.re * (u₀ + A (uCoord x)).re| ≤ CTr * (M_c * L) := by
        rw [abs_mul]; exact mul_le_mul hre_a hre_W (abs_nonneg _) hC_tr.le
      have h2 : |a.im * (u₀ + A (uCoord x)).im| ≤ CTr * (M_c * L) := by
        rw [abs_mul]; exact mul_le_mul him_a him_W (abs_nonneg _) hC_tr.le
      have hre_b : |-(1 / 2 : ℝ) *
          (a.re * (u₀ + A (uCoord x)).re + a.im * (u₀ + A (uCoord x)).im - xi)| ≤
          CTr * M_c * L + 1 := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have htri : |a.re * (u₀ + A (uCoord x)).re + a.im * (u₀ + A (uCoord x)).im - xi| ≤
            |a.re * (u₀ + A (uCoord x)).re| + |a.im * (u₀ + A (uCoord x)).im| + |xi| := by
          calc _ ≤ |a.re * (u₀ + A (uCoord x)).re + a.im * (u₀ + A (uCoord x)).im| + |xi| :=
                abs_sub _ _
            _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
        linarith
      have him_b : |-(1 / 2 : ℝ) * cpxOmega u₀ a| ≤ M_c * CTr * L := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hω := abs_cpxOmega_le u₀ a
        have hprod : ‖u₀‖ * ‖a‖ ≤ (M_c * L) * CTr :=
          mul_le_mul hA_M.1 ha (norm_nonneg _) (mul_nonneg (by linarith) hL_pos.le)
        linarith
      have hle : ‖(⟨-(1 / 2 : ℝ) *
            (a.re * (u₀ + A (uCoord x)).re + a.im * (u₀ + A (uCoord x)).im - xi),
          -(1 / 2 : ℝ) * cpxOmega u₀ a⟩ : ℂ)‖ ≤
          |-(1 / 2 : ℝ) * (a.re * (u₀ + A (uCoord x)).re + a.im * (u₀ + A (uCoord x)).im - xi)| +
          |-(1 / 2 : ℝ) * cpxOmega u₀ a| := Complex.norm_le_abs_re_add_abs_im _
      have hBM : CTr * M_c ≤ B ^ 2 := by
        have h1 : CTr ≤ B := by dsimp only [B]; linarith
        have h2 : M_c ≤ B := by dsimp only [B]; linarith
        exact (mul_le_mul h1 h2 (by linarith) (by linarith)).trans_eq (sq B).symm
      have h1B : 1 ≤ B ^ 2 * L := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB_ge) hL
      have hBML : CTr * M_c * L ≤ B ^ 2 * L := mul_le_mul_of_nonneg_right hBM hL_pos.le
      linarith
    have hdP2_eq : dP2.eval x = (1 / 2 : ℂ) *
        ((⟨-(1 / 2 : ℝ) * ((A 1).re * (u₀ + A (uCoord x)).re +
            (A 1).im * (u₀ + A (uCoord x)).im - x 0),
          -(1 / 2 : ℝ) * cpxOmega u₀ (A 1)⟩ : ℂ) -
        Complex.I * (⟨-(1 / 2 : ℝ) * ((A Complex.I).re * (u₀ + A (uCoord x)).re +
            (A Complex.I).im * (u₀ + A (uCoord x)).im - x 1),
          -(1 / 2 : ℝ) * cpxOmega u₀ (A Complex.I)⟩ : ℂ)) := by
      have h0 : MvPolynomial.eval x (MvPolynomial.C u₀.re +
          MvPolynomial.C (A 1).re * MvPolynomial.X 0 +
          MvPolynomial.C (A Complex.I).re * MvPolynomial.X 1) = (u₀ + A (uCoord x)).re := hWre_eq
      have h1 : MvPolynomial.eval x (MvPolynomial.C u₀.im +
          MvPolynomial.C (A 1).im * MvPolynomial.X 0 +
          MvPolynomial.C (A Complex.I).im * MvPolynomial.X 1) = (u₀ + A (uCoord x)).im := hWim_eq
      have h_ev : dP2.eval x = (1 / 2 : ℂ) *
          ((CpxPoly.mk
            (MvPolynomial.C (-(1 / 2 : ℝ)) * (MvPolynomial.C (A 1).re *
              (MvPolynomial.C u₀.re + MvPolynomial.C (A 1).re * MvPolynomial.X 0 +
                MvPolynomial.C (A Complex.I).re * MvPolynomial.X 1) +
              MvPolynomial.C (A 1).im *
              (MvPolynomial.C u₀.im + MvPolynomial.C (A 1).im * MvPolynomial.X 0 +
                MvPolynomial.C (A Complex.I).im * MvPolynomial.X 1) - MvPolynomial.X 0))
            (MvPolynomial.C (-(1 / 2 : ℝ) * cpxOmega u₀ (A 1)))).eval x -
          Complex.I * (CpxPoly.mk
            (MvPolynomial.C (-(1 / 2 : ℝ)) * (MvPolynomial.C (A Complex.I).re *
              (MvPolynomial.C u₀.re + MvPolynomial.C (A 1).re * MvPolynomial.X 0 +
                MvPolynomial.C (A Complex.I).re * MvPolynomial.X 1) +
              MvPolynomial.C (A Complex.I).im *
              (MvPolynomial.C u₀.im + MvPolynomial.C (A 1).im * MvPolynomial.X 0 +
                MvPolynomial.C (A Complex.I).im * MvPolynomial.X 1) - MvPolynomial.X 1))
            (MvPolynomial.C (-(1 / 2 : ℝ) * cpxOmega u₀ (A Complex.I)))).eval x) := by
        rw [show dP2 = CpxPoly.smul (1 / 2 : ℂ) (CpxPoly.sub _ (CpxPoly.smul Complex.I _)) from rfl,
          CpxPoly.eval_smul, CpxPoly.eval_sub, CpxPoly.eval_smul]
      rw [h_ev]
      congr 1; congr 1
      · apply Complex.ext
        · simp only [CpxPoly.eval_def, map_mul, map_sub, map_add, MvPolynomial.eval_C,
            MvPolynomial.eval_X, h0, h1]
        · simp [CpxPoly.eval_def]
      · congr 1
        apply Complex.ext
        · simp only [CpxPoly.eval_def, map_mul, map_sub, map_add, MvPolynomial.eval_C,
            MvPolynomial.eval_X, h0, h1]
        · simp [CpxPoly.eval_def]
    rw [hdP2_eq, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by simp]
    have htri := norm_sub_le
      (⟨-(1 / 2 : ℝ) * ((A 1).re * (u₀ + A (uCoord x)).re +
          (A 1).im * (u₀ + A (uCoord x)).im - x 0),
        -(1 / 2 : ℝ) * cpxOmega u₀ (A 1)⟩ : ℂ)
      (Complex.I * (⟨-(1 / 2 : ℝ) * ((A Complex.I).re * (u₀ + A (uCoord x)).re +
          (A Complex.I).im * (u₀ + A (uCoord x)).im - x 1),
        -(1 / 2 : ℝ) * cpxOmega u₀ (A Complex.I)⟩ : ℂ))
    rw [norm_mul, Complex.norm_I, one_mul] at htri
    have hb0 := hcomp (A 1) (x 0) ha1_le (hx 0)
    have hb1 := hcomp (A Complex.I) (x 1) ha2_le (hx 1)
    linarith
  exact ⟨hWlin_bound, hP2_bound, hdQ1_bound, hdP2_bound⟩

/-- Geometric membership and peak-cutoff localization on `B_u = {u | ∀ i, |u i| < 2}`:
for `u ∈ B_u`, `z = scaleCube k u` lies in `ball 0 U.rTr`, `y = (U.chart q).symm z` lies in
`(U.chart p).source`, and `eucSq (U.chart p y) ≤ peakRadius U ^ 2 / 4`. -/
private theorem nearPeak_eucSq_le
    {L k : ℝ} {q p : Y} (hL : 1 ≤ L) (hk : 1 ≤ k)
    (hk_small : (L + 4 * U.CLip + 4) / Real.sqrt k <
      min (U.rTr / 2) (min (U.δTr / 2) (U.cLip * peakRadius U / 4)))
    (hqp : U.distY q p < L / Real.sqrt k) (hqp_tr : U.distY q p < U.δTr)
    {u : Fin 3 → ℝ} (hu : ∀ i : Fin 3, |u i| < 2) :
    scaleCube k u ∈ Metric.ball (0 : ℂ × ℝ) U.rTr ∧
    (U.chart q).symm (scaleCube k u) ∈ (U.chart p).source ∧
    eucSq (U.chart p ((U.chart q).symm (scaleCube k u))) ≤ peakRadius U ^ 2 / 4 := by
  have hk_pos : 0 < k := by linarith
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  set z := scaleCube k u
  set y := (U.chart q).symm z
  have hz_norm : ‖z‖ ≤ 4 / Real.sqrt k := by
    have h0 := hu 0; have h1 := hu 1; have h2 := hu 2
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have hsq : ‖z.1‖ ^ 2 ≤ (4 / Real.sqrt k) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; dsimp only [z, scaleCube_def]
        rw [← sq, ← sq, div_pow, div_pow, div_pow, Real.sq_sqrt hk_pos.le]
        have h0sq : (u 0) ^ 2 ≤ 4 := by
          rw [← sq_abs (u 0)]
          exact (pow_le_pow_left₀ (abs_nonneg _) h0.le 2).trans_eq (by norm_num)
        have h1sq : (u 1) ^ 2 ≤ 4 := by
          rw [← sq_abs (u 1)]
          exact (pow_le_pow_left₀ (abs_nonneg _) h1.le 2).trans_eq (by norm_num)
        have h4 : (4 : ℝ) ^ 2 = 16 := by norm_num
        rw [h4, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
      exact le_of_sq_le_sq hsq (div_nonneg (by norm_num) hsqk_pos.le)
    · dsimp only [z, scaleCube_def]; rw [Real.norm_eq_abs, abs_div, abs_of_pos hsqk_pos]
      exact div_le_div_of_nonneg_right (by linarith) hsqk_pos.le
  have h4lt : 4 / Real.sqrt k < U.rTr / 2 := by
    have h1 : 4 / Real.sqrt k < (L + 4 * U.CLip + 4) / Real.sqrt k :=
      div_lt_div_of_pos_right (by linarith [U.CLip_pos]) hsqk_pos
    exact h1.trans (hk_small.trans_le (min_le_left _ _))
  have hz_tr : z ∈ Metric.ball (0 : ℂ × ℝ) U.rTr := by
    rw [mem_ball_zero_iff]; linarith [U.rTr_pos]
  have hz_cl : z ∈ Metric.closedBall (0 : ℂ × ℝ) U.rTr := Metric.ball_subset_closedBall hz_tr
  have hmp := U.trans_mapsTo q p hqp_tr z hz_cl
  have hdist_yp : U.distY y p < U.cLip * peakRadius U / 4 := by
    have hq0 : (U.chart q).symm 0 = q := by
      have h1 := (U.chart q).toPartialEquiv.left_inv (U.mem_source q)
      rwa [U.chart_self q] at h1
    have hz_r0 : z ∈ Metric.closedBall (0 : ℂ × ℝ) U.r₀ :=
      Metric.closedBall_subset_closedBall (by linarith [U.rTr_le, U.r₀_pos]) hz_cl
    have hdist_yq : U.distY y q ≤ U.CLip * (4 / Real.sqrt k) := by
      have hdl := U.dist_le_of_mem_closedBall q z hz_r0 0 (mem_closedBall_self U.r₀_pos.le)
      rw [hq0, sub_zero] at hdl
      exact hdl.trans (mul_le_mul_of_nonneg_left hz_norm U.CLip_pos.le)
    have htri : U.distY y p ≤ U.distY y q + U.distY q p := by
      dsimp only [UniformContactAtlas.distY_def]
      have := norm_add_le (U.emb y - U.emb q) (U.emb q - U.emb p)
      simpa [sub_add_sub_cancel] using this
    have hsum : U.CLip * (4 / Real.sqrt k) + L / Real.sqrt k <
        (L + 4 * U.CLip + 4) / Real.sqrt k := by
      have : U.CLip * (4 / Real.sqrt k) + L / Real.sqrt k =
          (L + 4 * U.CLip) / Real.sqrt k := by ring
      rw [this]
      exact div_lt_div_of_pos_right (by linarith) hsqk_pos
    exact (htri.trans (add_le_add hdist_yq hqp.le)).trans_lt
      (hsum.trans (hk_small.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  have heuc_le : eucSq (U.chart p y) ≤ peakRadius U ^ 2 / 4 := by
    have hp0 : (U.chart p).symm 0 = p := by
      have h1 := (U.chart p).toPartialEquiv.left_inv (U.mem_source p)
      rwa [U.chart_self p] at h1
    have hpy_cl : U.chart p y ∈ Metric.closedBall (0 : ℂ × ℝ) U.r₀ :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [U.r₀_pos]) hmp.2)
    have hlip := U.le_dist_of_mem_closedBall p (U.chart p y) hpy_cl 0
      (mem_closedBall_self U.r₀_pos.le)
    have hmy : y ∈ (U.chart p).source := hmp.1
    have hinv : (U.chart p).symm (U.chart p y) = y := (U.chart p).toPartialEquiv.left_inv hmy
    rw [hinv, hp0, sub_zero] at hlip
    dsimp only [UniformContactAtlas.distY_def] at hdist_yp
    have hnorm_py : ‖U.chart p y‖ < peakRadius U / 4 := by
      have h1 : U.cLip * ‖U.chart p y‖ < U.cLip * (peakRadius U / 4) := by linarith
      exact (mul_lt_mul_iff_right₀ U.cLip_pos).mp h1
    have h1 : ‖(U.chart p y).1‖ ≤ peakRadius U / 4 := (norm_fst_le _).trans hnorm_py.le
    have h2 : |(U.chart p y).2| ≤ peakRadius U / 4 := by
      simpa [Real.norm_eq_abs] using (norm_snd_le _).trans hnorm_py.le
    dsimp only [eucSq_def]
    have hsq1 : (U.chart p y).1.re ^ 2 + (U.chart p y).1.im ^ 2 ≤ (peakRadius U / 4) ^ 2 := by
      have : (U.chart p y).1.re ^ 2 + (U.chart p y).1.im ^ 2 = ‖(U.chart p y).1‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [this]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq2 : (U.chart p y).2 ^ 2 ≤ (peakRadius U / 4) ^ 2 := by
      rw [← sq_abs (U.chart p y).2]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have hR2 : (peakRadius U / 4) ^ 2 + (peakRadius U / 4) ^ 2 = peakRadius U ^ 2 / 8 := by ring
    linarith [sq_nonneg (peakRadius U)]
  exact ⟨hz_tr, hmp.1, heuc_le⟩

/-- Monotonicity comparing scalar error combinations `a B³ L² E_0 + b B³ L² T` to the final
uniform error `err`. -/
private theorem nearPeak_err_mono {C_e B L sqk C_R a b : ℝ} {n : ℕ}
    (hCe : 0 < C_e) (hB : 0 ≤ B ^ 3) (hL : 0 < L) (hsqk : 0 < sqk)
    (ha : a ≤ 400) (hb : b ≤ 20) :
    a * B ^ 3 * L ^ 2 * (C_e * L ^ 2 / sqk) +
      b * B ^ 3 * L ^ 2 * (2 * Real.exp (2 * C_R * L ^ 2) / (2 : ℝ) ^ n) ≤
      (400 * C_e * B ^ 3) * L ^ 4 / sqk +
        (40 * B ^ 3) * L ^ 2 * Real.exp (2 * C_R * L ^ 2) / (2 : ℝ) ^ n := by
  have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ n := pow_nonneg (by norm_num) n
  have hL4 : 0 ≤ L ^ 4 / sqk := div_nonneg (pow_nonneg hL.le 4) hsqk.le
  have hT2 : 0 ≤ L ^ 2 * Real.exp (2 * C_R * L ^ 2) / (2 : ℝ) ^ n :=
    div_nonneg (mul_nonneg (sq_nonneg L) (Real.exp_pos _).le) h2n
  have h1 : a * B ^ 3 * L ^ 2 * (C_e * L ^ 2 / sqk) ≤ (400 * C_e * B ^ 3) * L ^ 4 / sqk := by
    have hl : a * B ^ 3 * L ^ 2 * (C_e * L ^ 2 / sqk) = (a * C_e * B ^ 3) * (L ^ 4 / sqk) := by
      ring
    have hr : (400 * C_e * B ^ 3) * L ^ 4 / sqk = (400 * C_e * B ^ 3) * (L ^ 4 / sqk) := by ring
    rw [hl, hr]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hCe.le) hB) hL4
  have h2 : b * B ^ 3 * L ^ 2 * (2 * Real.exp (2 * C_R * L ^ 2) / (2 : ℝ) ^ n) ≤
      (40 * B ^ 3) * L ^ 2 * Real.exp (2 * C_R * L ^ 2) / (2 : ℝ) ^ n := by
    have hl : b * B ^ 3 * L ^ 2 * (2 * Real.exp (2 * C_R * L ^ 2) / (2 : ℝ) ^ n) =
        (2 * b * B ^ 3) * (L ^ 2 * Real.exp (2 * C_R * L ^ 2) / (2 : ℝ) ^ n) := by ring
    have hr : (40 * B ^ 3) * L ^ 2 * Real.exp (2 * C_R * L ^ 2) / (2 : ℝ) ^ n =
        (40 * B ^ 3) * (L ^ 2 * Real.exp (2 * C_R * L ^ 2) / (2 : ℝ) ^ n) := by ring
    rw [hl, hr]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hB) hT2
  linarith

/-- Uniform single-peak polynomial approximation for `jetMap (scaledQuot U k q (peak_j U k p))`
on `unitCube` whenever `U.distY q p < L / √k`. -/
theorem exists_near_peak_poly_approx :
    ∃ (C_R C_k C_t : ℝ), 0 < C_R ∧ 0 < C_k ∧ 0 < C_t ∧
      ∀ {L k : ℝ}, 1 ≤ L → 1 ≤ k →
        (L + 4 * U.CLip + 4) / Real.sqrt k <
          min (U.rTr / 2) (min (U.δTr / 2) (U.cLip * peakRadius U / 4)) →
        C_k * L ^ 4 / Real.sqrt k ≤ 1 →
        ∀ {q p : Y}, U.distY q p < L / Real.sqrt k →
        ∀ {n : ℕ}, 2 * (C_R * L ^ 2) ≤ (n : ℝ) →
        ∃ (P0_1 P0_2 P1_1 P1_2 : CpxPoly),
          P0_1.deg ≤ 2 * n + 3 ∧ P0_2.deg ≤ 2 * n + 3 ∧
          P1_1.deg ≤ 2 * n + 3 ∧ P1_2.deg ≤ 2 * n + 3 ∧
          ∀ x ∈ unitCube,
            let err := C_k * L ^ 4 / Real.sqrt k +
              C_t * L ^ 2 * Real.exp (2 * C_R * L ^ 2) / (2 : ℝ) ^ n
            ‖(jetMap (scaledQuot U k q (peak0 U k p)) x).1 - P0_1.eval x‖ ≤ err ∧
            ‖(jetMap (scaledQuot U k q (peak0 U k p)) x).2 - P0_2.eval x‖ ≤ err ∧
            ‖(jetMap (scaledQuot U k q (peak1 U k p)) x).1 - P1_1.eval x‖ ≤ err ∧
            ‖(jetMap (scaledQuot U k q (peak1 U k p)) x).2 - P1_2.eval x‖ ≤ err := by
  set M_c : ℝ := 1 / U.cLip + 2 * U.CTr + 1
  set B : ℝ := M_c + U.CTr + 1
  set C_h : ℝ := (2 * U.CTr + U.M₂ * U.rTr) * U.M₂
  set C_R : ℝ := 4 * M_c ^ 2 + 4
  set C_e : ℝ := 64 * (C_h + U.M₂ + U.M₂ ^ 2 + U.M₂ * U.rTr + 1) * B ^ 3
  set C_k : ℝ := 400 * C_e * B ^ 3
  set C_t : ℝ := 40 * B ^ 3
  have hMc_ge : 1 ≤ M_c := by
    dsimp only [M_c]; linarith [div_pos one_pos U.cLip_pos, U.CTr_pos]
  have hB_ge : 1 ≤ B := by dsimp only [B]; linarith [U.CTr_pos]
  have hCh_nn : 0 ≤ C_h :=
    mul_nonneg (by linarith [U.CTr_pos, mul_nonneg U.M₂_nonneg U.rTr_pos.le]) U.M₂_nonneg
  have hCR_pos : 0 < C_R := by positivity
  have hCe_pos : 0 < C_e := by
    have := U.M₂_nonneg; have := U.rTr_pos; positivity
  have hCk_pos : 0 < C_k := by positivity
  have hCt_pos : 0 < C_t := by positivity
  refine ⟨C_R, C_k, C_t, hCR_pos, hCk_pos, hCt_pos, ?_⟩
  intro L k hL hk hk_small hCk_le1 q p hqp n hn
  have hk_pos : 0 < k := by linarith
  have hsqk_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hsqk_ge1 : 1 ≤ Real.sqrt k := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hk
  have hL_pos : 0 < L := by linarith
  have hL_le_L2 : L ≤ L ^ 2 := by simpa using pow_le_pow_right₀ hL (show 1 ≤ 2 by omega)
  have hL2_le_L3 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL (show 2 ≤ 3 by omega)
  have h1_le_L2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hL2_le_L4 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL (show 2 ≤ 4 by omega)
  have h1_le_L3 : 1 ≤ L ^ 3 := one_le_pow₀ hL
  have hqp_tr : U.distY q p < U.δTr := by
    have h1 : L / Real.sqrt k < (L + 4 * U.CLip + 4) / Real.sqrt k :=
      div_lt_div_of_pos_right (by linarith [U.CLip_pos]) hsqk_pos
    have h2 : (L + 4 * U.CLip + 4) / Real.sqrt k < U.δTr / 2 :=
      hk_small.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    linarith [U.δTr_pos]
  have hqp_lip : U.distY q p < U.δLip := hqp_tr.trans_le U.δTr_le
  have hq_src : q ∈ (U.chart p).source ∧ U.chart p q ∈ Metric.ball (0 : ℂ × ℝ) (U.r₀ / 2) := by
    have hsym : U.distY p q < U.δLip := by
      have : U.distY p q = U.distY q p := by
        dsimp only [UniformContactAtlas.distY_def]; exact norm_sub_rev _ _
      rwa [this]
    exact U.mem_source_of_dist_lt p q hsym
  -- Transition decomposition `ψ = chart p ∘ (chart q).symm`
  obtain ⟨hψ_split, hg0, hh0, hA_norm, hg_cd, hh_cd, hDg_sub, hg_sub, hDh_b, hh_b⟩ :=
    strictContact_transition_decomp U hqp_tr
  set ψ := fun z ↦ U.chart p ((U.chart q).symm z)
  set z₀ := U.chart p q
  set g : ℂ → ℂ := fun w ↦ (ψ (w, 0)).1 - z₀.1
  set h : ℂ → ℝ := fun w ↦ (ψ (w, 0)).2 - z₀.2 + (1 / 2 : ℝ) * cpxOmega z₀.1 (ψ (w, 0)).1
  set A : ℂ →L[ℝ] ℂ := fderiv ℝ g 0
  have hz₀_norm : ‖z₀‖ ≤ (L / U.cLip) / Real.sqrt k := by
    have hp0 : (U.chart p).symm 0 = p := by
      have h1 := (U.chart p).toPartialEquiv.left_inv (U.mem_source p)
      rwa [U.chart_self p] at h1
    have hq_li : (U.chart p).symm z₀ = q := (U.chart p).toPartialEquiv.left_inv hq_src.1
    have hz₀_cl : z₀ ∈ Metric.closedBall (0 : ℂ × ℝ) U.r₀ :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [U.r₀_pos]) hq_src.2)
    have h0_cl : (0 : ℂ × ℝ) ∈ Metric.closedBall (0 : ℂ × ℝ) U.r₀ :=
      mem_closedBall_self U.r₀_pos.le
    have hlip := U.le_dist_of_mem_closedBall p z₀ hz₀_cl 0 h0_cl
    rw [hq_li, hp0, sub_zero] at hlip
    have hle : U.cLip * ‖z₀‖ ≤ L / Real.sqrt k := hlip.trans hqp.le
    have hdiv := (le_div_iff₀' U.cLip_pos).mpr hle
    rwa [div_div, mul_comm, ← div_div] at hdiv
  set u₀ : ℂ := (Real.sqrt k : ℂ) * z₀.1
  set s₀ : ℝ := Real.sqrt k * z₀.2
  have hu₀_norm : ‖u₀‖ ≤ L / U.cLip := by
    dsimp only [u₀]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqk_pos]
    have h1 : ‖z₀.1‖ ≤ (L / U.cLip) / Real.sqrt k := (norm_fst_le z₀).trans hz₀_norm
    calc Real.sqrt k * ‖z₀.1‖ ≤ Real.sqrt k * ((L / U.cLip) / Real.sqrt k) :=
          mul_le_mul_of_nonneg_left h1 hsqk_pos.le
      _ = L / U.cLip := by field_simp [hsqk_pos.ne']
  have hs₀_abs : |s₀| ≤ L / U.cLip := by
    dsimp only [s₀]
    rw [abs_mul, abs_of_pos hsqk_pos]
    have h1 : |z₀.2| ≤ (L / U.cLip) / Real.sqrt k := by
      simpa [Real.norm_eq_abs] using (norm_snd_le z₀).trans hz₀_norm
    calc Real.sqrt k * |z₀.2| ≤ Real.sqrt k * ((L / U.cLip) / Real.sqrt k) :=
          mul_le_mul_of_nonneg_left h1 hsqk_pos.le
      _ = L / U.cLip := by field_simp [hsqk_pos.ne']
  -- Build polynomials from `nearPeakModelPolys u₀ s₀ A`
  set polys := nearPeakModelPolys u₀ s₀ A
  set P2 := polys.1
  set dP2 := polys.2.1
  set Q1 := polys.2.2.1
  set dQ1 := polys.2.2.2
  obtain ⟨hdeg_P2, hdeg_dP2, hdeg_Q1, hdeg_dQ1⟩ := nearPeakModelPolys_deg u₀ s₀ A
  set c₀ : ℂ := Complex.exp (Complex.I * ((k * z₀.2 : ℝ) : ℂ))
  have hc₀_norm : ‖c₀‖ = 1 := by
    dsimp only [c₀]; rw [Complex.norm_exp]; simp
  set U_poly : CpxPoly := ⟨MvPolynomial.X 0, MvPolynomial.X 1⟩
  have hU_eval : ∀ x : Fin 3 → ℝ, U_poly.eval x = uCoord x := fun x ↦ by
    apply Complex.ext <;> simp [U_poly, CpxPoly.eval_def, uCoord_def]
  have hU_deg : U_poly.deg ≤ 1 := by
    simp [U_poly, CpxPoly.deg_def, MvPolynomial.totalDegree_X]
  set E_poly : CpxPoly := P2.expTaylor n
  have hE_deg : E_poly.deg ≤ 2 * n := by
    calc E_poly.deg ≤ n * P2.deg := CpxPoly.deg_expTaylor P2 n
      _ ≤ n * 2 := Nat.mul_le_mul_left n hdeg_P2
      _ = 2 * n := mul_comm _ _
  set H0_poly : CpxPoly := E_poly.smul c₀
  set D0_poly : CpxPoly := (dP2.mul E_poly).smul c₀
  set P0_1 : CpxPoly := H0_poly.sub (U_poly.mul D0_poly)
  set P0_2 : CpxPoly := D0_poly
  set H1_poly : CpxPoly := (Q1.mul E_poly).smul c₀
  set D1_poly : CpxPoly := ((dQ1.add (Q1.mul dP2)).mul E_poly).smul c₀
  set P1_1 : CpxPoly := H1_poly.sub (U_poly.mul D1_poly)
  set P1_2 : CpxPoly := D1_poly
  change P2.deg ≤ 2 at hdeg_P2
  change dP2.deg ≤ 1 at hdeg_dP2
  change Q1.deg ≤ 1 at hdeg_Q1
  change dQ1.deg = 0 at hdeg_dQ1
  have hdeg_D0 : D0_poly.deg ≤ 2 * n + 1 :=
    (CpxPoly.deg_smul _ _).trans ((CpxPoly.deg_mul _ _).trans (by omega))
  have hdeg_P01 : P0_1.deg ≤ 2 * n + 3 :=
    (CpxPoly.deg_sub _ _).trans (max_le ((CpxPoly.deg_smul _ _).trans (by omega))
      ((CpxPoly.deg_mul _ _).trans (by omega)))
  have hdeg_P02 : P0_2.deg ≤ 2 * n + 3 := hdeg_D0.trans (by omega)
  have hdeg_D1 : D1_poly.deg ≤ 2 * n + 2 := by
    refine (CpxPoly.deg_smul _ _).trans ((CpxPoly.deg_mul _ _).trans ?_)
    have hadd : (dQ1.add (Q1.mul dP2)).deg ≤ 2 :=
      (CpxPoly.deg_add _ _).trans (max_le (by omega) ((CpxPoly.deg_mul _ _).trans (by omega)))
    omega
  have hdeg_P11 : P1_1.deg ≤ 2 * n + 3 :=
    (CpxPoly.deg_sub _ _).trans (max_le ((CpxPoly.deg_smul _ _).trans
      ((CpxPoly.deg_mul _ _).trans (by omega))) ((CpxPoly.deg_mul _ _).trans (by omega)))
  have hdeg_P12 : P1_2.deg ≤ 2 * n + 3 := hdeg_D1.trans (by omega)
  refine ⟨P0_1, P0_2, P1_1, P1_2, hdeg_P01, hdeg_P02, hdeg_P11, hdeg_P12, ?_⟩
  -- Uniform model bounds on `unitCube`
  obtain ⟨hWlin_bound, hP2_bound, hdQ1_bound, hdP2_bound⟩ :=
    nearPeak_modelPoly_bounds U.cLip_pos U.CTr_pos hL hu₀_norm hs₀_abs hA_norm
  -- Error functions `E_W`, `E_S`, `E_W2`, `E_S2`, `E_im`, `E_Φ`
  let E_W : (Fin 3 → ℝ) → ℂ := fun u ↦ (Real.sqrt k : ℂ) * (g (uScaledCLM k u) - A (uScaledCLM k u))
  let E_S : (Fin 3 → ℝ) → ℝ := fun u ↦
    Real.sqrt k * (h (uScaledCLM k u) - (1 / 2 : ℝ) * cpxOmega z₀.1 (g (uScaledCLM k u)))
  let E_W2 : (Fin 3 → ℝ) → ℝ := fun u ↦
    -(1 / 4 : ℝ) * (2 * ((Q1.eval u).re * (E_W u).re + (Q1.eval u).im * (E_W u).im) +
      (E_W u).re ^ 2 + (E_W u).im ^ 2)
  let E_S2 : (Fin 3 → ℝ) → ℝ := fun u ↦
    -(1 / 2 : ℝ) * (2 * (s₀ + u 2) * E_S u + (E_S u) ^ 2)
  let E_im : (Fin 3 → ℝ) → ℝ := fun u ↦
    k * h (uScaledCLM k u) - (1 / 2 : ℝ) * cpxOmega u₀ (E_W u)
  let E_Φ : (Fin 3 → ℝ) → ℂ := fun u ↦
    ((E_W2 u + E_S2 u : ℝ) : ℂ) + Complex.I * ((E_im u : ℝ) : ℂ)
  -- Open neighborhood `B_u = {u | ∀ i, |u i| < 2}` of `unitCube`
  let B_u : Set (Fin 3 → ℝ) := {u | ∀ i : Fin 3, |u i| < 2}
  have hBu_open : IsOpen B_u := by
    have heq : B_u = ⋂ i : Fin 3, {u : Fin 3 → ℝ | |u i| < 2} := by ext u; simp [B_u]
    rw [heq]
    refine isOpen_iInter_of_finite fun i ↦ ?_
    exact isOpen_lt ((continuous_apply i).abs) continuous_const
  -- Pointwise equality on `B_u`
  have hpeak_eq_Bu : ∀ u ∈ B_u,
      scaledQuot U k q (peak0 U k p) u = c₀ * Complex.exp (P2.eval u + E_Φ u) ∧
      scaledQuot U k q (peak1 U k p) u =
        (Q1.eval u + E_W u) * scaledQuot U k q (peak0 U k p) u := by
    intro u hu
    obtain ⟨hz_tr, hmp1, heuc_le⟩ := nearPeak_eucSq_le U hL hk hk_small hqp hqp_tr hu
    have hp0_eq : peak0 U k p ((U.chart q).symm (scaleCube k u)) = gauss k (ψ (scaleCube k u)) :=
      peak0_eq_gauss_of_eucSq_le U k hmp1 heuc_le
    have hp1_eq : peak1 U k p ((U.chart q).symm (scaleCube k u)) =
        (Real.sqrt k : ℂ) * (ψ (scaleCube k u)).1 * gauss k (ψ (scaleCube k u)) :=
      peak1_eq_mul_gauss_of_eucSq_le U k hmp1 heuc_le
    exact nearPeak_quot_eq_core hk_pos hp0_eq hp1_eq (hψ_split (scaleCube k u) hz_tr)
  -- Differentiability and bounds on `E_W`, `E_Φ` at `x ∈ unitCube` via `nearPeak_error_bounds`
  have h4_rtr : 4 / Real.sqrt k < U.rTr / 2 := by
    have h1 : 4 / Real.sqrt k < (L + 4 * U.CLip + 4) / Real.sqrt k :=
      div_lt_div_of_pos_right (by linarith [U.CLip_pos]) hsqk_pos
    exact h1.trans (hk_small.trans_le (min_le_left _ _))
  have hB3 : 1 ≤ B ^ 3 := one_le_pow₀ hB_ge
  have hE0_le1_glob : C_e * L ^ 2 / Real.sqrt k ≤ 1 := by
    have hCe_le : C_e ≤ C_k := by
      have h1 : C_e ≤ 400 * C_e := by linarith [hCe_pos]
      have h2 := mul_le_mul_of_nonneg_left hB3
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 400) hCe_pos.le)
      calc C_e ≤ 400 * C_e := h1
        _ = 400 * C_e * 1 := by ring
        _ ≤ 400 * C_e * B ^ 3 := h2
    have h1 : C_e * L ^ 2 ≤ C_k * L ^ 4 :=
      mul_le_mul hCe_le hL2_le_L4 (sq_nonneg L) hCk_pos.le
    exact (div_le_div_of_nonneg_right h1 hsqk_pos.le).trans hCk_le1
  have hE_bounds : ∀ x ∈ unitCube,
      DifferentiableAt ℝ E_W x ∧ DifferentiableAt ℝ E_Φ x ∧
      ‖E_W x‖ ≤ 4 * U.M₂ / Real.sqrt k ∧
      ‖delU E_W x‖ ≤ 4 * U.M₂ / Real.sqrt k ∧
      ‖E_Φ x‖ ≤ C_e * L ^ 2 / Real.sqrt k ∧
      ‖delU E_Φ x‖ ≤ C_e * L ^ 2 / Real.sqrt k :=
    fun x hx ↦ nearPeak_error_bounds U hL hk h4_rtr hz₀_norm hA_norm hg_cd hh_cd hDg_sub hg_sub
      hDh_b hh_b hE0_le1_glob hx
  -- Combine all bounds at `x ∈ unitCube`
  intro x hx
  have hx_Bu : x ∈ B_u := fun i ↦ lt_of_le_of_lt (hx i) (by norm_num)
  obtain ⟨hEW_diff, hEΦ_diff, hEW_norm, hdelEW_norm, hEΦ_norm, hdelEΦ_norm⟩ := hE_bounds x hx
  obtain ⟨hQ1_ev, _, hdelP2_ev, hdelQ1_ev, hP2_diff, hQ1_diff⟩ := nearPeakModelPolys_eval u₀ s₀ A x
  obtain ⟨hP2_norm, hP2_re⟩ := hP2_bound x hx
  have hdP2_n := hdP2_bound x hx
  have hdQ1_n := hdQ1_bound x
  have hQ1_n : ‖Q1.eval x‖ ≤ B * L := by
    rw [hQ1_ev]
    have hMc_le_B : M_c ≤ B := by dsimp only [B]; linarith [U.CTr_pos]
    exact (hWlin_bound x hx).trans (mul_le_mul_of_nonneg_right hMc_le_B hL_pos.le)
  -- Local `delU` formulas from `hpeak_eq_Bu`
  have hev0 : scaledQuot U k q (peak0 U k p) =ᶠ[𝓝 x]
      fun u ↦ c₀ * Complex.exp (P2.eval u + E_Φ u) := by
    filter_upwards [hBu_open.mem_nhds hx_Bu] with u hu
    exact (hpeak_eq_Bu u hu).1
  have hev1 : scaledQuot U k q (peak1 U k p) =ᶠ[𝓝 x]
      fun u ↦ (Q1.eval u + E_W u) * (c₀ * Complex.exp (P2.eval u + E_Φ u)) := by
    filter_upwards [hBu_open.mem_nhds hx_Bu] with u hu
    rw [(hpeak_eq_Bu u hu).2, (hpeak_eq_Bu u hu).1]
  set H0 := scaledQuot U k q (peak0 U k p) x
  set D0 := delU (scaledQuot U k q (peak0 U k p)) x
  set H1 := scaledQuot U k q (peak1 U k p) x
  set D1 := delU (scaledQuot U k q (peak1 U k p)) x
  have hH0_eq : H0 = c₀ * Complex.exp (P2.eval x + E_Φ x) := hev0.self_of_nhds
  have hH1_eq : H1 = (Q1.eval x + E_W x) * H0 := by
    rw [hH0_eq]; exact hev1.self_of_nhds
  have hP2_d : DifferentiableAt ℝ P2.eval x := hP2_diff
  have hQ1_d : DifferentiableAt ℝ Q1.eval x := hQ1_diff
  have hP2E_d : DifferentiableAt ℝ (fun u ↦ P2.eval u + E_Φ u) x := hP2_d.add hEΦ_diff
  have hQ1E_d : DifferentiableAt ℝ (fun u ↦ Q1.eval u + E_W u) x := hQ1_d.add hEW_diff
  have hdelP2_eq : delU P2.eval x = dP2.eval x := hdelP2_ev
  have hdelQ1_eq : delU Q1.eval x = dQ1.eval x := hdelQ1_ev
  have hD0_eq : D0 = (dP2.eval x + delU E_Φ x) * H0 := by
    dsimp only [D0]
    rw [delU_congr hev0, delU_const_mul c₀ hP2E_d.cexp, delU_cexp hP2E_d,
      delU_add hP2_d hEΦ_diff, hdelP2_eq, hH0_eq]
    ring
  have hD1_eq : D1 = (dQ1.eval x + delU E_W x +
      (Q1.eval x + E_W x) * (dP2.eval x + delU E_Φ x)) * H0 := by
    dsimp only [D1]
    have hexp_d : DifferentiableAt ℝ (fun u ↦ c₀ * Complex.exp (P2.eval u + E_Φ u)) x :=
      hP2E_d.cexp.const_mul c₀
    rw [delU_congr hev1, delU_mul hQ1E_d hexp_d, delU_add hQ1_d hEW_diff,
      hdelQ1_eq, delU_const_mul c₀ hP2E_d.cexp, delU_cexp hP2E_d,
      delU_add hP2_d hEΦ_diff, hdelP2_eq, hH0_eq]
    ring
  -- Key scalar error quantities `E_0` and `T`
  set E_0 : ℝ := C_e * L ^ 2 / Real.sqrt k
  set T : ℝ := 2 * Real.exp (2 * C_R * L ^ 2) / (2 : ℝ) ^ n
  have hE0_nn : 0 ≤ E_0 := div_nonneg (mul_nonneg hCe_pos.le (sq_nonneg L)) hsqk_pos.le
  have h2n_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := pow_nonneg (by norm_num) n
  have hT_nn : 0 ≤ T :=
    div_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) h2n_nn
  have hE0_le1 : E_0 ≤ 1 := hE0_le1_glob
  have hM2_le_Ce : 4 * U.M₂ ≤ C_e * L ^ 2 := by
    have hK : U.M₂ ≤ C_h + U.M₂ + U.M₂ ^ 2 + U.M₂ * U.rTr + 1 := by
      have : 0 ≤ C_h + U.M₂ ^ 2 + U.M₂ * U.rTr + 1 :=
        add_nonneg (add_nonneg (add_nonneg hCh_nn (sq_nonneg U.M₂))
          (mul_nonneg U.M₂_nonneg U.rTr_pos.le)) zero_le_one
      linarith
    have hBL : 1 ≤ B ^ 3 * L ^ 2 := one_le_mul_of_one_le_of_one_le hB3 h1_le_L2
    have hmul : 64 * U.M₂ * 1 ≤
        64 * (C_h + U.M₂ + U.M₂ ^ 2 + U.M₂ * U.rTr + 1) * (B ^ 3 * L ^ 2) :=
      mul_le_mul (by linarith) hBL zero_le_one (by linarith [U.M₂_nonneg])
    have heq : 64 * (C_h + U.M₂ + U.M₂ ^ 2 + U.M₂ * U.rTr + 1) * (B ^ 3 * L ^ 2) =
        C_e * L ^ 2 := by dsimp only [C_e]; ring
    linarith [U.M₂_nonneg]
  have hEW_le_E0 : ‖E_W x‖ ≤ E_0 :=
    hEW_norm.trans (div_le_div_of_nonneg_right hM2_le_Ce hsqk_pos.le)
  have hdelEW_le_E0 : ‖delU E_W x‖ ≤ E_0 :=
    hdelEW_norm.trans (div_le_div_of_nonneg_right hM2_le_Ce hsqk_pos.le)
  have hTaylor : ‖Complex.exp (P2.eval x) - E_poly.eval x‖ ≤ T := by
    have h := CpxPoly.norm_exp_sub_eval_expTaylor_le P2 (R := C_R * L ^ 2) hP2_norm hn
    simpa only [E_poly, T, mul_assoc] using h
  obtain ⟨hc1, hc2, hc3, hc4⟩ := nearPeak_error_combine hB_ge hL hE0_nn hE0_le1 hT_nn
    hc₀_norm hP2_re (norm_uCoord_le hx) hdP2_n hQ1_n hdQ1_n hEΦ_norm hdelEΦ_norm
    hEW_le_E0 hdelEW_le_E0 hTaylor
  have hB3_nn : 0 ≤ B ^ 3 := le_trans zero_le_one hB3
  have hev_P01 : P0_1.eval x =
      c₀ * E_poly.eval x - uCoord x * (c₀ * (dP2.eval x * E_poly.eval x)) := by
    dsimp only [P0_1, H0_poly, D0_poly]
    rw [CpxPoly.eval_sub, CpxPoly.eval_mul, CpxPoly.eval_smul, CpxPoly.eval_smul,
      CpxPoly.eval_mul, hU_eval]
  have hev_P02 : P0_2.eval x = c₀ * (dP2.eval x * E_poly.eval x) := by
    dsimp only [P0_2, D0_poly]; rw [CpxPoly.eval_smul, CpxPoly.eval_mul]
  have hev_P11 : P1_1.eval x =
      c₀ * (Q1.eval x * E_poly.eval x) -
        uCoord x * (c₀ * ((dQ1.eval x + Q1.eval x * dP2.eval x) * E_poly.eval x)) := by
    dsimp only [P1_1, H1_poly, D1_poly]
    rw [CpxPoly.eval_sub, CpxPoly.eval_mul, CpxPoly.eval_smul, CpxPoly.eval_mul,
      CpxPoly.eval_smul, CpxPoly.eval_mul, CpxPoly.eval_add, CpxPoly.eval_mul, hU_eval]
  have hev_P12 : P1_2.eval x = c₀ * ((dQ1.eval x + Q1.eval x * dP2.eval x) * E_poly.eval x) := by
    dsimp only [P1_2, D1_poly]
    rw [CpxPoly.eval_smul, CpxPoly.eval_mul, CpxPoly.eval_add, CpxPoly.eval_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ‖(H0 - uCoord x * D0) - P0_1.eval x‖ ≤ _
    rw [hH0_eq, hD0_eq, hH0_eq, hev_P01]
    exact hc1.trans (nearPeak_err_mono hCe_pos hB3_nn hL_pos hsqk_pos (by norm_num) (by norm_num))
  · change ‖D0 - P0_2.eval x‖ ≤ _
    rw [hD0_eq, hH0_eq, hev_P02]
    exact hc2.trans (nearPeak_err_mono hCe_pos hB3_nn hL_pos hsqk_pos (by norm_num) (by norm_num))
  · change ‖(H1 - uCoord x * D1) - P1_1.eval x‖ ≤ _
    rw [hH1_eq, hD1_eq, hH0_eq, hev_P11]
    exact hc3.trans (nearPeak_err_mono hCe_pos hB3_nn hL_pos hsqk_pos (by norm_num) (by norm_num))
  · change ‖D1 - P1_2.eval x‖ ≤ _
    rw [hD1_eq, hH0_eq, hev_P12]
    exact hc4.trans (nearPeak_err_mono hCe_pos hB3_nn hL_pos hsqk_pos (by norm_num) (by norm_num))

end NearPeakPolyApprox

end PaperLib.Contact
