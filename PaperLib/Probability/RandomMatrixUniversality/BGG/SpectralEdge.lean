module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.SpectralExclusion

/-!
# Sharp Spectral Edge Exclusion

This module completes the sharp spectral edge exclusion (`∀ k, |λ_k| ≤ 2 + N^{-2/3 + 3 τ}`) for
independent real symmetric generalized Wigner ensembles on `Measure.pi ν`:

1. `semicircle_exterior_denom_and_im`: exterior stability lower bound `√κ ≤ ‖2 m_sc + z‖` and
   imaginary-part decay `Im m_sc(z) ≤ Im z / √κ`.
2. `edge_spectral_exclusion_of_optimal_law`: deterministic elimination of all eigenvalues in
   `[2 + N^{-2/3 + 3 τ}, 5]` and `[-5, -(2 + N^{-2/3 + 3 τ})]` from
   `optimal_local_semicircle_law_pi`.
3. `spectral_edge_exclusion_of_subgaussian_pi` and `spectral_edge_exclusion_of_bounded_pi`:
   combined high-probability optimal local law and sharp spectral edge bound for sub-Gaussian
   (`GOE`, `H_0`, `H_t`) and bounded-entry (truncated Wigner) ensembles.
-/

open scoped Matrix BigOperators NNReal
open Matrix MeasureTheory ProbabilityTheory Set Complex TauCeti.Probability

namespace ProbabilityTheory

@[expose] public section

/-! ### 2. Sharp edge exclusion and combined edge theorems -/

section SharpEdgeExclusion

/-- Exterior lower bound on `‖semicircleStabilityDenom 0 1 z‖` and upper bound on
`Im (resolventTransform (semicircleReal 0 1) z)` whenever `|z.re| > 2` and
`z.im ^ 2 ≤ 3 * (|z.re| - 2)`. -/
theorem semicircle_exterior_denom_and_im {z : ℂ} (hz : 0 < z.im) (hre : 2 < |z.re|)
    (him : z.im ^ 2 ≤ 3 * (|z.re| - 2)) :
    let κ : ℝ := |z.re| - 2
    Real.sqrt κ ≤ ‖semicircleStabilityDenom 0 1 z‖ ∧
    (resolventTransform (semicircleReal 0 1) z).im ≤ z.im / Real.sqrt κ := by
  intro κ
  set m := resolventTransform (semicircleReal 0 1) z
  set w := semicircleStabilityDenom 0 1 z
  have hκ_pos : 0 < κ := sub_pos.mpr hre
  have hm_eq : 1 + z * m + m ^ 2 = 0 := by
    have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
    rw [semicircleResidual_def] at h
    simp only [NNReal.coe_one, ofReal_one, ofReal_zero, sub_zero, one_mul] at h
    change m * m + z * m + 1 = 0 at h
    linear_combination h
  have hw_eq : w = 2 * m + z := by
    dsimp only [w]; rw [semicircleStabilityDenom_def]
    simp only [NNReal.coe_one, ofReal_one, ofReal_zero, sub_zero, mul_one]
    rfl
  have hw_sq : w ^ 2 = z ^ 2 - 4 := by
    rw [hw_eq]; linear_combination 4 * hm_eq
  have hre_sq : w.re ^ 2 - w.im ^ 2 = z.re ^ 2 - z.im ^ 2 - 4 := by
    have h := congr_arg Complex.re hw_sq
    simpa [sq, Complex.mul_re] using h
  have hκ_quad : z.re ^ 2 - 4 = 4 * κ + κ ^ 2 := by
    have h1 : z.re ^ 2 = |z.re| ^ 2 := (sq_abs z.re).symm
    rw [h1]; dsimp only [κ]; ring
  have hw_re_sq : κ ≤ w.re ^ 2 := by nlinarith [sq_nonneg w.im, sq_nonneg κ]
  have hsqrt_re : Real.sqrt κ ≤ |w.re| := by
    rw [← Real.sqrt_sq (abs_nonneg w.re), sq_abs]
    exact Real.sqrt_le_sqrt hw_re_sq
  have hdenom : Real.sqrt κ ≤ ‖w‖ := hsqrt_re.trans (Complex.abs_re_le_norm w)
  have him_eq : m.im * w.re = -(z.im * m.re) := by
    have h := congr_arg Complex.im hm_eq
    have hw_re : w.re = 2 * m.re + z.re := by
      have := congr_arg Complex.re hw_eq; simpa using this
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, sq, Complex.zero_im, zero_add] at h
    rw [hw_re]; linarith
  have hm_im_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hm_le1 : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
  have him_mul : m.im * Real.sqrt κ ≤ z.im := by
    have h1 : m.im * |w.re| = z.im * |m.re| := by
      have h := congr_arg abs him_eq
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos hm_im_pos, abs_of_pos hz] at h
      exact h
    calc m.im * Real.sqrt κ ≤ m.im * |w.re| := mul_le_mul_of_nonneg_left hsqrt_re hm_im_pos.le
      _ = z.im * |m.re| := h1
      _ ≤ z.im * 1 := mul_le_mul_of_nonneg_left
          ((Complex.abs_re_le_norm m).trans hm_le1) hz.le
      _ = z.im := mul_one _
  exact ⟨hdenom, (le_div_iff₀ (Real.sqrt_pos.mpr hκ_pos)).mpr him_mul⟩

/-- **Deterministic sharp edge exclusion**: given spectral radius `≤ 5` and the optimal local
semicircle law (quadratic residual + vertical IVT branch selection) with `ε = τ` and
`τ_law = τ / 2` on `[-5, 5] × [N^{-1 + τ}, 1]`, every eigenvalue satisfies
`|λ_k| ≤ 2 + N^{-2/3 + 3 τ}` once `16 ≤ N^{τ / 4}`. -/
theorem edge_spectral_exclusion_of_optimal_law {N : ℕ} (hN : 2 ≤ N) {τ : ℝ}
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 6) (hN_τ : 16 ≤ (N : ℝ) ^ (τ / 4))
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hspec5 : ∀ k : Fin (Fintype.card (Fin N)), |hA.eigenvalues₀ k| ≤ 5)
    (hlaw : ∀ z : ℂ, |z.re| ≤ 5 → (N : ℝ) ^ (-(1 : ℝ) + τ) ≤ z.im → z.im ≤ 1 →
      let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i
      let Ψ : ℝ := localLawControl N z
      ‖semicircleResidual 0 1 z mN‖ ≤ ((N : ℝ) ^ (τ / 2) / 20) * Ψ ^ 2 ∧
      (4 * Real.sqrt ((N : ℝ) ^ (τ / 2)) * Ψ ≤ ‖semicircleStabilityDenom 0 1 z‖ →
        ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤
          ‖semicircleStabilityDenom 0 1 z‖ / 2)) :
    ∀ k : Fin (Fintype.card (Fin N)),
      |hA.eigenvalues₀ k| ≤ 2 + (N : ℝ) ^ (-(2 / 3 : ℝ) + 3 * τ) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  intro k
  by_contra hgt
  push Not at hgt
  set lam := hA.eigenvalues₀ k
  set κ : ℝ := |lam| - 2
  have hκ_lo : (N : ℝ) ^ (-(2 / 3 : ℝ) + 3 * τ) < κ := by dsimp only [κ]; linarith
  have hκ_pos : 0 < κ := lt_trans (Real.rpow_pos_of_pos hN_pos _) hκ_lo
  have hκ_hi : κ ≤ 3 := by dsimp only [κ]; linarith [hspec5 k]
  set η : ℝ := (N : ℝ) ^ (-(1 : ℝ) + (5 / 4 : ℝ) * τ) / Real.sqrt κ
  have hη_pos : 0 < η := div_pos (Real.rpow_pos_of_pos hN_pos _) (Real.sqrt_pos.mpr hκ_pos)
  have hsqrtκ_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr hκ_pos
  have hNη_eq : (N : ℝ) * η = (N : ℝ) ^ ((5 / 4 : ℝ) * τ) / Real.sqrt κ := by
    dsimp only [η]
    rw [mul_div_assoc', ← Real.rpow_one_add' hN_pos.le (by linarith)]
    congr 2; ring
  have hη_lo : (N : ℝ) ^ (-(1 : ℝ) + τ) ≤ η := by
    dsimp only [η]
    rw [le_div_iff₀ hsqrtκ_pos]
    have hrt3 : Real.sqrt κ ≤ 16 :=
      (Real.sqrt_le_sqrt hκ_hi).trans (by rw [Real.sqrt_le_left (by norm_num)]; norm_num)
    calc (N : ℝ) ^ (-(1 : ℝ) + τ) * Real.sqrt κ
        ≤ (N : ℝ) ^ (-(1 : ℝ) + τ) * (N : ℝ) ^ (τ / 4) :=
          mul_le_mul_of_nonneg_left (hrt3.trans hN_τ) (by positivity)
      _ = (N : ℝ) ^ (-(1 : ℝ) + (5 / 4 : ℝ) * τ) := by
          rw [← Real.rpow_add hN_pos]; congr 1; ring
  have hsqrtκ_lo : (N : ℝ) ^ (-(1 / 3 : ℝ) + (3 / 2 : ℝ) * τ) ≤ Real.sqrt κ := by
    calc (N : ℝ) ^ (-(1 / 3 : ℝ) + (3 / 2 : ℝ) * τ)
        = Real.sqrt ((N : ℝ) ^ (-(2 / 3 : ℝ) + 3 * τ)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
      _ ≤ Real.sqrt κ := Real.sqrt_le_sqrt hκ_lo.le
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]
    rw [div_le_one hsqrtκ_pos]
    exact (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)).trans hsqrtκ_lo
  have hη2_ratio : (N : ℝ) * η ^ 2 / Real.sqrt κ ≤ (N : ℝ) ^ (-(2 * τ)) := by
    have hκ32 : (N : ℝ) ^ (-(1 : ℝ) + (9 / 2 : ℝ) * τ) ≤ κ * Real.sqrt κ := by
      calc (N : ℝ) ^ (-(1 : ℝ) + (9 / 2 : ℝ) * τ)
          = (N : ℝ) ^ (-(2 / 3 : ℝ) + 3 * τ) * (N : ℝ) ^ (-(1 / 3 : ℝ) + (3 / 2 : ℝ) * τ) := by
            rw [← Real.rpow_add hN_pos]; congr 1; ring
        _ ≤ κ * Real.sqrt κ := mul_le_mul hκ_lo.le hsqrtκ_lo (by positivity) hκ_pos.le
    have hnum : (N : ℝ) * η ^ 2 = (N : ℝ) ^ (-(1 : ℝ) + (5 / 2 : ℝ) * τ) / κ := by
      dsimp only [η]
      rw [div_pow, Real.sq_sqrt hκ_pos.le, mul_div_assoc', ← Real.rpow_natCast ((N : ℝ) ^ _) 2,
        ← Real.rpow_mul hN_pos.le]
      calc (N : ℝ) * (N : ℝ) ^ ((-(1 : ℝ) + (5 / 4 : ℝ) * τ) * (2 : ℕ)) / κ
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((-(1 : ℝ) + (5 / 4 : ℝ) * τ) * 2) / κ := by
            rw [Real.rpow_one]; push_cast; rfl
        _ = (N : ℝ) ^ (-(1 : ℝ) + (5 / 2 : ℝ) * τ) / κ := by
            rw [← Real.rpow_add hN_pos]; congr 2; ring
    rw [hnum, div_div]
    calc (N : ℝ) ^ (-(1 : ℝ) + (5 / 2 : ℝ) * τ) / (κ * Real.sqrt κ)
        ≤ (N : ℝ) ^ (-(1 : ℝ) + (5 / 2 : ℝ) * τ) / (N : ℝ) ^ (-(1 : ℝ) + (9 / 2 : ℝ) * τ) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hN_pos _) hκ32
      _ = (N : ℝ) ^ (-(2 * τ)) := by rw [← Real.rpow_sub hN_pos]; congr 1; ring
  have hη2_le_κ : η ^ 2 ≤ 3 * κ := by
    have h1 : η ^ 2 / κ ≤ 1 := by
      have hsq : η ^ 2 = (N : ℝ) ^ (-(2 : ℝ) + (5 / 2 : ℝ) * τ) / κ := by
        dsimp only [η]; rw [div_pow, Real.sq_sqrt hκ_pos.le, ← Real.rpow_natCast ((N : ℝ) ^ _) 2,
          ← Real.rpow_mul hN_pos.le]; congr 2; push_cast; ring
      rw [hsq, div_div, ← sq, div_le_one (sq_pos_of_pos hκ_pos)]
      calc (N : ℝ) ^ (-(2 : ℝ) + (5 / 2 : ℝ) * τ)
          ≤ (N : ℝ) ^ (-(4 / 3 : ℝ) + 6 * τ) :=
            Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
        _ = ((N : ℝ) ^ (-(2 / 3 : ℝ) + 3 * τ)) ^ 2 := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ _) 2, ← Real.rpow_mul hN_pos.le]
            congr 1; push_cast; ring
        _ ≤ κ ^ 2 := pow_le_pow_left₀ (by positivity) hκ_lo.le 2
    have h2 : η ^ 2 ≤ κ := (div_le_one hκ_pos).mp h1
    linarith
  set z : ℂ := (lam : ℂ) + (η : ℂ) * I
  have hz_re : z.re = lam := by simp [z]
  have hz_im : z.im = η := by simp [z]
  have hz_pos : 0 < z.im := by rw [hz_im]; exact hη_pos
  obtain ⟨hdenom_ge, hm_im_le⟩ := semicircle_exterior_denom_and_im hz_pos
    (by rw [hz_re]; linarith) (by rw [hz_re, hz_im]; exact hη2_le_κ)
  rw [hz_re] at hdenom_ge
  rw [hz_re, hz_im] at hm_im_le
  set m := resolventTransform (semicircleReal 0 1) z
  set mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i
  set Ψ : ℝ := localLawControl N z
  have hN_τ_ge : (16 : ℝ) ≤ (N : ℝ) ^ (τ / 4) := hN_τ
  have hNτ_ge16 : (16 : ℝ) ≤ (N : ℝ) ^ τ :=
    hN_τ_ge.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith))
  have hN2τ_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (2 * τ) :=
    (by norm_num : (2 : ℝ) ≤ 16).trans
      (hNτ_ge16.trans (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)))
  have hm_im_half : m.im ≤ (1 / 2 : ℝ) * ((N : ℝ) * η)⁻¹ := by
    have h1 : m.im * ((N : ℝ) * η) ≤ (N : ℝ) ^ (-(2 * τ)) := by
      calc m.im * ((N : ℝ) * η) ≤ (η / Real.sqrt κ) * ((N : ℝ) * η) :=
            mul_le_mul_of_nonneg_right hm_im_le (by positivity)
        _ = (N : ℝ) * η ^ 2 / Real.sqrt κ := by ring
        _ ≤ (N : ℝ) ^ (-(2 * τ)) := hη2_ratio
    have h2 : (N : ℝ) ^ (-(2 * τ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg hN_pos.le, one_div]
      exact inv_anti₀ zero_lt_two hN2τ_ge2
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  have hΨ_le : Ψ ≤ 2 * ((N : ℝ) * η)⁻¹ := by
    rw [show Ψ = localLawControl N z from rfl, localLawControl_def, hz_im]
    have hrt : Real.sqrt (m.im / ((N : ℝ) * η)) ≤ ((N : ℝ) * η)⁻¹ := by
      rw [Real.sqrt_le_left (by positivity)]
      calc m.im / ((N : ℝ) * η)
          ≤ ((1 / 2 : ℝ) * ((N : ℝ) * η)⁻¹) / ((N : ℝ) * η) :=
            div_le_div_of_nonneg_right hm_im_half (by positivity)
        _ ≤ ((N : ℝ) * η)⁻¹ ^ 2 := by
            rw [div_eq_mul_inv, sq]; nlinarith [inv_nonneg.mpr (by positivity : 0 ≤ (N : ℝ) * η)]
    linarith
  obtain ⟨hres_le, hivt⟩ := hlaw z (by rw [hz_re]; exact hspec5 k)
    (by rw [hz_im]; exact hη_lo) (by rw [hz_im]; exact hη_le1)
  have hivt_cond : 4 * Real.sqrt ((N : ℝ) ^ (τ / 2)) * Ψ ≤ ‖semicircleStabilityDenom 0 1 z‖ := by
    have hsqrt_eq : Real.sqrt ((N : ℝ) ^ (τ / 2)) = (N : ℝ) ^ (τ / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; congr 1; ring
    rw [hsqrt_eq]
    calc 4 * (N : ℝ) ^ (τ / 4) * Ψ
        ≤ 4 * (N : ℝ) ^ (τ / 4) * (2 * ((N : ℝ) * η)⁻¹) :=
          mul_le_mul_of_nonneg_left hΨ_le (by positivity)
      _ = 8 * (N : ℝ) ^ (-τ) * Real.sqrt κ := by
          rw [hNη_eq, inv_div]
          have hpow : (N : ℝ) ^ (τ / 4) * ((N : ℝ) ^ ((5 / 4 : ℝ) * τ))⁻¹ = (N : ℝ) ^ (-τ) := by
            rw [← div_eq_mul_inv, ← Real.rpow_sub hN_pos]; congr 1; ring
          calc 4 * (N : ℝ) ^ (τ / 4) * (2 * (Real.sqrt κ / (N : ℝ) ^ ((5 / 4 : ℝ) * τ)))
              = 8 * ((N : ℝ) ^ (τ / 4) * ((N : ℝ) ^ ((5 / 4 : ℝ) * τ))⁻¹) * Real.sqrt κ := by
                ring
            _ = 8 * (N : ℝ) ^ (-τ) * Real.sqrt κ := by rw [hpow]
      _ ≤ 1 * Real.sqrt κ := by
          refine mul_le_mul_of_nonneg_right ?_ hsqrtκ_pos.le
          rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hN_pos _)]
          linarith
      _ = Real.sqrt κ := one_mul _
      _ ≤ ‖semicircleStabilityDenom 0 1 z‖ := hdenom_ge
  have hbranch : ‖mN - m‖ ≤ ‖semicircleStabilityDenom 0 1 z‖ / 2 := hivt hivt_cond
  have hmN_sub : ‖mN - m‖ ≤ (2 / 5 : ℝ) * ((N : ℝ) * η)⁻¹ := by
    have hm_res := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz_pos
    have hfac : semicircleResidual 0 1 z mN =
        (mN - m) * (semicircleStabilityDenom 0 1 z + (mN - m)) := by
      have h1 : semicircleResidual 0 1 z mN = semicircleResidual 0 1 z mN -
          semicircleResidual 0 1 z m := by rw [hm_res, sub_zero]
      rw [h1, semicircleResidual_def, semicircleResidual_def, semicircleStabilityDenom_def]
      simp only [NNReal.coe_one, ofReal_one, ofReal_zero, sub_zero, one_mul, mul_one]
      ring
    have hdenom2 : Real.sqrt κ / 2 ≤ ‖semicircleStabilityDenom 0 1 z + (mN - m)‖ := by
      have h1 : ‖semicircleStabilityDenom 0 1 z‖ - ‖mN - m‖ ≤
          ‖semicircleStabilityDenom 0 1 z + (mN - m)‖ := by
        have h := norm_add_le (semicircleStabilityDenom 0 1 z + (mN - m)) (-(mN - m))
        simp only [add_neg_cancel_right, norm_neg] at h
        linarith
      linarith
    have hprod : ‖mN - m‖ * (Real.sqrt κ / 2) ≤ ((N : ℝ) ^ (τ / 2) / 5) * ((N : ℝ) * η)⁻¹ ^ 2 := by
      calc ‖mN - m‖ * (Real.sqrt κ / 2)
          ≤ ‖mN - m‖ * ‖semicircleStabilityDenom 0 1 z + (mN - m)‖ :=
            mul_le_mul_of_nonneg_left hdenom2 (norm_nonneg _)
        _ = ‖semicircleResidual 0 1 z mN‖ := by rw [← norm_mul, ← hfac]
        _ ≤ ((N : ℝ) ^ (τ / 2) / 20) * Ψ ^ 2 := hres_le
        _ ≤ ((N : ℝ) ^ (τ / 2) / 20) * (2 * ((N : ℝ) * η)⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (localLawControl_nonneg hz_pos.le) hΨ_le 2) (by positivity)
        _ = ((N : ℝ) ^ (τ / 2) / 5) * ((N : ℝ) * η)⁻¹ ^ 2 := by ring
    have hpow_le1 : (N : ℝ) ^ (-(3 / 4 : ℝ) * τ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN_ge1 (by linarith)
    have hrhs : ((N : ℝ) ^ (τ / 2) / 5) * ((N : ℝ) * η)⁻¹ ^ 2 =
        ((2 / 5 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ) * τ) * ((N : ℝ) * η)⁻¹) * (Real.sqrt κ / 2) := by
      have hκNη : ((N : ℝ) * η)⁻¹ * (Real.sqrt κ)⁻¹ = ((N : ℝ) ^ ((5 / 4 : ℝ) * τ))⁻¹ := by
        rw [hNη_eq, inv_div]; field_simp [hsqrtκ_pos.ne', (Real.rpow_pos_of_pos hN_pos _).ne']
      have hsub : (N : ℝ) ^ (τ / 2) * ((N : ℝ) ^ ((5 / 4 : ℝ) * τ))⁻¹ =
          (N : ℝ) ^ (-(3 / 4 : ℝ) * τ) := by
        rw [← div_eq_mul_inv, ← Real.rpow_sub hN_pos]; congr 1; ring
      calc ((N : ℝ) ^ (τ / 2) / 5) * ((N : ℝ) * η)⁻¹ ^ 2
          = ((N : ℝ) ^ (τ / 2) * (((N : ℝ) * η)⁻¹ * (Real.sqrt κ)⁻¹)) *
              ((N : ℝ) * η)⁻¹ * Real.sqrt κ / 5 := by field_simp [hsqrtκ_pos.ne']
        _ = ((N : ℝ) ^ (τ / 2) * ((N : ℝ) ^ ((5 / 4 : ℝ) * τ))⁻¹) *
              ((N : ℝ) * η)⁻¹ * Real.sqrt κ / 5 := by rw [hκNη]
        _ = ((2 / 5 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ) * τ) * ((N : ℝ) * η)⁻¹) *
              (Real.sqrt κ / 2) := by rw [hsub]; ring
    rw [hrhs] at hprod
    have hle1 := le_of_mul_le_mul_right hprod (by positivity : 0 < Real.sqrt κ / 2)
    calc ‖mN - m‖ ≤ (2 / 5 : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ) * τ) * ((N : ℝ) * η)⁻¹ := hle1
      _ ≤ (2 / 5 : ℝ) * 1 * ((N : ℝ) * η)⁻¹ := by
          gcongr
      _ = (2 / 5 : ℝ) * ((N : ℝ) * η)⁻¹ := by ring
  have hge' : ((N : ℝ) * η)⁻¹ ≤ mN.im := by
    simpa only [one_div] using im_avg_resolvent_ge_of_eigenvalue hN1 hA k hη_pos
  have hdiff : mN.im - m.im ≤ ‖mN - m‖ := by
    rw [← Complex.sub_im]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm (mN - m))
  have hinv_pos : (0 : ℝ) < ((N : ℝ) * η)⁻¹ := inv_pos.mpr (by positivity)
  linarith

/-- **Combined optimal local law and sharp spectral edge exclusion for sub-Gaussian ensembles**
(covering `GOE(N)`, `H_0`, and `H_t`): whenever `N * K ≤ C_K`, there exists a measurable event
`Ω_edge` with `(Measure.pi ν).real Ω_edgeᶜ ≤ N^{-D}` on which all eigenvalues lie in
`[-(2 + N^{-2/3 + 3 τ}), 2 + N^{-2/3 + 3 τ}]` and the optimal local semicircle law holds on
`[-5, 5] × [N^{-1 + τ}, localLawEtaMax c₁ c₂]`. -/
theorem spectral_edge_exclusion_of_subgaussian_pi {c₁ c₂ c₃ τ D C_K : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 6) (hD_pos : 0 < D) (_hCK : 0 < C_K) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      ∀ (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
        [∀ e, IsProbabilityMeasure (ν e)] {K : ℝ≥0},
        (∀ e, HasSubgaussianMGF id K (ν e)) →
        (∀ e, ∫ r, r ∂(ν e) = 0) →
        (∀ i j : Fin N, i ≠ j → c₁ / (N : ℝ) ≤ ∫ r, r ^ 2 ∂(ν (upperIdx i j))) →
        (∀ i j : Fin N, ∫ r, r ^ 2 ∂(ν (upperIdx i j)) ≤ c₂ / (N : ℝ)) →
        (∀ i : Fin N,
          |∑ j : Fin N, (∫ r, r ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ)) →
        (N : ℝ) * (K : ℝ) ≤ C_K →
        let η_min : ℝ := (N : ℝ) ^ (-(1 : ℝ) + τ)
        let η_max : ℝ := localLawEtaMax c₁ c₂
        ∃ Ω_edge : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ),
          MeasurableSet Ω_edge ∧
          (Measure.pi ν).real Ω_edgeᶜ ≤ (N : ℝ) ^ (-D) ∧
          ∀ x ∈ Ω_edge,
            (∀ k : Fin (Fintype.card (Fin N)),
              |(isHermitian_symMatrixOfUpper x).eigenvalues₀ k| ≤
                2 + (N : ℝ) ^ (-(2 / 3 : ℝ) + 3 * τ)) ∧
            (∀ z : ℂ, |z.re| ≤ 5 → η_min ≤ z.im → z.im ≤ η_max →
              let A := symMatrixOfUpper x
              let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i
              let Ψ : ℝ := localLawControl N z
              ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤
                (N : ℝ) ^ (τ / 2) / ((N : ℝ) * z.im) ∧
              (∀ i : Fin N, ‖(A - z • 1)⁻¹ i i -
                resolventTransform (semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ (τ / 2) * Ψ) ∧
              (∀ i j : Fin N, i ≠ j → ‖(A - z • 1)⁻¹ i j‖ ≤ (N : ℝ) ^ (τ / 2) * Ψ)) := by
  set C₁ : ℝ := max C_K 1
  set M_1 : ℝ := max 5 (8 * Real.sqrt C₁)
  have hM1 : 5 ≤ M_1 := le_max_left _ _
  obtain ⟨N_mid, hN_mid⟩ := intermediate_spectral_exclusion_pi hc₁ hc₂ hc₃ hM1
    (σ := 0) (by norm_num) (D := D + 2) (by linarith) (C_K := C₁)
  obtain ⟨N_opt, hN_opt⟩ := PaperLib.Probability.optimal_local_semicircle_law_pi hc₁ hc₂ hc₃
    (ε := τ) (τ := τ / 2) (D := D + 2) (C_K := C₁) (σ := 0)
    hτ_pos (by linarith) (by linarith) (by linarith)
    (by
      have h1 : 0 < min (min (τ / 2) τ) 1 / 40 := by positivity
      linarith)
  obtain ⟨N_exp, hN_exp⟩ := PaperLib.Probability.exists_nat_exp_neg_rpow_le
    (σ := 1) zero_lt_one (c := 64) (by norm_num) (show 0 ≤ (6 : ℝ) by norm_num) D
  obtain ⟨N_τ, hN_τ⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := τ / 4) (by linarith)
    (16 : ℝ)
  refine ⟨max 3 (max N_mid (max N_opt (max N_exp N_τ))), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN_ge3 : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
  intro ν _ K hν hmean hS_lo hS_le hrow hNK η_min η_max
  set K' : ℝ≥0 := max K ⟨(N : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg N)⟩
  have hK'_pos : 0 < (K' : ℝ) := lt_of_lt_of_le (inv_pos.mpr hN_pos) (le_max_right _ _)
  have hν' : ∀ e, HasSubgaussianMGF id K' (ν e) :=
    fun e ↦ PaperLib.Probability.hasSubgaussianMGF_of_le (hν e) (le_max_left _ _)
  have hNK' : (N : ℝ) * (K' : ℝ) ≤ C₁ * (N : ℝ) ^ (0 : ℝ) := by
    rw [Real.rpow_zero, mul_one]
    have h1 : (K' : ℝ) = max (K : ℝ) (N : ℝ)⁻¹ := rfl
    rw [h1, mul_max_of_nonneg _ _ hN_pos.le, mul_inv_cancel₀ hN_pos.ne']
    exact max_le (hNK.trans (le_max_left _ _)) (le_max_right _ _)
  obtain ⟨Ω_mid, hΩm_meas, hΩm_prob, hΩm_spec⟩ :=
    hN_mid N (by omega) ν hν' hmean hS_lo hS_le hrow hNK'
  obtain ⟨Ω_opt, hΩo_meas, hΩo_prob, hΩo_law⟩ :=
    hN_opt N (by omega) ν hν' hmean hS_lo hS_le hrow hNK'
  let Ω_op : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ) :=
    ⋂ k : Fin (Fintype.card (Fin N)),
      {x | |(isHermitian_symMatrixOfUpper x).eigenvalues₀ k| <
        8 * Real.sqrt ((N : ℝ) * (K' : ℝ))}
  have hΩop_meas : MeasurableSet Ω_op := by
    have hsym_cont : Continuous (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
        (⟨symMatrixOfUpper x, isHermitian_symMatrixOfUpper x⟩ :
          {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
      have heq : (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦ symMatrixOfUpper x i j) =
          fun x ↦ (x (upperIdx i j) : ℂ) :=
        funext fun x ↦ symMatrixOfUpper_apply_eq_upperIdx x i j
      rw [heq]; fun_prop
    refine MeasurableSet.iInter fun k ↦ ?_
    have hcont : Continuous (fun x : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ ↦
        |(isHermitian_symMatrixOfUpper x).eigenvalues₀ k|) :=
      continuous_abs.comp ((continuous_apply k).comp
        ((Matrix.continuous_eigenvalues₀ (n := Fin N) (𝕜 := ℂ)).comp hsym_cont))
    exact isOpen_lt hcont continuous_const |>.measurableSet
  have hΩop_prob : (Measure.pi ν).real Ω_opᶜ ≤ (N : ℝ) ^ (-D) / 3 := by
    have hcompl : Ω_opᶜ = {x | ∃ k : Fin (Fintype.card (Fin N)),
        8 * Real.sqrt ((N : ℝ) * (K' : ℝ)) ≤
          |(isHermitian_symMatrixOfUpper x).eigenvalues₀ k|} := by
      ext x; simp [Ω_op, not_lt]
    rw [hcompl]
    have htail := measureReal_exists_abs_eigenvalue_ge_le hN1 ν hK'_pos hν'
    have hexp := hN_exp N (by omega)
    rw [Real.rpow_one] at hexp
    have hmono : Real.exp (-(N : ℝ)) ≤ Real.exp (-((N : ℝ) / 64)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h6 : 6 * (N : ℝ) ^ D * Real.exp (-(N : ℝ)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hmono (by positivity)).trans hexp
    have hle : 2 * Real.exp (-(N : ℝ)) ≤ (N : ℝ) ^ (-D) / 3 := by
      rw [Real.rpow_neg hN_pos.le, le_div_iff₀ (by norm_num : (0 : ℝ) < 3), ← one_div,
        le_div_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
      linarith
    exact htail.trans hle
  have hpow3 : (N : ℝ) ^ (-(D + 2)) ≤ (N : ℝ) ^ (-D) / 3 := by
    rw [show -(D + 2) = -D - 2 by ring, Real.rpow_sub hN_pos]
    refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
    rw [Real.rpow_ofNat]; nlinarith
  let Ω_edge := Ω_op ∩ Ω_mid ∩ Ω_opt
  have hprob : (Measure.pi ν).real Ω_edgeᶜ ≤ (N : ℝ) ^ (-D) := by
    have hcompl : Ω_edgeᶜ = Ω_opᶜ ∪ Ω_midᶜ ∪ Ω_optᶜ := by simp [Ω_edge]
    rw [hcompl]
    have h1 := measureReal_union_le (μ := Measure.pi ν) (Ω_opᶜ ∪ Ω_midᶜ) Ω_optᶜ
    have h2 := measureReal_union_le (μ := Measure.pi ν) Ω_opᶜ Ω_midᶜ
    linarith
  refine ⟨Ω_edge, (hΩop_meas.inter hΩm_meas).inter hΩo_meas, hprob, fun x hx ↦ ?_⟩
  rcases hx with ⟨⟨hxop, hxm⟩, hxo⟩
  have hbd_M1 : ∀ k, |(isHermitian_symMatrixOfUpper x).eigenvalues₀ k| ≤ M_1 := fun k ↦ by
    have h1 : |(isHermitian_symMatrixOfUpper x).eigenvalues₀ k| ≤
        8 * Real.sqrt ((N : ℝ) * (K' : ℝ)) := le_of_lt (Set.mem_iInter.mp hxop k)
    have h2 : (N : ℝ) * (K' : ℝ) ≤ C₁ := by simpa [Real.rpow_zero] using hNK'
    calc |(isHermitian_symMatrixOfUpper x).eigenvalues₀ k|
        ≤ 8 * Real.sqrt ((N : ℝ) * (K' : ℝ)) := h1
      _ ≤ 8 * Real.sqrt C₁ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) (by norm_num)
      _ ≤ M_1 := le_max_right _ _
  have hspec5 := hΩm_spec x hxm hbd_M1
  have hηmax_ge1 : 1 ≤ η_max := (by norm_num : (1 : ℝ) ≤ 4000).trans (le_max_left _ _)
  have hedge := edge_spectral_exclusion_of_optimal_law hN2 hτ_pos hτ_le (hN_τ N (by omega))
    (isHermitian_symMatrixOfUpper x) hspec5
    (fun z hre hlo hhi ↦
      let h := hΩo_law x hxo z hre hlo (hhi.trans hηmax_ge1)
      ⟨h.2.2.2.1, h.2.2.2.2⟩)
  refine ⟨hedge, fun z hre hlo hhi ↦ ?_⟩
  have h := hΩo_law x hxo z hre hlo hhi
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Combined optimal local law and sharp spectral edge exclusion for bounded-entry ensembles**
(covering truncated Wigner matrices): whenever `|r| ≤ C_R N^{-1/2 + δ}` a.e. with
`0 ≤ δ < τ / 160`, there exists a measurable event `Ω_edge` with
`(Measure.pi ν).real Ω_edgeᶜ ≤ N^{-D}` on which all eigenvalues lie in
`[-(2 + N^{-2/3 + 3 τ}), 2 + N^{-2/3 + 3 τ}]` and the optimal local semicircle law holds on
`[-5, 5] × [N^{-1 + τ}, localLawEtaMax c₁ c₂]`. -/
theorem spectral_edge_exclusion_of_bounded_pi {c₁ c₂ c₃ C_R δ τ D : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hCR : 0 < C_R)
    (_hδ_nn : 0 ≤ δ) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / 6) (hδ_lt : δ < τ / 160) (hD_pos : 0 < D) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N →
      ∀ (ν : {ij : Fin N × Fin N // ij.1 ≤ ij.2} → Measure ℝ)
        [∀ e, IsProbabilityMeasure (ν e)],
        (∀ e, ∫ r, r ∂(ν e) = 0) →
        (∀ i j : Fin N, i ≠ j → c₁ / (N : ℝ) ≤ ∫ r, r ^ 2 ∂(ν (upperIdx i j))) →
        (∀ i j : Fin N, ∫ r, r ^ 2 ∂(ν (upperIdx i j)) ≤ c₂ / (N : ℝ)) →
        (∀ i : Fin N,
          |∑ j : Fin N, (∫ r, r ^ 2 ∂(ν (upperIdx i j))) - 1| ≤ c₃ / (N : ℝ)) →
        (∀ e, ∀ᵐ r ∂(ν e), |r| ≤ C_R * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ)) →
        let η_min : ℝ := (N : ℝ) ^ (-(1 : ℝ) + τ)
        let η_max : ℝ := localLawEtaMax c₁ c₂
        ∃ Ω_edge : Set ({ij : Fin N × Fin N // ij.1 ≤ ij.2} → ℝ),
          MeasurableSet Ω_edge ∧
          (Measure.pi ν).real Ω_edgeᶜ ≤ (N : ℝ) ^ (-D) ∧
          ∀ x ∈ Ω_edge,
            (∀ k : Fin (Fintype.card (Fin N)),
              |(isHermitian_symMatrixOfUpper x).eigenvalues₀ k| ≤
                2 + (N : ℝ) ^ (-(2 / 3 : ℝ) + 3 * τ)) ∧
            (∀ z : ℂ, |z.re| ≤ 5 → η_min ≤ z.im → z.im ≤ η_max →
              let A := symMatrixOfUpper x
              let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (A - z • 1)⁻¹ i i
              let Ψ : ℝ := localLawControl N z
              ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤
                (N : ℝ) ^ (τ / 2) / ((N : ℝ) * z.im) ∧
              (∀ i : Fin N, ‖(A - z • 1)⁻¹ i i -
                resolventTransform (semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ (τ / 2) * Ψ) ∧
              (∀ i j : Fin N, i ≠ j → ‖(A - z • 1)⁻¹ i j‖ ≤ (N : ℝ) ^ (τ / 2) * Ψ)) := by
  have hδ_200 : δ < 1 / 200 := by linarith
  set M_1 : ℝ := max 5 (2 * (1 + 8 * c₂))
  have hM1 : 5 ≤ M_1 := le_max_left _ _
  obtain ⟨N_op, hN_op⟩ := coarse_operator_norm_tail_of_bounded (D + 2) hc₁ hc₂ hc₃ hCR hδ_200
  obtain ⟨N_mid, hN_mid⟩ := intermediate_spectral_exclusion_pi hc₁ hc₂ hc₃ hM1
    (σ := 2 * δ) (by linarith) (D := D + 2) (by linarith) (C_K := C_R ^ 2)
  obtain ⟨N_opt, hN_opt⟩ := PaperLib.Probability.optimal_local_semicircle_law_pi hc₁ hc₂ hc₃
    (ε := τ) (τ := τ / 2) (D := D + 2) (C_K := C_R ^ 2) (σ := 2 * δ)
    hτ_pos (by linarith) (by linarith) (by linarith)
    (by
      have hmin : min (min (τ / 2) τ) 1 = τ / 2 := by
        rw [min_eq_left (by linarith : τ / 2 ≤ τ), min_eq_left (by linarith : τ / 2 ≤ 1)]
      rw [hmin]; linarith)
  obtain ⟨N_τ, hN_τ⟩ := PaperLib.Probability.exists_nat_le_rpow (σ := τ / 4) (by linarith)
    (16 : ℝ)
  refine ⟨max 3 (max N_op (max N_mid (max N_opt N_τ))), fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hN_ge3 : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
  intro ν _ hmean hS_lo hS_le hrow hbd η_min η_max
  set M_R : ℝ := C_R * (N : ℝ) ^ (-(1 / 2 : ℝ) + δ)
  have hMR_pos : 0 < M_R := mul_pos hCR (Real.rpow_pos_of_pos hN_pos _)
  let K : ℝ≥0 := ⟨M_R ^ 2, sq_nonneg _⟩
  have hsubg (e : {ij : Fin N × Fin N // ij.1 ≤ ij.2}) : HasSubgaussianMGF id K (ν e) := by
    have hmem : ∀ᵐ r ∂(ν e), (id r : ℝ) ∈ Icc (-M_R) M_R := by
      filter_upwards [hbd e] with r hr; exact abs_le.mp hr
    have h1 := hasSubgaussianMGF_of_mem_Icc measurable_id.aemeasurable hmem
    have hpar : (‖M_R - -M_R‖₊ / 2 : ℝ≥0) ^ 2 = K := by
      apply NNReal.eq; change (‖M_R - -M_R‖ / 2) ^ 2 = M_R ^ 2
      rw [sub_neg_eq_add, ← two_mul, Real.norm_of_nonneg (by positivity)]; ring
    rw [hpar] at h1
    exact h1.congr (.of_forall fun r ↦ by simp [hmean e])
  have hNK : (N : ℝ) * (K : ℝ) ≤ C_R ^ 2 * (N : ℝ) ^ (2 * δ) := by
    change (N : ℝ) * M_R ^ 2 ≤ C_R ^ 2 * (N : ℝ) ^ (2 * δ)
    have hM2 : M_R ^ 2 = C_R ^ 2 * (N : ℝ) ^ (-1 + 2 * δ) := by
      dsimp only [M_R]
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(1 / 2 : ℝ) + δ)) 2,
        ← Real.rpow_mul hN_pos.le]
      congr 2; push_cast; ring
    have hNpow : (N : ℝ) * (N : ℝ) ^ (-1 + 2 * δ) = (N : ℝ) ^ (2 * δ) := by
      calc (N : ℝ) * (N : ℝ) ^ (-1 + 2 * δ)
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-1 + 2 * δ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (1 + (-1 + 2 * δ)) := (Real.rpow_add hN_pos _ _).symm
        _ = (N : ℝ) ^ (2 * δ) := by congr 1; ring
    rw [hM2, ← mul_assoc, mul_comm (N : ℝ) (C_R ^ 2), mul_assoc, hNpow]
  obtain ⟨Ω_op, hΩop_meas, hΩop_prob, hΩop_bd⟩ :=
    hN_op N (by omega) ν hmean hS_lo hS_le hrow hbd
  obtain ⟨Ω_mid, hΩm_meas, hΩm_prob, hΩm_spec⟩ :=
    hN_mid N (by omega) ν hsubg hmean hS_lo hS_le hrow hNK
  obtain ⟨Ω_opt, hΩo_meas, hΩo_prob, hΩo_law⟩ :=
    hN_opt N (by omega) ν hsubg hmean hS_lo hS_le hrow hNK
  have hpow3 : (N : ℝ) ^ (-(D + 2)) ≤ (N : ℝ) ^ (-D) / 3 := by
    rw [show -(D + 2) = -D - 2 by ring, Real.rpow_sub hN_pos]
    refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
    rw [Real.rpow_ofNat]; nlinarith
  let Ω_edge := Ω_op ∩ Ω_mid ∩ Ω_opt
  have hprob : (Measure.pi ν).real Ω_edgeᶜ ≤ (N : ℝ) ^ (-D) := by
    have hcompl : Ω_edgeᶜ = Ω_opᶜ ∪ Ω_midᶜ ∪ Ω_optᶜ := by simp [Ω_edge]
    rw [hcompl]
    have h1 := measureReal_union_le (μ := Measure.pi ν) (Ω_opᶜ ∪ Ω_midᶜ) Ω_optᶜ
    have h2 := measureReal_union_le (μ := Measure.pi ν) Ω_opᶜ Ω_midᶜ
    linarith
  refine ⟨Ω_edge, (hΩop_meas.inter hΩm_meas).inter hΩo_meas, hprob, fun x hx ↦ ?_⟩
  rcases hx with ⟨⟨hxop, hxm⟩, hxo⟩
  have hspec5 := hΩm_spec x hxm fun k ↦ (hΩop_bd x hxop k).trans (le_max_right _ _)
  have hηmax_ge1 : 1 ≤ η_max := (by norm_num : (1 : ℝ) ≤ 4000).trans (le_max_left _ _)
  have hedge := edge_spectral_exclusion_of_optimal_law hN2 hτ_pos hτ_le (hN_τ N (by omega))
    (isHermitian_symMatrixOfUpper x) hspec5
    (fun z hre hlo hhi ↦
      let h := hΩo_law x hxo z hre hlo (hhi.trans hηmax_ge1)
      ⟨h.2.2.2.1, h.2.2.2.2⟩)
  refine ⟨hedge, fun z hre hlo hhi ↦ ?_⟩
  have h := hΩo_law x hxo z hre hlo hhi
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end SharpEdgeExclusion

end

end ProbabilityTheory
