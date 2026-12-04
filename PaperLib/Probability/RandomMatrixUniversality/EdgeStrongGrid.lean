module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeStrongIter

/-!
# Strong Local Law Scale Inequalities & Single-Grid-Point LDI Bounds

This file factors out the algebraic parameter-scaling and single-point large-deviation
estimates for one strong-bootstrap iteration at exponent `β ∈ [0, 1 / 3]` and safety margin `ζ > 0`:

1. `strongDetConst`, `strongRConst`, `strongBConst`: explicit `N`-independent constants
   controlling `ε_det / σ²`, `ε_R / τ`, and `B_strong / (N ^ (2 ζ) * σ²)`.
2. `strong_point_scale_bounds`: proves all deterministic scale inequalities linking
   `Λ, I_G, M_off, σ, τ, ε_det, ε_F, ε_R, ε_O, S, B_strong` at any `z ∈ [3 / 2, 4] × [N^(-1+γ), 2]`.
3. `prob_strongPointLdi_at_grid_le`: proves
   `(Measure.pi E.ν).real (StrongPointLdi ...)ᶜ ≤ 33 N² N^(-D_L)`
   at any grid point `z ∈ [3 / 2, 4] × [N ^ (-1 + γ), 2]`.
-/

open MeasureTheory ProbabilityTheory Matrix Complex TauCeti.Probability Filter
open scoped BigOperators NNReal Matrix.Norms.L2Operator

namespace ProbabilityTheory

public section

/-- Explicit deterministic constant dominating `ε_det / σ²` on `[3 / 2, 4] × [N ^ (-1 + γ), 2]`. -/
noncomputable def strongDetConst (c₂ c₃ C_B C_M C_v : ℝ) : ℝ :=
  C_M + c₃ + c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) +
    8 * c₂ + 60840 * c₂ + 6 * C_v + 13 * C_M

/-- Definition lemma for `strongDetConst`. -/
@[simp] theorem strongDetConst_def (c₂ c₃ C_B C_M C_v : ℝ) :
    strongDetConst c₂ c₃ C_B C_M C_v =
      C_M + c₃ + c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) +
        8 * c₂ + 60840 * c₂ + 6 * C_v + 13 * C_M := by rfl

/-- Explicit deterministic constant dominating `ε_R / τ` on `[3 / 2, 4] × [N ^ (-1 + γ), 2]`. -/
noncomputable def strongRConst (c₂ c₃ C_B C_M C_v : ℝ) : ℝ :=
  strongDetConst c₂ c₃ C_B C_M C_v + Real.sqrt C_M + 6

/-- Definition lemma for `strongRConst`. -/
theorem strongRConst_def (c₂ c₃ C_B C_M C_v : ℝ) :
    strongRConst c₂ c₃ C_B C_M C_v =
      strongDetConst c₂ c₃ C_B C_M C_v + Real.sqrt C_M + 6 := by rfl

/-- Explicit deterministic constant dominating the non-fluctuation-average part of
`B_strong / (N^(2ζ) σ²)`. -/
noncomputable def strongBConst (c₁ c₂ c₃ C_B C_M C_v : ℝ) : ℝ :=
  let c₀ := min c₁ (1 / 2)
  let C_det := strongDetConst c₂ c₃ C_B C_M C_v
  let C_R := strongRConst c₂ c₃ C_B C_M C_v
  19 * (2 * C_det + 2352 + (12 + 112507 * (768 / c₀) ^ 2) * C_R ^ 2 + 50001 * (62 + 3 * c₃) ^ 2)

/-- Definition lemma for `strongBConst`. -/
theorem strongBConst_def (c₁ c₂ c₃ C_B C_M C_v : ℝ) :
    strongBConst c₁ c₂ c₃ C_B C_M C_v =
      19 * (2 * strongDetConst c₂ c₃ C_B C_M C_v + 2352 +
        (12 + 112507 * (768 / min c₁ (1 / 2)) ^ 2) * (strongRConst c₂ c₃ C_B C_M C_v) ^ 2 +
        50001 * (62 + 3 * c₃) ^ 2) := by rfl

end

/-- Part 1 of `strong_point_scale_bounds`: elementary bounds on `σ`, `I_G / (N η)`,
`M_off`, and `180 z.re Λ`. -/
private theorem strong_scale_part1 {N : ℕ} {ε γ ρ₀ β : ℝ}
    (hN16 : 16 ≤ N) (hε : 0 < ε) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hρ₀ : ρ₀ = min (γ / 8) (1 / 12)) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 3)
    (hN_ρ : 720 * (N : ℝ) ^ (-ρ₀) ≤ 1)
    {z : ℂ} (hre4 : z.re ≤ 4) (hη_lo : (N : ℝ) ^ (-1 + γ) ≤ z.im) :
    let Λ : ℝ := min ((N : ℝ) ^ (-ρ₀)) ((N : ℝ) ^ β * edgeControl N ε z)
    let I_G : ℝ := 90 * (resolventTransform (semicircleReal 0 1) z).im + 2 * Λ +
      (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε)
    let M_off : ℝ := 3 * (Λ + 192 * (N : ℝ) ^ (-stage2OffExp ε))
    let σ : ℝ := min ((N : ℝ) ^ (-2 * ρ₀)) ((N : ℝ) ^ (β / 2) * edgeControl N ε z)
    (0 < σ ∧ (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) ≤ σ ∧ 1 / ((N : ℝ) * z.im) ≤ σ ∧
      1 / Real.sqrt N ≤ σ ∧ σ ≤ 1) ∧
    (I_G / ((N : ℝ) * z.im) ≤ 169 * σ ^ 2 ∧ Real.sqrt (I_G / ((N : ℝ) * z.im)) ≤ 13 * σ ∧
      3 * (N : ℝ) ^ (-stage2OffExp ε) * M_off ≤ 1737 * σ ∧ 180 * z.re * Λ ≤ 1) := by
  intro Λ I_G M_off σ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hz_pos : 0 < z.im := lt_of_lt_of_le (by positivity) hη_lo
  have hδ₂_pos : 0 < stage2Delta ε := by
    rw [stage2Delta_def]; have := lt_min hε zero_lt_one; positivity
  have hδ₂_le : stage2Delta ε ≤ 1 / 48 := by
    rw [stage2Delta_def]; have := min_le_right ε 1; linarith
  have hρ₀_pos : 0 < ρ₀ := by rw [hρ₀]; exact lt_min (by positivity) (by norm_num)
  have hρ₀_γ : ρ₀ ≤ γ / 8 := by rw [hρ₀]; exact min_le_left _ _
  have hρ₀_12 : ρ₀ ≤ 1 / 12 := by rw [hρ₀]; exact min_le_right _ _
  have hNη_ge : (N : ℝ) ^ γ ≤ (N : ℝ) * z.im := by
    calc (N : ℝ) ^ γ = (N : ℝ) * (N : ℝ) ^ (-1 + γ) := by
          conv_lhs => rw [show γ = 1 + (-1 + γ) by ring, Real.rpow_add hNpos, Real.rpow_one]
      _ ≤ (N : ℝ) * z.im := mul_le_mul_of_nonneg_left hη_lo hNpos.le
  have hNη_pos : 0 < (N : ℝ) * z.im := mul_pos hNpos hz_pos
  have hinv_Nη : 1 / ((N : ℝ) * z.im) ≤ (N : ℝ) ^ (-γ) := by
    rw [Real.rpow_neg hNpos.le, one_div]; exact inv_anti₀ (by positivity) hNη_ge
  have hΨ_ge1 : 1 / ((N : ℝ) * z.im) ≤ edgeControl N ε z := by
    rw [edgeControl_def, edgePsi_def]
    have := Real.sqrt_nonneg ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im))
    have : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) := by positivity
    linarith
  have hΨ_ge2 : (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) ≤ edgeControl N ε z := by
    rw [edgeControl_def, edgePsi_def]
    have := Real.sqrt_nonneg ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im))
    have : 0 ≤ 1 / ((N : ℝ) * z.im) := by positivity
    linarith
  have hΨ_ge_im : Real.sqrt ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) ≤
      edgeControl N ε z := by
    rw [edgeControl_def, edgePsi_def]; have : 0 ≤ 1 / ((N : ℝ) * z.im) := by positivity
    have : 0 ≤ (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) := by positivity
    linarith
  have hΨ_pos : 0 < edgeControl N ε z :=
    (by positivity : (0 : ℝ) < 1 / ((N : ℝ) * z.im)).trans_le hΨ_ge1
  have hNβ2_ge1 : 1 ≤ (N : ℝ) ^ (β / 2) := Real.one_le_rpow hN1 (by linarith)
  have hNβ_ge1 : 1 ≤ (N : ℝ) ^ β := Real.one_le_rpow hN1 hβ0
  have hσ_pos : 0 < σ := lt_min (by positivity) (by positivity)
  have hσ_ge_diag : (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) ≤ σ :=
    le_min (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
      (hΨ_ge2.trans (le_mul_of_one_le_left hΨ_pos.le hNβ2_ge1))
  have hσ_ge_Nη : 1 / ((N : ℝ) * z.im) ≤ σ :=
    le_min (hinv_Nη.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)))
      (hΨ_ge1.trans (le_mul_of_one_le_left hΨ_pos.le hNβ2_ge1))
  have hσ_ge_rtN : 1 / Real.sqrt N ≤ σ := by
    have h1 : 1 / Real.sqrt N ≤ (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hNpos.le]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    exact h1.trans hσ_ge_diag
  have hσ_le1 : σ ≤ 1 :=
    (min_le_left _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith))
  have hΛ_le1 : Λ ≤ 1 :=
    (min_le_left _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith))
  have hIG_div : I_G / ((N : ℝ) * z.im) ≤ 169 * σ ^ 2 := by
    have hm_im : (resolventTransform (semicircleReal 0 1) z).im ≤ 1 := by
      have h1 := (edge_norm_resolventTransform_semicircleReal_lt_one hz_pos).le
      exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans h1
    have hm_nn : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im :=
      (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz_pos).le
    have hsq_min : σ ^ 2 = min ((N : ℝ) ^ (-4 * ρ₀)) ((N : ℝ) ^ β * (edgeControl N ε z) ^ 2) := by
      have heq1 : ((N : ℝ) ^ (-2 * ρ₀)) ^ 2 = (N : ℝ) ^ (-4 * ρ₀) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
      have heq2 : ((N : ℝ) ^ (β / 2) * edgeControl N ε z) ^ 2 =
          (N : ℝ) ^ β * (edgeControl N ε z) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
        congr 2; push_cast; ring
      dsimp only [σ]
      by_cases hle : (N : ℝ) ^ (-2 * ρ₀) ≤ (N : ℝ) ^ (β / 2) * edgeControl N ε z
      · rw [min_eq_left hle, heq1, min_eq_left]
        rw [← heq1, ← heq2]; exact pow_le_pow_left₀ (by positivity) hle 2
      · push Not at hle
        rw [min_eq_right hle.le, heq2, min_eq_right]
        rw [← heq1, ← heq2]; exact pow_le_pow_left₀ (by positivity) hle.le 2
    rw [hsq_min, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 169)]
    refine le_min ?_ ?_
    · have hIG_le : I_G ≤ 93 := by
        have h3 : (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
        dsimp only [I_G]; linarith
      calc I_G / ((N : ℝ) * z.im) = I_G * (1 / ((N : ℝ) * z.im)) := by ring
        _ ≤ 93 * (N : ℝ) ^ (-γ) := mul_le_mul hIG_le hinv_Nη (by positivity) (by norm_num)
        _ ≤ 169 * (N : ℝ) ^ (-4 * ρ₀) := mul_le_mul (by norm_num)
            (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by positivity) (by norm_num)
    · have ht1 : (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im) ≤
          (N : ℝ) ^ β * (edgeControl N ε z) ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hΨ_ge_im 2
        rw [Real.sq_sqrt (div_nonneg hm_nn hNη_pos.le)] at hsq
        exact hsq.trans (le_mul_of_one_le_left (sq_nonneg _) hNβ_ge1)
      have ht2 : Λ / ((N : ℝ) * z.im) ≤ (N : ℝ) ^ β * (edgeControl N ε z) ^ 2 := by
        calc Λ / ((N : ℝ) * z.im) = Λ * (1 / ((N : ℝ) * z.im)) := by ring
          _ ≤ ((N : ℝ) ^ β * edgeControl N ε z) * edgeControl N ε z :=
              mul_le_mul (min_le_right _ _) hΨ_ge1 (by positivity) (by positivity)
          _ = (N : ℝ) ^ β * (edgeControl N ε z) ^ 2 := by ring
      have ht3 : (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) / ((N : ℝ) * z.im) ≤
          (N : ℝ) ^ β * (edgeControl N ε z) ^ 2 := by
        calc (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) / ((N : ℝ) * z.im)
            = (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) * (1 / ((N : ℝ) * z.im)) := by ring
          _ ≤ edgeControl N ε z * edgeControl N ε z :=
              mul_le_mul hΨ_ge2 hΨ_ge1 (by positivity) hΨ_pos.le
          _ = (edgeControl N ε z) ^ 2 := (sq _).symm
          _ ≤ (N : ℝ) ^ β * (edgeControl N ε z) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hNβ_ge1
      have hdiv_eq : I_G / ((N : ℝ) * z.im) =
          90 * ((resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im)) +
          2 * (Λ / ((N : ℝ) * z.im)) +
          ((N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) / ((N : ℝ) * z.im)) := by
        dsimp only [I_G]; ring
      rw [hdiv_eq]
      have : 0 ≤ (N : ℝ) ^ β * (edgeControl N ε z) ^ 2 := by positivity
      linarith only [ht1, ht2, ht3, this]
  have hrt_IG : Real.sqrt (I_G / ((N : ℝ) * z.im)) ≤ 13 * σ := by
    have h1 : 169 * σ ^ 2 = (13 * σ) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt (hIG_div.trans_eq h1)).trans_eq (Real.sqrt_sq (by positivity))
  have hoff_bd : 3 * (N : ℝ) ^ (-stage2OffExp ε) * M_off ≤ 1737 * σ := by
    have h1 : 3 * (N : ℝ) ^ (-stage2OffExp ε) * (3 * Λ) ≤ 9 * σ := by
      have hprod : (N : ℝ) ^ (-stage2OffExp ε) * Λ ≤ σ := by
        refine le_min ?_ ?_
        · calc (N : ℝ) ^ (-stage2OffExp ε) * Λ
              ≤ (N : ℝ) ^ (-stage2OffExp ε) * (N : ℝ) ^ (-ρ₀) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
            _ = (N : ℝ) ^ (-stage2OffExp ε - ρ₀) := by rw [← Real.rpow_add hNpos, sub_eq_add_neg]
            _ ≤ (N : ℝ) ^ (-2 * ρ₀) := Real.rpow_le_rpow_of_exponent_le hN1
                (by rw [stage2OffExp_def]; linarith)
        · calc (N : ℝ) ^ (-stage2OffExp ε) * Λ
              ≤ (N : ℝ) ^ (-stage2OffExp ε) * ((N : ℝ) ^ β * edgeControl N ε z) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
            _ = (N : ℝ) ^ (β - stage2OffExp ε) * edgeControl N ε z := by
                rw [← mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
            _ ≤ (N : ℝ) ^ (β / 2) * edgeControl N ε z :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN1
                  (by rw [stage2OffExp_def]; linarith)) hΨ_pos.le
      nlinarith only [hprod]
    have h2 : 3 * (N : ℝ) ^ (-stage2OffExp ε) * (3 * (192 * (N : ℝ) ^ (-stage2OffExp ε))) ≤
        1728 * σ := by
      have hsq : ((N : ℝ) ^ (-stage2OffExp ε)) ^ 2 =
          (N : ℝ) ^ (-(1 : ℝ) / 3 - 2 * stage2Delta ε) := by
        rw [sq, ← Real.rpow_add hNpos, stage2OffExp_def]; congr 1; ring
      have hle : (N : ℝ) ^ (-(1 : ℝ) / 3 - 2 * stage2Delta ε) ≤ σ :=
        (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)).trans hσ_ge_diag
      have hrew : 3 * (N : ℝ) ^ (-stage2OffExp ε) * (3 * (192 * (N : ℝ) ^ (-stage2OffExp ε))) =
          1728 * ((N : ℝ) ^ (-stage2OffExp ε)) ^ 2 := by ring
      rw [hrew, hsq]; linarith
    dsimp only [M_off]; linarith only [h1, h2]
  have h180 : 180 * z.re * Λ ≤ 1 := by
    calc 180 * z.re * Λ ≤ 180 * 4 * (N : ℝ) ^ (-ρ₀) :=
          mul_le_mul (by linarith) (min_le_left _ _) (le_min (by positivity) (by positivity))
            (by norm_num)
      _ = 720 * (N : ℝ) ^ (-ρ₀) := by ring
      _ ≤ 1 := hN_ρ
  exact ⟨⟨hσ_pos, hσ_ge_diag, hσ_ge_Nη, hσ_ge_rtN, hσ_le1⟩, ⟨hIG_div, hrt_IG, hoff_bd, h180⟩⟩

/-- Part 2a of `strong_point_scale_bounds`: bounds on `ε_det, ε_F, ε_R, ε_O, S`. -/
private theorem strong_scale_part2a {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v ζ : ℝ}
    (hN16 : 16 ≤ N) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hε : 0 < ε)
    (hC_B : 0 < C_B) (hC_M : 0 < C_M) (hC_v : 0 < C_v) (hζ : 0 < ζ)
    (hN_O : 8 * (1 + 13 * Real.sqrt C_M) ≤ (N : ℝ) ^ ζ)
    {z : ℂ} (hre : 3 / 2 ≤ z.re) (hre4 : z.re ≤ 4) (hz_pos : 0 < z.im)
    {I_G σ : ℝ} (hIG_nn : 0 ≤ I_G)
    (hσ_pos : 0 < σ) (hσ_ge_diag : (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) ≤ σ)
    (hσ_ge_rtN : 1 / Real.sqrt N ≤ σ) (hσ_le1 : σ ≤ 1)
    (hIG_div : I_G / ((N : ℝ) * z.im) ≤ 169 * σ ^ 2)
    (hrt_IG : Real.sqrt (I_G / ((N : ℝ) * z.im)) ≤ 13 * σ) :
    let τ : ℝ := (N : ℝ) ^ ζ * σ
    let ε_det : ℝ := C_M / N + c₃ / N +
      c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) *
        (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) +
      12 * c₂ / (N * z.re) + 90 * c₂ * z.re * I_G / (N * z.im) +
      8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re +
      (C_M / N) * Real.sqrt (I_G / (N * z.im))
    let ε_F : ℝ := 2 * (N : ℝ) ^ (-stage2DiagExp ε) + τ + τ + 2 * τ
    let ε_R : ℝ := ε_det + Real.sqrt C_M / N + ε_F
    let ε_O : ℝ := (12 / z.re) * (τ + Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im)))
    let S : ℝ := ε_F + 56 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) + 3 * c₃ / N
    ε_det ≤ strongDetConst c₂ c₃ C_B C_M C_v * σ ^ 2 ∧
    ε_F ≤ 6 * τ ∧
    ε_R ≤ strongRConst c₂ c₃ C_B C_M C_v * τ ∧
    ε_O ≤ (N : ℝ) ^ ζ * τ ∧
    S ≤ (62 + 3 * c₃) * τ ∧
    (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) ≤ σ ^ 2 ∧
    0 ≤ ε_R ∧ 0 ≤ S := by
  intro τ ε_det ε_F ε_R ε_O S
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  have hNζ_ge1 : 1 ≤ (N : ℝ) ^ ζ := Real.one_le_rpow hN1 hζ.le
  have hσ2_le : σ ^ 2 ≤ σ := by nlinarith only [hσ_pos, hσ_le1]
  have h1N_σ2 : 1 / (N : ℝ) ≤ σ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hσ_ge_rtN 2
    rwa [div_pow, one_pow, Real.sq_sqrt hNpos.le] at hsq
  have h1N_σ : 1 / (N : ℝ) ≤ σ := h1N_σ2.trans hσ2_le
  have h23_σ2 : (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) ≤ σ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hσ_ge_diag 2
    rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le] at hsq
    refine (Real.rpow_le_rpow_of_exponent_le hN1 ?_).trans hsq
    rw [stage2Delta_def]; push_cast; linarith [lt_min hε zero_lt_one]
  have h24_σ2 : (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) ≤ σ ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [lt_min hε zero_lt_one])).trans h23_σ2
  have hεdet_bd : ε_det ≤ strongDetConst c₂ c₃ C_B C_M C_v * σ ^ 2 := by
    have t1 : C_M / N ≤ C_M * σ ^ 2 := by
      rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left h1N_σ2 hC_M.le
    have t2 : c₃ / N ≤ c₃ * σ ^ 2 := by
      rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left h1N_σ2 hc₃
    have t3 : c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) *
        (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) ≤
        c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) * σ ^ 2 :=
      mul_le_mul_of_nonneg_left h23_σ2 (by positivity)
    have t4 : 12 * c₂ / (N * z.re) ≤ 8 * c₂ * σ ^ 2 := by
      calc 12 * c₂ / (N * z.re) ≤ 12 * c₂ / (N * (3 / 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_left hre hNpos.le)
        _ = 8 * c₂ * (1 / N) := by ring
        _ ≤ 8 * c₂ * σ ^ 2 := mul_le_mul_of_nonneg_left h1N_σ2 (by positivity)
    have t5 : 90 * c₂ * z.re * I_G / (N * z.im) ≤ 60840 * c₂ * σ ^ 2 := by
      calc 90 * c₂ * z.re * I_G / (N * z.im) = (90 * c₂ * z.re) * (I_G / (N * z.im)) := by ring
        _ ≤ (90 * c₂ * 4) * (169 * σ ^ 2) :=
            mul_le_mul (by nlinarith only [hc₂, hre4]) hIG_div (by positivity) (by positivity)
        _ = 60840 * c₂ * σ ^ 2 := by ring
    have t6 : 8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re ≤ 6 * C_v * σ ^ 2 := by
      calc 8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re
          ≤ 8 * C_v * σ ^ 2 / (3 / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h24_σ2 (by positivity))
              (by norm_num) hre
        _ ≤ 6 * C_v * σ ^ 2 := by nlinarith only [hC_v, sq_nonneg σ]
    have t7 : (C_M / N) * Real.sqrt (I_G / (N * z.im)) ≤ 13 * C_M * σ ^ 2 := by
      calc (C_M / N) * Real.sqrt (I_G / (N * z.im))
          = (C_M * (1 / N)) * Real.sqrt (I_G / (N * z.im)) := by ring
        _ ≤ (C_M * σ) * (13 * σ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1N_σ hC_M.le) hrt_IG (Real.sqrt_nonneg _)
              (by positivity)
        _ = 13 * C_M * σ ^ 2 := by ring
    rw [strongDetConst_def]; dsimp only [ε_det]
    linarith only [t1, t2, t3, t4, t5, t6, t7]
  have hσ_le_τ : σ ≤ τ := le_mul_of_one_le_left hσ_pos.le hNζ_ge1
  have hdiag_le_σ : (N : ℝ) ^ (-stage2DiagExp ε) ≤ σ :=
    (Real.rpow_le_rpow_of_exponent_le hN1 (by
      rw [stage2DiagExp_def, stage2Delta_def]; linarith [lt_min hε zero_lt_one])).trans hσ_ge_diag
  have hεF_bd : ε_F ≤ 6 * τ := by
    dsimp only [ε_F]; linarith only [hdiag_le_σ, hσ_le_τ]
  have hεR_bd : ε_R ≤ strongRConst c₂ c₃ C_B C_M C_v * τ := by
    have hdet_τ : ε_det ≤ strongDetConst c₂ c₃ C_B C_M C_v * τ :=
      hεdet_bd.trans (mul_le_mul_of_nonneg_left (hσ2_le.trans hσ_le_τ)
        (by rw [strongDetConst_def]; positivity))
    have hCM_τ : Real.sqrt C_M / N ≤ Real.sqrt C_M * τ := by
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul_of_nonneg_left (h1N_σ.trans hσ_le_τ) (Real.sqrt_nonneg _)
    rw [strongRConst_def]; dsimp only [ε_R]; linarith only [hdet_τ, hCM_τ, hεF_bd]
  have hεO_bd : ε_O ≤ (N : ℝ) ^ ζ * τ := by
    have hrt_CM : Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im)) ≤ 13 * Real.sqrt C_M * σ := by
      have hrew : C_M * I_G / ((N : ℝ) ^ 2 * z.im) = (C_M / N) * (I_G / (N * z.im)) := by ring
      rw [hrew, Real.sqrt_mul (by positivity)]
      have h1 : Real.sqrt (C_M / N) ≤ Real.sqrt C_M :=
        Real.sqrt_le_sqrt (div_le_self hC_M.le hN1)
      exact (mul_le_mul h1 hrt_IG (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)
    have h12 : 12 / z.re ≤ 8 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h1 : τ + Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im)) ≤ (1 + 13 * Real.sqrt C_M) * τ := by
      nlinarith only [hrt_CM, hσ_le_τ, Real.sqrt_nonneg C_M]
    calc ε_O ≤ 8 * ((1 + 13 * Real.sqrt C_M) * τ) :=
          mul_le_mul h12 h1 (by dsimp only [τ]; positivity) (by norm_num)
      _ = (8 * (1 + 13 * Real.sqrt C_M)) * τ := by ring
      _ ≤ (N : ℝ) ^ ζ * τ := mul_le_mul_of_nonneg_right hN_O (by dsimp only [τ]; positivity)
  have hS_bd : S ≤ (62 + 3 * c₃) * τ := by
    have h1 : (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) ≤ τ :=
      ((Real.rpow_le_rpow_of_exponent_le hN1 (by
        rw [stage2Delta_def]; linarith [lt_min hε zero_lt_one])).trans hσ_ge_diag).trans hσ_le_τ
    have h2 : 3 * c₃ / N ≤ 3 * c₃ * τ := by
      rw [show 3 * c₃ / (N : ℝ) = 3 * c₃ * (1 / N) by ring]
      exact mul_le_mul_of_nonneg_left (h1N_σ.trans hσ_le_τ) (by positivity)
    dsimp only [S]; linarith only [hεF_bd, h1, h2]
  have hεR_nn : 0 ≤ ε_R := by dsimp only [ε_R, ε_det, ε_F, τ]; positivity
  have hS_nn : 0 ≤ S := by dsimp only [S, ε_F, τ]; positivity
  exact ⟨hεdet_bd, hεF_bd, hεR_bd, hεO_bd, hS_bd, h24_σ2, hεR_nn, hS_nn⟩

/-- Part 2b of `strong_point_scale_bounds`: abstract contraction bounds on `B_strong`,
in-block error, and off-block error. -/
private theorem strong_scale_part2b {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v ρ₀ β ζ : ℝ}
    (hN16 : 16 ≤ N) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hC_B : 0 < C_B) (hC_M : 0 < C_M) (hC_v : 0 < C_v)
    (hζ : 0 < ζ) (hζ_ρ : ζ ≤ ρ₀ / 20)
    (hN_B : strongBConst c₁ c₂ c₃ C_B C_M C_v ≤ (N : ℝ) ^ (3 * ζ))
    (hN_20 : 20 ≤ (N : ℝ) ^ ζ)
    (hN_R : 595 + (12288 / min c₁ (1 / 2) + 24) * strongRConst c₂ c₃ C_B C_M C_v ≤
      (N : ℝ) ^ (2 * ζ))
    {z : ℂ} {σ ε_det ε_R ε_O S : ℝ}
    (hσ_pos : 0 < σ)
    (hσ_def : σ = min ((N : ℝ) ^ (-2 * ρ₀)) ((N : ℝ) ^ (β / 2) * edgeControl N ε z))
    (hεdet_bd : ε_det ≤ strongDetConst c₂ c₃ C_B C_M C_v * σ ^ 2)
    (hεR_bd : ε_R ≤ strongRConst c₂ c₃ C_B C_M C_v * ((N : ℝ) ^ ζ * σ))
    (hεO_bd : ε_O ≤ (N : ℝ) ^ ζ * ((N : ℝ) ^ ζ * σ))
    (hS_bd : S ≤ (62 + 3 * c₃) * ((N : ℝ) ^ ζ * σ))
    (h24_σ2 : (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) ≤ σ ^ 2)
    (hεR_nn : 0 ≤ ε_R) (hS_nn : 0 ≤ S) :
    19 * ((N : ℝ) ^ (5 * ζ) * σ ^ 2 + 2 * ε_det + 12 * ε_R ^ 2 +
      2352 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) +
      112507 * (768 / min c₁ (1 / 2)) ^ 2 * ε_R ^ 2 + 50001 * S ^ 2) ≤
      (N : ℝ) ^ (6 * ζ) * σ ^ 2 ∧
    17 * (35 * Real.sqrt ((N : ℝ) ^ (6 * ζ) * σ ^ 2)) + (12288 / min c₁ (1 / 2) + 24) * ε_R ≤
      min ((N : ℝ) ^ (-ρ₀)) ((N : ℝ) ^ (β / 2 + 5 * ζ) * edgeControl N ε z) ∧
    ε_O ≤ min ((N : ℝ) ^ (-ρ₀)) ((N : ℝ) ^ (β / 2 + 5 * ζ) * edgeControl N ε z) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  set c₀ : ℝ := min c₁ (1 / 2)
  have hc₀_pos : 0 < c₀ := lt_min hc₁ (by norm_num)
  have hτ_sq : ((N : ℝ) ^ ζ * σ) ^ 2 = (N : ℝ) ^ (2 * ζ) * σ ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ζ), ← Real.rpow_mul hNpos.le]
    congr 2; push_cast; ring
  have hN2ζ_ge1 : 1 ≤ (N : ℝ) ^ (2 * ζ) := Real.one_le_rpow hN1 (by linarith)
  have hεR2 : ε_R ^ 2 ≤ (strongRConst c₂ c₃ C_B C_M C_v) ^ 2 * ((N : ℝ) ^ (2 * ζ) * σ ^ 2) := by
    rw [← hτ_sq, ← mul_pow]; exact pow_le_pow_left₀ hεR_nn hεR_bd 2
  have hS2 : S ^ 2 ≤ (62 + 3 * c₃) ^ 2 * ((N : ℝ) ^ (2 * ζ) * σ ^ 2) := by
    rw [← hτ_sq, ← mul_pow]; exact pow_le_pow_left₀ hS_nn hS_bd 2
  have hdet2 : ε_det ≤ strongDetConst c₂ c₃ C_B C_M C_v * ((N : ℝ) ^ (2 * ζ) * σ ^ 2) :=
    hεdet_bd.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) hN2ζ_ge1)
      (by rw [strongDetConst_def]; positivity))
  have h24_2 : (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) ≤ (N : ℝ) ^ (2 * ζ) * σ ^ 2 :=
    h24_σ2.trans (le_mul_of_one_le_left (sq_nonneg _) hN2ζ_ge1)
  have hrest : 19 * (2 * ε_det + 12 * ε_R ^ 2 + 2352 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) +
      112507 * (768 / c₀) ^ 2 * ε_R ^ 2 + 50001 * S ^ 2) ≤
      strongBConst c₁ c₂ c₃ C_B C_M C_v * ((N : ℝ) ^ (2 * ζ) * σ ^ 2) := by
    rw [strongBConst_def]
    have hcoeff : 0 ≤ 12 + 112507 * (768 / c₀) ^ 2 := by positivity
    have hRbd := mul_le_mul_of_nonneg_left hεR2 hcoeff
    nlinarith only [hdet2, h24_2, hRbd, hS2]
  have hrest2 : strongBConst c₁ c₂ c₃ C_B C_M C_v * ((N : ℝ) ^ (2 * ζ) * σ ^ 2) ≤
      (N : ℝ) ^ (5 * ζ) * σ ^ 2 := by
    calc _ ≤ (N : ℝ) ^ (3 * ζ) * ((N : ℝ) ^ (2 * ζ) * σ ^ 2) :=
          mul_le_mul_of_nonneg_right hN_B (by positivity)
      _ = (N : ℝ) ^ (5 * ζ) * σ ^ 2 := by
          rw [← mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
  have hB_le20 : 19 * ((N : ℝ) ^ (5 * ζ) * σ ^ 2 + 2 * ε_det + 12 * ε_R ^ 2 +
      2352 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) +
      112507 * (768 / c₀) ^ 2 * ε_R ^ 2 + 50001 * S ^ 2) ≤
      20 * ((N : ℝ) ^ (5 * ζ) * σ ^ 2) := by linarith only [hrest, hrest2]
  have hB_bd : 19 * ((N : ℝ) ^ (5 * ζ) * σ ^ 2 + 2 * ε_det + 12 * ε_R ^ 2 +
      2352 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) +
      112507 * (768 / c₀) ^ 2 * ε_R ^ 2 + 50001 * S ^ 2) ≤
      (N : ℝ) ^ (6 * ζ) * σ ^ 2 := by
    calc _ ≤ (N : ℝ) ^ ζ * ((N : ℝ) ^ (5 * ζ) * σ ^ 2) :=
          hB_le20.trans (mul_le_mul_of_nonneg_right hN_20 (by positivity))
      _ = (N : ℝ) ^ (6 * ζ) * σ ^ 2 := by
          rw [← mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
  have hN5ζ_σ : (N : ℝ) ^ (5 * ζ) * σ ≤
      min ((N : ℝ) ^ (-ρ₀)) ((N : ℝ) ^ (β / 2 + 5 * ζ) * edgeControl N ε z) := by
    rw [hσ_def, mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ (5 * ζ))]
    refine min_le_min ?_ ?_
    · rw [← Real.rpow_add hNpos]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    · rw [← mul_assoc, ← Real.rpow_add hNpos, show 5 * ζ + β / 2 = β / 2 + 5 * ζ by ring]
  have hrt6 : Real.sqrt ((N : ℝ) ^ (6 * ζ) * σ ^ 2) = (N : ℝ) ^ (3 * ζ) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ_pos.le, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hNpos.le]; congr 2; ring
  have hτ_le3 : (N : ℝ) ^ ζ * σ ≤ (N : ℝ) ^ (3 * ζ) * σ :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) hσ_pos.le
  have hin_bd : 17 * (35 * Real.sqrt ((N : ℝ) ^ (6 * ζ) * σ ^ 2)) + (12288 / c₀ + 24) * ε_R ≤
      min ((N : ℝ) ^ (-ρ₀)) ((N : ℝ) ^ (β / 2 + 5 * ζ) * edgeControl N ε z) := by
    have h1 : (12288 / c₀ + 24) * ε_R ≤
        (12288 / c₀ + 24) * strongRConst c₂ c₃ C_B C_M C_v * ((N : ℝ) ^ (3 * ζ) * σ) := by
      calc (12288 / c₀ + 24) * ε_R
          ≤ (12288 / c₀ + 24) * (strongRConst c₂ c₃ C_B C_M C_v * ((N : ℝ) ^ ζ * σ)) :=
            mul_le_mul_of_nonneg_left hεR_bd (by positivity)
        _ ≤ (12288 / c₀ + 24) * strongRConst c₂ c₃ C_B C_M C_v * ((N : ℝ) ^ (3 * ζ) * σ) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hτ_le3
              (by rw [strongRConst_def, strongDetConst_def]; positivity)
    calc 17 * (35 * Real.sqrt ((N : ℝ) ^ (6 * ζ) * σ ^ 2)) + (12288 / c₀ + 24) * ε_R
        ≤ (595 + (12288 / c₀ + 24) * strongRConst c₂ c₃ C_B C_M C_v) * ((N : ℝ) ^ (3 * ζ) * σ) := by
          rw [hrt6]; linarith only [h1]
      _ ≤ (N : ℝ) ^ (2 * ζ) * ((N : ℝ) ^ (3 * ζ) * σ) :=
          mul_le_mul_of_nonneg_right hN_R (by positivity)
      _ = (N : ℝ) ^ (5 * ζ) * σ := by
          rw [← mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
      _ ≤ _ := hN5ζ_σ
  have hoff_final :
      ε_O ≤ min ((N : ℝ) ^ (-ρ₀)) ((N : ℝ) ^ (β / 2 + 5 * ζ) * edgeControl N ε z) := by
    calc ε_O ≤ (N : ℝ) ^ ζ * ((N : ℝ) ^ ζ * σ) := hεO_bd
      _ = (N : ℝ) ^ (2 * ζ) * σ := by rw [← mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
      _ ≤ (N : ℝ) ^ (5 * ζ) * σ :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) hσ_pos.le
      _ ≤ _ := hN5ζ_σ
  exact ⟨hB_bd, hin_bd, hoff_final⟩

/-- Helper bounding the 4 LDI powers `(L, M, Q, D)` by `N ^ (-D_L)`. -/
private theorem strong_ldi_four_terms {N m r : ℕ} {ε C_M C_v C_4 ζ D_L : ℝ}
    (hN16 : 16 ≤ N) (hε : 0 < ε) (hC_M : 0 < C_M) (hC_v : 0 < C_v) (hC_4 : 0 < C_4)
    (hm_exp : D_L ≤ (m : ℝ) * ζ) (hr_exp : D_L ≤ (2 : ℝ) ^ (r - 1) * ζ) (hr1 : 1 ≤ r)
    (hL_c : 8 * (m : ℝ) * (13 * Real.sqrt (2 * C_v) + 1737) ≤ (N : ℝ) ^ (ζ / 2))
    (hM_c : 8 * (m : ℝ) * (13 * Real.sqrt (2 * C_v * C_M) + 39 * Real.sqrt C_M) ≤
      (N : ℝ) ^ (ζ / 2))
    (hQ_c : quadLdiConst r * (26 * C_v + 156 * Real.sqrt (2 * C_v) + 27) ≤ (N : ℝ) ^ (ζ / 2))
    (hD_c : 8 * (m : ℝ) * (6 * Real.sqrt C_4 + 54) ≤ (N : ℝ) ^ (ζ / 2))
    {z : ℂ} (hre : 3 / 2 ≤ z.re) (hz_pos : 0 < z.im)
    {I_G M_off σ : ℝ} (hMoff_nn : 0 ≤ M_off) (hσ_pos : 0 < σ)
    (hσ_diag : (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) ≤ σ) (hσ_rtN : 1 / Real.sqrt N ≤ σ)
    (hrt_IG : Real.sqrt (I_G / ((N : ℝ) * z.im)) ≤ 13 * σ)
    (hoff_bd : 3 * (N : ℝ) ^ (-stage2OffExp ε) * M_off ≤ 1737 * σ) :
    let τ : ℝ := (N : ℝ) ^ ζ * σ
    (8 * (m : ℝ) * (Real.sqrt (2 * C_v * I_G / ((N : ℝ) * z.im)) +
        3 * (N : ℝ) ^ (-stage2OffExp ε) * M_off) / τ) ^ (2 * m) ≤ (N : ℝ) ^ (-D_L) ∧
    (8 * (m : ℝ) * (Real.sqrt (2 * C_v * C_M * I_G / ((N : ℝ) ^ 2 * z.im)) +
        3 * (N : ℝ) ^ (-stage2OffExp ε) * Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im))) / τ) ^
        (2 * m) ≤ (N : ℝ) ^ (-D_L) ∧
    (quadLdiConst r * quadLdiScale (Real.sqrt (2 * C_v / N))
        (3 * (N : ℝ) ^ (-stage2OffExp ε)) (Real.sqrt ((N : ℝ) * I_G / z.im))
        (Real.sqrt (I_G / z.im)) (Real.sqrt (I_G / z.im)) (4 / z.re) / τ) ^ (2 ^ r) ≤
        (N : ℝ) ^ (-D_L) ∧
    (8 * (m : ℝ) * (2 * Real.sqrt C_4 * (4 / z.re) / Real.sqrt N +
        18 * (N : ℝ) ^ (-2 * stage2OffExp ε) * (4 / z.re)) / τ) ^ (2 * m) ≤
        (N : ℝ) ^ (-D_L) := by
  intro τ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hN_half : (N : ℝ) ^ (ζ / 2) / (N : ℝ) ^ ζ = (N : ℝ) ^ (-(ζ / 2)) := by
    rw [← Real.rpow_sub hNpos]; congr 1; ring
  have hm_pow : ((N : ℝ) ^ (-(ζ / 2))) ^ (2 * m) ≤ (N : ℝ) ^ (-D_L) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)
  have hr_pow : ((N : ℝ) ^ (-(ζ / 2))) ^ (2 ^ r) ≤ (N : ℝ) ^ (-D_L) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    have h2r : ((2 ^ r : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (r - 1) := by
      have : 2 ^ r = 2 * 2 ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
      exact_mod_cast this
    rw [h2r]; linarith
  have hoff1 : (N : ℝ) ^ (-stage2OffExp ε) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1
      (by rw [stage2OffExp_def, stage2Delta_def]; linarith [lt_min hε zero_lt_one])
  have h4re : 4 / z.re ≤ 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hrt1 : Real.sqrt (2 * C_v * I_G / ((N : ℝ) * z.im)) ≤ 13 * Real.sqrt (2 * C_v) * σ := by
      rw [mul_div_assoc, Real.sqrt_mul (by positivity)]
      exact (mul_le_mul_of_nonneg_left hrt_IG (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hdiv : 8 * (m : ℝ) * (Real.sqrt (2 * C_v * I_G / ((N : ℝ) * z.im)) +
        3 * (N : ℝ) ^ (-stage2OffExp ε) * M_off) / τ ≤ (N : ℝ) ^ (-(ζ / 2)) := by
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      calc _ ≤ (8 * (m : ℝ) * (13 * Real.sqrt (2 * C_v) + 1737)) * σ / ((N : ℝ) ^ ζ * σ) :=
            div_le_div_of_nonneg_right (by nlinarith only [hrt1, hoff_bd, hm_nn]) hτ_pos.le
        _ = (8 * (m : ℝ) * (13 * Real.sqrt (2 * C_v) + 1737)) / (N : ℝ) ^ ζ := by
            rw [mul_div_mul_right _ _ hσ_pos.ne']
        _ ≤ (N : ℝ) ^ (ζ / 2) / (N : ℝ) ^ ζ := div_le_div_of_nonneg_right hL_c (by positivity)
        _ = (N : ℝ) ^ (-(ζ / 2)) := hN_half
    exact (pow_le_pow_left₀ (by positivity) hdiv _).trans hm_pow
  · have h1 : Real.sqrt (2 * C_v * C_M * I_G / ((N : ℝ) ^ 2 * z.im)) ≤
        13 * Real.sqrt (2 * C_v * C_M) * σ := by
      rw [show 2 * C_v * C_M * I_G / ((N : ℝ) ^ 2 * z.im) =
        (2 * C_v * C_M / N) * (I_G / (N * z.im)) by ring, Real.sqrt_mul (by positivity)]
      exact (mul_le_mul (Real.sqrt_le_sqrt (div_le_self (by positivity) hN1)) hrt_IG
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)
    have h2 : 3 * (N : ℝ) ^ (-stage2OffExp ε) * Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im)) ≤
        39 * Real.sqrt C_M * σ := by
      rw [show C_M * I_G / ((N : ℝ) ^ 2 * z.im) = (C_M / N) * (I_G / (N * z.im)) by ring,
        Real.sqrt_mul (by positivity)]
      have hrt2 : Real.sqrt (C_M / N) * Real.sqrt (I_G / (N * z.im)) ≤ 13 * Real.sqrt C_M * σ :=
        (mul_le_mul (Real.sqrt_le_sqrt (div_le_self hC_M.le hN1)) hrt_IG
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by ring)
      calc 3 * (N : ℝ) ^ (-stage2OffExp ε) * (Real.sqrt (C_M / N) * Real.sqrt (I_G / (N * z.im)))
          ≤ 3 * 1 * (13 * Real.sqrt C_M * σ) :=
            mul_le_mul (by linarith) hrt2 (by positivity) (by norm_num)
        _ = 39 * Real.sqrt C_M * σ := by ring
    have hdiv : 8 * (m : ℝ) * (Real.sqrt (2 * C_v * C_M * I_G / ((N : ℝ) ^ 2 * z.im)) +
        3 * (N : ℝ) ^ (-stage2OffExp ε) * Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im))) / τ ≤
        (N : ℝ) ^ (-(ζ / 2)) := by
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      calc _ ≤ (8 * (m : ℝ) * (13 * Real.sqrt (2 * C_v * C_M) + 39 * Real.sqrt C_M)) * σ /
              ((N : ℝ) ^ ζ * σ) :=
            div_le_div_of_nonneg_right (by nlinarith only [h1, h2, hm_nn]) hτ_pos.le
        _ = (8 * (m : ℝ) * (13 * Real.sqrt (2 * C_v * C_M) + 39 * Real.sqrt C_M)) /
              (N : ℝ) ^ ζ := by
            rw [mul_div_mul_right _ _ hσ_pos.ne']
        _ ≤ (N : ℝ) ^ (ζ / 2) / (N : ℝ) ^ ζ := div_le_div_of_nonneg_right hM_c (by positivity)
        _ = (N : ℝ) ^ (-(ζ / 2)) := hN_half
    exact (pow_le_pow_left₀ (by positivity) hdiv _).trans hm_pow
  · have hqs : quadLdiScale (Real.sqrt (2 * C_v / N)) (3 * (N : ℝ) ^ (-stage2OffExp ε))
        (Real.sqrt ((N : ℝ) * I_G / z.im)) (Real.sqrt (I_G / z.im)) (Real.sqrt (I_G / z.im))
        (4 / z.re) ≤ (26 * C_v + 156 * Real.sqrt (2 * C_v) + 27) * σ := by
      rw [quadLdiScale_def, Real.sq_sqrt (by positivity)]
      have ht1 : (2 * C_v / N) * Real.sqrt ((N : ℝ) * I_G / z.im) ≤ 26 * C_v * σ := by
        have heq : (N : ℝ) * I_G / z.im = (N : ℝ) ^ 2 * (I_G / (N * z.im)) := by
          field_simp [hNpos.ne']
        rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq hNpos.le]
        have : 2 * C_v / (N : ℝ) * ((N : ℝ) * Real.sqrt (I_G / (N * z.im))) =
            2 * C_v * Real.sqrt (I_G / (N * z.im)) := by field_simp [hNpos.ne']
        rw [this]; nlinarith only [hrt_IG, hC_v]
      have ht2 : Real.sqrt (2 * C_v / N) * (3 * (N : ℝ) ^ (-stage2OffExp ε)) *
          (Real.sqrt (I_G / z.im) + Real.sqrt (I_G / z.im)) ≤ 156 * Real.sqrt (2 * C_v) * σ := by
        have hrt_prod : Real.sqrt (2 * C_v / N) * Real.sqrt (I_G / z.im) =
            Real.sqrt (2 * C_v) * Real.sqrt (I_G / (N * z.im)) := by
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
        have h1 : Real.sqrt (2 * C_v / N) * (3 * (N : ℝ) ^ (-stage2OffExp ε)) *
            (Real.sqrt (I_G / z.im) + Real.sqrt (I_G / z.im)) =
            6 * (N : ℝ) ^ (-stage2OffExp ε) *
              (Real.sqrt (2 * C_v) * Real.sqrt (I_G / (N * z.im))) := by
          linear_combination 6 * (N : ℝ) ^ (-stage2OffExp ε) * hrt_prod
        rw [h1]
        have h2 : 6 * (N : ℝ) ^ (-stage2OffExp ε) ≤ 6 := by linarith
        calc _ ≤ 6 * (Real.sqrt (2 * C_v) * (13 * σ)) :=
              mul_le_mul h2 (mul_le_mul_of_nonneg_left hrt_IG (Real.sqrt_nonneg _)) (by positivity)
                (by norm_num)
          _ ≤ 156 * Real.sqrt (2 * C_v) * σ := by
              nlinarith only [Real.sqrt_nonneg (2 * C_v), hσ_pos]
      have ht3 : (3 * (N : ℝ) ^ (-stage2OffExp ε)) ^ 2 * (4 / z.re) ≤ 27 * σ := by
        have hsq : ((N : ℝ) ^ (-stage2OffExp ε)) ^ 2 ≤ σ := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
          refine (Real.rpow_le_rpow_of_exponent_le hN1 ?_).trans hσ_diag
          rw [stage2OffExp_def, stage2Delta_def]; push_cast; linarith [lt_min hε zero_lt_one]
        rw [mul_pow]; nlinarith only [h4re, hsq, sq_nonneg ((N : ℝ) ^ (-stage2OffExp ε))]
      linarith only [ht1, ht2, ht3]
    have hdiv : quadLdiConst r * quadLdiScale (Real.sqrt (2 * C_v / N))
        (3 * (N : ℝ) ^ (-stage2OffExp ε)) (Real.sqrt ((N : ℝ) * I_G / z.im))
        (Real.sqrt (I_G / z.im)) (Real.sqrt (I_G / z.im)) (4 / z.re) / τ ≤
        (N : ℝ) ^ (-(ζ / 2)) := by
      calc _ ≤ (quadLdiConst r * (26 * C_v + 156 * Real.sqrt (2 * C_v) + 27)) * σ /
              ((N : ℝ) ^ ζ * σ) :=
            div_le_div_of_nonneg_right
              ((mul_le_mul_of_nonneg_left hqs (quadLdiConst_pos r).le).trans_eq (by ring)) hτ_pos.le
        _ = (quadLdiConst r * (26 * C_v + 156 * Real.sqrt (2 * C_v) + 27)) / (N : ℝ) ^ ζ := by
            rw [mul_div_mul_right _ _ hσ_pos.ne']
        _ ≤ (N : ℝ) ^ (ζ / 2) / (N : ℝ) ^ ζ := div_le_div_of_nonneg_right hQ_c (by positivity)
        _ = (N : ℝ) ^ (-(ζ / 2)) := hN_half
    have hnn : 0 ≤ quadLdiConst r * quadLdiScale (Real.sqrt (2 * C_v / N))
        (3 * (N : ℝ) ^ (-stage2OffExp ε)) (Real.sqrt ((N : ℝ) * I_G / z.im))
        (Real.sqrt (I_G / z.im)) (Real.sqrt (I_G / z.im)) (4 / z.re) / τ :=
      div_nonneg (mul_nonneg (quadLdiConst_pos r).le (quadLdiScale_nonneg (Real.sqrt_nonneg _)
        (by positivity) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        (by positivity))) hτ_pos.le
    exact (pow_le_pow_left₀ hnn hdiv _).trans hr_pow
  · have ht1 : 2 * Real.sqrt C_4 * (4 / z.re) / Real.sqrt N ≤ 6 * Real.sqrt C_4 * σ := by
      calc 2 * Real.sqrt C_4 * (4 / z.re) / Real.sqrt N
          = 2 * Real.sqrt C_4 * (4 / z.re) * (1 / Real.sqrt N) := by ring
        _ ≤ (6 * Real.sqrt C_4) * σ := mul_le_mul (by nlinarith only [h4re, Real.sqrt_nonneg C_4])
            hσ_rtN (by positivity) (by positivity)
    have ht2 : 18 * (N : ℝ) ^ (-2 * stage2OffExp ε) * (4 / z.re) ≤ 54 * σ := by
      have h2 : (N : ℝ) ^ (-2 * stage2OffExp ε) ≤ σ :=
        (Real.rpow_le_rpow_of_exponent_le hN1 (by
          rw [stage2OffExp_def, stage2Delta_def]; linarith [lt_min hε zero_lt_one])).trans hσ_diag
      nlinarith only [h4re, h2, Real.rpow_nonneg hNpos.le (-2 * stage2OffExp ε)]
    have hdiv : 8 * (m : ℝ) * (2 * Real.sqrt C_4 * (4 / z.re) / Real.sqrt N +
        18 * (N : ℝ) ^ (-2 * stage2OffExp ε) * (4 / z.re)) / τ ≤ (N : ℝ) ^ (-(ζ / 2)) := by
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      calc _ ≤ (8 * (m : ℝ) * (6 * Real.sqrt C_4 + 54)) * σ / ((N : ℝ) ^ ζ * σ) :=
            div_le_div_of_nonneg_right (by nlinarith only [ht1, ht2, hm_nn]) hτ_pos.le
        _ = (8 * (m : ℝ) * (6 * Real.sqrt C_4 + 54)) / (N : ℝ) ^ ζ := by
            rw [mul_div_mul_right _ _ hσ_pos.ne']
        _ ≤ (N : ℝ) ^ (ζ / 2) / (N : ℝ) ^ ζ := div_le_div_of_nonneg_right hD_c (by positivity)
        _ = (N : ℝ) ^ (-(ζ / 2)) := hN_half
    exact (pow_le_pow_left₀ (by positivity) hdiv _).trans hm_pow

public section

/-- All deterministic scaling inequalities at a single point `z ∈ [3 / 2, 4] × [N ^ (-1 + γ), 2]`
needed for one strong-bootstrap step at exponent `β ∈ [0, 1 / 3]` and margin `ζ > 0`. -/
theorem strong_point_scale_bounds {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 γ ρ₀ β ζ : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (hN16 : 16 ≤ N) (hγ : 0 < γ) (hγ1 : γ < 1) (hρ₀ : ρ₀ = min (γ / 8) (1 / 12))
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 3) (hζ : 0 < ζ)
    (hζ_ρ : ζ ≤ ρ₀ / 20) (hζ_δ : ζ ≤ stage2Delta ε / 20)
    (hN_B : strongBConst c₁ c₂ c₃ C_B C_M C_v ≤ (N : ℝ) ^ (3 * ζ))
    (hN_20 : 20 ≤ (N : ℝ) ^ ζ)
    (hN_R : 595 + (12288 / min c₁ (1 / 2) + 24) * strongRConst c₂ c₃ C_B C_M C_v ≤
      (N : ℝ) ^ (2 * ζ))
    (hN_O : 8 * (1 + 13 * Real.sqrt C_M) ≤ (N : ℝ) ^ ζ)
    (hN_R1 : strongRConst c₂ c₃ C_B C_M C_v ≤ (N : ℝ) ^ ζ)
    (hN_ρ : 720 * (N : ℝ) ^ (-ρ₀) ≤ 1)
    {z : ℂ} (hre : 3 / 2 ≤ z.re) (hre4 : z.re ≤ 4)
    (hη_lo : (N : ℝ) ^ (-1 + γ) ≤ z.im) (hη_hi : z.im ≤ 2) :
    let c₀ : ℝ := min c₁ (1 / 2)
    let Λ : ℝ := min ((N : ℝ) ^ (-ρ₀)) ((N : ℝ) ^ β * edgeControl N ε z)
    let I_G : ℝ := 90 * (resolventTransform (semicircleReal 0 1) z).im + 2 * Λ +
      (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε)
    let M_off : ℝ := 3 * (Λ + 192 * (N : ℝ) ^ (-stage2OffExp ε))
    let σ : ℝ := min ((N : ℝ) ^ (-2 * ρ₀)) ((N : ℝ) ^ (β / 2) * edgeControl N ε z)
    let τ : ℝ := (N : ℝ) ^ ζ * σ
    let ε_det : ℝ := C_M / N + c₃ / N +
      c₂ * ((C_B + 28) + (4 / 3) * (2 * C_B + 756)) *
        (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 24) +
      12 * c₂ / (N * z.re) + 90 * c₂ * z.re * I_G / (N * z.im) +
      8 * C_v * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) / z.re +
      (C_M / N) * Real.sqrt (I_G / (N * z.im))
    let ε_F : ℝ := 2 * (N : ℝ) ^ (-stage2DiagExp ε) + τ + τ + 2 * τ
    let ε_R : ℝ := ε_det + Real.sqrt C_M / N + ε_F
    let ε_O : ℝ := (12 / z.re) * (τ + Real.sqrt (C_M * I_G / ((N : ℝ) ^ 2 * z.im)))
    let S : ℝ := ε_F + 56 * (N : ℝ) ^ (-(1 : ℝ) / 3 - min ε 1 / 8) + 3 * c₃ / N
    let B_strong : ℝ := 19 * ((N : ℝ) ^ (5 * ζ) * σ ^ 2 + 2 * ε_det + 12 * ε_R ^ 2 +
      2352 * (N : ℝ) ^ (-(2 : ℝ) / 3 - min ε 1 / 4) +
      112507 * (768 / c₀) ^ 2 * ε_R ^ 2 + 50001 * S ^ 2)
    (0 < σ ∧ (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) ≤ σ ∧ 1 / ((N : ℝ) * z.im) ≤ σ ∧
      1 / Real.sqrt N ≤ σ ∧ σ ≤ 1) ∧
    (I_G / ((N : ℝ) * z.im) ≤ 169 * σ ^ 2 ∧ Real.sqrt (I_G / ((N : ℝ) * z.im)) ≤ 13 * σ ∧
      3 * (N : ℝ) ^ (-stage2OffExp ε) * M_off ≤ 1737 * σ ∧ 180 * z.re * Λ ≤ 1) ∧
    (ε_det ≤ strongDetConst c₂ c₃ C_B C_M C_v * σ ^ 2 ∧
      ε_F ≤ 6 * τ ∧ ε_R ≤ strongRConst c₂ c₃ C_B C_M C_v * τ ∧ ε_O ≤ (N : ℝ) ^ ζ * τ) ∧
    (B_strong ≤ (N : ℝ) ^ (6 * ζ) * σ ^ 2 ∧
      17 * (35 * Real.sqrt ((N : ℝ) ^ (6 * ζ) * σ ^ 2)) + (12288 / c₀ + 24) * ε_R ≤
        min ((N : ℝ) ^ (-ρ₀)) ((N : ℝ) ^ (β / 2 + 5 * ζ) * edgeControl N ε z) ∧
      ε_O ≤ min ((N : ℝ) ^ (-ρ₀)) ((N : ℝ) ^ (β / 2 + 5 * ζ) * edgeControl N ε z)) := by
  have _ := hζ_δ; have _ := hη_hi; have _ := hN_R1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hz_pos : 0 < z.im := lt_of_lt_of_le (by positivity) hη_lo
  have hIG_nn : 0 ≤ 90 * (resolventTransform (semicircleReal 0 1) z).im +
      2 * min ((N : ℝ) ^ (-ρ₀)) ((N : ℝ) ^ β * edgeControl N ε z) +
      (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε) := by
    have hm_nn : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im :=
      (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz_pos).le
    have hΛ_nn : 0 ≤ min ((N : ℝ) ^ (-ρ₀)) ((N : ℝ) ^ β * edgeControl N ε z) :=
      le_min (by positivity) (mul_nonneg (by positivity) (edgeControl_pos E.hN ε hz_pos).le)
    positivity
  have hp1 := strong_scale_part1 hN16 E.hε hγ hγ1 hρ₀ hβ0 hβ1 hN_ρ hre4 hη_lo
  have hp2a := strong_scale_part2a hN16 E.hc₁ E.hc₁₂ E.hc₃ E.hε E.hC_B E.hC_M E.hC_v
    hζ hN_O hre hre4 hz_pos hIG_nn hp1.1.1 hp1.1.2.1 hp1.1.2.2.2.1 hp1.1.2.2.2.2
    hp1.2.1 hp1.2.2.1
  have hp2b := strong_scale_part2b hN16 E.hc₁ E.hc₁₂ E.hc₃ E.hC_B E.hC_M E.hC_v
    hζ hζ_ρ hN_B hN_20 hN_R hp1.1.1 rfl hp2a.1 hp2a.2.2.1 hp2a.2.2.2.1 hp2a.2.2.2.2.1
    hp2a.2.2.2.2.2.1 hp2a.2.2.2.2.2.2.1 hp2a.2.2.2.2.2.2.2
  exact ⟨hp1.1, hp1.2, ⟨hp2a.1, hp2a.2.1, hp2a.2.2.1, hp2a.2.2.2.1⟩, hp2b⟩

/-- Single-grid-point `StrongPointLdi` failure probability bound using
`strong_point_scale_bounds`. -/
theorem prob_strongPointLdi_at_grid_le {N : ℕ} {c₁ c₂ c₃ ε C_B C_M C_v C_4 γ ρ₀ β ζ D_L : ℝ}
    (E : EdgeEnsembleHyp N c₁ c₂ c₃ ε C_B C_M C_v C_4)
    (hN16 : 16 ≤ N) (hγ : 0 < γ) (hγ1 : γ < 1) (hρ₀ : ρ₀ = min (γ / 8) (1 / 12))
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 3) (hζ : 0 < ζ)
    (hζ_ρ : ζ ≤ ρ₀ / 20) (hζ_δ : ζ ≤ stage2Delta ε / 20)
    (hN_B : strongBConst c₁ c₂ c₃ C_B C_M C_v ≤ (N : ℝ) ^ (3 * ζ))
    (hN_20 : 20 ≤ (N : ℝ) ^ ζ)
    (hN_R : 595 + (12288 / min c₁ (1 / 2) + 24) * strongRConst c₂ c₃ C_B C_M C_v ≤
      (N : ℝ) ^ (2 * ζ))
    (hN_O : 8 * (1 + 13 * Real.sqrt C_M) ≤ (N : ℝ) ^ ζ)
    (hN_R1 : strongRConst c₂ c₃ C_B C_M C_v ≤ (N : ℝ) ^ ζ)
    (hN_ρ : 720 * (N : ℝ) ^ (-ρ₀) ≤ 1)
    {m r : ℕ} (hm1 : 1 ≤ m) (hr1 : 1 ≤ r)
    (hm_exp : D_L ≤ (m : ℝ) * ζ) (hr_exp : D_L ≤ (2 : ℝ) ^ (r - 1) * ζ)
    (hL_c : 8 * (m : ℝ) * (13 * Real.sqrt (2 * C_v) + 1737) ≤ (N : ℝ) ^ (ζ / 2))
    (hM_c : 8 * (m : ℝ) * (13 * Real.sqrt (2 * C_v * C_M) + 39 * Real.sqrt C_M) ≤
      (N : ℝ) ^ (ζ / 2))
    (hQ_c : quadLdiConst r * (26 * C_v + 156 * Real.sqrt (2 * C_v) + 27) ≤ (N : ℝ) ^ (ζ / 2))
    (hD_c : 8 * (m : ℝ) * (6 * Real.sqrt C_4 + 54) ≤ (N : ℝ) ^ (ζ / 2))
    {z : ℂ} (hre : 3 / 2 ≤ z.re) (hre4 : z.re ≤ 4)
    (hη_lo : (N : ℝ) ^ (-1 + γ) ≤ z.im) (hη_hi : z.im ≤ 2) :
    let Λ : ℝ := min ((N : ℝ) ^ (-ρ₀)) ((N : ℝ) ^ β * edgeControl N ε z)
    let I_G : ℝ := 90 * (resolventTransform (semicircleReal 0 1) z).im + 2 * Λ +
      (N : ℝ) ^ (-(1 : ℝ) / 3 - stage2Delta ε)
    let M_off : ℝ := 3 * (Λ + 192 * (N : ℝ) ^ (-stage2OffExp ε))
    let τ : ℝ := (N : ℝ) ^ ζ * min ((N : ℝ) ^ (-2 * ρ₀)) ((N : ℝ) ^ (β / 2) * edgeControl N ε z)
    (Measure.pi E.ν).real (StrongPointLdi E z I_G (4 / z.re) M_off τ τ τ τ)ᶜ ≤
      33 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-D_L) := by
  intro Λ I_G M_off τ
  let _ := E.hν_prob
  have _ := hζ; have _ := hζ_ρ; have _ := hζ_δ; have _ := hN_B; have _ := hN_20
  have _ := hN_R; have _ := hN_O; have _ := hN_R1; have _ := hη_hi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr E.hN
  have hz_pos : 0 < z.im := lt_of_lt_of_le (by positivity) hη_lo
  have hsc := strong_scale_part1 hN16 E.hε hγ hγ1 hρ₀ hβ0 hβ1 hN_ρ hre4 hη_lo
  set σ : ℝ := min ((N : ℝ) ^ (-2 * ρ₀)) ((N : ℝ) ^ (β / 2) * edgeControl N ε z)
  have hσ_pos : 0 < σ := hsc.1.1
  have hτ_pos : 0 < τ := mul_pos (by positivity) hσ_pos
  have hIG_nn : 0 ≤ I_G := by
    have hm_nn : 0 ≤ (resolventTransform (semicircleReal 0 1) z).im :=
      (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz_pos).le
    have hΛ_nn : 0 ≤ Λ := le_min (by positivity)
      (mul_nonneg (by positivity) (edgeControl_pos E.hN ε hz_pos).le)
    dsimp only [I_G]; positivity
  have hMoff_nn : 0 ≤ M_off := by
    have hΛ_nn : 0 ≤ Λ := le_min (by positivity)
      (mul_nonneg (by positivity) (edgeControl_pos E.hN ε hz_pos).le)
    dsimp only [M_off]; positivity
  have hprob := prob_compl_strongPointLdi_le E hz_pos hIG_nn (by positivity : (0 : ℝ) ≤ 4 / z.re)
    hMoff_nn hτ_pos hτ_pos hτ_pos hτ_pos hm1 hr1
  have h4 := strong_ldi_four_terms hN16 E.hε E.hC_M E.hC_v E.hC_4 hm_exp hr_exp hr1
    hL_c hM_c hQ_c hD_c hre hz_pos hMoff_nn hσ_pos hsc.1.2.1 hsc.1.2.2.2.1 hsc.2.2.1
    hsc.2.2.2.1
  have hN_le_N2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    nlinarith only [h1]
  calc (Measure.pi E.ν).real (StrongPointLdi E z I_G (4 / z.re) M_off τ τ τ τ)ᶜ
      ≤ 3 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-D_L) + 18 * (N : ℝ) * (N : ℝ) ^ (-D_L) +
          9 * (N : ℝ) * (N : ℝ) ^ (-D_L) + 3 * (N : ℝ) * (N : ℝ) ^ (-D_L) :=
        hprob.trans (add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left h4.1 (by positivity))
          (mul_le_mul_of_nonneg_left h4.2.1 (by positivity)))
          (mul_le_mul_of_nonneg_left h4.2.2.1 (by positivity)))
          (mul_le_mul_of_nonneg_left h4.2.2.2 (by positivity)))
    _ ≤ 33 * (N : ℝ) ^ 2 * (N : ℝ) ^ (-D_L) := by
        nlinarith only [hN_le_N2, Real.rpow_nonneg hNpos.le (-D_L)]

end

end ProbabilityTheory
