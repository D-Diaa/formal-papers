module

public import PaperLib.Probability.Moments.FourthMomentDeviation

/-!
# Berger's Fourth-Moment Positivity Lemma

This module formalizes Bonnie Berger's fourth-moment positivity lemma (SIAM J. Comput. 26(4),
1997, 1188–1207), together with its $L^1$ lower bound and the automatic fourth-moment ratio lower
bound $1 \le C$:

- Automatic moment-ratio bound (`ProbabilityTheory.one_le_of_fourthMoment`): for any `Y ∈ L^4(μ)`
  with `E[Y^2] = σ^2 > 0` and `E[Y^4] ≤ C * σ^4`, Jensen's inequality gives `1 ≤ C`.
- Berger's first-absolute-moment lower bound
  (`ProbabilityTheory.integral_abs_ge_div_sqrt_of_fourthMoment`): for `Y ∈ L^4(μ)` with
  `E[Y^2] = σ^2 > 0` and `E[Y^4] ≤ C * σ^4` (`C > 0`), two applications of Cauchy–Schwarz give
  `σ / √C ≤ E[|Y|]`.
- Berger's fourth-moment positivity lemma (`ProbabilityTheory.measureReal_ge_fourthMoment_pos`,
  `ProbabilityTheory.measure_ge_fourthMoment_pos`): when additionally `E[Y] = 0`, one has
  `E[max Y 0] = E[|Y|] / 2 ≥ σ / (2 √C) > 0`, forcing `P(Y ≥ σ / (2 √C)) > 0`.

## Main declarations

- `ProbabilityTheory.one_le_of_fourthMoment`: proves `1 ≤ C` from `E[Y^2] = σ^2 > 0` and
  `E[Y^4] ≤ C * σ^4`.
- `ProbabilityTheory.integral_abs_ge_div_sqrt_of_fourthMoment`: proves `σ / Real.sqrt C ≤ E[|Y|]`.
- `ProbabilityTheory.measureReal_ge_fourthMoment_pos`: proves
  `0 < μ.real {ω | σ / (2 * Real.sqrt C) ≤ Y ω}`.
- `ProbabilityTheory.measure_ge_fourthMoment_pos`: proves
  `0 < μ {ω | σ / (2 * Real.sqrt C) ≤ Y ω}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Elementary integral Cauchy–Schwarz helper -/

section CauchySchwarz

private lemma sq_integral_mul_le_of_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {f g : Ω → ℝ} (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) (hfg : Integrable (fun ω ↦ f ω * g ω) μ) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * ∫ ω, g ω ^ 2 ∂μ := by
  set a : ℝ := ∫ ω, f ω ^ 2 ∂μ
  set b : ℝ := ∫ ω, f ω * g ω ∂μ
  set c : ℝ := ∫ ω, g ω ^ 2 ∂μ
  have hquad : ∀ s t : ℝ, 0 ≤ s ^ 2 * a + 2 * s * t * b + t ^ 2 * c := by
    intro s t
    have hnn : 0 ≤ ∫ ω, (s * f ω + t * g ω) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hid : (fun ω ↦ (s * f ω + t * g ω) ^ 2) =
        fun ω ↦ (s ^ 2 * f ω ^ 2 + (2 * s * t) * (f ω * g ω)) + t ^ 2 * g ω ^ 2 := by
      ext ω
      ring
    have h12 : Integrable (fun ω ↦ s ^ 2 * f ω ^ 2 + (2 * s * t) * (f ω * g ω)) μ :=
      (hf2.const_mul _).add (hfg.const_mul _)
    rw [hid, integral_add h12 (hg2.const_mul _),
      integral_add (hf2.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at hnn
    linarith
  have ha_nn : 0 ≤ a := integral_nonneg fun _ ↦ sq_nonneg _
  rcases ha_nn.lt_or_eq with ha_pos | ha_zero
  · have h := hquad (-b) a
    have hfact : 0 ≤ a * (a * c - b ^ 2) := by linarith
    have hsub : 0 ≤ a * c - b ^ 2 := (mul_nonneg_iff_of_pos_left ha_pos).mp hfact
    linarith
  · rw [← ha_zero, zero_mul]
    by_cases hb : b = 0
    · simp [hb]
    · have h := hquad (-(c + 1) / (2 * b)) 1
      rw [← ha_zero] at h
      have hmul : 2 * (-(c + 1) / (2 * b)) * 1 * b = -(c + 1) := by
        field_simp [hb]
      linarith

end CauchySchwarz

/-! ### Berger's fourth-moment $L^1$ lower bound and positivity lemma -/

section BergerLemma

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Under `Y ∈ L^4(μ)` on a probability space with `E[Y^2] = σ^2 > 0` and `E[Y^4] ≤ C * σ^4`,
one automatically has `1 ≤ C`. -/
theorem one_le_of_fourthMoment {Y : Ω → ℝ} (hY : MemLp Y 4 μ)
    {σ C : ℝ} (hσ : 0 < σ) (hvar : ∫ ω, Y ω ^ 2 ∂μ = σ ^ 2)
    (hm4 : ∫ ω, Y ω ^ 4 ∂μ ≤ C * σ ^ 4) :
    1 ≤ C := by
  have hsq := sq_integral_sq_le_integral_pow_four hY
  rw [hvar] at hsq
  have hσ4 : 0 < σ ^ 4 := pow_pos hσ 4
  have hle : σ ^ 4 ≤ C * σ ^ 4 := by
    calc
      σ ^ 4 = (σ ^ 2) ^ 2 := by ring
      _ ≤ ∫ ω, Y ω ^ 4 ∂μ := hsq
      _ ≤ C * σ ^ 4 := hm4
  exact le_of_mul_le_mul_right (by simpa using hle) hσ4

/-- **Berger's fourth-moment $L^1$ lower bound**: for any `Y ∈ L^4(μ)` on a probability space with
`E[Y^2] = σ^2 > 0` and `E[Y^4] ≤ C * σ^4` (`C > 0`), one has `σ / √C ≤ E[|Y|]`. -/
theorem integral_abs_ge_div_sqrt_of_fourthMoment {Y : Ω → ℝ} (hY : MemLp Y 4 μ)
    {σ C : ℝ} (hσ : 0 < σ) (hvar : ∫ ω, Y ω ^ 2 ∂μ = σ ^ 2)
    (hC : 0 < C) (hm4 : ∫ ω, Y ω ^ 4 ∂μ ≤ C * σ ^ 4) :
    σ / Real.sqrt C ≤ ∫ ω, |Y ω| ∂μ := by
  have hY1 : Integrable Y μ := integrable_of_memLp_four hY
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) μ := integrable_sq_of_memLp_four hY
  have hY3 : Integrable (fun ω ↦ Y ω ^ 3) μ := integrable_pow_three_of_memLp_four hY
  have hY4 : Integrable (fun ω ↦ Y ω ^ 4) μ := integrable_pow_four_of_memLp_four hY
  have h_abs : Integrable (fun ω ↦ |Y ω|) μ := hY1.abs
  have h_abs3 : Integrable (fun ω ↦ |Y ω| ^ 3) μ := by
    have heq : (fun ω ↦ |Y ω| ^ 3) = fun ω ↦ |Y ω ^ 3| := by
      ext ω
      exact (abs_pow (Y ω) 3).symm
    rw [heq]
    exact hY3.abs
  let f₁ : Ω → ℝ := fun ω ↦ Real.sqrt |Y ω|
  let g₁ : Ω → ℝ := fun ω ↦ Real.sqrt |Y ω| * |Y ω|
  have hf₁ : (fun ω ↦ f₁ ω ^ 2) = fun ω ↦ |Y ω| := by
    ext ω
    exact Real.sq_sqrt (abs_nonneg _)
  have hg₁ : (fun ω ↦ g₁ ω ^ 2) = fun ω ↦ |Y ω| ^ 3 := by
    ext ω
    dsimp [g₁]
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    ring
  have hfg₁ : (fun ω ↦ f₁ ω * g₁ ω) = fun ω ↦ Y ω ^ 2 := by
    ext ω
    dsimp [f₁, g₁]
    rw [← mul_assoc, ← sq, Real.sq_sqrt (abs_nonneg _), ← sq, sq_abs]
  have hcs1 : (∫ ω, Y ω ^ 2 ∂μ) ^ 2 ≤ (∫ ω, |Y ω| ∂μ) * ∫ ω, |Y ω| ^ 3 ∂μ := by
    have hcs := sq_integral_mul_le_of_integrable (hf₁ ▸ h_abs) (hg₁ ▸ h_abs3) (hfg₁ ▸ hY2)
    have h1 : ∫ ω, f₁ ω * g₁ ω ∂μ = ∫ ω, Y ω ^ 2 ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ congrFun hfg₁ ω)
    have h2 : ∫ ω, f₁ ω ^ 2 ∂μ = ∫ ω, |Y ω| ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ congrFun hf₁ ω)
    have h3 : ∫ ω, g₁ ω ^ 2 ∂μ = ∫ ω, |Y ω| ^ 3 ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ congrFun hg₁ ω)
    rwa [h1, h2, h3] at hcs
  let f₂ : Ω → ℝ := fun ω ↦ |Y ω|
  let g₂ : Ω → ℝ := fun ω ↦ Y ω ^ 2
  have hf₂ : (fun ω ↦ f₂ ω ^ 2) = fun ω ↦ Y ω ^ 2 := by
    ext ω
    exact sq_abs _
  have hg₂ : (fun ω ↦ g₂ ω ^ 2) = fun ω ↦ Y ω ^ 4 := by
    ext ω
    dsimp [g₂]
    ring
  have hfg₂ : (fun ω ↦ f₂ ω * g₂ ω) = fun ω ↦ |Y ω| ^ 3 := by
    ext ω
    dsimp [f₂, g₂]
    rw [← sq_abs (Y ω)]
    ring
  have hcs2 : (∫ ω, |Y ω| ^ 3 ∂μ) ^ 2 ≤ (∫ ω, Y ω ^ 2 ∂μ) * ∫ ω, Y ω ^ 4 ∂μ := by
    have hcs := sq_integral_mul_le_of_integrable (hf₂ ▸ hY2) (hg₂ ▸ hY4) (hfg₂ ▸ h_abs3)
    have h1 : ∫ ω, f₂ ω * g₂ ω ∂μ = ∫ ω, |Y ω| ^ 3 ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ congrFun hfg₂ ω)
    have h2 : ∫ ω, f₂ ω ^ 2 ∂μ = ∫ ω, Y ω ^ 2 ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ congrFun hf₂ ω)
    have h3 : ∫ ω, g₂ ω ^ 2 ∂μ = ∫ ω, Y ω ^ 4 ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ congrFun hg₂ ω)
    rwa [h1, h2, h3] at hcs
  set m1 : ℝ := ∫ ω, |Y ω| ∂μ
  set m3 : ℝ := ∫ ω, |Y ω| ^ 3 ∂μ
  have hm1_nn : 0 ≤ m1 := integral_nonneg fun _ ↦ abs_nonneg _
  rw [hvar] at hcs1 hcs2
  have hcs1_sq : ((σ ^ 2) ^ 2) ^ 2 ≤ (m1 * m3) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) hcs1 2
  have hσ2_nn : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hprod : σ ^ 8 ≤ (C * m1 ^ 2) * σ ^ 6 := by
    calc
      σ ^ 8 = ((σ ^ 2) ^ 2) ^ 2 := by ring
      _ ≤ (m1 * m3) ^ 2 := hcs1_sq
      _ = m1 ^ 2 * m3 ^ 2 := by ring
      _ ≤ m1 ^ 2 * (σ ^ 2 * ∫ ω, Y ω ^ 4 ∂μ) :=
        mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
      _ ≤ m1 ^ 2 * (σ ^ 2 * (C * σ ^ 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm4 hσ2_nn) (sq_nonneg _)
      _ = (C * m1 ^ 2) * σ ^ 6 := by ring
  have hσ6_pos : 0 < σ ^ 6 := pow_pos hσ 6
  have hσ2_le : σ ^ 2 ≤ C * m1 ^ 2 := by
    have hmul : σ ^ 2 * σ ^ 6 ≤ (C * m1 ^ 2) * σ ^ 6 := by
      calc
        σ ^ 2 * σ ^ 6 = σ ^ 8 := by ring
        _ ≤ (C * m1 ^ 2) * σ ^ 6 := hprod
    exact le_of_mul_le_mul_right hmul hσ6_pos
  have hsq_le : (σ / Real.sqrt C) ^ 2 ≤ m1 ^ 2 := by
    rw [div_pow, Real.sq_sqrt hC.le, div_le_iff₀ hC]
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num) hm1_nn hsq_le

/-- **Berger's fourth-moment positivity lemma** (extended-real measure form): for `Y ∈ L^4(μ)` on
a probability space with `E[Y] = 0`, `E[Y^2] = σ^2 > 0`, and `E[Y^4] ≤ C * σ^4` (`C > 0`), one
has `0 < μ {ω | σ / (2 * √C) ≤ Y ω}`. -/
theorem measure_ge_fourthMoment_pos {Y : Ω → ℝ} (hY : MemLp Y 4 μ)
    (hmean : ∫ ω, Y ω ∂μ = 0) {σ C : ℝ} (hσ : 0 < σ) (hvar : ∫ ω, Y ω ^ 2 ∂μ = σ ^ 2)
    (hC : 0 < C) (hm4 : ∫ ω, Y ω ^ 4 ∂μ ≤ C * σ ^ 4) :
    0 < μ {ω | σ / (2 * Real.sqrt C) ≤ Y ω} := by
  set t : ℝ := σ / (2 * Real.sqrt C)
  have ht_pos : 0 < t := div_pos hσ (mul_pos two_pos (Real.sqrt_pos.mpr hC))
  have hY1 : Integrable Y μ := integrable_of_memLp_four hY
  have hmax_eq : (fun ω ↦ max (Y ω) 0) = fun ω ↦ (|Y ω| + Y ω) / 2 := by
    ext ω
    rcases le_total (Y ω) 0 with hω | hω
    · rw [max_eq_right hω, abs_of_nonpos hω]
      ring
    · rw [max_eq_left hω, abs_of_nonneg hω]
      ring
  have hmax_int : Integrable (fun ω ↦ max (Y ω) 0) μ := by
    rw [hmax_eq]
    exact (hY1.abs.add hY1).div_const 2
  have hmax_exp : ∫ ω, max (Y ω) 0 ∂μ = (∫ ω, |Y ω| ∂μ) / 2 := by
    rw [hmax_eq, integral_div, integral_add hY1.abs hY1, hmean, add_zero]
  have habs_lb := integral_abs_ge_div_sqrt_of_fourthMoment hY hσ hvar hC hm4
  have hmax_lb : t ≤ ∫ ω, max (Y ω) 0 ∂μ := by
    rw [hmax_exp]
    calc
      t = (σ / Real.sqrt C) / 2 := by dsimp [t]; ring
      _ ≤ (∫ ω, |Y ω| ∂μ) / 2 := div_le_div_of_nonneg_right habs_lb zero_le_two
  by_contra hnot
  have hzero : μ {ω | t ≤ Y ω} = 0 := bot_unique (not_lt.mp hnot)
  have hae_lt_Y : ∀ᵐ ω ∂μ, Y ω < t := by
    rw [ae_iff]
    simpa [not_lt] using hzero
  have hae_lt : ∀ᵐ ω ∂μ, max (Y ω) 0 < t := hae_lt_Y.mono fun _ hω ↦ max_lt hω ht_pos
  have hdiff_nn : 0 ≤ᵐ[μ] fun ω ↦ t - max (Y ω) 0 :=
    hae_lt.mono fun _ hω ↦ sub_nonneg.mpr hω.le
  have hdiff_int : Integrable (fun ω ↦ t - max (Y ω) 0) μ :=
    (integrable_const t).sub hmax_int
  have hdiff_le : ∫ ω, (t - max (Y ω) 0) ∂μ ≤ 0 := by
    rw [integral_sub (integrable_const t) hmax_int, integral_const, probReal_univ, one_smul]
    linarith
  have hdiff_zero : ∫ ω, (t - max (Y ω) 0) ∂μ = 0 :=
    le_antisymm hdiff_le (integral_nonneg_of_ae hdiff_nn)
  have hae_eq : (fun ω ↦ t - max (Y ω) 0) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_zero
  have hae_false : ∀ᵐ ω ∂μ, False := by
    filter_upwards [hae_lt, hae_eq] with ω hlt heq
    have : t - max (Y ω) 0 = 0 := heq
    linarith
  simp [ae_iff] at hae_false

/-- **Berger's fourth-moment positivity lemma** (real-valued probability form): for `Y ∈ L^4(μ)`
on a probability space with `E[Y] = 0`, `E[Y^2] = σ^2 > 0`, and `E[Y^4] ≤ C * σ^4` (`C > 0`),
one has `0 < μ.real {ω | σ / (2 * √C) ≤ Y ω}`. -/
theorem measureReal_ge_fourthMoment_pos {Y : Ω → ℝ} (hY : MemLp Y 4 μ)
    (hmean : ∫ ω, Y ω ∂μ = 0) {σ C : ℝ} (hσ : 0 < σ) (hvar : ∫ ω, Y ω ^ 2 ∂μ = σ ^ 2)
    (hC : 0 < C) (hm4 : ∫ ω, Y ω ^ 4 ∂μ ≤ C * σ ^ 4) :
    0 < μ.real {ω | σ / (2 * Real.sqrt C) ≤ Y ω} := by
  rw [measureReal_def, ENNReal.toReal_pos_iff]
  exact ⟨measure_ge_fourthMoment_pos hY hmean hσ hvar hC hm4, measure_lt_top μ _⟩

end BergerLemma

end ProbabilityTheory
