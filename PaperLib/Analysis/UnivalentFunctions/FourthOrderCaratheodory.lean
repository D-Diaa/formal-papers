module

public import PaperLib.Analysis.UnivalentFunctions.LiberaZlotkiewicz

/-!
# Fourth-Order Linear and Ravichandran–Verma Carathéodory Inequalities

This module establishes the sharp linear fourth-order coefficient inequality on the normalized
Carathéodory class $\mathcal{P}$ (`Complex.IsNormalizedCaratheodory.norm_fourthCoeff_linear_le`),
its Ravichandran–Verma quadratic corollary
(`Complex.IsNormalizedCaratheodory.norm_fourthCoeff_ravichandranVerma_le`), the sharp fourth-power
Cayley witness `z ↦ (1 + z ^ 4) / (1 - z ^ 4)`
(`Complex.isNormalizedCaratheodory_cayleyKernel_pow_four`,
`Complex.norm_fourthCoeff_cayleyKernel_pow_four`), and the strict parameter-domain separation
theorem `Complex.exists_fourthCoeff_linear_and_not_ravichandranVerma` showing that the linear
criterion strictly extends the Ravichandran–Verma quadratic domain.

## Main declarations

- `Complex.IsNormalizedCaratheodory.norm_fourthCoeff_linear_le`: sharp linear fourth-order
  Carathéodory functional bound via Herglotz probability measures on `Circle` and Cauchy–Schwarz.
- `Complex.IsNormalizedCaratheodory.norm_fourthCoeff_ravichandranVerma_le`: Ravichandran–Verma
  quadratic fourth-order Carathéodory inequality deduced from the linear criterion.
- `Complex.isNormalizedCaratheodory_cayleyKernel_pow_four`,
  `Complex.norm_fourthCoeff_cayleyKernel_pow_four`: sharpness witness
  `z ↦ (1 + z ^ 4) / (1 - z ^ 4)` in $\mathcal{P}$ attaining the bound `2` for every choice of
  parameters.
- `Complex.exists_fourthCoeff_linear_and_not_ravichandranVerma`: existence of parameters satisfying
  the linear criterion (and hence yielding the bound `2` on $\mathcal{P}$) while strictly violating
  the Ravichandran–Verma quadratic criterion.
-/

public section

open Filter MeasureTheory Metric Set Topology

namespace Complex

/-! ### Auxiliary moment, Cauchy–Schwarz, and Herglotz-reduction lemmas -/

private lemma circle_conj_mul_coe (ζ : Circle) :
    starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ) = 1 := by
  rw [mul_comm, mul_conj, normSq_eq_norm_sq, Circle.norm_coe]
  norm_num

private lemma continuous_circle_coe : Continuous (fun ζ : Circle ↦ (ζ : ℂ)) :=
  continuous_subtype_val

private lemma integrable_of_continuous_circle {E : Type*} [NormedAddCommGroup E]
    (μ : Measure Circle) [IsFiniteMeasure μ] {f : Circle → E} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma continuous_circle_conj_coe :
    Continuous (fun ζ : Circle ↦ starRingEnd ℂ (ζ : ℂ)) :=
  continuous_conj.comp continuous_circle_coe

private lemma integrable_circle_pow (μ : Measure Circle) [IsFiniteMeasure μ] (k : ℕ) :
    Integrable (fun ζ : Circle ↦ (starRingEnd ℂ (ζ : ℂ)) ^ k) μ :=
  integrable_of_continuous_circle μ (continuous_circle_conj_coe.pow k)

private lemma sq_integral_mul_le_of_continuous (μ : Measure Circle) [IsFiniteMeasure μ]
    {a b : Circle → ℝ} (ha : Continuous a) (hb : Continuous b) :
    (∫ ζ : Circle, a ζ * b ζ ∂μ) ^ 2 ≤
      (∫ ζ : Circle, a ζ ^ 2 ∂μ) * (∫ ζ : Circle, b ζ ^ 2 ∂μ) := by
  set A : ℝ := ∫ ζ : Circle, a ζ ^ 2 ∂μ
  set B : ℝ := ∫ ζ : Circle, a ζ * b ζ ∂μ
  set C : ℝ := ∫ ζ : Circle, b ζ ^ 2 ∂μ
  have ha2 : Integrable (fun ζ : Circle ↦ a ζ ^ 2) μ :=
    integrable_of_continuous_circle μ (ha.pow 2)
  have hab : Integrable (fun ζ : Circle ↦ a ζ * b ζ) μ :=
    integrable_of_continuous_circle μ (ha.mul hb)
  have hb2 : Integrable (fun ζ : Circle ↦ b ζ ^ 2) μ :=
    integrable_of_continuous_circle μ (hb.pow 2)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t ↦ by
    have hnn : 0 ≤ ∫ ζ : Circle, (t * a ζ - b ζ) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : (fun ζ : Circle ↦ (t * a ζ - b ζ) ^ 2) =
        fun ζ : Circle ↦ t ^ 2 * (a ζ ^ 2) - (2 * t) * (a ζ * b ζ) + b ζ ^ 2 := by
      ext ζ; ring
    have h1 : Integrable (fun ζ : Circle ↦ t ^ 2 * a ζ ^ 2) μ := ha2.const_mul (t ^ 2)
    have h2 : Integrable (fun ζ : Circle ↦ (2 * t) * (a ζ * b ζ)) μ := hab.const_mul (2 * t)
    have h12 : Integrable (fun ζ : Circle ↦ t ^ 2 * a ζ ^ 2 - (2 * t) * (a ζ * b ζ)) μ :=
      integrable_of_continuous_circle μ
        ((continuous_const.mul (ha.pow 2)).sub (continuous_const.mul (ha.mul hb)))
    rw [hexp, integral_add h12 hb2, integral_sub h1 h2, integral_const_mul,
      integral_const_mul] at hnn
    exact hnn
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hB
      have hcontra := hquad ((C + 1) / (2 * B))
      rw [← hA0, mul_zero, zero_sub] at hcontra
      have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hB
      have hsimp : -(2 * ((C + 1) / (2 * B)) * B) + C = -1 := by
        field_simp [h2B]; ring
      linarith
    rw [hB0, ← hA0]; norm_num
  · have hdisc := hquad (B / A)
    have hcalc : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hcalc, div_nonneg_iff] at hdisc
    rcases hdisc with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

private lemma taylorCoeffZero_eq_two_mul_circleMoment {p : ℂ → ℂ} {μ : Measure Circle}
    [IsProbabilityMeasure μ] (hrep : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = μ.herglotzTransform z)
    {k : ℕ} (hk : 1 ≤ k) : taylorCoeffZero p k = 2 * circleMoment μ k := by
  have hev : p =ᶠ[𝓝 (0 : ℂ)] μ.herglotzTransform :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) hrep
  rw [taylorCoeffZero_def, hev.iteratedDeriv_eq k]
  exact iteratedDeriv_herglotzTransform_zero_div_factorial μ hk

private lemma integral_f1_mul_f2 (μ : Measure Circle) [IsProbabilityMeasure μ]
    {α β γ lam r : ℝ} (hm₁ : circleMoment μ 1 = (r : ℂ)) :
    let w : Circle → ℂ := fun ζ ↦ starRingEnd ℂ (ζ : ℂ)
    let f₂ : Circle → ℂ := fun ζ ↦ w ζ ^ 2 - 2 * ((α * r : ℝ) : ℂ) * w ζ
    let C : ℂ := 2 * (lam : ℂ) * circleMoment μ 2 - 2 * ((β * r ^ 2 : ℝ) : ℂ)
    let f₁ : Circle → ℂ := fun ζ ↦ f₂ ζ - C
    let E : ℂ := (γ : ℂ) * (2 * (r : ℂ)) ^ 4 + (lam : ℂ) * (2 * circleMoment μ 2) ^ 2 +
      2 * (α : ℂ) * (2 * (r : ℂ)) * (2 * circleMoment μ 3) -
      (3 / 2 : ℂ) * (β : ℂ) * (2 * (r : ℂ)) ^ 2 * (2 * circleMoment μ 2) -
      2 * circleMoment μ 4
    ∫ ζ : Circle, f₁ ζ * f₂ ζ ∂μ =
      -E / 2 + 4 * ((r : ℂ) ^ 2) *
        ((((α * (lam + α) - β : ℝ) : ℂ) * circleMoment μ 2) -
          (((α * β - 2 * γ : ℝ) : ℂ) * (r : ℂ) ^ 2)) := by
  intro w f₂ C f₁ E
  have hw_cont : Continuous w := continuous_circle_conj_coe
  have hi4 : Integrable (fun ζ : Circle ↦ w ζ ^ 4) μ := integrable_circle_pow μ 4
  have hi3 : Integrable (fun ζ : Circle ↦ 4 * ((α * r : ℝ) : ℂ) * w ζ ^ 3) μ :=
    integrable_of_continuous_circle μ (continuous_const.mul (hw_cont.pow 3))
  have hi2 : Integrable (fun ζ : Circle ↦ (4 * ((α * r : ℝ) : ℂ) ^ 2 - C) * w ζ ^ 2) μ :=
    integrable_of_continuous_circle μ (continuous_const.mul (hw_cont.pow 2))
  have hi1 : Integrable (fun ζ : Circle ↦ (2 * ((α * r : ℝ) : ℂ) * C) * w ζ) μ :=
    integrable_of_continuous_circle μ (continuous_const.mul hw_cont)
  have hi43 : Integrable (fun ζ : Circle ↦ w ζ ^ 4 - 4 * ((α * r : ℝ) : ℂ) * w ζ ^ 3) μ :=
    integrable_of_continuous_circle μ
      ((hw_cont.pow 4).sub (continuous_const.mul (hw_cont.pow 3)))
  have hi432 : Integrable (fun ζ : Circle ↦
      w ζ ^ 4 - 4 * ((α * r : ℝ) : ℂ) * w ζ ^ 3 +
        (4 * ((α * r : ℝ) : ℂ) ^ 2 - C) * w ζ ^ 2) μ :=
    integrable_of_continuous_circle μ
      (((hw_cont.pow 4).sub (continuous_const.mul (hw_cont.pow 3))).add
        (continuous_const.mul (hw_cont.pow 2)))
  have hexp : (fun ζ : Circle ↦ f₁ ζ * f₂ ζ) = fun ζ : Circle ↦
      (w ζ ^ 4 - 4 * ((α * r : ℝ) : ℂ) * w ζ ^ 3 +
        (4 * ((α * r : ℝ) : ℂ) ^ 2 - C) * w ζ ^ 2) +
        (2 * ((α * r : ℝ) : ℂ) * C) * w ζ := by
    ext ζ
    dsimp only [f₁, f₂]
    ring
  rw [hexp, integral_add hi432 hi1, integral_add hi43 hi2, integral_sub hi4 hi3,
    integral_const_mul, integral_const_mul, integral_const_mul]
  rw [show (∫ ζ : Circle, w ζ ^ 4 ∂μ) = circleMoment μ 4 from (circleMoment_def μ 4).symm,
    show (∫ ζ : Circle, w ζ ^ 3 ∂μ) = circleMoment μ 3 from (circleMoment_def μ 3).symm,
    show (∫ ζ : Circle, w ζ ^ 2 ∂μ) = circleMoment μ 2 from (circleMoment_def μ 2).symm,
    show (∫ ζ : Circle, w ζ ∂μ) = circleMoment μ 1 from by
      simpa only [pow_one] using (circleMoment_def μ 1).symm,
    hm₁]
  dsimp only [C, E]
  push_cast
  ring

private lemma integral_f2_mul_conj_f2 (μ : Measure Circle) [IsProbabilityMeasure μ]
    {α r : ℝ} (hm₁ : circleMoment μ 1 = (r : ℂ)) :
    let w : Circle → ℂ := fun ζ ↦ starRingEnd ℂ (ζ : ℂ)
    let f₂ : Circle → ℂ := fun ζ ↦ w ζ ^ 2 - 2 * ((α * r : ℝ) : ℂ) * w ζ
    ∫ ζ : Circle, f₂ ζ * starRingEnd ℂ (f₂ ζ) ∂μ =
      ((1 - 4 * α * (1 - α) * r ^ 2 : ℝ) : ℂ) := by
  intro w f₂
  have hw_cont : Continuous w := continuous_circle_conj_coe
  have hz_cont : Continuous (fun ζ : Circle ↦ (ζ : ℂ)) := continuous_circle_coe
  have hi1 : Integrable (fun ζ : Circle ↦ 2 * ((α * r : ℝ) : ℂ) * w ζ) μ :=
    integrable_of_continuous_circle μ (continuous_const.mul hw_cont)
  have hi_coe : Integrable (fun ζ : Circle ↦ 2 * ((α * r : ℝ) : ℂ) * (ζ : ℂ)) μ :=
    integrable_of_continuous_circle μ (continuous_const.mul hz_cont)
  have h1c : Integrable (fun _ : Circle ↦ (1 : ℂ)) μ := integrable_const (1 : ℂ)
  have h4c : Integrable (fun _ : Circle ↦ 4 * ((α * r : ℝ) : ℂ) ^ 2) μ := integrable_const _
  have h1w : Integrable (fun ζ : Circle ↦ (1 : ℂ) - 2 * ((α * r : ℝ) : ℂ) * w ζ) μ :=
    integrable_of_continuous_circle μ (continuous_const.sub (continuous_const.mul hw_cont))
  have h1wz : Integrable
      (fun ζ : Circle ↦ (1 : ℂ) - 2 * ((α * r : ℝ) : ℂ) * w ζ - 2 * ((α * r : ℝ) : ℂ) * (ζ : ℂ))
      μ :=
    integrable_of_continuous_circle μ
      ((continuous_const.sub (continuous_const.mul hw_cont)).sub (continuous_const.mul hz_cont))
  have hexp : (fun ζ : Circle ↦ f₂ ζ * starRingEnd ℂ (f₂ ζ)) = fun ζ : Circle ↦
      ((1 : ℂ) - 2 * ((α * r : ℝ) : ℂ) * w ζ - 2 * ((α * r : ℝ) : ℂ) * (ζ : ℂ)) +
        4 * ((α * r : ℝ) : ℂ) ^ 2 := by
    ext ζ
    have hconj_f2 : starRingEnd ℂ (f₂ ζ) =
        (ζ : ℂ) ^ 2 - 2 * ((α * r : ℝ) : ℂ) * (ζ : ℂ) := by
      dsimp only [f₂, w]
      simp only [map_sub, map_mul, map_pow, map_ofNat, conj_ofReal, conj_conj]
    have hmul : w ζ * (ζ : ℂ) = 1 := circle_conj_mul_coe ζ
    have hsq : w ζ ^ 2 * (ζ : ℂ) ^ 2 = 1 := by
      rw [← mul_pow, hmul, one_pow]
    have h21 : w ζ ^ 2 * (ζ : ℂ) = w ζ := by
      rw [pow_two, mul_assoc, hmul, mul_one]
    have h12 : w ζ * (ζ : ℂ) ^ 2 = (ζ : ℂ) := by
      rw [pow_two, ← mul_assoc, hmul, one_mul]
    calc f₂ ζ * starRingEnd ℂ (f₂ ζ)
        = (w ζ ^ 2 - 2 * ((α * r : ℝ) : ℂ) * w ζ) *
            ((ζ : ℂ) ^ 2 - 2 * ((α * r : ℝ) : ℂ) * (ζ : ℂ)) := by
            dsimp only [f₂]; rw [hconj_f2]
      _ = w ζ ^ 2 * (ζ : ℂ) ^ 2 - 2 * ((α * r : ℝ) : ℂ) * (w ζ ^ 2 * (ζ : ℂ)) -
            2 * ((α * r : ℝ) : ℂ) * (w ζ * (ζ : ℂ) ^ 2) +
            4 * ((α * r : ℝ) : ℂ) ^ 2 * (w ζ * (ζ : ℂ)) := by ring
      _ = ((1 : ℂ) - 2 * ((α * r : ℝ) : ℂ) * w ζ - 2 * ((α * r : ℝ) : ℂ) * (ζ : ℂ)) +
            4 * ((α * r : ℝ) : ℂ) ^ 2 := by
            rw [hsq, h21, h12, hmul]; ring
  have hw_int : ∫ ζ : Circle, w ζ ∂μ = (r : ℂ) := by
    rw [← hm₁, circleMoment_def]
    simp only [pow_one]
    rfl
  have hcoe_int : ∫ ζ : Circle, (ζ : ℂ) ∂μ = (r : ℂ) := by
    have hconj_int : ∫ ζ : Circle, starRingEnd ℂ (w ζ) ∂μ = starRingEnd ℂ (∫ ζ : Circle, w ζ ∂μ) :=
      integral_conj
    have hcoe_eq : (fun ζ : Circle ↦ (ζ : ℂ)) = fun ζ : Circle ↦ starRingEnd ℂ (w ζ) := by
      ext ζ; simp [w]
    rw [hcoe_eq, hconj_int, hw_int, conj_ofReal]
  rw [hexp, integral_add h1wz h4c, integral_sub h1w hi_coe, integral_sub h1c hi1,
    integral_const_mul, integral_const_mul, hw_int, hcoe_int, integral_const, integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  push_cast
  ring

private lemma integral_norm_sq_f2 (μ : Measure Circle) [IsProbabilityMeasure μ]
    {α r : ℝ} (hm₁ : circleMoment μ 1 = (r : ℂ)) :
    let w : Circle → ℂ := fun ζ ↦ starRingEnd ℂ (ζ : ℂ)
    let f₂ : Circle → ℂ := fun ζ ↦ w ζ ^ 2 - 2 * ((α * r : ℝ) : ℂ) * w ζ
    ∫ ζ : Circle, ‖f₂ ζ‖ ^ 2 ∂μ = 1 - 4 * α * (1 - α) * r ^ 2 := by
  intro w f₂
  have hc : (∫ ζ : Circle, ((‖f₂ ζ‖ ^ 2 : ℝ) : ℂ) ∂μ) =
      ((∫ ζ : Circle, ‖f₂ ζ‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal
  have hrew : (fun ζ : Circle ↦ ((‖f₂ ζ‖ ^ 2 : ℝ) : ℂ)) =
      fun ζ : Circle ↦ f₂ ζ * starRingEnd ℂ (f₂ ζ) := by
    ext ζ; rw [mul_comm, conj_mul', ofReal_pow]
  rw [hrew, integral_f2_mul_conj_f2 μ hm₁] at hc
  have hre := congrArg Complex.re hc
  simpa only [ofReal_re] using hre.symm

private lemma integral_norm_sq_f1_le (μ : Measure Circle) [IsProbabilityMeasure μ]
    {α β lam r : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hm₁ : circleMoment μ 1 = (r : ℂ)) :
    let w : Circle → ℂ := fun ζ ↦ starRingEnd ℂ (ζ : ℂ)
    let f₂ : Circle → ℂ := fun ζ ↦ w ζ ^ 2 - 2 * ((α * r : ℝ) : ℂ) * w ζ
    let C : ℂ := 2 * (lam : ℂ) * circleMoment μ 2 - 2 * ((β * r ^ 2 : ℝ) : ℂ)
    let f₁ : Circle → ℂ := fun ζ ↦ f₂ ζ - C
    ∫ ζ : Circle, ‖f₁ ζ‖ ^ 2 ∂μ ≤
      1 - 4 * α * (1 - α) * r ^ 2 + (β - 2 * lam * α) ^ 2 / (lam * (1 - lam)) * r ^ 4 := by
  intro w f₂ C f₁
  have hc : (∫ ζ : Circle, ((‖f₁ ζ‖ ^ 2 : ℝ) : ℂ) ∂μ) =
      ((∫ ζ : Circle, ‖f₁ ζ‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal
  have hrew : (fun ζ : Circle ↦ ((‖f₁ ζ‖ ^ 2 : ℝ) : ℂ)) =
      fun ζ : Circle ↦ f₁ ζ * starRingEnd ℂ (f₁ ζ) := by
    ext ζ; rw [mul_comm, conj_mul', ofReal_pow]
  rw [hrew] at hc
  have hw_cont : Continuous w := continuous_circle_conj_coe
  have hf2_cont : Continuous f₂ :=
    (hw_cont.pow 2).sub (continuous_const.mul hw_cont)
  have hf2_conj_cont : Continuous (fun ζ : Circle ↦ starRingEnd ℂ (f₂ ζ)) :=
    continuous_conj.comp hf2_cont
  have hf2_int : Integrable (fun ζ : Circle ↦ starRingEnd ℂ C * f₂ ζ) μ :=
    integrable_of_continuous_circle μ (continuous_const.mul hf2_cont)
  have hf2_sq_int : Integrable (fun ζ : Circle ↦ f₂ ζ * starRingEnd ℂ (f₂ ζ)) μ :=
    integrable_of_continuous_circle μ (hf2_cont.mul hf2_conj_cont)
  have hf2_conj_int : Integrable (fun ζ : Circle ↦ C * starRingEnd ℂ (f₂ ζ)) μ :=
    integrable_of_continuous_circle μ (continuous_const.mul hf2_conj_cont)
  have hCc_int : Integrable (fun _ : Circle ↦ C * starRingEnd ℂ C) μ := integrable_const _
  have h12 : Integrable (fun ζ : Circle ↦ f₂ ζ * starRingEnd ℂ (f₂ ζ) - starRingEnd ℂ C * f₂ ζ) μ :=
    integrable_of_continuous_circle μ
      ((hf2_cont.mul hf2_conj_cont).sub (continuous_const.mul hf2_cont))
  have h123 : Integrable (fun ζ : Circle ↦
      f₂ ζ * starRingEnd ℂ (f₂ ζ) - starRingEnd ℂ C * f₂ ζ - C * starRingEnd ℂ (f₂ ζ)) μ :=
    integrable_of_continuous_circle μ
      (((hf2_cont.mul hf2_conj_cont).sub (continuous_const.mul hf2_cont)).sub
        (continuous_const.mul hf2_conj_cont))
  have hexp : (fun ζ : Circle ↦ f₁ ζ * starRingEnd ℂ (f₁ ζ)) = fun ζ : Circle ↦
      (f₂ ζ * starRingEnd ℂ (f₂ ζ) - starRingEnd ℂ C * f₂ ζ -
        C * starRingEnd ℂ (f₂ ζ)) + C * starRingEnd ℂ C := by
    ext ζ
    dsimp only [f₁]
    simp only [map_sub]
    ring
  have hf2_integral : ∫ ζ : Circle, f₂ ζ ∂μ = circleMoment μ 2 - 2 * ((α * r ^ 2 : ℝ) : ℂ) := by
    have hi2 : Integrable (fun ζ : Circle ↦ w ζ ^ 2) μ := integrable_circle_pow μ 2
    have hi1 : Integrable (fun ζ : Circle ↦ 2 * ((α * r : ℝ) : ℂ) * w ζ) μ :=
      integrable_of_continuous_circle μ (continuous_const.mul hw_cont)
    dsimp only [f₂]
    rw [integral_sub hi2 hi1, integral_const_mul,
      show (∫ ζ : Circle, w ζ ^ 2 ∂μ) = circleMoment μ 2 from (circleMoment_def μ 2).symm,
      show (∫ ζ : Circle, w ζ ∂μ) = circleMoment μ 1 from by
        simpa only [pow_one] using (circleMoment_def μ 1).symm,
      hm₁]
    push_cast; ring
  have hf2_conj_integral :
      ∫ ζ : Circle, starRingEnd ℂ (f₂ ζ) ∂μ =
        starRingEnd ℂ (circleMoment μ 2 - 2 * ((α * r ^ 2 : ℝ) : ℂ)) := by
    rw [integral_conj, hf2_integral]
  have hf2_sq_integral :
      ∫ ζ : Circle, f₂ ζ * starRingEnd ℂ (f₂ ζ) ∂μ =
        ((1 - 4 * α * (1 - α) * r ^ 2 : ℝ) : ℂ) :=
    integral_f2_mul_conj_f2 μ hm₁
  rw [hexp, integral_add h123 hCc_int, integral_sub h12 hf2_conj_int,
    integral_sub hf2_sq_int hf2_int, integral_const_mul, integral_const_mul, hf2_sq_integral,
    hf2_integral, hf2_conj_integral, integral_const] at hc
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hc
  have hre := congrArg Complex.re hc
  simp only [ofReal_re] at hre
  rw [← hre]
  set x : ℝ := (circleMoment μ 2).re
  set y : ℝ := (circleMoment μ 2).im
  have hC_re : C.re = 2 * lam * x - 2 * β * r ^ 2 := by
    dsimp only [C, x, y]
    simp only [sub_re, mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im]
    ring
  have hC_im : C.im = 2 * lam * y := by
    dsimp only [C, x, y]
    simp only [sub_im, mul_im, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im]
    ring
  have hre_eval :
      (((1 - 4 * α * (1 - α) * r ^ 2 : ℝ) : ℂ) -
          starRingEnd ℂ C * (circleMoment μ 2 - 2 * ((α * r ^ 2 : ℝ) : ℂ)) -
          C * starRingEnd ℂ (circleMoment μ 2 - 2 * ((α * r ^ 2 : ℝ) : ℂ)) +
          C * starRingEnd ℂ C).re =
        1 - 4 * α * (1 - α) * r ^ 2 - 2 * (C.re * (x - 2 * α * r ^ 2) + C.im * y) +
          (C.re ^ 2 + C.im ^ 2) := by
    simp only [add_re, sub_re, ofReal_re, mul_re, conj_re, conj_im, sub_im, ofReal_im, mul_im,
      re_ofNat, im_ofNat]
    change _ - _ - _ + _ = 1 - 4 * α * (1 - α) * r ^ 2 -
      2 * (C.re * ((circleMoment μ 2).re - 2 * α * r ^ 2) + C.im * (circleMoment μ 2).im) +
      (C.re ^ 2 + C.im ^ 2)
    ring
  rw [hre_eval, hC_re, hC_im]
  have hlamD_pos : 0 < lam * (1 - lam) := mul_pos hlam0 (sub_pos.mpr hlam1)
  have hident :
      1 - 4 * α * (1 - α) * r ^ 2 -
          2 * ((2 * lam * x - 2 * β * r ^ 2) * (x - 2 * α * r ^ 2) + (2 * lam * y) * y) +
          ((2 * lam * x - 2 * β * r ^ 2) ^ 2 + (2 * lam * y) ^ 2) =
        1 - 4 * α * (1 - α) * r ^ 2 + (β - 2 * lam * α) ^ 2 / (lam * (1 - lam)) * r ^ 4 -
          4 * lam * (1 - lam) * y ^ 2 -
          (2 * lam * (1 - lam) * x - (2 * α * lam + β * (1 - 2 * lam)) * r ^ 2) ^ 2 /
            (lam * (1 - lam)) := by
    field_simp [hlamD_pos.ne']
    ring
  rw [hident]
  have hy_nn : 0 ≤ 4 * lam * (1 - lam) * y ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlam0.le) (sub_nonneg.mpr hlam1.le))
      (sq_nonneg y)
  have hx_nn :
      0 ≤ (2 * lam * (1 - lam) * x - (2 * α * lam + β * (1 - 2 * lam)) * r ^ 2) ^ 2 /
        (lam * (1 - lam)) :=
    div_nonneg (sq_nonneg _) hlamD_pos.le
  linarith

/-! ### Main fourth-order linear and Ravichandran–Verma Carathéodory inequalities -/

/-- **Fourth-order linear Carathéodory coefficient inequality.** For every normalized Carathéodory
function `p` and real parameters `α, lam ∈ (0, 1)` and `β, γ : ℝ` satisfying
`4 * (|α * (lam + α) - β| + |α * β - 2 * γ|) + (β - 2 * lam * α) ^ 2 / (2 * lam * (1 - lam)) ≤
4 * α * (1 - α)`, the fourth-order combination
`‖γ c₁⁴ + lam c₂² + 2 α c₁ c₃ - (3 / 2) β c₁² c₂ - c₄‖` is at most `2`. -/
theorem IsNormalizedCaratheodory.norm_fourthCoeff_linear_le {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {α β γ lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hcond :
      4 * (|α * (lam + α) - β| + |α * β - 2 * γ|) +
          (β - 2 * lam * α) ^ 2 / (2 * lam * (1 - lam)) ≤
        4 * α * (1 - α)) :
    ‖(γ : ℂ) * taylorCoeffZero p 1 ^ 4 + (lam : ℂ) * taylorCoeffZero p 2 ^ 2 +
        2 * (α : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
        (3 / 2 : ℂ) * (β : ℂ) * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 -
        taylorCoeffZero p 4‖ ≤ 2 := by
  obtain ⟨u, hu_norm, hp₁, hc1_rot⟩ := hp.exists_unit_comp_mul_taylorCoeffZero_one_eq_norm
  let p₁ : ℂ → ℂ := fun z ↦ p (u * z)
  have hp1_eq : ∀ k : ℕ, taylorCoeffZero p₁ k = u ^ k * taylorCoeffZero p k :=
    fun k ↦ hp.taylorCoeffZero_comp_mul hu_norm.le k
  have hrot :
      (γ : ℂ) * taylorCoeffZero p₁ 1 ^ 4 + (lam : ℂ) * taylorCoeffZero p₁ 2 ^ 2 +
          2 * (α : ℂ) * taylorCoeffZero p₁ 1 * taylorCoeffZero p₁ 3 -
          (3 / 2 : ℂ) * (β : ℂ) * taylorCoeffZero p₁ 1 ^ 2 * taylorCoeffZero p₁ 2 -
          taylorCoeffZero p₁ 4 =
        u ^ 4 *
          ((γ : ℂ) * taylorCoeffZero p 1 ^ 4 + (lam : ℂ) * taylorCoeffZero p 2 ^ 2 +
            2 * (α : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
            (3 / 2 : ℂ) * (β : ℂ) * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 -
            taylorCoeffZero p 4) := by
    rw [hp1_eq 1, hp1_eq 2, hp1_eq 3, hp1_eq 4]
    ring
  have hnorm_rot :
      ‖(γ : ℂ) * taylorCoeffZero p₁ 1 ^ 4 + (lam : ℂ) * taylorCoeffZero p₁ 2 ^ 2 +
          2 * (α : ℂ) * taylorCoeffZero p₁ 1 * taylorCoeffZero p₁ 3 -
          (3 / 2 : ℂ) * (β : ℂ) * taylorCoeffZero p₁ 1 ^ 2 * taylorCoeffZero p₁ 2 -
          taylorCoeffZero p₁ 4‖ =
        ‖(γ : ℂ) * taylorCoeffZero p 1 ^ 4 + (lam : ℂ) * taylorCoeffZero p 2 ^ 2 +
          2 * (α : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
          (3 / 2 : ℂ) * (β : ℂ) * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 -
          taylorCoeffZero p 4‖ := by
    rw [hrot, norm_mul, norm_pow, hu_norm, one_pow, one_mul]
  rw [← hnorm_rot]
  set r : ℝ := ‖taylorCoeffZero p 1‖ / 2
  have hr_nn : 0 ≤ r := by positivity
  have hc1_le : ‖taylorCoeffZero p 1‖ ≤ 2 := by
    rw [taylorCoeffZero_def]
    exact hp.norm_iteratedDeriv_zero_div_factorial_le le_rfl
  have hr_le : r ≤ 1 := by dsimp only [r]; linarith
  have hc1_p1 : taylorCoeffZero p₁ 1 = 2 * (r : ℂ) := by
    change taylorCoeffZero (fun z ↦ p (u * z)) 1 = 2 * (r : ℂ)
    rw [hc1_rot]
    dsimp only [r]
    push_cast
    ring
  obtain ⟨μ, hprob, hrep⟩ := exists_isProbabilityMeasure_herglotzTransform_eq hp₁
  have hm1_eq : 2 * circleMoment μ 1 = 2 * (r : ℂ) := by
    rw [← taylorCoeffZero_eq_two_mul_circleMoment hrep (k := 1) le_rfl, hc1_p1]
  have hm₁ : circleMoment μ 1 = (r : ℂ) := by linear_combination hm1_eq / 2
  have hc2_p1 : taylorCoeffZero p₁ 2 = 2 * circleMoment μ 2 :=
    taylorCoeffZero_eq_two_mul_circleMoment hrep (k := 2) (by decide)
  have hc3_p1 : taylorCoeffZero p₁ 3 = 2 * circleMoment μ 3 :=
    taylorCoeffZero_eq_two_mul_circleMoment hrep (k := 3) (by decide)
  have hc4_p1 : taylorCoeffZero p₁ 4 = 2 * circleMoment μ 4 :=
    taylorCoeffZero_eq_two_mul_circleMoment hrep (k := 4) (by decide)
  set E : ℂ :=
    (γ : ℂ) * taylorCoeffZero p₁ 1 ^ 4 + (lam : ℂ) * taylorCoeffZero p₁ 2 ^ 2 +
      2 * (α : ℂ) * taylorCoeffZero p₁ 1 * taylorCoeffZero p₁ 3 -
      (3 / 2 : ℂ) * (β : ℂ) * taylorCoeffZero p₁ 1 ^ 2 * taylorCoeffZero p₁ 2 -
      taylorCoeffZero p₁ 4
  have hE_eq :
      E = (γ : ℂ) * (2 * (r : ℂ)) ^ 4 + (lam : ℂ) * (2 * circleMoment μ 2) ^ 2 +
        2 * (α : ℂ) * (2 * (r : ℂ)) * (2 * circleMoment μ 3) -
        (3 / 2 : ℂ) * (β : ℂ) * (2 * (r : ℂ)) ^ 2 * (2 * circleMoment μ 2) -
        2 * circleMoment μ 4 := by
    dsimp only [E]
    rw [hc1_p1, hc2_p1, hc3_p1, hc4_p1]
  let w : Circle → ℂ := fun ζ ↦ starRingEnd ℂ (ζ : ℂ)
  let f₂ : Circle → ℂ := fun ζ ↦ w ζ ^ 2 - 2 * ((α * r : ℝ) : ℂ) * w ζ
  let C : ℂ := 2 * (lam : ℂ) * circleMoment μ 2 - 2 * ((β * r ^ 2 : ℝ) : ℂ)
  let f₁ : Circle → ℂ := fun ζ ↦ f₂ ζ - C
  have hf_int := integral_f1_mul_f2 μ (α := α) (β := β) (γ := γ) (lam := lam) (r := r) hm₁
  dsimp only at hf_int
  rw [← hE_eq] at hf_int
  have hE_half :
      -E / 2 = (∫ ζ : Circle, f₁ ζ * f₂ ζ ∂μ) -
        4 * ((r : ℂ) ^ 2) *
          ((((α * (lam + α) - β : ℝ) : ℂ) * circleMoment μ 2) -
            (((α * β - 2 * γ : ℝ) : ℂ) * (r : ℂ) ^ 2)) := by
    linear_combination -hf_int
  have hw_cont : Continuous w := continuous_circle_conj_coe
  have hf2_cont : Continuous f₂ := (hw_cont.pow 2).sub (continuous_const.mul hw_cont)
  have hf1_cont : Continuous f₁ := hf2_cont.sub continuous_const
  have hcs := sq_integral_mul_le_of_continuous μ hf1_cont.norm hf2_cont.norm
  have hnorm_f2 : ∫ ζ : Circle, ‖f₂ ζ‖ ^ 2 ∂μ = 1 - 4 * α * (1 - α) * r ^ 2 :=
    integral_norm_sq_f2 μ (α := α) (r := r) hm₁
  have hnorm_f1 :
      ∫ ζ : Circle, ‖f₁ ζ‖ ^ 2 ∂μ ≤
        1 - 4 * α * (1 - α) * r ^ 2 + (β - 2 * lam * α) ^ 2 / (lam * (1 - lam)) * r ^ 4 :=
    integral_norm_sq_f1_le μ (α := α) (β := β) (lam := lam) (r := r) hlam0 hlam1 hm₁
  set X : ℝ := 1 - 4 * α * (1 - α) * r ^ 2
  set Y : ℝ := (β - 2 * lam * α) ^ 2 / (lam * (1 - lam)) * r ^ 4
  have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
  have hr2_le : r ^ 2 ≤ 1 := by nlinarith
  have h4α_nn : 0 ≤ 4 * α * (1 - α) := by nlinarith
  have h4α_le : 4 * α * (1 - α) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * α)]
  have hX_nn : 0 ≤ X := by dsimp only [X]; nlinarith
  have hlamD_pos : 0 < lam * (1 - lam) := mul_pos hlam0 (sub_pos.mpr hlam1)
  have hY_nn : 0 ≤ Y := mul_nonneg (div_nonneg (sq_nonneg _) hlamD_pos.le) (pow_nonneg hr_nn 4)
  have hint_nn : 0 ≤ ∫ ζ : Circle, ‖f₁ ζ‖ * ‖f₂ ζ‖ ∂μ :=
    integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hprod_sq : (∫ ζ : Circle, ‖f₁ ζ‖ * ‖f₂ ζ‖ ∂μ) ^ 2 ≤ (X + Y / 2) ^ 2 := by
    calc (∫ ζ : Circle, ‖f₁ ζ‖ * ‖f₂ ζ‖ ∂μ) ^ 2
        ≤ (∫ ζ : Circle, ‖f₁ ζ‖ ^ 2 ∂μ) * (∫ ζ : Circle, ‖f₂ ζ‖ ^ 2 ∂μ) := hcs
      _ ≤ (X + Y) * X := mul_le_mul hnorm_f1 hnorm_f2.le (integral_nonneg fun _ ↦ sq_nonneg _)
          (add_nonneg hX_nn hY_nn)
      _ ≤ (X + Y / 2) ^ 2 := by nlinarith [sq_nonneg Y]
  have hint_le : ∫ ζ : Circle, ‖f₁ ζ‖ * ‖f₂ ζ‖ ∂μ ≤ X + Y / 2 := by
    have hxy_nn : 0 ≤ X + Y / 2 := add_nonneg hX_nn (by linarith)
    nlinarith [sq_le_sq.mp hprod_sq, abs_of_nonneg hint_nn, abs_of_nonneg hxy_nn]
  have hI_le : ‖∫ ζ : Circle, f₁ ζ * f₂ ζ ∂μ‖ ≤ X + Y / 2 := by
    calc ‖∫ ζ : Circle, f₁ ζ * f₂ ζ ∂μ‖
        ≤ ∫ ζ : Circle, ‖f₁ ζ * f₂ ζ‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ ζ : Circle, ‖f₁ ζ‖ * ‖f₂ ζ‖ ∂μ := by simp_rw [norm_mul]
      _ ≤ X + Y / 2 := hint_le
  have hm2_le : ‖circleMoment μ 2‖ ≤ 1 := norm_circleMoment_le_one μ 2
  have hrem_le :
      ‖4 * ((r : ℂ) ^ 2) *
          ((((α * (lam + α) - β : ℝ) : ℂ) * circleMoment μ 2) -
            (((α * β - 2 * γ : ℝ) : ℂ) * (r : ℂ) ^ 2))‖ ≤
        4 * r ^ 2 * (|α * (lam + α) - β| + |α * β - 2 * γ|) := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr_nn]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖((α * (lam + α) - β : ℝ) : ℂ) * circleMoment μ 2 -
            ((α * β - 2 * γ : ℝ) : ℂ) * (r : ℂ) ^ 2‖
        ≤ ‖((α * (lam + α) - β : ℝ) : ℂ) * circleMoment μ 2‖ +
            ‖((α * β - 2 * γ : ℝ) : ℂ) * (r : ℂ) ^ 2‖ := norm_sub_le _ _
      _ = |α * (lam + α) - β| * ‖circleMoment μ 2‖ + |α * β - 2 * γ| * r ^ 2 := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_nn]
      _ ≤ |α * (lam + α) - β| * 1 + |α * β - 2 * γ| * 1 := by
          gcongr
      _ = |α * (lam + α) - β| + |α * β - 2 * γ| := by ring
  have hr4_le : r ^ 4 ≤ r ^ 2 := by
    calc r ^ 4 = r ^ 2 * r ^ 2 := by ring
      _ ≤ r ^ 2 * 1 := mul_le_mul_of_nonneg_left hr2_le hr2_nn
      _ = r ^ 2 := mul_one _
  have hY_half_le : Y / 2 ≤ (β - 2 * lam * α) ^ 2 / (2 * lam * (1 - lam)) * r ^ 2 := by
    have hcoeff_nn : 0 ≤ (β - 2 * lam * α) ^ 2 / (2 * lam * (1 - lam)) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have hY_eq : Y / 2 = (β - 2 * lam * α) ^ 2 / (2 * lam * (1 - lam)) * r ^ 4 := by
      dsimp only [Y]
      field_simp [hlamD_pos.ne']
    rw [hY_eq]
    exact mul_le_mul_of_nonneg_left hr4_le hcoeff_nn
  have hE_half_le : ‖-E / 2‖ ≤ 1 := by
    calc ‖-E / 2‖
        ≤ ‖∫ ζ : Circle, f₁ ζ * f₂ ζ ∂μ‖ +
            ‖4 * ((r : ℂ) ^ 2) *
              ((((α * (lam + α) - β : ℝ) : ℂ) * circleMoment μ 2) -
                (((α * β - 2 * γ : ℝ) : ℂ) * (r : ℂ) ^ 2))‖ := by
            rw [hE_half]; exact norm_sub_le _ _
      _ ≤ (X + Y / 2) + 4 * r ^ 2 * (|α * (lam + α) - β| + |α * β - 2 * γ|) :=
            add_le_add hI_le hrem_le
      _ ≤ (1 - 4 * α * (1 - α) * r ^ 2 +
              (β - 2 * lam * α) ^ 2 / (2 * lam * (1 - lam)) * r ^ 2) +
            4 * r ^ 2 * (|α * (lam + α) - β| + |α * β - 2 * γ|) := by
            dsimp only [X]; linarith
      _ = 1 + r ^ 2 *
            (4 * (|α * (lam + α) - β| + |α * β - 2 * γ|) +
              (β - 2 * lam * α) ^ 2 / (2 * lam * (1 - lam)) - 4 * α * (1 - α)) := by
            ring
      _ ≤ 1 + r ^ 2 * 0 := by
            gcongr; linarith
      _ = 1 := by ring
  have hE_norm : ‖E‖ = 2 * ‖-E / 2‖ := by
    rw [norm_div, norm_neg, Complex.norm_ofNat]
    ring
  rw [hE_norm]
  linarith

/-- **Ravichandran–Verma fourth-order Carathéodory coefficient inequality.** For every normalized
Carathéodory function `p` and real parameters `α, lam ∈ (0, 1)` and `β, γ : ℝ` satisfying
`8 * lam * (1 - lam) * ((α * β - 2 * γ) ^ 2 + (α * (lam + α) - β) ^ 2) + α * (1 - α) *
(β - 2 * lam * α) ^ 2 ≤ 4 * α ^ 2 * (1 - α) ^ 2 * lam * (1 - lam)`, the fourth-order combination
`‖γ c₁⁴ + lam c₂² + 2 α c₁ c₃ - (3 / 2) β c₁² c₂ - c₄‖` is at most `2`. -/
theorem IsNormalizedCaratheodory.norm_fourthCoeff_ravichandranVerma_le {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) {α β γ lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hcond :
      8 * lam * (1 - lam) * ((α * β - 2 * γ) ^ 2 + (α * (lam + α) - β) ^ 2) +
          α * (1 - α) * (β - 2 * lam * α) ^ 2 ≤
        4 * α ^ 2 * (1 - α) ^ 2 * lam * (1 - lam)) :
    ‖(γ : ℂ) * taylorCoeffZero p 1 ^ 4 + (lam : ℂ) * taylorCoeffZero p 2 ^ 2 +
        2 * (α : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
        (3 / 2 : ℂ) * (β : ℂ) * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 -
        taylorCoeffZero p 4‖ ≤ 2 := by
  refine hp.norm_fourthCoeff_linear_le hα0 hα1 hlam0 hlam1 ?_
  set M : ℝ := α * (1 - α)
  set D : ℝ := lam * (1 - lam)
  set A : ℝ := |α * (lam + α) - β|
  set B : ℝ := |α * β - 2 * γ|
  set C : ℝ := (β - 2 * lam * α) ^ 2
  have hM_pos : 0 < M := mul_pos hα0 (sub_pos.mpr hα1)
  have hD_pos : 0 < D := mul_pos hlam0 (sub_pos.mpr hlam1)
  have hsq : A ^ 2 + B ^ 2 = (α * (lam + α) - β) ^ 2 + (α * β - 2 * γ) ^ 2 := by
    simp only [A, B, sq_abs]
  have hrv : 4 * D * (A + B) ^ 2 + M * C ≤ 4 * M ^ 2 * D := by
    have h4 : 4 * (A + B) ^ 2 ≤ 8 * (A ^ 2 + B ^ 2) := by
      nlinarith [sq_nonneg (A - B)]
    have h4D : 4 * D * (A + B) ^ 2 ≤ 8 * D * (A ^ 2 + B ^ 2) := by
      calc 4 * D * (A + B) ^ 2 = D * (4 * (A + B) ^ 2) := by ring
        _ ≤ D * (8 * (A ^ 2 + B ^ 2)) := mul_le_mul_of_nonneg_left h4 hD_pos.le
        _ = 8 * D * (A ^ 2 + B ^ 2) := by ring
    calc 4 * D * (A + B) ^ 2 + M * C
        ≤ 8 * D * (A ^ 2 + B ^ 2) + M * C := by linarith
      _ ≤ 4 * M ^ 2 * D := by
          dsimp only [M, D, C]
          rw [hsq]
          linarith
  have hdiv : 4 * (A + B) ^ 2 + M * C / D ≤ 4 * M ^ 2 := by
    have h' : (4 * (A + B) ^ 2 + M * C / D) * D ≤ (4 * M ^ 2) * D := by
      have h1 : (4 * (A + B) ^ 2 + M * C / D) * D = 4 * D * (A + B) ^ 2 + M * C := by
        field_simp [hD_pos.ne']
      rw [h1]
      exact hrv
    exact le_of_mul_le_mul_right h' hD_pos
  have hmul : (4 * (A + B) + C / (2 * D)) * (2 * M) ≤ (4 * M) * (2 * M) := by
    have h1 : (4 * (A + B) + C / (2 * D)) * (2 * M) =
        8 * M * (A + B) + M * C / D := by
      field_simp [hD_pos.ne']; ring
    rw [h1]
    nlinarith [sq_nonneg (M - (A + B))]
  have hlin : (4 * (A + B) + (β - 2 * lam * α) ^ 2 / (2 * lam * (1 - lam))) * (2 * M) ≤
      (4 * α * (1 - α)) * (2 * M) := by
    simpa only [M, D, C, mul_assoc] using hmul
  exact le_of_mul_le_mul_right hlin (mul_pos two_pos hM_pos)

/-! ### Sharpness witness and parameter separation -/

/-- Positive sharpness witness: the fourth-power Cayley function `z ↦ (1 + z ^ 4) / (1 - z ^ 4)`
belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem isNormalizedCaratheodory_cayleyKernel_pow_four :
    IsNormalizedCaratheodory (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) := by
  have hfun : (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) =
      fun z ↦ cayleyCaratheodoryKernel (z ^ 4) := by
    ext z; simp [cayleyCaratheodoryKernel_apply]
  rw [hfun]
  refine isNormalizedCaratheodory_iff.mpr ⟨?_, by simp⟩
  have hmaps : Set.MapsTo (fun z : ℂ ↦ z ^ 4) (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)
  exact isCaratheodoryOnDisc_cayleyCaratheodoryKernel.comp_mapsTo (differentiableOn_id.pow 4) hmaps

private lemma taylorCoeffZero_cayleyKernel_pow_four (n : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) n =
      if n = 0 then 1 else if 4 ∣ n then 2 else 0 := by
  let a : ℕ → ℂ := fun k ↦ if k = 0 then 1 else if 4 ∣ k then 2 else 0
  change taylorCoeffZero (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) n = a n
  refine taylorCoeffZero_eq_of_hasSum_on_ball (fun z hz ↦ ?_) n
  have hz4 : z ^ 4 ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)
  have hs := hasSum_cayleyCaratheodoryKernel hz4
  rw [cayleyCaratheodoryKernel_apply] at hs
  have hinj : Function.Injective (fun m : ℕ ↦ 4 * m) := fun _ _ h ↦ by
    dsimp only at h; omega
  have hrange : ∀ k : ℕ, k ∉ Set.range (fun m : ℕ ↦ 4 * m) → a k * z ^ k = 0 := fun k hk ↦ by
    have hk0 : k ≠ 0 := fun h0 ↦ hk ⟨0, by simp [h0]⟩
    have hk4 : ¬ 4 ∣ k := fun ⟨m, hm⟩ ↦ hk ⟨m, hm.symm⟩
    simp [a, hk0, hk4]
  refine (hinj.hasSum_iff hrange).mp ?_
  refine hs.congr_fun fun m ↦ ?_
  by_cases hm : m = 0
  · subst hm; simp [a]
  · have hm4 : 4 * m ≠ 0 := by omega
    have hdvd : 4 ∣ 4 * m := ⟨m, rfl⟩
    simp [a, hm, hm4, hdvd, pow_mul]

/-- Sharpness attainment: for arbitrary real parameters `α, β, γ, lam`, the fourth-power Cayley
function `z ↦ (1 + z ^ 4) / (1 - z ^ 4)` attains equality `2` in the fourth-order functional. -/
theorem norm_fourthCoeff_cayleyKernel_pow_four {α β γ lam : ℝ} :
    ‖(γ : ℂ) * taylorCoeffZero (fun z ↦ (1 + z ^ 4) / (1 - z ^ 4)) 1 ^ 4 +
        (lam : ℂ) * taylorCoeffZero (fun z ↦ (1 + z ^ 4) / (1 - z ^ 4)) 2 ^ 2 +
        2 * (α : ℂ) * taylorCoeffZero (fun z ↦ (1 + z ^ 4) / (1 - z ^ 4)) 1 *
          taylorCoeffZero (fun z ↦ (1 + z ^ 4) / (1 - z ^ 4)) 3 -
        (3 / 2 : ℂ) * (β : ℂ) * taylorCoeffZero (fun z ↦ (1 + z ^ 4) / (1 - z ^ 4)) 1 ^ 2 *
          taylorCoeffZero (fun z ↦ (1 + z ^ 4) / (1 - z ^ 4)) 2 -
        taylorCoeffZero (fun z ↦ (1 + z ^ 4) / (1 - z ^ 4)) 4‖ = 2 := by
  have hc1 : taylorCoeffZero (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) 1 = 0 := by
    rw [taylorCoeffZero_cayleyKernel_pow_four]; norm_num
  have hc2 : taylorCoeffZero (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) 2 = 0 := by
    rw [taylorCoeffZero_cayleyKernel_pow_four]; norm_num
  have hc3 : taylorCoeffZero (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) 3 = 0 := by
    rw [taylorCoeffZero_cayleyKernel_pow_four]; norm_num
  have hc4 : taylorCoeffZero (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) 4 = 2 := by
    rw [taylorCoeffZero_cayleyKernel_pow_four]; norm_num
  rw [hc1, hc2, hc3, hc4]
  norm_num

/-- Strict parameter-domain separation: there exist real parameters `α, lam ∈ (0, 1)` and
`β, γ : ℝ` satisfying the linear fourth-order criterion of
`Complex.IsNormalizedCaratheodory.norm_fourthCoeff_linear_le` (and hence yielding the bound `2`
for every `p ∈ Complex.IsNormalizedCaratheodory`) while strictly violating the Ravichandran–Verma
quadratic condition of `Complex.IsNormalizedCaratheodory.norm_fourthCoeff_ravichandranVerma_le`. -/
theorem exists_fourthCoeff_linear_and_not_ravichandranVerma :
    ∃ α β γ lam : ℝ,
      0 < α ∧ α < 1 ∧ 0 < lam ∧ lam < 1 ∧
        4 * (|α * (lam + α) - β| + |α * β - 2 * γ|) +
            (β - 2 * lam * α) ^ 2 / (2 * lam * (1 - lam)) ≤
          4 * α * (1 - α) ∧
        4 * α ^ 2 * (1 - α) ^ 2 * lam * (1 - lam) <
          8 * lam * (1 - lam) * ((α * β - 2 * γ) ^ 2 + (α * (lam + α) - β) ^ 2) +
            α * (1 - α) * (β - 2 * lam * α) ^ 2 ∧
        ∀ {p : ℂ → ℂ}, IsNormalizedCaratheodory p →
          ‖(γ : ℂ) * taylorCoeffZero p 1 ^ 4 + (lam : ℂ) * taylorCoeffZero p 2 ^ 2 +
              2 * (α : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
              (3 / 2 : ℂ) * (β : ℂ) * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 -
              taylorCoeffZero p 4‖ ≤ 2 := by
  refine ⟨1 / 2, 1 / 8, 1 / 32, 1 / 8, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun {p} hp ↦ ?_⟩
  exact hp.norm_fourthCoeff_linear_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

end Complex
