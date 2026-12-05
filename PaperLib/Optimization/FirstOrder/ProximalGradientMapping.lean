/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProximalGradient

/-!
# Proximal Gradient Mapping Monotonicity and the Proximal Polyak–Łojasiewicz Condition

Step-size monotonicity of the proximal-gradient mapping and the proximal Polyak–Łojasiewicz (PL)
theory of Karimi, Nutini, and Schmidt (2016) for composite objectives `F(x) = f(x) + R(x)` on a
real inner product space `H`.

## Main declarations

* `Optimization.norm_gradMapping_le_of_le`, `Optimization.antitoneOn_norm_gradMapping`,
  `Optimization.norm_proxGradStep_sub_div_le_of_le`,
  `Optimization.norm_proxGradStep_sub_le_of_le`:
  step-size monotonicity of the proximal-gradient mapping and step displacements.
* `Optimization.proximalPLObjective`, `Optimization.proximalPLGap`,
  `Optimization.proximalPLGap_add_le_proximalPLObjective`,
  `Optimization.isLeast_proximalPLObjective`, `Optimization.proximalPLGap_nonpos`,
  `Optimization.norm_gradMapping_sq_le_neg_two_mul_proximalPLGap`,
  `Optimization.proximalPLGap_eq_zero_iff_gradMapping_eq_zero`,
  `Optimization.proximalPLGap_eq_zero_iff_proxGradStep_eq_self`,
  `Optimization.two_mul_neg_mul_proximalPLGap_le_norm_add_sq`: proximal PL gap and attainment.
* `Optimization.IsProximalPL`, `Optimization.isProximalPL_zero_regularizer_iff`,
  `Optimization.isProximalPL_of_forall_two_mul_sub_le_norm_gradMapping_sq`,
  `Optimization.IsProximalPL.two_mul_sub_le_norm_add_sq`,
  `Optimization.IsProximalPL.le_smooth_param`,
  `Optimization.compositeObj_proxGradStep_le_add_proximalPLGap`,
  `Optimization.IsProximalPL.compositeObj_proxGradStep_sub_le`,
  `Optimization.IsProximalPL.compositeObj_proxGradIter_sub_le`: proximal PL condition, Appendix G
  subgradient bound, parameter bound `μ ≤ L`, and linear convergence.
* `Optimization.isProximalPL_half_norm_sq`, `Optimization.isProximalPL_half_norm_sq_composite`,
  `Optimization.not_isProximalPL_zero_grad`, `Optimization.not_isProximalPL_linear`,
  `Optimization.exists_isProximalPL_and_not_isProximalPL`,
  `Optimization.exists_nontrivial_norm_gradMapping_strict_antitone`: witnesses.
-/

public section

noncomputable section

open TauCeti Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Optimization

/-! ### Step-size monotonicity of the proximal gradient mapping -/

section GradMappingMonotonicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma gradMapping_step_product_nonpos (g : H → H) {R : H → EReal} {γ₁ γ₂ : ℝ≥0}
    (hR : IsProper R) (hlsc : LowerSemicontinuous R)
    (hconv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (x : H) :
    ((γ₂ : ℝ) * ‖gradMapping g R γ₂ x‖ - (γ₁ : ℝ) * ‖gradMapping g R γ₁ x‖) *
        (‖gradMapping g R γ₂ x‖ - ‖gradMapping g R γ₁ x‖) ≤ 0 := by
  set G₁ := gradMapping g R γ₁ x; set G₂ := gradMapping g R γ₂ x
  set p₁ := proxGradStep g R γ₁ x; set p₂ := proxGradStep g R γ₂ x
  have hmono := apply_le_apply_of_mem_subdifferential (innerₗ H)
    (gradMapping_sub_mem_subdifferential g hR hlsc hconv hγ₂ x)
    (gradMapping_sub_mem_subdifferential g hR hlsc hconv hγ₁ x)
  simp only [innerₗ_apply_apply] at hmono
  have hnonneg : 0 ≤ ⟪p₁ - p₂, G₁ - G₂⟫ := by
    rw [show G₁ - G₂ = (G₁ - g x) - (G₂ - g x) by abel, inner_sub_right]
    exact sub_nonneg.mpr hmono
  have hp : p₁ - p₂ = (γ₂ : ℝ) • G₂ - (γ₁ : ℝ) • G₁ := by
    dsimp only [p₁, p₂]
    rw [proxGradStep_eq_sub_smul_gradMapping g R hγ₁ x,
      proxGradStep_eq_sub_smul_gradMapping g R hγ₂ x]
    abel
  rw [hp, inner_sub_left, inner_sub_right, inner_sub_right] at hnonneg
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq] at hnonneg
  have hcomm : ⟪G₂, G₁⟫ = ⟪G₁, G₂⟫ := real_inner_comm _ _
  rw [hcomm] at hnonneg
  have hmul : ((γ₁ : ℝ) + (γ₂ : ℝ)) * ⟪G₁, G₂⟫ ≤
      ((γ₁ : ℝ) + (γ₂ : ℝ)) * (‖G₁‖ * ‖G₂‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm G₁ G₂)
      (add_nonneg (NNReal.coe_nonneg γ₁) (NNReal.coe_nonneg γ₂))
  have hfac : ((γ₂ : ℝ) * ‖G₂‖ - (γ₁ : ℝ) * ‖G₁‖) * (‖G₂‖ - ‖G₁‖) =
      -((γ₁ : ℝ) + (γ₂ : ℝ)) * (‖G₁‖ * ‖G₂‖) +
        (γ₂ : ℝ) * ‖G₂‖ ^ 2 + (γ₁ : ℝ) * ‖G₁‖ ^ 2 := by ring
  linarith

/-- **Step-size monotonicity of the proximal gradient mapping (Karimi–Nutini–Schmidt Lemma 1)**:
for proper lower semicontinuous `R` with convex real epigraph and `0 < γ₁ ≤ γ₂`,
`‖gradMapping g R γ₂ x‖ ≤ ‖gradMapping g R γ₁ x‖`. -/
theorem norm_gradMapping_le_of_le (g : H → H) {R : H → EReal} {γ₁ γ₂ : ℝ≥0}
    (hR : IsProper R) (hlsc : LowerSemicontinuous R)
    (hconv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) (x : H) :
    ‖gradMapping g R γ₂ x‖ ≤ ‖gradMapping g R γ₁ x‖ := by
  have hγ₂ : 0 < γ₂ := hγ₁.trans_le hγ
  have hprod := gradMapping_step_product_nonpos g hR hlsc hconv hγ₁ hγ₂ x
  by_contra! hlt
  have hle_mul : (γ₁ : ℝ) * ‖gradMapping g R γ₁ x‖ ≤ (γ₂ : ℝ) * ‖gradMapping g R γ₁ x‖ :=
    mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hγ) (norm_nonneg _)
  have hlt_mul : (γ₂ : ℝ) * ‖gradMapping g R γ₁ x‖ < (γ₂ : ℝ) * ‖gradMapping g R γ₂ x‖ :=
    mul_lt_mul_of_pos_left hlt (NNReal.coe_pos.mpr hγ₂)
  exact absurd (mul_pos (sub_pos.mpr (hle_mul.trans_lt hlt_mul)) (sub_pos.mpr hlt))
    (not_lt_of_ge hprod)

/-- The norm `γ ↦ ‖gradMapping g R γ x‖` is antitone on `Set.Ioi (0 : ℝ≥0)`. -/
theorem antitoneOn_norm_gradMapping (g : H → H) {R : H → EReal} (hR : IsProper R)
    (hlsc : LowerSemicontinuous R) (hconv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (x : H) :
    AntitoneOn (fun γ : ℝ≥0 ↦ ‖gradMapping g R γ x‖) (Ioi 0) :=
  fun _ hγ₁ _ _ hγ ↦ norm_gradMapping_le_of_le g hR hlsc hconv hγ₁ hγ x

/-- Step-size monotonicity in terms of normalized proximal-gradient displacements:
for `0 < γ₁ ≤ γ₂`, `‖proxGradStep g R γ₂ x - x‖ / γ₂ ≤ ‖proxGradStep g R γ₁ x - x‖ / γ₁`. -/
theorem norm_proxGradStep_sub_div_le_of_le (g : H → H) {R : H → EReal} {γ₁ γ₂ : ℝ≥0}
    (hR : IsProper R) (hlsc : LowerSemicontinuous R)
    (hconv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) (x : H) :
    ‖proxGradStep g R γ₂ x - x‖ / (γ₂ : ℝ) ≤ ‖proxGradStep g R γ₁ x - x‖ / (γ₁ : ℝ) := by
  have hγ₂ : 0 < γ₂ := hγ₁.trans_le hγ
  rw [norm_proxGradStep_sub_eq g R hγ₂ x, norm_proxGradStep_sub_eq g R hγ₁ x,
    mul_div_cancel_left₀ _ (NNReal.coe_pos.mpr hγ₂).ne',
    mul_div_cancel_left₀ _ (NNReal.coe_pos.mpr hγ₁).ne']
  exact norm_gradMapping_le_of_le g hR hlsc hconv hγ₁ hγ x

/-- Monotonicity of proximal-gradient displacement norms: for `0 < γ₁ ≤ γ₂`,
`‖proxGradStep g R γ₁ x - x‖ ≤ ‖proxGradStep g R γ₂ x - x‖`. -/
theorem norm_proxGradStep_sub_le_of_le (g : H → H) {R : H → EReal} {γ₁ γ₂ : ℝ≥0}
    (hR : IsProper R) (hlsc : LowerSemicontinuous R)
    (hconv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hγ₁ : 0 < γ₁) (hγ : γ₁ ≤ γ₂) (x : H) :
    ‖proxGradStep g R γ₁ x - x‖ ≤ ‖proxGradStep g R γ₂ x - x‖ := by
  have hγ₂ : 0 < γ₂ := hγ₁.trans_le hγ
  rw [norm_proxGradStep_sub_eq g R hγ₁ x, norm_proxGradStep_sub_eq g R hγ₂ x]
  have hprod := gradMapping_step_product_nonpos g hR hlsc hconv hγ₁ hγ₂ x
  by_contra! hlt
  have hlt_norm : ‖gradMapping g R γ₂ x‖ < ‖gradMapping g R γ₁ x‖ := by
    by_contra! hle
    have hle₁ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hγ)
      (norm_nonneg (gradMapping g R γ₁ x))
    have hle₂ := mul_le_mul_of_nonneg_left hle (NNReal.coe_nonneg γ₂)
    exact absurd (hle₁.trans hle₂) (not_le_of_gt hlt)
  exact absurd (mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr hlt_norm))
    (not_lt_of_ge hprod)

end GradMappingMonotonicity

/-! ### Proximal Polyak–Łojasiewicz objective, gap, and condition -/

section Objective

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic proximal model objective used to define the proximal Polyak–Łojasiewicz gap:
`⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 + (R y).toReal - (R x).toReal`. -/
def proximalPLObjective (g : H → H) (R : H → EReal) (L : ℝ) (x y : H) : ℝ :=
  ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 + (R y).toReal - (R x).toReal

/-- Defining formula for `Optimization.proximalPLObjective`. -/
theorem proximalPLObjective_def (g : H → H) (R : H → EReal) (L : ℝ) (x y : H) :
    proximalPLObjective g R L x y =
      ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 + (R y).toReal - (R x).toReal := by rfl

/-- At `y = x`, `proximalPLObjective g R L x x` vanishes identically. -/
@[simp, grind =]
theorem proximalPLObjective_self (g : H → H) (R : H → EReal) (L : ℝ) (x : H) :
    proximalPLObjective g R L x x = 0 := by simp [proximalPLObjective_def]

/-- For zero regularizer `R = 0`, `proximalPLObjective g 0 L x y` reduces to
`⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2`. -/
@[simp, grind =]
theorem proximalPLObjective_zero_regularizer (g : H → H) (L : ℝ) (x y : H) :
    proximalPLObjective g 0 L x y = ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  simp [proximalPLObjective_def]

end Objective

section Gap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Proximal Polyak–Łojasiewicz gap at `(g, R, L, x)`, evaluated at the `L⁻¹`-proximal-gradient
step `proxGradStep g R (Real.toNNReal L⁻¹) x` when `0 < L` (and `0` otherwise). -/
def proximalPLGap (g : H → H) (R : H → EReal) (L : ℝ) (x : H) : ℝ :=
  if 0 < L then proximalPLObjective g R L x (proxGradStep g R (Real.toNNReal L⁻¹) x) else 0

/-- Defining formula for `Optimization.proximalPLGap`. -/
theorem proximalPLGap_def (g : H → H) (R : H → EReal) (L : ℝ) (x : H) :
    proximalPLGap g R L x =
      if 0 < L then proximalPLObjective g R L x (proxGradStep g R (Real.toNNReal L⁻¹) x)
      else 0 := by rfl

/-- Evaluation formula for `Optimization.proximalPLGap` when `0 < L`. -/
theorem proximalPLGap_of_pos (g : H → H) (R : H → EReal) {L : ℝ} (hL : 0 < L) (x : H) :
    proximalPLGap g R L x =
      proximalPLObjective g R L x (proxGradStep g R (Real.toNNReal L⁻¹) x) := by
  rw [proximalPLGap_def, ite_eq_left_iff.mpr fun hnot ↦ absurd hL hnot]

/-- When `L ≤ 0`, `Optimization.proximalPLGap` vanishes by definition. -/
theorem proximalPLGap_of_nonpos (g : H → H) (R : H → EReal) {L : ℝ} (hL : L ≤ 0) (x : H) :
    proximalPLGap g R L x = 0 := by
  rw [proximalPLGap_def, ite_eq_right_iff.mpr fun hpos ↦ absurd hpos (not_lt_of_ge hL)]

/-- For zero regularizer `R = 0` and `0 < L`, `proximalPLGap g 0 L x = -‖g x‖ ^ 2 / (2 * L)`. -/
theorem proximalPLGap_zero_regularizer (g : H → H) {L : ℝ} (hL : 0 < L) (x : H) :
    proximalPLGap g 0 L x = -‖g x‖ ^ 2 / (2 * L) := by
  rw [proximalPLGap_of_pos g 0 hL x, proximalPLObjective_zero_regularizer,
    proxGradStep_zero_regularizer, Real.coe_toNNReal _ (inv_pos.mpr hL).le,
    sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le, mul_pow]
  have hL_ne : L ≠ 0 := hL.ne'
  field_simp; ring

private lemma proximalPLObjective_eq_sub (g : H → H) {L : ℝ} (hL : 0 < L) (x w : H) :
    ‖(x - L⁻¹ • g x) - w‖ ^ 2 / (2 * L⁻¹) =
      ⟪g x, w - x⟫ + L / 2 * ‖w - x‖ ^ 2 + L / 2 * ‖L⁻¹ • g x‖ ^ 2 := by
  have hL_ne : L ≠ 0 := hL.ne'
  have hvec : (x - L⁻¹ • g x) - w = -((w - x) + L⁻¹ • g x) := by abel
  rw [hvec, norm_neg, norm_add_sq_real, real_inner_smul_right, real_inner_comm (w - x) (g x)]
  field_simp; ring

end Gap

section GapOptimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Strong quadratic minimality inequality for `proximalPLObjective` on `dom R`. -/
theorem proximalPLGap_add_le_proximalPLObjective (g : H → H) {R : H → EReal} {L : ℝ}
    (hR : IsProper R) (hlsc : LowerSemicontinuous R)
    (hconv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hL : 0 < L) (x : H)
    {y : H} (hy : R y ≠ ⊤) :
    proximalPLGap g R L x + L / 2 * ‖y - proxGradStep g R (Real.toNNReal L⁻¹) x‖ ^ 2 ≤
      proximalPLObjective g R L x y := by
  let τ : ℝ≥0 := Real.toNNReal L⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hL)
  have hτ_coe : (τ : ℝ) = L⁻¹ := Real.coe_toNNReal _ (inv_pos.mpr hL).le
  set z := x - L⁻¹ • g x
  set yStar := proxGradStep g R τ x
  have hyStar : yStar = proximalMap R τ z := by dsimp only [yStar]; rw [proxGradStep_def, hτ_coe]
  have hme := moreauEnvelope_add_div_le_toReal_add_div hR hconv hlsc hτ z hy
  rw [moreauEnvelope_eq_toReal_add_div hR hconv hlsc hτ z, ← hyStar, hτ_coe,
    proximalPLObjective_eq_sub g hL x yStar, proximalPLObjective_eq_sub g hL x y] at hme
  have hL_ne : L ≠ 0 := hL.ne'
  have hquad : ‖y - yStar‖ ^ 2 / (2 * L⁻¹) = L / 2 * ‖y - yStar‖ ^ 2 := by field_simp
  rw [hquad] at hme
  rw [proximalPLGap_of_pos g R hL x, proximalPLObjective_def, proximalPLObjective_def]
  linarith

/-- **Global optimality of the proximal-gradient step for the proximal-PL subproblem:**
`proximalPLGap g R L x` is the global minimum (`IsLeast`) of `y ↦ proximalPLObjective g R L x y`
over `dom R = {y | R y ≠ ⊤}`. -/
theorem isLeast_proximalPLObjective (g : H → H) {R : H → EReal} {L : ℝ}
    (hR : IsProper R) (hlsc : LowerSemicontinuous R)
    (hconv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hL : 0 < L) (x : H) :
    IsLeast ((fun y ↦ proximalPLObjective g R L x y) '' {y | R y ≠ ⊤})
      (proximalPLGap g R L x) := by
  let τ : ℝ≥0 := Real.toNNReal L⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hL)
  refine ⟨⟨proxGradStep g R τ x, apply_proxGradStep_ne_top g hR hlsc hconv hτ x,
    (proximalPLGap_of_pos g R hL x).symm⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hle := proximalPLGap_add_le_proximalPLObjective g hR hlsc hconv hL x hy
  have hquad : 0 ≤ L / 2 * ‖y - proxGradStep g R τ x‖ ^ 2 := by positivity
  linarith

/-- For proper lower semicontinuous `R` with convex real epigraph and `R x ≠ ⊤`,
`proximalPLGap g R L x ≤ 0`. -/
theorem proximalPLGap_nonpos (g : H → H) {R : H → EReal} (hR : IsProper R)
    (hlsc : LowerSemicontinuous R) (hconv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2})
    (L : ℝ) {x : H} (hx : R x ≠ ⊤) :
    proximalPLGap g R L x ≤ 0 := by
  rcases le_or_gt L 0 with hL | hL
  · rw [proximalPLGap_of_nonpos g R hL x]
  · exact (isLeast_proximalPLObjective g hR hlsc hconv hL x).2
      ⟨x, hx, proximalPLObjective_self g R L x⟩

/-- Squared norm of the `L⁻¹`-gradient mapping is bounded above by `-2 * L * proximalPLGap`. -/
theorem norm_gradMapping_sq_le_neg_two_mul_proximalPLGap (g : H → H) {R : H → EReal}
    {L : ℝ} (hR : IsProper R) (hlsc : LowerSemicontinuous R)
    (hconv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hL : 0 < L) {x : H} (hx : R x ≠ ⊤) :
    ‖gradMapping g R (Real.toNNReal L⁻¹) x‖ ^ 2 ≤ -2 * L * proximalPLGap g R L x := by
  let τ : ℝ≥0 := Real.toNNReal L⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hL)
  have hle := proximalPLGap_add_le_proximalPLObjective g hR hlsc hconv hL x hx
  rw [proximalPLObjective_self] at hle
  have hdisp : ‖x - proxGradStep g R τ x‖ = L⁻¹ * ‖gradMapping g R τ x‖ := by
    rw [norm_sub_rev, norm_proxGradStep_sub_eq g R hτ x, Real.coe_toNNReal _ (inv_pos.mpr hL).le]
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * L)
  rw [mul_zero, mul_add, hdisp, mul_pow] at hmul
  have hL_ne : L ≠ 0 := hL.ne'
  have hsimp : 2 * L * (L / 2 * ((L⁻¹) ^ 2 * ‖gradMapping g R τ x‖ ^ 2)) =
      ‖gradMapping g R τ x‖ ^ 2 := by field_simp
  rw [hsimp] at hmul; linarith

/-- At `x` (`R x ≠ ⊤`), `proximalPLGap g R L x = 0` iff
`gradMapping g R (Real.toNNReal L⁻¹) x = 0`. -/
theorem proximalPLGap_eq_zero_iff_gradMapping_eq_zero (g : H → H) {R : H → EReal}
    {L : ℝ} (hR : IsProper R) (hlsc : LowerSemicontinuous R)
    (hconv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hL : 0 < L) {x : H} (hx : R x ≠ ⊤) :
    proximalPLGap g R L x = 0 ↔ gradMapping g R (Real.toNNReal L⁻¹) x = 0 := by
  let τ : ℝ≥0 := Real.toNNReal L⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hL)
  refine ⟨fun hgap ↦ ?_, fun hg ↦ ?_⟩
  · have hsq := norm_gradMapping_sq_le_neg_two_mul_proximalPLGap g hR hlsc hconv hL hx
    rw [hgap, mul_zero] at hsq
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (gradMapping g R τ x)])
  · have hfix := (proxGradStep_eq_self_iff_gradMapping_eq_zero g R hτ x).mpr hg
    rw [proximalPLGap_of_pos g R hL x, hfix, proximalPLObjective_self]

/-- At `x` (`R x ≠ ⊤`), `proximalPLGap g R L x = 0` iff `x` is a fixed point of
`proxGradStep g R (Real.toNNReal L⁻¹)`. -/
theorem proximalPLGap_eq_zero_iff_proxGradStep_eq_self (g : H → H) {R : H → EReal}
    {L : ℝ} (hR : IsProper R) (hlsc : LowerSemicontinuous R)
    (hconv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hL : 0 < L) {x : H} (hx : R x ≠ ⊤) :
    proximalPLGap g R L x = 0 ↔ proxGradStep g R (Real.toNNReal L⁻¹) x = x :=
  (proximalPLGap_eq_zero_iff_gradMapping_eq_zero g hR hlsc hconv hL hx).trans
    (proxGradStep_eq_self_iff_gradMapping_eq_zero g R
      (Real.toNNReal_pos.mpr (inv_pos.mpr hL)) x).symm

/-- Subdifferential upper bound on `-2 * L * proximalPLGap g R L x`: for any `ξ ∈ ∂R(x)`,
`-2 * L * proximalPLGap g R L x ≤ ‖g x + ξ‖ ^ 2`. -/
theorem two_mul_neg_mul_proximalPLGap_le_norm_add_sq (g : H → H) {R : H → EReal} {L : ℝ}
    (hR : IsProper R) (hlsc : LowerSemicontinuous R)
    (hconv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hL : 0 < L)
    {x ξ : H} (hξ : ξ ∈ subdifferential (innerₗ H) R x) :
    -2 * L * proximalPLGap g R L x ≤ ‖g x + ξ‖ ^ 2 := by
  let τ : ℝ≥0 := Real.toNNReal L⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hL)
  set y := proxGradStep g R τ x
  have hsub := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hξ
    (apply_proxGradStep_ne_top g hR hlsc hconv hτ x)
  rw [innerₗ_apply_apply, real_inner_comm] at hsub
  have hgap_ge : ⟪g x + ξ, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 ≤ proximalPLGap g R L x := by
    rw [proximalPLGap_of_pos g R hL x, proximalPLObjective_def, inner_add_left]; linarith
  have hsq : 0 ≤ ‖(g x + ξ) + L • (y - x)‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hL.le, mul_pow]
    at hsq
  have hmul := mul_le_mul_of_nonneg_left hgap_ge (by positivity : 0 ≤ 2 * L)
  linarith

end GapOptimality

section PLDefAndAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Proximal Polyak–Łojasiewicz (PL) condition** (Karimi–Nutini–Schmidt 2016):
`0 < μ`, `0 < L`, and at every point `x` in `dom R` (`R x ≠ ⊤`), `PStar ≤ compositeObj f R x`
and `μ * (compositeObj f R x - PStar) ≤ -L * proximalPLGap g R L x`. -/
def IsProximalPL (μ PStar L : ℝ) (f : H → ℝ) (g : H → H) (R : H → EReal) : Prop :=
  0 < μ ∧ 0 < L ∧ ∀ x, R x ≠ ⊤ →
    PStar ≤ compositeObj f R x ∧
      μ * (compositeObj f R x - PStar) ≤ -L * proximalPLGap g R L x

/-- Defining formula for `Optimization.IsProximalPL`. -/
theorem isProximalPL_def (μ PStar L : ℝ) (f : H → ℝ) (g : H → H) (R : H → EReal) :
    IsProximalPL μ PStar L f g R =
      (0 < μ ∧ 0 < L ∧ ∀ x, R x ≠ ⊤ →
        PStar ≤ compositeObj f R x ∧
          μ * (compositeObj f R x - PStar) ≤ -L * proximalPLGap g R L x) := by rfl

/-- Unfolding equivalence for `Optimization.IsProximalPL`. -/
@[simp, grind =]
theorem isProximalPL_iff {μ PStar L : ℝ} {f : H → ℝ} {g : H → H} {R : H → EReal} :
    IsProximalPL μ PStar L f g R ↔
      0 < μ ∧ 0 < L ∧ ∀ x, R x ≠ ⊤ →
        PStar ≤ compositeObj f R x ∧
          μ * (compositeObj f R x - PStar) ≤ -L * proximalPLGap g R L x := by exact Iff.rfl

namespace IsProximalPL
/-- The proximal-PL parameter `μ` is strictly positive. -/
theorem pos {μ PStar L : ℝ} {f : H → ℝ} {g : H → H} {R : H → EReal}
    (h : IsProximalPL μ PStar L f g R) : 0 < μ := (isProximalPL_iff.mp h).1

/-- The smoothness parameter `L` in `IsProximalPL` is strictly positive. -/
theorem smooth_pos {μ PStar L : ℝ} {f : H → ℝ} {g : H → H} {R : H → EReal}
    (h : IsProximalPL μ PStar L f g R) : 0 < L := (isProximalPL_iff.mp h).2.1

/-- On `dom R` (`R x ≠ ⊤`), `compositeObj f R x` is bounded below by `PStar`. -/
theorem le_apply {μ PStar L : ℝ} {f : H → ℝ} {g : H → H} {R : H → EReal}
    (h : IsProximalPL μ PStar L f g R) {x : H} (hx : R x ≠ ⊤) :
    PStar ≤ compositeObj f R x := ((isProximalPL_iff.mp h).2.2 x hx).1

/-- On `dom R` (`R x ≠ ⊤`), the suboptimality `compositeObj f R x - PStar` is nonnegative. -/
theorem sub_nonneg {μ PStar L : ℝ} {f : H → ℝ} {g : H → H} {R : H → EReal}
    (h : IsProximalPL μ PStar L f g R) {x : H} (hx : R x ≠ ⊤) :
    0 ≤ compositeObj f R x - PStar := _root_.sub_nonneg.mpr (h.le_apply hx)

/-- Pointwise proximal-PL dominance inequality at `x` with `R x ≠ ⊤`. -/
theorem le_neg_mul_proximalPLGap {μ PStar L : ℝ} {f : H → ℝ} {g : H → H} {R : H → EReal}
    (h : IsProximalPL μ PStar L f g R) {x : H} (hx : R x ≠ ⊤) :
    μ * (compositeObj f R x - PStar) ≤ -L * proximalPLGap g R L x :=
  ((isProximalPL_iff.mp h).2.2 x hx).2

/-- Monotonicity of `IsProximalPL` in the PL parameter `0 < μ' ≤ μ`. -/
theorem mono {μ μ' PStar L : ℝ} {f : H → ℝ} {g : H → H} {R : H → EReal}
    (h : IsProximalPL μ PStar L f g R) (hμ' : 0 < μ') (hle : μ' ≤ μ) :
    IsProximalPL μ' PStar L f g R :=
  isProximalPL_iff.mpr ⟨hμ', h.smooth_pos, fun _ hx ↦ ⟨h.le_apply hx,
    (mul_le_mul_of_nonneg_right hle (h.sub_nonneg hx)).trans (h.le_neg_mul_proximalPLGap hx)⟩⟩
end IsProximalPL

/-- Equivalence between `IsProximalPL` with zero regularizer `R = 0` (`0 < L`) and the
unconstrained `TauCeti.IsPolyakLojasiewicz` condition. -/
theorem isProximalPL_zero_regularizer_iff {μ PStar L : ℝ} (hL : 0 < L) {f : H → ℝ} {g : H → H} :
    IsProximalPL μ PStar L f g 0 ↔ IsPolyakLojasiewicz μ PStar f g := by
  rw [isProximalPL_iff, isPolyakLojasiewicz_iff]
  have hL_ne : L ≠ 0 := hL.ne'
  refine ⟨fun ⟨hμ, _, hdom⟩ ↦ ⟨hμ, fun x ↦ ?_⟩, fun ⟨hμ, hpl⟩ ↦ ⟨hμ, hL, fun x _ ↦ ?_⟩⟩
  · obtain ⟨hlo, hgap⟩ := hdom x EReal.zero_ne_top
    rw [compositeObj_zero_right] at hlo hgap
    rw [proximalPLGap_zero_regularizer g hL x] at hgap
    have hrhs : -L * (-‖g x‖ ^ 2 / (2 * L)) = ‖g x‖ ^ 2 / 2 := by field_simp
    rw [hrhs] at hgap; exact ⟨hlo, by linarith⟩
  · obtain ⟨hlo, hsq⟩ := hpl x
    rw [compositeObj_zero_right, proximalPLGap_zero_regularizer g hL x]
    have hrhs : -L * (-‖g x‖ ^ 2 / (2 * L)) = ‖g x‖ ^ 2 / 2 := by field_simp
    rw [hrhs]; exact ⟨hlo, by linarith⟩

end PLDefAndAPI

/-! ### Proximal PL consequences, subgradient bound, parameter bound, and convergence -/

section ProximalPLTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Gradient-mapping PL implies proximal PL on `dom R`. -/
theorem isProximalPL_of_forall_two_mul_sub_le_norm_gradMapping_sq [CompleteSpace H]
    {μ PStar L : ℝ} {f : H → ℝ} {g : H → H} {R : H → EReal}
    (hR : IsProper R) (hlsc : LowerSemicontinuous R)
    (hconv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hμ : 0 < μ) (hL : 0 < L)
    (hgm : ∀ x, R x ≠ ⊤ → PStar ≤ compositeObj f R x ∧
      2 * μ * (compositeObj f R x - PStar) ≤ ‖gradMapping g R (Real.toNNReal L⁻¹) x‖ ^ 2) :
    IsProximalPL μ PStar L f g R := by
  refine isProximalPL_iff.mpr ⟨hμ, hL, fun x hx ↦ ⟨(hgm x hx).1, ?_⟩⟩
  have hsq := norm_gradMapping_sq_le_neg_two_mul_proximalPLGap g hR hlsc hconv hL hx
  linarith [(hgm x hx).2]

namespace IsProximalPL

/-- Under `IsProximalPL`, any proximal-gradient fixed point in `dom R` is globally optimal. -/
theorem compositeObj_eq_of_proxGradStep_eq_self [CompleteSpace H] {μ PStar L : ℝ}
    {f : H → ℝ} {g : H → H} {R : H → EReal} (hpl : IsProximalPL μ PStar L f g R)
    (hR : IsProper R) (hlsc : LowerSemicontinuous R)
    (hconv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) {x : H} (hx : R x ≠ ⊤)
    (hfix : proxGradStep g R (Real.toNNReal L⁻¹) x = x) :
    compositeObj f R x = PStar := by
  have hgap := (proximalPLGap_eq_zero_iff_proxGradStep_eq_self g hR hlsc hconv
    hpl.smooth_pos hx).mpr hfix
  have hle := hpl.le_neg_mul_proximalPLGap hx
  rw [hgap, mul_zero] at hle
  have hsub := nonpos_of_mul_nonpos_right hle hpl.pos
  linarith [hpl.le_apply hx]

/-- Under `IsProximalPL`, any point in `dom R` with zero gradient mapping is globally optimal. -/
theorem compositeObj_eq_of_gradMapping_eq_zero [CompleteSpace H] {μ PStar L : ℝ}
    {f : H → ℝ} {g : H → H} {R : H → EReal} (hpl : IsProximalPL μ PStar L f g R)
    (hR : IsProper R) (hlsc : LowerSemicontinuous R)
    (hconv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) {x : H} (hx : R x ≠ ⊤)
    (hgm : gradMapping g R (Real.toNNReal L⁻¹) x = 0) :
    compositeObj f R x = PStar :=
  hpl.compositeObj_eq_of_proxGradStep_eq_self hR hlsc hconv hx
    ((proxGradStep_eq_self_iff_gradMapping_eq_zero g R
      (Real.toNNReal_pos.mpr (inv_pos.mpr hpl.smooth_pos)) x).mpr hgm)

/-- **Karimi–Nutini–Schmidt Appendix G subgradient bound**: under `IsProximalPL μ PStar L f g R`
and standard Hilbert proximal assumptions on `R`, for any `x` with `R x ≠ ⊤` and any
`ξ ∈ subdifferential (innerₗ H) R x`, `2 * μ * (compositeObj f R x - PStar) ≤ ‖g x + ξ‖ ^ 2`. -/
theorem two_mul_sub_le_norm_add_sq [CompleteSpace H] {μ PStar L : ℝ}
    {f : H → ℝ} {g : H → H} {R : H → EReal} (hpl : IsProximalPL μ PStar L f g R)
    (hR : IsProper R) (hlsc : LowerSemicontinuous R)
    (hconv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2})
    {x ξ : H} (hx : R x ≠ ⊤) (hξ : ξ ∈ subdifferential (innerₗ H) R x) :
    2 * μ * (compositeObj f R x - PStar) ≤ ‖g x + ξ‖ ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left (hpl.le_neg_mul_proximalPLGap hx) two_pos.le
  have h2 := two_mul_neg_mul_proximalPLGap_le_norm_add_sq g hR hlsc hconv hpl.smooth_pos hξ
  linarith

end IsProximalPL

/-- **One-step proximal-gradient descent bound in terms of `proximalPLGap`**: for `L`-smooth `f`
(`0 < L`), `compositeObj f R (proxGradStep g R (Real.toNNReal L⁻¹) x) ≤
  compositeObj f R x + proximalPLGap g R L x`. -/
theorem compositeObj_proxGradStep_le_add_proximalPLGap {f : H → ℝ} {g : H → H} {R : H → EReal}
    {L : ℝ} (hL : 0 < L) (hsmooth : ∀ x y : H, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    (x : H) :
    compositeObj f R (proxGradStep g R (Real.toNNReal L⁻¹) x) ≤
      compositeObj f R x + proximalPLGap g R L x := by
  set y := proxGradStep g R (Real.toNNReal L⁻¹) x
  rw [proximalPLGap_of_pos g R hL x, proximalPLObjective_def]
  simp only [compositeObj_def]; linarith [hsmooth x y]

namespace IsProximalPL

/-- **Parameter bound (minimal step-feasibility form)**: if `f` is `L`-smooth,
`IsProximalPL μ PStar L f g R`, `R x ≠ ⊤`, `R (proxGradStep g R (Real.toNNReal L⁻¹) x) ≠ ⊤`,
and `PStar < compositeObj f R x`, then `μ ≤ L`. -/
theorem le_smooth_param_of_proxGradStep_ne_top {μ PStar L : ℝ} {f : H → ℝ} {g : H → H}
    {R : H → EReal} (hpl : IsProximalPL μ PStar L f g R)
    (hsmooth : ∀ x y : H, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    {x : H} (hx : R x ≠ ⊤)
    (hy : R (proxGradStep g R (Real.toNNReal L⁻¹) x) ≠ ⊤)
    (hstrict : PStar < compositeObj f R x) : μ ≤ L := by
  have hL := hpl.smooth_pos
  have hdesc := compositeObj_proxGradStep_le_add_proximalPLGap (R := R) hL hsmooth x
  have hgap_le : -L * proximalPLGap g R L x ≤
      L * (compositeObj f R x - compositeObj f R (proxGradStep g R (Real.toNNReal L⁻¹) x)) := by
    have hmul := mul_le_mul_of_nonneg_left hdesc hL.le; linarith
  have hy_ge := hpl.le_apply hy
  have hpl_bound := hpl.le_neg_mul_proximalPLGap hx
  have hsub_pos : 0 < compositeObj f R x - PStar := sub_pos.mpr hstrict
  exact le_of_mul_le_mul_right (by nlinarith : μ * (compositeObj f R x - PStar) ≤
    L * (compositeObj f R x - PStar)) hsub_pos

/-- **Parameter bound (`μ ≤ L`)**: if `f` is `L`-smooth, `R` is proper, lower semicontinuous,
with convex real epigraph, `IsProximalPL μ PStar L f g R`, `R x ≠ ⊤`, and
`PStar < compositeObj f R x`, then `μ ≤ L`. -/
theorem le_smooth_param [CompleteSpace H] {μ PStar L : ℝ} {f : H → ℝ} {g : H → H}
    {R : H → EReal} (hpl : IsProximalPL μ PStar L f g R) (hR : IsProper R)
    (hlsc : LowerSemicontinuous R) (hconv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2})
    (hsmooth : ∀ x y : H, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    {x : H} (hx : R x ≠ ⊤) (hstrict : PStar < compositeObj f R x) : μ ≤ L :=
  hpl.le_smooth_param_of_proxGradStep_ne_top hsmooth hx
    (apply_proxGradStep_ne_top g hR hlsc hconv
      (Real.toNNReal_pos.mpr (inv_pos.mpr hpl.smooth_pos)) x) hstrict

/-- **One-step linear objective contraction under `IsProximalPL`**:
`compositeObj f R (proxGradStep g R (Real.toNNReal L⁻¹) x) - PStar ≤
  (1 - μ / L) * (compositeObj f R x - PStar)`. -/
theorem compositeObj_proxGradStep_sub_le {μ PStar L : ℝ} {f : H → ℝ} {g : H → H} {R : H → EReal}
    (hpl : IsProximalPL μ PStar L f g R)
    (hsmooth : ∀ x y : H, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    {x : H} (hx : R x ≠ ⊤) :
    compositeObj f R (proxGradStep g R (Real.toNNReal L⁻¹) x) - PStar ≤
      (1 - μ / L) * (compositeObj f R x - PStar) := by
  have hL := hpl.smooth_pos
  have hdesc := compositeObj_proxGradStep_le_add_proximalPLGap (R := R) hL hsmooth x
  have hmul := mul_le_mul_of_nonneg_left (hpl.le_neg_mul_proximalPLGap hx) (inv_pos.mpr hL).le
  have hL_ne : L ≠ 0 := hL.ne'
  have heq₁ : L⁻¹ * (μ * (compositeObj f R x - PStar)) =
      (μ / L) * (compositeObj f R x - PStar) := by field_simp
  have heq₂ : L⁻¹ * (-L * proximalPLGap g R L x) = -proximalPLGap g R L x := by field_simp
  rw [heq₁, heq₂] at hmul; linarith

/-- **Global linear convergence of proximal gradient under `IsProximalPL`** (Karimi–Nutini–Schmidt
Theorem 5): for `L`-smooth `f`, Hilbert proximal `R`, and any `x₀` with `R x₀ ≠ ⊤`,
`0 ≤ compositeObj f R x_k - PStar ≤ (1 - μ / L) ^ k * (compositeObj f R x₀ - PStar)`. -/
theorem compositeObj_proxGradIter_sub_le [CompleteSpace H] {μ PStar L : ℝ}
    {f : H → ℝ} {g : H → H} {R : H → EReal} (hpl : IsProximalPL μ PStar L f g R)
    (hR : IsProper R) (hlsc : LowerSemicontinuous R)
    (hconv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2})
    (hsmooth : ∀ x y : H, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    {x₀ : H} (hx₀ : R x₀ ≠ ⊤) (k : ℕ) :
    0 ≤ compositeObj f R (proxGradIter g R (Real.toNNReal L⁻¹) x₀ k) - PStar ∧
      compositeObj f R (proxGradIter g R (Real.toNNReal L⁻¹) x₀ k) - PStar ≤
        (1 - μ / L) ^ k * (compositeObj f R x₀ - PStar) := by
  let τ : ℝ≥0 := Real.toNNReal L⁻¹
  have hτ : 0 < τ := Real.toNNReal_pos.mpr (inv_pos.mpr hpl.smooth_pos)
  have hdom : ∀ n : ℕ, R (proxGradIter g R τ x₀ n) ≠ ⊤ := fun n ↦ by
    cases n with
    | zero => simpa [proxGradIter_zero] using hx₀
    | succ m => exact apply_proxGradIter_ne_top g hR hlsc hconv hτ x₀ (Nat.succ_pos m)
  refine ⟨hpl.sub_nonneg (hdom k), ?_⟩
  rcases (hpl.sub_nonneg hx₀).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    induction k with
    | zero => simp [← h0]
    | succ n ih =>
      rw [proxGradIter_succ]
      have hstep := hpl.compositeObj_proxGradStep_sub_le hsmooth (hdom n)
      have hn_eq : compositeObj f R (proxGradIter g R τ x₀ n) - PStar = 0 :=
        le_antisymm ih (hpl.sub_nonneg (hdom n))
      rw [hn_eq, mul_zero] at hstep; exact hstep
  · have hμL : μ ≤ L := hpl.le_smooth_param hR hlsc hconv hsmooth hx₀ (sub_pos.mp hpos)
    have hfac_nonneg : 0 ≤ 1 - μ / L :=
      _root_.sub_nonneg.mpr ((div_le_one hpl.smooth_pos).mpr hμL)
    induction k with
    | zero => simp
    | succ n ih =>
      rw [proxGradIter_succ, pow_succ', mul_assoc]
      exact (hpl.compositeObj_proxGradStep_sub_le hsmooth (hdom n)).trans
        (mul_le_mul_of_nonneg_left ih hfac_nonneg)

end IsProximalPL

end ProximalPLTheorems

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Positive `IsProximalPL` witness on any real inner product space: `f x = ‖x‖ ^ 2 / 2`,
`g = id`, `R = 0`, `L = 1`, `μ = 1`, `PStar = 0`. -/
theorem isProximalPL_half_norm_sq : IsProximalPL 1 0 1 (fun x : H ↦ ‖x‖ ^ 2 / 2) id 0 := by
  refine isProximalPL_iff.mpr ⟨one_pos, one_pos, fun x _ ↦ ?_⟩
  rw [compositeObj_zero_right, proximalPLGap_zero_regularizer id one_pos x, sub_zero]
  refine ⟨by positivity, ?_⟩; simp only [id_eq]; linarith

/-- Positive composite `IsProximalPL` witness with regularizer `R y = ‖y‖ ^ 2 / 2`. -/
theorem isProximalPL_half_norm_sq_composite :
    IsProximalPL 1 0 1 (fun x : H ↦ ‖x‖ ^ 2 / 2) id
      (fun y : H ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) := by
  let R : H → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
  refine isProximalPL_iff.mpr ⟨one_pos, one_pos, fun x _ ↦ ?_⟩
  have hcomp : compositeObj (fun x : H ↦ ‖x‖ ^ 2 / 2) R x = ‖x‖ ^ 2 := by
    rw [compositeObj_coe]; ring
  have hstep : proxGradStep id R (Real.toNNReal (1 : ℝ)⁻¹) x = 0 := by
    rw [proxGradStep_def, inv_one, Real.toNNReal_one, NNReal.coe_one, one_smul, id_eq, sub_self,
      proximalMap_half_norm_sq, smul_zero]
  have hgap : proximalPLGap id R 1 x = -(‖x‖ ^ 2) := by
    rw [proximalPLGap_of_pos id R one_pos x, hstep, proximalPLObjective_def]
    simp only [id_eq, zero_sub, norm_neg, norm_zero, zero_pow two_ne_zero, zero_div, add_zero,
      inner_neg_right, real_inner_self_eq_norm_sq, R, EReal.toReal_coe]
    ring
  rw [hcomp, hgap, sub_zero]; exact ⟨by positivity, by linarith⟩

/-- Negative `IsProximalPL` witness on `[Nontrivial H]`: `x ↦ ‖x‖ ^ 2 / 2` with `g = 0` fails
`IsProximalPL` for all `μ, PStar, L`. -/
theorem not_isProximalPL_zero_grad [Nontrivial H] :
    ∀ μ PStar L : ℝ, ¬ IsProximalPL μ PStar L (fun x : H ↦ ‖x‖ ^ 2 / 2) 0 0 := by
  intro μ PStar L hpl
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let x : H := ((|PStar| + 2) / ‖v‖) • v
  have hx_norm : ‖x‖ = |PStar| + 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
  have hbound := hpl.le_neg_mul_proximalPLGap (x := x) EReal.zero_ne_top
  rw [compositeObj_zero_right, proximalPLGap_zero_regularizer 0 hpl.smooth_pos x] at hbound
  simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, neg_zero, zero_div, mul_zero]
    at hbound
  have hsub := nonpos_of_mul_nonpos_right hbound hpl.pos
  rw [hx_norm] at hsub; nlinarith [abs_nonneg PStar, le_abs_self PStar]

/-- Negative `IsProximalPL` witness: a nonzero linear functional `x ↦ ⟪v, x⟫` (`v ≠ 0`) is
unbounded below and hence fails `IsProximalPL` for all `μ, PStar, L`. -/
theorem not_isProximalPL_linear {v : H} (hv : v ≠ 0) :
    ∀ μ PStar L : ℝ, ¬ IsProximalPL μ PStar L (fun x : H ↦ ⟪v, x⟫) (fun _ ↦ v) 0 := by
  intro μ PStar L hpl
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  let t : ℝ := (|PStar| + 1) / ‖v‖ ^ 2
  have hge := hpl.le_apply (x := (-t) • v) EReal.zero_ne_top
  rw [compositeObj_zero_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hge
  have hprod : (-t) * ‖v‖ ^ 2 = -(|PStar| + 1) := by dsimp only [t]; field_simp [hv_sq.ne']
  rw [hprod] at hge; linarith [neg_abs_le PStar]

/-- Combined positive and negative `IsProximalPL` non-vacuity witnesses on `[Nontrivial H]`. -/
theorem exists_isProximalPL_and_not_isProximalPL [Nontrivial H] :
    (∃ (μ PStar L : ℝ) (f : H → ℝ) (g : H → H) (R : H → EReal) (x₀ : H),
      IsProximalPL μ PStar L f g R ∧ R x₀ ≠ ⊤ ∧ PStar < compositeObj f R x₀) ∧
      (∃ (f : H → ℝ) (g : H → H) (R : H → EReal),
        ∀ μ PStar L : ℝ, ¬ IsProximalPL μ PStar L f g R) := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  refine ⟨⟨1, 0, 1, fun x ↦ ‖x‖ ^ 2 / 2, id, 0, x₀, isProximalPL_half_norm_sq,
    EReal.zero_ne_top, ?_⟩, ⟨fun x ↦ ‖x‖ ^ 2 / 2, 0, 0, not_isProximalPL_zero_grad⟩⟩
  rw [compositeObj_zero_right]; exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr hx₀)) two_pos

/-- Active witness for `norm_gradMapping_le_of_le` on `[Nontrivial H]`:
for `R y = ((‖y‖ ^ 2 / 2 : ℝ) : EReal)` and `g = id`, `‖gradMapping id R γ x₀‖` strictly
decreases as `γ` increases from `1` to `2`. -/
theorem exists_nontrivial_norm_gradMapping_strict_antitone [Nontrivial H] :
    ∃ (g : H → H) (R : H → EReal) (γ₁ γ₂ : ℝ≥0) (x₀ : H),
      IsProper R ∧ LowerSemicontinuous R ∧ Convex ℝ {p : H × ℝ | R p.1 ≤ p.2} ∧
        0 < γ₁ ∧ γ₁ < γ₂ ∧ 0 < ‖gradMapping g R γ₂ x₀‖ ∧
        ‖gradMapping g R γ₂ x₀‖ < ‖gradMapping g R γ₁ x₀‖ := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let R : H → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
  have h1 : (0 : ℝ≥0) < 1 := one_pos
  have h2 : (0 : ℝ≥0) < 2 := two_pos
  have hstep1 : gradMapping id R 1 x₀ = x₀ := by
    rw [gradMapping_of_pos id R h1 x₀, proxGradStep_def]; dsimp only [R]
    rw [NNReal.coe_one, one_smul, id_eq, sub_self, proximalMap_half_norm_sq, smul_zero, sub_zero,
      inv_one, one_smul]
  have hstep2 : gradMapping id R 2 x₀ = (2 / 3 : ℝ) • x₀ := by
    rw [gradMapping_of_pos id R h2 x₀, proxGradStep_def]; dsimp only [R]
    rw [proximalMap_half_norm_sq, NNReal.coe_ofNat, id_eq]
    have hx_sub : x₀ - (2 : ℝ) • x₀ = (-1 : ℝ) • x₀ := by module
    rw [hx_sub, smul_smul, show x₀ - ((1 + (2 : ℝ))⁻¹ * (-1)) • x₀ = (4 / 3 : ℝ) • x₀ by
      module, smul_smul]
    norm_num
  refine ⟨id, R, 1, 2, x₀, isProper_half_norm_sq, lowerSemicontinuous_half_norm_sq,
    convex_epigraph_half_norm_sq, h1, one_lt_two, ?_, ?_⟩
  · rw [hstep2, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_pos (by norm_num) (norm_pos_iff.mpr hx₀)
  · rw [hstep1, hstep2, norm_smul, Real.norm_of_nonneg (by norm_num)]
    nlinarith [norm_pos_iff.mpr hx₀]

end Witnesses

end Optimization
