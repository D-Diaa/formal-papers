/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Joint Continuity of Shifted Markov Semigroups

This module establishes $L^2$ Cauchy--Schwarz expectation bounds on measure spaces and joint
space-time continuity on $[0, T'] \times E$ for shifted Markov semigroup functionals
`(r, y) ↦ ∫ ω, ψ (r + δ) (X r y (r + δ) ω) ∂(P r y)` over a normed additive commutative group
`E`.

## Main results

* `PaperLib.ProbabilityTheory.integral_le_sqrt_integral_sq_of_integrable`:
  probability-space $L^1$--$L^2$ bound `∫ x, f x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ)`.
* `PaperLib.ProbabilityTheory.abs_integral_mul_le_mul_sqrt`: weighted $L^2$ Cauchy--Schwarz
  integral bound `|∫ ω, h ω ∂μ| ≤ c * Real.sqrt a * Real.sqrt b`.
* `PaperLib.ProbabilityTheory.continuousOn_shifted_semigroup`: joint continuity on
  `Icc 0 T' ×ˢ Set.univ` of the shifted Markov semigroup expectation under uniform spatial
  Lipschitz and temporal $1/2$-Hölder regularity.

## References

* D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*,
  Grundlehren der mathematischen Wissenschaften **233**, Springer, Berlin (1997),
  DOI: 10.1007/3-540-28999-2.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. L² Cauchy–Schwarz Expectation Bounds -/

section CauchySchwarzBounds

/-- Probability-space $L^1$--$L^2$ bound: if `μ` is a probability measure and both `f` and `f ^ 2`
are `μ`-integrable, then `∫ x, f x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ)`. -/
theorem integral_le_sqrt_integral_sq_of_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) :
    (∫ x, f x ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  set c := ∫ x, f x ∂μ
  have hnn : 0 ≤ ∫ x, (f x - c) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun x ↦ (f x - c) ^ 2) = fun x ↦ (f x ^ 2 - 2 * c * f x) + c ^ 2 :=
    funext fun x ↦ by ring
  have hsub_int : Integrable (fun x ↦ f x ^ 2 - 2 * c * f x) μ :=
    hf2.sub (hf.const_mul (2 * c))
  rw [hexp, integral_add hsub_int (integrable_const _), integral_sub hf2 (hf.const_mul (2 * c)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Weighted $L^2$ Cauchy--Schwarz expectation bound on an arbitrary measure space: if
`|h| ≤ c * |f| * |g|` pointwise with `c, a, b ≥ 0`, `∫ f ^ 2 ≤ a`, and `∫ g ^ 2 ≤ b`, then
`|∫ ω, h ω ∂μ| ≤ c * Real.sqrt a * Real.sqrt b`. -/
theorem abs_integral_mul_le_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h f g : α → ℝ} {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hh : Integrable h μ) (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ)
    (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ)
    (hpt : ∀ ω, |h ω| ≤ c * |f ω| * |g ω|)
    (hfa : (∫ ω, f ω ^ 2 ∂μ) ≤ a) (hgb : (∫ ω, g ω ^ 2 ∂μ) ≤ b) :
    |∫ ω, h ω ∂μ| ≤ c * Real.sqrt a * Real.sqrt b := by
  have hε : ∀ ε : ℝ, 0 < ε →
      |∫ ω, h ω ∂μ| ≤ c * Real.sqrt (a + ε) * Real.sqrt (b + ε) := by
    intro ε hε_pos
    set A := Real.sqrt (a + ε)
    set B := Real.sqrt (b + ε)
    have hA_pos : 0 < A := Real.sqrt_pos.mpr (by linarith)
    have hB_pos : 0 < B := Real.sqrt_pos.mpr (by linarith)
    have hA_sq : A ^ 2 = a + ε := Real.sq_sqrt (by linarith)
    have hB_sq : B ^ 2 = b + ε := Real.sq_sqrt (by linarith)
    have h2AB_pos : 0 < 2 * A * B := by positivity
    have h_dom_int : Integrable (fun ω ↦ c * ((b + ε) * f ω ^ 2 + (a + ε) * g ω ^ 2)) μ :=
      ((hf2.const_mul (b + ε)).add (hg2.const_mul (a + ε))).const_mul c
    have h_pw : ∀ ω, 2 * A * B * |h ω| ≤
        c * ((b + ε) * f ω ^ 2 + (a + ε) * g ω ^ 2) := fun ω ↦ by
      have h1 : 2 * A * B * |h ω| ≤ 2 * A * B * (c * |f ω| * |g ω|) :=
        mul_le_mul_of_nonneg_left (hpt ω) h2AB_pos.le
      have h2 : 2 * (B * |f ω|) * (A * |g ω|) ≤ (B * |f ω|) ^ 2 + (A * |g ω|) ^ 2 :=
        two_mul_le_add_sq (B * |f ω|) (A * |g ω|)
      have h3 : (B * |f ω|) ^ 2 + (A * |g ω|) ^ 2 =
          (b + ε) * f ω ^ 2 + (a + ε) * g ω ^ 2 := by
        rw [mul_pow, mul_pow, hB_sq, hA_sq, sq_abs, sq_abs]
      calc 2 * A * B * |h ω|
          ≤ 2 * A * B * (c * |f ω| * |g ω|) := h1
        _ = c * (2 * (B * |f ω|) * (A * |g ω|)) := by ring
        _ ≤ c * ((b + ε) * f ω ^ 2 + (a + ε) * g ω ^ 2) :=
            mul_le_mul_of_nonneg_left (h2.trans_eq h3) hc
    have h_int_abs : 2 * A * B * |∫ ω, h ω ∂μ| ≤
        ∫ ω, c * ((b + ε) * f ω ^ 2 + (a + ε) * g ω ^ 2) ∂μ := by
      calc 2 * A * B * |∫ ω, h ω ∂μ|
          ≤ 2 * A * B * ∫ ω, |h ω| ∂μ :=
            mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using
              (norm_integral_le_integral_norm h)) h2AB_pos.le
        _ = ∫ ω, 2 * A * B * |h ω| ∂μ := (integral_const_mul _ _).symm
        _ ≤ ∫ ω, c * ((b + ε) * f ω ^ 2 + (a + ε) * g ω ^ 2) ∂μ :=
            integral_mono (hh.abs.const_mul _) h_dom_int h_pw
    have h_rhs : ∫ ω, c * ((b + ε) * f ω ^ 2 + (a + ε) * g ω ^ 2) ∂μ ≤
        2 * A * B * (c * A * B) := by
      rw [integral_const_mul, integral_add (hf2.const_mul _) (hg2.const_mul _),
        integral_const_mul, integral_const_mul]
      have h_le1 : (b + ε) * (∫ ω, f ω ^ 2 ∂μ) + (a + ε) * (∫ ω, g ω ^ 2 ∂μ) ≤
          (b + ε) * (a + ε) + (a + ε) * (b + ε) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hfa.trans (by linarith)) (by linarith))
          (mul_le_mul_of_nonneg_left (hgb.trans (by linarith)) (by linarith))
      calc c * ((b + ε) * (∫ ω, f ω ^ 2 ∂μ) + (a + ε) * (∫ ω, g ω ^ 2 ∂μ))
          ≤ c * ((b + ε) * (a + ε) + (a + ε) * (b + ε)) :=
            mul_le_mul_of_nonneg_left h_le1 hc
        _ = c * (B ^ 2 * A ^ 2 + A ^ 2 * B ^ 2) := by rw [hA_sq, hB_sq]
        _ = 2 * A * B * (c * A * B) := by ring
    exact le_of_mul_le_mul_left (h_int_abs.trans h_rhs) h2AB_pos
  have htend : Tendsto (fun n : ℕ ↦ c * Real.sqrt (a + ((n : ℝ) + 1)⁻¹) *
      Real.sqrt (b + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (c * Real.sqrt a * Real.sqrt b)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hA : Tendsto (fun n : ℕ ↦ Real.sqrt (a + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (Real.sqrt a)) :=
      (Real.continuous_sqrt.tendsto a).comp (by simpa using tendsto_const_nhds.add hinv)
    have hB : Tendsto (fun n : ℕ ↦ Real.sqrt (b + ((n : ℝ) + 1)⁻¹)) atTop (𝓝 (Real.sqrt b)) :=
      (Real.continuous_sqrt.tendsto b).comp (by simpa using tendsto_const_nhds.add hinv)
    exact (tendsto_const_nhds.mul hA).mul hB
  exact ge_of_tendsto htend (Eventually.of_forall fun n ↦ hε _ (by positivity))

end CauchySchwarzBounds

/-! ### 2. Joint Continuity of Shifted Markov Semigroup Integrals -/

section ShiftedSemigroup

/-- Joint continuity of the shifted Markov semigroup expectation
`(r, y) ↦ ∫ ω, ψ (r + δ) (X r y (r + δ) ω) ∂(P r y)` on `Icc 0 T' ×ˢ Set.univ`, assuming uniform
$L^2$ increments of `X`, uniform boundedness, spatial Lipschitzness, and temporal $1/2$-Hölder
continuity of `ψ`, and uniform spatial Lipschitz and temporal $1/2$-Hölder regularity of the
semigroup slices. -/
theorem continuousOn_shifted_semigroup {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {T T' δ B_ψ L_ψ C_ψ L_x K_t C_SDE : ℝ} {P : ℝ → E → Measure Ω}
    {X : ℝ → E → ℝ → Ω → E} (hδ : 0 < δ) (hδT : T' + δ ≤ T)
    (hBψ : 0 ≤ B_ψ) (hLψ : 0 ≤ L_ψ) (hCψ : 0 ≤ C_ψ)
    (hLx : 0 ≤ L_x) (hKt : 0 ≤ K_t) (hCSDE : 0 ≤ C_SDE)
    (hProb : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ x, IsProbabilityMeasure (P t x))
    (hX_m : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ x u, Measurable (X t x u))
    (hX_L2 : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ x {u₁ u₂ : ℝ},
      u₁ ∈ Icc t T → u₂ ∈ Icc u₁ T →
      Integrable (fun ω ↦ ‖X t x u₂ ω - X t x u₁ ω‖ ^ 2) (P t x) ∧
      (∫ ω, ‖X t x u₂ ω - X t x u₁ ω‖ ^ 2 ∂(P t x)) ≤ C_SDE * (u₂ - u₁))
    {ψ : ℝ → E → ℝ} (hψ_b : ∀ r y, |ψ r y| ≤ B_ψ)
    (hψ_lip : ∀ r y₁ y₂, |ψ r y₁ - ψ r y₂| ≤ L_ψ * ‖y₁ - y₂‖)
    (hψ_hold : ∀ r₁ r₂ y, |ψ r₁ y - ψ r₂ y| ≤ C_ψ * Real.sqrt |r₁ - r₂|)
    (hSem_lip : ∀ {r : ℝ}, r ∈ Icc 0 T' → ∀ y₁ y₂,
      |(∫ ω, ψ (r + δ) (X r y₁ (r + δ) ω) ∂(P r y₁)) -
        (∫ ω, ψ (r + δ) (X r y₂ (r + δ) ω) ∂(P r y₂))| ≤ L_x * ‖y₁ - y₂‖)
    (hSem_hold : ∀ {r₁ r₂ : ℝ}, r₁ ∈ Icc 0 T' → r₂ ∈ Icc r₁ T' → r₂ - r₁ < δ → ∀ y,
      |(∫ ω, ψ (r₂ + δ) (X r₁ y (r₂ + δ) ω) ∂(P r₁ y)) -
        (∫ ω, ψ (r₂ + δ) (X r₂ y (r₂ + δ) ω) ∂(P r₂ y))| ≤ K_t * Real.sqrt (r₂ - r₁)) :
    ContinuousOn (fun q : ℝ × E ↦ ∫ ω, ψ (q.1 + δ) (X q.1 q.2 (q.1 + δ) ω) ∂(P q.1 q.2))
      (Icc 0 T' ×ˢ Set.univ) := by
  let Φ : ℝ × E → ℝ := fun q ↦ ∫ ω, ψ (q.1 + δ) (X q.1 q.2 (q.1 + δ) ω) ∂(P q.1 q.2)
  have hψ_cont : ∀ r : ℝ, Continuous (ψ r) := fun r ↦ by
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨ε / (L_ψ + 1), div_pos hε (by linarith), fun z hz ↦ ?_⟩
    rw [Real.dist_eq]
    rw [dist_eq_norm] at hz
    calc |ψ r z - ψ r y| ≤ L_ψ * ‖z - y‖ := hψ_lip r z y
      _ ≤ L_ψ * (ε / (L_ψ + 1)) := mul_le_mul_of_nonneg_left hz.le hLψ
      _ < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
        nlinarith
  have h_int_ψ : ∀ {t : ℝ}, t ∈ Icc 0 T → ∀ (r u : ℝ) (y : E),
      Integrable (fun ω ↦ ψ r (X t y u ω)) (P t y) := by
    intro t ht r u y
    have hP : IsProbabilityMeasure (P t y) := hProb ht y
    have hm : Measurable (fun ω ↦ ψ r (X t y u ω)) :=
      (hψ_cont r).measurable.comp (hX_m ht y u)
    refine (integrable_const B_ψ).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hψ_b r (X t y u ω)
  set C_t : ℝ := max (2 * B_ψ / Real.sqrt δ) (C_ψ + L_ψ * Real.sqrt C_SDE + K_t)
  have hCt_nn : 0 ≤ C_t := by
    have h1 : 0 ≤ C_ψ + L_ψ * Real.sqrt C_SDE + K_t := by positivity
    exact h1.trans (le_max_right _ _)
  have hΦ_time_le : ∀ {r₁ r₂ : ℝ}, r₁ ∈ Icc 0 T' → r₂ ∈ Icc r₁ T' → ∀ y : E,
      |Φ (r₁, y) - Φ (r₂, y)| ≤ C_t * Real.sqrt (r₂ - r₁) := by
    intro r₁ r₂ hr₁ hr₂ y
    have hr₁_T : r₁ ∈ Icc 0 T := ⟨hr₁.1, by linarith [hr₁.2]⟩
    have hr₂_T : r₂ ∈ Icc 0 T := ⟨hr₁.1.trans hr₂.1, by linarith [hr₂.2]⟩
    have hP₁ : IsProbabilityMeasure (P r₁ y) := hProb hr₁_T y
    have hP₂ : IsProbabilityMeasure (P r₂ y) := hProb hr₂_T y
    by_cases hgap : δ ≤ r₂ - r₁
    · have hbd1 : |Φ (r₁, y)| ≤ B_ψ := by
        calc |Φ (r₁, y)|
            ≤ ∫ ω, |ψ (r₁ + δ) (X r₁ y (r₁ + δ) ω)| ∂(P r₁ y) := by
              simpa [Real.norm_eq_abs] using
                (norm_integral_le_integral_norm (fun ω ↦ ψ (r₁ + δ) (X r₁ y (r₁ + δ) ω)))
          _ ≤ ∫ _ω, B_ψ ∂(P r₁ y) :=
              integral_mono (h_int_ψ hr₁_T (r₁ + δ) (r₁ + δ) y).abs (integrable_const _)
                fun ω ↦ hψ_b _ _
          _ = B_ψ := by simp [integral_const, probReal_univ]
      have hbd2 : |Φ (r₂, y)| ≤ B_ψ := by
        calc |Φ (r₂, y)|
            ≤ ∫ ω, |ψ (r₂ + δ) (X r₂ y (r₂ + δ) ω)| ∂(P r₂ y) := by
              simpa [Real.norm_eq_abs] using
                (norm_integral_le_integral_norm (fun ω ↦ ψ (r₂ + δ) (X r₂ y (r₂ + δ) ω)))
          _ ≤ ∫ _ω, B_ψ ∂(P r₂ y) :=
              integral_mono (h_int_ψ hr₂_T (r₂ + δ) (r₂ + δ) y).abs (integrable_const _)
                fun ω ↦ hψ_b _ _
          _ = B_ψ := by simp [integral_const, probReal_univ]
      have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
      have hsqrt_le : Real.sqrt δ ≤ Real.sqrt (r₂ - r₁) := Real.sqrt_le_sqrt hgap
      have h2B_nn : 0 ≤ 2 * B_ψ / Real.sqrt δ := by positivity
      calc |Φ (r₁, y) - Φ (r₂, y)|
          ≤ |Φ (r₁, y)| + |Φ (r₂, y)| := abs_sub _ _
        _ ≤ B_ψ + B_ψ := add_le_add hbd1 hbd2
        _ = (2 * B_ψ / Real.sqrt δ) * Real.sqrt δ := by
            field_simp [hsqrt_pos.ne']
            ring
        _ ≤ (2 * B_ψ / Real.sqrt δ) * Real.sqrt (r₂ - r₁) :=
            mul_le_mul_of_nonneg_left hsqrt_le h2B_nn
        _ ≤ C_t * Real.sqrt (r₂ - r₁) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    · push Not at hgap
      set A₁ := ∫ ω, ψ (r₁ + δ) (X r₁ y (r₁ + δ) ω) ∂(P r₁ y)
      set A₂ := ∫ ω, ψ (r₂ + δ) (X r₁ y (r₁ + δ) ω) ∂(P r₁ y)
      set A₃ := ∫ ω, ψ (r₂ + δ) (X r₁ y (r₂ + δ) ω) ∂(P r₁ y)
      set A₄ := ∫ ω, ψ (r₂ + δ) (X r₂ y (r₂ + δ) ω) ∂(P r₂ y)
      have hint₁ : Integrable (fun ω ↦ ψ (r₁ + δ) (X r₁ y (r₁ + δ) ω)) (P r₁ y) :=
        h_int_ψ hr₁_T (r₁ + δ) (r₁ + δ) y
      have hint₂ : Integrable (fun ω ↦ ψ (r₂ + δ) (X r₁ y (r₁ + δ) ω)) (P r₁ y) :=
        h_int_ψ hr₁_T (r₂ + δ) (r₁ + δ) y
      have hint₃ : Integrable (fun ω ↦ ψ (r₂ + δ) (X r₁ y (r₂ + δ) ω)) (P r₁ y) :=
        h_int_ψ hr₁_T (r₂ + δ) (r₂ + δ) y
      have h12 : |A₁ - A₂| ≤ C_ψ * Real.sqrt (r₂ - r₁) := by
        rw [show A₁ - A₂ = ∫ ω, (ψ (r₁ + δ) (X r₁ y (r₁ + δ) ω) -
            ψ (r₂ + δ) (X r₁ y (r₁ + δ) ω)) ∂(P r₁ y) from (integral_sub hint₁ hint₂).symm]
        calc |∫ ω, (ψ (r₁ + δ) (X r₁ y (r₁ + δ) ω) -
              ψ (r₂ + δ) (X r₁ y (r₁ + δ) ω)) ∂(P r₁ y)|
            ≤ ∫ ω, |ψ (r₁ + δ) (X r₁ y (r₁ + δ) ω) -
                ψ (r₂ + δ) (X r₁ y (r₁ + δ) ω)| ∂(P r₁ y) := by
              simpa [Real.norm_eq_abs] using (norm_integral_le_integral_norm
                (fun ω ↦ ψ (r₁ + δ) (X r₁ y (r₁ + δ) ω) - ψ (r₂ + δ) (X r₁ y (r₁ + δ) ω)))
          _ ≤ ∫ _ω, C_ψ * Real.sqrt (r₂ - r₁) ∂(P r₁ y) := by
              refine integral_mono (hint₁.sub hint₂).abs (integrable_const _) fun ω ↦ ?_
              have habs : |(r₁ + δ) - (r₂ + δ)| = r₂ - r₁ := by
                rw [show (r₁ + δ) - (r₂ + δ) = -(r₂ - r₁) by ring, abs_neg,
                  abs_of_nonneg (sub_nonneg.mpr hr₂.1)]
              exact (hψ_hold (r₁ + δ) (r₂ + δ) (X r₁ y (r₁ + δ) ω)).trans_eq (by rw [habs])
          _ = C_ψ * Real.sqrt (r₂ - r₁) := by simp [integral_const, probReal_univ]
      have h23 : |A₂ - A₃| ≤ L_ψ * Real.sqrt C_SDE * Real.sqrt (r₂ - r₁) := by
        have hr₁δ : r₁ + δ ∈ Icc r₁ T := ⟨by linarith, by linarith [hr₁.2]⟩
        have hr₂δ : r₂ + δ ∈ Icc (r₁ + δ) T := ⟨by linarith [hr₂.1], by linarith [hr₂.2]⟩
        obtain ⟨hd2_int, hd2_le⟩ := hX_L2 hr₁_T y hr₁δ hr₂δ
        let d : Ω → ℝ := fun ω ↦ ‖X r₁ y (r₂ + δ) ω - X r₁ y (r₁ + δ) ω‖
        have hd_eq_sqrt : d = fun ω ↦ Real.sqrt (d ω ^ 2) :=
          funext fun ω ↦ (Real.sqrt_sq (norm_nonneg _)).symm
        have hd_aem : AEStronglyMeasurable d (P r₁ y) := by
          rw [hd_eq_sqrt]
          exact Real.continuous_sqrt.comp_aestronglyMeasurable hd2_int.aestronglyMeasurable
        have hd_int : Integrable d (P r₁ y) := by
          refine ((integrable_const (1 : ℝ)).add hd2_int).mono' hd_aem
            (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg (d ω - 1)]
        have h_int_d : ∫ ω, d ω ∂(P r₁ y) ≤ Real.sqrt C_SDE * Real.sqrt (r₂ - r₁) := by
          calc ∫ ω, d ω ∂(P r₁ y)
              ≤ Real.sqrt (∫ ω, d ω ^ 2 ∂(P r₁ y)) :=
                integral_le_sqrt_integral_sq_of_integrable hd_int hd2_int
            _ ≤ Real.sqrt (C_SDE * ((r₂ + δ) - (r₁ + δ))) := Real.sqrt_le_sqrt hd2_le
            _ = Real.sqrt (C_SDE * (r₂ - r₁)) := by ring_nf
            _ = Real.sqrt C_SDE * Real.sqrt (r₂ - r₁) := Real.sqrt_mul hCSDE _
        rw [show A₂ - A₃ = ∫ ω, (ψ (r₂ + δ) (X r₁ y (r₁ + δ) ω) -
            ψ (r₂ + δ) (X r₁ y (r₂ + δ) ω)) ∂(P r₁ y) from (integral_sub hint₂ hint₃).symm]
        calc |∫ ω, (ψ (r₂ + δ) (X r₁ y (r₁ + δ) ω) -
              ψ (r₂ + δ) (X r₁ y (r₂ + δ) ω)) ∂(P r₁ y)|
            ≤ ∫ ω, |ψ (r₂ + δ) (X r₁ y (r₁ + δ) ω) -
                ψ (r₂ + δ) (X r₁ y (r₂ + δ) ω)| ∂(P r₁ y) := by
              simpa [Real.norm_eq_abs] using (norm_integral_le_integral_norm
                (fun ω ↦ ψ (r₂ + δ) (X r₁ y (r₁ + δ) ω) - ψ (r₂ + δ) (X r₁ y (r₂ + δ) ω)))
          _ ≤ ∫ ω, L_ψ * d ω ∂(P r₁ y) := by
              refine integral_mono (hint₂.sub hint₃).abs (hd_int.const_mul L_ψ) fun ω ↦ ?_
              simpa [d, norm_sub_rev] using hψ_lip (r₂ + δ) (X r₁ y (r₁ + δ) ω) (X r₁ y (r₂ + δ) ω)
          _ = L_ψ * ∫ ω, d ω ∂(P r₁ y) := integral_const_mul _ _
          _ ≤ L_ψ * (Real.sqrt C_SDE * Real.sqrt (r₂ - r₁)) :=
              mul_le_mul_of_nonneg_left h_int_d hLψ
          _ = L_ψ * Real.sqrt C_SDE * Real.sqrt (r₂ - r₁) := by ring
      have h34 : |A₃ - A₄| ≤ K_t * Real.sqrt (r₂ - r₁) := hSem_hold hr₁ hr₂ hgap y
      calc |Φ (r₁, y) - Φ (r₂, y)|
          = |(A₁ - A₂) + (A₂ - A₃) + (A₃ - A₄)| := by dsimp only [Φ, A₁, A₄]; ring_nf
        _ ≤ |A₁ - A₂| + |A₂ - A₃| + |A₃ - A₄| := by
            calc |(A₁ - A₂) + (A₂ - A₃) + (A₃ - A₄)|
                ≤ |(A₁ - A₂) + (A₂ - A₃)| + |A₃ - A₄| := abs_add_le _ _
              _ ≤ (|A₁ - A₂| + |A₂ - A₃|) + |A₃ - A₄| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (C_ψ + L_ψ * Real.sqrt C_SDE + K_t) * Real.sqrt (r₂ - r₁) := by linarith
        _ ≤ C_t * Real.sqrt (r₂ - r₁) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
  have hΦ_time : ∀ {r₁ r₂ : ℝ}, r₁ ∈ Icc 0 T' → r₂ ∈ Icc 0 T' → ∀ y : E,
      |Φ (r₁, y) - Φ (r₂, y)| ≤ C_t * Real.sqrt |r₁ - r₂| := by
    intro r₁ r₂ hr₁ hr₂ y
    rcases le_total r₁ r₂ with hle | hle
    · rw [abs_sub_comm r₁ r₂, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hΦ_time_le hr₁ ⟨hle, hr₂.2⟩ y
    · rw [abs_sub_comm (Φ (r₁, y)), abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hΦ_time_le hr₂ ⟨hle, hr₁.2⟩ y
  rw [Metric.continuousOn_iff]
  rintro ⟨r₀, y₀⟩ ⟨hr₀, -⟩ ε hε
  let η₁ : ℝ := ε / (2 * (L_x + 1))
  let η₂ : ℝ := (ε / (2 * (C_t + 1))) ^ 2
  refine ⟨min η₁ η₂, lt_min (div_pos hε (by linarith)) (sq_pos_of_pos (div_pos hε (by linarith))),
    ?_⟩
  rintro ⟨r, y⟩ ⟨hr, -⟩ hdist
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm] at hdist
  have hr_lt : |r - r₀| < η₂ := hdist.1.trans_le (min_le_right _ _)
  have hy_lt : ‖y - y₀‖ < η₁ := hdist.2.trans_le (min_le_left _ _)
  have h_space : |Φ (r, y) - Φ (r, y₀)| ≤ L_x * ‖y - y₀‖ := hSem_lip hr y y₀
  have h_time : |Φ (r, y₀) - Φ (r₀, y₀)| ≤ C_t * Real.sqrt |r - r₀| := hΦ_time hr hr₀ y₀
  have h_sp_lt : L_x * ‖y - y₀‖ < ε / 2 := by
    calc L_x * ‖y - y₀‖
        ≤ L_x * η₁ := mul_le_mul_of_nonneg_left hy_lt.le hLx
      _ < ε / 2 := by
        dsimp only [η₁]
        rw [← mul_div_assoc, div_lt_div_iff₀ (by linarith) zero_lt_two]
        nlinarith
  have h_tm_lt : C_t * Real.sqrt |r - r₀| < ε / 2 := by
    have hsqrt_le : Real.sqrt |r - r₀| ≤ ε / (2 * (C_t + 1)) := by
      have h_le := Real.sqrt_le_sqrt hr_lt.le
      rwa [Real.sqrt_sq (div_pos hε (by linarith)).le] at h_le
    calc C_t * Real.sqrt |r - r₀|
        ≤ C_t * (ε / (2 * (C_t + 1))) := mul_le_mul_of_nonneg_left hsqrt_le hCt_nn
      _ < ε / 2 := by
        rw [← mul_div_assoc, div_lt_div_iff₀ (by linarith) zero_lt_two]
        nlinarith
  rw [Real.dist_eq]
  calc |Φ (r, y) - Φ (r₀, y₀)|
      = |(Φ (r, y) - Φ (r, y₀)) + (Φ (r, y₀) - Φ (r₀, y₀))| := by ring_nf
    _ ≤ |Φ (r, y) - Φ (r, y₀)| + |Φ (r, y₀) - Φ (r₀, y₀)| := abs_add_le _ _
    _ ≤ L_x * ‖y - y₀‖ + C_t * Real.sqrt |r - r₀| := add_le_add h_space h_time
    _ < ε / 2 + ε / 2 := add_lt_add h_sp_lt h_tm_lt
    _ = ε := by ring

example : ContinuousOn (fun q : ℝ × ℝ ↦
    ∫ _ω, min (1 : ℝ) (max (-1 : ℝ) q.2) ∂(Measure.dirac (0 : ℝ)))
    (Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
  have hlip : ∀ y₁ y₂ : ℝ, |min (1 : ℝ) (max (-1 : ℝ) y₁) - min (1 : ℝ) (max (-1 : ℝ) y₂)| ≤
      (1 : ℝ) * ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    rw [one_mul, Real.norm_eq_abs, abs_le]
    rcases le_total y₁ y₂ with h12 | h12 <;>
      [rw [abs_of_nonpos (sub_nonpos.mpr h12)]; rw [abs_of_nonneg (sub_nonneg.mpr h12)]] <;>
      simp only [min_def, max_def] <;> split_ifs <;> constructor <;> linarith
  refine continuousOn_shifted_semigroup (Ω := ℝ) (E := ℝ) (T := 2) (T' := 1) (δ := 1)
    (B_ψ := 1) (L_ψ := 1) (C_ψ := 0) (L_x := 1) (K_t := 0) (C_SDE := 0)
    (P := fun _ _ ↦ Measure.dirac (0 : ℝ)) (X := fun _ x _ _ ↦ x)
    (ψ := fun _ y ↦ min 1 (max (-1) y))
    zero_lt_one (by norm_num) zero_le_one zero_le_one le_rfl zero_le_one le_rfl le_rfl
    (fun _ _ ↦ inferInstance) (fun _ _ _ ↦ measurable_const)
    (fun _ x _ _ _ _ ↦ by simp)
    (fun _ y ↦ by rw [abs_le]; constructor <;> simp [le_min_iff])
    (fun _ y₁ y₂ ↦ hlip y₁ y₂)
    (fun _ _ _ ↦ by simp)
    (fun _ y₁ y₂ ↦ by simpa [integral_dirac] using hlip y₁ y₂)
    (fun _ _ _ _ ↦ by simp)

end ShiftedSemigroup

end PaperLib.ProbabilityTheory
