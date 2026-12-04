module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpKernelScale

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Scale-Adapted Local Poincaré Inequality for Jump Dirichlet Forms

Uniform scale-adapted local ball Poincaré inequality for admissible Euclidean pure-jump kernels
`IsAdmissibleJumpKernel β α ψ κ` across all dimensions $d \ge 1$, stability indices
$\alpha \in (0, 2)$, and tempering exponents $\beta \in [0, \infty]$ at natural scale
$\Phi_{\beta, \alpha}(r) = \mathrm{stableLikeScale}\,\beta\,\alpha\,r$.

## Main declarations

* `ProbabilityTheory.stableLikeJumpKernel_ge_of_dist_le_one`,
  `ProbabilityTheory.stableLikeJumpKernel_ge_inv_of_dist_le_one`,
  `ProbabilityTheory.exists_stableLikeJumpKernel_global_lower_zero`: pointwise lower bounds for
  the stable-like jump kernel.
* `ProbabilityTheory.exists_ball_poincare`: scale-invariant local Poincaré inequality on every
  Euclidean ball $B(x_0, r)$ at scale $\Phi_{\beta, \alpha}(r)$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. Pointwise Lower Bounds on `stableLikeJumpKernel` -/

section JumpKernelLowerBounds

/-- Short-range lower bound: for $0 < \|x - y\| \le 1$,
$L_3^{-1}\,\|x - y\|^{-d-\alpha} \le J(x, y)$. -/
theorem stableLikeJumpKernel_ge_of_dist_le_one {d : ℕ} {β : ℝ≥0∞} {α L₃ L₄ ρ : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : HasTemperingProfile β ψ) (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ κ)
    {x y : EuclideanSpace ℝ (Fin d)} (hpos : 0 < ‖x - y‖) (hle : ‖x - y‖ ≤ 1) :
    L₃⁻¹ * ‖x - y‖ ^ (-(d : ℝ) - α) ≤ stableLikeJumpKernel β α ψ κ x y := by
  have hj : stableLikeRadialProfile β d α ψ ‖x - y‖ = ‖x - y‖ ^ (-(d : ℝ) - α) := by
    by_cases hβ : β = ⊤
    · subst hβ; exact stableLikeRadialProfile_top_of_mem_Ioc d α ψ ⟨hpos, hle⟩
    · rw [stableLikeRadialProfile_of_ne_top_of_pos hβ d α ψ hpos,
        hψ.eq_one_of_mem_Ioc ⟨hpos, hle⟩, inv_one, mul_one]
  rw [← hj]
  exact (stableLikeJumpKernel_bounds hψ hκ x y).1

/-- Unit-ball constant lower bound: for $0 < \|x - y\| \le 1$,
$L_3^{-1} \le J(x, y)$. -/
theorem stableLikeJumpKernel_ge_inv_of_dist_le_one {d : ℕ} {β : ℝ≥0∞} {α L₃ L₄ ρ : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hα : 0 < α) (hψ : HasTemperingProfile β ψ) (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ κ)
    {x y : EuclideanSpace ℝ (Fin d)} (hpos : 0 < ‖x - y‖) (hle : ‖x - y‖ ≤ 1) :
    L₃⁻¹ ≤ stableLikeJumpKernel β α ψ κ x y := by
  have hexp : -(d : ℝ) - α ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hrpow : (1 : ℝ) ≤ ‖x - y‖ ^ (-(d : ℝ) - α) := by
    have h := Real.rpow_le_rpow_of_nonpos hpos hle hexp
    rwa [Real.one_rpow] at h
  calc L₃⁻¹ = L₃⁻¹ * 1 := (mul_one _).symm
    _ ≤ L₃⁻¹ * ‖x - y‖ ^ (-(d : ℝ) - α) :=
        mul_le_mul_of_nonneg_left hrpow (inv_nonneg.mpr hκ.L₃_pos.le)
    _ ≤ stableLikeJumpKernel β α ψ κ x y :=
        stableLikeJumpKernel_ge_of_dist_le_one hψ hκ hpos hle

/-- Global pure-stable ($\beta = 0$) lower bound: there exists $c_0 > 0$ such that
$c_0\,\|x - y\|^{-d-\alpha} \le J(x, y)$ for all $x \neq y$. -/
theorem exists_stableLikeJumpKernel_global_lower_zero {d : ℕ} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel 0 α ψ κ) :
    ∃ c₀ > 0, ∀ x y : EuclideanSpace ℝ (Fin d), x ≠ y →
      c₀ * ‖x - y‖ ^ (-(d : ℝ) - α) ≤ stableLikeJumpKernel 0 α ψ κ x y := by
  obtain ⟨L₁, L₂, γ₁, γ₂, hψ⟩ := hadm.hasTemperingProfile
  obtain ⟨L₃, L₄, ρ, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
  have hL₂ : 0 < L₂ := hψ.L₂_pos
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  let M : ℝ := max 1 (L₂ * Real.exp γ₂)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨L₃⁻¹ * M⁻¹, by positivity, fun x y hxy ↦ ?_⟩
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hψ_le : ψ ‖x - y‖ ≤ M := by
    by_cases h1 : ‖x - y‖ ≤ 1
    · rw [hψ.eq_one_of_mem_Ioc ⟨hpos, h1⟩]; exact le_max_left _ _
    · push Not at h1
      have hb := (hψ.bounds_of_ne_top ENNReal.zero_ne_top h1).2
      simp only [ENNReal.toReal_zero, Real.rpow_zero, mul_one] at hb
      exact hb.trans (le_max_right _ _)
  have hψ_inv : M⁻¹ ≤ (ψ ‖x - y‖)⁻¹ :=
    (inv_le_inv₀ hM (hψ.pos_of_pos hpos)).mpr hψ_le
  have hlow := (stableLikeJumpKernel_bounds hψ.hasTemperingProfile hκ x y).1
  rw [stableLikeRadialProfile_of_ne_top_of_pos ENNReal.zero_ne_top d α ψ hpos] at hlow
  calc L₃⁻¹ * M⁻¹ * ‖x - y‖ ^ (-(d : ℝ) - α)
      = L₃⁻¹ * (‖x - y‖ ^ (-(d : ℝ) - α) * M⁻¹) := by ring
    _ ≤ L₃⁻¹ * (‖x - y‖ ^ (-(d : ℝ) - α) * (ψ ‖x - y‖)⁻¹) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hψ_inv (Real.rpow_nonneg hpos.le _)) (inv_nonneg.mpr hL₃.le)
    _ ≤ stableLikeJumpKernel 0 α ψ κ x y := hlow

theorem sq_le_stableLikeScale_of_ne_zero {β : ℝ≥0∞} {α r : ℝ} (hβ : β ≠ 0)
    (hα₂ : α < 2) (hr : 0 < r) : r ^ 2 ≤ stableLikeScale β α r := by
  by_cases hr1 : r ≤ 1
  · simp only [stableLikeScale_def, not_le.mpr hr, hr1, ↓reduceIte]
    rw [← Real.rpow_two r]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 hα₂.le
  · push Not at hr1
    simp only [stableLikeScale_def, stableLikeAsymptoticScale_def, not_le.mpr hr,
      not_le.mpr hr1, hβ, ↓reduceIte, Real.rpow_two, le_rfl]

/-- Measurability of the jump Dirichlet energy integrand $(u, w) \mapsto (v(u) - v(w))^2 J(u, w)$
as an `ℝ≥0∞`-valued function on the product space. -/
theorem measurable_jumpEnergyIntegrand {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : Measurable v) :
    Measurable (Function.uncurry fun u w : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal ((v u - v w) ^ 2 * stableLikeJumpKernel β α ψ κ u w)) :=
  ENNReal.measurable_ofReal.comp
    ((((hv.comp measurable_fst).sub (hv.comp measurable_snd)).pow_const 2).mul
      (measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
        hadm.hasEllipticHolderJumpCoeff))

end JumpKernelLowerBounds

/-! ### 2. Elementary Integral & Chain Helpers -/

section IntegralChainHelpers

theorem integrableOn_of_sq_integrableOn {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {B : Set E} (hB_fin : μ B ≠ ⊤) {v : E → ℝ} (hv_meas : Measurable v)
    (hv2 : IntegrableOn (fun x ↦ v x ^ 2) B μ) : IntegrableOn v B μ := by
  refine ((integrableOn_const hB_fin (C := (1 : ℝ))).add hv2).mono'
    hv_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_nonneg (|v x| - 1), sq_abs (v x)]

theorem integrableOn_sub_sq {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {B : Set E} (hB_fin : μ B ≠ ⊤) {v : E → ℝ} (hv_meas : Measurable v)
    (hv2 : IntegrableOn (fun x ↦ v x ^ 2) B μ) (c : ℝ) :
    IntegrableOn (fun y ↦ (c - v y) ^ 2) B μ := by
  have hv1 := integrableOn_of_sq_integrableOn hB_fin hv_meas hv2
  have h1 : IntegrableOn (fun y ↦ c ^ 2 - 2 * c * v y) B μ :=
    (integrableOn_const hB_fin).sub (by
      have : (fun y ↦ 2 * c * v y) = fun y ↦ (2 * c) * v y := rfl
      exact hv1.const_mul (2 * c))
  have h2 : IntegrableOn (fun y ↦ (c ^ 2 - 2 * c * v y) + v y ^ 2) B μ := h1.add hv2
  have heq : (fun y ↦ (c - v y) ^ 2) = fun y ↦ (c ^ 2 - 2 * c * v y) + v y ^ 2 := by
    ext y; ring
  rwa [heq]

theorem integral_sub_sq_eq {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {B : Set E} (hB_fin : μ B ≠ ⊤) {v : E → ℝ} (hv_meas : Measurable v)
    (hv2 : IntegrableOn (fun x ↦ v x ^ 2) B μ) (c : ℝ) :
    ∫ y in B, (c - v y) ^ 2 ∂μ =
      μ.real B * c ^ 2 - 2 * c * (∫ y in B, v y ∂μ) + ∫ y in B, v y ^ 2 ∂μ := by
  have hv1 := integrableOn_of_sq_integrableOn hB_fin hv_meas hv2
  have h1 : IntegrableOn (fun y ↦ c ^ 2 - 2 * c * v y) B μ :=
    (integrableOn_const hB_fin).sub (hv1.const_mul (2 * c))
  have heq : (fun y ↦ (c - v y) ^ 2) = fun y ↦ (c ^ 2 - 2 * c * v y) + v y ^ 2 := by
    ext y; ring
  rw [heq, integral_add h1 hv2, integral_sub (integrableOn_const hB_fin) (hv1.const_mul (2 * c)),
    setIntegral_const, smul_eq_mul, integral_const_mul]

theorem integral_sq_sub_avg_eq_double {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [SFinite μ] {B : Set E} (hB_fin : μ B ≠ ⊤) (hB_pos : 0 < μ.real B) {v : E → ℝ}
    (hv_meas : Measurable v) (hv2 : IntegrableOn (fun x ↦ v x ^ 2) B μ) :
    IntegrableOn (fun q : E × E ↦ (v q.1 - v q.2) ^ 2) (B ×ˢ B) (μ.prod μ) ∧
      ∫ x in B, (v x - (μ.real B)⁻¹ * ∫ y in B, v y ∂μ) ^ 2 ∂μ =
        (2 * μ.real B)⁻¹ * ∫ x in B, ∫ y in B, (v x - v y) ^ 2 ∂μ ∂μ := by
  have hv1 : IntegrableOn v B μ := integrableOn_of_sq_integrableOn hB_fin hv_meas hv2
  have hinner : ∀ x, ∫ y in B, (v x - v y) ^ 2 ∂μ =
      μ.real B * v x ^ 2 - 2 * v x * (∫ y in B, v y ∂μ) + ∫ y in B, v y ^ 2 ∂μ :=
    fun x ↦ integral_sub_sq_eq hB_fin hv_meas hv2 (v x)
  have hc1 : IntegrableOn (fun x ↦ μ.real B * v x ^ 2) B μ := hv2.const_mul _
  have hc2 : IntegrableOn (fun x ↦ 2 * v x * ∫ y in B, v y ∂μ) B μ := by
    have : (fun x ↦ 2 * v x * ∫ y in B, v y ∂μ) = fun x ↦ (2 * ∫ y in B, v y ∂μ) * v x := by
      ext x; ring
    rw [this]; exact hv1.const_mul _
  have h12 : IntegrableOn (fun x ↦ μ.real B * v x ^ 2 - 2 * v x * ∫ y in B, v y ∂μ) B μ :=
    hc1.sub hc2
  have houter_int : IntegrableOn (fun x ↦ ∫ y in B, (v x - v y) ^ 2 ∂μ) B μ := by
    simp_rw [hinner]
    exact h12.add (integrableOn_const hB_fin)
  have hsq_prod : IntegrableOn (fun q : E × E ↦ (v q.1 - v q.2) ^ 2) (B ×ˢ B) (μ.prod μ) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    have hmeas : Measurable (fun q : E × E ↦ (v q.1 - v q.2) ^ 2) :=
      ((hv_meas.comp measurable_fst).sub (hv_meas.comp measurable_snd)).pow_const 2
    refine (integrable_prod_iff hmeas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact ae_of_all _ fun x ↦ integrableOn_sub_sq hB_fin hv_meas hv2 (v x)
    · have heq : (fun x ↦ ∫ y in B, ‖(v x - v y) ^ 2‖ ∂μ) =
          fun x ↦ ∫ y in B, (v x - v y) ^ 2 ∂μ := by
        ext x; exact integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))
      rw [heq]
      exact houter_int
  refine ⟨hsq_prod, ?_⟩
  let m : ℝ := (μ.real B)⁻¹ * ∫ y in B, v y ∂μ
  have hlhs : ∫ x in B, (v x - m) ^ 2 ∂μ =
      (∫ x in B, v x ^ 2 ∂μ) - (μ.real B)⁻¹ * (∫ y in B, v y ∂μ) ^ 2 := by
    have hrev : (fun x ↦ (v x - m) ^ 2) = fun x ↦ (m - v x) ^ 2 := by ext x; ring
    rw [hrev, integral_sub_sq_eq hB_fin hv_meas hv2 m]
    dsimp only [m]
    field_simp [hB_pos.ne']
    ring
  have hrhs : ∫ x in B, ∫ y in B, (v x - v y) ^ 2 ∂μ ∂μ =
      2 * μ.real B * (∫ x in B, v x ^ 2 ∂μ) - 2 * (∫ y in B, v y ∂μ) ^ 2 := by
    simp_rw [hinner]
    rw [integral_add h12 (integrableOn_const hB_fin), integral_sub hc1 hc2,
      integral_const_mul, setIntegral_const, smul_eq_mul]
    have hmul : ∫ x in B, 2 * v x * ∫ y in B, v y ∂μ ∂μ =
        2 * (∫ y in B, v y ∂μ) ^ 2 := by
      have : (fun x ↦ 2 * v x * ∫ y in B, v y ∂μ) = fun x ↦ (2 * ∫ y in B, v y ∂μ) * v x := by
        ext x; ring
      rw [this, integral_const_mul]; ring
    rw [hmul]; ring
  rw [hlhs, hrhs]
  field_simp [hB_pos.ne']

theorem sq_sub_avg_le_avg_sq {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {A : Set E} (hA_fin : μ A ≠ ⊤) (hA_pos : 0 < μ.real A) {v : E → ℝ}
    (hv_meas : Measurable v) (hv2 : IntegrableOn (fun y ↦ v y ^ 2) A μ) (c : ℝ) :
    (c - (μ.real A)⁻¹ * ∫ y in A, v y ∂μ) ^ 2 ≤
      (μ.real A)⁻¹ * ∫ y in A, (c - v y) ^ 2 ∂μ := by
  let m : ℝ := (μ.real A)⁻¹ * ∫ y in A, v y ∂μ
  have hvar_nn : 0 ≤ ∫ y in A, (m - v y) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hvar_eq := integral_sub_sq_eq hA_fin hv_meas hv2 m
  have hc_eq := integral_sub_sq_eq hA_fin hv_meas hv2 c
  have hmv : ∫ y in A, v y ∂μ = μ.real A * m := by
    dsimp only [m]; field_simp [hA_pos.ne']
  have hdecomp : ∫ y in A, (c - v y) ^ 2 ∂μ =
      μ.real A * (c - m) ^ 2 + ∫ y in A, (m - v y) ^ 2 ∂μ := by
    rw [hc_eq, hvar_eq, hmv]; ring
  have hle : μ.real A * (c - m) ^ 2 ≤ ∫ y in A, (c - v y) ^ 2 ∂μ := by linarith
  have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hA_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hA_pos.ne', one_mul] at hmul

theorem sq_avg_sub_avg_le_double {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {A B : Set E} (hA_fin : μ A ≠ ⊤) (hB_fin : μ B ≠ ⊤)
    (hA_pos : 0 < μ.real A) (hB_pos : 0 < μ.real B) {v : E → ℝ}
    (hv_meas : Measurable v) (hvA : IntegrableOn (fun y ↦ v y ^ 2) A μ)
    (hvB : IntegrableOn (fun y ↦ v y ^ 2) B μ) :
    ((μ.real A)⁻¹ * (∫ u in A, v u ∂μ) - (μ.real B)⁻¹ * (∫ w in B, v w ∂μ)) ^ 2 ≤
      (μ.real A * μ.real B)⁻¹ * ∫ u in A, ∫ w in B, (v u - v w) ^ 2 ∂μ ∂μ := by
  have hv1A : IntegrableOn v A μ := integrableOn_of_sq_integrableOn hA_fin hv_meas hvA
  let mB : ℝ := (μ.real B)⁻¹ * ∫ w in B, v w ∂μ
  have h1 : ((μ.real A)⁻¹ * (∫ u in A, v u ∂μ) - mB) ^ 2 ≤
      (μ.real A)⁻¹ * ∫ u in A, (v u - mB) ^ 2 ∂μ := by
    have h := sq_sub_avg_le_avg_sq hA_fin hA_pos hv_meas hvA mB
    have hrev1 : (mB - (μ.real A)⁻¹ * ∫ u in A, v u ∂μ) ^ 2 =
        ((μ.real A)⁻¹ * ∫ u in A, v u ∂μ - mB) ^ 2 := by ring
    have hrev2 : (fun u ↦ (mB - v u) ^ 2) = fun u ↦ (v u - mB) ^ 2 := by ext u; ring
    rwa [hrev1, hrev2] at h
  have h2 : ∀ u, (v u - mB) ^ 2 ≤ (μ.real B)⁻¹ * ∫ w in B, (v u - v w) ^ 2 ∂μ :=
    fun u ↦ sq_sub_avg_le_avg_sq hB_fin hB_pos hv_meas hvB (v u)
  have hint_lhs : IntegrableOn (fun u ↦ (v u - mB) ^ 2) A μ := by
    have hrev : (fun u ↦ (v u - mB) ^ 2) = fun u ↦ (mB - v u) ^ 2 := by ext u; ring
    rw [hrev]; exact integrableOn_sub_sq hA_fin hv_meas hvA mB
  have hint_rhs : IntegrableOn (fun u ↦ (μ.real B)⁻¹ * ∫ w in B, (v u - v w) ^ 2 ∂μ) A μ := by
    simp_rw [integral_sub_sq_eq hB_fin hv_meas hvB]
    have hc1 : IntegrableOn (fun u ↦ μ.real B * v u ^ 2) A μ := hvA.const_mul _
    have hc2 : IntegrableOn (fun u ↦ 2 * v u * ∫ w in B, v w ∂μ) A μ := by
      have : (fun u ↦ 2 * v u * ∫ w in B, v w ∂μ) = fun u ↦ (2 * ∫ w in B, v w ∂μ) * v u := by
        ext u; ring
      rw [this]; exact hv1A.const_mul _
    have h12 : IntegrableOn (fun u ↦ μ.real B * v u ^ 2 - 2 * v u * ∫ w in B, v w ∂μ) A μ :=
      hc1.sub hc2
    exact (h12.add (integrableOn_const hA_fin)).const_mul _
  calc ((μ.real A)⁻¹ * (∫ u in A, v u ∂μ) - mB) ^ 2
      ≤ (μ.real A)⁻¹ * ∫ u in A, (v u - mB) ^ 2 ∂μ := h1
    _ ≤ (μ.real A)⁻¹ * ∫ u in A, (μ.real B)⁻¹ * ∫ w in B, (v u - v w) ^ 2 ∂μ ∂μ :=
        mul_le_mul_of_nonneg_left
          (integral_mono hint_lhs hint_rhs h2) (inv_nonneg.mpr hA_pos.le)
    _ = (μ.real A * μ.real B)⁻¹ * ∫ u in A, ∫ w in B, (v u - v w) ^ 2 ∂μ ∂μ := by
        rw [integral_const_mul]; field_simp [hA_pos.ne', hB_pos.ne']

theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * (s.card : ℝ) * (∑ i ∈ s, f i ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * f i ^ 2 - (2 * f i) * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := fun i ↦ by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

theorem measure_preimage_affine_ball {d : ℕ} (c : ℝ) (hc : c ≠ 0)
    (b u : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | dist u (c • x + b) < ρ} =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (ρ / |c|)) := by
  have hset : {x : EuclideanSpace ℝ (Fin d) | dist u (c • x + b) < ρ} =
      Metric.ball (c⁻¹ • (u - b)) (ρ / |c|) := by
    ext x
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm]
    have hdiff : x - c⁻¹ • (u - b) = (-c⁻¹) • (u - (c • x + b)) := by
      rw [smul_sub, neg_smul, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
      abel
    rw [hdiff, norm_smul, norm_neg, Real.norm_eq_abs, abs_inv]
    have habs : 0 < |c| := abs_pos.mpr hc
    rw [inv_mul_lt_iff₀ habs, mul_div_cancel₀ _ habs.ne']
  rw [hset, Measure.addHaar_ball_center]

end IntegralChainHelpers

/-! ### 3. Local Ball Poincaré Inequality -/

section BallPoincare

/-- Direct ball Poincaré inequality whenever $J(x, y) \ge c_0\,\|x - y\|^{-d-\alpha}$ holds
on $B(x_0, r) \times B(x_0, r) \setminus \Delta$. Covers both $\beta = 0$ (all $r > 0$) and
$\beta \neq 0$ with $r \le 1/2$. -/
private lemma ball_poincare_direct {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r)
    (hlow : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, x ≠ y →
      c₀ * ‖x - y‖ ^ (-(d : ℝ) - α) ≤ stableLikeJumpKernel β α ψ κ x y)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ r))
    (hv2 : IntegrableOn (fun x ↦ v x ^ 2) (Metric.ball x₀ r) volume) :
    ∫ x in Metric.ball x₀ r,
      (v x - (volume.real (Metric.ball x₀ r))⁻¹ * ∫ y in Metric.ball x₀ r, v y) ^ 2 ≤
      ((2 * c₀ * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        (2 : ℝ) ^ ((d : ℝ) + α)) * r ^ α *
        nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ r) v v := by
  have hα₀ := hadm.alpha_pos
  let V₁ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV₁ : 0 < V₁ := volume_real_unitBall_pos d
  have hB_fin : volume (Metric.ball x₀ r) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hB_vol : volume.real (Metric.ball x₀ r) = r ^ d * V₁ := volume_real_ball_eq d x₀ hr
  have hB_pos : 0 < volume.real (Metric.ball x₀ r) := by rw [hB_vol]; positivity
  obtain ⟨hsq_int, hvar⟩ := integral_sq_sub_avg_eq_double hB_fin hB_pos hv.1 hv2
  rw [hvar]
  have hdbl : ∫ x in Metric.ball x₀ r, ∫ y in Metric.ball x₀ r, (v x - v y) ^ 2 =
      ∫ q in Metric.ball x₀ r ×ˢ Metric.ball x₀ r, (v q.1 - v q.2) ^ 2 ∂(volume.prod volume) := by
    rw [← Measure.prod_restrict, integral_prod _ (by rwa [Measure.prod_restrict])]
  rw [hdbl, nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff hv hv]
  have hpt : ∀ q ∈ Metric.ball x₀ r ×ˢ Metric.ball x₀ r,
      (v q.1 - v q.2) ^ 2 ≤
        c₀⁻¹ * (2 * r) ^ ((d : ℝ) + α) *
          ((v q.1 - v q.2) * (v q.1 - v q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2) := by
    intro q hq
    by_cases hxy : q.1 = q.2
    · simp [hxy]
    · have hdist : ‖q.1 - q.2‖ < 2 * r := by
        have h1 : ‖q.1 - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hq.1
        have h2 : ‖q.2 - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hq.2
        have htri : q.1 - q.2 = (q.1 - x₀) - (q.2 - x₀) := by abel
        rw [htri]; linarith [norm_sub_le (q.1 - x₀) (q.2 - x₀)]
      have hpos : 0 < ‖q.1 - q.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hJ := hlow q.1 hq.1 q.2 hq.2 hxy
      have hexp : -(d : ℝ) - α ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      have hrpow : (2 * r) ^ (-(d : ℝ) - α) ≤ ‖q.1 - q.2‖ ^ (-(d : ℝ) - α) :=
        Real.rpow_le_rpow_of_nonpos hpos hdist.le hexp
      have hmul : 1 ≤ c₀⁻¹ * (2 * r) ^ ((d : ℝ) + α) * stableLikeJumpKernel β α ψ κ q.1 q.2 := by
        have h1 : c₀ * (2 * r) ^ (-(d : ℝ) - α) ≤ stableLikeJumpKernel β α ψ κ q.1 q.2 :=
          (mul_le_mul_of_nonneg_left hrpow hc₀.le).trans hJ
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity :
          0 ≤ c₀⁻¹ * (2 * r) ^ ((d : ℝ) + α))
        have hsimp : c₀⁻¹ * (2 * r) ^ ((d : ℝ) + α) * (c₀ * (2 * r) ^ (-(d : ℝ) - α)) = 1 := by
          rw [show -(d : ℝ) - α = -((d : ℝ) + α) by ring, Real.rpow_neg (by positivity)]
          field_simp [hc₀.ne', (Real.rpow_pos_of_pos (by positivity) ((d : ℝ) + α)).ne']
        linarith
      have hsq_eq : (v q.1 - v q.2) * (v q.1 - v q.2) = (v q.1 - v q.2) ^ 2 := (sq _).symm
      rw [hsq_eq]
      nlinarith [sq_nonneg (v q.1 - v q.2), mul_comm (c₀⁻¹ * (2 * r) ^ ((d : ℝ) + α))
        ((v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2)]
  have hE_int := integrableOn_mul_sub_of_mem_nonlocalEuclideanDirichletDomain
    hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff hv hv
  have hmono := setIntegral_mono_on hsq_int (hE_int.const_mul (c₀⁻¹ * (2 * r) ^ ((d : ℝ) + α)))
    (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet) hpt
  rw [integral_const_mul] at hmono
  have hcoef : (2 * volume.real (Metric.ball x₀ r))⁻¹ * (c₀⁻¹ * (2 * r) ^ ((d : ℝ) + α)) =
      ((2 * c₀ * V₁)⁻¹ * (2 : ℝ) ^ ((d : ℝ) + α)) * r ^ α := by
    rw [hB_vol, Real.mul_rpow (by norm_num) hr.le, Real.rpow_add hr, Real.rpow_natCast]
    field_simp [hc₀.ne', hV₁.ne', (pow_ne_zero d hr.ne')]
  calc (2 * volume.real (Metric.ball x₀ r))⁻¹ *
          ∫ q in Metric.ball x₀ r ×ˢ Metric.ball x₀ r,
            (v q.1 - v q.2) ^ 2 ∂(volume.prod volume)
      ≤ (2 * volume.real (Metric.ball x₀ r))⁻¹ *
          (c₀⁻¹ * (2 * r) ^ ((d : ℝ) + α) *
            ∫ q in Metric.ball x₀ r ×ˢ Metric.ball x₀ r,
              (v q.1 - v q.2) * (v q.1 - v q.2) *
                stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)) :=
        mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = ((2 * c₀ * V₁)⁻¹ * (2 : ℝ) ^ ((d : ℝ) + α)) * r ^ α *
          ∫ q in Metric.ball x₀ r ×ˢ Metric.ball x₀ r,
            (v q.1 - v q.2) * (v q.1 - v q.2) *
              stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) := by
        rw [← mul_assoc, hcoef]

/-- Pulled-in chain points $p_k(x, y)$ along the segment from $x$ to $y$ inside $B(x_0, r)$
for $r > 1/2$. -/
private noncomputable def poincareChainPt {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (N k : ℕ) (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let ρ : ℝ := 1 - (8 * r)⁻¹
  x₀ + (ρ * (1 - (k : ℝ) / (N : ℝ))) • (x - x₀) + (ρ * ((k : ℝ) / (N : ℝ))) • (y - x₀)

private lemma continuous_poincareChainPt {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (N k : ℕ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      poincareChainPt x₀ r N k q.1 q.2) := by
  unfold poincareChainPt
  have h1 : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      q.1 - x₀) := continuous_fst.sub continuous_const
  have h2 : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      q.2 - x₀) := continuous_snd.sub continuous_const
  exact (continuous_const.add
    (h1.const_smul ((1 - (8 * r)⁻¹) * (1 - (k : ℝ) / (N : ℝ))))).add
    (h2.const_smul ((1 - (8 * r)⁻¹) * ((k : ℝ) / (N : ℝ))))

private lemma poincareChainPt_ball_subset {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 1 / 2 < r) {N k : ℕ} (hN_pos : 0 < N) (hk : k ≤ N)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball x₀ r) (hy : y ∈ Metric.ball x₀ r) :
    Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8) ⊆ Metric.ball x₀ r := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hx hy hz ⊢
  let ρ : ℝ := 1 - (8 * r)⁻¹
  have hρ_pos : 0 < ρ := by
    have : (8 * r)⁻¹ < 1 / 4 := by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
    dsimp only [ρ]; linarith
  have ht0 : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
  have ht1 : (k : ℝ) / (N : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (Nat.cast_le.mpr hk)
  have hpx : ‖poincareChainPt x₀ r N k x y - x₀‖ < r - 1 / 8 := by
    have hsub : poincareChainPt x₀ r N k x y - x₀ =
        (ρ * (1 - (k : ℝ) / (N : ℝ))) • (x - x₀) + (ρ * ((k : ℝ) / (N : ℝ))) • (y - x₀) := by
      dsimp only [poincareChainPt, ρ]; abel
    rw [hsub]
    have h1 := norm_add_le ((ρ * (1 - (k : ℝ) / (N : ℝ))) • (x - x₀))
      ((ρ * ((k : ℝ) / (N : ℝ))) • (y - x₀))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hρ_pos.le (by linarith)),
      Real.norm_of_nonneg (mul_nonneg hρ_pos.le ht0)] at h1
    have h2 : ρ * (1 - (k : ℝ) / (N : ℝ)) * ‖x - x₀‖ +
        ρ * ((k : ℝ) / (N : ℝ)) * ‖y - x₀‖ < ρ * r := by
      have hle1 : ρ * (1 - (k : ℝ) / (N : ℝ)) * ‖x - x₀‖ ≤ ρ * (1 - (k : ℝ) / (N : ℝ)) * r := by
        nlinarith [mul_nonneg hρ_pos.le (show 0 ≤ 1 - (k : ℝ) / (N : ℝ) by linarith)]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [Nat.cast_zero, zero_div, sub_zero, mul_one, mul_zero, zero_mul, add_zero]
        exact mul_lt_mul_of_pos_left hx hρ_pos
      · have ht_pos : 0 < (k : ℝ) / (N : ℝ) :=
          div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) (Nat.cast_pos.mpr hN_pos)
        have hlt2 : ρ * ((k : ℝ) / (N : ℝ)) * ‖y - x₀‖ < ρ * ((k : ℝ) / (N : ℝ)) * r :=
          mul_lt_mul_of_pos_left hy (mul_pos hρ_pos ht_pos)
        linarith
    have hρr : ρ * r = r - 1 / 8 := by dsimp only [ρ]; field_simp [(by linarith : r ≠ 0)]
    linarith
  have htri : z - x₀ = (z - poincareChainPt x₀ r N k x y) +
      (poincareChainPt x₀ r N k x y - x₀) := by abel
  rw [htri]; linarith [norm_add_le (z - poincareChainPt x₀ r N k x y)
    (poincareChainPt x₀ r N k x y - x₀)]

private lemma poincareChainPt_step_lt {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 1 / 2 < r) {N : ℕ} (hN_ge : 8 * r ≤ (N : ℝ)) (k : ℕ)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball x₀ r) (hy : y ∈ Metric.ball x₀ r) :
    ‖poincareChainPt x₀ r N (k + 1) x y - poincareChainPt x₀ r N k x y‖ < 1 / 4 := by
  rw [Metric.mem_ball, dist_eq_norm] at hx hy
  let ρ : ℝ := 1 - (8 * r)⁻¹
  have hρ_pos : 0 < ρ := by
    have : (8 * r)⁻¹ < 1 / 4 := by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
    dsimp only [ρ]; linarith
  have hρ_lt1 : ρ < 1 := by
    have : (0 : ℝ) < (8 * r)⁻¹ := inv_pos.mpr (by linarith)
    dsimp only [ρ]; linarith
  have hN_r : 0 < (N : ℝ) := by linarith
  have hdiff : poincareChainPt x₀ r N (k + 1) x y - poincareChainPt x₀ r N k x y =
      (ρ / (N : ℝ)) • (y - x) := by
    dsimp only [poincareChainPt, ρ]
    have h1 : ρ * (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) -
        ρ * (1 - (k : ℝ) / (N : ℝ)) = -(ρ / (N : ℝ)) := by push_cast; ring
    have h2 : ρ * (((k + 1 : ℕ) : ℝ) / (N : ℝ)) -
        ρ * ((k : ℝ) / (N : ℝ)) = ρ / (N : ℝ) := by push_cast; ring
    calc x₀ + (ρ * (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ))) • (x - x₀) +
          (ρ * (((k + 1 : ℕ) : ℝ) / (N : ℝ))) • (y - x₀) -
          (x₀ + (ρ * (1 - (k : ℝ) / (N : ℝ))) • (x - x₀) +
          (ρ * ((k : ℝ) / (N : ℝ))) • (y - x₀))
        = (ρ * (1 - ((k + 1 : ℕ) : ℝ) / (N : ℝ)) - ρ * (1 - (k : ℝ) / (N : ℝ))) • (x - x₀) +
          (ρ * (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - ρ * ((k : ℝ) / (N : ℝ))) • (y - x₀) := by
          rw [sub_smul, sub_smul]; abel
      _ = (-(ρ / (N : ℝ))) • (x - x₀) + (ρ / (N : ℝ)) • (y - x₀) := by rw [h1, h2]
      _ = (ρ / (N : ℝ)) • (y - x) := by rw [neg_smul, smul_sub, smul_sub, smul_sub]; abel
  rw [hdiff, norm_smul, Real.norm_of_nonneg (div_nonneg hρ_pos.le (Nat.cast_nonneg N))]
  have hyx : ‖y - x‖ < 2 * r := by
    have : y - x = (y - x₀) - (x - x₀) := by abel
    rw [this]; linarith [norm_sub_le (y - x₀) (x - x₀)]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hN_r]
  have : ρ * ‖y - x‖ < 1 * (2 * r) := mul_lt_mul'' hρ_lt1 hyx hρ_pos.le (norm_nonneg _)
  linarith

private lemma poincareChainPt_endpoints {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) {N : ℕ} (hN_pos : 0 < N)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball x₀ r) (hy : y ∈ Metric.ball x₀ r) :
    ‖x - poincareChainPt x₀ r N 0 x y‖ < 1 / 8 ∧
      ‖y - poincareChainPt x₀ r N N x y‖ < 1 / 8 := by
  rw [Metric.mem_ball, dist_eq_norm] at hx hy
  constructor
  · have hdiff : x - poincareChainPt x₀ r N 0 x y = (8 * r)⁻¹ • (x - x₀) := by
      dsimp only [poincareChainPt]
      simp only [Nat.cast_zero, zero_div, sub_zero, mul_one, mul_zero, zero_smul, add_zero,
        sub_smul, one_smul]
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    calc (8 * r)⁻¹ * ‖x - x₀‖ < (8 * r)⁻¹ * r :=
          mul_lt_mul_of_pos_left hx (inv_pos.mpr (by linarith))
      _ = 1 / 8 := by field_simp [hr.ne']
  · have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
    have hdiff : y - poincareChainPt x₀ r N N x y = (8 * r)⁻¹ • (y - x₀) := by
      dsimp only [poincareChainPt]
      simp only [div_self hNne, sub_self, mul_zero, zero_smul, add_zero, mul_one,
        sub_smul, one_smul]
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
    calc (8 * r)⁻¹ * ‖y - x₀‖ < (8 * r)⁻¹ * r :=
          mul_lt_mul_of_pos_left hy (inv_pos.mpr (by linarith))
      _ = 1 / 8 := by field_simp [hr.ne']

/-- Pointwise bound for a single step $k \in \{0, \dots, N-1\}$ of the ball-average chain. -/
private lemma poincare_chain_step_pt {d : ℕ} {β : ℝ≥0∞} {α L₃ L₄ ρ_h : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ_h κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 1 / 2 < r)
    {N : ℕ} (hN_ge : 8 * r ≤ (N : ℝ)) (hN_ge_two : 2 ≤ N)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ r))
    (hv2 : IntegrableOn (fun x ↦ v x ^ 2) (Metric.ball x₀ r) volume)
    (hsq_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (v q.1 - v q.2) ^ 2) (Metric.ball x₀ r ×ˢ Metric.ball x₀ r) (volume.prod volume))
    {k : ℕ} (hk_lt : k < N) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.ball x₀ r) (hy : y ∈ Metric.ball x₀ r) :
    let V_sm := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
    let avg : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun j a b ↦
      if j = 0 then v a else if j = N then v b
      else V_sm⁻¹ * ∫ z in Metric.ball (poincareChainPt x₀ r N j a b) (1 / 8), v z
    let fE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun u w ↦
      ENNReal.ofReal ((v u - v w) ^ 2 * stableLikeJumpKernel β α ψ κ u w)
    ENNReal.ofReal ((avg k x y - avg (k + 1) x y) ^ 2) ≤
      if k = 0 then ENNReal.ofReal (L₃ / V_sm) * ∫⁻ w in Metric.ball x₀ r, fE x w
      else if k + 1 = N then ENNReal.ofReal (L₃ / V_sm) * ∫⁻ u in Metric.ball x₀ r, fE u y
      else ENNReal.ofReal (L₃ / V_sm ^ 2) *
        ∫⁻ u in Metric.ball x₀ r, ∫⁻ w in Metric.ball x₀ r,
          if dist u (poincareChainPt x₀ r N k x y) < 1 / 8 then fE u w else 0 := by
  intro V_sm avg fE
  have hα₀ := hadm.alpha_pos
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hN_pos : 0 < N := by omega
  have hV_sm : 0 < V_sm := by
    rw [show V_sm = (1 / 8 : ℝ) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      from volume_real_ball_eq d 0 (by norm_num)]
    have := volume_real_unitBall_pos d; positivity
  have hV_ball : ∀ c : EuclideanSpace ℝ (Fin d), volume.real (Metric.ball c (1 / 8)) = V_sm :=
    fun c ↦ by dsimp only [V_sm]; rw [measureReal_def, measureReal_def, Measure.addHaar_ball_center]
  have hfE_meas : Measurable (Function.uncurry fE) :=
    measurable_jumpEnergyIntegrand hadm hv.1
  have hJ_pt : ∀ a b : EuclideanSpace ℝ (Fin d), ‖a - b‖ ≤ 1 →
      (v a - v b) ^ 2 ≤ L₃ * ((v a - v b) ^ 2 * stableLikeJumpKernel β α ψ κ a b) := by
    intro a b hle
    by_cases hab : a = b
    · simp [hab]
    · have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
      have hJ := stableLikeJumpKernel_ge_inv_of_dist_le_one hα₀
        hadm.hasTemperingProfile hκ hpos hle
      have h1 : 1 ≤ L₃ * stableLikeJumpKernel β α ψ κ a b := by
        have := mul_le_mul_of_nonneg_left hJ hL₃.le
        rwa [mul_inv_cancel₀ hL₃.ne'] at this
      nlinarith [sq_nonneg (v a - v b)]
  by_cases hk0 : k = 0
  · subst hk0
    have h1neN : (1 : ℕ) ≠ N := by omega
    simp only [↓reduceIte, avg, zero_add, Nat.one_ne_zero, h1neN]
    have hsub1 := poincareChainPt_ball_subset x₀ hr hN_pos (by omega : 1 ≤ N) hx hy
    have hsq1 := sq_sub_avg_le_avg_sq (A := Metric.ball (poincareChainPt x₀ r N 1 x y) (1 / 8))
      Metric.isBounded_ball.measure_lt_top.ne (by rw [hV_ball]; exact hV_sm)
      hv.1 (hv2.mono_set hsub1) (v x)
    rw [hV_ball] at hsq1
    have hpt1 : ∀ w ∈ Metric.ball (poincareChainPt x₀ r N 1 x y) (1 / 8),
        (v x - v w) ^ 2 ≤ L₃ * ((v x - v w) ^ 2 * stableLikeJumpKernel β α ψ κ x w) := by
      intro w hw
      refine hJ_pt x w ?_
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have h1 := (poincareChainPt_endpoints x₀ (by linarith) hN_pos hx hy).1
      have h2 := poincareChainPt_step_lt x₀ hr hN_ge 0 hx hy
      have htri : x - w = (x - poincareChainPt x₀ r N 0 x y) -
          (poincareChainPt x₀ r N 1 x y - poincareChainPt x₀ r N 0 x y) -
          (w - poincareChainPt x₀ r N 1 x y) := by abel
      rw [htri]
      have ha := norm_sub_le ((x - poincareChainPt x₀ r N 0 x y) -
        (poincareChainPt x₀ r N 1 x y - poincareChainPt x₀ r N 0 x y))
        (w - poincareChainPt x₀ r N 1 x y)
      have hb := norm_sub_le (x - poincareChainPt x₀ r N 0 x y)
        (poincareChainPt x₀ r N 1 x y - poincareChainPt x₀ r N 0 x y)
      linarith
    calc ENNReal.ofReal ((v x - V_sm⁻¹ *
            ∫ z in Metric.ball (poincareChainPt x₀ r N 1 x y) (1 / 8), v z) ^ 2)
        ≤ ENNReal.ofReal (V_sm⁻¹ *
            ∫ w in Metric.ball (poincareChainPt x₀ r N 1 x y) (1 / 8), (v x - v w) ^ 2) :=
          ENNReal.ofReal_le_ofReal hsq1
      _ = ENNReal.ofReal V_sm⁻¹ * ENNReal.ofReal
            (∫ w in Metric.ball (poincareChainPt x₀ r N 1 x y) (1 / 8), (v x - v w) ^ 2) :=
          ENNReal.ofReal_mul (inv_nonneg.mpr hV_sm.le)
      _ ≤ ENNReal.ofReal V_sm⁻¹ *
            ∫⁻ w in Metric.ball (poincareChainPt x₀ r N 1 x y) (1 / 8),
              ENNReal.ofReal ((v x - v w) ^ 2) := by
          gcongr
          exact (ofReal_integral_eq_lintegral_ofReal
            (integrableOn_sub_sq Metric.isBounded_ball.measure_lt_top.ne hv.1
              (hv2.mono_set hsub1) _)
            (ae_of_all _ fun _ ↦ sq_nonneg _)).le
      _ ≤ ENNReal.ofReal V_sm⁻¹ *
            ∫⁻ w in Metric.ball (poincareChainPt x₀ r N 1 x y) (1 / 8),
              ENNReal.ofReal L₃ * fE x w := by
          have h := setLIntegral_mono' (μ := volume) Metric.isOpen_ball.measurableSet fun w hw ↦
            (ENNReal.ofReal_le_ofReal (hpt1 w hw)).trans_eq (ENNReal.ofReal_mul hL₃.le)
          gcongr
      _ = ENNReal.ofReal (L₃ / V_sm) *
            ∫⁻ w in Metric.ball (poincareChainPt x₀ r N 1 x y) (1 / 8), fE x w := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr hV_sm.le),
            show V_sm⁻¹ * L₃ = L₃ / V_sm by ring]
      _ ≤ ENNReal.ofReal (L₃ / V_sm) * ∫⁻ w in Metric.ball x₀ r, fE x w := by
          have h := lintegral_mono_set (μ := volume) (f := fun w ↦ fE x w) hsub1; gcongr
  · by_cases hkN : k + 1 = N
    · have hk_neN : k ≠ N := by omega
      simp only [hk0, hkN, hk_neN, hN_pos.ne', ↓reduceIte, avg]
      have hsubk := poincareChainPt_ball_subset x₀ hr hN_pos (by omega : k ≤ N) hx hy
      have hsqk := sq_sub_avg_le_avg_sq (A := Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8))
        Metric.isBounded_ball.measure_lt_top.ne (by rw [hV_ball]; exact hV_sm)
        hv.1 (hv2.mono_set hsubk) (v y)
      rw [hV_ball] at hsqk
      have hrev : (V_sm⁻¹ * (∫ z in Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8), v z) -
          v y) ^ 2 = (v y - V_sm⁻¹ *
          ∫ z in Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8), v z) ^ 2 := by ring
      rw [hrev]
      have hptk : ∀ u ∈ Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8),
          (v y - v u) ^ 2 ≤ L₃ * ((v u - v y) ^ 2 * stableLikeJumpKernel β α ψ κ u y) := by
        intro u hu
        rw [show (v y - v u) ^ 2 = (v u - v y) ^ 2 by ring]
        refine hJ_pt u y ?_
        rw [Metric.mem_ball, dist_eq_norm] at hu
        have h1 := (poincareChainPt_endpoints x₀ (by linarith) hN_pos hx hy).2
        have h2 := poincareChainPt_step_lt x₀ hr hN_ge k hx hy
        rw [hkN] at h2
        have htri : u - y = (u - poincareChainPt x₀ r N k x y) -
            (poincareChainPt x₀ r N N x y - poincareChainPt x₀ r N k x y) -
            (y - poincareChainPt x₀ r N N x y) := by abel
        rw [htri]
        have ha := norm_sub_le ((u - poincareChainPt x₀ r N k x y) -
          (poincareChainPt x₀ r N N x y - poincareChainPt x₀ r N k x y))
          (y - poincareChainPt x₀ r N N x y)
        have hb := norm_sub_le (u - poincareChainPt x₀ r N k x y)
          (poincareChainPt x₀ r N N x y - poincareChainPt x₀ r N k x y)
        linarith
      calc ENNReal.ofReal ((v y - V_sm⁻¹ *
              ∫ z in Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8), v z) ^ 2)
          ≤ ENNReal.ofReal (V_sm⁻¹ *
              ∫ u in Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8), (v y - v u) ^ 2) :=
            ENNReal.ofReal_le_ofReal hsqk
        _ = ENNReal.ofReal V_sm⁻¹ * ENNReal.ofReal
              (∫ u in Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8), (v y - v u) ^ 2) :=
            ENNReal.ofReal_mul (inv_nonneg.mpr hV_sm.le)
        _ ≤ ENNReal.ofReal V_sm⁻¹ *
              ∫⁻ u in Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8),
                ENNReal.ofReal ((v y - v u) ^ 2) := by
            gcongr
            exact (ofReal_integral_eq_lintegral_ofReal
              (integrableOn_sub_sq Metric.isBounded_ball.measure_lt_top.ne hv.1
                (hv2.mono_set hsubk) _)
              (ae_of_all _ fun _ ↦ sq_nonneg _)).le
        _ ≤ ENNReal.ofReal V_sm⁻¹ *
              ∫⁻ u in Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8),
                ENNReal.ofReal L₃ * fE u y := by
            have h := setLIntegral_mono' (μ := volume) Metric.isOpen_ball.measurableSet fun u hu ↦
              (ENNReal.ofReal_le_ofReal (hptk u hu)).trans_eq (ENNReal.ofReal_mul hL₃.le)
            gcongr
        _ = ENNReal.ofReal (L₃ / V_sm) *
              ∫⁻ u in Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8), fE u y := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hV_sm.le),
              show V_sm⁻¹ * L₃ = L₃ / V_sm by ring]
        _ ≤ ENNReal.ofReal (L₃ / V_sm) * ∫⁻ u in Metric.ball x₀ r, fE u y := by
            have h := lintegral_mono_set (μ := volume) (f := fun u ↦ fE u y) hsubk; gcongr
    · have hk_neN : k ≠ N := by omega
      simp only [hk0, hkN, hk_neN, ↓reduceIte, avg, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      have hsub1 := poincareChainPt_ball_subset x₀ hr hN_pos (by omega : k ≤ N) hx hy
      have hsub2 := poincareChainPt_ball_subset x₀ hr hN_pos (by omega : k + 1 ≤ N) hx hy
      have hsq := sq_avg_sub_avg_le_double
        (A := Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8))
        (B := Metric.ball (poincareChainPt x₀ r N (k + 1) x y) (1 / 8))
        Metric.isBounded_ball.measure_lt_top.ne Metric.isBounded_ball.measure_lt_top.ne
        (by rw [hV_ball]; exact hV_sm) (by rw [hV_ball]; exact hV_sm)
        hv.1 (hv2.mono_set hsub1) (hv2.mono_set hsub2)
      rw [hV_ball, hV_ball, ← sq] at hsq
      have hpt_uw : ∀ u ∈ Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8),
          ∀ w ∈ Metric.ball (poincareChainPt x₀ r N (k + 1) x y) (1 / 8),
          (v u - v w) ^ 2 ≤ L₃ * ((v u - v w) ^ 2 * stableLikeJumpKernel β α ψ κ u w) := by
        intro u hu w hw
        refine hJ_pt u w ?_
        rw [Metric.mem_ball, dist_eq_norm] at hu hw
        have hstep := poincareChainPt_step_lt x₀ hr hN_ge k hx hy
        have htri : u - w = (u - poincareChainPt x₀ r N k x y) -
            (poincareChainPt x₀ r N (k + 1) x y - poincareChainPt x₀ r N k x y) -
            (w - poincareChainPt x₀ r N (k + 1) x y) := by abel
        rw [htri]
        have ha := norm_sub_le ((u - poincareChainPt x₀ r N k x y) -
          (poincareChainPt x₀ r N (k + 1) x y - poincareChainPt x₀ r N k x y))
          (w - poincareChainPt x₀ r N (k + 1) x y)
        have hb := norm_sub_le (u - poincareChainPt x₀ r N k x y)
          (poincareChainPt x₀ r N (k + 1) x y - poincareChainPt x₀ r N k x y)
        linarith
      have hint_outer : IntegrableOn
          (fun u ↦ ∫ w in Metric.ball (poincareChainPt x₀ r N (k + 1) x y) (1 / 8), (v u - v w) ^ 2)
          (Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8)) volume := by
        have hprod := hsq_int.mono_set (Set.prod_mono hsub1 hsub2)
        rw [IntegrableOn, ← Measure.prod_restrict] at hprod
        exact hprod.integral_prod_left
      calc ENNReal.ofReal
            (((V_sm⁻¹ * ∫ z in Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8), v z) -
              V_sm⁻¹ * ∫ z in Metric.ball (poincareChainPt x₀ r N (k + 1) x y) (1 / 8), v z) ^ 2)
          ≤ ENNReal.ofReal ((V_sm ^ 2)⁻¹ *
              ∫ u in Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8),
                ∫ w in Metric.ball (poincareChainPt x₀ r N (k + 1) x y) (1 / 8), (v u - v w) ^ 2) :=
            ENNReal.ofReal_le_ofReal hsq
        _ = ENNReal.ofReal (V_sm ^ 2)⁻¹ * ENNReal.ofReal
              (∫ u in Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8),
                ∫ w in Metric.ball (poincareChainPt x₀ r N (k + 1) x y) (1 / 8), (v u - v w) ^ 2) :=
            ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))
        _ ≤ ENNReal.ofReal (V_sm ^ 2)⁻¹ *
              ∫⁻ u in Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8),
                ∫⁻ w in Metric.ball (poincareChainPt x₀ r N (k + 1) x y) (1 / 8),
                  ENNReal.ofReal ((v u - v w) ^ 2) := by
            gcongr
            refine (ofReal_integral_eq_lintegral_ofReal hint_outer
              (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).le.trans
              (lintegral_mono fun u ↦ (ofReal_integral_eq_lintegral_ofReal
                (integrableOn_sub_sq Metric.isBounded_ball.measure_lt_top.ne hv.1
                  (hv2.mono_set hsub2) (v u))
                (ae_of_all _ fun _ ↦ sq_nonneg _)).le)
        _ ≤ ENNReal.ofReal (V_sm ^ 2)⁻¹ *
              ∫⁻ u in Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8),
                ∫⁻ w in Metric.ball (poincareChainPt x₀ r N (k + 1) x y) (1 / 8),
                  ENNReal.ofReal L₃ * fE u w := by
            have h := setLIntegral_mono' (μ := volume) Metric.isOpen_ball.measurableSet fun u hu ↦
              setLIntegral_mono' (μ := volume) Metric.isOpen_ball.measurableSet fun w hw ↦
                (ENNReal.ofReal_le_ofReal (hpt_uw u hu w hw)).trans_eq (ENNReal.ofReal_mul hL₃.le)
            gcongr
        _ = ENNReal.ofReal (L₃ / V_sm ^ 2) *
              ∫⁻ u in Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8),
                ∫⁻ w in Metric.ball (poincareChainPt x₀ r N (k + 1) x y) (1 / 8), fE u w := by
            simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)),
              show (V_sm ^ 2)⁻¹ * L₃ = L₃ / V_sm ^ 2 by ring]
        _ ≤ ENNReal.ofReal (L₃ / V_sm ^ 2) *
              ∫⁻ u in Metric.ball x₀ r, ∫⁻ w in Metric.ball x₀ r,
                if dist u (poincareChainPt x₀ r N k x y) < 1 / 8 then fE u w else 0 := by
            have h : ∫⁻ u in Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8),
                ∫⁻ w in Metric.ball (poincareChainPt x₀ r N (k + 1) x y) (1 / 8), fE u w ≤
                ∫⁻ u in Metric.ball x₀ r, ∫⁻ w in Metric.ball x₀ r,
                  if dist u (poincareChainPt x₀ r N k x y) < 1 / 8 then fE u w else 0 := by
              refine (setLIntegral_mono' Metric.isOpen_ball.measurableSet fun u _ ↦
                lintegral_mono_set hsub2).trans ?_
              rw [← lintegral_indicator Metric.isOpen_ball.measurableSet,
                ← lintegral_indicator Metric.isOpen_ball.measurableSet]
              refine lintegral_mono fun u ↦ ?_
              by_cases hu : u ∈ Metric.ball (poincareChainPt x₀ r N k x y) (1 / 8)
              · have hu_r : u ∈ Metric.ball x₀ r := hsub1 hu
                have hdist : dist u (poincareChainPt x₀ r N k x y) < 1 / 8 := by
                  simpa [Metric.mem_ball] using hu
                simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hu_r, hdist, ↓reduceIte,
                  le_rfl]
              · simp only [Set.indicator_of_notMem hu, zero_le]
            gcongr

/-- Affine preimage bound for the chain indicator integrated over $B(x_0, r) \times B(x_0, r)$. -/
private lemma poincare_chain_ind_bound {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 1 / 2 < r) (N k : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    let V_sm := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
    ∫⁻ x in Metric.ball x₀ r, ∫⁻ y in Metric.ball x₀ r,
      (if dist u (poincareChainPt x₀ r N k x y) < 1 / 8 then (1 : ℝ≥0∞) else 0) ≤
      volume (Metric.ball x₀ r) * ENNReal.ofReal ((8 / 3 : ℝ) ^ d * V_sm) := by
  intro V_sm
  let ρ : ℝ := 1 - (8 * r)⁻¹
  have hρ_lo : 3 / 4 < ρ := by
    have : (8 * r)⁻¹ < 1 / 4 := by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; linarith
    dsimp only [ρ]; linarith
  have hvol_le : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 3)) =
      ENNReal.ofReal ((8 / 3 : ℝ) ^ d * V_sm) := by
    have h1 : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 3)) =
        (1 / 3 : ℝ) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      volume_real_ball_eq d 0 (by norm_num)
    have h2 : V_sm = (1 / 8 : ℝ) ^ d *
        volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      volume_real_ball_eq d 0 (by norm_num)
    rw [← ENNReal.ofReal_toReal (Metric.isBounded_ball.measure_lt_top.ne),
      ← measureReal_def, h1, h2]
    congr 1; rw [← mul_assoc, ← mul_pow]; norm_num
  let ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x y ↦
    if dist u (poincareChainPt x₀ r N k x y) < 1 / 8 then 1 else 0
  have hind_meas : Measurable (Function.uncurry ind) :=
    Measurable.ite
      (isOpen_lt (continuous_const.dist (continuous_poincareChainPt x₀ r N k))
        continuous_const).measurableSet
      measurable_const measurable_const
  change ∫⁻ x in Metric.ball x₀ r, ∫⁻ y in Metric.ball x₀ r, ind x y ≤ _
  by_cases hhalf : (k : ℝ) / (N : ℝ) ≤ 1 / 2
  · have hc_ge : 3 / 8 ≤ ρ * (1 - (k : ℝ) / (N : ℝ)) := by nlinarith
    have hc_pos : 0 < ρ * (1 - (k : ℝ) / (N : ℝ)) := by linarith
    rw [lintegral_lintegral_swap hind_meas.aemeasurable]
    have hinner_x : ∀ y, ∫⁻ x in Metric.ball x₀ r, ind x y ≤
        ENNReal.ofReal ((8 / 3 : ℝ) ^ d * V_sm) := fun y ↦ by
      refine (setLIntegral_le_lintegral (Metric.ball x₀ r) (fun x ↦ ind x y)).trans ?_
      let c := ρ * (1 - (k : ℝ) / (N : ℝ))
      let b := x₀ - c • x₀ + (ρ * ((k : ℝ) / (N : ℝ))) • (y - x₀)
      have hp_eq : ∀ x, poincareChainPt x₀ r N k x y = c • x + b := fun x ↦ by
        dsimp only [poincareChainPt, ρ, c, b]; rw [smul_sub]; abel
      have hind_eq : (fun x ↦ ind x y) =
          Set.indicator {x | dist u (c • x + b) < 1 / 8} (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) := by
        ext x
        by_cases h : dist u (c • x + b) < 1 / 8
        · simp only [ind, hp_eq, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, h, ↓reduceIte]
        · simp only [ind, hp_eq, Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte]
      have hmeas_s :
          MeasurableSet {x : EuclideanSpace ℝ (Fin d) | dist u (c • x + b) < 1 / 8} :=
        (isOpen_lt (continuous_const.dist
          ((continuous_id.const_smul c).add continuous_const)) continuous_const).measurableSet
      rw [hind_eq, lintegral_indicator_one hmeas_s,
        measure_preimage_affine_ball c hc_pos.ne' b u (1 / 8), abs_of_pos hc_pos, ← hvol_le]
      exact measure_mono (Metric.ball_subset_ball (by rw [div_le_iff₀ hc_pos]; linarith))
    calc ∫⁻ y in Metric.ball x₀ r, ∫⁻ x in Metric.ball x₀ r, ind x y
        ≤ ∫⁻ _ in Metric.ball x₀ r, ENNReal.ofReal ((8 / 3 : ℝ) ^ d * V_sm) :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y _ ↦ hinner_x y
      _ = volume (Metric.ball x₀ r) * ENNReal.ofReal ((8 / 3 : ℝ) ^ d * V_sm) := by
          rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
  · push Not at hhalf
    have hc_ge : 3 / 8 ≤ ρ * ((k : ℝ) / (N : ℝ)) := by nlinarith
    have hc_pos : 0 < ρ * ((k : ℝ) / (N : ℝ)) := by linarith
    have hinner_y : ∀ x, ∫⁻ y in Metric.ball x₀ r, ind x y ≤
        ENNReal.ofReal ((8 / 3 : ℝ) ^ d * V_sm) := fun x ↦ by
      refine (setLIntegral_le_lintegral (Metric.ball x₀ r) (fun y ↦ ind x y)).trans ?_
      let c := ρ * ((k : ℝ) / (N : ℝ))
      let b := x₀ + (ρ * (1 - (k : ℝ) / (N : ℝ))) • (x - x₀) - c • x₀
      have hp_eq : ∀ y, poincareChainPt x₀ r N k x y = c • y + b := fun y ↦ by
        dsimp only [poincareChainPt, ρ, c, b]; rw [smul_sub, smul_sub]; abel
      have hind_eq : (fun y ↦ ind x y) =
          Set.indicator {y | dist u (c • y + b) < 1 / 8} (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) := by
        ext y
        by_cases h : dist u (c • y + b) < 1 / 8
        · simp only [ind, hp_eq, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, h, ↓reduceIte]
        · simp only [ind, hp_eq, Set.indicator, Set.mem_ofPred_eq, h, ↓reduceIte]
      have hmeas_s :
          MeasurableSet {y : EuclideanSpace ℝ (Fin d) | dist u (c • y + b) < 1 / 8} :=
        (isOpen_lt (continuous_const.dist
          ((continuous_id.const_smul c).add continuous_const)) continuous_const).measurableSet
      rw [hind_eq, lintegral_indicator_one hmeas_s,
        measure_preimage_affine_ball c hc_pos.ne' b u (1 / 8), abs_of_pos hc_pos, ← hvol_le]
      exact measure_mono (Metric.ball_subset_ball (by rw [div_le_iff₀ hc_pos]; linarith))
    calc ∫⁻ x in Metric.ball x₀ r, ∫⁻ y in Metric.ball x₀ r, ind x y
        ≤ ∫⁻ _ in Metric.ball x₀ r, ENNReal.ofReal ((8 / 3 : ℝ) ^ d * V_sm) :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x _ ↦ hinner_y x
      _ = volume (Metric.ball x₀ r) * ENNReal.ofReal ((8 / 3 : ℝ) ^ d * V_sm) := by
          rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]

/-- Polymorphic Tonelli swap for a triple Lebesgue integral with a factor depending on the
innermost variable. -/
private lemma lintegral_triple_swap {E : Type*} [MeasurableSpace E] {μ : Measure E} [SFinite μ]
    {ind : E → E → E → ℝ≥0∞} {g : E → ℝ≥0∞}
    (hind : Measurable (fun q : (E × E) × E ↦ ind q.1.1 q.1.2 q.2))
    (hg : Measurable g) :
    ∫⁻ x, ∫⁻ y, ∫⁻ u, ind x y u * g u ∂μ ∂μ ∂μ =
      ∫⁻ u, (∫⁻ x, ∫⁻ y, ind x y u ∂μ ∂μ) * g u ∂μ := by
  have h1 : ∀ x, ∫⁻ y, ∫⁻ u, ind x y u * g u ∂μ ∂μ =
      ∫⁻ u, (∫⁻ y, ind x y u ∂μ) * g u ∂μ := fun x ↦ by
    have hm : Measurable (Function.uncurry fun y u ↦ ind x y u * g u) :=
      (hind.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).mul
        (hg.comp measurable_snd)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    refine lintegral_congr fun u ↦ lintegral_mul_const _ ?_
    exact hind.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  simp_rw [h1]
  have hm_ind : Measurable (fun q : (E × E) × E ↦ ind q.1.1 q.2 q.1.2) :=
    hind.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))
  have hm_outer : Measurable (Function.uncurry fun x u ↦ (∫⁻ y, ind x y u ∂μ) * g u) :=
    hm_ind.lintegral_prod_right'.mul (hg.comp measurable_snd)
  rw [lintegral_lintegral_swap hm_outer.aemeasurable]
  refine lintegral_congr fun u ↦ lintegral_mul_const _ ?_
  have hm_xu : Measurable (fun q : E × E ↦ ind q.1 q.2 u) :=
    hind.comp (measurable_id.prodMk measurable_const)
  exact hm_xu.lintegral_prod_right'

/-- Polymorphic double-lintegral interchange with a finite sum over `Finset.range N`. -/
private lemma lintegral_double_finsetSum {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [SFinite μ] {N : ℕ} {g : ℕ → E → E → ℝ≥0∞}
    (hg : ∀ k, Measurable (Function.uncurry (g k))) :
    ∫⁻ x, ∫⁻ y, ∑ k ∈ Finset.range N, g k x y ∂μ ∂μ =
      ∑ k ∈ Finset.range N, ∫⁻ x, ∫⁻ y, g k x y ∂μ ∂μ := by
  have h1 : ∀ x, ∫⁻ y, ∑ k ∈ Finset.range N, g k x y ∂μ =
      ∑ k ∈ Finset.range N, ∫⁻ y, g k x y ∂μ := fun x ↦
    lintegral_finsetSum _ fun k _ ↦ (hg k).comp (measurable_const.prodMk measurable_id)
  simp_rw [h1]
  exact lintegral_finsetSum _ fun k _ ↦ (hg k).lintegral_prod_right'

/-- Integrated bound for a single step $k \in \{0, \dots, N-1\}$ over
$B(x_0, r) \times B(x_0, r)$. -/
private lemma poincare_chain_step_lintegral {d : ℕ} {β : ℝ≥0∞} {α L₃ L₄ ρ_h : ℝ}
    {ψ : ℝ → ℝ} {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ_h κ)
    (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 1 / 2 < r)
    {N : ℕ} (hN_ge : 8 * r ≤ (N : ℝ)) (hN_ge_two : 2 ≤ N)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ r))
    (hv2 : IntegrableOn (fun x ↦ v x ^ 2) (Metric.ball x₀ r) volume)
    (hsq_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (v q.1 - v q.2) ^ 2) (Metric.ball x₀ r ×ˢ Metric.ball x₀ r) (volume.prod volume))
    {k : ℕ} (hk_lt : k < N) :
    let V_sm := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
    let avg : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun j a b ↦
        if j = 0 then v a else if j = N then v b
        else V_sm⁻¹ * ∫ z in Metric.ball (poincareChainPt x₀ r N j a b) (1 / 8), v z
    let fE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun u w ↦
      ENNReal.ofReal ((v u - v w) ^ 2 * stableLikeJumpKernel β α ψ κ u w)
    ∫⁻ x in Metric.ball x₀ r, ∫⁻ y in Metric.ball x₀ r,
      ENNReal.ofReal ((avg k x y - avg (k + 1) x y) ^ 2) ≤
      volume (Metric.ball x₀ r) * ENNReal.ofReal (L₃ * (8 / 3 : ℝ) ^ d / V_sm) *
        ∫⁻ u in Metric.ball x₀ r, ∫⁻ w in Metric.ball x₀ r, fE u w := by
  intro V_sm avg fE
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hV_sm : 0 < V_sm := by
    rw [show V_sm = (1 / 8 : ℝ) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      from volume_real_ball_eq d 0 (by norm_num)]
    have := volume_real_unitBall_pos d; positivity
  have hfE_meas : Measurable (Function.uncurry fE) :=
    measurable_jumpEnergyIntegrand hadm hv.1
  have hstep1 : ∫⁻ x in Metric.ball x₀ r, ∫⁻ y in Metric.ball x₀ r,
      ENNReal.ofReal ((avg k x y - avg (k + 1) x y) ^ 2) ≤
      ∫⁻ x in Metric.ball x₀ r, ∫⁻ y in Metric.ball x₀ r,
        (if k = 0 then ENNReal.ofReal (L₃ / V_sm) * ∫⁻ w in Metric.ball x₀ r, fE x w
        else if k + 1 = N then ENNReal.ofReal (L₃ / V_sm) * ∫⁻ u in Metric.ball x₀ r, fE u y
        else ENNReal.ofReal (L₃ / V_sm ^ 2) *
          ∫⁻ u in Metric.ball x₀ r, ∫⁻ w in Metric.ball x₀ r,
            if dist u (poincareChainPt x₀ r N k x y) < 1 / 8 then fE u w else 0) :=
    setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x hx ↦
      setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy ↦
        poincare_chain_step_pt hadm hκ x₀ hr hN_ge hN_ge_two hv hv2 hsq_int hk_lt hx hy
  refine hstep1.trans ?_
  have hpow_ge : (1 : ℝ) ≤ (8 / 3 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  have hle_c : ENNReal.ofReal (L₃ / V_sm) ≤ ENNReal.ofReal (L₃ * (8 / 3 : ℝ) ^ d / V_sm) :=
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hL₃.le hpow_ge) hV_sm.le)
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte, lintegral_const, Measure.restrict_apply_univ]
    rw [lintegral_mul_const' _ _ Metric.isBounded_ball.measure_lt_top.ne,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (L₃ / V_sm) *
          (∫⁻ u in Metric.ball x₀ r, ∫⁻ w in Metric.ball x₀ r, fE u w) *
          volume (Metric.ball x₀ r)
        = volume (Metric.ball x₀ r) * ENNReal.ofReal (L₃ / V_sm) *
            ∫⁻ u in Metric.ball x₀ r, ∫⁻ w in Metric.ball x₀ r, fE u w := by ring
      _ ≤ volume (Metric.ball x₀ r) * ENNReal.ofReal (L₃ * (8 / 3 : ℝ) ^ d / V_sm) *
            ∫⁻ u in Metric.ball x₀ r, ∫⁻ w in Metric.ball x₀ r, fE u w := by gcongr
  · by_cases hkN : k + 1 = N
    · simp only [hk0, hkN, ↓reduceIte, lintegral_const, Measure.restrict_apply_univ]
      have hfE_swap : Measurable (Function.uncurry fun y u ↦ fE u y) :=
        hfE_meas.comp measurable_swap
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_lintegral_swap hfE_swap.aemeasurable]
      calc ENNReal.ofReal (L₃ / V_sm) *
            (∫⁻ u in Metric.ball x₀ r, ∫⁻ w in Metric.ball x₀ r, fE u w) *
            volume (Metric.ball x₀ r)
          = volume (Metric.ball x₀ r) * ENNReal.ofReal (L₃ / V_sm) *
              ∫⁻ u in Metric.ball x₀ r, ∫⁻ w in Metric.ball x₀ r, fE u w := by ring
        _ ≤ volume (Metric.ball x₀ r) * ENNReal.ofReal (L₃ * (8 / 3 : ℝ) ^ d / V_sm) *
              ∫⁻ u in Metric.ball x₀ r, ∫⁻ w in Metric.ball x₀ r, fE u w := by gcongr
    · simp only [hk0, hkN, ↓reduceIte]
      let ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x y u ↦
        if dist u (poincareChainPt x₀ r N k x y) < 1 / 8 then 1 else 0
      have hind_meas : Measurable (fun q : (EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ ind q.1.1 q.1.2 q.2) :=
        Measurable.ite
          (isOpen_lt (continuous_snd.dist
            ((continuous_poincareChainPt x₀ r N k).comp continuous_fst))
            continuous_const).measurableSet
          measurable_const measurable_const
      have hrewrite : ∀ x y, ∫⁻ u in Metric.ball x₀ r, ∫⁻ w in Metric.ball x₀ r,
          (if dist u (poincareChainPt x₀ r N k x y) < 1 / 8 then fE u w else 0) =
          ∫⁻ u in Metric.ball x₀ r, ind x y u * ∫⁻ w in Metric.ball x₀ r, fE u w :=
        fun x y ↦ lintegral_congr fun u ↦ by
          dsimp only [ind]
          by_cases h : dist u (poincareChainPt x₀ r N k x y) < 1 / 8
          · simp only [h, ↓reduceIte, one_mul]
          · simp only [h, ↓reduceIte, zero_mul, lintegral_zero]
      simp_rw [hrewrite, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hg_meas : Measurable (fun u ↦ ∫⁻ w in Metric.ball x₀ r, fE u w) :=
        hfE_meas.lintegral_prod_right'
      rw [lintegral_triple_swap (μ := volume.restrict (Metric.ball x₀ r)) hind_meas hg_meas]
      have hprod_eq : ENNReal.ofReal (L₃ / V_sm ^ 2) * ENNReal.ofReal ((8 / 3 : ℝ) ^ d * V_sm) =
          ENNReal.ofReal (L₃ * (8 / 3 : ℝ) ^ d / V_sm) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hV_sm.ne']
      calc ENNReal.ofReal (L₃ / V_sm ^ 2) *
            ∫⁻ u in Metric.ball x₀ r,
              (∫⁻ x in Metric.ball x₀ r, ∫⁻ y in Metric.ball x₀ r, ind x y u) *
                ∫⁻ w in Metric.ball x₀ r, fE u w
          ≤ ENNReal.ofReal (L₃ / V_sm ^ 2) *
              ∫⁻ u in Metric.ball x₀ r,
                (volume (Metric.ball x₀ r) * ENNReal.ofReal ((8 / 3 : ℝ) ^ d * V_sm)) *
                  ∫⁻ w in Metric.ball x₀ r, fE u w := by
            gcongr with u; exact poincare_chain_ind_bound x₀ hr N k u
        _ = ENNReal.ofReal (L₃ / V_sm ^ 2) *
              (volume (Metric.ball x₀ r) * ENNReal.ofReal ((8 / 3 : ℝ) ^ d * V_sm) *
                ∫⁻ u in Metric.ball x₀ r, ∫⁻ w in Metric.ball x₀ r, fE u w) := by
            rw [lintegral_const_mul' _ _
              (ENNReal.mul_ne_top Metric.isBounded_ball.measure_lt_top.ne ENNReal.ofReal_ne_top)]
        _ = volume (Metric.ball x₀ r) *
              (ENNReal.ofReal (L₃ / V_sm ^ 2) * ENNReal.ofReal ((8 / 3 : ℝ) ^ d * V_sm)) *
              ∫⁻ u in Metric.ball x₀ r, ∫⁻ w in Metric.ball x₀ r, fE u w := by ring
        _ = volume (Metric.ball x₀ r) * ENNReal.ofReal (L₃ * (8 / 3 : ℝ) ^ d / V_sm) *
              ∫⁻ u in Metric.ball x₀ r, ∫⁻ w in Metric.ball x₀ r, fE u w := by
            rw [hprod_eq]

private lemma measurable_poincareChain_avg {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (r : ℝ) {N : ℕ} (hN_pos : 0 < N) {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv : Measurable v)
    (k : ℕ) :
    let V_sm := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
    Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      if k = 0 then v q.1 else if k = N then v q.2
      else V_sm⁻¹ * ∫ z in Metric.ball (poincareChainPt x₀ r N k q.1 q.2) (1 / 8), v z) := by
  intro V_sm
  by_cases hk0 : k = 0
  · simp only [hk0, ↓reduceIte]; exact hv.comp measurable_fst
  · by_cases hkN : k = N
    · simp only [hkN, hN_pos.ne', ↓reduceIte]; exact hv.comp measurable_snd
    · simp only [hk0, hkN, ↓reduceIte]
      refine measurable_const.mul ?_
      have hconv : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ∫ z in Metric.ball (poincareChainPt x₀ r N k q.1 q.2) (1 / 8), v z) =
          fun q ↦ ∫ z,
            (if dist z (poincareChainPt x₀ r N k q.1 q.2) < 1 / 8 then v z else 0) := by
        ext q; rw [← integral_indicator Metric.isOpen_ball.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        by_cases hz : dist z (poincareChainPt x₀ r N k q.1 q.2) < 1 / 8
        · simp only [Set.indicator, Metric.mem_ball, hz, ↓reduceIte]
        · simp only [Set.indicator, Metric.mem_ball, hz, ↓reduceIte]
      rw [hconv]
      have hset : MeasurableSet {q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) |
          dist q.2 (poincareChainPt x₀ r N k q.1.1 q.1.2) < 1 / 8} :=
        (isOpen_lt (continuous_snd.dist
          ((continuous_poincareChainPt x₀ r N k).comp continuous_fst))
          continuous_const).measurableSet
      exact (Measurable.ite hset (hv.comp measurable_snd)
        measurable_const).stronglyMeasurable.integral_prod_right.measurable

/-- Large-radius ($r > 1/2$, $\beta \neq 0$) local ball Poincaré inequality via the pulled-in
chain of radius-$1/8$ ball averages. -/
private lemma ball_poincare_large_radius {d : ℕ} {β : ℝ≥0∞} {α L₃ L₄ ρ_h : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ)
    (hκ : IsEllipticHolderJumpCoeff α L₃ L₄ ρ_h κ)
    (hβ0 : β ≠ 0) (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 1 / 2 < r)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : v ∈ nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ r))
    (hv2 : IntegrableOn (fun x ↦ v x ^ 2) (Metric.ball x₀ r) volume) :
    let V_sm := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
    ∫ x in Metric.ball x₀ r,
      (v x - (volume.real (Metric.ball x₀ r))⁻¹ * ∫ y in Metric.ball x₀ r, v y) ^ 2 ≤
      (50 * L₃ * (8 / 3 : ℝ) ^ d / V_sm) * stableLikeScale β α r *
        nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ r) v v := by
  intro V_sm
  have hL₃ : 0 < L₃ := hκ.L₃_pos
  have hr0 : 0 < r := by linarith
  have hV_sm : 0 < V_sm := by
    rw [show V_sm = (1 / 8 : ℝ) ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
      from volume_real_ball_eq d 0 (by norm_num)]
    have := volume_real_unitBall_pos d; positivity
  have hB_fin : volume (Metric.ball x₀ r) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hB_pos : 0 < volume.real (Metric.ball x₀ r) := by
    rw [volume_real_ball_eq d x₀ hr0]; have := volume_real_unitBall_pos d; positivity
  obtain ⟨hsq_int, hvar⟩ := integral_sq_sub_avg_eq_double hB_fin hB_pos hv.1 hv2
  rw [hvar]
  let N : ℕ := Nat.ceil (8 * r)
  have hN_ge : 8 * r ≤ (N : ℝ) := Nat.le_ceil (8 * r)
  have hN_lt : (N : ℝ) < 10 * r := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 * r by linarith); linarith
  have hN_pos : 0 < N := Nat.cast_pos (α := ℝ).mp (by linarith)
  have hN_ge_two : 2 ≤ N := by
    have : (4 : ℕ) < N :=
      Nat.cast_lt (α := ℝ).mp (by simpa using (by linarith : (4 : ℝ) < (N : ℝ)))
    omega
  let avg : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j a b ↦
      if j = 0 then v a else if j = N then v b
      else V_sm⁻¹ * ∫ z in Metric.ball (poincareChainPt x₀ r N j a b) (1 / 8), v z
  let fE : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun u w ↦
    ENNReal.ofReal ((v u - v w) ^ 2 * stableLikeJumpKernel β α ψ κ u w)
  have hfE_meas : Measurable (Function.uncurry fE) :=
    measurable_jumpEnergyIntegrand hadm hv.1
  have hmeas_term : ∀ k, Measurable (Function.uncurry fun x y ↦
      ENNReal.ofReal ((avg k x y - avg (k + 1) x y) ^ 2)) := fun k ↦
    ENNReal.measurable_ofReal.comp
      (((measurable_poincareChain_avg x₀ r hN_pos hv.1 k).sub
        (measurable_poincareChain_avg x₀ r hN_pos hv.1 (k + 1))).pow_const 2)
  have htelescope : ∀ x y, ENNReal.ofReal ((v x - v y) ^ 2) ≤ ENNReal.ofReal (N : ℝ) *
      ∑ k ∈ Finset.range N, ENNReal.ofReal ((avg k x y - avg (k + 1) x y) ^ 2) := fun x y ↦ by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsum : ∑ k ∈ Finset.range N, (avg k x y - avg (k + 1) x y) = v x - v y := by
      have h := Finset.sum_range_sub' (fun k ↦ avg k x y) N
      have h0 : avg 0 x y = v x := by simp [avg]
      have hN : avg N x y = v y := by simp [avg, hN_pos.ne']
      rwa [h0, hN] at h
    rw [← hsum]
    simpa only [Finset.card_range] using
      sq_sum_le_card_mul_sum_sq (Finset.range N) (fun k ↦ avg k x y - avg (k + 1) x y)
  have hint_x : IntegrableOn (fun x ↦ ∫ y in Metric.ball x₀ r, (v x - v y) ^ 2)
      (Metric.ball x₀ r) volume := by
    have h := hsq_int; rw [IntegrableOn, ← Measure.prod_restrict] at h; exact h.integral_prod_left
  have hlhs_le : ENNReal.ofReal
        (∫ x in Metric.ball x₀ r, ∫ y in Metric.ball x₀ r, (v x - v y) ^ 2) ≤
      ENNReal.ofReal ((N : ℝ) ^ 2) * volume (Metric.ball x₀ r) *
        ENNReal.ofReal (L₃ * (8 / 3 : ℝ) ^ d / V_sm) *
        ∫⁻ u in Metric.ball x₀ r, ∫⁻ w in Metric.ball x₀ r, fE u w := by
    calc ENNReal.ofReal (∫ x in Metric.ball x₀ r, ∫ y in Metric.ball x₀ r, (v x - v y) ^ 2)
        ≤ ∫⁻ x in Metric.ball x₀ r, ∫⁻ y in Metric.ball x₀ r,
            ENNReal.ofReal ((v x - v y) ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hint_x
            (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).le.trans
            (lintegral_mono fun x ↦ (ofReal_integral_eq_lintegral_ofReal
              (integrableOn_sub_sq hB_fin hv.1 hv2 (v x))
              (ae_of_all _ fun _ ↦ sq_nonneg _)).le)
      _ ≤ ∫⁻ x in Metric.ball x₀ r, ∫⁻ y in Metric.ball x₀ r,
            ENNReal.ofReal (N : ℝ) * ∑ k ∈ Finset.range N,
              ENNReal.ofReal ((avg k x y - avg (k + 1) x y) ^ 2) :=
          lintegral_mono fun x ↦ lintegral_mono fun y ↦ htelescope x y
      _ = ENNReal.ofReal (N : ℝ) * ∑ k ∈ Finset.range N,
            ∫⁻ x in Metric.ball x₀ r, ∫⁻ y in Metric.ball x₀ r,
              ENNReal.ofReal ((avg k x y - avg (k + 1) x y) ^ 2) := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          exact lintegral_double_finsetSum (μ := volume.restrict (Metric.ball x₀ r))
            (g := fun k x y ↦ ENNReal.ofReal ((avg k x y - avg (k + 1) x y) ^ 2)) hmeas_term
      _ ≤ ENNReal.ofReal (N : ℝ) * ∑ _k ∈ Finset.range N,
            (volume (Metric.ball x₀ r) * ENNReal.ofReal (L₃ * (8 / 3 : ℝ) ^ d / V_sm) *
              ∫⁻ u in Metric.ball x₀ r, ∫⁻ w in Metric.ball x₀ r, fE u w) := by
          gcongr with k hk
          exact poincare_chain_step_lintegral hadm hκ x₀ hr hN_ge hN_ge_two hv hv2 hsq_int
            (Finset.mem_range.mp hk)
      _ = ENNReal.ofReal ((N : ℝ) ^ 2) * volume (Metric.ball x₀ r) *
            ENNReal.ofReal (L₃ * (8 / 3 : ℝ) ^ d / V_sm) *
            ∫⁻ u in Metric.ball x₀ r, ∫⁻ w in Metric.ball x₀ r, fE u w := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            sq, ENNReal.ofReal_mul (Nat.cast_nonneg N)]
          ring
  have hE_eq_lint : ∫⁻ u in Metric.ball x₀ r, ∫⁻ w in Metric.ball x₀ r, fE u w =
      ENNReal.ofReal (nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ r) v v) := by
    rw [nonlocalEuclideanDirichletForm_eq_integral_prod hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff hv hv, ← Measure.prod_restrict]
    have hprod_eq : ∫⁻ u in Metric.ball x₀ r, ∫⁻ w in Metric.ball x₀ r, fE u w =
        ∫⁻ q, Function.uncurry fE q ∂((volume.restrict (Metric.ball x₀ r)).prod
          (volume.restrict (Metric.ball x₀ r))) :=
      (lintegral_prod (Function.uncurry fE) hfE_meas.aemeasurable).symm
    rw [hprod_eq]
    have hEq_fn : (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (v q.1 - v q.2) * (v q.1 - v q.2) * stableLikeJumpKernel β α ψ κ q.1 q.2) =
        fun q ↦ (v q.1 - v q.2) ^ 2 * stableLikeJumpKernel β α ψ κ q.1 q.2 := by ext q; ring
    rw [hEq_fn]
    exact (ofReal_integral_eq_lintegral_ofReal (by rw [Measure.prod_restrict]; exact hv.2)
      (ae_of_all _ fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        mul_nonneg (sq_nonneg _) (stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
          hadm.hasEllipticHolderJumpCoeff q.1 q.2))).symm
  have hE_nn := nonlocalEuclideanDirichletForm_self_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff (Metric.ball x₀ r) v
  rw [hE_eq_lint, show volume (Metric.ball x₀ r) = ENNReal.ofReal (volume.real (Metric.ball x₀ r))
    by rw [measureReal_def, ENNReal.ofReal_toReal hB_fin],
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlhs_le
  have hreal : (2 * volume.real (Metric.ball x₀ r))⁻¹ *
        ∫ x in Metric.ball x₀ r, ∫ y in Metric.ball x₀ r, (v x - v y) ^ 2 ≤
      ((N : ℝ) ^ 2 / 2) * (L₃ * (8 / 3 : ℝ) ^ d / V_sm) *
        nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ r) v v := by
    refine (mul_le_mul_of_nonneg_left hlhs_le (by positivity)).trans_eq ?_
    field_simp [hB_pos.ne']
  have hN2 : (N : ℝ) ^ 2 / 2 ≤ 50 * r ^ 2 := by nlinarith
  have hr2_sc := sq_le_stableLikeScale_of_ne_zero hβ0 hadm.alpha_lt_two hr0
  calc (2 * volume.real (Metric.ball x₀ r))⁻¹ *
          ∫ x in Metric.ball x₀ r, ∫ y in Metric.ball x₀ r, (v x - v y) ^ 2
      ≤ ((N : ℝ) ^ 2 / 2) * (L₃ * (8 / 3 : ℝ) ^ d / V_sm) *
          nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ r) v v := hreal
    _ ≤ (50 * r ^ 2) * (L₃ * (8 / 3 : ℝ) ^ d / V_sm) *
          nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ r) v v := by gcongr
    _ = (50 * L₃ * (8 / 3 : ℝ) ^ d / V_sm) * r ^ 2 *
          nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ r) v v := by ring
    _ ≤ (50 * L₃ * (8 / 3 : ℝ) ^ d / V_sm) * stableLikeScale β α r *
          nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ r) v v := by gcongr

/-- **Scale-invariant local ball Poincaré inequality**: for every admissible jump kernel,
there exists $C_P > 0$ such that for every ball $B(x_0, r)$ ($r > 0$) and every
$v \in \mathcal{F}(B(x_0, r)) \cap L^2(B(x_0, r))$,
$\int_{B(x_0, r)} (v - \bar{v}_{B(x_0, r)})^2 \le C_P\,\Phi_{\beta, \alpha}(r)\,
\mathcal{E}_{B(x_0, r)}(v, v)$. -/
theorem exists_ball_poincare {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hadm : IsAdmissibleJumpKernel β α ψ κ) :
    ∃ C_P > 0, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      ∀ {v : EuclideanSpace ℝ (Fin d) → ℝ},
        v ∈ nonlocalEuclideanDirichletDomain β α ψ κ (Metric.ball x₀ r) →
        IntegrableOn (fun x ↦ v x ^ 2) (Metric.ball x₀ r) volume →
        ∫ x in Metric.ball x₀ r,
          (v x - (volume.real (Metric.ball x₀ r))⁻¹ * ∫ y in Metric.ball x₀ r, v y) ^ 2 ≤
          C_P * stableLikeScale β α r *
            nonlocalEuclideanDirichletForm β α ψ κ (Metric.ball x₀ r) v v := by
  let V₁ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV₁ : 0 < V₁ := volume_real_unitBall_pos d
  by_cases hβ0 : β = 0
  · subst hβ0
    obtain ⟨c₀, hc₀, hlow⟩ := exists_stableLikeJumpKernel_global_lower_zero hadm
    refine ⟨(2 * c₀ * V₁)⁻¹ * (2 : ℝ) ^ ((d : ℝ) + α), by positivity, fun x₀ {r} hr {v} hv hv2 ↦ ?_⟩
    have hsc : stableLikeScale 0 α r = r ^ α := by
      simp [stableLikeScale_def, stableLikeAsymptoticScale_def, not_le.mpr hr]
    rw [hsc]
    exact ball_poincare_direct hadm hc₀ x₀ hr (fun x _ y _ hxy ↦ hlow x y hxy) hv hv2
  · obtain ⟨L₃, L₄, ρ_h, hκ⟩ := hadm.hasEllipticHolderJumpCoeff
    have hL₃ : 0 < L₃ := hκ.L₃_pos
    let V_sm := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 8))
    have hV_sm : 0 < V_sm := by
      rw [show V_sm = (1 / 8 : ℝ) ^ d * V₁ from volume_real_ball_eq d 0 (by norm_num)]; positivity
    let C_small := (2 * L₃⁻¹ * V₁)⁻¹ * (2 : ℝ) ^ ((d : ℝ) + α)
    let C_large := 50 * L₃ * (8 / 3 : ℝ) ^ d / V_sm
    refine ⟨max C_small C_large, lt_of_lt_of_le (by positivity) (le_max_left _ _),
      fun x₀ {r} hr {v} hv hv2 ↦ ?_⟩
    have hE_nn := nonlocalEuclideanDirichletForm_self_nonneg hadm.hasTemperingProfile
      hadm.hasEllipticHolderJumpCoeff (Metric.ball x₀ r) v
    have hsc_nn : 0 ≤ stableLikeScale β α r := stableLikeScale_nonneg β α r
    by_cases hr_half : r ≤ 1 / 2
    · have hsc : stableLikeScale β α r = r ^ α := by
        simp [stableLikeScale_def, not_le.mpr hr, (by linarith : r ≤ 1)]
      have hlow : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, x ≠ y →
          L₃⁻¹ * ‖x - y‖ ^ (-(d : ℝ) - α) ≤ stableLikeJumpKernel β α ψ κ x y := by
        intro x hx y hy hxy
        rw [Metric.mem_ball, dist_eq_norm] at hx hy
        have hle : ‖x - y‖ ≤ 1 := by
          have : x - y = (x - x₀) - (y - x₀) := by abel
          rw [this]; linarith [norm_sub_le (x - x₀) (y - x₀)]
        exact stableLikeJumpKernel_ge_of_dist_le_one hadm.hasTemperingProfile hκ
          (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) hle
      have h1 := ball_poincare_direct hadm (inv_pos.mpr hL₃) x₀ hr hlow hv hv2
      rw [← hsc] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C_small C_large) hsc_nn) hE_nn)
    · push Not at hr_half
      have h1 := ball_poincare_large_radius hadm hκ hβ0 x₀ hr_half hv hv2
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C_small C_large) hsc_nn) hE_nn)

end BallPoincare

end ProbabilityTheory
