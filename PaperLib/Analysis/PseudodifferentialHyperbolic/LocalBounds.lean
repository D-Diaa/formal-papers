module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.QuadraticFactor

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local Symbol Models and Lower Bounds (Cases 0, 1, and 2)

This module builds the unified local symbol models `a_x` and their semiclassical Weyl lower
bounds for all three regimes of the Fefferman–Phong trichotomy at a basepoint `z₀` with scale
`ρ₀ = fpScale a (fpScaleBound M) z₀`:

* **Cutoff helpers** (`quadTau_add_symbol`, `quadTau_sub_symbol`, `quadTau_const_mul_symbol`,
  `quadTau_sub_left`, `quadTau_sub_right`, `exists_cutoff_model_deriv_bounds`): linearity of
  `quadTau` and `weylProdLeft`/`weylProdRight`, plus uniform derivative bounds for the shifted
  localized symbol `c + χ (ρ₀⁻¹ • (z - z₀)) * (a z - c)`.
* **Case 0** (`exists_local_case0_model`): bounded-scale regime `ρ₀ ≤ R₀`, bounded via
  `exists_bound_quadTau_S00`.
* **Case 1** (`exists_local_case1_model`): large-scale elliptic regime `ρ₀ ≥ R₁`,
  `a z₀ ≥ fpDelta0 * M_sc * ρ₀⁴`, bounded via `exists_antiWick_order4_lowerBound`.
* **Case 2** (`exists_local_case2_model`): large-scale nondegenerate Hessian regime `ρ₀ ≥ R₂`,
  `a z₀ < fpDelta0 * M_sc * ρ₀⁴`, `‖D² a z₀‖ ≥ fpDelta2 * M_sc * ρ₀²`, bounded via the
  dimension-reduction induction hypothesis (`quadHalf_of_indep_snd_zero`), the order-2 Anti-Wick
  bound (`exists_antiWick_order2_lowerBound`), and the Weyl commutator remainders.
-/

open scoped ContDiff RealInnerProductSpace FourierTransform SchwartzMap
open MeasureTheory Metric Real

public section

namespace TauCeti.Symbol

/-! ### Section 1: Linearity of `quadTau` / Weyl Products and Cutoff Derivative Bounds -/

section Helpers

theorem quadTau_add_symbol {n : ℕ} (τ : ℝ)
    {f g : CoordinateSpace (n + n) → ℂ} {Cf Cg : ℝ} {Mf Mg : ℕ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf_bd : ∀ z, ‖f z‖ ≤ Cf * (1 + ‖z‖) ^ Mf) (hg_bd : ∀ z, ‖g z‖ ≤ Cg * (1 + ‖z‖) ^ Mg)
    (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau τ (fun z ↦ f z + g z) u v = quadTau τ f u v + quadTau τ g u v := by
  rw [quadTau_def, quadTau_def, quadTau_def]
  have h1 := integrable_mul_wignerTau_of_poly τ u v hf_meas hf_bd
  have h2 := integrable_mul_wignerTau_of_poly τ u v hg_meas hg_bd
  have heq : (fun z ↦ (f z + g z) * wignerTau τ u v z) =
      fun z ↦ f z * wignerTau τ u v z + g z * wignerTau τ u v z := by
    funext z; ring
  rw [heq, integral_add h1 h2]

theorem quadTau_sub_symbol {n : ℕ} (τ : ℝ)
    {f g : CoordinateSpace (n + n) → ℂ} {Cf Cg : ℝ} {Mf Mg : ℕ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hf_bd : ∀ z, ‖f z‖ ≤ Cf * (1 + ‖z‖) ^ Mf) (hg_bd : ∀ z, ‖g z‖ ≤ Cg * (1 + ‖z‖) ^ Mg)
    (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau τ (fun z ↦ f z - g z) u v = quadTau τ f u v - quadTau τ g u v := by
  rw [quadTau_def, quadTau_def, quadTau_def]
  have h1 := integrable_mul_wignerTau_of_poly τ u v hf_meas hf_bd
  have h2 := integrable_mul_wignerTau_of_poly τ u v hg_meas hg_bd
  have heq : (fun z ↦ (f z - g z) * wignerTau τ u v z) =
      fun z ↦ f z * wignerTau τ u v z - g z * wignerTau τ u v z := by
    funext z; ring
  rw [heq, integral_sub h1 h2]

theorem quadTau_const_mul_symbol {n : ℕ} (τ : ℝ) (c : ℂ)
    (f : CoordinateSpace (n + n) → ℂ) (u v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau τ (fun z ↦ c * f z) u v = c * quadTau τ f u v := by
  rw [quadTau_def, quadTau_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_); ring

theorem wignerTau_sub_left {n : ℕ} (τ : ℝ) (u₁ u₂ v : 𝓢(CoordinateSpace n, ℂ))
    (z : CoordinateSpace (n + n)) :
    wignerTau τ (u₁ - u₂) v z = wignerTau τ u₁ v z - wignerTau τ u₂ v z := by
  rw [wignerTau_eq_fourier_slice, wignerTau_eq_fourier_slice, wignerTau_eq_fourier_slice]
  have hk : wignerKernelSchwartz τ (u₁ - u₂) v =
      wignerKernelSchwartz τ u₁ v - wignerKernelSchwartz τ u₂ v := by
    ext p; simp [sub_mul]
  rw [hk, map_sub]
  change (SchwartzMap.fourierTransformCLM ℂ (_ - _)) (phaseSnd z) = _
  rw [map_sub, sub_apply]; rfl

theorem wignerTau_sub_right {n : ℕ} (τ : ℝ) (u v₁ v₂ : 𝓢(CoordinateSpace n, ℂ))
    (z : CoordinateSpace (n + n)) :
    wignerTau τ u (v₁ - v₂) z = wignerTau τ u v₁ z - wignerTau τ u v₂ z := by
  rw [wignerTau_eq_fourier_slice, wignerTau_eq_fourier_slice, wignerTau_eq_fourier_slice]
  have hk : wignerKernelSchwartz τ u (v₁ - v₂) =
      wignerKernelSchwartz τ u v₁ - wignerKernelSchwartz τ u v₂ := by
    ext p; simp [map_sub, mul_sub]
  rw [hk, map_sub]
  change (SchwartzMap.fourierTransformCLM ℂ (_ - _)) (phaseSnd z) = _
  rw [map_sub, sub_apply]; rfl

theorem quadTau_sub_left {n : ℕ} (τ : ℝ) {f : CoordinateSpace (n + n) → ℂ} {Cf : ℝ} {Mf : ℕ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bd : ∀ z, ‖f z‖ ≤ Cf * (1 + ‖z‖) ^ Mf)
    (u₁ u₂ v : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau τ f (u₁ - u₂) v = quadTau τ f u₁ v - quadTau τ f u₂ v := by
  rw [quadTau_def, quadTau_def, quadTau_def]
  have h1 := integrable_mul_wignerTau_of_poly τ u₁ v hf_meas hf_bd
  have h2 := integrable_mul_wignerTau_of_poly τ u₂ v hf_meas hf_bd
  have heq : (fun z ↦ f z * wignerTau τ (u₁ - u₂) v z) =
      fun z ↦ f z * wignerTau τ u₁ v z - f z * wignerTau τ u₂ v z := by
    funext z; rw [wignerTau_sub_left, mul_sub]
  rw [heq, integral_sub h1 h2]

theorem quadTau_sub_right {n : ℕ} (τ : ℝ) {f : CoordinateSpace (n + n) → ℂ} {Cf : ℝ} {Mf : ℕ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_bd : ∀ z, ‖f z‖ ≤ Cf * (1 + ‖z‖) ^ Mf)
    (u v₁ v₂ : 𝓢(CoordinateSpace n, ℂ)) :
    quadTau τ f u (v₁ - v₂) = quadTau τ f u v₁ - quadTau τ f u v₂ := by
  rw [quadTau_def, quadTau_def, quadTau_def]
  have h1 := integrable_mul_wignerTau_of_poly τ u v₁ hf_meas hf_bd
  have h2 := integrable_mul_wignerTau_of_poly τ u v₂ hf_meas hf_bd
  have heq : (fun z ↦ f z * wignerTau τ u (v₁ - v₂) z) =
      fun z ↦ f z * wignerTau τ u v₁ z - f z * wignerTau τ u v₂ z := by
    funext z; rw [wignerTau_sub_right, mul_sub]
  rw [heq, integral_sub h1 h2]

theorem exists_poly_bound_weylProdLeft {n : ℕ} {a : CoordinateSpace (n + n) → ℂ}
    {C : ℝ} {M : ℕ} (ha_bd : ∀ z, ‖a z‖ ≤ C * (1 + ‖z‖) ^ M)
    (h : 𝓢(CoordinateSpace (n + n), ℂ)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ z, ‖weylProdLeft h a z‖ ≤ C' * (1 + ‖z‖) ^ M := by
  have hC0 : 0 ≤ C := by
    have h0 := ha_bd 0; simp only [norm_zero, add_zero, one_pow, mul_one] at h0
    exact (norm_nonneg _).trans h0
  let I : ℝ := ∫ w : CoordinateSpace (n + n), (1 + ‖w‖) ^ M * ‖𝓕 h w‖
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ by positivity
  refine ⟨C * I, mul_nonneg hC0 hI0, fun z ↦ ?_⟩
  rw [weylProdLeft_eq]
  have hint : Integrable (fun w : CoordinateSpace (n + n) ↦
      (C * (1 + ‖z‖) ^ M) * ((1 + ‖w‖) ^ M * ‖𝓕 h w‖)) volume :=
    (integrable_one_add_norm_pow_mul_schwartz (𝓕 h) M).const_mul _
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ w, ‖(𝐞 (⟪z, w⟫) : ℂ) * 𝓕 h w * a (z - (1 / 2 : ℝ) • sympJ n w)‖
      ≤ ∫ w, (C * (1 + ‖z‖) ^ M) * ((1 + ‖w‖) ^ M * ‖𝓕 h w‖) := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint
          (.of_forall fun w ↦ ?_)
        dsimp only
        rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
        have hstep : ‖-(1 / 2 : ℝ) • sympJ n w‖ ≤ ‖w‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity),
            LinearIsometryEquiv.norm_map]
          linarith [norm_nonneg w]
        have hpeet : (1 + ‖z - (1 / 2 : ℝ) • sympJ n w‖) ^ M ≤
            (1 + ‖z‖) ^ M * (1 + ‖w‖) ^ M := by
          rw [sub_eq_add_neg, ← neg_smul]
          exact (one_add_norm_add_pow_le z _ M).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) M)
              (by positivity))
        calc ‖𝓕 h w‖ * ‖a (z - (1 / 2 : ℝ) • sympJ n w)‖
            ≤ ‖𝓕 h w‖ * (C * (1 + ‖z - (1 / 2 : ℝ) • sympJ n w‖) ^ M) :=
              mul_le_mul_of_nonneg_left (ha_bd _) (norm_nonneg _)
          _ ≤ ‖𝓕 h w‖ * (C * ((1 + ‖z‖) ^ M * (1 + ‖w‖) ^ M)) := by gcongr
          _ = (C * (1 + ‖z‖) ^ M) * ((1 + ‖w‖) ^ M * ‖𝓕 h w‖) := by ring
    _ = (C * I) * (1 + ‖z‖) ^ M := by rw [integral_const_mul]; dsimp only [I]; ring

theorem aestronglyMeasurable_weylProdLeft {n : ℕ} {a : CoordinateSpace (n + n) → ℂ}
    (ha_meas : AEStronglyMeasurable a volume) (h : 𝓢(CoordinateSpace (n + n), ℂ)) :
    AEStronglyMeasurable (weylProdLeft h a) volume := by
  have heq : weylProdLeft h a = fun z ↦ ∫ w,
      (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 h w * a (z - (1 / 2 : ℝ) • sympJ n w) :=
    funext fun z ↦ weylProdLeft_eq h a z
  rw [heq]
  have hshear := measurePreserving_prod_add_left
    (E := CoordinateSpace (n + n)) (F := CoordinateSpace (n + n))
    (g := fun w : CoordinateSpace (n + n) ↦ -(1 / 2 : ℝ) • sympJ n w) (by fun_prop)
  have h1 : Continuous fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
      (𝐞 (⟪q.1, q.2⟫) : ℂ) * 𝓕 h q.2 := by fun_prop
  have h2 : AEStronglyMeasurable
      (fun q : CoordinateSpace (n + n) × CoordinateSpace (n + n) ↦
        a (q.1 - (1 / 2 : ℝ) • sympJ n q.2)) (volume.prod volume) := by
    have hcomp := ha_meas.comp_fst.comp_measurePreserving hshear
    refine hcomp.congr (.of_forall fun ⟨z, w⟩ ↦ ?_)
    simp only [Function.comp_apply, neg_smul, ← sub_eq_add_neg]
  exact (h1.aestronglyMeasurable.mul h2).integral_prod_right'

theorem weylProdLeft_sub_const_mul {n : ℕ} (h : 𝓢(CoordinateSpace (n + n), ℂ))
    {f g : CoordinateSpace (n + n) → ℂ} {Cf Cg : ℝ} {Mf Mg : ℕ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_bd : ∀ z, ‖f z‖ ≤ Cf * (1 + ‖z‖) ^ Mf) (hg_bd : ∀ z, ‖g z‖ ≤ Cg * (1 + ‖z‖) ^ Mg)
    (c : ℂ) (z : CoordinateSpace (n + n)) :
    weylProdLeft h (fun y ↦ f y - c * g y) z =
      weylProdLeft h f z - c * weylProdLeft h g z := by
  have hmk : ∀ {a : CoordinateSpace (n + n) → ℂ} {Ca : ℝ} {Ma : ℕ},
      Continuous a → (∀ y, ‖a y‖ ≤ Ca * (1 + ‖y‖) ^ Ma) →
      Integrable (fun w ↦ (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 h w * a (z - (1 / 2 : ℝ) • sympJ n w)) volume := by
    intro a Ca Ma ha_c ha_b
    have hCa0 : 0 ≤ Ca := by
      have h0 := ha_b 0; simp only [norm_zero, add_zero, one_pow, mul_one] at h0
      exact (norm_nonneg _).trans h0
    have hcont : Continuous fun w : CoordinateSpace (n + n) ↦
        (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 h w * a (z - (1 / 2 : ℝ) • sympJ n w) := by
      refine ((by fun_prop : Continuous fun w : CoordinateSpace (n + n) ↦
        (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 h w).mul (ha_c.comp (by fun_prop)))
    refine ((integrable_one_add_norm_pow_mul_schwartz (𝓕 h) Ma).const_mul
      (Ca * (1 + ‖z‖) ^ Ma)).mono' hcont.aestronglyMeasurable (.of_forall fun w ↦ ?_)
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
    have hstep : ‖-(1 / 2 : ℝ) • sympJ n w‖ ≤ ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity),
        LinearIsometryEquiv.norm_map]
      linarith [norm_nonneg w]
    have hpeet : (1 + ‖z - (1 / 2 : ℝ) • sympJ n w‖) ^ Ma ≤ (1 + ‖z‖) ^ Ma * (1 + ‖w‖) ^ Ma := by
      rw [sub_eq_add_neg, ← neg_smul]
      exact (one_add_norm_add_pow_le z _ Ma).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) Ma)
          (by positivity))
    calc ‖𝓕 h w‖ * ‖a (z - (1 / 2 : ℝ) • sympJ n w)‖
        ≤ ‖𝓕 h w‖ * (Ca * (1 + ‖z - (1 / 2 : ℝ) • sympJ n w‖) ^ Ma) :=
          mul_le_mul_of_nonneg_left (ha_b _) (norm_nonneg _)
      _ ≤ ‖𝓕 h w‖ * (Ca * ((1 + ‖z‖) ^ Ma * (1 + ‖w‖) ^ Ma)) := by gcongr
      _ = (Ca * (1 + ‖z‖) ^ Ma) * ((1 + ‖w‖) ^ Ma * ‖𝓕 h w‖) := by ring
  rw [weylProdLeft_eq, weylProdLeft_eq, weylProdLeft_eq, ← integral_const_mul]
  have heq : (fun w ↦ (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 h w * (f (z - (1 / 2 : ℝ) • sympJ n w) -
        c * g (z - (1 / 2 : ℝ) • sympJ n w))) =
      fun w ↦ (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 h w * f (z - (1 / 2 : ℝ) • sympJ n w) -
        c * ((𝐞 (⟪z, w⟫) : ℂ) * 𝓕 h w * g (z - (1 / 2 : ℝ) • sympJ n w)) := by
    funext w; ring
  rw [heq, integral_sub (hmk hf_cont hf_bd) ((hmk hg_cont hg_bd).const_mul c), integral_const_mul]

theorem weylProdRight_add_const_mul {n : ℕ} (h : 𝓢(CoordinateSpace (n + n), ℂ))
    {f g : CoordinateSpace (n + n) → ℂ} {Cf Cg : ℝ} {Mf Mg : ℕ}
    (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_bd : ∀ z, ‖f z‖ ≤ Cf * (1 + ‖z‖) ^ Mf) (hg_bd : ∀ z, ‖g z‖ ≤ Cg * (1 + ‖z‖) ^ Mg)
    (c : ℂ) (z : CoordinateSpace (n + n)) :
    weylProdRight (fun y ↦ f y + c * g y) h z =
      weylProdRight f h z + c * weylProdRight g h z := by
  have hmk : ∀ {a : CoordinateSpace (n + n) → ℂ} {Ca : ℝ} {Ma : ℕ},
      Continuous a → (∀ y, ‖a y‖ ≤ Ca * (1 + ‖y‖) ^ Ma) →
      Integrable (fun w ↦ (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 h w * a (z + (1 / 2 : ℝ) • sympJ n w)) volume := by
    intro a Ca Ma ha_c ha_b
    have hCa0 : 0 ≤ Ca := by
      have h0 := ha_b 0; simp only [norm_zero, add_zero, one_pow, mul_one] at h0
      exact (norm_nonneg _).trans h0
    have hcont : Continuous fun w : CoordinateSpace (n + n) ↦
        (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 h w * a (z + (1 / 2 : ℝ) • sympJ n w) := by
      refine ((by fun_prop : Continuous fun w : CoordinateSpace (n + n) ↦
        (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 h w).mul (ha_c.comp (by fun_prop)))
    refine ((integrable_one_add_norm_pow_mul_schwartz (𝓕 h) Ma).const_mul
      (Ca * (1 + ‖z‖) ^ Ma)).mono' hcont.aestronglyMeasurable (.of_forall fun w ↦ ?_)
    rw [norm_mul, norm_mul, Circle.norm_coe, one_mul]
    have hstep : ‖(1 / 2 : ℝ) • sympJ n w‖ ≤ ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map]
      linarith [norm_nonneg w]
    have hpeet : (1 + ‖z + (1 / 2 : ℝ) • sympJ n w‖) ^ Ma ≤ (1 + ‖z‖) ^ Ma * (1 + ‖w‖) ^ Ma :=
      (one_add_norm_add_pow_le z _ Ma).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) Ma)
          (by positivity))
    calc ‖𝓕 h w‖ * ‖a (z + (1 / 2 : ℝ) • sympJ n w)‖
        ≤ ‖𝓕 h w‖ * (Ca * (1 + ‖z + (1 / 2 : ℝ) • sympJ n w‖) ^ Ma) :=
          mul_le_mul_of_nonneg_left (ha_b _) (norm_nonneg _)
      _ ≤ ‖𝓕 h w‖ * (Ca * ((1 + ‖z‖) ^ Ma * (1 + ‖w‖) ^ Ma)) := by gcongr
      _ = (Ca * (1 + ‖z‖) ^ Ma) * ((1 + ‖w‖) ^ Ma * ‖𝓕 h w‖) := by ring
  rw [weylProdRight_eq, weylProdRight_eq, weylProdRight_eq, ← integral_const_mul]
  have heq : (fun w ↦ (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 h w * (f (z + (1 / 2 : ℝ) • sympJ n w) +
        c * g (z + (1 / 2 : ℝ) • sympJ n w))) =
      fun w ↦ (𝐞 (⟪z, w⟫) : ℂ) * 𝓕 h w * f (z + (1 / 2 : ℝ) • sympJ n w) +
        c * ((𝐞 (⟪z, w⟫) : ℂ) * 𝓕 h w * g (z + (1 / 2 : ℝ) • sympJ n w)) := by
    funext w; ring
  rw [heq, integral_add (hmk hf_cont hf_bd) ((hmk hg_cont hg_bd).const_mul c), integral_const_mul]

/-- Smooth compactly supported unit bump with uniform derivative bounds `B k`. -/
theorem exists_contDiffBump_deriv_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [HasContDiffBump E]
    {rIn rOut : ℝ} (hIn : 0 < rIn) (hOut : rIn < rOut) :
    ∃ (χ : ContDiffBump (0 : E)) (B : ℕ → ℝ),
      χ.rIn = rIn ∧ χ.rOut = rOut ∧ (∀ k, 0 ≤ B k) ∧
      (∀ k x, ‖iteratedFDeriv ℝ k (χ : E → ℝ) x‖ ≤ B k) := by
  let χ : ContDiffBump (0 : E) := ⟨rIn, rOut, hIn, hOut⟩
  have hB_ex : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E, ‖iteratedFDeriv ℝ k (χ : E → ℝ) x‖ ≤ B :=
    fun k ↦ by
      have hcs : HasCompactSupport (iteratedFDeriv ℝ k (χ : E → ℝ)) :=
        χ.hasCompactSupport.iteratedFDeriv k
      obtain ⟨C, hC⟩ :=
        hcs.exists_bound_of_continuous (χ.contDiff.continuous_iteratedFDeriv (n := k) (by simp))
      exact ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩
  choose B hB0 hB using hB_ex
  exact ⟨χ, B, rfl, rfl, hB0, hB⟩

/-- Rescaling derivative bound for `z ↦ χ (ρ₀⁻¹ • (z - z₀))`. -/
theorem norm_iteratedFDeriv_rescale_bump_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] (χ : ContDiffBump (0 : E)) {B : ℕ → ℝ} (hB0 : ∀ k, 0 ≤ B k)
    (hB : ∀ k x, ‖iteratedFDeriv ℝ k (χ : E → ℝ) x‖ ≤ B k)
    (z₀ : E) {ρ₀ : ℝ} (hρ : 0 < ρ₀) (k : ℕ) (z : E) :
    ‖iteratedFDeriv ℝ k (fun w ↦ (χ : E → ℝ) (ρ₀⁻¹ • (w - z₀))) z‖ ≤ B k * ρ₀⁻¹ ^ k := by
  let S : E →L[ℝ] E := ρ₀⁻¹ • ContinuousLinearMap.id ℝ E
  have hS_le : ‖S‖ ≤ ρ₀⁻¹ := ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
    simp [S, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
  have heq : (fun w ↦ (χ : E → ℝ) (ρ₀⁻¹ • (w - z₀))) =
      (fun y ↦ (χ : E → ℝ) (y + (-(ρ₀⁻¹ • z₀)))) ∘ S := by
    funext w; rw [smul_sub]
    simp only [Function.comp_apply, S, smul_apply, ContinuousLinearMap.id_apply, sub_eq_add_neg]
  have hshift : ContDiff ℝ ∞ (fun y : E ↦ (χ : E → ℝ) (y + (-(ρ₀⁻¹ • z₀)))) :=
    χ.contDiff.comp (contDiff_id.add contDiff_const)
  rw [heq, S.iteratedFDeriv_comp_right hshift z (by simp), iteratedFDeriv_comp_add_right]
  have hn := (iteratedFDeriv ℝ k (χ : E → ℝ) (S z + -(ρ₀⁻¹ • z₀))).norm_compContinuousLinearMap_le
    (fun _ ↦ S)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hn
  exact hn.trans (mul_le_mul (hB k _) (pow_le_pow_left₀ (norm_nonneg _) hS_le k)
    (by positivity) (hB0 k))

/-- Unified derivative bounds for the shifted cutoff model
`a_x z = c + χ (ρ₀⁻¹ • (z - z₀)) * (a z - c)` with `χ.rIn = 2 * fpCovRadius`,
`χ.rOut = 4 * fpCovRadius`. Gives global `ρ₀^{4 - j}` bounds for `j ≤ 3` and global `O(1)` bounds
for `4 ≤ j ≤ 2n + 5`. -/
theorem exists_cutoff_model_deriv_bounds (n : ℕ) (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k) :
    ∃ (χ : ContDiffBump (0 : CoordinateSpace (n + n))) (M_cut : ℝ),
      χ.rIn = 2 * fpCovRadius ∧ χ.rOut = 4 * fpCovRadius ∧ 0 ≤ M_cut ∧
      ∀ (R : ℝ), 1 ≤ R →
      ∀ (a : CoordinateSpace (n + n) → ℝ),
        ContDiff ℝ ∞ a → (∀ z, 0 ≤ a z) →
        (∀ k z, ‖iteratedFDeriv ℝ k a z‖ ≤ M k * R ^ (4 - (k : ℤ))) →
        ∀ (z₀ : CoordinateSpace (n + n)) (c : ℝ),
          let M_sc := fpScaleBound M
          let ρ₀ := fpScale a M_sc z₀
          0 ≤ c → c ≤ M_sc * ρ₀ ^ 4 →
          let a_x : CoordinateSpace (n + n) → ℝ :=
            fun z ↦ c + χ (ρ₀⁻¹ • (z - z₀)) * (a z - c)
          ContDiff ℝ ∞ a_x ∧
          (∀ z, ‖z - z₀‖ ≤ 2 * fpCovRadius * ρ₀ → a_x z = a z) ∧
          (∀ j ≤ 3, ∀ z, ‖iteratedFDeriv ℝ j a_x z‖ ≤ M_cut * ρ₀ ^ (4 - j)) ∧
          (∀ j, 4 ≤ j → j ≤ 2 * n + 5 → ∀ z, ‖iteratedFDeriv ℝ j a_x z‖ ≤ M_cut) := by
  obtain ⟨χ, B_χ, hχ_in, hχ_out, hBχ0, hBχ⟩ :=
    exists_contDiffBump_deriv_bounds (E := CoordinateSpace (n + n))
      (rIn := 2 * fpCovRadius) (rOut := 4 * fpCovRadius)
      (by have := fpCovRadius_pos; positivity) (by have := fpCovRadius_pos; linarith)
  let M_sc := fpScaleBound M
  have hMsc_pos : 0 < M_sc := fpScaleBound_pos M
  let M_top : ℝ := max M_sc (∑ j ∈ Finset.range (2 * n + 6), M j)
  have hMtop_pos : 0 < M_top := lt_of_lt_of_le hMsc_pos (le_max_left _ _)
  let C_f : ℝ := 129
  let C_k : ℕ → ℝ := fun k ↦
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B_χ i * C_f
  have hCk0 : ∀ k, 0 ≤ C_k k := fun k ↦
    Finset.sum_nonneg fun i _ ↦ by have := hBχ0 i; positivity
  let M_cut : ℝ := M_sc + (∑ k ∈ Finset.range (2 * n + 6), C_k k) * M_top
  have hMcut0 : 0 ≤ M_cut :=
    add_nonneg hMsc_pos.le (mul_nonneg (Finset.sum_nonneg fun k _ ↦ hCk0 k) hMtop_pos.le)
  refine ⟨χ, M_cut, hχ_in, hχ_out, hMcut0, fun R hR a ha hnn haM z₀ c hc0 hc_le ↦ ?_⟩
  set ρ₀ := fpScale a M_sc z₀
  have hρ1 : 1 ≤ ρ₀ := one_le_fpScale a M_sc z₀
  have hρ_pos : 0 < ρ₀ := fpScale_pos a M_sc z₀
  have hR_pos : 0 < R := by linarith
  let χ_ρ : CoordinateSpace (n + n) → ℝ := fun z ↦ χ (ρ₀⁻¹ • (z - z₀))
  let f : CoordinateSpace (n + n) → ℝ := fun z ↦ a z - c
  let g : CoordinateSpace (n + n) → ℝ := fun z ↦ χ_ρ z * f z
  let a_x : CoordinateSpace (n + n) → ℝ := fun z ↦ c + g z
  have hχρ_cd : ContDiff ℝ ∞ χ_ρ :=
    χ.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul ρ₀⁻¹)
  have hf_cd : ContDiff ℝ ∞ f := ha.sub contDiff_const
  have hg_cd : ContDiff ℝ ∞ g := hχρ_cd.mul hf_cd
  have hax_cd : ContDiff ℝ ∞ a_x := contDiff_const.add hg_cd
  -- Bounds on `a`: base at `z₀` and top for `4 ≤ j ≤ 2n + 5`.
  have ha_base : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j a z₀‖ ≤ M_top * ρ₀ ^ (4 - j) := fun j hj ↦
    (norm_iteratedFDeriv_le_fpScale hMsc_pos hnn hj z₀).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have ha_top : ∀ j, 4 ≤ j → j ≤ 2 * n + 5 → ∀ z, ‖iteratedFDeriv ℝ j a z‖ ≤ M_top := by
    intro j hj4 hjN z
    have h1 := haM j z
    have hpow : R ^ (4 - (j : ℤ)) ≤ 1 := by
      rw [show (4 : ℤ) - (j : ℤ) = -((j - 4 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hR)
    have hMj : M j ≤ M_top :=
      (Finset.single_le_sum (fun i _ ↦ hM i) (Finset.mem_range.2 (by omega))).trans
        (le_max_right _ _)
    exact h1.trans ((mul_le_mul_of_nonneg_left hpow (hM j)).trans ((mul_one _).trans_le hMj))
  -- Bounds on `f` on `‖z - z₀‖ ≤ 4 * fpCovRadius * ρ₀`.
  have hf_bd_small : ∀ m ≤ 3, ∀ z, ‖z - z₀‖ ≤ 4 * fpCovRadius * ρ₀ →
      ‖iteratedFDeriv ℝ m f z‖ ≤ C_f * M_top * ρ₀ ^ (4 - m) := by
    intro m hm z hz
    have ha_m := norm_iteratedFDeriv_le_of_base_and_top (N := 2 * n + 1) hρ1 hMtop_pos.le
      (ha.of_le (WithTop.coe_le_coe.2 le_top)) ha_base
      (fun j hj4 hjN w ↦ ha_top j hj4 (by omega) w) hm z
    have hrad : ρ₀ + ‖z - z₀‖ ≤ 2 * ρ₀ := by
      have h4 : 4 * fpCovRadius ≤ 1 := by rw [fpCovRadius_eq]; norm_num
      nlinarith
    have hpow : (ρ₀ + ‖z - z₀‖) ^ (4 - m) ≤ 16 * ρ₀ ^ (4 - m) := by
      calc (ρ₀ + ‖z - z₀‖) ^ (4 - m)
          ≤ (2 * ρ₀) ^ (4 - m) := pow_le_pow_left₀ (by positivity) hrad _
        _ = 2 ^ (4 - m) * ρ₀ ^ (4 - m) := mul_pow _ _ _
        _ ≤ 2 ^ 4 * ρ₀ ^ (4 - m) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
        _ = 16 * ρ₀ ^ (4 - m) := by norm_num
    have ha_m' : ‖iteratedFDeriv ℝ m a z‖ ≤ 128 * M_top * ρ₀ ^ (4 - m) :=
      ha_m.trans (by
        calc 8 * M_top * (ρ₀ + ‖z - z₀‖) ^ (4 - m)
            ≤ 8 * M_top * (16 * ρ₀ ^ (4 - m)) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = 128 * M_top * ρ₀ ^ (4 - m) := by ring)
    have hCf_eq : C_f = 129 := rfl
    cases m with
    | zero =>
      rw [norm_iteratedFDeriv_zero] at ha_m' ⊢
      simp only [Nat.sub_zero] at ha_m' ⊢
      dsimp only [f]
      have hcle : ‖c‖ ≤ M_top * ρ₀ ^ 4 := by
        rw [Real.norm_of_nonneg hc0]
        exact hc_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      exact (norm_sub_le _ _).trans (by rw [hCf_eq]; linarith)
    | succ m =>
      have hfeq : f = a - fun _ ↦ c := rfl
      rw [hfeq, iteratedFDeriv_sub_apply (ha.of_le (by simp)).contDiffAt contDiffAt_const,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m), Pi.zero_apply, sub_zero]
      exact ha_m'.trans (by
        rw [hCf_eq]; nlinarith [mul_nonneg hMtop_pos.le (pow_nonneg hρ_pos.le (4 - (m + 1)))])
  have hf_bd_hi : ∀ m, 4 ≤ m → m ≤ 2 * n + 5 → ∀ z, ‖iteratedFDeriv ℝ m f z‖ ≤ C_f * M_top := by
    intro m hm4 hmN z
    have hne : m ≠ 0 := by omega
    have hfeq : f = a - fun _ ↦ c := rfl
    rw [hfeq, iteratedFDeriv_sub_apply (ha.of_le (by simp)).contDiffAt contDiffAt_const,
      iteratedFDeriv_const_of_ne hne, Pi.zero_apply, sub_zero]
    have hCf_eq : C_f = 129 := rfl
    exact (ha_top m hm4 hmN z).trans (by rw [hCf_eq]; linarith)
  -- Vanishing of `D^k g` outside `closedBall z₀ (4 * fpCovRadius * ρ₀)`.
  have hg_zero_out : ∀ k z, 4 * fpCovRadius * ρ₀ < ‖z - z₀‖ →
      iteratedFDeriv ℝ k g z = 0 := by
    intro k z hz
    let U : Set (CoordinateSpace (n + n)) := {w | 4 * fpCovRadius * ρ₀ < ‖w - z₀‖}
    have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    have hU_mem : U ∈ nhds z := hU_open.mem_nhds hz
    have hfeq : g =ᶠ[nhds z] (0 : CoordinateSpace (n + n) → ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨U, hU_mem, fun w hw ↦ by
        change χ (ρ₀⁻¹ • (w - z₀)) * f w = 0
        have hge : χ.rOut ≤ ‖ρ₀⁻¹ • (w - z₀)‖ := by
          rw [hχ_out, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ_pos.le),
            le_inv_mul_iff₀ hρ_pos, mul_comm]
          exact hw.le
        rw [χ.zero_of_le_dist (by simpa [dist_zero_right] using hge), zero_mul]⟩
    rw [(hfeq.iteratedFDeriv ℝ k).eq_of_nhds]
    cases k with
    | zero => ext; simp
    | succ k =>
      change iteratedFDeriv ℝ (k + 1) (fun _ ↦ (0 : ℝ)) z = 0
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply]
  -- Unified Leibniz bound for `g` on `‖z - z₀‖ ≤ 4 * fpCovRadius * ρ₀`.
  have hg_bd : ∀ k ≤ 2 * n + 5, ∀ z,
      ‖iteratedFDeriv ℝ k g z‖ ≤ C_k k * M_top * (if k ≤ 3 then ρ₀ ^ (4 - k) else 1) := by
    intro k hk z
    by_cases hz : ‖z - z₀‖ ≤ 4 * fpCovRadius * ρ₀
    · have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (∞ : WithTop ℕ∞))
        hχρ_cd hf_cd z (n := k) (by simp)
      refine hmul.trans ?_
      dsimp only [C_k]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 := norm_iteratedFDeriv_rescale_bump_le χ hBχ0 hBχ z₀ hρ_pos i z
      have hinv1 : ρ₀⁻¹ ^ i ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hρ1)
      by_cases hki : k - i ≤ 3
      · have h2 := hf_bd_small (k - i) hki z hz
        have hpow_le : ρ₀⁻¹ ^ i * ρ₀ ^ (4 - (k - i)) ≤ if k ≤ 3 then ρ₀ ^ (4 - k) else 1 := by
          split_ifs with hk3
          · have hexp : 4 - (k - i) = i + (4 - k) := by omega
            rw [hexp, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ_pos.ne', one_pow, one_mul]
          · set d := 4 - (k - i)
            have hexp : i = d + (k - 4) := by omega
            rw [hexp, pow_add, mul_assoc, mul_comm (ρ₀⁻¹ ^ (k - 4)), ← mul_assoc, ← mul_pow,
              inv_mul_cancel₀ hρ_pos.ne', one_pow, one_mul]
            exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hρ1)
        calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ_ρ z‖ *
              ‖iteratedFDeriv ℝ (k - i) f z‖
            ≤ (k.choose i : ℝ) * (B_χ i * ρ₀⁻¹ ^ i) * (C_f * M_top * ρ₀ ^ (4 - (k - i))) := by
              have := hBχ0 i; gcongr
          _ = (k.choose i : ℝ) * B_χ i * C_f * M_top * (ρ₀⁻¹ ^ i * ρ₀ ^ (4 - (k - i))) := by ring
          _ ≤ (k.choose i : ℝ) * B_χ i * C_f * M_top * (if k ≤ 3 then ρ₀ ^ (4 - k) else 1) :=
              mul_le_mul_of_nonneg_left hpow_le (by have := hBχ0 i; dsimp only [C_f]; positivity)
      · have hki4 : 4 ≤ k - i := by omega
        have hk4 : ¬ k ≤ 3 := by omega
        have h2 := hf_bd_hi (k - i) hki4 (by omega) z
        simp only [hk4, ↓reduceIte, mul_one]
        calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ_ρ z‖ *
              ‖iteratedFDeriv ℝ (k - i) f z‖
            ≤ (k.choose i : ℝ) * (B_χ i * ρ₀⁻¹ ^ i) * (C_f * M_top) := by
              have := hBχ0 i; gcongr
          _ ≤ (k.choose i : ℝ) * (B_χ i * 1) * (C_f * M_top) := by
              gcongr; exact hBχ0 i
          _ = (k.choose i : ℝ) * B_χ i * C_f * M_top := by ring
    · push Not at hz
      rw [hg_zero_out k z hz, norm_zero]
      have hif : 0 ≤ (if k ≤ 3 then ρ₀ ^ (4 - k) else 1) := by split_ifs <;> positivity
      exact mul_nonneg (mul_nonneg (hCk0 k) hMtop_pos.le) hif
  refine ⟨hax_cd, fun z hz ↦ ?_, fun j hj z ↦ ?_, fun j hj4 hjN z ↦ ?_⟩
  · dsimp only [a_x, g, χ_ρ, f]
    have hmem : ρ₀⁻¹ • (z - z₀) ∈ closedBall (0 : CoordinateSpace (n + n)) χ.rIn := by
      rw [hχ_in, mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hρ_pos.le), inv_mul_le_iff₀ hρ_pos, mul_comm]
      exact hz
    rw [χ.one_of_mem_closedBall hmem, one_mul]; ring
  · have hCj : C_k j ≤ ∑ k ∈ Finset.range (2 * n + 6), C_k k :=
      Finset.single_le_sum (fun k _ ↦ hCk0 k) (Finset.mem_range.2 (by omega))
    have hgj := hg_bd j (by omega) z
    simp only [hj, ↓reduceIte] at hgj
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero] at hgj ⊢
      have hc_n : ‖c‖ ≤ M_sc * ρ₀ ^ 4 := by rwa [Real.norm_of_nonneg hc0]
      change ‖c + g z‖ ≤ _
      calc ‖c + g z‖ ≤ ‖c‖ + ‖g z‖ := norm_add_le _ _
        _ ≤ M_sc * ρ₀ ^ 4 + C_k 0 * M_top * ρ₀ ^ 4 := add_le_add hc_n hgj
        _ ≤ M_sc * ρ₀ ^ 4 + (∑ k ∈ Finset.range (2 * n + 6), C_k k) * M_top * ρ₀ ^ 4 := by
            gcongr
        _ = M_cut * ρ₀ ^ (4 - 0) := by dsimp only [M_cut]; ring
    | succ j =>
      have haeq : a_x = (fun _ ↦ c) + g := rfl
      change ‖iteratedFDeriv ℝ (j + 1) a_x z‖ ≤ _
      rw [haeq, iteratedFDeriv_add_apply contDiffAt_const (hg_cd.of_le (by simp)).contDiffAt,
        iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j), Pi.zero_apply, zero_add]
      calc ‖iteratedFDeriv ℝ (j + 1) g z‖
          ≤ C_k (j + 1) * M_top * ρ₀ ^ (4 - (j + 1)) := hgj
        _ ≤ (∑ k ∈ Finset.range (2 * n + 6), C_k k) * M_top * ρ₀ ^ (4 - (j + 1)) := by gcongr
        _ ≤ M_cut * ρ₀ ^ (4 - (j + 1)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            dsimp only [M_cut]; linarith
  · have hCj : C_k j ≤ ∑ k ∈ Finset.range (2 * n + 6), C_k k :=
      Finset.single_le_sum (fun k _ ↦ hCk0 k) (Finset.mem_range.2 (by omega))
    have hgj := hg_bd j hjN z
    have hnot : ¬ j ≤ 3 := by omega
    simp only [hnot, ↓reduceIte, mul_one] at hgj
    have haeq : a_x = (fun _ ↦ c) + g := rfl
    change ‖iteratedFDeriv ℝ j a_x z‖ ≤ _
    rw [haeq, iteratedFDeriv_add_apply contDiffAt_const (hg_cd.of_le (by simp)).contDiffAt,
      iteratedFDeriv_const_of_ne (by omega : j ≠ 0), Pi.zero_apply, zero_add]
    calc ‖iteratedFDeriv ℝ j g z‖ ≤ C_k j * M_top := hgj
      _ ≤ (∑ k ∈ Finset.range (2 * n + 6), C_k k) * M_top := by gcongr
      _ ≤ M_cut := by dsimp only [M_cut]; linarith

end Helpers

/-! ### Section 2: Local Models for Case 0 and Case 1 -/

section CaseZeroAndOne

/-- **Case 0 local model** (`ρ₀ ≤ R₀`): cutting off `a` directly by `χ_ρ` gives a globally
`S⁰₀,₀` symbol bounded via `exists_bound_quadTau_S00`. -/
theorem exists_local_case0_model (n : ℕ) (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k)
    (R₀ : ℝ) (hR₀ : 1 ≤ R₀) :
    ∃ (M_loc0 C₀ : ℝ), 0 ≤ M_loc0 ∧ 0 ≤ C₀ ∧
      ∀ (R : ℝ), 1 ≤ R →
      ∀ (a : CoordinateSpace (n + n) → ℝ),
        ContDiff ℝ ∞ a → (∀ z, 0 ≤ a z) →
        (∀ k z, ‖iteratedFDeriv ℝ k a z‖ ≤ M k * R ^ (4 - (k : ℤ))) →
        ∀ z₀ : CoordinateSpace (n + n),
          let M_sc := fpScaleBound M
          let ρ₀ := fpScale a M_sc z₀
          ρ₀ ≤ R₀ →
          ∃ a_x : CoordinateSpace (n + n) → ℝ,
            ContDiff ℝ ∞ a_x ∧
            (∀ z, ‖z - z₀‖ ≤ fpCovRadius * ρ₀ → a_x z = a z) ∧
            (∀ j ≤ 3, ‖iteratedFDeriv ℝ j a_x z₀‖ ≤ M_loc0 * ρ₀ ^ (4 - j)) ∧
            (∀ j, 4 ≤ j → j ≤ 2 * n + 5 → ∀ z, ‖iteratedFDeriv ℝ j a_x z‖ ≤ M_loc0) ∧
            (∀ u : 𝓢(CoordinateSpace n, ℂ),
              -(quadTau (1 / 2) (fun z ↦ (a_x z : ℂ)) u u).re ≤
                C₀ * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2) := by
  obtain ⟨χ, M_cut, _, _, hMcut0, hcut⟩ := exists_cutoff_model_deriv_bounds n M hM
  obtain ⟨C_cv, hCcv0, hCcv⟩ := exists_bound_quadTau_S00 n
  have hR₀_pos : 0 < R₀ := by linarith
  let C₀ : ℝ := C_cv * (M_cut * R₀ ^ 4)
  refine ⟨M_cut, C₀, hMcut0, by positivity, fun R hR a ha hnn haM z₀ hρ_le ↦ ?_⟩
  set M_sc := fpScaleBound M
  set ρ₀ := fpScale a M_sc z₀
  have hρ1 : 1 ≤ ρ₀ := one_le_fpScale a M_sc z₀
  have hρ_pos : 0 < ρ₀ := fpScale_pos a M_sc z₀
  obtain ⟨hax_cd, hax_match, hax_lo, hax_hi⟩ :=
    hcut R hR a ha hnn haM z₀ 0 le_rfl (by have := fpScaleBound_pos M; positivity)
  let a_x : CoordinateSpace (n + n) → ℝ := fun z ↦ 0 + χ (ρ₀⁻¹ • (z - z₀)) * (a z - 0)
  refine ⟨a_x, hax_cd, fun z hz ↦ hax_match z (by have := fpCovRadius_pos; nlinarith),
    fun j hj ↦ hax_lo j hj z₀, hax_hi, fun u ↦ ?_⟩
  have hS00 : ∀ k ≤ 2 * n + 1, ∀ z,
      ‖iteratedFDeriv ℝ k (fun w ↦ (a_x w : ℂ)) z‖ ≤ M_cut * R₀ ^ 4 := by
    intro k hk z
    have hcomp : (fun w ↦ (a_x w : ℂ)) = Complex.ofRealLI ∘ a_x := rfl
    rw [hcomp, Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hax_cd.contDiffAt) (by simp)]
    by_cases hk3 : k ≤ 3
    · calc ‖iteratedFDeriv ℝ k a_x z‖ ≤ M_cut * ρ₀ ^ (4 - k) := hax_lo k hk3 z
        _ ≤ M_cut * R₀ ^ (4 - k) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_pos.le hρ_le _) hMcut0
        _ ≤ M_cut * R₀ ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR₀ (by omega)) hMcut0
    · calc ‖iteratedFDeriv ℝ k a_x z‖ ≤ M_cut := hax_hi k (by omega) (by omega) z
        _ = M_cut * 1 := (mul_one _).symm
        _ ≤ M_cut * R₀ ^ 4 := mul_le_mul_of_nonneg_left (one_le_pow₀ hR₀) hMcut0
  have hcd_cv : ContDiff ℝ (2 * n + 1) (fun w ↦ (a_x w : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp hax_cd).of_le (by
      rw [show (2 * n + 1 : WithTop ℕ∞) = ((2 * n + 1 : ℕ) : ℕ∞) by norm_cast]
      exact WithTop.coe_le_coe.2 le_top)
  have hq := hCcv (1 / 2) ⟨by norm_num, by norm_num⟩ (fun w ↦ (a_x w : ℂ))
    hcd_cv (M_cut * R₀ ^ 4) (by positivity) hS00 u u
  have hre : -(quadTau (1 / 2) (fun z ↦ (a_x z : ℂ)) u u).re ≤
      ‖quadTau (1 / 2) (fun z ↦ (a_x z : ℂ)) u u‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  calc -(quadTau (1 / 2) (fun z ↦ (a_x z : ℂ)) u u).re
      ≤ ‖quadTau (1 / 2) (fun z ↦ (a_x z : ℂ)) u u‖ := hre
    _ ≤ C_cv * (M_cut * R₀ ^ 4) * ‖u.toLp 2 volume‖ * ‖u.toLp 2 volume‖ := hq
    _ = C₀ * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2 := by dsimp only [C₀]; ring

/-- **Case 1 local model** (`ρ₀ ≥ R₁`, `a z₀ ≥ fpDelta0 * M_sc * ρ₀⁴`): shifting by
`c_base = (fpDelta0 / 4) * M_sc * ρ₀⁴` and cutting off produces a globally nonnegative symbol with
`a_x - (8π)⁻¹ Δ a_x ≥ 0`, bounded via `exists_antiWick_order4_lowerBound`. -/
theorem exists_local_case1_model (n : ℕ) (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k) :
    ∃ (R₁ M_loc1 C₁ : ℝ), 1 ≤ R₁ ∧ 0 ≤ M_loc1 ∧ 0 ≤ C₁ ∧
      ∀ (R : ℝ), 1 ≤ R →
      ∀ (a : CoordinateSpace (n + n) → ℝ),
        ContDiff ℝ ∞ a → (∀ z, 0 ≤ a z) →
        (∀ k z, ‖iteratedFDeriv ℝ k a z‖ ≤ M k * R ^ (4 - (k : ℤ))) →
        ∀ z₀ : CoordinateSpace (n + n),
          let M_sc := fpScaleBound M
          let ρ₀ := fpScale a M_sc z₀
          R₁ ≤ ρ₀ →
          fpDelta0 * M_sc * ρ₀ ^ 4 ≤ a z₀ →
          ∃ a_x : CoordinateSpace (n + n) → ℝ,
            ContDiff ℝ ∞ a_x ∧
            (∀ z, ‖z - z₀‖ ≤ fpCovRadius * ρ₀ → a_x z = a z) ∧
            (∀ j ≤ 3, ‖iteratedFDeriv ℝ j a_x z₀‖ ≤ M_loc1 * ρ₀ ^ (4 - j)) ∧
            (∀ j, 4 ≤ j → j ≤ 2 * n + 5 → ∀ z, ‖iteratedFDeriv ℝ j a_x z‖ ≤ M_loc1) ∧
            (∀ u : 𝓢(CoordinateSpace n, ℂ),
              -(quadTau (1 / 2) (fun z ↦ (a_x z : ℂ)) u u).re ≤
                C₁ * ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ ^ 2) := by
  obtain ⟨χ, M_cut, _, hχ_out, hMcut0, hcut⟩ := exists_cutoff_model_deriv_bounds n M hM
  obtain ⟨C_aw4, hCaw40, hCaw4⟩ := exists_antiWick_order4_lowerBound n
  let M_sc := fpScaleBound M
  have hMsc_pos : 0 < M_sc := fpScaleBound_pos M
  have hdenom_pos : 0 < (fpDelta0 / 4) * M_sc := by have := fpDelta0_pos; positivity
  let R₁ : ℝ := max 1 (1 + ((8 * π)⁻¹ * ((2 * n : ℝ) * M_cut)) / ((fpDelta0 / 4) * M_sc))
  have hR₁1 : 1 ≤ R₁ := le_max_left _ _
  refine ⟨R₁, M_cut, C_aw4 * M_cut, hR₁1, hMcut0, mul_nonneg hCaw40 hMcut0,
    fun R hR a ha hnn haM z₀ hρ_ge hval ↦ ?_⟩
  set ρ₀ := fpScale a M_sc z₀
  have hρ1 : 1 ≤ ρ₀ := one_le_fpScale a M_sc z₀
  have hρ_pos : 0 < ρ₀ := fpScale_pos a M_sc z₀
  let c_base : ℝ := (fpDelta0 / 4) * M_sc * ρ₀ ^ 4
  have hc0 : 0 ≤ c_base := by positivity
  have hc_le : c_base ≤ M_sc * ρ₀ ^ 4 := by
    have hd : fpDelta0 / 4 ≤ 1 := by rw [fpDelta0_eq]; norm_num
    dsimp only [c_base]
    nlinarith [mul_pos hMsc_pos (pow_pos hρ_pos 4)]
  obtain ⟨hax_cd, hax_match, hax_lo, hax_hi⟩ := hcut R hR a ha hnn haM z₀ c_base hc0 hc_le
  let a_x : CoordinateSpace (n + n) → ℝ :=
    fun z ↦ c_base + χ (ρ₀⁻¹ • (z - z₀)) * (a z - c_base)
  -- Pointwise lower bound `c_base ≤ a z` on `closedBall z₀ (4 * fpCovRadius * ρ₀)` via MVT.
  have ha_D4 : ∀ z, ‖iteratedFDeriv ℝ 4 a z‖ ≤ M_sc := fun z ↦ by
    have h4 := haM 4 z
    simp only [Nat.cast_ofNat, sub_self, zpow_zero, mul_one] at h4
    exact h4.trans (le_fpScaleBound_of_le_four M le_rfl)
  have ha_ge_c : ∀ z, ‖z - z₀‖ ≤ 4 * fpCovRadius * ρ₀ → c_base ≤ a z := by
    intro z hz
    have hfd_bd : ∀ y ∈ closedBall z₀ (4 * fpCovRadius * ρ₀),
        ‖fderiv ℝ a y‖ ≤ 2 * M_sc * ρ₀ ^ 3 := by
      intro y hy
      rw [mem_closedBall, dist_eq_norm] at hy
      have hlip := fpScale_lipschitz (ha.of_le (by simp)) hnn hMsc_pos ha_D4 y z₀
      have hρy : fpScale a M_sc y ≤ (5 / 4 : ℝ) * ρ₀ := by
        have h1 : fpScale a M_sc y - ρ₀ ≤ ‖y - z₀‖ := (le_abs_self _).trans hlip
        have h4 : 4 * fpCovRadius ≤ 1 / 4 := by rw [fpCovRadius_eq]; norm_num
        nlinarith
      calc ‖fderiv ℝ a y‖ ≤ M_sc * (fpScale a M_sc y) ^ 3 := norm_fderiv_le_fpScale hMsc_pos y
        _ ≤ M_sc * ((5 / 4 : ℝ) * ρ₀) ^ 3 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (fpScale_pos a M_sc y).le hρy 3) hMsc_pos.le
        _ ≤ 2 * M_sc * ρ₀ ^ 3 := by
            have : ((5 / 4 : ℝ) * ρ₀) ^ 3 = (125 / 64 : ℝ) * ρ₀ ^ 3 := by ring
            rw [this]; nlinarith [mul_pos hMsc_pos (pow_pos hρ_pos 3)]
    have hmvt := (convex_closedBall z₀ (4 * fpCovRadius * ρ₀)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ ha.differentiable (by simp) y) hfd_bd
      (mem_closedBall_self (by have := fpCovRadius_pos; positivity))
      (by rwa [mem_closedBall, dist_eq_norm])
    have habs : |a z - a z₀| ≤ (8 * fpCovRadius) * M_sc * ρ₀ ^ 4 := by
      rw [← Real.norm_eq_abs]
      calc ‖a z - a z₀‖ ≤ (2 * M_sc * ρ₀ ^ 3) * ‖z - z₀‖ := hmvt
        _ ≤ (2 * M_sc * ρ₀ ^ 3) * (4 * fpCovRadius * ρ₀) :=
            mul_le_mul_of_nonneg_left hz (by positivity)
        _ = (8 * fpCovRadius) * M_sc * ρ₀ ^ 4 := by ring
    have h8 : 8 * fpCovRadius ≤ (3 / 4 : ℝ) * fpDelta0 := by
      rw [fpCovRadius_eq, fpDelta0_eq]; norm_num
    have hdiff : a z₀ - a z ≤ (3 / 4 : ℝ) * fpDelta0 * M_sc * ρ₀ ^ 4 := by
      have h1 : a z₀ - a z ≤ |a z - a z₀| := by
        rw [abs_sub_comm]; exact le_abs_self _
      exact h1.trans (habs.trans (by nlinarith [mul_pos hMsc_pos (pow_pos hρ_pos 4)]))
    dsimp only [c_base]; linarith
  -- Global lower bound `c_base ≤ a_x z` and `0 ≤ a_x z - (8π)⁻¹ Δ a_x z`.
  have hax_ge : ∀ z, c_base ≤ a_x z := fun z ↦ by
    dsimp only [a_x]
    by_cases hz : ‖z - z₀‖ ≤ 4 * fpCovRadius * ρ₀
    · linarith [mul_nonneg (χ.nonneg' (ρ₀⁻¹ • (z - z₀))) (sub_nonneg.2 (ha_ge_c z hz))]
    · push Not at hz
      have hge : χ.rOut ≤ ‖ρ₀⁻¹ • (z - z₀)‖ := by
        rw [hχ_out, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ_pos.le),
          le_inv_mul_iff₀ hρ_pos, mul_comm]
        exact hz.le
      rw [χ.zero_of_le_dist (by simpa [dist_zero_right] using hge), zero_mul, add_zero]
  have hax_aw : ∀ z, 0 ≤ a_x z - (8 * π)⁻¹ * phaseLaplacian a_x z := fun z ↦ by
    have hlap := norm_iteratedFDeriv_phaseLaplacian_le (j := 0) (hax_cd.of_le (by simp)) z
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, zero_add] at hlap
    have hD2 : ‖iteratedFDeriv ℝ 2 a_x z‖ ≤ M_cut * ρ₀ ^ 2 := hax_lo 2 (by omega) z
    have hlap_bd : phaseLaplacian a_x z ≤ (2 * n : ℝ) * M_cut * ρ₀ ^ 2 := by
      calc phaseLaplacian a_x z ≤ |phaseLaplacian a_x z| := le_abs_self _
        _ ≤ (2 * n : ℝ) * ‖iteratedFDeriv ℝ 2 a_x z‖ := hlap
        _ ≤ (2 * n : ℝ) * (M_cut * ρ₀ ^ 2) := mul_le_mul_of_nonneg_left hD2 (by positivity)
        _ = (2 * n : ℝ) * M_cut * ρ₀ ^ 2 := by ring
    have hR₁_bd : (8 * π)⁻¹ * ((2 * n : ℝ) * M_cut) ≤ (fpDelta0 / 4) * M_sc * ρ₀ ^ 2 := by
      have hle1 : ((8 * π)⁻¹ * ((2 * n : ℝ) * M_cut)) / ((fpDelta0 / 4) * M_sc) ≤ ρ₀ := by
        have h1 : 1 + ((8 * π)⁻¹ * ((2 * n : ℝ) * M_cut)) / ((fpDelta0 / 4) * M_sc) ≤ R₁ :=
          le_max_right _ _
        linarith
      have hle2 : ((8 * π)⁻¹ * ((2 * n : ℝ) * M_cut)) / ((fpDelta0 / 4) * M_sc) ≤ ρ₀ ^ 2 :=
        hle1.trans (by nlinarith)
      linarith [(div_le_iff₀ hdenom_pos).1 hle2]
    have hterm : (8 * π)⁻¹ * phaseLaplacian a_x z ≤ c_base := by
      calc (8 * π)⁻¹ * phaseLaplacian a_x z
          ≤ (8 * π)⁻¹ * ((2 * n : ℝ) * M_cut * ρ₀ ^ 2) :=
            mul_le_mul_of_nonneg_left hlap_bd (by positivity)
        _ = ((8 * π)⁻¹ * ((2 * n : ℝ) * M_cut)) * ρ₀ ^ 2 := by ring
        _ ≤ ((fpDelta0 / 4) * M_sc * ρ₀ ^ 2) * ρ₀ ^ 2 :=
            mul_le_mul_of_nonneg_right hR₁_bd (by positivity)
        _ = c_base := by dsimp only [c_base]; ring
    linarith [hax_ge z]
  refine ⟨a_x, hax_cd, fun z hz ↦ hax_match z (by have := fpCovRadius_pos; nlinarith),
    fun j hj ↦ hax_lo j hj z₀, hax_hi, fun u ↦ ?_⟩
  exact hCaw4 a_x (hax_cd.of_le (WithTop.coe_le_coe.2 le_top)) hax_aw M_cut hMcut0 hax_hi u

end CaseZeroAndOne

end TauCeti.Symbol

end


