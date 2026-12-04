/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.SobolevInequality
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Unified Moser Iteration on Compact Riemannian Manifolds

Proves:
1. A unified abstract Moser iteration theorem (`moser_sup_le_of_step_L_s0` and
   `moser_sup_le_of_step`) on any compact metric space with a finite open-positive Borel measure,
   passing uniformly from an iterative `L^s → L^{sγ}` bound to an `L^1 → L^∞` sup bound.
2. **Moser Version 1** (`moser_sup_le_of_laplace_ge`): on a compact boundaryless smooth Riemannian
   manifold `(M, g)` of dimension `d ≥ 2` with `Ric ≥ (d - 1) K g` (`K > 0`), any `C²` function
   `u ≥ 1` with `Δ u ≥ -B` (`B ≥ 0`) satisfies `u(x) ≤ moserV1Const d K (Vol M) B * ∫ u dV`.
3. **Moser Version 2** (`moser_sup_le_of_weighted_energy`,
   `moser_sup_le_of_weighted_energy_of_ricci_ge`): given any `L² → L^{2β}` Sobolev inequality with
   constant `C_S > 0` (`β = d / (d - 1)`), a continuous nonnegative weight `w` with
   `‖w‖_{L^{2d}} ≤ M_r`, and a `C¹` function `u ≥ 1` satisfying
   `∫ ‖∇(u^{q/2})‖² ≤ B q ∫ u^{q-1} w` for all `q ≥ 2`, we have
   `u(x) ≤ moserV2Const d C_S (Vol M) B M_r * ∫ u dV`.
-/

@[expose] public section
noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. Unified abstract Moser iteration -/

section AbstractMoser

/-- Explicit Moser iteration constant `K(γ, s₀, C₁, m)` bounding `sup u` by `K * (∫ u^{s₀})^(1/s₀)`
from the iterative step `(∫ u^{sγ})^(1/(sγ)) ≤ (C₁ s^m)^(1/s) (∫ u^s)^(1/s)` for `s ≥ s₀`. -/
def moserIterConst (γ s₀ C₁ m : ℝ) : ℝ :=
  (C₁ * s₀ ^ m) ^ (γ / (s₀ * (γ - 1))) * γ ^ (m * γ / (s₀ * (γ - 1) ^ 2))

@[simp] theorem moserIterConst_one_zero (γ s₀ : ℝ) : moserIterConst γ s₀ 1 0 = 1 := by
  simp [moserIterConst]

theorem moserIterConst_pos {γ s₀ C₁ m : ℝ} (hγ : 1 < γ) (hs₀ : 1 ≤ s₀) (hC₁ : 1 ≤ C₁) :
    0 < moserIterConst γ s₀ C₁ m :=
  mul_pos (Real.rpow_pos_of_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (by linarith) _)) _)
    (Real.rpow_pos_of_pos (by linarith) _)

private theorem geom_sum_le_inv {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq hr1.ne, inv_eq_one_div, ← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) (by linarith)

private theorem arith_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) * r ^ k ≤ r / (1 - r) ^ 2 := by
  have hid : ∀ m : ℕ, (1 - r) * (∑ k ∈ Finset.range m, (k : ℝ) * r ^ k) + (m : ℝ) * r ^ m =
      r * ∑ k ∈ Finset.range m, r ^ k := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ, pow_succ]
      linarith
  have h1 : (1 - r) * (∑ k ∈ Finset.range n, (k : ℝ) * r ^ k) ≤ r * (1 - r)⁻¹ := by
    have hnn : 0 ≤ (n : ℝ) * r ^ n := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr0 n)
    have h2 : (1 - r) * (∑ k ∈ Finset.range n, (k : ℝ) * r ^ k) ≤
        r * ∑ k ∈ Finset.range n, r ^ k := by linarith [hid n]
    exact h2.trans (mul_le_mul_of_nonneg_left (geom_sum_le_inv hr0 hr1 n) hr0)
  rw [le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 - r))]
  have h1' : (1 - r) * (1 - r) * (∑ k ∈ Finset.range n, (k : ℝ) * r ^ k) ≤ r := by
    calc (1 - r) * (1 - r) * (∑ k ∈ Finset.range n, (k : ℝ) * r ^ k)
        = (1 - r) * ((1 - r) * (∑ k ∈ Finset.range n, (k : ℝ) * r ^ k)) := by ring
      _ ≤ (1 - r) * (r * (1 - r)⁻¹) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = r := by field_simp [(by linarith : 1 - r ≠ 0)]
  linarith [show (∑ k ∈ Finset.range n, (k : ℝ) * r ^ k) * (1 - r) ^ 2 =
    (1 - r) * (1 - r) * (∑ k ∈ Finset.range n, (k : ℝ) * r ^ k) by ring]

/-- **Abstract Moser iteration (`L^{s₀} → L^∞`)**: if `u ≥ 1` is continuous on a compact metric
space with finite open-positive Borel measure `μ` and satisfies the iterative step
`(∫ u^{sγ})^(1/(sγ)) ≤ (C₁ s^m)^(1/s) (∫ u^s)^(1/s)` for all `s ≥ s₀`, then
`u x ≤ moserIterConst γ s₀ C₁ m * (∫ u^{s₀})^(1/s₀)`. -/
theorem moser_sup_le_of_step_L_s0 {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {γ s₀ C₁ m : ℝ} (hγ : 1 < γ) (hs₀ : 1 ≤ s₀) (hC₁ : 1 ≤ C₁) (hm : 0 < m)
    {u : X → ℝ} (hu_cont : Continuous u) (hu_ge : ∀ x, 1 ≤ u x)
    (hstep : ∀ s : ℝ, s₀ ≤ s →
      (∫ x, u x ^ (s * γ) ∂μ) ^ (1 / (s * γ)) ≤
        (C₁ * s ^ m) ^ (1 / s) * (∫ x, u x ^ s ∂μ) ^ (1 / s)) :
    ∀ x : X, u x ≤ moserIterConst γ s₀ C₁ m * (∫ y, u y ^ s₀ ∂μ) ^ (1 / s₀) := by
  have hγ0 : 0 < γ := by linarith
  have hs₀_pos : 0 < s₀ := by linarith
  let s : ℕ → ℝ := fun k ↦ s₀ * γ ^ k
  let J : ℕ → ℝ := fun k ↦ (∫ y, u y ^ s k ∂μ) ^ (1 / s k)
  have hs_ge : ∀ k, s₀ ≤ s k := fun k ↦ le_mul_of_one_le_right hs₀_pos.le (one_le_pow₀ hγ.le)
  have hs_pos : ∀ k, 0 < s k := fun k ↦ hs₀_pos.trans_le (hs_ge k)
  have hJ_nn : ∀ k, 0 ≤ J k := fun k ↦
    Real.rpow_nonneg (integral_nonneg fun y ↦ Real.rpow_nonneg (by linarith [hu_ge y]) _) _
  have hC₁s₀ : 1 ≤ C₁ * s₀ ^ m := one_le_mul_of_one_le_of_one_le hC₁ (Real.one_le_rpow hs₀ hm.le)
  have hrec : ∀ n : ℕ, J n ≤
      (C₁ * s₀ ^ m) ^ ((1 / s₀) * ∑ k ∈ Finset.range n, (γ⁻¹) ^ k) *
        γ ^ ((m / s₀) * ∑ k ∈ Finset.range n, (k : ℝ) * (γ⁻¹) ^ k) * J 0 := fun n ↦ by
    induction n with
    | zero => simp [J, s]
    | succ n ih =>
      have hs_succ : s (n + 1) = s n * γ := by simp only [s, pow_succ]; ring
      have h1 : J (n + 1) ≤ (C₁ * (s n) ^ m) ^ (1 / s n) * J n := by
        simpa only [J, hs_succ] using hstep (s n) (hs_ge n)
      have hfac : (C₁ * (s n) ^ m) ^ (1 / s n) =
          (C₁ * s₀ ^ m) ^ ((1 / s₀) * (γ⁻¹) ^ n) * γ ^ ((m / s₀) * ((n : ℝ) * (γ⁻¹) ^ n)) := by
        have hsn_inv : 1 / s n = (1 / s₀) * (γ⁻¹) ^ n := by
          simp only [s, inv_pow]; field_simp [hs₀_pos.ne', hγ0.ne']
        rw [show C₁ * (s n) ^ m = (C₁ * s₀ ^ m) * (γ ^ n) ^ m by
            rw [show s n = s₀ * γ ^ n from rfl,
              Real.mul_rpow hs₀_pos.le (pow_nonneg hγ0.le n)]; ring,
          Real.mul_rpow (by linarith) (Real.rpow_nonneg (pow_nonneg hγ0.le n) m),
          ← Real.rpow_natCast γ n, ← Real.rpow_mul hγ0.le, ← Real.rpow_mul hγ0.le, hsn_inv]
        congr 1; congr 1; ring
      calc J (n + 1) ≤ (C₁ * (s n) ^ m) ^ (1 / s n) * J n := h1
        _ ≤ (C₁ * (s n) ^ m) ^ (1 / s n) *
              ((C₁ * s₀ ^ m) ^ ((1 / s₀) * ∑ k ∈ Finset.range n, (γ⁻¹) ^ k) *
                γ ^ ((m / s₀) * ∑ k ∈ Finset.range n, (k : ℝ) * (γ⁻¹) ^ k) * J 0) :=
            mul_le_mul_of_nonneg_left ih (Real.rpow_nonneg (mul_nonneg (by linarith)
              (Real.rpow_nonneg (hs_pos n).le _)) _)
        _ = (C₁ * s₀ ^ m) ^ ((1 / s₀) * ∑ k ∈ Finset.range (n + 1), (γ⁻¹) ^ k) *
              γ ^ ((m / s₀) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * (γ⁻¹) ^ k) * J 0 := by
            rw [hfac, Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add,
              Real.rpow_add (by linarith : 0 < C₁ * s₀ ^ m), Real.rpow_add hγ0]
            ring
  have hbound_n : ∀ n : ℕ, J n ≤ moserIterConst γ s₀ C₁ m * J 0 := fun n ↦ by
    have hr0 : 0 ≤ γ⁻¹ := inv_nonneg.mpr hγ0.le
    have hr1 : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
    have hsum1 : (1 / s₀) * ∑ k ∈ Finset.range n, (γ⁻¹) ^ k ≤ γ / (s₀ * (γ - 1)) := by
      calc (1 / s₀) * ∑ k ∈ Finset.range n, (γ⁻¹) ^ k
          ≤ (1 / s₀) * (1 - γ⁻¹)⁻¹ :=
            mul_le_mul_of_nonneg_left (geom_sum_le_inv hr0 hr1 n) (one_div_nonneg.mpr hs₀_pos.le)
        _ = γ / (s₀ * (γ - 1)) := by field_simp [hs₀_pos.ne', hγ0.ne', (by linarith : γ - 1 ≠ 0)]
    have hsum2 : (m / s₀) * ∑ k ∈ Finset.range n, (k : ℝ) * (γ⁻¹) ^ k ≤
        m * γ / (s₀ * (γ - 1) ^ 2) := by
      calc (m / s₀) * ∑ k ∈ Finset.range n, (k : ℝ) * (γ⁻¹) ^ k
          ≤ (m / s₀) * (γ⁻¹ / (1 - γ⁻¹) ^ 2) :=
            mul_le_mul_of_nonneg_left (arith_geom_sum_le hr0 hr1 n) (div_pos hm hs₀_pos).le
        _ = m * γ / (s₀ * (γ - 1) ^ 2) := by
            field_simp [hs₀_pos.ne', hγ0.ne', (by linarith : γ - 1 ≠ 0)]
    refine (hrec n).trans (mul_le_mul_of_nonneg_right ?_ (hJ_nn 0))
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hC₁s₀ hsum1)
      (Real.rpow_le_rpow_of_exponent_le hγ.le hsum2)
      (Real.rpow_nonneg hγ0.le _) (Real.rpow_nonneg (by linarith) _)
  intro x₀
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  by_cases hc0 : c ≤ 0
  · exact hc0.trans (mul_nonneg (moserIterConst_pos hγ hs₀ hC₁).le
      (by simpa only [J, s, pow_zero, mul_one] using hJ_nn 0))
  push Not at hc0
  have hopen : IsOpen {y : X | c < u y} := isOpen_lt continuous_const hu_cont
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hc
  have hμb : 0 < μ.real (Metric.ball x₀ δ) :=
    ENNReal.toReal_pos
      (Measure.IsOpenPosMeasure.open_pos (Metric.ball x₀ δ) Metric.isOpen_ball
        (Metric.nonempty_ball.mpr hδ))
      (measure_ne_top μ _)
  have hlow : ∀ n : ℕ, c * (μ.real (Metric.ball x₀ δ)) ^ (1 / s n) ≤
      moserIterConst γ s₀ C₁ m * J 0 := fun n ↦ by
    have hle_int : c ^ s n * μ.real (Metric.ball x₀ δ) ≤ ∫ y, u y ^ s n ∂μ := by
      have hi : Integrable (fun y ↦ u y ^ s n) μ :=
        (hu_cont.rpow_const fun y ↦ Or.inl (by linarith [hu_ge y])).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc c ^ s n * μ.real (Metric.ball x₀ δ)
          = ∫ _ in Metric.ball x₀ δ, c ^ s n ∂μ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in Metric.ball x₀ δ, u y ^ s n ∂μ :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top μ _)) hi.integrableOn
              measurableSet_ball fun y hy ↦ Real.rpow_le_rpow hc0.le (hball hy).le (hs_pos n).le
        _ ≤ ∫ y, u y ^ s n ∂μ :=
            setIntegral_le_integral hi (Eventually.of_forall fun y ↦
              Real.rpow_nonneg (by linarith [hu_ge y]) _)
    have hpow := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hc0.le _) hμb.le) hle_int
      (one_div_nonneg.mpr (hs_pos n).le)
    rw [Real.mul_rpow (Real.rpow_nonneg hc0.le _) hμb.le, ← Real.rpow_mul hc0.le,
      mul_one_div_cancel (hs_pos n).ne', Real.rpow_one] at hpow
    exact hpow.trans (hbound_n n)
  have hlim : Tendsto (fun n : ℕ ↦ c * (μ.real (Metric.ball x₀ δ)) ^ (1 / s n)) atTop (𝓝 c) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / s n) atTop (𝓝 0) := by
      simpa only [s, one_div, mul_inv, inv_pow, mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hγ0.le)
          (inv_lt_one_of_one_lt₀ hγ)).const_mul s₀⁻¹
    simpa only [Real.rpow_zero, mul_one, Function.comp_apply] using
      (((Real.continuousAt_const_rpow hμb.ne').tendsto.comp hinv).const_mul c)
  have hres := le_of_tendsto hlim (Eventually.of_forall hlow)
  simpa only [J, s, pow_zero, mul_one] using hres

/-- **Abstract Moser iteration (`L¹ → L^∞`, with absorption)**: under the hypotheses of
`moser_sup_le_of_step_L_s0`, `u x ≤ (moserIterConst γ s₀ C₁ m) ^ s₀ * ∫ y, u y ∂μ`. -/
theorem moser_sup_le_of_step {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {γ s₀ C₁ m : ℝ} (hγ : 1 < γ) (hs₀ : 1 ≤ s₀) (hC₁ : 1 ≤ C₁) (hm : 0 < m)
    {u : X → ℝ} (hu_cont : Continuous u) (hu_ge : ∀ x, 1 ≤ u x)
    (hstep : ∀ s : ℝ, s₀ ≤ s →
      (∫ x, u x ^ (s * γ) ∂μ) ^ (1 / (s * γ)) ≤
        (C₁ * s ^ m) ^ (1 / s) * (∫ x, u x ^ s ∂μ) ^ (1 / s)) :
    ∀ x : X, u x ≤ (moserIterConst γ s₀ C₁ m) ^ s₀ * ∫ y, u y ∂μ := by
  intro x
  have hs₀_pos : 0 < s₀ := by linarith
  obtain ⟨xmax, _, hmax⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ x⟩ hu_cont.continuousOn
  set M_sup := u xmax
  have hM1 : 1 ≤ M_sup := hu_ge xmax
  have hM0 : 0 < M_sup := by linarith
  have hu_le_M : ∀ y : X, u y ≤ M_sup := fun y ↦ hmax (mem_univ y)
  have hint_u : Integrable u μ :=
    hu_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)
  have hint_s0 : ∫ y, u y ^ s₀ ∂μ ≤ M_sup ^ (s₀ - 1) * ∫ y, u y ∂μ := by
    have hi : Integrable (fun y ↦ u y ^ s₀) μ :=
      (hu_cont.rpow_const fun y ↦ Or.inl (by linarith [hu_ge y])).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc ∫ y, u y ^ s₀ ∂μ
        ≤ ∫ y, M_sup ^ (s₀ - 1) * u y ∂μ := by
          refine integral_mono hi (hint_u.const_mul _) fun y ↦ ?_
          have hy0 : 0 < u y := by linarith [hu_ge y]
          calc u y ^ s₀ = u y ^ (s₀ - 1) * u y := by
                rw [← Real.rpow_add_one hy0.ne', sub_add_cancel]
            _ ≤ M_sup ^ (s₀ - 1) * u y :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hy0.le (hu_le_M y) (by linarith)) hy0.le
      _ = M_sup ^ (s₀ - 1) * ∫ y, u y ∂μ := integral_const_mul _ _
  have hstep0 := moser_sup_le_of_step_L_s0 hγ hs₀ hC₁ hm hu_cont hu_ge hstep xmax
  set K := moserIterConst γ s₀ C₁ m
  have hK0 : 0 < K := moserIterConst_pos hγ hs₀ hC₁
  have hI1_nn : 0 ≤ ∫ y, u y ∂μ :=
    integral_nonneg (show ∀ y, (0 : ℝ) ≤ u y from fun y ↦ by linarith [hu_ge y])
  have hM_le : M_sup ≤ K * M_sup ^ ((s₀ - 1) / s₀) * (∫ y, u y ∂μ) ^ (1 / s₀) := by
    calc M_sup ≤ K * (∫ y, u y ^ s₀ ∂μ) ^ (1 / s₀) := hstep0
      _ ≤ K * (M_sup ^ (s₀ - 1) * ∫ y, u y ∂μ) ^ (1 / s₀) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (integral_nonneg fun y ↦ Real.rpow_nonneg (by linarith [hu_ge y]) _)
              hint_s0 (one_div_nonneg.mpr hs₀_pos.le)) hK0.le
      _ = K * M_sup ^ ((s₀ - 1) / s₀) * (∫ y, u y ∂μ) ^ (1 / s₀) := by
          rw [Real.mul_rpow (Real.rpow_nonneg hM0.le _) hI1_nn, ← Real.rpow_mul hM0.le,
            mul_one_div, mul_assoc]
  have hdiv : M_sup ^ (1 / s₀) ≤ K * (∫ y, u y ∂μ) ^ (1 / s₀) := by
    have hpow_pos : 0 < M_sup ^ ((s₀ - 1) / s₀) := Real.rpow_pos_of_pos hM0 _
    refine le_of_mul_le_mul_right ?_ hpow_pos
    calc M_sup ^ (1 / s₀) * M_sup ^ ((s₀ - 1) / s₀)
        = M_sup := by
          rw [← Real.rpow_add hM0,
            show 1 / s₀ + (s₀ - 1) / s₀ = 1 by field_simp [hs₀_pos.ne']; ring, Real.rpow_one]
      _ ≤ K * (∫ y, u y ∂μ) ^ (1 / s₀) * M_sup ^ ((s₀ - 1) / s₀) := by linarith
  have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hM0.le _) hdiv hs₀_pos.le
  rw [← Real.rpow_mul hM0.le, one_div_mul_cancel hs₀_pos.ne', Real.rpow_one,
    Real.mul_rpow hK0.le (Real.rpow_nonneg hI1_nn _), ← Real.rpow_mul hI1_nn,
    one_div_mul_cancel hs₀_pos.ne', Real.rpow_one] at hfinal
  exact (hu_le_M x).trans hfinal

end AbstractMoser

/-! ### 2. Moser Version 1 (`Δ u ≥ -B`) and Version 2 (weighted energy) -/

section MoserApplications

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E]
  [IsManifold I ∞ M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [I.Boundaryless] in
/-- Smoothness of `x ↦ u(x)^α` for a positive `C¹` function `u`. -/
theorem contMDiff_rpow_of_pos {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) (hu_pos : ∀ x, 0 < u x)
    (α : ℝ) : ContMDiff I 𝓘(ℝ) 1 (fun x ↦ u x ^ α) := by
  intro x
  have hφ : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 1 (fun t : ℝ ↦ t ^ α) (u x) :=
    contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_rpow_const_of_ne (hu_pos x).ne')
  exact hφ.comp x (hu x)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [I.Boundaryless] in
/-- Gradient chain rule for real powers: `∇(u^α)(x) = (α u(x)^{α-1}) • ∇u(x)` when `u(x) > 0`. -/
theorem mgradient_rpow {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) (hu_pos : ∀ x, 0 < u x)
    (α : ℝ) (x : M) :
    mgradient I (fun y ↦ u y ^ α) x = (α * u x ^ (α - 1)) • mgradient I u x := by
  symm; rw [eq_mgradient_iff]
  intro v
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * u x ^ (α - 1)) (u x) :=
    Real.hasDerivAt_rpow_const (Or.inl (hu_pos x).ne')
  have hcomp := mvfderiv_scalar_comp (I := I) (g := u) (φ := fun t : ℝ ↦ t ^ α)
    (hu.mdifferentiable (by simp) x) hd.differentiableAt
  rw [real_inner_smul_left, inner_mgradient, ← smul_eq_mul, ← smul_apply,
    ← hd.deriv, ← hcomp]; rfl

/-- Explicit Moser Version 1 constant (`Δ u ≥ -B`, `u ≥ 1`, `Ric ≥ (d - 1) K g`). -/
def moserV1Const (d : ℕ) (K V B : ℝ) : ℝ :=
  (moserIterConst ((d : ℝ) / ((d : ℝ) - 1)) 2
    (max 1 (sobolevConst d K V * (B / 2 + 1))) 1) ^ (2 : ℝ)

theorem moserV1Const_pos {d : ℕ} (hd : 2 ≤ d) (K V B : ℝ) :
    0 < moserV1Const d K V B := by
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hβ : 1 < (d : ℝ) / ((d : ℝ) - 1) := (one_lt_div hd1).mpr (by linarith)
  exact Real.rpow_pos_of_pos (moserIterConst_pos hβ (by norm_num) (le_max_left _ _)) _

/-- **Moser Iteration (Version 1)**: on a compact boundaryless smooth Riemannian manifold `(M, g)`
of dimension `d ≥ 2` with `Ric ≥ (d - 1) K g` (`K > 0`), any `C²` function `u ≥ 1` satisfying
`Δ u ≥ -B` (`B ≥ 0`) obeys `u(x) ≤ moserV1Const d K (Vol M) B * ∫ u dV`. -/
theorem moser_sup_le_of_laplace_ge (hdim : 2 ≤ Module.finrank ℝ E) {K B : ℝ} (hK : 0 < K)
    (hB : 0 ≤ B)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hu_ge : ∀ x, 1 ≤ u x)
    (hlap : ∀ x, -B ≤ laplaceBeltrami I u x) :
    let μ := TauCeti.riemannianVolume I M
    ∀ x : M, u x ≤ moserV1Const (Module.finrank ℝ E) K (μ.real univ) B * ∫ y, u y ∂μ := by
  intro μ x
  have : Nonempty M := ⟨x⟩
  let d := Module.finrank ℝ E
  set V := μ.real univ
  have hV : 0 < V := riemannianVolume_univ_pos (I := I)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdim
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  set β := (d : ℝ) / ((d : ℝ) - 1)
  have hβ : 1 < β := (one_lt_div hd1).mpr (by linarith)
  set C_S := sobolevConst d K V
  have hC_S : 0 < C_S := sobolevConst_pos d K hV
  set C₁ := max 1 (C_S * (B / 2 + 1))
  have hu1 : ContMDiff I 𝓘(ℝ) 1 u := hu.of_le (by norm_num)
  have hu_pos : ∀ y, 0 < u y := fun y ↦ by linarith [hu_ge y]
  refine moser_sup_le_of_step (γ := β) (s₀ := 2) (C₁ := C₁) (m := 1) hβ (by norm_num)
    (le_max_left _ _) one_pos hu.continuous hu_ge (fun s hs ↦ ?_) x
  have hs0 : 0 < s := by linarith
  have hs1 : 0 < s - 1 := by linarith
  have hgrad_id : ∀ y : M, ‖mgradient I (fun z ↦ u z ^ (s / 2)) y‖ ^ 2 =
      (s ^ 2 / (4 * (s - 1))) *
        ⟪mgradient I (fun z ↦ u z ^ (s - 1)) y, mgradient I u y⟫_ℝ := fun y ↦ by
    rw [mgradient_rpow hu1 hu_pos (s / 2) y, mgradient_rpow hu1 hu_pos (s - 1) y,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ← Real.rpow_natCast (u y ^ (s / 2 - 1)),
      ← Real.rpow_mul (hu_pos y).le]
    have hexp : (s / 2 - 1) * (2 : ℕ) = s - 1 - 1 := by push_cast; ring
    rw [hexp]; field_simp [hs1.ne']; ring
  have hibp := integral_mul_laplaceBeltrami (I := I)
    (contMDiff_rpow_of_pos hu1 hu_pos (s - 1)) (HasCompactSupport.of_compactSpace _) hu
  have henergy : ∫ y, ‖mgradient I (fun z ↦ u z ^ (s / 2)) y‖ ^ 2 ∂μ ≤
      (B / 2) * s * ∫ y, u y ^ s ∂μ := by
    have hcoeff : s ^ 2 / (4 * (s - 1)) ≤ s / 2 := by
      rw [div_le_div_iff₀ (by linarith) two_pos]; nlinarith
    have hneg_lap : ∫ y, ⟪mgradient I (fun z ↦ u z ^ (s - 1)) y, mgradient I u y⟫_ℝ ∂μ ≤
        B * ∫ y, u y ^ s ∂μ := by
      have h1 : ∫ y, ⟪mgradient I (fun z ↦ u z ^ (s - 1)) y, mgradient I u y⟫_ℝ ∂μ =
          ∫ y, u y ^ (s - 1) * (-laplaceBeltrami I u y) ∂μ := by
        have := congrArg Neg.neg hibp; simp only [neg_neg] at this
        rw [← this, ← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      rw [h1]
      have hi1 : Integrable (fun y ↦ u y ^ (s - 1) * (-laplaceBeltrami I u y)) μ :=
        (((hu.continuous.rpow_const fun y ↦ Or.inl (hu_pos y).ne').mul
          (continuous_laplaceBeltrami hu).neg)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun y ↦ B * u y ^ s) μ :=
        (continuous_const.mul (hu.continuous.rpow_const fun y ↦
          Or.inl (hu_pos y).ne')).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc ∫ y, u y ^ (s - 1) * (-laplaceBeltrami I u y) ∂μ
          ≤ ∫ y, B * u y ^ s ∂μ := by
            refine integral_mono hi1 hi2 fun y ↦ ?_
            have hle1 : u y ^ (s - 1) ≤ u y ^ s :=
              Real.rpow_le_rpow_of_exponent_le (hu_ge y) (by linarith)
            have hle2 : -laplaceBeltrami I u y ≤ B := by linarith [hlap y]
            have h1' : u y ^ (s - 1) * (-laplaceBeltrami I u y) ≤ u y ^ (s - 1) * B :=
              mul_le_mul_of_nonneg_left hle2 (Real.rpow_nonneg (hu_pos y).le _)
            have h2' : u y ^ (s - 1) * B ≤ u y ^ s * B := mul_le_mul_of_nonneg_right hle1 hB
            linarith
        _ = B * ∫ y, u y ^ s ∂μ := integral_const_mul _ _
    simp_rw [hgrad_id, integral_const_mul]
    have hnn_int : 0 ≤ ∫ y, ⟪mgradient I (fun z ↦ u z ^ (s - 1)) y, mgradient I u y⟫_ℝ ∂μ := by
      have hsub_nn : ∀ y, 0 ≤ ⟪mgradient I (fun z ↦ u z ^ (s - 1)) y, mgradient I u y⟫_ℝ :=
        fun y ↦ by
          rw [mgradient_rpow hu1 hu_pos (s - 1) y, real_inner_smul_left, real_inner_self_eq_norm_sq]
          exact mul_nonneg (mul_nonneg hs1.le (Real.rpow_nonneg (hu_pos y).le _)) (sq_nonneg _)
      exact integral_nonneg hsub_nn
    calc s ^ 2 / (4 * (s - 1)) *
          ∫ y, ⟪mgradient I (fun z ↦ u z ^ (s - 1)) y, mgradient I u y⟫_ℝ ∂μ
        ≤ (s / 2) * (B * ∫ y, u y ^ s ∂μ) :=
          mul_le_mul hcoeff hneg_lap hnn_int (by linarith)
      _ = (B / 2) * s * ∫ y, u y ^ s ∂μ := by ring
  have hsob := sobolev_inequality_of_ricci_ge hdim hK hRic
    (contMDiff_rpow_of_pos hu1 hu_pos (s / 2))
  change (∫ y, |u y ^ (s / 2)| ^ (2 * β) ∂μ) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
    C_S * (∫ y, ‖mgradient I (fun z ↦ u z ^ (s / 2)) y‖ ^ 2 ∂μ + ∫ y, (u y ^ (s / 2)) ^ 2 ∂μ)
    at hsob
  have hpow_lhs : ∀ y : M, |u y ^ (s / 2)| ^ (2 * β) = u y ^ (s * β) := fun y ↦ by
    rw [abs_of_pos (Real.rpow_pos_of_pos (hu_pos y) _), ← Real.rpow_mul (hu_pos y).le]
    congr 1; ring
  have hpow_rhs : ∀ y : M, (u y ^ (s / 2)) ^ 2 = u y ^ s := fun y ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hu_pos y).le]
    congr 1; push_cast; ring
  simp_rw [hpow_lhs, hpow_rhs] at hsob
  have hI_nn : 0 ≤ ∫ y, u y ^ s ∂μ := integral_nonneg fun y ↦ Real.rpow_nonneg (hu_pos y).le _
  have hstep_β : (∫ y, u y ^ (s * β) ∂μ) ^ (1 / β) ≤ (C₁ * s ^ (1 : ℝ)) * ∫ y, u y ^ s ∂μ := by
    have hinvβ : ((d : ℝ) - 1) / (d : ℝ) = 1 / β := by
      dsimp only [β]; field_simp [hd1.ne', (show (d : ℝ) ≠ 0 by linarith)]
    rw [← hinvβ]
    calc (∫ y, u y ^ (s * β) ∂μ) ^ (((d : ℝ) - 1) / (d : ℝ))
        ≤ C_S * (∫ y, ‖mgradient I (fun z ↦ u z ^ (s / 2)) y‖ ^ 2 ∂μ + ∫ y, u y ^ s ∂μ) := hsob
      _ ≤ C_S * ((B / 2) * s * ∫ y, u y ^ s ∂μ + ∫ y, u y ^ s ∂μ) :=
          mul_le_mul_of_nonneg_left (add_le_add henergy le_rfl) hC_S.le
      _ = (C_S * ((B / 2) * s + 1)) * ∫ y, u y ^ s ∂μ := by ring
      _ ≤ (C₁ * s ^ (1 : ℝ)) * ∫ y, u y ^ s ∂μ := by
          rw [Real.rpow_one]
          refine mul_le_mul_of_nonneg_right ?_ hI_nn
          have h1 : C_S * ((B / 2) * s + 1) ≤ C_S * (B / 2 + 1) * s := by nlinarith
          have h2 : C_S * (B / 2 + 1) * s ≤ C₁ * s :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hs0.le
          exact h1.trans h2
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (integral_nonneg fun y ↦ Real.rpow_nonneg (hu_pos y).le _) _)
    hstep_β (one_div_nonneg.mpr hs0.le)
  rw [← Real.rpow_mul (integral_nonneg fun y ↦ Real.rpow_nonneg (hu_pos y).le _),
    show 1 / β * (1 / s) = 1 / (s * β) by ring,
    Real.mul_rpow (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
      (by rw [Real.rpow_one]; linarith)) hI_nn] at hpow
  exact hpow

/-- Explicit Moser Version 2 constant for weighted energy
`∫ ‖∇(u^{q/2})‖² ≤ B q ∫ u^{q-1} w` with `‖w‖_{L^{2d}} ≤ M_r` and Sobolev constant `C_S`. -/
def moserV2Const (d : ℕ) (C_S V B M_r : ℝ) : ℝ :=
  let r : ℝ := 2 * (d : ℝ)
  let r' : ℝ := 2 * (d : ℝ) / (2 * (d : ℝ) - 1)
  let β : ℝ := (d : ℝ) / ((d : ℝ) - 1)
  let C₁ : ℝ := max 1 ((C_S * (B * M_r / r' + V ^ (1 / r))) ^ r')
  (moserIterConst (β / r') (2 * r') C₁ r') ^ (2 * r')

theorem moserV2Const_pos {d : ℕ} (hd : 2 ≤ d) (C_S V B M_r : ℝ) :
    0 < moserV2Const d C_S V B M_r := by
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h2d : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
  set r' := 2 * (d : ℝ) / (2 * (d : ℝ) - 1)
  set β := (d : ℝ) / ((d : ℝ) - 1)
  have hr' : 1 < r' := (one_lt_div h2d).mpr (by linarith)
  have hγ : 1 < β / r' := by
    have : β / r' = (2 * (d : ℝ) - 1) / (2 * (d : ℝ) - 2) := by
      dsimp only [β, r']; field_simp [hd_pos.ne', hd1.ne', h2d.ne']
    rw [this, one_lt_div (by linarith)]; linarith
  exact Real.rpow_pos_of_pos (moserIterConst_pos hγ (by linarith) (le_max_left _ _)) _

omit [I.Boundaryless] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] in
/-- **Moser Iteration (Version 2, weighted energy)**: given ANY `L² → L^{2β}` Sobolev inequality
with constant `C_S > 0` (`β = d / (d - 1)`), a continuous nonnegative weight `w` with
`(∫ w^(2d))^(1/(2d)) ≤ M_r`, and a `C¹` function `u ≥ 1` satisfying
`∫ ‖∇(u^{q/2})‖² ≤ B q ∫ u^{q-1} w` for all `q ≥ 2`, we have
`u(x) ≤ moserV2Const d C_S (Vol M) B M_r * ∫ u dV`. -/
theorem moser_sup_le_of_weighted_energy (hdim : 2 ≤ Module.finrank ℝ E) {C_S B M_r : ℝ}
    (hC_S : 0 < C_S) (hB : 0 ≤ B) (hM_r : 0 ≤ M_r)
    (hSob : ∀ {f : M → ℝ}, ContMDiff I 𝓘(ℝ) 1 f →
      let d := Module.finrank ℝ E
      let μ := TauCeti.riemannianVolume I M
      (∫ x, |f x| ^ (2 * ((d : ℝ) / ((d : ℝ) - 1))) ∂μ) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
        C_S * (∫ x, ‖mgradient I f x‖ ^ 2 ∂μ + ∫ x, (f x) ^ 2 ∂μ))
    {w : M → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_Lr : (∫ x, w x ^ (2 * (Module.finrank ℝ E : ℝ)) ∂TauCeti.riemannianVolume I M) ^
      (1 / (2 * (Module.finrank ℝ E : ℝ))) ≤ M_r)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) (hu_ge : ∀ x, 1 ≤ u x)
    (henergy : ∀ q : ℝ, 2 ≤ q →
      ∫ x, ‖mgradient I (fun y ↦ u y ^ (q / 2)) x‖ ^ 2 ∂TauCeti.riemannianVolume I M ≤
        B * q * ∫ x, u x ^ (q - 1) * w x ∂TauCeti.riemannianVolume I M) :
    let μ := TauCeti.riemannianVolume I M
    ∀ x : M, u x ≤ moserV2Const (Module.finrank ℝ E) C_S (μ.real univ) B M_r * ∫ y, u y ∂μ := by
  intro μ x
  have : Nonempty M := ⟨x⟩
  let d := Module.finrank ℝ E
  set V := μ.real univ
  have hV : 0 < V := riemannianVolume_univ_pos (I := I)
  have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdim
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h2d : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
  set r : ℝ := 2 * (d : ℝ)
  set r' : ℝ := 2 * (d : ℝ) / (2 * (d : ℝ) - 1)
  set β : ℝ := (d : ℝ) / ((d : ℝ) - 1)
  set γ : ℝ := β / r'
  have hr1 : 1 < r := by dsimp only [r]; linarith
  have hr'1 : 1 < r' := (one_lt_div h2d).mpr (by linarith)
  have hr'0 : 0 < r' := by linarith
  have hβ0 : 0 < β := div_pos hd_pos hd1
  have hγ : 1 < γ := by
    have : γ = (2 * (d : ℝ) - 1) / (2 * (d : ℝ) - 2) := by
      dsimp only [γ, β, r']; field_simp [hd_pos.ne', hd1.ne', h2d.ne']
    rw [this, one_lt_div (by linarith)]; linarith
  have hconj : r'.HolderConjugate r := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr'1, ?_⟩
    dsimp only [r, r']; field_simp [hd_pos.ne', h2d.ne']; ring
  set A₀ := C_S * (B * M_r / r' + V ^ (1 / r))
  have hA₀_nn : 0 ≤ A₀ := mul_nonneg hC_S.le
    (add_nonneg (div_nonneg (mul_nonneg hB hM_r) hr'0.le) (Real.rpow_nonneg hV.le _))
  set C₁ := max 1 (A₀ ^ r')
  have hu_pos : ∀ y, 0 < u y := fun y ↦ by linarith [hu_ge y]
  refine moser_sup_le_of_step (γ := γ) (s₀ := 2 * r') (C₁ := C₁) (m := r')
    hγ (by linarith) (le_max_left _ _) hr'0 hu.continuous hu_ge (fun s hs ↦ ?_) x
  set q := s / r'
  have hq2 : 2 ≤ q := (le_div_iff₀ hr'0).mpr hs
  have hq0 : 0 < q := by linarith
  have hs0 : 0 < s := by linarith
  have hqr'_eq : q * r' = s := div_mul_cancel₀ s hr'0.ne'
  have hqβ_eq : q * β = s * γ := by dsimp only [q, γ]; ring
  have huq_cont : Continuous fun y ↦ u y ^ q :=
    hu.continuous.rpow_const fun y ↦ Or.inl (hu_pos y).ne'
  have hholder_w : ∫ y, u y ^ (q - 1) * w y ∂μ ≤ M_r * (∫ y, u y ^ s ∂μ) ^ (1 / r') := by
    have hi1 : Integrable (fun y ↦ u y ^ (q - 1) * w y) μ :=
      ((hu.continuous.rpow_const fun y ↦ Or.inl (hu_pos y).ne').mul
        hw_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun y ↦ u y ^ q * w y) μ :=
      (huq_cont.mul hw_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hle1 : ∫ y, u y ^ (q - 1) * w y ∂μ ≤ ∫ y, u y ^ q * w y ∂μ :=
      integral_mono hi1 hi2 fun y ↦ mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (hu_ge y) (by linarith)) (hw_nn y)
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hconj
      (Eventually.of_forall fun y ↦ Real.rpow_nonneg (hu_pos y).le _)
      (Eventually.of_forall hw_nn)
      (huq_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hw_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have hpow_s : ∀ y, (u y ^ q) ^ r' = u y ^ s := fun y ↦ by
      rw [← Real.rpow_mul (hu_pos y).le, hqr'_eq]
    simp_rw [hpow_s] at hcs
    calc ∫ y, u y ^ (q - 1) * w y ∂μ
        ≤ (∫ y, u y ^ s ∂μ) ^ (1 / r') * (∫ y, w y ^ r ∂μ) ^ (1 / r) := hle1.trans hcs
      _ ≤ (∫ y, u y ^ s ∂μ) ^ (1 / r') * M_r :=
          mul_le_mul_of_nonneg_left hw_Lr
            (Real.rpow_nonneg (integral_nonneg fun y ↦ Real.rpow_nonneg (hu_pos y).le _) _)
      _ = M_r * (∫ y, u y ^ s ∂μ) ^ (1 / r') := mul_comm _ _
  have hholder_1 : ∫ y, u y ^ q ∂μ ≤ V ^ (1 / r) * (∫ y, u y ^ s ∂μ) ^ (1 / r') := by
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hconj
      (Eventually.of_forall fun y ↦ Real.rpow_nonneg (hu_pos y).le _)
      (Eventually.of_forall fun _ ↦ zero_le_one)
      (huq_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((continuous_const : Continuous fun _ : M ↦ (1 : ℝ)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    have hpow_s : ∀ y, (u y ^ q) ^ r' = u y ^ s := fun y ↦ by
      rw [← Real.rpow_mul (hu_pos y).le, hqr'_eq]
    simp_rw [mul_one, hpow_s, Real.one_rpow, integral_const, smul_eq_mul, mul_one] at hcs
    exact hcs.trans_eq (mul_comm _ _)
  have hsob := hSob (contMDiff_rpow_of_pos hu hu_pos (q / 2))
  change (∫ y, |u y ^ (q / 2)| ^ (2 * β) ∂μ) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
    C_S * (∫ y, ‖mgradient I (fun z ↦ u z ^ (q / 2)) y‖ ^ 2 ∂μ + ∫ y, (u y ^ (q / 2)) ^ 2 ∂μ)
    at hsob
  have hpow_lhs : ∀ y : M, |u y ^ (q / 2)| ^ (2 * β) = u y ^ (s * γ) := fun y ↦ by
    rw [abs_of_pos (Real.rpow_pos_of_pos (hu_pos y) _), ← Real.rpow_mul (hu_pos y).le,
      show q / 2 * (2 * β) = q * β by ring, hqβ_eq]
  have hpow_rhs : ∀ y : M, (u y ^ (q / 2)) ^ 2 = u y ^ q := fun y ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hu_pos y).le]
    congr 1; push_cast; ring
  simp_rw [hpow_lhs, hpow_rhs] at hsob
  have hIs_nn : 0 ≤ (∫ y, u y ^ s ∂μ) ^ (1 / r') :=
    Real.rpow_nonneg (integral_nonneg fun y ↦ Real.rpow_nonneg (hu_pos y).le _) _
  have hstep_β : (∫ y, u y ^ (s * γ) ∂μ) ^ (1 / β) ≤ (A₀ * s) * (∫ y, u y ^ s ∂μ) ^ (1 / r') := by
    have hinvβ : ((d : ℝ) - 1) / (d : ℝ) = 1 / β := by
      dsimp only [β]; field_simp [hd1.ne', hd_pos.ne']
    rw [← hinvβ]
    calc (∫ y, u y ^ (s * γ) ∂μ) ^ (((d : ℝ) - 1) / (d : ℝ))
        ≤ C_S * (∫ y, ‖mgradient I (fun z ↦ u z ^ (q / 2)) y‖ ^ 2 ∂μ + ∫ y, u y ^ q ∂μ) := hsob
      _ ≤ C_S * (B * q * (M_r * (∫ y, u y ^ s ∂μ) ^ (1 / r')) +
            V ^ (1 / r) * (∫ y, u y ^ s ∂μ) ^ (1 / r')) :=
          mul_le_mul_of_nonneg_left
            (add_le_add ((henergy q hq2).trans
              (mul_le_mul_of_nonneg_left hholder_w (mul_nonneg hB hq0.le))) hholder_1) hC_S.le
      _ = C_S * (B * M_r / r' * s + V ^ (1 / r)) * (∫ y, u y ^ s ∂μ) ^ (1 / r') := by
          dsimp only [q]; ring
      _ ≤ (A₀ * s) * (∫ y, u y ^ s ∂μ) ^ (1 / r') := by
          refine mul_le_mul_of_nonneg_right ?_ hIs_nn
          have hs1 : 1 ≤ s := by linarith
          have hV_le : V ^ (1 / r) ≤ V ^ (1 / r) * s :=
            le_mul_of_one_le_right (Real.rpow_nonneg hV.le _) hs1
          dsimp only [A₀]; nlinarith
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (integral_nonneg fun y ↦ Real.rpow_nonneg (hu_pos y).le _) _)
    hstep_β (div_pos hr'0 hs0).le
  rw [← Real.rpow_mul (integral_nonneg fun y ↦ Real.rpow_nonneg (hu_pos y).le _),
    show 1 / β * (r' / s) = 1 / (s * γ) by dsimp only [γ]; field_simp [hβ0.ne', hr'0.ne', hs0.ne'],
    Real.mul_rpow (mul_nonneg hA₀_nn hs0.le) hIs_nn,
    ← Real.rpow_mul (integral_nonneg fun y ↦ Real.rpow_nonneg (hu_pos y).le _),
    show 1 / r' * (r' / s) = 1 / s by field_simp [hr'0.ne', hs0.ne'],
    Real.mul_rpow hA₀_nn hs0.le, show r' / s = r' * (1 / s) by ring,
    Real.rpow_mul hA₀_nn, Real.rpow_mul hs0.le,
    ← Real.mul_rpow (Real.rpow_nonneg hA₀_nn _) (Real.rpow_nonneg hs0.le _)] at hpow
  exact hpow.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hA₀_nn _) (Real.rpow_nonneg hs0.le _))
      (mul_le_mul_of_nonneg_right (le_max_right 1 (A₀ ^ r')) (Real.rpow_nonneg hs0.le _))
      (one_div_nonneg.mpr hs0.le))
    (Real.rpow_nonneg (integral_nonneg fun y ↦ Real.rpow_nonneg (hu_pos y).le _) _))

/-- Convenience corollary of `moser_sup_le_of_weighted_energy` using
`sobolev_inequality_of_ricci_ge` under `Ric ≥ (d - 1) K g` (`K > 0`). -/
theorem moser_sup_le_of_weighted_energy_of_ricci_ge (hdim : 2 ≤ Module.finrank ℝ E)
    {K B M_r : ℝ} (hK : 0 < K) (hB : 0 ≤ B) (hM_r : 0 ≤ M_r)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * K * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {w : M → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_Lr : (∫ x, w x ^ (2 * (Module.finrank ℝ E : ℝ)) ∂TauCeti.riemannianVolume I M) ^
      (1 / (2 * (Module.finrank ℝ E : ℝ))) ≤ M_r)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 1 u) (hu_ge : ∀ x, 1 ≤ u x)
    (henergy : ∀ q : ℝ, 2 ≤ q →
      ∫ x, ‖mgradient I (fun y ↦ u y ^ (q / 2)) x‖ ^ 2 ∂TauCeti.riemannianVolume I M ≤
        B * q * ∫ x, u x ^ (q - 1) * w x ∂TauCeti.riemannianVolume I M) :
    let d := Module.finrank ℝ E
    let μ := TauCeti.riemannianVolume I M
    ∀ x : M, u x ≤
      moserV2Const d (sobolevConst d K (μ.real univ)) (μ.real univ) B M_r * ∫ y, u y ∂μ :=
  fun x ↦
    have : Nonempty M := ⟨x⟩
    moser_sup_le_of_weighted_energy hdim
      (sobolevConst_pos _ _ (riemannianVolume_univ_pos (I := I))) hB hM_r
      (fun hf ↦ sobolev_inequality_of_ricci_ge hdim hK hRic hf)
      hw_cont hw_nn hw_Lr hu hu_ge henergy x

end MoserApplications

end TauCeti.Manifold
