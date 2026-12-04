/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Distribution.TestFunction.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.BumpFunction.LipschitzCutoff
import TauCeti.Analysis.Sobolev.FiniteMeasure
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.SpecificLimits.FastGeometric
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Local `L^∞` Boundedness for Quasilinear `p`-Laplace Eigenvalue Equations

This module proves a unified local `L^∞` bound via De Giorgi iteration for weak solutions
`u ∈ W^{1,p}(Ω)` (`1 < p < ∞`, any dimension `n + 1 ≥ 1`) of quasilinear divergence-form
elliptic equations
`-div(A(x, ∇u)) = f(x)`
under `p`-ellipticity `c₁ ‖ξ‖^p ≤ ⟪A(x, ξ), ξ⟫`, `(p - 1)`-growth `‖A(x, ξ)‖ ≤ c₂ ‖ξ‖^{p-1}`,
and eigenfunction-type right-hand side growth `|f(x)| ≤ Λ |u(x)|^{p-1}`.

Using the finite-measure Sobolev embedding on balls
(`TauCeti.W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt`), the argument handles
all exponents `1 < p < ∞` (subcritical, critical, and supercritical) and all dimensions `n + 1 ≥ 1`
uniformly without case splitting, testing the weak equation against `ψ^m (u - l)_+` with integer
exponent `m = ⌈p⌉₊` and concluding via fast geometric convergence
(`TauCeti.tendsto_atTop_zero_of_le_mul_pow_mul_rpow`).

## Main declarations

* `TauCeti.PDE.exists_ae_le_of_weakPLaplaceStruct`: one-sided local `L^∞` upper bound on
  `B(x₀, R / 2)`.
* `TauCeti.PDE.exists_ae_abs_le_of_weakPLaplaceStruct`: two-sided local `L^∞` bound on
  `B(x₀, R / 2)`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

/-! ### 1. Elementary Real Inequalities, Hölder, and Cutoff Helpers -/

section Helpers

/-- Elementary power-sum bound `(a + b)^r ≤ 2^r * (a^r + b^r)` for `a, b ≥ 0` and `r > 0`. -/
private lemma add_rpow_le_two_rpow_mul_add {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have hmax : a + b ≤ 2 * max a b := by
    have := le_max_left a b
    have := le_max_right a b
    linarith
  have h1 := Real.rpow_le_rpow (add_nonneg ha hb) hmax hr.le
  rw [Real.mul_rpow zero_le_two (le_max_of_le_left ha)] at h1
  have h2 : max a b ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha r)
    · rw [max_eq_left hba]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb r)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg zero_le_two r))

/-- For `a, b ≥ 0` and `p > 1`, `a^(p-1) * b ≤ a^p + b^p`. -/
private lemma rpow_sub_one_mul_le_add_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) :
    a ^ (p - 1) * b ≤ a ^ p + b ^ p := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rcases le_total b a with hba | hab
  · have h1 := mul_le_mul_of_nonneg_left hba (Real.rpow_nonneg ha (p - 1))
    have h2 : a ^ (p - 1) * a = a ^ p := by
      rcases eq_or_lt_of_le ha with rfl | ha0
      · rw [mul_zero, Real.zero_rpow (by linarith : p ≠ 0)]
      · rw [← Real.rpow_add_one ha0.ne', sub_add_cancel]
    linarith [Real.rpow_nonneg hb p]
  · have h1 := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha hab hp1.le) hb
    have h2 : b ^ (p - 1) * b = b ^ p := by
      rcases eq_or_lt_of_le hb with rfl | hb0
      · rw [mul_zero, Real.zero_rpow (by linarith : p ≠ 0)]
      · rw [← Real.rpow_add_one hb0.ne', sub_add_cancel]
    linarith [Real.rpow_nonneg ha p]

/-- Weighted Young inequality: `c * a^(p-1) * b ≤ ε * a^p + C * b^p`. -/
private lemma young_rpow_bound {p ε c : ℝ} (hp : 1 < p) (hε : 0 < ε) (hc : 0 ≤ c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      c * a ^ (p - 1) * b ≤ ε * a ^ p + C * b ^ p := by
  set q : ℝ := p / (p - 1)
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < q := div_pos hp0 hp1
  have hconj : Real.HolderConjugate q p :=
    Real.holderConjugate_iff.mpr ⟨by dsimp only [q]; rw [one_lt_div hp1]; linarith,
      by dsimp only [q]; field_simp [hp0.ne', hp1.ne']; ring⟩
  set t : ℝ := (ε * q) ^ (1 / q)
  have ht0 : 0 < t := Real.rpow_pos_of_pos (mul_pos hε hq0) _
  set C : ℝ := (c / t) ^ p / p
  refine ⟨C, by positivity, fun a b ha hb ↦ ?_⟩
  have hY := Real.young_inequality_of_nonneg (a := t * a ^ (p - 1)) (b := c / t * b)
    (mul_nonneg ht0.le (Real.rpow_nonneg ha _)) (mul_nonneg (div_nonneg hc ht0.le) hb) hconj
  have hlhs : t * a ^ (p - 1) * (c / t * b) = c * a ^ (p - 1) * b := by field_simp [ht0.ne']
  have hterm1 : (t * a ^ (p - 1)) ^ q / q = ε * a ^ p := by
    rw [Real.mul_rpow ht0.le (Real.rpow_nonneg ha _), ← Real.rpow_mul (mul_pos hε hq0).le,
      one_div_mul_cancel hq0.ne', Real.rpow_one, ← Real.rpow_mul ha,
      show (p - 1) * q = p by dsimp only [q]; field_simp [hp1.ne']]
    field_simp [hq0.ne']
  have hterm2 : (c / t * b) ^ p / p = C * b ^ p := by
    rw [Real.mul_rpow (div_nonneg hc ht0.le) hb]; dsimp only [C]; ring
  linarith

/-- Cutoff-weighted Young bound for integer cutoff power `m ≥ p`, `m ≥ 2`. -/
private lemma young_cutoff_pow_bound {p ε c : ℝ} (hp : 1 < p) (hε : 0 < ε) (hc : 0 ≤ c)
    {m : ℕ} (hm : p ≤ (m : ℝ)) (hm2 : 2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t a b : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ a → 0 ≤ b →
      c * t ^ (m - 1) * a ^ (p - 1) * b ≤ ε * t ^ m * a ^ p + C * b ^ p := by
  obtain ⟨C, hC, hY⟩ := young_rpow_bound hp hε hc
  refine ⟨C, hC, fun t a b ht0 ht1 ha hb ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [zero_pow (by omega : m - 1 ≠ 0), zero_pow (by omega : m ≠ 0)]
    simp only [mul_zero, zero_mul, zero_add]
    exact mul_nonneg hC (Real.rpow_nonneg hb p)
  · set A : ℝ := t ^ ((m : ℝ) / p) * a
    have hA0 : 0 ≤ A := mul_nonneg (Real.rpow_nonneg ht0 _) ha
    have hAp : A ^ p = t ^ m * a ^ p := by
      dsimp only [A]
      rw [Real.mul_rpow (Real.rpow_nonneg ht0 _) ha, ← Real.rpow_mul ht0,
        div_mul_cancel₀ _ hp0.ne', Real.rpow_natCast]
    have hAp1 : A ^ (p - 1) = t ^ ((m : ℝ) / p * (p - 1)) * a ^ (p - 1) := by
      dsimp only [A]; rw [Real.mul_rpow (Real.rpow_nonneg ht0 _) ha, ← Real.rpow_mul ht0]
    have htexp : t ^ (m - 1) ≤ t ^ ((m : ℝ) / p * (p - 1)) := by
      have hexp : (m : ℝ) / p * (p - 1) ≤ ((m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
        have h1 : (m : ℝ) / p * (p - 1) = (m : ℝ) - (m : ℝ) / p := by field_simp [hp0.ne']
        have h2 : 1 ≤ (m : ℝ) / p := (one_le_div hp0).mpr hm
        linarith
      rw [← Real.rpow_natCast t (m - 1)]
      exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hexp
    have hle : c * t ^ (m - 1) * a ^ (p - 1) * b ≤ c * A ^ (p - 1) * b := by
      rw [hAp1]
      have : c * t ^ (m - 1) * a ^ (p - 1) * b ≤
          c * t ^ ((m : ℝ) / p * (p - 1)) * a ^ (p - 1) * b := by gcongr
      simpa only [mul_assoc] using this
    calc c * t ^ (m - 1) * a ^ (p - 1) * b
        ≤ c * A ^ (p - 1) * b := hle
      _ ≤ ε * A ^ p + C * b ^ p := hY A b hA0 hb
      _ = ε * t ^ m * a ^ p + C * b ^ p := by rw [hAp]; ring

/-- Helper invoking `MemLp.integrable_mul` with an explicit `HolderTriple` instance. -/
private lemma integrable_mul_of_holderTriple {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {q p : ℝ≥0∞} [ENNReal.HolderTriple q p 1] {f g : α → ℝ}
    (hf : MemLp f q μ) (hg : MemLp g p μ) : Integrable (fun x ↦ f x * g x) μ :=
  hf.integrable_mul hg

/-- Product of two `L^q` / `L^p` real functions with conjugate exponents is integrable. -/
private lemma integrable_mul_of_memLp_holderConj {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {q p : ℝ} (hconj : Real.HolderConjugate q p)
    {f g : α → ℝ} (hf : MemLp f (ENNReal.ofReal q) μ) (hg : MemLp g (ENNReal.ofReal p) μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) 1 :=
    ⟨by rw [← ENNReal.ofReal_inv_of_pos hconj.pos, ← ENNReal.ofReal_inv_of_pos hconj.symm.pos,
          ← ENNReal.ofReal_add (inv_nonneg.mpr hconj.pos.le) (inv_nonneg.mpr hconj.symm.pos.le),
          hconj.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]⟩
  exact @integrable_mul_of_holderTriple α _ μ (ENNReal.ofReal q) (ENNReal.ofReal p) htriple
    f g hf hg

/-- `toReal` of `eLpNorm` equals `(∫ ‖f‖^q)^(1/q)` for `0 < q < ∞`. -/
private lemma toReal_eLpNorm_eq_integral_rpow {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {q : ℝ} (hq : 0 < q) {f : α → E}
    (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f (ENNReal.ofReal q) μ).toReal = (∫ x, ‖f x‖ ^ q ∂μ) ^ (1 / q) := by
  have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hq.le, ← ENNReal.toReal_rpow,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      ((Real.continuous_rpow_const hq.le).comp_aestronglyMeasurable hf.norm)]
  congr 1
  refine congrArg ENNReal.toReal (lintegral_congr fun x ↦ ?_)
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le]

/-- Norm of an `Lp` element equals `(∫ ‖f‖^p)^(1/p)` for `0 < p < ∞`. -/
private lemma lp_norm_eq_integral_rpow {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ} (hp : 0 < p)
    (f : Lp E (ENNReal.ofReal p) μ) :
    (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p) = ‖f‖ := by
  rw [← toReal_eLpNorm_eq_integral_rpow hp (Lp.aestronglyMeasurable f), Lp.norm_def]

/-- Gradient of the `m`-th power of a smooth scalar function. -/
private lemma gradient_pow_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (m : ℕ) (x : E) :
    ∇ (fun y ↦ ψ y ^ m) x = ((m : ℝ) * ψ x ^ (m - 1)) • ∇ ψ x := by
  have hg : HasGradientAt ψ (∇ ψ x) x :=
    (hψ.differentiable (by simp) x).hasGradientAt
  have hpow : HasGradientAt (fun y ↦ ψ y ^ m) (((m : ℝ) * ψ x ^ (m - 1)) • ∇ ψ x) x := by
    rw [hasGradientAt_iff_hasFDerivAt] at hg ⊢
    exact ((hasDerivAt_pow m (ψ x)).comp_hasFDerivAt x hg).congr_fderiv (by ext v; simp)
  exact hpow.gradient

/-- Smooth cutoff equal to `1` on `closedBall x₀ r`, compactly supported in `ball x₀ ρ`,
taking values in `[0, 1]`, with `‖∇ψ‖ ≤ 4 / (ρ - r)`. -/
private lemma exists_cutoff_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (x₀ : E) {r ρ : ℝ} (_hr : 0 < r) (hrρ : r < ρ) :
    ∃ ψ : E → ℝ,
      ContDiff ℝ ∞ ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ EqOn ψ 1 (closedBall x₀ r) ∧
      HasCompactSupport ψ ∧ tsupport ψ ⊆ ball x₀ ρ ∧ ∀ x, ‖∇ ψ x‖ ≤ 4 / (ρ - r) := by
  set mid : ℝ := (r + ρ) / 2
  have hrm : r < mid := by dsimp only [mid]; linarith
  have hmρ : mid < ρ := by dsimp only [mid]; linarith
  have hdiff : mid - r = (ρ - r) / 2 := by dsimp only [mid]; ring
  set K : ℝ≥0 := Real.toNNReal (4 / (ρ - r))
  have hKval : (K : ℝ) = 4 / (ρ - r) := Real.coe_toNNReal _ (by positivity)
  have hK : (mid - r)⁻¹ < (K : ℝ) := by
    rw [hKval, hdiff, inv_div]
    exact div_lt_div_of_pos_right (by norm_num) (sub_pos.mpr hrρ)
  obtain ⟨ψ, hψ_cd, hψ01, hψ1, hψ_supp, hψ_lip⟩ :=
    exists_contDiff_cutoff_closedBall_lipschitzWith x₀ hrm hK
  have hts : tsupport ψ ⊆ closedBall x₀ mid :=
    closure_minimal (hψ_supp.trans ball_subset_closedBall) isClosed_closedBall
  refine ⟨ψ, hψ_cd, fun x ↦ hψ01 (mem_range_self x), hψ1,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ mid)
      (hψ_supp.trans ball_subset_closedBall),
    hts.trans (closedBall_subset_ball hmρ), fun x ↦ ?_⟩
  have hg := hasGradientAt_iff_hasFDerivAt.mp (hψ_cd.differentiable (by simp) x).hasGradientAt
  have hng : ‖∇ ψ x‖ = ‖fderiv ℝ ψ x‖ := by
    rw [← (InnerProductSpace.toDual ℝ E).norm_map (∇ ψ x), hg.fderiv]
  rw [hng, ← hKval]
  exact norm_fderiv_le_of_lipschitz ℝ hψ_lip

end Helpers

/-! ### 2. Extending the Weak Equation to `W^{1,p}_0` by Density -/

section DensityExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {p : ℝ}

/-- For `1 < p`, `‖g‖ ≤ C ‖h‖^(p-1)` a.e. with `h ∈ L^p` implies `g ∈ L^{p/(p-1)}`. -/
private lemma memLp_conj_of_norm_le_rpow {α F G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] [NormedAddCommGroup G] {μ : Measure α}
    (hp : 1 < p) {C : ℝ} (hC : 0 ≤ C) {g : α → F} {h : α → G}
    (hg_meas : AEStronglyMeasurable g μ) (hh_lp : MemLp h (ENNReal.ofReal p) μ)
    (hbound : ∀ᵐ x ∂μ, ‖g x‖ ≤ C * ‖h x‖ ^ (p - 1)) :
    MemLp g (ENNReal.ofReal (p / (p - 1))) μ := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp1
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top hg_meas, ENNReal.toReal_ofReal hq0.le]
  have hh_lt : ∫⁻ x, ‖h x‖ₑ ^ p ∂μ < (∞ : ℝ≥0∞) := by
    have h1 := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hh_lp
    rwa [ENNReal.toReal_ofReal hp0.le] at h1
  have hmono : ∫⁻ x, ‖g x‖ₑ ^ (p / (p - 1)) ∂μ ≤
      ENNReal.ofReal (C ^ (p / (p - 1))) * ∫⁻ x, ‖h x‖ₑ ^ p ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hbound] with x hx
    rw [← ofReal_norm, ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hC _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖g x‖ ^ (p / (p - 1))
        ≤ (C * ‖h x‖ ^ (p - 1)) ^ (p / (p - 1)) :=
          Real.rpow_le_rpow (norm_nonneg _) hx hq0.le
      _ = C ^ (p / (p - 1)) * ‖h x‖ ^ p := by
          rw [Real.mul_rpow hC (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _),
            show (p - 1) * (p / (p - 1)) = p by field_simp [hp1.ne']]
  exact hmono.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh_lt)

omit [FiniteDimensional ℝ E] in
/-- Hölder continuity of `v ↦ ∫ ⟪g, ∇v⟫` on `W^{1,p}(Ω)`. -/
private lemma continuous_integral_inner_gradient [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {Ω : Opens E} {g : E → E}
    (hg : MemLp g (ENNReal.ofReal (p / (p - 1))) (mu.restrict Ω)) :
    Continuous (fun v : W1p mu Ω (ENNReal.ofReal p) ↦
      ∫ x in Ω, ⟪g x, W1p.gradient v x⟫_ℝ ∂mu) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp1
  have hconj : Real.HolderConjugate (p / (p - 1)) p :=
    Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div hp1]; linarith,
      by field_simp [hp0.ne', hp1.ne']; ring⟩
  have hpair_int : ∀ v : W1p mu Ω (ENNReal.ofReal p),
      IntegrableOn (fun x ↦ ⟪g x, W1p.gradient v x⟫_ℝ) Ω mu := fun v ↦
    (integrable_mul_of_memLp_holderConj hconj hg.norm (Lp.memLp (W1p.gradient v)).norm).mono'
      (hg.aestronglyMeasurable.inner (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  set C : ℝ := (eLpNorm g (ENNReal.ofReal (p / (p - 1))) (mu.restrict Ω)).toReal
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have hlip : ∀ v₁ v₂ : W1p mu Ω (ENNReal.ofReal p),
      ‖(∫ x in Ω, ⟪g x, W1p.gradient v₁ x⟫_ℝ ∂mu) - ∫ x in Ω, ⟪g x, W1p.gradient v₂ x⟫_ℝ ∂mu‖ ≤
        C * ‖v₁ - v₂‖ := fun v₁ v₂ ↦ by
    rw [← integral_sub (hpair_int v₁) (hpair_int v₂)]
    have hgrad_sub : W1p.gradient (v₁ - v₂) = W1p.gradient v₁ - W1p.gradient v₂ := by
      rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
    have hsub : (fun x ↦ ⟪g x, W1p.gradient v₁ x⟫_ℝ - ⟪g x, W1p.gradient v₂ x⟫_ℝ) =ᵐ[mu.restrict Ω]
        fun x ↦ ⟪g x, W1p.gradient (v₁ - v₂) x⟫_ℝ := by
      filter_upwards [Lp.coeFn_sub (W1p.gradient v₁) (W1p.gradient v₂)] with x hx
      rw [hgrad_sub, hx, Pi.sub_apply, inner_sub_right]
    rw [integral_congr_ae hsub]
    have h1 : ‖∫ x in Ω, ⟪g x, W1p.gradient (v₁ - v₂) x⟫_ℝ ∂mu‖ ≤
        ∫ x in Ω, ‖g x‖ * ‖W1p.gradient (v₁ - v₂) x‖ ∂mu :=
      (norm_integral_le_integral_norm _).trans (integral_mono_ae (hpair_int (v₁ - v₂)).norm
        (integrable_mul_of_memLp_holderConj hconj hg.norm (Lp.memLp (W1p.gradient (v₁ - v₂))).norm)
        (Eventually.of_forall fun x ↦ by
          dsimp only; rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _))
    have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hg.norm (Lp.memLp (W1p.gradient (v₁ - v₂))).norm
    rw [(toReal_eLpNorm_eq_integral_rpow hq0 hg.aestronglyMeasurable).symm,
      lp_norm_eq_integral_rpow hp0 (W1p.gradient (v₁ - v₂))] at h2
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left (W1p.norm_gradient_le (v₁ - v₂)) hC0)
  refine Metric.continuous_iff.mpr fun v ε hε ↦ ⟨ε / (C + 1), by positivity, fun w hw ↦ ?_⟩
  rw [dist_eq_norm] at hw ⊢
  calc ‖(∫ x in Ω, ⟪g x, W1p.gradient w x⟫_ℝ ∂mu) - ∫ x in Ω, ⟪g x, W1p.gradient v x⟫_ℝ ∂mu‖
      ≤ C * ‖w - v‖ := hlip w v
    _ ≤ (C + 1) * ‖w - v‖ := by gcongr; linarith
    _ < (C + 1) * (ε / (C + 1)) := by gcongr
    _ = ε := mul_div_cancel₀ ε (by positivity)

omit [FiniteDimensional ℝ E] in
/-- Hölder continuity of `v ↦ ∫ f * v` on `W^{1,p}(Ω)`. -/
private lemma continuous_integral_mul_value [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {Ω : Opens E} {f : E → ℝ}
    (hf : MemLp f (ENNReal.ofReal (p / (p - 1))) (mu.restrict Ω)) :
    Continuous (fun v : W1p mu Ω (ENNReal.ofReal p) ↦ ∫ x in Ω, f x * W1p.value v x ∂mu) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp1
  have hconj : Real.HolderConjugate (p / (p - 1)) p :=
    Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div hp1]; linarith,
      by field_simp [hp0.ne', hp1.ne']; ring⟩
  have hpair_int : ∀ v : W1p mu Ω (ENNReal.ofReal p),
      IntegrableOn (fun x ↦ f x * W1p.value v x) Ω mu := fun v ↦
    integrable_mul_of_memLp_holderConj hconj hf (Lp.memLp (W1p.value v))
  set C : ℝ := (eLpNorm f (ENNReal.ofReal (p / (p - 1))) (mu.restrict Ω)).toReal
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have hlip : ∀ v₁ v₂ : W1p mu Ω (ENNReal.ofReal p),
      ‖(∫ x in Ω, f x * W1p.value v₁ x ∂mu) - ∫ x in Ω, f x * W1p.value v₂ x ∂mu‖ ≤
        C * ‖v₁ - v₂‖ := fun v₁ v₂ ↦ by
    rw [← integral_sub (hpair_int v₁) (hpair_int v₂)]
    have hval_sub : W1p.value (v₁ - v₂) = W1p.value v₁ - W1p.value v₂ := by
      rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
    have hsub : (fun x ↦ f x * W1p.value v₁ x - f x * W1p.value v₂ x) =ᵐ[mu.restrict Ω]
        fun x ↦ f x * W1p.value (v₁ - v₂) x := by
      filter_upwards [Lp.coeFn_sub (W1p.value v₁) (W1p.value v₂)] with x hx
      rw [hval_sub, hx, Pi.sub_apply, mul_sub]
    rw [integral_congr_ae hsub]
    have h1 : ‖∫ x in Ω, f x * W1p.value (v₁ - v₂) x ∂mu‖ ≤
        ∫ x in Ω, ‖f x‖ * ‖W1p.value (v₁ - v₂) x‖ ∂mu :=
      (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae
        (Eventually.of_forall fun x ↦ norm_mul _ _))
    have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hf.norm (Lp.memLp (W1p.value (v₁ - v₂))).norm
    rw [(toReal_eLpNorm_eq_integral_rpow hq0 hf.aestronglyMeasurable).symm,
      lp_norm_eq_integral_rpow hp0 (W1p.value (v₁ - v₂))] at h2
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left (W1p.norm_value_le (v₁ - v₂)) hC0)
  refine Metric.continuous_iff.mpr fun v ε hε ↦ ⟨ε / (C + 1), by positivity, fun w hw ↦ ?_⟩
  rw [dist_eq_norm] at hw ⊢
  calc ‖(∫ x in Ω, f x * W1p.value w x ∂mu) - ∫ x in Ω, f x * W1p.value v x ∂mu‖
      ≤ C * ‖w - v‖ := hlip w v
    _ ≤ (C + 1) * ‖w - v‖ := by gcongr; linarith
    _ < (C + 1) * (ε / (C + 1)) := by gcongr
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Extend a weak `p`-structure PDE from test functions `𝓓(Ω, ℝ)` to all `v ∈ W^{1,p}_0(Ω)`. -/
private lemma integral_eq_of_mem_w1p0Submodule [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {Ω : Opens E} {A : E → E → E} {f : E → ℝ}
    {c₂ Λ : ℝ} (hc₂ : 0 ≤ c₂) (hΛ : 0 ≤ Λ) {u : W1p mu Ω (ENNReal.ofReal p)}
    (hA_meas : AEStronglyMeasurable (fun x ↦ A x (W1p.gradient u x)) (mu.restrict Ω))
    (hA_grow : ∀ᵐ x ∂mu.restrict Ω, ∀ ξ, ‖A x ξ‖ ≤ c₂ * ‖ξ‖ ^ (p - 1))
    (hf_meas : AEStronglyMeasurable f (mu.restrict Ω))
    (hf_bound : ∀ᵐ x ∂mu.restrict Ω, |f x| ≤ Λ * |W1p.value u x| ^ (p - 1))
    (hsol : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in Ω, ⟪A x (W1p.gradient u x), ∇ (φ : E → ℝ) x⟫_ℝ ∂mu = ∫ x in Ω, f x * φ x ∂mu)
    {v : W1p mu Ω (ENNReal.ofReal p)}
    (hv : v ∈ w1p0Submodule mu Ω (ENNReal.ofReal p)) :
    ∫ x in Ω, ⟪A x (W1p.gradient u x), W1p.gradient v x⟫_ℝ ∂mu =
      ∫ x in Ω, f x * W1p.value v x ∂mu := by
  have hA_lp := memLp_conj_of_norm_le_rpow hp hc₂ hA_meas (Lp.memLp (W1p.gradient u))
    (hA_grow.mono fun x hx ↦ hx (W1p.gradient u x))
  have hf_lp := memLp_conj_of_norm_le_rpow hp hΛ hf_meas (Lp.memLp (W1p.value u))
    (hf_bound.mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hx)
  have hclosed : IsClosed {w : W1p mu Ω (ENNReal.ofReal p) |
      ∫ x in Ω, ⟪A x (W1p.gradient u x), W1p.gradient w x⟫_ℝ ∂mu =
        ∫ x in Ω, f x * W1p.value w x ∂mu} :=
    isClosed_eq (continuous_integral_inner_gradient hp hA_lp)
      (continuous_integral_mul_value hp hf_lp)
  refine w1p0Submodule_subset_of_isClosed hclosed (fun φ ↦ ?_) hv
  change ∫ x in Ω, ⟪A x (W1p.gradient u x),
      W1p.gradient (W1p.ofTestFunctionₗ mu Ω (ENNReal.ofReal p) φ) x⟫_ℝ ∂mu =
    ∫ x in Ω, f x * W1p.value (W1p.ofTestFunctionₗ mu Ω (ENNReal.ofReal p) φ) x ∂mu
  have h1 : (fun x ↦ ⟪A x (W1p.gradient u x),
        W1p.gradient (W1p.ofTestFunctionₗ mu Ω (ENNReal.ofReal p) φ) x⟫_ℝ)
      =ᵐ[mu.restrict Ω] fun x ↦ ⟪A x (W1p.gradient u x), ∇ (φ : E → ℝ) x⟫_ℝ := by
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := mu) (ENNReal.ofReal p) φ] with x hx
    rw [W1p.gradient_ofTestFunctionₗ, hx]
  have h2 : (fun x ↦ f x * W1p.value (W1p.ofTestFunctionₗ mu Ω (ENNReal.ofReal p) φ) x)
      =ᵐ[mu.restrict Ω] fun x ↦ f x * φ x := by
    filter_upwards [testFunctionLp_apply_ae (mu := mu) (ENNReal.ofReal p) φ] with x hx
    rw [W1p.value_ofTestFunctionₗ, hx]
  rw [integral_congr_ae h1, integral_congr_ae h2]
  exact hsol φ

end DensityExtension

/-! ### 3. Truncated `p`-Caccioppoli and De Giorgi Step on a Ball -/

section DeGiorgiStep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure] {p : ℝ}

omit [FiniteDimensional ℝ E] in
/-- Integrability of `max (u - k) 0 ^ p` on any subset `S ⊆ U`. -/
private lemma integrableOn_posPartAbove_rpow [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {U : Opens E} (u : W1p mu U (ENNReal.ofReal p)) {k : ℝ} (hk : 0 ≤ k)
    {S : Set E} (hSU : S ⊆ U) :
    IntegrableOn (fun x ↦ max (W1p.value u x - k) 0 ^ p) S mu := by
  have hp0 : 0 < p := by linarith
  have hmem := W1p.memLp_posPartAbove (mu := mu) (Omega := U) (p := ENNReal.ofReal p) hk u
  have hint_U : IntegrableOn (fun x ↦ ‖max (W1p.value u x - k) 0‖ ^ p) U mu := by
    have h1 := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h1
  refine (hint_U.mono_set hSU).congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (le_max_right _ _)]

/-- Pointwise upper bound on the RHS integrand `f x * ψ^m * (u - l)_+` on `ball x₀ ρ`. -/
private lemma rhs_pointwise_bound {p Λ k l ux fx ψm : ℝ} (hp : 1 < p) (hΛ : 0 ≤ Λ)
    (hl : 0 ≤ l) (hkl : k < l) (hψ0 : 0 ≤ ψm) (hψ1 : ψm ≤ 1)
    (hfx : |fx| ≤ Λ * |ux| ^ (p - 1)) :
    fx * (ψm * max (ux - l) 0) ≤
      Λ * (2 : ℝ) ^ (p - 1) * (2 + (l / (l - k)) ^ p) * max (ux - k) 0 ^ p := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  by_cases hgt : l < ux
  · have hpos : 0 < ux := hl.trans_lt hgt
    have hwx : max (ux - l) 0 = ux - l := max_eq_left (sub_nonneg.mpr hgt.le)
    have hux : |ux| = (ux - l) + l := by rw [abs_of_pos hpos]; ring
    have hw_nn : 0 ≤ ux - l := sub_nonneg.mpr hgt.le
    have h1 : fx * (ψm * max (ux - l) 0) ≤ Λ * ((ux - l) + l) ^ (p - 1) * (ux - l) := by
      have h2 := mul_le_mul_of_nonneg_right (le_abs_self fx)
        (mul_nonneg hψ0 (le_max_right (ux - l) 0))
      have h3 := mul_le_of_le_one_left (le_max_right (ux - l) 0) hψ1
      calc fx * (ψm * max (ux - l) 0)
          ≤ |fx| * max (ux - l) 0 := h2.trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
        _ ≤ (Λ * |ux| ^ (p - 1)) * max (ux - l) 0 :=
            mul_le_mul_of_nonneg_right hfx (le_max_right _ _)
        _ = Λ * ((ux - l) + l) ^ (p - 1) * (ux - l) := by rw [hux, hwx]
    have h2 : ((ux - l) + l) ^ (p - 1) * (ux - l) ≤
        (2 : ℝ) ^ (p - 1) * (2 * (ux - l) ^ p + l ^ p) := by
      have ha := add_rpow_le_two_rpow_mul_add hw_nn hl hp1
      have hb := rpow_sub_one_mul_le_add_rpow hl hw_nn hp
      have hc : (ux - l) ^ (p - 1) * (ux - l) = (ux - l) ^ p := by
        rw [← Real.rpow_add_one (sub_pos.mpr hgt).ne', sub_add_cancel]
      calc ((ux - l) + l) ^ (p - 1) * (ux - l)
          ≤ (2 : ℝ) ^ (p - 1) * ((ux - l) ^ (p - 1) + l ^ (p - 1)) * (ux - l) :=
            mul_le_mul_of_nonneg_right ha hw_nn
        _ = (2 : ℝ) ^ (p - 1) * ((ux - l) ^ (p - 1) * (ux - l) + l ^ (p - 1) * (ux - l)) := by
            ring
        _ ≤ (2 : ℝ) ^ (p - 1) * ((ux - l) ^ p + (l ^ p + (ux - l) ^ p)) := by rw [hc]; gcongr
        _ = (2 : ℝ) ^ (p - 1) * (2 * (ux - l) ^ p + l ^ p) := by ring
    have hwk_le : (ux - l) ^ p ≤ max (ux - k) 0 ^ p :=
      Real.rpow_le_rpow hw_nn ((sub_le_sub_left hkl.le _).trans (le_max_left _ _)) hp0.le
    have hl_le : l ^ p ≤ (l / (l - k)) ^ p * max (ux - k) 0 ^ p := by
      have hlk : l - k ≤ max (ux - k) 0 := (sub_le_sub_right hgt.le k).trans (le_max_left _ _)
      have h1le := Real.one_le_rpow ((one_le_div (sub_pos.mpr hkl)).mpr hlk) hp0.le
      calc l ^ p = l ^ p * 1 := (mul_one _).symm
        _ ≤ l ^ p * (max (ux - k) 0 / (l - k)) ^ p :=
            mul_le_mul_of_nonneg_left h1le (Real.rpow_nonneg hl p)
        _ = (l / (l - k)) ^ p * max (ux - k) 0 ^ p := by
            rw [Real.div_rpow (le_max_right _ _) (sub_pos.mpr hkl).le,
              Real.div_rpow hl (sub_pos.mpr hkl).le]; ring
    calc fx * (ψm * max (ux - l) 0)
        ≤ Λ * ((2 : ℝ) ^ (p - 1) * (2 * (ux - l) ^ p + l ^ p)) :=
          h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hΛ)
      _ ≤ Λ * ((2 : ℝ) ^ (p - 1) * (2 * max (ux - k) 0 ^ p +
            (l / (l - k)) ^ p * max (ux - k) 0 ^ p)) := by gcongr
      _ = Λ * (2 : ℝ) ^ (p - 1) * (2 + (l / (l - k)) ^ p) * max (ux - k) 0 ^ p := by ring
  · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp hgt)), mul_zero, mul_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (le_max_right _ _) p)

/-- Construct `z = ψ^m (u - l)_+ ∈ W^{1,p}_0(B_R)` together with its a.e. value and gradient. -/
private lemma exists_cutoff_truncation_elem [Fact (1 ≤ ENNReal.ofReal p)]
    {x₀ : E} {R r ρ l : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hρR : ρ ≤ R) (hl : 0 ≤ l)
    {m : ℕ} (hm2 : 2 ≤ m) (u : W1p mu ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)) :
    let U : Opens E := ⟨ball x₀ R, isOpen_ball⟩
    let w := W1p.posPartAbove (mu := mu) (Omega := U) (p := ENNReal.ofReal p)
      ENNReal.ofReal_ne_top hl u
    ∃ (ψ : E → ℝ) (z : W1p mu U (ENNReal.ofReal p)),
      ContDiff ℝ ∞ ψ ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ EqOn ψ 1 (closedBall x₀ r) ∧
      tsupport ψ ⊆ ball x₀ ρ ∧ (∀ x, ‖∇ ψ x‖ ≤ 4 / (ρ - r)) ∧
      z ∈ w1p0Submodule mu U (ENNReal.ofReal p) ∧
      (∀ᵐ x ∂mu.restrict (ball x₀ R), W1p.value z x = ψ x ^ m * max (W1p.value u x - l) 0) ∧
      (∀ᵐ x ∂mu.restrict (ball x₀ R),
        W1p.gradient z x = ψ x ^ m • W1p.gradient w x +
          (max (W1p.value u x - l) 0 * ((m : ℝ) * ψ x ^ (m - 1))) • ∇ ψ x) ∧
      (∀ᵐ x ∂mu.restrict (ball x₀ r), W1p.value z x = max (W1p.value u x - l) 0) := by
  intro U w
  obtain ⟨ψ, hψ_cd, hψ01, hψ1, hψ_cpt, hψ_ts, hψ_grad⟩ := exists_cutoff_ball x₀ hr hrρ
  set η : E → ℝ := fun x ↦ ψ x ^ m
  have hη_cd : ContDiff ℝ ∞ η := hψ_cd.pow m
  have hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := fun x ↦
    ⟨pow_nonneg (hψ01 x).1 m, pow_le_one₀ (hψ01 x).1 (hψ01 x).2⟩
  have hη_grad : ∀ x, ∇ η x = ((m : ℝ) * ψ x ^ (m - 1)) • ∇ ψ x := fun x ↦
    gradient_pow_eq hψ_cd m x
  set M_η : ℝ := max 1 ((m : ℝ) * (4 / (ρ - r)))
  have hM_η : 0 ≤ M_η := le_trans zero_le_one (le_max_left _ _)
  have hη_bd : ∀ x ∈ U, |η x| ≤ M_η := fun x _ ↦ by
    rw [abs_of_nonneg (hη01 x).1]; exact (hη01 x).2.trans (le_max_left _ _)
  have hη_gbd : ∀ x ∈ U, ‖∇ η x‖ ≤ M_η := fun x _ ↦ by
    rw [hη_grad x, norm_smul, Real.norm_of_nonneg
      (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (hψ01 x).1 _))]
    have h1 : ψ x ^ (m - 1) ≤ 1 := pow_le_one₀ (hψ01 x).1 (hψ01 x).2
    have h2 : (m : ℝ) * ψ x ^ (m - 1) * ‖∇ ψ x‖ ≤ (m : ℝ) * 1 * (4 / (ρ - r)) := by
      gcongr; exact hψ_grad x
    rw [mul_one] at h2; exact h2.trans (le_max_right _ _)
  have hη_supp : Function.support η ⊆ Function.support ψ := fun x hx h0 ↦ by
    apply hx; dsimp only [η]; rw [h0, zero_pow (by omega : m ≠ 0)]
  have hη_cpt : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact hψ_cpt (hη_supp.trans subset_closure)
  have hη_ts : tsupport η ⊆ (U : Set E) :=
    (closure_mono hη_supp).trans (hψ_ts.trans (ball_subset_ball hρR))
  set z := W1p.contDiffSMul η hη_cd hM_η hη_bd hη_gbd w
  have hz_mem : z ∈ w1p0Submodule mu U (ENNReal.ofReal p) :=
    W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport ENNReal.ofReal_ne_top hη_cd hM_η
      hη_bd hη_gbd hη_cpt hη_ts w
  have hzw_val : ∀ᵐ x ∂mu.restrict (ball x₀ R),
      W1p.value z x = ψ x ^ m * max (W1p.value u x - l) 0 := by
    filter_upwards [W1p.value_contDiffSMul_ae hη_cd hM_η hη_bd hη_gbd w,
      W1p.value_posPartAbove_ae (mu := mu) (Omega := U) (p := ENNReal.ofReal p)
        ENNReal.ofReal_ne_top hl u] with x h1 h2
    rw [h1, h2, smul_eq_mul]
  have hzw_grad : ∀ᵐ x ∂mu.restrict (ball x₀ R),
      W1p.gradient z x = ψ x ^ m • W1p.gradient w x +
        (max (W1p.value u x - l) 0 * ((m : ℝ) * ψ x ^ (m - 1))) • ∇ ψ x := by
    filter_upwards [W1p.gradient_contDiffSMul_ae hη_cd hM_η hη_bd hη_gbd w,
      W1p.value_posPartAbove_ae (mu := mu) (Omega := U) (p := ENNReal.ofReal p)
        ENNReal.ofReal_ne_top hl u] with x h1 h2
    rw [h1, h2, hη_grad x, smul_smul]
  have hzw_r : ∀ᵐ x ∂mu.restrict (ball x₀ r),
      W1p.value z x = max (W1p.value u x - l) 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (hrρ.le.trans hρR))
      hzw_val, ae_restrict_mem (isOpen_ball (x := x₀) (ε := r)).measurableSet] with x hx hxr
    rw [hx, hψ1 (ball_subset_closedBall hxr), Pi.one_apply, one_pow, one_mul]
  exact ⟨ψ, z, hψ_cd, hψ01, hψ1, hψ_ts, hψ_grad, hz_mem, hzw_val, hzw_grad, hzw_r⟩

/-- Weighted Caccioppoli estimate for `∫ ψ^m ‖∇w‖^p` and `∫ ‖∇ψ‖^p (u-l)_+^p` for fixed `ψ, z`. -/
private lemma cutoff_truncation_weighted_bound [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {c₁ c₂ Λ C_Y : ℝ} (hc₁ : 0 < c₁) (hΛ : 0 ≤ Λ) (hCY : 0 ≤ C_Y)
    {m : ℕ} (hm2 : 2 ≤ m)
    (hYoung : ∀ t a b : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ a → 0 ≤ b →
      ((m : ℝ) * c₂) * t ^ (m - 1) * a ^ (p - 1) * b ≤ (c₁ / 2) * t ^ m * a ^ p + C_Y * b ^ p)
    {x₀ : E} {R r ρ k l : ℝ} (hrρ : r < ρ) (hρR : ρ ≤ R) (hk : 0 ≤ k) (hkl : k < l)
    {A : E → E → E} {f : E → ℝ} {u : W1p mu ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hA_lp : MemLp (fun x ↦ A x (W1p.gradient u x))
      (ENNReal.ofReal (p / (p - 1))) (mu.restrict (ball x₀ R)))
    (hA_coerc : ∀ᵐ x ∂mu.restrict (ball x₀ R), ∀ ξ, c₁ * ‖ξ‖ ^ p ≤ ⟪A x ξ, ξ⟫_ℝ)
    (hA_grow : ∀ᵐ x ∂mu.restrict (ball x₀ R), ∀ ξ, ‖A x ξ‖ ≤ c₂ * ‖ξ‖ ^ (p - 1))
    (hf_lp : MemLp f (ENNReal.ofReal (p / (p - 1))) (mu.restrict (ball x₀ R)))
    (hf_bound : ∀ᵐ x ∂mu.restrict (ball x₀ R), |f x| ≤ Λ * |W1p.value u x| ^ (p - 1))
    {ψ : E → ℝ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ01 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hψ_ts : tsupport ψ ⊆ ball x₀ ρ) (hψ_grad : ∀ x, ‖∇ ψ x‖ ≤ 4 / (ρ - r))
    {z : W1p mu ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hweak_z : ∫ x in ball x₀ R, ⟪A x (W1p.gradient u x), W1p.gradient z x⟫_ℝ ∂mu =
      ∫ x in ball x₀ R, f x * W1p.value z x ∂mu)
    (hzw_val : ∀ᵐ x ∂mu.restrict (ball x₀ R),
      W1p.value z x = ψ x ^ m * max (W1p.value u x - l) 0)
    (hzw_grad : ∀ᵐ x ∂mu.restrict (ball x₀ R),
      W1p.gradient z x = ψ x ^ m • W1p.gradient (W1p.posPartAbove (mu := mu)
        (Omega := ⟨ball x₀ R, isOpen_ball⟩) (p := ENNReal.ofReal p)
        ENNReal.ofReal_ne_top (hk.trans hkl.le) u) x +
        (max (W1p.value u x - l) 0 * ((m : ℝ) * ψ x ^ (m - 1))) • ∇ ψ x) :
    let w := W1p.posPartAbove (mu := mu) (Omega := ⟨ball x₀ R, isOpen_ball⟩)
      (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top (hk.trans hkl.le) u
    let I_k := ∫ x in ball x₀ ρ, max (W1p.value u x - k) 0 ^ p ∂mu
    (∫ x in ball x₀ R, ‖∇ ψ x‖ ^ p * max (W1p.value u x - l) 0 ^ p ∂mu ≤
        (4 : ℝ) ^ p * (ρ - r) ^ (-p) * I_k) ∧
    (∫ x in ball x₀ R, ψ x ^ m * ‖W1p.gradient w x‖ ^ p ∂mu ≤
        (2 / c₁) * (C_Y * (4 : ℝ) ^ p * (ρ - r) ^ (-p) +
          Λ * (2 : ℝ) ^ p * (1 + (l / (l - k)) ^ p)) * I_k) ∧
    IntegrableOn (fun x ↦ ψ x ^ m * ‖W1p.gradient w x‖ ^ p) (ball x₀ R) mu ∧
    IntegrableOn (fun x ↦ ‖∇ ψ x‖ ^ p * max (W1p.value u x - l) 0 ^ p) (ball x₀ R) mu := by
  intro w I_k
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hl : 0 ≤ l := hk.trans hkl.le
  have hconj : Real.HolderConjugate (p / (p - 1)) p :=
    Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div hp1]; linarith,
      by field_simp [hp0.ne', hp1.ne']; ring⟩
  have hη01 : ∀ x, 0 ≤ ψ x ^ m ∧ ψ x ^ m ≤ 1 := fun x ↦
    ⟨pow_nonneg (hψ01 x).1 m, pow_le_one₀ (hψ01 x).1 (hψ01 x).2⟩
  have hint_k := integrableOn_posPartAbove_rpow hp u hk (ball_subset_ball hρR)
  have hI_k_nn : 0 ≤ I_k := integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p
  have hball_meas : MeasurableSet (ball x₀ ρ) := (isOpen_ball (x := x₀) (ε := ρ)).measurableSet
  have hint_ind : IntegrableOn
      ((ball x₀ ρ).indicator (fun x ↦ max (W1p.value u x - k) 0 ^ p)) (ball x₀ R) mu := by
    rw [integrableOn_indicator_iff hball_meas.nullMeasurableSet,
      inter_eq_self_of_subset_left (ball_subset_ball hρR)]
    exact hint_k
  have hint_ind_eq : ∫ x in ball x₀ R,
      (ball x₀ ρ).indicator (fun x ↦ max (W1p.value u x - k) 0 ^ p) x ∂mu = I_k := by
    rw [setIntegral_indicator hball_meas, inter_eq_self_of_subset_right (ball_subset_ball hρR)]
  have hψ_zero_out : ∀ x, x ∉ ball x₀ ρ → ψ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψ_ts h)
  have hgradψ_zero_out : ∀ x, x ∉ ball x₀ ρ → ∇ ψ x = 0 := fun x hx ↦ by
    have hev : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hψ_ts h)
    rw [hev.gradient_eq]; exact gradient_fun_const x 0
  have hint_gw : IntegrableOn (fun x ↦ ‖W1p.gradient w x‖ ^ p) (ball x₀ R) mu := by
    have h := (Lp.memLp (W1p.gradient w)).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h
  have hint_ψgw : IntegrableOn (fun x ↦ ψ x ^ m * ‖W1p.gradient w x‖ ^ p) (ball x₀ R) mu := by
    refine hint_gw.mono' (((hψ_cd.continuous.pow m).aestronglyMeasurable).mul
      ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _).norm)) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hη01 x).1 (Real.rpow_nonneg (norm_nonneg _) p))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) p) (hη01 x).2
  have hbound_gψw : ∀ x, ‖∇ ψ x‖ ^ p * max (W1p.value u x - l) 0 ^ p ≤
      (4 / (ρ - r)) ^ p * (ball x₀ ρ).indicator (fun x ↦ max (W1p.value u x - k) 0 ^ p) x := by
    intro x
    by_cases hxρ : x ∈ ball x₀ ρ
    · rw [indicator_of_mem hxρ]
      exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (hψ_grad x) hp0.le)
        (Real.rpow_le_rpow (le_max_right _ _)
          (max_le_max (sub_le_sub_left hkl.le _) le_rfl) hp0.le)
        (Real.rpow_nonneg (le_max_right _ _) p) (by positivity)
    · rw [hgradψ_zero_out x hxρ, norm_zero, Real.zero_rpow hp0.ne', zero_mul,
        indicator_of_notMem hxρ, mul_zero]
  have hint_gψw : IntegrableOn
      (fun x ↦ ‖∇ ψ x‖ ^ p * max (W1p.value u x - l) 0 ^ p) (ball x₀ R) mu :=
    (hint_ind.const_mul ((4 / (ρ - r)) ^ p)).mono'
      (((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
          (hψ_cd.continuous_gradient (by simp)).aestronglyMeasurable.norm).mul
        ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
          (((continuous_id.sub continuous_const).max continuous_const).comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable _))))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
          (Real.rpow_nonneg (le_max_right _ _) p))]
        exact hbound_gψw x)
  have hI_gψw : ∫ x in ball x₀ R, ‖∇ ψ x‖ ^ p * max (W1p.value u x - l) 0 ^ p ∂mu ≤
      (4 : ℝ) ^ p * (ρ - r) ^ (-p) * I_k := by
    have h1 := integral_mono_ae hint_gψw (hint_ind.const_mul ((4 / (ρ - r)) ^ p))
      (Eventually.of_forall hbound_gψw)
    rw [integral_const_mul, hint_ind_eq, Real.div_rpow (by norm_num) (sub_pos.mpr hrρ).le,
      div_eq_mul_inv, ← Real.rpow_neg (sub_pos.mpr hrρ).le] at h1
    exact h1
  have hpt_lhs : ∀ᵐ x ∂mu.restrict (ball x₀ R),
      (c₁ / 2) * (ψ x ^ m * ‖W1p.gradient w x‖ ^ p) ≤
        ⟪A x (W1p.gradient u x), W1p.gradient z x⟫_ℝ +
          C_Y * (‖∇ ψ x‖ ^ p * max (W1p.value u x - l) 0 ^ p) := by
    filter_upwards [hA_coerc, hA_grow, hzw_grad,
      W1p.gradient_posPartAbove_ae (mu := mu) (Omega := ⟨ball x₀ R, isOpen_ball⟩)
        (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top hl u] with x hco hgr hzg hgw
    by_cases hgt : l < W1p.value u x
    · have hgwx : W1p.gradient w x = W1p.gradient u x := by rw [hgw, indicator_of_mem hgt]
      rw [hzg, inner_add_right, inner_smul_right, inner_smul_right, ← hgwx]
      have h1 : c₁ * (ψ x ^ m * ‖W1p.gradient w x‖ ^ p) ≤
          ψ x ^ m * ⟪A x (W1p.gradient w x), W1p.gradient w x⟫_ℝ := by
        rw [← mul_assoc, mul_comm c₁, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hco (W1p.gradient w x)) (hη01 x).1
      have h2 : |max (W1p.value u x - l) 0 * ((m : ℝ) * ψ x ^ (m - 1)) *
            ⟪A x (W1p.gradient w x), ∇ ψ x⟫_ℝ| ≤
          ((m : ℝ) * c₂) * ψ x ^ (m - 1) * ‖W1p.gradient w x‖ ^ (p - 1) *
            (max (W1p.value u x - l) 0 * ‖∇ ψ x‖) := by
        have hnn : 0 ≤ max (W1p.value u x - l) 0 * ((m : ℝ) * ψ x ^ (m - 1)) :=
          mul_nonneg (le_max_right _ _)
            (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (hψ01 x).1 _))
        rw [abs_mul, abs_of_nonneg hnn]
        have hcs : |⟪A x (W1p.gradient w x), ∇ ψ x⟫_ℝ| ≤
            c₂ * ‖W1p.gradient w x‖ ^ (p - 1) * ‖∇ ψ x‖ :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hgr (W1p.gradient w x)) (norm_nonneg _))
        calc max (W1p.value u x - l) 0 * ((m : ℝ) * ψ x ^ (m - 1)) *
              |⟪A x (W1p.gradient w x), ∇ ψ x⟫_ℝ|
            ≤ max (W1p.value u x - l) 0 * ((m : ℝ) * ψ x ^ (m - 1)) *
                (c₂ * ‖W1p.gradient w x‖ ^ (p - 1) * ‖∇ ψ x‖) :=
              mul_le_mul_of_nonneg_left hcs hnn
          _ = ((m : ℝ) * c₂) * ψ x ^ (m - 1) * ‖W1p.gradient w x‖ ^ (p - 1) *
                (max (W1p.value u x - l) 0 * ‖∇ ψ x‖) := by ring
      have h3 := hYoung (ψ x) ‖W1p.gradient w x‖ (max (W1p.value u x - l) 0 * ‖∇ ψ x‖)
        (hψ01 x).1 (hψ01 x).2 (norm_nonneg _) (mul_nonneg (le_max_right _ _) (norm_nonneg _))
      rw [Real.mul_rpow (le_max_right _ _) (norm_nonneg _)] at h3
      linarith [neg_le_of_abs_le h2]
    · have hmax0 : max (W1p.value u x - l) 0 = 0 := max_eq_right (sub_nonpos.mpr (not_lt.mp hgt))
      have hgw0 : W1p.gradient w x = 0 := by rw [hgw, indicator_of_notMem hgt]
      rw [hzg, hmax0, hgw0, zero_mul, smul_zero, zero_smul, add_zero, inner_zero_right,
        norm_zero, Real.zero_rpow hp0.ne', mul_zero, mul_zero, zero_add, mul_zero, mul_zero]
  have hpt_rhs : ∀ᵐ x ∂mu.restrict (ball x₀ R),
      f x * W1p.value z x ≤
        Λ * (2 : ℝ) ^ (p - 1) * (2 + (l / (l - k)) ^ p) *
          (ball x₀ ρ).indicator (fun x ↦ max (W1p.value u x - k) 0 ^ p) x := by
    filter_upwards [hf_bound, hzw_val] with x hfx hzx
    rw [hzx]
    by_cases hxρ : x ∈ ball x₀ ρ
    · rw [indicator_of_mem hxρ]
      exact rhs_pointwise_bound hp hΛ hl hkl (hη01 x).1 (hη01 x).2 hfx
    · rw [hψ_zero_out x hxρ, zero_pow (by omega : m ≠ 0), zero_mul, mul_zero,
        indicator_of_notMem hxρ, mul_zero]
  have hint_Az : IntegrableOn (fun x ↦ ⟪A x (W1p.gradient u x), W1p.gradient z x⟫_ℝ)
      (ball x₀ R) mu :=
    (integrable_mul_of_memLp_holderConj hconj hA_lp.norm (Lp.memLp (W1p.gradient z)).norm).mono'
      (hA_lp.aestronglyMeasurable.inner (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hint_fz : IntegrableOn (fun x ↦ f x * W1p.value z x) (ball x₀ R) mu :=
    integrable_mul_of_memLp_holderConj hconj hf_lp (Lp.memLp (W1p.value z))
  have hInt_lhs := integral_mono_ae (hint_ψgw.const_mul (c₁ / 2))
    (hint_Az.add (hint_gψw.const_mul C_Y)) hpt_lhs
  dsimp only [Pi.add_apply] at hInt_lhs
  rw [integral_const_mul, integral_add hint_Az (hint_gψw.const_mul C_Y),
    integral_const_mul] at hInt_lhs
  have hInt_rhs := integral_mono_ae hint_fz
    (hint_ind.const_mul (Λ * (2 : ℝ) ^ (p - 1) * (2 + (l / (l - k)) ^ p))) hpt_rhs
  rw [integral_const_mul, hint_ind_eq] at hInt_rhs
  have hψgw_bound : ∫ x in ball x₀ R, ψ x ^ m * ‖W1p.gradient w x‖ ^ p ∂mu ≤
      (2 / c₁) * (C_Y * (4 : ℝ) ^ p * (ρ - r) ^ (-p) +
        Λ * (2 : ℝ) ^ p * (1 + (l / (l - k)) ^ p)) * I_k := by
    have h2p : (2 : ℝ) ^ (p - 1) * 2 = (2 : ℝ) ^ p := by
      rw [← Real.rpow_add_one two_ne_zero (p - 1), sub_add_cancel]
    have h2le : (2 : ℝ) ^ (p - 1) * (2 + (l / (l - k)) ^ p) ≤
        (2 : ℝ) ^ p * (1 + (l / (l - k)) ^ p) := by
      have hnn : 0 ≤ (l / (l - k)) ^ p := Real.rpow_nonneg (div_nonneg hl (sub_pos.mpr hkl).le) p
      have h1 : (2 : ℝ) ^ (p - 1) * (2 + (l / (l - k)) ^ p) ≤
          (2 : ℝ) ^ (p - 1) * (2 * (1 + (l / (l - k)) ^ p)) := by gcongr; linarith
      calc (2 : ℝ) ^ (p - 1) * (2 + (l / (l - k)) ^ p)
          ≤ (2 : ℝ) ^ (p - 1) * (2 * (1 + (l / (l - k)) ^ p)) := h1
        _ = ((2 : ℝ) ^ (p - 1) * 2) * (1 + (l / (l - k)) ^ p) := by ring
        _ = (2 : ℝ) ^ p * (1 + (l / (l - k)) ^ p) := by rw [h2p]
    have hcomb : (c₁ / 2) * ∫ x in ball x₀ R, ψ x ^ m * ‖W1p.gradient w x‖ ^ p ∂mu ≤
        (C_Y * (4 : ℝ) ^ p * (ρ - r) ^ (-p) +
          Λ * (2 : ℝ) ^ p * (1 + (l / (l - k)) ^ p)) * I_k := by
      have hA1 := mul_le_mul_of_nonneg_left hI_gψw hCY
      have hA2 : Λ * (2 : ℝ) ^ (p - 1) * (2 + (l / (l - k)) ^ p) * I_k ≤
          Λ * (2 : ℝ) ^ p * (1 + (l / (l - k)) ^ p) * I_k := by
        have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2le hΛ) hI_k_nn
        linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg zero_le_two hc₁.le)
    have hcancel : 2 / c₁ * (c₁ / 2 * ∫ x in ball x₀ R, ψ x ^ m * ‖W1p.gradient w x‖ ^ p ∂mu) =
        ∫ x in ball x₀ R, ψ x ^ m * ‖W1p.gradient w x‖ ^ p ∂mu := by field_simp [hc₁.ne']
    rw [hcancel, ← mul_assoc] at hmul
    exact hmul
  exact ⟨hI_gψw, hψgw_bound, hint_ψgw, hint_gψw⟩

/-- One-step Caccioppoli gradient estimate for `z = ψ^m (u - l)_+ ∈ W^{1,p}_0(B_R)`. -/
private lemma exists_cutoff_truncation_gradient_le [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {c₁ c₂ Λ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hΛ : 0 ≤ Λ)
    {x₀ : E} {R : ℝ} {A : E → E → E} {f : E → ℝ}
    {u : W1p mu ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hA_meas : AEStronglyMeasurable (fun x ↦ A x (W1p.gradient u x)) (mu.restrict (ball x₀ R)))
    (hA_coerc : ∀ᵐ x ∂mu.restrict (ball x₀ R), ∀ ξ, c₁ * ‖ξ‖ ^ p ≤ ⟪A x ξ, ξ⟫_ℝ)
    (hA_grow : ∀ᵐ x ∂mu.restrict (ball x₀ R), ∀ ξ, ‖A x ξ‖ ≤ c₂ * ‖ξ‖ ^ (p - 1))
    (hf_meas : AEStronglyMeasurable f (mu.restrict (ball x₀ R)))
    (hf_bound : ∀ᵐ x ∂mu.restrict (ball x₀ R), |f x| ≤ Λ * |W1p.value u x| ^ (p - 1))
    (hweak : ∀ v ∈ w1p0Submodule mu ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p),
      ∫ x in ball x₀ R, ⟪A x (W1p.gradient u x), W1p.gradient v x⟫_ℝ ∂mu =
        ∫ x in ball x₀ R, f x * W1p.value v x ∂mu) :
    ∃ C_g : ℝ, 0 < C_g ∧
      ∀ {r ρ k l : ℝ}, 0 < r → r < ρ → ρ ≤ R → 0 ≤ k → k < l →
        ∃ z ∈ w1p0Submodule mu ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p),
          (∀ᵐ x ∂mu.restrict (ball x₀ r), W1p.value z x = max (W1p.value u x - l) 0) ∧
          ∫ x in ball x₀ R, ‖W1p.gradient z x‖ ^ p ∂mu ≤
            C_g * ((ρ - r) ^ (-p) + 1 + (l / (l - k)) ^ p) *
              ∫ x in ball x₀ ρ, max (W1p.value u x - k) 0 ^ p ∂mu := by
  have hp0 : 0 < p := by linarith
  set m : ℕ := Nat.ceil p
  have hm_ge : p ≤ (m : ℝ) := Nat.le_ceil p
  have hm2 : 2 ≤ m := by
    have : 1 < m := by exact_mod_cast hp.trans_le hm_ge
    omega
  obtain ⟨C_Y, hCY, hYoung⟩ := young_cutoff_pow_bound hp (half_pos hc₁)
    (mul_nonneg (Nat.cast_nonneg m) hc₂) hm_ge hm2
  set K_grad : ℝ := (2 : ℝ) ^ p *
    ((2 / c₁) * (C_Y * (4 : ℝ) ^ p) + (m : ℝ) ^ p * (4 : ℝ) ^ p +
      (2 / c₁) * (Λ * (2 : ℝ) ^ p)) + 1
  have hA_lp := memLp_conj_of_norm_le_rpow hp hc₂ hA_meas (Lp.memLp (W1p.gradient u))
    (hA_grow.mono fun x hx ↦ hx (W1p.gradient u x))
  have hf_lp := memLp_conj_of_norm_le_rpow hp hΛ hf_meas (Lp.memLp (W1p.value u))
    (hf_bound.mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hx)
  refine ⟨K_grad, by positivity, ?_⟩
  intro r ρ k l hr hrρ hρR hk hkl
  have hl : 0 ≤ l := hk.trans hkl.le
  obtain ⟨ψ, z, hψ_cd, hψ01, _, hψ_ts, hψ_grad, hz_mem, hzw_val, hzw_grad, hzw_r⟩ :=
    exists_cutoff_truncation_elem hr hrρ hρR hl hm2 u
  refine ⟨z, hz_mem, hzw_r, ?_⟩
  obtain ⟨hI_gψw, hψgw_bound, hint_ψgw, hint_gψw⟩ :=
    cutoff_truncation_weighted_bound hp hc₁ hΛ hCY hm2 hYoung hrρ hρR hk hkl
      hA_lp hA_coerc hA_grow hf_lp hf_bound hψ_cd hψ01 hψ_ts hψ_grad (hweak z hz_mem)
      hzw_val hzw_grad
  set w := W1p.posPartAbove (mu := mu) (Omega := ⟨ball x₀ R, isOpen_ball⟩)
    (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top hl u
  set I_k : ℝ := ∫ x in ball x₀ ρ, max (W1p.value u x - k) 0 ^ p ∂mu
  have hI_k_nn : 0 ≤ I_k := integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p
  have hint_gz : IntegrableOn (fun x ↦ ‖W1p.gradient z x‖ ^ p) (ball x₀ R) mu := by
    have h := (Lp.memLp (W1p.gradient z)).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at h
  have hpt_gz : ∀ᵐ x ∂mu.restrict (ball x₀ R),
      ‖W1p.gradient z x‖ ^ p ≤ (2 : ℝ) ^ p * (ψ x ^ m * ‖W1p.gradient w x‖ ^ p +
          (m : ℝ) ^ p * (‖∇ ψ x‖ ^ p * max (W1p.value u x - l) 0 ^ p)) := by
    filter_upwards [hzw_grad] with x hzg
    rw [hzg]
    have hη01 : 0 ≤ ψ x ^ m ∧ ψ x ^ m ≤ 1 :=
      ⟨pow_nonneg (hψ01 x).1 m, pow_le_one₀ (hψ01 x).1 (hψ01 x).2⟩
    have h1 : ‖ψ x ^ m • W1p.gradient w x +
          (max (W1p.value u x - l) 0 * ((m : ℝ) * ψ x ^ (m - 1))) • ∇ ψ x‖ ≤
        ψ x ^ m * ‖W1p.gradient w x‖ + (m : ℝ) * (‖∇ ψ x‖ * max (W1p.value u x - l) 0) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg hη01.1]
      · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (le_max_right _ _)
          (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (hψ01 x).1 _)))]
        have hψ1_le : ψ x ^ (m - 1) ≤ 1 := pow_le_one₀ (hψ01 x).1 (hψ01 x).2
        calc max (W1p.value u x - l) 0 * ((m : ℝ) * ψ x ^ (m - 1)) * ‖∇ ψ x‖
            ≤ max (W1p.value u x - l) 0 * ((m : ℝ) * 1) * ‖∇ ψ x‖ := by gcongr
          _ = (m : ℝ) * (‖∇ ψ x‖ * max (W1p.value u x - l) 0) := by ring
    have h2 := (Real.rpow_le_rpow (norm_nonneg _) h1 hp0.le).trans
      (add_rpow_le_two_rpow_mul_add (mul_nonneg hη01.1 (norm_nonneg _))
        (mul_nonneg (Nat.cast_nonneg m) (mul_nonneg (norm_nonneg _) (le_max_right _ _))) hp0)
    have hψp : (ψ x ^ m) ^ p ≤ ψ x ^ m := by
      rcases eq_or_lt_of_le hη01.1 with h0 | hpos
      · rw [← h0, Real.zero_rpow hp0.ne']
      · exact (Real.rpow_le_rpow_of_exponent_ge hpos hη01.2 hp.le).trans_eq (Real.rpow_one _)
    refine h2.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
    · rw [Real.mul_rpow hη01.1 (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right hψp (Real.rpow_nonneg (norm_nonneg _) p)
    · rw [Real.mul_rpow (Nat.cast_nonneg m) (mul_nonneg (norm_nonneg _) (le_max_right _ _)),
        Real.mul_rpow (norm_nonneg _) (le_max_right _ _)]
  have hInt_gz := integral_mono_ae hint_gz
    ((hint_ψgw.add (hint_gψw.const_mul ((m : ℝ) ^ p))).const_mul ((2 : ℝ) ^ p)) hpt_gz
  dsimp only [Pi.add_apply] at hInt_gz
  rw [integral_const_mul, integral_add hint_ψgw (hint_gψw.const_mul ((m : ℝ) ^ p)),
    integral_const_mul] at hInt_gz
  set t1 : ℝ := (ρ - r) ^ (-p)
  set t2 : ℝ := (l / (l - k)) ^ p
  have ht1 : 0 ≤ t1 := Real.rpow_nonneg (sub_pos.mpr hrρ).le _
  have ht2 : 0 ≤ t2 := Real.rpow_nonneg (div_nonneg hl (sub_pos.mpr hkl).le) p
  have hcoef : (2 : ℝ) ^ p *
      ((2 / c₁) * (C_Y * (4 : ℝ) ^ p * t1 + Λ * (2 : ℝ) ^ p * (1 + t2)) +
        (m : ℝ) ^ p * ((4 : ℝ) ^ p * t1)) ≤ K_grad * (t1 + 1 + t2) := by
    dsimp only [K_grad]
    have h1 : 0 ≤ (2 : ℝ) ^ p * ((2 / c₁) * (C_Y * (4 : ℝ) ^ p)) := by positivity
    have h2 : 0 ≤ (2 : ℝ) ^ p * ((m : ℝ) ^ p * (4 : ℝ) ^ p) := by positivity
    have h3 : 0 ≤ (2 : ℝ) ^ p * ((2 / c₁) * (Λ * (2 : ℝ) ^ p)) := by positivity
    nlinarith
  refine hInt_gz.trans ?_
  calc (2 : ℝ) ^ p * ((∫ x in ball x₀ R, ψ x ^ m * ‖W1p.gradient w x‖ ^ p ∂mu) +
        (m : ℝ) ^ p * ∫ x in ball x₀ R, ‖∇ ψ x‖ ^ p * max (W1p.value u x - l) 0 ^ p ∂mu)
      ≤ (2 : ℝ) ^ p *
          ((2 / c₁) * (C_Y * (4 : ℝ) ^ p * t1 + Λ * (2 : ℝ) ^ p * (1 + t2)) * I_k +
            (m : ℝ) ^ p * ((4 : ℝ) ^ p * t1 * I_k)) := by gcongr
    _ = ((2 : ℝ) ^ p *
          ((2 / c₁) * (C_Y * (4 : ℝ) ^ p * t1 + Λ * (2 : ℝ) ^ p * (1 + t2)) +
            (m : ℝ) ^ p * ((4 : ℝ) ^ p * t1))) * I_k := by ring
    _ ≤ K_grad * (t1 + 1 + t2) * I_k := mul_le_mul_of_nonneg_right hcoef hI_k_nn

/-- Uniform Sobolev integrability gain `W^{1,p}_0(B_R) ↪ L^q(B_R)` (`q > p`) for all `1 < p < ∞`
and all nontrivial finite-dimensional spaces `E`. -/
private lemma exists_sobolev_ball_rpow_gain [Nontrivial E] [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (x₀ : E) (R : ℝ) :
    ∃ q S : ℝ, p < q ∧ 0 < S ∧
      ∀ z ∈ w1p0Submodule mu ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p),
        MemLp (W1p.value z : E → ℝ) (ENNReal.ofReal q) (mu.restrict (ball x₀ R)) ∧
        (∫ x in ball x₀ R, |W1p.value z x| ^ q ∂mu) ^ (p / q) ≤
          S ^ p * ∫ x in ball x₀ R, ‖W1p.gradient z x‖ ^ p ∂mu := by
  have hp0 : 0 < p := by linarith
  set U : Opens E := ⟨ball x₀ R, isOpen_ball⟩
  have hU_fin : mu (U : Set E) ≠ (∞ : ℝ≥0∞) := measure_ball_lt_top.ne
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_ge1 : 1 ≤ d := by
    have hpos : 0 < Module.finrank ℝ E := Module.finrank_pos
    dsimp only [d]
    exact_mod_cast Nat.succ_le_of_lt hpos
  have hd0 : 0 < d := by linarith
  set δ : ℝ := (2 * d * p)⁻¹
  have hδ0 : 0 < δ := by positivity
  have hδd : δ < d⁻¹ := inv_strictAnti₀ hd0 (by nlinarith)
  have hδp : δ < p⁻¹ := inv_strictAnti₀ hp0 (by nlinarith)
  set q : ℝ := (p⁻¹ - δ)⁻¹
  have hq_pos : 0 < q := inv_pos.mpr (sub_pos.mpr hδp)
  have hpq : p < q := by
    calc p = (p⁻¹)⁻¹ := (inv_inv p).symm
      _ < (p⁻¹ - δ)⁻¹ := inv_strictAnti₀ (sub_pos.mpr hδp) (by linarith)
  set q_nn : ℝ≥0 := Real.toNNReal q
  have hq_coe : (q_nn : ℝ) = q := Real.coe_toNNReal q hq_pos.le
  have hpq_enn : ENNReal.ofReal p ≤ (q_nn : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, hq_coe]; exact ENNReal.ofReal_le_ofReal hpq.le
  have hδ_eq : (ENNReal.ofReal p).toReal⁻¹ - (q_nn : ℝ)⁻¹ = δ := by
    rw [ENNReal.toReal_ofReal hp0.le, hq_coe]; dsimp only [q]; rw [inv_inv]; ring
  set S_enn : ℝ≥0∞ := ENNReal.ofReal (d⁻¹ * mu.real (ball (0 : E) 1) ^ (-d⁻¹) *
    ((1 - δ) / (d⁻¹ - δ)) ^ (1 - δ)) * mu (U : Set E) ^ (d⁻¹ - δ)
  have hS_ne_top : S_enn ≠ (∞ : ℝ≥0∞) := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hδd.le) hU_fin)
  set S : ℝ := S_enn.toReal + 1
  have hS0 : 0 < S := by positivity
  refine ⟨q, S, hpq, hS0, fun z hz ↦ ?_⟩
  have h1 := W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt
    (mu := mu) (Omega := U) (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top hU_fin
    hpq_enn hδ_eq hδd hz
  change eLpNorm (W1p.value z : E → ℝ) (q_nn : ℝ≥0∞) (mu.restrict (ball x₀ R)) ≤
    S_enn * ‖W1p.gradient z‖ₑ at h1
  have hq_eq : (q_nn : ℝ≥0∞) = ENNReal.ofReal q := by rw [← ENNReal.ofReal_coe_nnreal, hq_coe]
  rw [hq_eq] at h1
  refine ⟨h1.trans_lt (ENNReal.mul_lt_top hS_ne_top.lt_top eNorm_lt_top), ?_⟩
  have h2 : (eLpNorm (W1p.value z : E → ℝ) (ENNReal.ofReal q)
      (mu.restrict (ball x₀ R))).toReal ≤ S * ‖W1p.gradient z‖ := by
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hS_ne_top eNorm_lt_top.ne) h1
    rw [ENNReal.toReal_mul, toReal_eNorm] at htr
    exact htr.trans (mul_le_mul_of_nonneg_right (by dsimp only [S]; linarith) (norm_nonneg _))
  have hLq : (eLpNorm (W1p.value z : E → ℝ) (ENNReal.ofReal q)
      (mu.restrict (ball x₀ R))).toReal =
      (∫ x in ball x₀ R, |W1p.value z x| ^ q ∂mu) ^ (1 / q) := by
    have h := toReal_eLpNorm_eq_integral_rpow hq_pos (Lp.aestronglyMeasurable (W1p.value z))
    change (eLpNorm (W1p.value z : E → ℝ) (ENNReal.ofReal q) (mu.restrict (ball x₀ R))).toReal =
      (∫ x in ball x₀ R, ‖W1p.value z x‖ ^ q ∂mu) ^ (1 / q) at h
    simpa only [Real.norm_eq_abs] using h
  have hgrad_p : ‖W1p.gradient z‖ ^ p = ∫ x in ball x₀ R, ‖W1p.gradient z x‖ ^ p ∂mu := by
    have h := lp_norm_eq_integral_rpow hp0 (W1p.gradient z)
    change (∫ x in ball x₀ R, ‖W1p.gradient z x‖ ^ p ∂mu) ^ (1 / p) = ‖W1p.gradient z‖ at h
    rw [← h, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  have h3 := Real.rpow_le_rpow ENNReal.toReal_nonneg h2 hp0.le
  rw [hLq, ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_eq_div, Real.mul_rpow hS0.le (norm_nonneg _), hgrad_p] at h3
  exact h3

/-- Sobolev + Hölder + Chebyshev De Giorgi one-step energy recursion on a ball `B(x₀, R)`. -/
private lemma exists_deGiorgi_step_ball [Nontrivial E] [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) {c₁ c₂ Λ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hΛ : 0 ≤ Λ)
    {x₀ : E} {R : ℝ} {A : E → E → E} {f : E → ℝ}
    {u : W1p mu ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hA_meas : AEStronglyMeasurable (fun x ↦ A x (W1p.gradient u x)) (mu.restrict (ball x₀ R)))
    (hA_coerc : ∀ᵐ x ∂mu.restrict (ball x₀ R), ∀ ξ, c₁ * ‖ξ‖ ^ p ≤ ⟪A x ξ, ξ⟫_ℝ)
    (hA_grow : ∀ᵐ x ∂mu.restrict (ball x₀ R), ∀ ξ, ‖A x ξ‖ ≤ c₂ * ‖ξ‖ ^ (p - 1))
    (hf_meas : AEStronglyMeasurable f (mu.restrict (ball x₀ R)))
    (hf_bound : ∀ᵐ x ∂mu.restrict (ball x₀ R), |f x| ≤ Λ * |W1p.value u x| ^ (p - 1))
    (hweak : ∀ v ∈ w1p0Submodule mu ⟨ball x₀ R, isOpen_ball⟩ (ENNReal.ofReal p),
      ∫ x in ball x₀ R, ⟪A x (W1p.gradient u x), W1p.gradient v x⟫_ℝ ∂mu =
        ∫ x in ball x₀ R, f x * W1p.value v x ∂mu) :
    ∃ α C_s : ℝ, 0 < α ∧ 0 < C_s ∧
      ∀ {r ρ k l : ℝ}, 0 < r → r < ρ → ρ ≤ R → 0 ≤ k → k < l →
        ∫ x in ball x₀ r, max (W1p.value u x - l) 0 ^ p ∂mu ≤
          C_s * ((ρ - r) ^ (-p) + 1 + (l / (l - k)) ^ p) * (l - k) ^ (-p * α) *
            (∫ x in ball x₀ ρ, max (W1p.value u x - k) 0 ^ p ∂mu) ^ (1 + α) := by
  have hp0 : 0 < p := by linarith
  refine Exists.elim (exists_sobolev_ball_rpow_gain (mu := mu) hp x₀ R) fun q hq ↦
    Exists.elim hq fun S hS ↦ ?_
  have hpq : p < q := hS.1
  have hS0 : 0 < S := hS.2.1
  have hq_pos : 0 < q := hp0.trans hpq
  set α : ℝ := 1 - p / q
  have hα0 : 0 < α := by dsimp only [α]; rw [sub_pos, div_lt_one hq_pos]; exact hpq
  set θ : ℝ := q / p
  set θ' : ℝ := α⁻¹
  have hθ1 : 1 < θ := (one_lt_div hp0).mpr hpq
  have hθ'_pos : 0 < θ' := inv_pos.mpr hα0
  have hconjθ : Real.HolderConjugate θ θ' :=
    Real.holderConjugate_iff.mpr ⟨hθ1, by dsimp only [θ, θ', α]; rw [inv_inv, inv_div]; ring⟩
  refine Exists.elim (exists_cutoff_truncation_gradient_le hp hc₁ hc₂ hΛ hA_meas hA_coerc
    hA_grow hf_meas hf_bound hweak) fun C_g hCg ↦ ?_
  refine ⟨α, S ^ p * C_g, hα0, mul_pos (Real.rpow_pos_of_pos hS0 p) hCg.1, ?_⟩
  intro r ρ k l hr hrρ hρR hk hkl
  refine Exists.elim (hCg.2 hr hrρ hρR hk hkl) fun z hz ↦ ?_
  have hSob_pair := hS.2.2 z hz.1
  set I_k : ℝ := ∫ x in ball x₀ ρ, max (W1p.value u x - k) 0 ^ p ∂mu
  have hI_k_nn : 0 ≤ I_k := integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p
  have hint_k := integrableOn_posPartAbove_rpow hp u hk (ball_subset_ball hρR)
  set u₀ : E → ℝ := (Lp.aestronglyMeasurable (W1p.value u)).mk (W1p.value u)
  have hu₀_meas : Measurable u₀ := (Lp.aestronglyMeasurable (W1p.value u)).measurable_mk
  have hu₀_ae : W1p.value u =ᵐ[mu.restrict (ball x₀ R)] u₀ :=
    (Lp.aestronglyMeasurable (W1p.value u)).ae_eq_mk
  set S_l : Set E := ball x₀ ρ ∩ {x | l < u₀ x}
  have hS_l_meas : MeasurableSet S_l :=
    (isOpen_ball (x := x₀) (ε := ρ)).measurableSet.inter
      (measurableSet_lt measurable_const hu₀_meas)
  have hS_l_sub_ρ : S_l ⊆ ball x₀ ρ := inter_subset_left
  have hS_l_sub_R : S_l ⊆ ball x₀ R := hS_l_sub_ρ.trans (ball_subset_ball hρR)
  have hS_l_fin : mu S_l ≠ (∞ : ℝ≥0∞) :=
    ((measure_mono hS_l_sub_R).trans_lt measure_ball_lt_top).ne
  have hCheb : mu.real S_l ≤ (l - k) ^ (-p) * I_k := by
    have hpt : ∀ᵐ x ∂mu.restrict S_l, (l - k) ^ p ≤ max (W1p.value u x - k) 0 ^ p := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hS_l_sub_R hu₀_ae,
        ae_restrict_mem hS_l_meas] with x hxu hxS
      have hgt : l < W1p.value u x := by rw [hxu]; exact hxS.2
      exact Real.rpow_le_rpow (sub_pos.mpr hkl).le
        ((sub_le_sub_right hgt.le k).trans (le_max_left _ _)) hp0.le
    have h1 : (l - k) ^ p * mu.real S_l ≤ ∫ x in S_l, max (W1p.value u x - k) 0 ^ p ∂mu := by
      have h2 := integral_mono_ae (integrableOn_const (hs := hS_l_fin))
        (hint_k.mono_set hS_l_sub_ρ) hpt
      rw [setIntegral_const, smul_eq_mul, mul_comm] at h2; exact h2
    have h2 : ∫ x in S_l, max (W1p.value u x - k) 0 ^ p ∂mu ≤ I_k :=
      setIntegral_mono_set hint_k
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p)
        (Eventually.of_forall hS_l_sub_ρ)
    have hlk_p : 0 < (l - k) ^ p := Real.rpow_pos_of_pos (sub_pos.mpr hkl) p
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.mpr hlk_p.le)
    rw [← mul_assoc, inv_mul_cancel₀ hlk_p.ne', one_mul, ← Real.rpow_neg (sub_pos.mpr hkl).le] at h3
    exact h3
  have hzp_mem : MemLp (fun x ↦ |W1p.value z x| ^ p) (ENNReal.ofReal θ)
      (mu.restrict (ball x₀ R)) := by
    have hθ0 : 0 < θ := zero_lt_one.trans hθ1
    have hzv_meas : AEStronglyMeasurable (W1p.value z : E → ℝ) (mu.restrict (ball x₀ R)) :=
      Lp.aestronglyMeasurable (W1p.value z)
    have hmeas_zp : AEStronglyMeasurable (fun x ↦ |W1p.value z x| ^ p)
        (mu.restrict (ball x₀ R)) :=
      (Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
        (by simpa only [Real.norm_eq_abs] using hzv_meas.norm)
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (ENNReal.ofReal_pos.mpr hθ0).ne' ENNReal.ofReal_ne_top hmeas_zp,
      ENNReal.toReal_ofReal hθ0.le]
    have hq_lt : ∫⁻ x in ball x₀ R, ‖W1p.value z x‖ₑ ^ q ∂mu < (∞ : ℝ≥0∞) := by
      have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
        (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top hSob_pair.1
      rwa [ENNReal.toReal_ofReal hq_pos.le] at h
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun x ↦ ?_)) hq_lt
    rw [← ofReal_norm, ← ofReal_norm,
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p), Real.norm_eq_abs,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p) hθ0.le,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le,
      ← Real.rpow_mul (abs_nonneg _), show p * θ = q by dsimp only [θ]; field_simp [hp0.ne']]
  have hind_mem : MemLp (S_l.indicator (fun _ ↦ (1 : ℝ))) (ENNReal.ofReal θ')
      (mu.restrict (ball x₀ R)) := by
    refine memLp_indicator_const (ENNReal.ofReal θ')
      hS_l_meas.nullMeasurableSet (1 : ℝ) (Or.inr ?_)
    rw [Measure.restrict_apply hS_l_meas, inter_eq_self_of_subset_left hS_l_sub_R]
    exact hS_l_fin
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg hconjθ
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (Eventually.of_forall fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    hzp_mem hind_mem
  have hHolder_lhs : ∫ x in ball x₀ r, max (W1p.value u x - l) 0 ^ p ∂mu ≤
      ∫ x in ball x₀ R, |W1p.value z x| ^ p * S_l.indicator (fun _ ↦ (1 : ℝ)) x ∂mu := by
    have hint_prod := integrable_mul_of_memLp_holderConj hconjθ hzp_mem hind_mem
    have hsub_rR : ball x₀ r ⊆ ball x₀ R := ball_subset_ball (hrρ.le.trans hρR)
    have h1 : ∫ x in ball x₀ r, max (W1p.value u x - l) 0 ^ p ∂mu =
        ∫ x in ball x₀ r, |W1p.value z x| ^ p * S_l.indicator (fun _ ↦ (1 : ℝ)) x ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [hz.2.1, ae_restrict_of_ae_restrict_of_subset hsub_rR hu₀_ae,
        ae_restrict_mem (isOpen_ball (x := x₀) (ε := r)).measurableSet] with x hzx hxu hxr
      rw [hzx, abs_of_nonneg (le_max_right _ _)]
      by_cases hgt : l < u₀ x
      · rw [indicator_of_mem (s := S_l) ⟨ball_subset_ball hrρ.le hxr, hgt⟩, mul_one]
      · have hle : W1p.value u x ≤ l := by rw [hxu]; exact not_lt.mp hgt
        rw [max_eq_right (sub_nonpos.mpr hle), Real.zero_rpow hp0.ne', zero_mul]
    rw [h1]
    exact setIntegral_mono_set hint_prod
      (Eventually.of_forall fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
        (indicator_nonneg (fun _ _ ↦ zero_le_one) x))
      (Eventually.of_forall hsub_rR)
  have hzp_eq : (∫ x in ball x₀ R, (|W1p.value z x| ^ p) ^ θ ∂mu) ^ (1 / θ) =
      (∫ x in ball x₀ R, |W1p.value z x| ^ q ∂mu) ^ (p / q) := by
    have hcongr : ∀ x, (|W1p.value z x| ^ p) ^ θ = |W1p.value z x| ^ q := fun x ↦ by
      rw [← Real.rpow_mul (abs_nonneg _), show p * θ = q by dsimp only [θ]; field_simp [hp0.ne']]
    simp_rw [hcongr]; rw [show 1 / θ = p / q by dsimp only [θ]; rw [one_div_div]]
  have hind_eq : (∫ x in ball x₀ R, S_l.indicator (fun _ ↦ (1 : ℝ)) x ^ θ' ∂mu) ^ (1 / θ') =
      mu.real S_l ^ α := by
    have hcongr : ∀ x, S_l.indicator (fun _ ↦ (1 : ℝ)) x ^ θ' =
        S_l.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
      by_cases hx : x ∈ S_l
      · rw [indicator_of_mem hx, Real.one_rpow]
      · rw [indicator_of_notMem hx, Real.zero_rpow hθ'_pos.ne']
    simp_rw [hcongr]
    rw [setIntegral_indicator hS_l_meas, inter_eq_self_of_subset_right hS_l_sub_R,
      setIntegral_const, smul_eq_mul, mul_one,
      show 1 / θ' = α by dsimp only [θ']; rw [one_div, inv_inv]]
  rw [hzp_eq, hind_eq] at hHolder
  have hCheb_α := Real.rpow_le_rpow measureReal_nonneg hCheb hα0.le
  have hIk_comb : I_k * ((l - k) ^ (-p) * I_k) ^ α = (l - k) ^ (-p * α) * I_k ^ (1 + α) := by
    rw [Real.mul_rpow (Real.rpow_nonneg (sub_pos.mpr hkl).le _) hI_k_nn,
      ← Real.rpow_mul (sub_pos.mpr hkl).le,
      Real.rpow_one_add' hI_k_nn (by linarith : (1 : ℝ) + α ≠ 0)]
    ring
  calc ∫ x in ball x₀ r, max (W1p.value u x - l) 0 ^ p ∂mu
      ≤ (∫ x in ball x₀ R, |W1p.value z x| ^ q ∂mu) ^ (p / q) * mu.real S_l ^ α :=
        hHolder_lhs.trans hHolder
    _ ≤ (S ^ p * ∫ x in ball x₀ R, ‖W1p.gradient z x‖ ^ p ∂mu) * ((l - k) ^ (-p) * I_k) ^ α :=
        mul_le_mul hSob_pair.2 hCheb_α (Real.rpow_nonneg measureReal_nonneg α)
          (by positivity)
    _ ≤ (S ^ p * (C_g * ((ρ - r) ^ (-p) + 1 + (l / (l - k)) ^ p) * I_k)) *
          ((l - k) ^ (-p) * I_k) ^ α := by have := hz.2.2; gcongr
    _ = (S ^ p * C_g) * ((ρ - r) ^ (-p) + 1 + (l / (l - k)) ^ p) *
          (I_k * ((l - k) ^ (-p) * I_k) ^ α) := by ring
    _ = (S ^ p * C_g) * ((ρ - r) ^ (-p) + 1 + (l / (l - k)) ^ p) *
          (l - k) ^ (-p * α) * I_k ^ (1 + α) := by rw [hIk_comb]; ring

end DeGiorgiStep

/-! ### 4. De Giorgi Iteration and Local `L^∞` Bounds -/

section MainBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

/-- Abstract De Giorgi fast-geometric closeout: given `I(r, k) ≥ 0` satisfying the one-step
superlinear recursion for `0 < r < ρ ≤ R` and `0 ≤ k < l`, there exists `M > 0` such that
`I(R / 2 * (1 + 2^{-j}), M * (1 - 2^{-j})) → 0`. -/
private lemma exists_deGiorgi_level_tendsto_zero {p R α C_s : ℝ}
    (hp0 : 0 < p) (hR : 0 < R) (hα0 : 0 < α) (hCs0 : 0 < C_s)
    {I : ℝ → ℝ → ℝ} (hI_nn : ∀ r k, 0 < r → r ≤ R → 0 ≤ k → 0 ≤ I r k)
    (hstep : ∀ {r ρ k l : ℝ}, 0 < r → r < ρ → ρ ≤ R → 0 ≤ k → k < l →
      I r l ≤ C_s * ((ρ - r) ^ (-p) + 1 + (l / (l - k)) ^ p) * (l - k) ^ (-p * α) *
        I ρ k ^ (1 + α)) :
    ∃ M : ℝ, 0 < M ∧
      Tendsto (fun j : ℕ ↦ I ((R / 2) * (1 + (1 / 2 : ℝ) ^ j)) (M * (1 - (1 / 2 : ℝ) ^ j)))
        atTop (𝓝 0) := by
  set C₀ : ℝ := max 1 (C_s * ((4 / R) ^ p + 1 + (2 : ℝ) ^ p) * (2 : ℝ) ^ (p * α))
  have hC₀ : 0 < C₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  set b : ℝ := (2 : ℝ) ^ (p * (1 + α))
  have hb1 : 1 < b := Real.one_lt_rpow one_lt_two (by positivity)
  have hb0 : 0 < b := one_pos.trans hb1
  set Y₀ : ℝ := I R 0
  set M : ℝ := (max 1 ((Y₀ + 1) * C₀ ^ α⁻¹ * b ^ (α ^ 2)⁻¹)) ^ (1 / p)
  have hM0 : 0 < M := Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  have hMp : M ^ p = max 1 ((Y₀ + 1) * C₀ ^ α⁻¹ * b ^ (α ^ 2)⁻¹) := by
    dsimp only [M]
    rw [← Real.rpow_mul (le_trans zero_le_one (le_max_left _ _)),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
  set rSeq : ℕ → ℝ := fun j ↦ (R / 2) * (1 + (1 / 2 : ℝ) ^ j)
  set kSeq : ℕ → ℝ := fun j ↦ M * (1 - (1 / 2 : ℝ) ^ j)
  set Y : ℕ → ℝ := fun j ↦ I (rSeq j) (kSeq j)
  have hr_pos : ∀ j, 0 < rSeq j := fun j ↦ by dsimp only [rSeq]; positivity
  have hr_le : ∀ j, rSeq j ≤ R := fun j ↦ by
    dsimp only [rSeq]
    have hpow : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hr_diff : ∀ j, rSeq j - rSeq (j + 1) = (R / 4) * (1 / 2 : ℝ) ^ j := fun j ↦ by
    dsimp only [rSeq]; rw [pow_succ]; ring
  have hr_lt : ∀ j, rSeq (j + 1) < rSeq j := fun j ↦ by
    have : 0 < rSeq j - rSeq (j + 1) := by rw [hr_diff j]; positivity
    linarith
  have hk_nn : ∀ j, 0 ≤ kSeq j := fun j ↦ by
    dsimp only [kSeq]
    exact mul_nonneg hM0.le (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
  have hk_le : ∀ j, kSeq j ≤ M := fun j ↦ by
    dsimp only [kSeq]
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
    nlinarith
  have hk_diff : ∀ j, kSeq (j + 1) - kSeq j = (M / 2) * (1 / 2 : ℝ) ^ j := fun j ↦ by
    dsimp only [kSeq]; rw [pow_succ]; ring
  have hk_lt : ∀ j, kSeq j < kSeq (j + 1) := fun j ↦ by
    have : 0 < kSeq (j + 1) - kSeq j := by rw [hk_diff j]; positivity
    linarith
  have hY_nn : ∀ j, 0 ≤ Y j := fun j ↦ hI_nn (rSeq j) (kSeq j) (hr_pos j) (hr_le j) (hk_nn j)
  have hY_rec : ∀ j, Y (j + 1) ≤ (C₀ * M ^ (-p * α)) * b ^ j * Y j ^ (1 + α) := fun j ↦ by
    have h1 := hstep (hr_pos (j + 1)) (hr_lt j) (hr_le j) (hk_nn j) (hk_lt j)
    have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (p * (j : ℝ)) :=
      Real.one_le_rpow one_le_two (by positivity)
    have hpow_half : ((1 / 2 : ℝ) ^ j) ^ (-p) = (2 : ℝ) ^ (p * (j : ℝ)) := by
      rw [one_div, inv_pow, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity),
        inv_inv, ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two, mul_comm]
    have ht1 : (rSeq j - rSeq (j + 1)) ^ (-p) = (4 / R) ^ p * (2 : ℝ) ^ (p * (j : ℝ)) := by
      rw [hr_diff j, Real.mul_rpow (by positivity) (by positivity), hpow_half,
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    have ht2 : (kSeq (j + 1) / (kSeq (j + 1) - kSeq j)) ^ p ≤
        (2 : ℝ) ^ p * (2 : ℝ) ^ (p * (j : ℝ)) := by
      have hrat : kSeq (j + 1) / (kSeq (j + 1) - kSeq j) ≤ 2 * (2 : ℝ) ^ j := by
        rw [hk_diff j, div_le_iff₀ (by positivity : 0 < M / 2 * (1 / 2 : ℝ) ^ j)]
        have heq : 2 * (2 : ℝ) ^ j * (M / 2 * (1 / 2 : ℝ) ^ j) = M := by
          rw [show (2 : ℝ) * (2 : ℝ) ^ j * (M / 2 * (1 / 2 : ℝ) ^ j) =
            M * ((2 : ℝ) * (1 / 2 : ℝ)) ^ j by rw [mul_pow]; ring]; norm_num
        rw [heq]; exact hk_le (j + 1)
      calc (kSeq (j + 1) / (kSeq (j + 1) - kSeq j)) ^ p
          ≤ (2 * (2 : ℝ) ^ j) ^ p :=
            Real.rpow_le_rpow (div_nonneg (hk_nn (j + 1)) (sub_pos.mpr (hk_lt j)).le) hrat hp0.le
        _ = (2 : ℝ) ^ p * (2 : ℝ) ^ (p * (j : ℝ)) := by
            rw [Real.mul_rpow zero_le_two (by positivity), ← Real.rpow_natCast (2 : ℝ) j,
              ← Real.rpow_mul zero_le_two, show (j : ℝ) * p = p * (j : ℝ) by ring]
    have hkl_α : (kSeq (j + 1) - kSeq j) ^ (-p * α) =
        M ^ (-p * α) * (2 : ℝ) ^ (p * α) * (2 : ℝ) ^ (p * α * (j : ℝ)) := by
      have h2inv : ((2 : ℝ) ^ (-p * α))⁻¹ = (2 : ℝ) ^ (p * α) := by
        rw [neg_mul, Real.rpow_neg zero_le_two, inv_inv]
      have hhalf_α : ((1 / 2 : ℝ) ^ j) ^ (-p * α) = (2 : ℝ) ^ (p * α * (j : ℝ)) := by
        rw [one_div, inv_pow, Real.inv_rpow (by positivity), neg_mul,
          Real.rpow_neg (by positivity), inv_inv, ← Real.rpow_natCast (2 : ℝ) j,
          ← Real.rpow_mul zero_le_two, show (j : ℝ) * (p * α) = p * α * (j : ℝ) by ring]
      rw [hk_diff j, Real.mul_rpow (by positivity) (by positivity),
        Real.div_rpow hM0.le zero_le_two, div_eq_mul_inv, h2inv, hhalf_α]
    have hbj : (2 : ℝ) ^ (p * (j : ℝ)) * (2 : ℝ) ^ (p * α * (j : ℝ)) = b ^ j := by
      dsimp only [b]; rw [← Real.rpow_add two_pos, ← Real.rpow_natCast _ j,
        ← Real.rpow_mul zero_le_two]; congr 1; ring
    have hbrack : (rSeq j - rSeq (j + 1)) ^ (-p) + 1 +
          (kSeq (j + 1) / (kSeq (j + 1) - kSeq j)) ^ p ≤
        ((4 / R) ^ p + 1 + (2 : ℝ) ^ p) * (2 : ℝ) ^ (p * (j : ℝ)) := by rw [ht1]; nlinarith
    have hC_le : C_s * ((4 / R) ^ p + 1 + (2 : ℝ) ^ p) * (2 : ℝ) ^ (p * α) ≤ C₀ :=
      le_max_right _ _
    have hY_pow_nn : 0 ≤ Y j ^ (1 + α) := Real.rpow_nonneg (hY_nn j) _
    refine h1.trans ?_
    calc C_s * ((rSeq j - rSeq (j + 1)) ^ (-p) + 1 +
            (kSeq (j + 1) / (kSeq (j + 1) - kSeq j)) ^ p) *
            (kSeq (j + 1) - kSeq j) ^ (-p * α) * Y j ^ (1 + α)
        ≤ C_s * (((4 / R) ^ p + 1 + (2 : ℝ) ^ p) * (2 : ℝ) ^ (p * (j : ℝ))) *
            (M ^ (-p * α) * (2 : ℝ) ^ (p * α) * (2 : ℝ) ^ (p * α * (j : ℝ))) *
            Y j ^ (1 + α) := by rw [hkl_α]; gcongr
      _ = (C_s * ((4 / R) ^ p + 1 + (2 : ℝ) ^ p) * (2 : ℝ) ^ (p * α)) *
            M ^ (-p * α) * ((2 : ℝ) ^ (p * (j : ℝ)) * (2 : ℝ) ^ (p * α * (j : ℝ))) *
            Y j ^ (1 + α) := by ring
      _ ≤ C₀ * M ^ (-p * α) * b ^ j * Y j ^ (1 + α) := by rw [hbj]; gcongr
  have hY0_le : Y 0 ≤ (C₀ * M ^ (-p * α)) ^ (-α⁻¹) * b ^ (-(α ^ 2)⁻¹) := by
    have hY0_eq : Y 0 = Y₀ := by dsimp only [Y, Y₀, rSeq, kSeq]; norm_num
    rw [hY0_eq, Real.mul_rpow hC₀.le (Real.rpow_nonneg hM0.le _), ← Real.rpow_mul hM0.le,
      show -p * α * -α⁻¹ = p by field_simp [hα0.ne'], hMp]
    have hC_inv : C₀ ^ (-α⁻¹) * C₀ ^ α⁻¹ = 1 := by
      rw [← Real.rpow_add hC₀, neg_add_cancel, Real.rpow_zero]
    have hb_inv : b ^ (α ^ 2)⁻¹ * b ^ (-(α ^ 2)⁻¹) = 1 := by
      rw [← Real.rpow_add hb0, add_neg_cancel, Real.rpow_zero]
    have h2 : Y₀ ≤ C₀ ^ (-α⁻¹) * ((Y₀ + 1) * C₀ ^ α⁻¹ * b ^ (α ^ 2)⁻¹) * b ^ (-(α ^ 2)⁻¹) := by
      calc Y₀ ≤ Y₀ + 1 := by linarith
        _ = (Y₀ + 1) * (C₀ ^ (-α⁻¹) * C₀ ^ α⁻¹) * (b ^ (α ^ 2)⁻¹ * b ^ (-(α ^ 2)⁻¹)) := by
            rw [hC_inv, hb_inv]; ring
        _ = C₀ ^ (-α⁻¹) * ((Y₀ + 1) * C₀ ^ α⁻¹ * b ^ (α ^ 2)⁻¹) * b ^ (-(α ^ 2)⁻¹) := by ring
    exact h2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (by positivity))
  exact ⟨M, hM0, tendsto_atTop_zero_of_le_mul_pow_mul_rpow hY_nn hb1 hα0 hY0_le hY_rec⟩

/-- Restriction of a weak `p`-structure PDE from `Ω` to a ball `B(x₀, R) ⊆ Ω`. -/
private lemma weak_eq_restrictL_ball {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens E} {A : E → E → E} {f : E → ℝ} {u : W1p mu Ω (ENNReal.ofReal p)}
    (hsol : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in Ω, ⟪A x (W1p.gradient u x), ∇ (φ : E → ℝ) x⟫_ℝ ∂mu = ∫ x in Ω, f x * φ x ∂mu)
    {x₀ : E} {R : ℝ} (hball : Metric.ball x₀ R ⊆ (Ω : Set E)) :
    let U : Opens E := ⟨ball x₀ R, isOpen_ball⟩
    let uU := W1p.restrictL (U := U) hball u
    ∀ φ : 𝓓(U, ℝ),
      ∫ x in ball x₀ R, ⟪A x (W1p.gradient uU x), ∇ (φ : E → ℝ) x⟫_ℝ ∂mu =
        ∫ x in ball x₀ R, f x * φ x ∂mu := by
  intro U uU φ
  let φΩ : 𝓓(Ω, ℝ) := ⟨(φ : E → ℝ), φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hball⟩
  have hφ_eq : (φΩ : E → ℝ) = φ := rfl
  have h1 : ∫ x in ball x₀ R, ⟪A x (W1p.gradient uU x), ∇ (φ : E → ℝ) x⟫_ℝ ∂mu =
      ∫ x in Ω, ⟪A x (W1p.gradient u x), ∇ (φΩ : E → ℝ) x⟫_ℝ ∂mu := by
    have hcongr : ∫ x in ball x₀ R, ⟪A x (W1p.gradient uU x), ∇ (φ : E → ℝ) x⟫_ℝ ∂mu =
        ∫ x in ball x₀ R, ⟪A x (W1p.gradient u x), ∇ (φ : E → ℝ) x⟫_ℝ ∂mu := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_restrictL_ae (U := U) hball u] with x hx
      rw [hx]
    rw [hcongr, hφ_eq]
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero Ω.isOpen.measurableSet.nullMeasurableSet
      hball (Eventually.of_forall fun x hx ↦ ?_)).symm
    have hev : (φ : E → ℝ) =ᶠ[𝓝 x] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx.2 (φ.tsupport_subset h)
    rw [hev.gradient_eq, show ∇ (0 : E → ℝ) x = 0 from gradient_fun_const x 0, inner_zero_right]
  have h2 : ∫ x in Ω, f x * φΩ x ∂mu = ∫ x in ball x₀ R, f x * φ x ∂mu := by
    rw [hφ_eq]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero Ω.isOpen.measurableSet.nullMeasurableSet
      hball (Eventually.of_forall fun x hx ↦ ?_)
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx.2 (φ.tsupport_subset h), mul_zero]
  rw [h1, hsol φΩ, h2]

/-- **One-sided local `L^∞` bound via De Giorgi iteration.**
For a weak solution `u ∈ W^{1,p}(Ω)` (`1 < p < ∞`) of `-div(A(x, ∇u)) = f(x)` satisfying
`c₁ ‖ξ‖^p ≤ ⟪A(x, ξ), ξ⟫`, `‖A(x, ξ)‖ ≤ c₂ ‖ξ‖^{p-1}`, and `|f(x)| ≤ Λ |u(x)|^{p-1}`, on every
ball `B(x₀, R) ⊆ Ω` there is `M ≥ 0` such that `u ≤ M` a.e. on `B(x₀, R / 2)`. -/
theorem exists_ae_le_of_weakPLaplaceStruct [Nontrivial E] {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens E} {A : E → E → E} {f : E → ℝ}
    {c₁ c₂ Λ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hΛ : 0 ≤ Λ)
    {u : W1p mu Ω (ENNReal.ofReal p)}
    (hA_meas : AEStronglyMeasurable (fun x ↦ A x (W1p.gradient u x)) (mu.restrict Ω))
    (hA_coerc : ∀ᵐ x ∂mu.restrict Ω, ∀ ξ, c₁ * ‖ξ‖ ^ p ≤ ⟪A x ξ, ξ⟫_ℝ)
    (hA_grow : ∀ᵐ x ∂mu.restrict Ω, ∀ ξ, ‖A x ξ‖ ≤ c₂ * ‖ξ‖ ^ (p - 1))
    (hf_meas : AEStronglyMeasurable f (mu.restrict Ω))
    (hf_bound : ∀ᵐ x ∂mu.restrict Ω, |f x| ≤ Λ * |W1p.value u x| ^ (p - 1))
    (hsol : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in Ω, ⟪A x (W1p.gradient u x), ∇ (φ : E → ℝ) x⟫_ℝ ∂mu = ∫ x in Ω, f x * φ x ∂mu)
    {x₀ : E} {R : ℝ} (hR : 0 < R) (hball : Metric.ball x₀ R ⊆ (Ω : Set E)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂mu.restrict (Metric.ball x₀ (R / 2)), W1p.value u x ≤ M := by
  have hp0 : 0 < p := by linarith
  set U : Opens E := ⟨ball x₀ R, isOpen_ball⟩
  set uU := W1p.restrictL (U := U) hball u
  have huU_val := W1p.value_restrictL_ae (U := U) hball u
  have huU_grad := W1p.gradient_restrictL_ae (U := U) hball u
  have hA_meas_U : AEStronglyMeasurable (fun x ↦ A x (W1p.gradient uU x))
      (mu.restrict (ball x₀ R)) :=
    (hA_meas.mono_measure (Measure.restrict_mono hball le_rfl)).congr
      (huU_grad.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hA_coerc_U := ae_restrict_of_ae_restrict_of_subset hball hA_coerc
  have hA_grow_U := ae_restrict_of_ae_restrict_of_subset hball hA_grow
  have hf_meas_U := hf_meas.mono_measure (Measure.restrict_mono hball le_rfl)
  have hf_bound_U : ∀ᵐ x ∂mu.restrict (ball x₀ R), |f x| ≤ Λ * |W1p.value uU x| ^ (p - 1) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hball hf_bound, huU_val] with x hfx hxv
    rwa [hxv]
  have hweak_U : ∀ v ∈ w1p0Submodule mu U (ENNReal.ofReal p),
      ∫ x in ball x₀ R, ⟪A x (W1p.gradient uU x), W1p.gradient v x⟫_ℝ ∂mu =
        ∫ x in ball x₀ R, f x * W1p.value v x ∂mu :=
    fun v hv ↦ integral_eq_of_mem_w1p0Submodule hp hc₂ hΛ hA_meas_U hA_grow_U hf_meas_U hf_bound_U
      (weak_eq_restrictL_ball hsol hball) hv
  refine Exists.elim (exists_deGiorgi_step_ball hp hc₁ hc₂ hΛ hA_meas_U hA_coerc_U hA_grow_U
    hf_meas_U hf_bound_U hweak_U) fun α hα ↦ Exists.elim hα fun C_s hCs ↦ ?_
  refine Exists.elim (exists_deGiorgi_level_tendsto_zero hp0 hR hCs.1 hCs.2.1
    (I := fun r k ↦ ∫ x in ball x₀ r, max (W1p.value uU x - k) 0 ^ p ∂mu)
    (fun _ _ _ _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p)
    hCs.2.2) fun M hM ↦ ?_
  have hhalf_sub : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (by linarith)
  have hint_M := integrableOn_posPartAbove_rpow hp uU hM.1.le hhalf_sub
  have hle_Yj : ∀ j : ℕ, ∫ x in ball x₀ (R / 2), max (W1p.value uU x - M) 0 ^ p ∂mu ≤
      ∫ x in ball x₀ ((R / 2) * (1 + (1 / 2 : ℝ) ^ j)),
        max (W1p.value uU x - M * (1 - (1 / 2 : ℝ) ^ j)) 0 ^ p ∂mu := fun j ↦ by
    have hk_nn : 0 ≤ M * (1 - (1 / 2 : ℝ) ^ j) :=
      mul_nonneg hM.1.le (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
    have hk_le : M * (1 - (1 / 2 : ℝ) ^ j) ≤ M := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
      nlinarith [hM.1]
    have hr_ge : R / 2 ≤ (R / 2) * (1 + (1 / 2 : ℝ) ^ j) := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
      nlinarith
    have hr_le : (R / 2) * (1 + (1 / 2 : ℝ) ^ j) ≤ R := by
      have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    exact (integral_mono_ae hint_M (integrableOn_posPartAbove_rpow hp uU hk_nn hhalf_sub)
      (Eventually.of_forall fun x ↦ Real.rpow_le_rpow (le_max_right _ _)
        (max_le_max (sub_le_sub_left hk_le _) le_rfl) hp0.le)).trans
      (setIntegral_mono_set (integrableOn_posPartAbove_rpow hp uU hk_nn (ball_subset_ball hr_le))
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p)
        (Eventually.of_forall (ball_subset_ball hr_ge)))
  have hint_zero : ∫ x in ball x₀ (R / 2), max (W1p.value uU x - M) 0 ^ p ∂mu = 0 :=
    le_antisymm (ge_of_tendsto hM.2 (Eventually.of_forall hle_Yj))
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p)
  have hae_zero := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (le_max_right _ _) p) hint_M).mp hint_zero
  refine ⟨M, hM.1.le, ?_⟩
  filter_upwards [hae_zero, ae_restrict_of_ae_restrict_of_subset hhalf_sub huU_val] with x hx hxv
  have hmax0 : max (W1p.value uU x - M) 0 = 0 := by
    by_contra hne
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (le_max_right _ _) (Ne.symm hne)) p).ne' hx
  rw [← hxv]
  linarith [show W1p.value uU x - M ≤ 0 from (le_max_left _ _).trans_eq hmax0]

/-- **Two-sided local `L^∞` bound via De Giorgi iteration.**
Under the hypotheses of `exists_ae_le_of_weakPLaplaceStruct`, there exists `K ≥ 0` such that
`|u(x)| ≤ K` for a.e. `x ∈ B(x₀, R / 2)`. -/
theorem exists_ae_abs_le_of_weakPLaplaceStruct [Nontrivial E] {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Opens E} {A : E → E → E} {f : E → ℝ}
    {c₁ c₂ Λ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hΛ : 0 ≤ Λ)
    {u : W1p mu Ω (ENNReal.ofReal p)}
    (hA_meas : AEStronglyMeasurable (fun x ↦ A x (W1p.gradient u x)) (mu.restrict Ω))
    (hA_coerc : ∀ᵐ x ∂mu.restrict Ω, ∀ ξ, c₁ * ‖ξ‖ ^ p ≤ ⟪A x ξ, ξ⟫_ℝ)
    (hA_grow : ∀ᵐ x ∂mu.restrict Ω, ∀ ξ, ‖A x ξ‖ ≤ c₂ * ‖ξ‖ ^ (p - 1))
    (hf_meas : AEStronglyMeasurable f (mu.restrict Ω))
    (hf_bound : ∀ᵐ x ∂mu.restrict Ω, |f x| ≤ Λ * |W1p.value u x| ^ (p - 1))
    (hsol : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in Ω, ⟪A x (W1p.gradient u x), ∇ (φ : E → ℝ) x⟫_ℝ ∂mu = ∫ x in Ω, f x * φ x ∂mu)
    {x₀ : E} {R : ℝ} (hR : 0 < R) (hball : Metric.ball x₀ R ⊆ (Ω : Set E)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ x ∂mu.restrict (Metric.ball x₀ (R / 2)), |W1p.value u x| ≤ K := by
  obtain ⟨M₁, hM₁, hup⟩ := exists_ae_le_of_weakPLaplaceStruct hp hc₁ hc₂ hΛ hA_meas hA_coerc
    hA_grow hf_meas hf_bound hsol hR hball
  set A' : E → E → E := fun x ξ ↦ -A x (-ξ)
  have hneg_grad : W1p.gradient (-u) =ᵐ[mu.restrict Ω] fun x ↦ -W1p.gradient u x := by
    rw [W1p.gradient_neg]; exact Lp.coeFn_neg (W1p.gradient u)
  have hA'_ae : (fun x ↦ A' x (W1p.gradient (-u) x)) =ᵐ[mu.restrict Ω]
      fun x ↦ -A x (W1p.gradient u x) := by
    filter_upwards [hneg_grad] with x hx
    dsimp only [A']; rw [hx, neg_neg]
  have hA'_meas := hA_meas.neg.congr hA'_ae.symm
  have hA'_coerc : ∀ᵐ x ∂mu.restrict Ω, ∀ ξ, c₁ * ‖ξ‖ ^ p ≤ ⟪A' x ξ, ξ⟫_ℝ := by
    filter_upwards [hA_coerc] with x hx ξ
    dsimp only [A']; rw [inner_neg_left, ← inner_neg_right, ← norm_neg ξ]; exact hx (-ξ)
  have hA'_grow : ∀ᵐ x ∂mu.restrict Ω, ∀ ξ, ‖A' x ξ‖ ≤ c₂ * ‖ξ‖ ^ (p - 1) := by
    filter_upwards [hA_grow] with x hx ξ
    dsimp only [A']; rw [norm_neg, ← norm_neg ξ]; exact hx (-ξ)
  have hf'_bound : ∀ᵐ x ∂mu.restrict Ω, |(-f) x| ≤ Λ * |W1p.value (-u) x| ^ (p - 1) := by
    filter_upwards [hf_bound, W1p.value_neg_ae u] with x hfx hxv
    simp only [Pi.neg_apply, abs_neg, hxv]; exact hfx
  have hsol' : ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in Ω, ⟪A' x (W1p.gradient (-u) x), ∇ (φ : E → ℝ) x⟫_ℝ ∂mu =
        ∫ x in Ω, (-f) x * φ x ∂mu := fun φ ↦ by
    have h1 : ∫ x in Ω, ⟪A' x (W1p.gradient (-u) x), ∇ (φ : E → ℝ) x⟫_ℝ ∂mu =
        -∫ x in Ω, ⟪A x (W1p.gradient u x), ∇ (φ : E → ℝ) x⟫_ℝ ∂mu := by
      rw [← integral_neg]
      refine integral_congr_ae (hA'_ae.mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx, inner_neg_left])
    have h2 : ∫ x in Ω, (-f) x * φ x ∂mu = -∫ x in Ω, f x * φ x ∂mu := by
      rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
    rw [h1, h2, hsol φ]
  obtain ⟨M₂, hM₂, hlow⟩ := exists_ae_le_of_weakPLaplaceStruct hp hc₁ hc₂ hΛ hA'_meas hA'_coerc
    hA'_grow hf_meas.neg hf'_bound hsol' hR hball
  have hhalf_sub : ball x₀ (R / 2) ⊆ (Ω : Set E) := (ball_subset_ball (by linarith)).trans hball
  refine ⟨max M₁ M₂, le_max_of_le_left hM₁, ?_⟩
  filter_upwards [hup, hlow, ae_restrict_of_ae_restrict_of_subset hhalf_sub (W1p.value_neg_ae u)]
    with x h1 h2 hneg
  rw [hneg, Pi.neg_apply] at h2
  exact abs_le.mpr ⟨by linarith [le_max_right M₁ M₂], h1.trans (le_max_left M₁ M₂)⟩

end MainBounds

end TauCeti.PDE

end
