/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Degree-$q$ Uniform Convexity (`q ≥ 2`) and Norm Powers

Theory of degree-$q$ uniformly convex functions on real inner product spaces (`q ≥ 2`):

1. **Definition & API**: `PaperLib.Optimization.IsUniformlyConvexDegOn` defined via the standard
   convex-combination inequality on a convex set `S`, which implies `ConvexOn ℝ S f`, satisfies
   supporting-hyperplane / subgradient bounds (`tangent_le`, `subgrad_le`, `subgrad_univ_le`) with
   the same modulus `σ_q`, global-minimizer growth (`isMinOn_le`), algebraic closure
   (`add_convex`, `add`, `const_mul`), and first-order criteria
   (`isUniformlyConvexDegOn_of_tangent_ineq`, `isUniformlyConvexDegOn_of_hasFDerivAt`).
2. **Norm-power strong monotonicity**: for `q ≥ 2`, `x ↦ ‖x‖ ^ (q - 2) • x` is strongly monotone
   of degree `q` with optimal constant `(1 / 2) ^ (q - 2)` (`norm_rpow_smul_strong_monotone`,
   `le_half_rpow_of_norm_rpow_smul_strong_monotone`).
3. **Norm-power uniform convexity**: for every `x₀ : E` and `q ≥ 2`, `x ↦ (1 / q) * ‖x - x₀‖ ^ q`
   is uniformly convex of degree `q` with Nesterov modulus `(1 / 2) ^ (q - 2)` on any convex set `S`
   (`isUniformlyConvexDegOn_div_rpow_on`, `isUniformlyConvexDegOn_div_rpow`), together with the
   modulus upper bound `σ_q ≤ q / 2 ^ (q - 1)` on `[Nontrivial E]`
   (`sigma_le_div_two_rpow_of_isUniformlyConvexDegOn_div_rpow`).

## Main definitions

- `PaperLib.Optimization.IsUniformlyConvexDegOn`

## Main results

- `PaperLib.Optimization.isUniformlyConvexDegOn_iff`,
  `PaperLib.Optimization.IsUniformlyConvexDegOn.two_le`,
  `PaperLib.Optimization.IsUniformlyConvexDegOn.sigma_pos`,
  `PaperLib.Optimization.IsUniformlyConvexDegOn.convex`,
  `PaperLib.Optimization.IsUniformlyConvexDegOn.combo_le`,
  `PaperLib.Optimization.IsUniformlyConvexDegOn.convexOn`,
  `PaperLib.Optimization.IsUniformlyConvexDegOn.mono_sigma`,
  `PaperLib.Optimization.IsUniformlyConvexDegOn.mono_set`,
  `PaperLib.Optimization.IsUniformlyConvexDegOn.add_convex`,
  `PaperLib.Optimization.IsUniformlyConvexDegOn.add`,
  `PaperLib.Optimization.IsUniformlyConvexDegOn.const_mul`,
  `PaperLib.Optimization.IsUniformlyConvexDegOn.tangent_le`,
  `PaperLib.Optimization.IsUniformlyConvexDegOn.subgrad_le`,
  `PaperLib.Optimization.IsUniformlyConvexDegOn.subgrad_univ_le`,
  `PaperLib.Optimization.IsUniformlyConvexDegOn.isMinOn_le`,
  `PaperLib.Optimization.isUniformlyConvexDegOn_of_tangent_ineq`,
  `PaperLib.Optimization.isUniformlyConvexDegOn_of_hasFDerivAt`.
- `PaperLib.Optimization.norm_rpow_smul_strong_monotone`,
  `PaperLib.Optimization.le_half_rpow_of_norm_rpow_smul_strong_monotone`,
  `PaperLib.Optimization.isUniformlyConvexDegOn_div_rpow_on`,
  `PaperLib.Optimization.isUniformlyConvexDegOn_div_rpow`,
  `PaperLib.Optimization.sigma_le_div_two_rpow_of_isUniformlyConvexDegOn_div_rpow`.

All results are proved under standard Lean axioms.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace PaperLib.Optimization

section UniformConvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A function `f : E → ℝ` is **uniformly convex of degree `q ≥ 2` with modulus `σ_q > 0`** on
`S : Set E` if `2 ≤ q`, `0 < σ_q`, `S` is convex, and for all `x, y ∈ S` and `a, b ≥ 0` with
`a + b = 1`,
`f (a • x + b • y) + (σ_q / q) * (a * b * (a ^ (q - 1) + b ^ (q - 1))) * ‖x - y‖ ^ q ≤
  a * f x + b * f y`. -/
@[expose]
def IsUniformlyConvexDegOn (f : E → ℝ) (S : Set E) (q σ_q : ℝ) : Prop :=
  2 ≤ q ∧ 0 < σ_q ∧ Convex ℝ S ∧
    ∀ ⦃x y : E⦄, x ∈ S → y ∈ S → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
      f (a • x + b • y) + (σ_q / q) * (a * b * (a ^ (q - 1) + b ^ (q - 1))) * ‖x - y‖ ^ q ≤
        a * f x + b * f y

/-- Characterization of `IsUniformlyConvexDegOn` by its defining inequality. -/
theorem isUniformlyConvexDegOn_iff (f : E → ℝ) (S : Set E) (q σ_q : ℝ) :
    IsUniformlyConvexDegOn f S q σ_q ↔
      2 ≤ q ∧ 0 < σ_q ∧ Convex ℝ S ∧
        ∀ ⦃x y : E⦄, x ∈ S → y ∈ S → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
          f (a • x + b • y) +
              (σ_q / q) * (a * b * (a ^ (q - 1) + b ^ (q - 1))) * ‖x - y‖ ^ q ≤
            a * f x + b * f y :=
  Iff.rfl

/-- The degree `q` in `IsUniformlyConvexDegOn` satisfies `2 ≤ q`. -/
theorem IsUniformlyConvexDegOn.two_le {f : E → ℝ} {S : Set E} {q σ_q : ℝ}
    (hf : IsUniformlyConvexDegOn f S q σ_q) : 2 ≤ q :=
  hf.1

/-- The modulus `σ_q` in `IsUniformlyConvexDegOn` is positive. -/
theorem IsUniformlyConvexDegOn.sigma_pos {f : E → ℝ} {S : Set E} {q σ_q : ℝ}
    (hf : IsUniformlyConvexDegOn f S q σ_q) : 0 < σ_q :=
  hf.2.1

/-- The domain `S` in `IsUniformlyConvexDegOn` is convex. -/
theorem IsUniformlyConvexDegOn.convex {f : E → ℝ} {S : Set E} {q σ_q : ℝ}
    (hf : IsUniformlyConvexDegOn f S q σ_q) : Convex ℝ S :=
  hf.2.2.1

/-- The defining convex-combination inequality of `IsUniformlyConvexDegOn`. -/
theorem IsUniformlyConvexDegOn.combo_le {f : E → ℝ} {S : Set E} {q σ_q : ℝ}
    (hf : IsUniformlyConvexDegOn f S q σ_q) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a • x + b • y) + (σ_q / q) * (a * b * (a ^ (q - 1) + b ^ (q - 1))) * ‖x - y‖ ^ q ≤
      a * f x + b * f y :=
  hf.2.2.2 hx hy ha hb hab

/-- Every degree-`q` uniformly convex function on `S` is convex on `S`. -/
theorem IsUniformlyConvexDegOn.convexOn {f : E → ℝ} {S : Set E} {q σ_q : ℝ}
    (hf : IsUniformlyConvexDegOn f S q σ_q) : ConvexOn ℝ S f := by
  refine ⟨hf.convex, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hcombo := hf.combo_le hx hy ha hb hab
  have hq : 0 < q := by linarith [hf.two_le]
  have hσ : 0 < σ_q := hf.sigma_pos
  have haq : 0 ≤ a ^ (q - 1) := Real.rpow_nonneg ha _
  have hbq : 0 ≤ b ^ (q - 1) := Real.rpow_nonneg hb _
  have hnn : 0 ≤ (σ_q / q) * (a * b * (a ^ (q - 1) + b ^ (q - 1))) * ‖x - y‖ ^ q := by
    positivity
  simpa only [smul_eq_mul] using le_trans (le_add_of_nonneg_right hnn) hcombo

/-- Monotonicity of `IsUniformlyConvexDegOn` in the modulus `σ_q`. -/
theorem IsUniformlyConvexDegOn.mono_sigma {f : E → ℝ} {S : Set E} {q σ₁ σ₂ : ℝ}
    (hf : IsUniformlyConvexDegOn f S q σ₂) (hσ₁ : 0 < σ₁) (hσ : σ₁ ≤ σ₂) :
    IsUniformlyConvexDegOn f S q σ₁ := by
  refine ⟨hf.two_le, hσ₁, hf.convex, fun x y hx hy a b ha hb hab ↦ ?_⟩
  have hle := hf.combo_le hx hy ha hb hab
  have hq : 0 < q := by linarith [hf.two_le]
  have haq : 0 ≤ a ^ (q - 1) := Real.rpow_nonneg ha _
  have hbq : 0 ≤ b ^ (q - 1) := Real.rpow_nonneg hb _
  have hterm : (σ₁ / q) * (a * b * (a ^ (q - 1) + b ^ (q - 1))) * ‖x - y‖ ^ q ≤
      (σ₂ / q) * (a * b * (a ^ (q - 1) + b ^ (q - 1))) * ‖x - y‖ ^ q := by
    gcongr
  linarith

/-- Restriction of `IsUniformlyConvexDegOn` to a convex subset. -/
theorem IsUniformlyConvexDegOn.mono_set {f : E → ℝ} {S S' : Set E} {q σ_q : ℝ}
    (hf : IsUniformlyConvexDegOn f S q σ_q) (hS' : Convex ℝ S') (hsub : S' ⊆ S) :
    IsUniformlyConvexDegOn f S' q σ_q :=
  ⟨hf.two_le, hf.sigma_pos, hS', fun _ _ hx hy _ _ ha hb hab ↦
    hf.combo_le (hsub hx) (hsub hy) ha hb hab⟩

/-- Adding a convex function preserves `IsUniformlyConvexDegOn` with the same modulus `σ_q`. -/
theorem IsUniformlyConvexDegOn.add_convex {f g : E → ℝ} {S : Set E} {q σ_q : ℝ}
    (hf : IsUniformlyConvexDegOn f S q σ_q) (hg : ConvexOn ℝ S g) :
    IsUniformlyConvexDegOn (fun x ↦ f x + g x) S q σ_q := by
  refine ⟨hf.two_le, hf.sigma_pos, hf.convex, fun x y hx hy a b ha hb hab ↦ ?_⟩
  have hf_le := hf.combo_le hx hy ha hb hab
  have hg_le := hg.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hg_le
  linarith

/-- Sum of two degree-`q` uniformly convex functions is degree-`q` uniformly convex with the sum
of their moduli. -/
theorem IsUniformlyConvexDegOn.add {f g : E → ℝ} {S : Set E} {q σ₁ σ₂ : ℝ}
    (hf : IsUniformlyConvexDegOn f S q σ₁) (hg : IsUniformlyConvexDegOn g S q σ₂) :
    IsUniformlyConvexDegOn (fun x ↦ f x + g x) S q (σ₁ + σ₂) := by
  refine ⟨hf.two_le, add_pos hf.sigma_pos hg.sigma_pos, hf.convex,
    fun x y hx hy a b ha hb hab ↦ ?_⟩
  have hf_le := hf.combo_le hx hy ha hb hab
  have hg_le := hg.combo_le hx hy ha hb hab
  have hadd : ((σ₁ + σ₂) / q) * (a * b * (a ^ (q - 1) + b ^ (q - 1))) * ‖x - y‖ ^ q =
      (σ₁ / q) * (a * b * (a ^ (q - 1) + b ^ (q - 1))) * ‖x - y‖ ^ q +
        (σ₂ / q) * (a * b * (a ^ (q - 1) + b ^ (q - 1))) * ‖x - y‖ ^ q := by
    ring
  linarith

/-- Positive scalar multiplication preserves `IsUniformlyConvexDegOn`. -/
theorem IsUniformlyConvexDegOn.const_mul {f : E → ℝ} {S : Set E} {q σ_q c : ℝ}
    (hc : 0 < c) (hf : IsUniformlyConvexDegOn f S q σ_q) :
    IsUniformlyConvexDegOn (fun x ↦ c * f x) S q (c * σ_q) := by
  refine ⟨hf.two_le, mul_pos hc hf.sigma_pos, hf.convex, fun x y hx hy a b ha hb hab ↦ ?_⟩
  have hle := mul_le_mul_of_nonneg_left (hf.combo_le hx hy ha hb hab) hc.le
  have hmul : c * ((σ_q / q) * (a * b * (a ^ (q - 1) + b ^ (q - 1))) * ‖x - y‖ ^ q) =
      ((c * σ_q) / q) * (a * b * (a ^ (q - 1) + b ^ (q - 1))) * ‖x - y‖ ^ q := by ring
  linarith

/-- Supporting-hyperplane inequality for `IsUniformlyConvexDegOn` with exact modulus `σ_q`. -/
theorem IsUniformlyConvexDegOn.tangent_le {f : E → ℝ} {S : Set E} {q σ_q : ℝ}
    (hf : IsUniformlyConvexDegOn f S q σ_q) {x y v : E} (hx : x ∈ S) (hy : y ∈ S)
    (hv : ∀ z ∈ S, f x + ⟪v, z - x⟫ ≤ f z) :
    f x + ⟪v, y - x⟫ + (σ_q / q) * ‖x - y‖ ^ q ≤ f y := by
  have hq1_pos : 0 < q - 1 := by linarith [hf.two_le]
  let φ : ℝ → ℝ := fun t ↦
    f x + ⟪v, y - x⟫ + (σ_q / q) * ((1 - t) * ((1 - t) ^ (q - 1) + t ^ (q - 1))) * ‖x - y‖ ^ q
  have hφ_tend : Tendsto φ (𝓝[>] (0 : ℝ))
      (𝓝 (f x + ⟪v, y - x⟫ + (σ_q / q) * ‖x - y‖ ^ q)) := by
    have h1m : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hcont : Continuous (fun t : ℝ ↦ 1 - t) := continuous_const.sub continuous_id
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hpow1 : Tendsto (fun t : ℝ ↦ (1 - t) ^ (q - 1)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hcont : ContinuousAt (fun u : ℝ ↦ u ^ (q - 1)) 1 :=
        Real.continuousAt_rpow_const 1 (q - 1) (Or.inl one_ne_zero)
      simpa only [Function.comp_def, Real.one_rpow] using hcont.tendsto.comp h1m
    have hpow2 : Tendsto (fun t : ℝ ↦ t ^ (q - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : ContinuousAt (fun u : ℝ ↦ u ^ (q - 1)) 0 :=
        Real.continuousAt_rpow_const 0 (q - 1) (Or.inr hq1_pos.le)
      simpa [Real.zero_rpow hq1_pos.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hfac : Tendsto (fun t : ℝ ↦ (1 - t) * ((1 - t) ^ (q - 1) + t ^ (q - 1)))
        (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using h1m.mul (hpow1.add hpow2)
    simpa [φ] using tendsto_const_nhds.add
      ((tendsto_const_nhds.mul hfac).mul tendsto_const_nhds)
  refine le_of_tendsto hφ_tend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  let z : E := (1 - t) • x + t • y
  have hz : z ∈ S := hf.convex hx hy (sub_nonneg.mpr ht1.le) ht0.le (by ring)
  have hzx : z - x = t • (y - x) := by
    dsimp [z]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hsub := hv z hz
  rw [hzx, real_inner_smul_right] at hsub
  have hcombo := hf.combo_le hx hy (sub_nonneg.mpr ht1.le) ht0.le (by ring)
  change f z + (σ_q / q) * ((1 - t) * t * ((1 - t) ^ (q - 1) + t ^ (q - 1))) * ‖x - y‖ ^ q ≤
      (1 - t) * f x + t * f y at hcombo
  have hmul : t * φ t ≤ t * f y := by
    dsimp [φ]
    have hlhs : t * (f x + ⟪v, y - x⟫ +
        (σ_q / q) * ((1 - t) * ((1 - t) ^ (q - 1) + t ^ (q - 1))) * ‖x - y‖ ^ q) =
        (f x + t * ⟪v, y - x⟫) - (1 - t) * f x +
          (σ_q / q) * ((1 - t) * t * ((1 - t) ^ (q - 1) + t ^ (q - 1))) * ‖x - y‖ ^ q := by
      ring
    linarith
  exact le_of_mul_le_mul_left hmul ht0

/-- Restricted-subdifferential inequality for `IsUniformlyConvexDegOn`. -/
theorem IsUniformlyConvexDegOn.subgrad_le {f : E → ℝ} {S : Set E} [DecidablePred (· ∈ S)]
    {q σ_q : ℝ} (hf : IsUniformlyConvexDegOn f S q σ_q) {x y v : E} (hx : x ∈ S) (hy : y ∈ S)
    (hv : v ∈ TauCeti.subdifferential (innerₗ E)
      (fun z ↦ if z ∈ S then (f z : EReal) else ⊤) x) :
    f x + ⟪v, y - x⟫ + (σ_q / q) * ‖x - y‖ ^ q ≤ f y := by
  rw [TauCeti.mem_subdifferential_ite_iff (innerₗ E) hx] at hv
  simp only [innerₗ_apply_apply, real_inner_comm] at hv
  exact hf.tangent_le hx hy hv

/-- Full-space subdifferential inequality for `IsUniformlyConvexDegOn` on `Set.univ`. -/
theorem IsUniformlyConvexDegOn.subgrad_univ_le {f : E → ℝ} {q σ_q : ℝ}
    (hf : IsUniformlyConvexDegOn f Set.univ q σ_q) {x y v : E}
    (hv : v ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x) :
    f x + ⟪v, y - x⟫ + (σ_q / q) * ‖x - y‖ ^ q ≤ f y := by
  rw [TauCeti.mem_subdifferential_coe_iff (innerₗ E) f] at hv
  simp only [innerₗ_apply_apply, real_inner_comm] at hv
  exact hf.tangent_le (Set.mem_univ x) (Set.mem_univ y) fun z _ ↦ hv z

/-- Global-minimizer growth inequality for degree-`q` uniformly convex functions: if `xStar ∈ S`
minimizes `f` on `S`, then `f xStar + (σ_q / q) * ‖y - xStar‖ ^ q ≤ f y` for every `y ∈ S`. -/
theorem IsUniformlyConvexDegOn.isMinOn_le {f : E → ℝ} {S : Set E} {q σ_q : ℝ}
    (hf : IsUniformlyConvexDegOn f S q σ_q) {xStar y : E} (hxStar : xStar ∈ S)
    (hmin : IsMinOn f S xStar) (hy : y ∈ S) :
    f xStar + (σ_q / q) * ‖y - xStar‖ ^ q ≤ f y := by
  have h0 : ∀ z ∈ S, f xStar + ⟪(0 : E), z - xStar⟫ ≤ f z := fun z hz ↦ by
    rw [inner_zero_left, add_zero]
    exact hmin hz
  have hle := hf.tangent_le hxStar hy h0
  simpa [inner_zero_left, norm_sub_rev] using hle

/-- First-order supporting-vector criterion for `IsUniformlyConvexDegOn`: on a convex set `S`,
if `g : E → E` satisfies `f x + ⟪g x, y - x⟫ + (σ_q / q) * ‖x - y‖ ^ q ≤ f y` for all `x, y ∈ S`,
then `f` is uniformly convex of degree `q` with modulus `σ_q` on `S`. -/
theorem isUniformlyConvexDegOn_of_tangent_ineq {f : E → ℝ} {S : Set E} (hS : Convex ℝ S)
    {q σ_q : ℝ} (hq : 2 ≤ q) (hσ : 0 < σ_q) {g : E → E}
    (hineq : ∀ x ∈ S, ∀ y ∈ S, f x + ⟪g x, y - x⟫ + (σ_q / q) * ‖x - y‖ ^ q ≤ f y) :
    IsUniformlyConvexDegOn f S q σ_q := by
  refine ⟨hq, hσ, hS, fun x y hx hy a b ha hb hab ↦ ?_⟩
  have hq_ne : q ≠ 0 := by linarith
  have hq1_ne : q - 1 ≠ 0 := by linarith
  let z : E := a • x + b • y
  have hz : z ∈ S := hS hx hy ha hb hab
  have hx_le := mul_le_mul_of_nonneg_left (hineq z hz x hx) ha
  have hy_le := mul_le_mul_of_nonneg_left (hineq z hz y hy) hb
  have hzx : z - x = b • (y - x) := by
    dsimp [z]
    calc
      a • x + b • y - x = a • x + b • y - (a + b) • x := by rw [hab, one_smul]
      _ = b • (y - x) := by rw [add_smul, smul_sub]; abel
  have hzy : z - y = a • (x - y) := by
    dsimp [z]
    calc
      a • x + b • y - y = a • x + b • y - (a + b) • y := by rw [hab, one_smul]
      _ = a • (x - y) := by rw [add_smul, smul_sub]; abel
  have hxz_sub : x - z = -b • (y - x) := by rw [← neg_sub z x, hzx, neg_smul]
  have hyz_sub : y - z = -a • (x - y) := by rw [← neg_sub z y, hzy, neg_smul]
  have hlin : a * ⟪g z, x - z⟫ + b * ⟪g z, y - z⟫ = 0 := by
    rw [hxz_sub, hyz_sub, real_inner_smul_right, real_inner_smul_right]
    have hswap : ⟪g z, y - x⟫ = -⟪g z, x - y⟫ := by rw [← inner_neg_right, neg_sub]
    rw [hswap]
    ring
  have hnorm_zx : ‖z - x‖ ^ q = b ^ q * ‖x - y‖ ^ q := by
    rw [hzx, norm_smul, Real.norm_of_nonneg hb, Real.mul_rpow hb (norm_nonneg _), norm_sub_rev]
  have hnorm_zy : ‖z - y‖ ^ q = a ^ q * ‖x - y‖ ^ q := by
    rw [hzy, norm_smul, Real.norm_of_nonneg ha, Real.mul_rpow ha (norm_nonneg _)]
  have ha_pow : a ^ q = a * a ^ (q - 1) := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp [Real.zero_rpow hq_ne]
    · rw [show q = (q - 1) + 1 by ring, Real.rpow_add_one ha_pos.ne']; ring_nf
  have hb_pow : b ^ q = b * b ^ (q - 1) := by
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp [Real.zero_rpow hq_ne]
    · rw [show q = (q - 1) + 1 by ring, Real.rpow_add_one hb_pos.ne']; ring_nf
  have hf_sum : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
  have hpow_sum :
      a * ((σ_q / q) * ‖z - x‖ ^ q) + b * ((σ_q / q) * ‖z - y‖ ^ q) =
        (σ_q / q) * (a * b * (a ^ (q - 1) + b ^ (q - 1))) * ‖x - y‖ ^ q := by
    rw [hnorm_zx, hnorm_zy, ha_pow, hb_pow]
    ring
  linarith

/-- Every Fréchet-differentiable function satisfying the global degree-`q` gradient inequality on a
convex set `S` is degree-`q` uniformly convex on `S`. -/
theorem isUniformlyConvexDegOn_of_hasFDerivAt {f : E → ℝ} {S : Set E} (hS : Convex ℝ S)
    {q σ_q : ℝ} (hq : 2 ≤ q) (hσ : 0 < σ_q) {g : E → E}
    (_hgrad : ∀ x ∈ S, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hineq : ∀ x ∈ S, ∀ y ∈ S, f x + ⟪g x, y - x⟫ + (σ_q / q) * ‖x - y‖ ^ q ≤ f y) :
    IsUniformlyConvexDegOn f S q σ_q :=
  isUniformlyConvexDegOn_of_tangent_ineq hS hq hσ hineq

private lemma two_mul_inner_norm_rpow_smul_sub {r : ℝ} (x y : E) :
    2 * ⟪‖y‖ ^ r • y - ‖x‖ ^ r • x, y - x⟫ =
      (‖y‖ ^ r + ‖x‖ ^ r) * ‖y - x‖ ^ 2 + (‖y‖ ^ r - ‖x‖ ^ r) * (‖y‖ ^ 2 - ‖x‖ ^ 2) := by
  have hxy : ⟪x, y⟫ = (‖y‖ ^ 2 + ‖x‖ ^ 2 - ‖y - x‖ ^ 2) / 2 := by
    have hn := norm_sub_sq_real x y
    rw [norm_sub_rev] at hn
    linarith
  have hyx : ⟪y, x⟫ = (‖y‖ ^ 2 + ‖x‖ ^ 2 - ‖y - x‖ ^ 2) / 2 := by
    have hn := norm_sub_sq_real y x
    linarith
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hxy, hyx]
  ring

private lemma real_rpow_add_le_add_rpow {u v s : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 1 ≤ s) :
    u ^ s + v ^ s ≤ (u + v) ^ s := by
  rcases eq_or_lt_of_le (add_nonneg hu hv) with huv | huv
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    subst hu0; subst hv0
    simp [Real.zero_rpow (by linarith : s ≠ 0)]
  · have hu1 : u / (u + v) ≤ 1 := (div_le_one huv).mpr (by linarith)
    have hv1 : v / (u + v) ≤ 1 := (div_le_one huv).mpr (by linarith)
    have h1 : (u / (u + v)) ^ s ≤ u / (u + v) :=
      Real.rpow_le_self_of_le_one (div_nonneg hu huv.le) hu1 hs
    have h2 : (v / (u + v)) ^ s ≤ v / (u + v) :=
      Real.rpow_le_self_of_le_one (div_nonneg hv huv.le) hv1 hs
    rw [Real.div_rpow hu huv.le] at h1
    rw [Real.div_rpow hv huv.le] at h2
    have hsum : u ^ s / (u + v) ^ s + v ^ s / (u + v) ^ s ≤ 1 := by
      have heq : u / (u + v) + v / (u + v) = 1 := by field_simp [huv.ne']
      linarith
    have hpos : 0 < (u + v) ^ s := Real.rpow_pos_of_pos huv s
    rw [← add_div, div_le_one hpos] at hsum
    exact hsum

private lemma real_rpow_pair_ineq {a b c r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a)
    (hc : 0 ≤ c) (hc_lo : a - b ≤ c) (hc_hi : c ≤ a + b) (hr : 0 ≤ r) :
    2 ^ (1 - r) * c ^ (r + 2) ≤
      (a ^ r + b ^ r) * c ^ 2 + (a ^ r - b ^ r) * (a ^ 2 - b ^ 2) := by
  let ψ : ℝ → ℝ := fun t ↦ (a ^ r + b ^ r) * t + (a ^ r - b ^ r) * (a ^ 2 - b ^ 2) -
    2 ^ (1 - r) * t ^ (1 + r / 2)
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) ψ := by
    have haff : ConcaveOn ℝ (Set.Ici (0 : ℝ))
        (fun t : ℝ ↦ (a ^ r + b ^ r) * t + (a ^ r - b ^ r) * (a ^ 2 - b ^ 2)) :=
      ⟨convex_Ici 0, fun x _ y _ s t _ _ hst ↦ by
        simp only [smul_eq_mul]
        have heq : s * (a ^ r - b ^ r) * (a ^ 2 - b ^ 2) +
            t * (a ^ r - b ^ r) * (a ^ 2 - b ^ 2) =
            (s + t) * (a ^ r - b ^ r) * (a ^ 2 - b ^ 2) := by ring
        rw [hst, one_mul] at heq
        linarith⟩
    have hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ 2 ^ (1 - r) * t ^ (1 + r / 2)) := by
      simpa [smul_eq_mul] using (convexOn_rpow (by linarith : (1 : ℝ) ≤ 1 + r / 2)).smul
        (Real.rpow_nonneg zero_le_two (1 - r))
    exact haff.sub hcvx
  have hpow_succ : ∀ u : ℝ, 0 ≤ u → u ^ (r + 1) = u * u ^ r := fun u hu ↦ by
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp [Real.zero_rpow (by linarith : r + 1 ≠ 0)]
    · rw [Real.rpow_add_one hu_pos.ne' r]; ring
  have hlo : 0 ≤ ψ ((a - b) ^ 2) := by
    have hid : (a ^ r + b ^ r) * (a - b) ^ 2 + (a ^ r - b ^ r) * (a ^ 2 - b ^ 2) =
        2 * (a - b) * (a ^ (r + 1) - b ^ (r + 1)) := by
      rw [hpow_succ a ha, hpow_succ b hb]; ring
    have hdiff : (a - b) ^ (r + 1) ≤ a ^ (r + 1) - b ^ (r + 1) := by
      have hsub := real_rpow_add_le_add_rpow hb (sub_nonneg.mpr hba) (by linarith : 1 ≤ r + 1)
      rw [add_sub_cancel] at hsub; linarith
    have h2 : (2 : ℝ) ^ (1 - r) ≤ 2 := by
      calc (2 : ℝ) ^ (1 - r) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = 2 := Real.rpow_one 2
    have hrpow : ((a - b) ^ 2) ^ (1 + r / 2) = (a - b) ^ (r + 2) := by
      rw [← Real.rpow_natCast (a - b) 2, ← Real.rpow_mul (sub_nonneg.mpr hba)]
      congr 1; ring
    have hpow2 : (a - b) ^ (r + 2) = (a - b) * (a - b) ^ (r + 1) := by
      rcases eq_or_lt_of_le (sub_nonneg.mpr hba) with h0 | hpos
      · simp [← h0, Real.zero_rpow (by linarith : r + 2 ≠ 0)]
      · rw [show r + 2 = (r + 1) + 1 by ring, Real.rpow_add_one hpos.ne']; ring
    dsimp only [ψ]
    rw [hid, hrpow, hpow2]
    have hmul1 : 2 * (a - b) * (a - b) ^ (r + 1) ≤ 2 * (a - b) * (a ^ (r + 1) - b ^ (r + 1)) :=
      mul_le_mul_of_nonneg_left hdiff (by linarith)
    have hmul2 : 2 ^ (1 - r) * ((a - b) * (a - b) ^ (r + 1)) ≤
        2 * ((a - b) * (a - b) ^ (r + 1)) :=
      mul_le_mul_of_nonneg_right h2 (mul_nonneg (sub_nonneg.mpr hba)
        (Real.rpow_nonneg (sub_nonneg.mpr hba) _))
    linarith
  have hhi : 0 ≤ ψ ((a + b) ^ 2) := by
    have hid : (a ^ r + b ^ r) * (a + b) ^ 2 + (a ^ r - b ^ r) * (a ^ 2 - b ^ 2) =
        2 * (a + b) * (a ^ (r + 1) + b ^ (r + 1)) := by
      rw [hpow_succ a ha, hpow_succ b hb]; ring
    have hjensen := (convexOn_rpow (by linarith : (1 : ℝ) ≤ r + 1)).2
      (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hjensen
    have hmid : (1 / 2 * a + 1 / 2 * b) ^ (r + 1) =
        (2 : ℝ) ^ (-(r + 1)) * (a + b) ^ (r + 1) := by
      rw [show 1 / 2 * a + 1 / 2 * b = 2⁻¹ * (a + b) by ring,
        Real.mul_rpow (by norm_num) (add_nonneg ha hb), ← Real.rpow_neg_one 2,
        ← Real.rpow_mul zero_le_two]
      congr 2; ring
    rw [hmid] at hjensen
    have h2mul : (2 : ℝ) * (2 : ℝ) ^ (-(r + 1)) = (2 : ℝ) ^ (-r) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ (-(r + 1)) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(r + 1)) by
        rw [Real.rpow_one], ← Real.rpow_add zero_lt_two]
      congr 1; ring
    have hlower : (2 : ℝ) ^ (-r) * (a + b) ^ (r + 1) ≤ a ^ (r + 1) + b ^ (r + 1) := by
      have hm := mul_le_mul_of_nonneg_left hjensen (by norm_num : (0 : ℝ) ≤ 2)
      calc (2 : ℝ) ^ (-r) * (a + b) ^ (r + 1)
          = 2 * ((2 : ℝ) ^ (-(r + 1)) * (a + b) ^ (r + 1)) := by rw [← h2mul]; ring
        _ ≤ 2 * (1 / 2 * a ^ (r + 1) + 1 / 2 * b ^ (r + 1)) := hm
        _ = a ^ (r + 1) + b ^ (r + 1) := by ring
    have hrpow : ((a + b) ^ 2) ^ (1 + r / 2) = (a + b) ^ (r + 2) := by
      rw [← Real.rpow_natCast (a + b) 2, ← Real.rpow_mul (add_nonneg ha hb)]
      congr 1; ring
    have hpow2 : (a + b) ^ (r + 2) = (a + b) * (a + b) ^ (r + 1) := by
      rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
      · simp [← h0, Real.zero_rpow (by linarith : r + 2 ≠ 0)]
      · rw [show r + 2 = (r + 1) + 1 by ring, Real.rpow_add_one hpos.ne']; ring
    have h2split : (2 : ℝ) ^ (1 - r) = 2 * (2 : ℝ) ^ (-r) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ (-r) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-r) by rw [Real.rpow_one],
        ← Real.rpow_add zero_lt_two]
      ring_nf
    dsimp only [ψ]
    rw [hid, hrpow, hpow2, h2split]
    have hm := mul_le_mul_of_nonneg_left hlower (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (add_nonneg ha hb))
    linarith
  have hmem : c ^ 2 ∈ Set.Icc ((a - b) ^ 2) ((a + b) ^ 2) :=
    ⟨(sq_le_sq₀ (sub_nonneg.mpr hba) hc).mpr hc_lo,
     (sq_le_sq₀ hc (add_nonneg ha hb)).mpr hc_hi⟩
  have hmin := hconc.min_le_of_mem_Icc (Set.mem_Ici.mpr (sq_nonneg _))
    (Set.mem_Ici.mpr (sq_nonneg _)) hmem
  have hψ_nonneg : 0 ≤ ψ (c ^ 2) := (le_min hlo hhi).trans hmin
  have hcrpow : (c ^ 2) ^ (1 + r / 2) = c ^ (r + 2) := by
    rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc]
    congr 1; ring
  dsimp only [ψ] at hψ_nonneg
  rw [hcrpow] at hψ_nonneg
  linarith

/-- **Strong monotonicity of the degree-`q` norm-power gradient map** (`q ≥ 2`): for all
`x, y : E`,
`(1 / 2) ^ (q - 2) * ‖y - x‖ ^ q ≤ ⟪‖y‖ ^ (q - 2) • y - ‖x‖ ^ (q - 2) • x, y - x⟫`.
The constant `(1 / 2) ^ (q - 2)` is optimal for this strong monotonicity inequality. -/
theorem norm_rpow_smul_strong_monotone {q : ℝ} (hq : 2 ≤ q) (x y : E) :
    (1 / 2 : ℝ) ^ (q - 2) * ‖y - x‖ ^ q ≤
      ⟪‖y‖ ^ (q - 2) • y - ‖x‖ ^ (q - 2) • x, y - x⟫ := by
  have hr : 0 ≤ q - 2 := sub_nonneg.mpr hq
  have hcoeff : (1 / 2 : ℝ) ^ (q - 2) = (2 : ℝ) ^ (-(q - 2)) := by
    rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]
  have hineq : 2 ^ (1 - (q - 2)) * ‖y - x‖ ^ ((q - 2) + 2) ≤
      (‖y‖ ^ (q - 2) + ‖x‖ ^ (q - 2)) * ‖y - x‖ ^ 2 +
        (‖y‖ ^ (q - 2) - ‖x‖ ^ (q - 2)) * (‖y‖ ^ 2 - ‖x‖ ^ 2) := by
    rcases le_total ‖x‖ ‖y‖ with hxy | hyx
    · exact real_rpow_pair_ineq (norm_nonneg y) (norm_nonneg x) hxy (norm_nonneg _)
        (by linarith [norm_sub_norm_le y x]) (norm_sub_le y x) hr
    · have hsym : (‖y‖ ^ (q - 2) + ‖x‖ ^ (q - 2)) * ‖y - x‖ ^ 2 +
          (‖y‖ ^ (q - 2) - ‖x‖ ^ (q - 2)) * (‖y‖ ^ 2 - ‖x‖ ^ 2) =
          (‖x‖ ^ (q - 2) + ‖y‖ ^ (q - 2)) * ‖x - y‖ ^ 2 +
            (‖x‖ ^ (q - 2) - ‖y‖ ^ (q - 2)) * (‖x‖ ^ 2 - ‖y‖ ^ 2) := by
        rw [norm_sub_rev y x]; ring
      rw [hsym, norm_sub_rev y x]
      exact real_rpow_pair_ineq (norm_nonneg x) (norm_nonneg y) hyx (norm_nonneg _)
        (by linarith [norm_sub_norm_le x y]) (norm_sub_le x y) hr
  have h2mul : (2 : ℝ) * (1 / 2 : ℝ) ^ (q - 2) = (2 : ℝ) ^ (1 - (q - 2)) := by
    rw [hcoeff, show (2 : ℝ) * (2 : ℝ) ^ (-(q - 2)) =
      (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(q - 2)) by rw [Real.rpow_one],
      ← Real.rpow_add zero_lt_two]
    ring_nf
  have hqeq : (q - 2) + 2 = q := by ring
  rw [hqeq, ← h2mul, mul_assoc, ← two_mul_inner_norm_rpow_smul_sub] at hineq
  linarith

/-- Optimal-constant tightness for `norm_rpow_smul_strong_monotone`: on any nontrivial real inner
product space, any constant `c : ℝ` satisfying
`c * ‖y - x‖ ^ q ≤ ⟪‖y‖ ^ (q - 2) • y - ‖x‖ ^ (q - 2) • x, y - x⟫` for all `x, y : E` satisfies
`c ≤ (1 / 2) ^ (q - 2)`. -/
theorem le_half_rpow_of_norm_rpow_smul_strong_monotone [Nontrivial E] {q c : ℝ}
    (h : ∀ x y : E, c * ‖y - x‖ ^ q ≤ ⟪‖y‖ ^ (q - 2) • y - ‖x‖ ^ (q - 2) • x, y - x⟫) :
    c ≤ (1 / 2 : ℝ) ^ (q - 2) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hv]
  have hpair := h (-u) u
  have hdiff : u - (-u) = (2 : ℝ) • u := by rw [sub_neg_eq_add, two_smul]
  have hnorm_diff : ‖u - (-u)‖ = 2 := by
    rw [hdiff, norm_smul, hu, Real.norm_of_nonneg (by norm_num), mul_one]
  have hgrad_diff : ‖u‖ ^ (q - 2) • u - ‖-u‖ ^ (q - 2) • (-u) = (2 : ℝ) • u := by
    rw [norm_neg, hu, Real.one_rpow, one_smul, one_smul, sub_neg_eq_add, two_smul]
  rw [hnorm_diff, hgrad_diff, hdiff, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu] at hpair
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ q := Real.rpow_pos_of_pos zero_lt_two q
  have hdiv := (le_div_iff₀ hpow_pos).mpr (by linarith : c * (2 : ℝ) ^ q ≤ (2 : ℝ) ^ (2 : ℝ))
  have hrhs : (2 : ℝ) ^ (2 : ℝ) / (2 : ℝ) ^ q = (1 / 2 : ℝ) ^ (q - 2) := by
    rw [← Real.rpow_sub zero_lt_two, show (2 : ℝ) - q = -(q - 2) by ring,
      Real.rpow_neg zero_le_two, ← Real.inv_rpow zero_le_two, one_div]
  exact hdiv.trans_eq hrhs

/-- On any real inner product space `E`, for every `x₀ : E` and `q ≥ 2`, the normalized power
`x ↦ (1 / q) * ‖x - x₀‖ ^ q` is uniformly convex of degree `q` with Nesterov modulus
`(1 / 2) ^ (q - 2)` on any convex set `S : Set E`. -/
theorem isUniformlyConvexDegOn_div_rpow_on (x₀ : E) {S : Set E} (hS : Convex ℝ S)
    {q : ℝ} (hq : 2 ≤ q) :
    IsUniformlyConvexDegOn (fun x : E ↦ (1 / q) * ‖x - x₀‖ ^ q) S q ((1 / 2 : ℝ) ^ (q - 2)) := by
  have hq_pos : 0 < q := by linarith
  have hq1 : 1 < q := by linarith
  have hσ_pos : 0 < (1 / 2 : ℝ) ^ (q - 2) := Real.rpow_pos_of_pos (by norm_num) _
  let g : E → E := fun x ↦ ‖x - x₀‖ ^ (q - 2) • (x - x₀)
  have hgrad : ∀ x : E, HasFDerivAt (fun z : E ↦ (1 / q) * ‖z - x₀‖ ^ q)
      (innerSL ℝ (g x)) x := fun x ↦ by
    have hnorm := (hasFDerivAt_norm_rpow (x - x₀) hq1).comp x ((hasFDerivAt_id x).sub_const x₀)
    have hcm : HasFDerivAt (fun y : E ↦ (1 / q) * ‖id y - x₀‖ ^ q) (innerSL ℝ (g x)) x :=
      (hnorm.const_mul (1 / q)).congr_fderiv <| by
        rw [ContinuousLinearMap.comp_id, smul_smul, map_smul,
          show (1 / q) * (q * ‖x - x₀‖ ^ (q - 2)) = ‖x - x₀‖ ^ (q - 2) by
            field_simp [hq_pos.ne']]
    exact hcm
  refine isUniformlyConvexDegOn_of_tangent_ineq hS hq hσ_pos (g := g) fun x _ y _ ↦ ?_
  have hint : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (1 / q) * ‖(x + s • (y - x)) - x₀‖ ^ q)
      ⟪g (x + t • (y - x)), y - x⟫ t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    simpa [Function.comp_def, innerSL_apply_apply] using
      (hgrad (x + t • (y - x))).comp_hasDerivAt t hline
  have hcd : Continuous (fun z : E ↦ fderiv ℝ (fun w : E ↦ (1 / q) * ‖w - x₀‖ ^ q) z) := by
    have h1 : ContDiff ℝ (1 : ℕ) (fun w : E ↦ (1 / q) * ‖w - x₀‖ ^ q) :=
      contDiff_const.mul ((contDiff_norm_rpow hq1).comp (contDiff_id.sub contDiff_const))
    exact h1.continuous_fderiv (by simp)
  have hftc : (1 / q) * ‖y - x₀‖ ^ q - (1 / q) * ‖x - x₀‖ ^ q =
      ∫ t in (0 : ℝ)..1, ⟪g (x + t • (y - x)), y - x⟫ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t _ ↦ hint t) ?_
    · simpa using h.symm
    · refine Continuous.intervalIntegrable ?_ 0 1
      have heq : (fun t : ℝ ↦ ⟪g (x + t • (y - x)), y - x⟫) =
          fun t : ℝ ↦ fderiv ℝ (fun w : E ↦ (1 / q) * ‖w - x₀‖ ^ q) (x + t • (y - x)) (y - x) :=
        funext fun t ↦ by rw [(hgrad (x + t • (y - x))).fderiv, innerSL_apply_apply]
      rw [heq]
      exact (hcd.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const
  have hsub_int : (1 / q) * ‖y - x₀‖ ^ q - (1 / q) * ‖x - x₀‖ ^ q - ⟪g x, y - x⟫ =
      ∫ t in (0 : ℝ)..1, ⟪g (x + t • (y - x)) - g x, y - x⟫ := by
    rw [hftc, show ⟪g x, y - x⟫ = ∫ _ in (0 : ℝ)..1, ⟪g x, y - x⟫ by simp]
    rw [← intervalIntegral.integral_sub ?_ continuousOn_const.intervalIntegrable]
    · exact intervalIntegral.integral_congr fun t _ ↦ by rw [inner_sub_left]
    · have heq : (fun t : ℝ ↦ ⟪g (x + t • (y - x)), y - x⟫) =
          fun t : ℝ ↦ fderiv ℝ (fun w : E ↦ (1 / q) * ‖w - x₀‖ ^ q) (x + t • (y - x)) (y - x) :=
        funext fun t ↦ by rw [(hgrad (x + t • (y - x))).fderiv, innerSL_apply_apply]
      rw [heq]
      exact ((hcd.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const).intervalIntegrable 0 1
  have hpw : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((1 / 2 : ℝ) ^ (q - 2) * ‖x - y‖ ^ q) * t ^ (q - 1) ≤
        ⟪g (x + t • (y - x)) - g x, y - x⟫ := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [Real.zero_rpow (by linarith : q - 1 ≠ 0)]
    · have hmono := norm_rpow_smul_strong_monotone hq (x - x₀) ((x + t • (y - x)) - x₀)
      rw [show (x + t • (y - x)) - x₀ - (x - x₀) = t • (y - x) by abel,
        norm_smul, Real.norm_of_nonneg ht_pos.le,
        Real.mul_rpow ht_pos.le (norm_nonneg _), real_inner_smul_right] at hmono
      change (1 / 2 : ℝ) ^ (q - 2) * (t ^ q * ‖y - x‖ ^ q) ≤
          t * ⟪g (x + t • (y - x)) - g x, y - x⟫ at hmono
      have hdiv := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr ht_pos.le)
      rw [← mul_assoc t⁻¹ t _, inv_mul_cancel₀ ht_pos.ne', one_mul] at hdiv
      have hpow : t⁻¹ * ((1 / 2 : ℝ) ^ (q - 2) * (t ^ q * ‖y - x‖ ^ q)) =
          ((1 / 2 : ℝ) ^ (q - 2) * ‖x - y‖ ^ q) * t ^ (q - 1) := by
        rw [norm_sub_rev x y, Real.rpow_sub_one ht_pos.ne' q]
        field_simp [ht_pos.ne']
      exact hpow ▸ hdiv
  have hint_mono := intervalIntegral.integral_mono_on
    (f := fun t : ℝ ↦ ((1 / 2 : ℝ) ^ (q - 2) * ‖x - y‖ ^ q) * t ^ (q - 1))
    (a := 0) (b := 1) (μ := MeasureTheory.volume) zero_le_one
    (Continuous.intervalIntegrable (continuous_const.mul (continuous_id.rpow_const (fun _ ↦
      Or.inr (by linarith : 0 ≤ q - 1)))) 0 1)
    ?hcont_rhs fun t ht ↦ hpw t ht
  case hcont_rhs =>
    have heq : (fun t : ℝ ↦ ⟪g (x + t • (y - x)) - g x, y - x⟫) =
        fun t : ℝ ↦ fderiv ℝ (fun w : E ↦ (1 / q) * ‖w - x₀‖ ^ q) (x + t • (y - x)) (y - x) -
          ⟪g x, y - x⟫ :=
      funext fun t ↦ by
        rw [inner_sub_left, (hgrad (x + t • (y - x))).fderiv, innerSL_apply_apply]
    rw [heq]
    exact (((hcd.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
      continuous_const).sub continuous_const).intervalIntegrable 0 1
  have hlhs_eval : ∫ t in (0 : ℝ)..1, ((1 / 2 : ℝ) ^ (q - 2) * ‖x - y‖ ^ q) * t ^ (q - 1) =
      ((1 / 2 : ℝ) ^ (q - 2) / q) * ‖x - y‖ ^ q := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < q - 1))]
    simp only [Real.one_rpow, Real.zero_rpow (by linarith : q - 1 + 1 ≠ 0), sub_zero]
    rw [show q - 1 + 1 = q by ring]; ring
  rw [hlhs_eval, ← hsub_int] at hint_mono
  linarith

/-- On any real inner product space `E`, for every `x₀ : E` and `q ≥ 2`, the normalized power
`x ↦ (1 / q) * ‖x - x₀‖ ^ q` is uniformly convex of degree `q` with Nesterov modulus
`(1 / 2) ^ (q - 2)` on `Set.univ`. -/
theorem isUniformlyConvexDegOn_div_rpow (x₀ : E) {q : ℝ} (hq : 2 ≤ q) :
    IsUniformlyConvexDegOn (fun x : E ↦ (1 / q) * ‖x - x₀‖ ^ q) Set.univ q
      ((1 / 2 : ℝ) ^ (q - 2)) :=
  isUniformlyConvexDegOn_div_rpow_on x₀ convex_univ hq

/-- Upper bound on the degree-`q` uniform convexity modulus of `x ↦ (1 / q) * ‖x‖ ^ q`: on any
nontrivial real inner product space, any modulus `σ_q` for `x ↦ (1 / q) * ‖x‖ ^ q` on `Set.univ`
satisfies `σ_q ≤ q / 2 ^ (q - 1)`. -/
theorem sigma_le_div_two_rpow_of_isUniformlyConvexDegOn_div_rpow [Nontrivial E]
    {q σ_q : ℝ}
    (hf : IsUniformlyConvexDegOn (fun x : E ↦ (1 / q) * ‖x‖ ^ q) Set.univ q σ_q) :
    σ_q ≤ q / (2 : ℝ) ^ (q - 1) := by
  have hq : 2 ≤ q := hf.two_le
  have hq_pos : 0 < q := by linarith
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, norm_ne_zero_iff.mpr hv]
  have hconv := (isUniformlyConvexDegOn_div_rpow (E := E) 0 hq).convexOn
  have hgrad_u : HasFDerivAt (fun z : E ↦ (1 / q) * ‖z‖ ^ q) (innerSL ℝ u) u := by
    have hnorm := hasFDerivAt_norm_rpow u (by linarith : 1 < q)
    simpa [hu, Real.one_rpow, one_smul, smul_smul, hq_pos.ne'] using
      (hnorm.const_mul (1 / q)).congr_fderiv (by
        rw [map_smul, smul_smul, hu, Real.one_rpow, mul_one, one_div_mul_cancel hq_pos.ne',
          one_smul])
  have htan : ∀ z ∈ (Set.univ : Set E),
      (1 / q) * ‖u‖ ^ q + ⟪u, z - u⟫ ≤ (1 / q) * ‖z‖ ^ q := fun z _ ↦ by
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * ((1 / q) * ‖u + t • (z - u)‖ ^ q -
        (1 / q) * ‖u‖ ^ q)) (𝓝[>] (0 : ℝ)) (𝓝 ⟪u, z - u⟫) := by
      have hline : HasDerivAt (fun t : ℝ ↦ u + t • (z - u)) (z - u) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (z - u)).const_add u
      have hcomp := (by simpa using hgrad_u :
          HasFDerivAt (fun w : E ↦ (1 / q) * ‖w‖ ^ q) (innerSL ℝ u) (u + (0 : ℝ) • (z - u)))
        |>.comp_hasDerivAt 0 hline
      simpa [Function.comp_def, innerSL_apply_apply, smul_eq_mul, zero_smul, add_zero,
        sub_zero] using hcomp.tendsto_slope_zero_right
    have hle : ⟪u, z - u⟫ ≤ (1 / q) * ‖z‖ ^ q - (1 / q) * ‖u‖ ^ q := by
      refine le_of_tendsto hslope ?_
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      have hcomb : u + t • (z - u) = (1 - t) • u + t • z := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hc := hconv.2 (Set.mem_univ u) (Set.mem_univ z) (sub_nonneg.mpr ht.2) ht.1.le (by ring)
      simp only [sub_zero, smul_eq_mul] at hc
      rw [← hcomb] at hc
      have hmul : (1 / q) * ‖u + t • (z - u)‖ ^ q - (1 / q) * ‖u‖ ^ q ≤
          t * ((1 / q) * ‖z‖ ^ q - (1 / q) * ‖u‖ ^ q) := by linarith
      have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr ht.1.le)
      rwa [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul] at hdiv
    linarith
  have hineq := hf.tangent_le (Set.mem_univ u) (Set.mem_univ (-u)) htan
  rw [hu, norm_neg, hu, inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq, hu,
    show u - (-u) = (2 : ℝ) • u by rw [sub_neg_eq_add, two_smul],
    norm_smul, hu, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_one] at hineq
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := Real.rpow_pos_of_pos zero_lt_two q
  have hmul : σ_q * (2 : ℝ) ^ q ≤ q * 2 := by
    have h1 : (σ_q / q) * (2 : ℝ) ^ q ≤ 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hq_pos.le
    calc
      σ_q * (2 : ℝ) ^ q = q * ((σ_q / q) * (2 : ℝ) ^ q) := by field_simp [hq_pos.ne']
      _ ≤ q * 2 := h2
  have hdiv : σ_q ≤ (q * 2) / (2 : ℝ) ^ q := (le_div_iff₀ h2q_pos).mpr hmul
  have hrhs : (q * 2) / (2 : ℝ) ^ q = q / (2 : ℝ) ^ (q - 1) := by
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one]
    field_simp
  exact hdiv.trans_eq hrhs

end UniformConvexity

/-! ### Non-vacuity and non-concavity sanity checks -/

example : PaperLib.Optimization.IsUniformlyConvexDegOn
    (fun x : ℝ ↦ (1 / 3 : ℝ) * ‖x‖ ^ (3 : ℝ)) Set.univ 3 (1 / 2) := by
  simpa [show (3 : ℝ) - 2 = 1 by norm_num] using
    PaperLib.Optimization.isUniformlyConvexDegOn_div_rpow (E := ℝ) 0 (q := 3) (by norm_num)

example : ¬ PaperLib.Optimization.IsUniformlyConvexDegOn (fun x : ℝ ↦ -(x ^ 2)) Set.univ 2 1 := by
  intro h
  have hconv := h.convexOn.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num at hconv

end PaperLib.Optimization
