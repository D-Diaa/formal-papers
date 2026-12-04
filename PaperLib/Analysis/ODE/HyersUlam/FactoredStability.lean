/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.HyersUlam.ConstantCoeff

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Second-Order Constant-Coefficient Hyers–Ulam Stability Benchmarks

Explicit second-order constant-coefficient Hyers–Ulam stability and resonance-instability
benchmarks on `(0, ∞)` for `PaperLib.ODE.factoredConstOp`:

1. **Strictly damped equation `(D + 1)(D + 2) y = 0`**: exact sharp Hyers–Ulam stability constant
   `K = 1 / 2` on `Set.Ioi 0`, together with optimality showing that no `K < 1 / 2` is a
   Hyers–Ulam constant on `Set.Ioi 0`.
2. **Resonant damped-oscillatory equation `(D + 1)(D + i) y = 0`**: explicit smooth secular
   trial function `X(u) = (ε / √2) u e^{-i u}` with constant residual norm `ε`, complete kernel
   classification on `Set.Ioi 0`, divergence `‖Y(t) - X(t)‖ → ∞` as `t → ∞`, and failure of
   Hyers–Ulam stability on `Set.Ioi 0`.

## Main results

* `PaperLib.ODE.factoredConstOp_pair_one_two_exp_eq_zero`,
  `PaperLib.ODE.factoredConstOp_pair_one_two_const_one`,
  `PaperLib.ODE.hasFactoredConstHyersUlamConstantOn_pair_one_two_Ioi_zero`,
  `PaperLib.ODE.isFactoredConstHyersUlamStableOn_pair_one_two_Ioi_zero`,
  `PaperLib.ODE.not_hasFactoredConstHyersUlamConstantOn_pair_one_two_Ioi_zero_of_lt_half`:
  sharp quantitative Hyers–Ulam stability with constant `1 / 2` for `(D + 1)(D + 2) y = 0` on
  `(0, ∞)`.
* `PaperLib.ODE.factoredConstOp_pair_one_I_explicit`,
  `PaperLib.ODE.norm_factoredConstOp_pair_one_I_secular`,
  `PaperLib.ODE.exists_coeff_eq_add_mul_exp_of_factoredConstOp_pair_one_I_eq_zero_Ioi`,
  `PaperLib.ODE.tendsto_norm_sub_pair_one_I_atTop`,
  `PaperLib.ODE.exists_contDiff_unbounded_sub_pair_one_I`,
  `PaperLib.ODE.not_isFactoredConstHyersUlamStableOn_pair_one_I_Ioi_zero`:
  explicit secular resonance and failure of Hyers–Ulam stability for `(D + 1)(D + i) y = 0` on
  `(0, ∞)`.

## References

* C. Alsina and R. Ger, *On some inequalities and stability results related to the exponential
  function*, J. Inequal. Appl. **1998** (1998), no. 4, 246904, `doi:10.1155/s102558349800023x`.
* D. H. Hyers, G. Isac, and T. M. Rassias, *Stability of Functional Equations in Several
  Variables*, Birkhäuser, Boston, 1998, `doi:10.1007/978-1-4612-1790-9`.
* S.-M. Jung, *Hyers–Ulam–Rassias Stability of Functional Equations in Nonlinear Analysis*,
  Springer, 2011, `doi:10.1007/978-1-4419-9637-4`.
* T. Miura, S. Miyajima, and S.-E. Takahasi, *Hyers–Ulam stability of linear differential operator
  with constant coefficients*, Math. Nachr. **258** (2003), 90–96, `doi:10.1002/mana.200310088`.
* S.-E. Takahasi, T. Miura, and S. Miyajima, *On the Hyers–Ulam stability of the Banach
  space-valued differential equation $y' = \lambda y$*, Bull. Korean Math. Soc. **39** (2002),
  no. 2, 309–315, `doi:10.4134/bkms.2002.39.2.309`.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.ODE

private lemma hasDerivAt_cexp_const_mul (w : ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (w * u)) (Complex.exp (w * s) * w) s := by
  have hlin : HasDerivAt (fun u : ℝ ↦ w * (u : ℂ)) w s := by
    simpa using ((hasDerivAt_id s).ofReal_comp).const_mul w
  exact hlin.cexp

private lemma norm_cexp_neg_I_mul (s : ℝ) : ‖Complex.exp (-Complex.I * s)‖ = 1 := by
  rw [Complex.norm_exp, show (-Complex.I * (s : ℂ)).re = 0 by simp, Real.exp_zero]

private lemma factoredConstOp_pair (a b : ℂ) (g : ℝ → ℂ) :
    factoredConstOp ![a, b] g = constFirstOrderOp a (constFirstOrderOp b g) := by
  rw [factoredConstOp_succ, factoredConstOp_one]
  rfl

private lemma constFirstOrderOp_exp_neg_mul (a b : ℂ) (s : ℝ) :
    constFirstOrderOp a (fun u : ℝ ↦ Complex.exp (-b * u)) s =
      (a - b) * Complex.exp (-b * s) := by
  have hd : HasDerivAt (fun u : ℝ ↦ Complex.exp (-b * u)) (Complex.exp (-b * s) * (-b)) s :=
    hasDerivAt_cexp_const_mul (-b) s
  simp only [constFirstOrderOp_apply, smul_eq_mul, hd.deriv]
  ring

private lemma exists_coeff_eq_mul_exp_of_constFirstOrderOp_eq_zero_Ioi (w : ℂ) {g : ℝ → ℂ}
    (hg : DifferentiableOn ℝ g (Set.Ioi 0))
    (hker : ∀ s ∈ Set.Ioi (0 : ℝ), constFirstOrderOp w g s = 0) :
    ∃ c : ℂ, ∀ t ∈ Set.Ioi (0 : ℝ), g t = c * Complex.exp (-w * t) := by
  let F : ℝ → ℂ := fun t ↦ Complex.exp (w * t) * g t
  have hF_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F 0 t := by
    intro t ht
    have hg_at : DifferentiableAt ℝ g t := hg.differentiableAt (isOpen_Ioi.mem_nhds ht)
    have hmul := (hasDerivAt_cexp_const_mul w t).fun_mul hg_at.hasDerivAt
    have h0 : Complex.exp (w * t) * w * g t + Complex.exp (w * t) * deriv g t = 0 := by
      have hkt := hker t ht
      simp only [constFirstOrderOp_apply, smul_eq_mul] at hkt
      calc
        Complex.exp (w * t) * w * g t + Complex.exp (w * t) * deriv g t
          = Complex.exp (w * t) * (deriv g t + w * g t) := by ring
        _ = 0 := by rw [hkt, mul_zero]
    rwa [h0] at hmul
  have hF_diff : ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ F t :=
    fun t ht ↦ (hF_deriv t ht).differentiableAt
  have hF_dzero : ∀ t ∈ Set.Ioi (0 : ℝ), ‖deriv F t‖ ≤ 0 :=
    fun t ht ↦ by simp [(hF_deriv t ht).deriv]
  refine ⟨F 1, fun t ht ↦ ?_⟩
  have hsub : ‖F t - F 1‖ ≤ |(0 : ℝ) - 0| :=
    norm_sub_le_abs_of_norm_deriv_le (convex_Ioi 0) hF_diff
      (fun s _ ↦ hasDerivAt_const s (0 : ℝ)) hF_dzero 1 zero_lt_one t ht
  have hFt : F t = F 1 := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hsub))
  calc
    g t = (Complex.exp (w * t) * g t) * Complex.exp (-w * t) := by
      rw [mul_comm (Complex.exp (w * t)), mul_assoc, ← Complex.exp_add]
      simp
    _ = F 1 * Complex.exp (-w * t) := by rw [← hFt]

private lemma exists_coeff_eq_add_mul_exp_of_factoredConstOp_pair_one_eq_zero_Ioi {b : ℂ}
    (hb : b ≠ 1) {Y : ℝ → ℂ} (hY : IsTimesDifferentiableOn 2 Y (Set.Ioi 0))
    (hker : ∀ s ∈ Set.Ioi (0 : ℝ), factoredConstOp ![1, b] Y s = 0) :
    ∃ c₁ c₂ : ℂ, ∀ t ∈ Set.Ioi (0 : ℝ),
      Y t = c₁ * Complex.exp (-t) + c₂ * Complex.exp (-b * t) := by
  have hY1 : DifferentiableOn ℝ Y (Set.Ioi 0) := (isTimesDifferentiableOn_succ_iff.mp hY).1
  have hdY1 : DifferentiableOn ℝ (deriv Y) (Set.Ioi 0) :=
    (isTimesDifferentiableOn_succ_iff.mp (isTimesDifferentiableOn_succ_iff.mp hY).2).1
  let Z : ℝ → ℂ := constFirstOrderOp b Y
  have hZ_diff : DifferentiableOn ℝ Z (Set.Ioi 0) := by
    rw [show Z = fun s ↦ deriv Y s + b • Y s from constFirstOrderOp_def b Y]
    exact fun t ht ↦ (hdY1 t ht).add ((hY1 t ht).const_smul b)
  have hZ_ker : ∀ s ∈ Set.Ioi (0 : ℝ), constFirstOrderOp 1 Z s = 0 := by
    intro s hs
    have hk := hker s hs
    rwa [factoredConstOp_pair] at hk
  obtain ⟨a₁, ha₁⟩ := exists_coeff_eq_mul_exp_of_constFirstOrderOp_eq_zero_Ioi 1 hZ_diff hZ_ker
  let c₁ : ℂ := a₁ / (b - 1)
  let Y₀ : ℝ → ℂ := fun t ↦ c₁ * Complex.exp (-t)
  have hY₀_diff : DifferentiableOn ℝ Y₀ (Set.Ioi 0) := fun t _ ↦ by
    have hd := (hasDerivAt_cexp_const_mul (-1) t).const_mul c₁
    simpa [Y₀] using hd.differentiableAt.differentiableWithinAt
  have hdiff_ker : ∀ s ∈ Set.Ioi (0 : ℝ), constFirstOrderOp b (fun t ↦ Y t - Y₀ t) s = 0 := by
    intro s hs
    have hY_at : DifferentiableAt ℝ Y s := hY1.differentiableAt (isOpen_Ioi.mem_nhds hs)
    have hY₀_at : DifferentiableAt ℝ Y₀ s := hY₀_diff.differentiableAt (isOpen_Ioi.mem_nhds hs)
    rw [show (fun t ↦ Y t - Y₀ t) = Y - Y₀ from rfl, constFirstOrderOp_sub b hY_at hY₀_at]
    have hZs : constFirstOrderOp b Y s = a₁ * Complex.exp (-s) := by
      simpa [Z] using ha₁ s hs
    have hY₀s : constFirstOrderOp b Y₀ s = a₁ * Complex.exp (-s) := by
      dsimp [Y₀]
      rw [constFirstOrderOp_const_mul, show (fun u : ℝ ↦ Complex.exp (-u)) =
        fun u : ℝ ↦ Complex.exp (-1 * u) by ext u; simp, constFirstOrderOp_exp_neg_mul]
      have hbm1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb
      calc
        c₁ * ((b - 1) * Complex.exp (-1 * s)) = (c₁ * (b - 1)) * Complex.exp (-s) := by
          simp; ring
        _ = a₁ * Complex.exp (-s) := by
          dsimp [c₁]
          rw [div_mul_cancel₀ _ hbm1]
    rw [hZs, hY₀s, sub_self]
  obtain ⟨c₂, hc₂⟩ :=
    exists_coeff_eq_mul_exp_of_constFirstOrderOp_eq_zero_Ioi b (hY1.sub hY₀_diff) hdiff_ker
  refine ⟨c₁, c₂, fun t ht ↦ ?_⟩
  have hsub : Y t - c₁ * Complex.exp (-t) = c₂ * Complex.exp (-b * t) := hc₂ t ht
  linear_combination hsub

/-! ### 1. Strictly Damped Second-Order Benchmark: `(D + 1)(D + 2) y = 0` -/

section StrictlyDampedBenchmark

/-- Every linear combination `c₁ * exp (-u) + c₂ * exp (-2 * u)` is an exact solution of
`(D + 1)(D + 2) y = 0`. -/
theorem factoredConstOp_pair_one_two_exp_eq_zero (c₁ c₂ : ℂ) (s : ℝ) :
    factoredConstOp ![1, 2]
      (fun u : ℝ ↦ c₁ * Complex.exp (-u) + c₂ * Complex.exp (-2 * u)) s = 0 := by
  let g : ℝ → ℂ := fun u ↦ c₁ * Complex.exp (-u) + c₂ * Complex.exp (-2 * u)
  have hg1 : ∀ u : ℝ, constFirstOrderOp 2 g u = c₁ * Complex.exp (-u) := by
    intro u
    have hd1 : HasDerivAt (fun t : ℝ ↦ c₁ * Complex.exp (-t))
        (c₁ * (Complex.exp (-u) * (-1))) u := by
      simpa using (hasDerivAt_cexp_const_mul (-1) u).const_mul c₁
    have hd2 : HasDerivAt (fun t : ℝ ↦ c₂ * Complex.exp (-2 * t))
        (c₂ * (Complex.exp (-2 * u) * (-2))) u :=
      (hasDerivAt_cexp_const_mul (-2) u).const_mul c₂
    have hdg := hd1.fun_add hd2
    simp only [constFirstOrderOp_apply, smul_eq_mul, g, hdg.deriv]
    ring
  rw [factoredConstOp_pair, show constFirstOrderOp 2 g = fun u : ℝ ↦ c₁ * Complex.exp (-u) from
    funext hg1, constFirstOrderOp_const_mul,
    show (fun u : ℝ ↦ Complex.exp (-u)) = fun u : ℝ ↦ Complex.exp (-1 * u) by ext u; simp,
    constFirstOrderOp_exp_neg_mul, sub_self, zero_mul, mul_zero]

/-- On the constant function `1`, `(D + 1)(D + 2)(1)(0) = 2`. -/
theorem factoredConstOp_pair_one_two_const_one :
    factoredConstOp ![1, 2] (fun _ : ℝ ↦ (1 : ℂ)) 0 = 2 := by
  have h1 : constFirstOrderOp 2 (fun _ : ℝ ↦ (1 : ℂ)) = fun _ : ℝ ↦ (2 : ℂ) := by
    ext u
    simp [constFirstOrderOp_apply]
  rw [factoredConstOp_pair, h1]
  simp [constFirstOrderOp_apply]

/-- **Positive second-order benchmark**: the strictly damped equation `(D + 1)(D + 2) y = 0` on
`(0, ∞)` has Hyers–Ulam stability constant `K = 1 / 2`. -/
theorem hasFactoredConstHyersUlamConstantOn_pair_one_two_Ioi_zero :
    HasFactoredConstHyersUlamConstantOn ℂ ![1, 2] (Set.Ioi 0) (1 / 2) := by
  rw [hasFactoredConstHyersUlamConstantOn_iff]
  refine ⟨by norm_num, fun ε hε x hx hx_op ↦ ?_⟩
  have hx1_diff : DifferentiableOn ℝ x (Set.Ioi 0) := (isTimesDifferentiableOn_succ_iff.mp hx).1
  have hdx_diff : DifferentiableOn ℝ (deriv x) (Set.Ioi 0) :=
    (isTimesDifferentiableOn_succ_iff.mp (isTimesDifferentiableOn_succ_iff.mp hx).2).1
  let x₁ : ℝ → ℂ := constFirstOrderOp 2 x
  have hx₁_diff : DifferentiableOn ℝ x₁ (Set.Ioi 0) := by
    rw [show x₁ = fun s ↦ deriv x s + (2 : ℂ) • x s from constFirstOrderOp_def 2 x]
    exact fun t ht ↦ (hdx_diff t ht).fun_add ((hx1_diff t ht).fun_const_smul (2 : ℂ))
  have hx₁_op : ∀ t ∈ Set.Ioi (0 : ℝ), ‖constFirstOrderOp 1 x₁ t‖ ≤ ε := fun t ht ↦ by
    have hk := hx_op t ht
    rwa [factoredConstOp_pair] at hk
  let w₁ : ℝ → ℂ := fun t ↦ Complex.exp t * x₁ t
  let G₁ : ℝ → ℝ := fun t ↦ ε * Real.exp t
  have hw₁_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt w₁ (Complex.exp t * constFirstOrderOp 1 x₁ t) t := by
    intro t ht
    have hx₁_at : DifferentiableAt ℝ x₁ t := hx₁_diff.differentiableAt (isOpen_Ioi.mem_nhds ht)
    have hexp_at : HasDerivAt (fun s : ℝ ↦ Complex.exp s) (Complex.exp t) t := by
      simpa using hasDerivAt_cexp_const_mul 1 t
    convert hexp_at.fun_mul hx₁_at.hasDerivAt using 1
    simp only [constFirstOrderOp_apply, smul_eq_mul]
    ring
  have hw₁_diff : ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ w₁ t :=
    fun t ht ↦ (hw₁_deriv t ht).differentiableAt
  have hG₁_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt G₁ (ε * Real.exp t) t :=
    fun t _ ↦ (Real.hasDerivAt_exp t).const_mul ε
  have hw₁_bound : ∀ t ∈ Set.Ioi (0 : ℝ), ‖deriv w₁ t‖ ≤ ε * Real.exp t := by
    intro t ht
    rw [(hw₁_deriv t ht).deriv, norm_mul, Complex.norm_exp_ofReal]
    calc
      Real.exp t * ‖constFirstOrderOp 1 x₁ t‖ ≤ Real.exp t * ε :=
        mul_le_mul_of_nonneg_left (hx₁_op t ht) (Real.exp_pos t).le
      _ = ε * Real.exp t := mul_comm _ _
  have hG₁_lim : Filter.Tendsto G₁ (𝓝[>] 0) (𝓝 ε) := by
    have h0 : ε * Real.exp 0 = ε := by simp
    rw [← h0]
    exact ((Real.continuous_exp.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).const_mul ε
  obtain ⟨c₁, _, hc₁_est⟩ := exists_tendsto_norm_sub_le_of_norm_deriv_le (convex_Ioi 0)
    hw₁_diff hG₁_deriv hw₁_bound (Filter.le_principal_iff.mpr self_mem_nhdsWithin) hG₁_lim
  let y₁ : ℝ → ℂ := fun t ↦ c₁ * Complex.exp (-t)
  have hy₁_est : ∀ t ∈ Set.Ioi (0 : ℝ), ‖y₁ t - x₁ t‖ ≤ ε := by
    intro t ht
    have hw₁_inv : w₁ t * Complex.exp (-t) = x₁ t := by
      calc
        w₁ t * Complex.exp (-t) = x₁ t * (Complex.exp t * Complex.exp (-t)) := by
          dsimp [w₁]; ring
        _ = x₁ t * Complex.exp ((t : ℂ) + -(t : ℂ)) := by rw [← Complex.exp_add]
        _ = x₁ t := by simp
    have hyx : y₁ t - x₁ t = (c₁ - w₁ t) * Complex.exp (-t) := by
      rw [← hw₁_inv]; dsimp [y₁]; ring
    have hexp_gt : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
    have habs : |ε - G₁ t| = ε * (Real.exp t - 1) := by
      have hneg : ε - ε * Real.exp t ≤ 0 := by nlinarith
      dsimp [G₁]; rw [abs_of_nonpos hneg]; ring
    rw [hyx, norm_mul, show (-t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; rfl, Complex.norm_exp_ofReal]
    calc
      ‖c₁ - w₁ t‖ * Real.exp (-t)
        ≤ |ε - G₁ t| * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (hc₁_est t ht) (Real.exp_pos (-t)).le
      _ = ε * (Real.exp t * Real.exp (-t) - Real.exp (-t)) := by rw [habs]; ring
      _ = ε * (1 - Real.exp (-t)) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ ε := by nlinarith [Real.exp_pos (-t)]
  let x₂ : ℝ → ℂ := fun t ↦ x t - y₁ t
  have hy₁_diff : DifferentiableOn ℝ y₁ (Set.Ioi 0) := fun t _ ↦ by
    have hd := (hasDerivAt_cexp_const_mul (-1) t).const_mul c₁
    simpa [y₁] using hd.differentiableAt.differentiableWithinAt
  have hx₂_diff : DifferentiableOn ℝ x₂ (Set.Ioi 0) := hx1_diff.sub hy₁_diff
  have hx₂_op : ∀ t ∈ Set.Ioi (0 : ℝ), ‖constFirstOrderOp 2 x₂ t‖ ≤ ε := by
    intro t ht
    have hx_at : DifferentiableAt ℝ x t := hx1_diff.differentiableAt (isOpen_Ioi.mem_nhds ht)
    have hy₁_at : DifferentiableAt ℝ y₁ t := hy₁_diff.differentiableAt (isOpen_Ioi.mem_nhds ht)
    have hconst2 : constFirstOrderOp 2 y₁ t = y₁ t := by
      dsimp [y₁]
      rw [constFirstOrderOp_const_mul, show (fun u : ℝ ↦ Complex.exp (-u)) =
        fun u : ℝ ↦ Complex.exp (-1 * u) by ext u; simp, constFirstOrderOp_exp_neg_mul]
      ring_nf
    have hsub_op : constFirstOrderOp 2 x₂ t = x₁ t - y₁ t := by
      dsimp [x₂]
      rw [show (fun t ↦ x t - y₁ t) = x - y₁ from rfl, constFirstOrderOp_sub 2 hx_at hy₁_at,
        hconst2]
    rw [hsub_op, norm_sub_rev]
    exact hy₁_est t ht
  let w₂ : ℝ → ℂ := fun t ↦ Complex.exp (2 * t) * x₂ t
  let G₂ : ℝ → ℝ := fun t ↦ (ε / 2) * Real.exp (2 * t)
  have hw₂_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt w₂ (Complex.exp (2 * t) * constFirstOrderOp 2 x₂ t) t := by
    intro t ht
    have hx₂_at : DifferentiableAt ℝ x₂ t := hx₂_diff.differentiableAt (isOpen_Ioi.mem_nhds ht)
    have hexp_at := hasDerivAt_cexp_const_mul 2 t
    convert hexp_at.fun_mul hx₂_at.hasDerivAt using 1
    simp only [constFirstOrderOp_apply, smul_eq_mul]
    ring
  have hw₂_diff : ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ w₂ t :=
    fun t ht ↦ (hw₂_deriv t ht).differentiableAt
  have hG₂_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt G₂ (ε * Real.exp (2 * t)) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    convert (hlin.exp).const_mul (ε / 2) using 1
    ring
  have hw₂_bound : ∀ t ∈ Set.Ioi (0 : ℝ), ‖deriv w₂ t‖ ≤ ε * Real.exp (2 * t) := by
    intro t ht
    rw [(hw₂_deriv t ht).deriv, norm_mul,
      show (2 * (t : ℂ)) = ((2 * t : ℝ) : ℂ) by push_cast; rfl, Complex.norm_exp_ofReal]
    calc
      Real.exp (2 * t) * ‖constFirstOrderOp 2 x₂ t‖ ≤ Real.exp (2 * t) * ε :=
        mul_le_mul_of_nonneg_left (hx₂_op t ht) (Real.exp_pos (2 * t)).le
      _ = ε * Real.exp (2 * t) := mul_comm _ _
  have hG₂_lim : Filter.Tendsto G₂ (𝓝[>] 0) (𝓝 (ε / 2)) := by
    have h0 : (ε / 2) * Real.exp (2 * 0) = ε / 2 := by simp
    rw [← h0]
    have hcont : Continuous fun s : ℝ ↦ (ε / 2) * Real.exp (2 * s) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    exact (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  obtain ⟨c₂, _, hc₂_est⟩ := exists_tendsto_norm_sub_le_of_norm_deriv_le (convex_Ioi 0)
    hw₂_diff hG₂_deriv hw₂_bound (Filter.le_principal_iff.mpr self_mem_nhdsWithin) hG₂_lim
  let y : ℝ → ℂ := fun u ↦ c₁ * Complex.exp (-u) + c₂ * Complex.exp (-2 * u)
  have hy_smooth : ContDiff ℝ ⊤ y := by
    have he1 : ContDiff ℝ ⊤ (fun u : ℝ ↦ Complex.exp (-u)) :=
      (Complex.ofRealCLM.contDiff.neg).cexp
    have he2 : ContDiff ℝ ⊤ (fun u : ℝ ↦ Complex.exp (-2 * u)) :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
    exact (contDiff_const.mul he1).add (contDiff_const.mul he2)
  refine ⟨y, IsTimesDifferentiableOn.of_contDiffOn_top isOpen_Ioi hy_smooth.contDiffOn,
    fun s _ ↦ factoredConstOp_pair_one_two_exp_eq_zero c₁ c₂ s, fun t ht ↦ ?_⟩
  have hw₂_inv : w₂ t * Complex.exp (-2 * t) = x₂ t := by
    calc
      w₂ t * Complex.exp (-2 * t) = x₂ t * (Complex.exp (2 * t) * Complex.exp (-2 * t)) := by
        dsimp [w₂]; ring
      _ = x₂ t * Complex.exp (2 * (t : ℂ) + -2 * (t : ℂ)) := by rw [← Complex.exp_add]
      _ = x₂ t := by
        have harg : 2 * (t : ℂ) + -2 * (t : ℂ) = 0 := by ring
        rw [harg, Complex.exp_zero, mul_one]
  have hyx : y t - x t = (c₂ - w₂ t) * Complex.exp (-2 * t) := by
    calc
      y t - x t = c₂ * Complex.exp (-2 * t) - x₂ t := by dsimp [y, x₂, y₁]; ring
      _ = (c₂ - w₂ t) * Complex.exp (-2 * t) := by rw [← hw₂_inv]; ring
  have hexp_gt : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith [mem_Ioi.mp ht])
  have habs : |ε / 2 - G₂ t| = (ε / 2) * (Real.exp (2 * t) - 1) := by
    have hneg : ε / 2 - (ε / 2) * Real.exp (2 * t) ≤ 0 := by nlinarith
    dsimp [G₂]; rw [abs_of_nonpos hneg]; ring
  rw [hyx, norm_mul, show (-2 * (t : ℂ)) = ((-2 * t : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_exp_ofReal]
  calc
    ‖c₂ - w₂ t‖ * Real.exp (-2 * t)
      ≤ |ε / 2 - G₂ t| * Real.exp (-2 * t) :=
        mul_le_mul_of_nonneg_right (hc₂_est t ht) (Real.exp_pos (-2 * t)).le
    _ = (ε / 2) * (Real.exp (2 * t) * Real.exp (-2 * t) - Real.exp (-2 * t)) := by
        rw [habs]; ring
    _ = (ε / 2) * (1 - Real.exp (-2 * t)) := by
        rw [← Real.exp_add, show (2 * t) + (-2 * t) = 0 by ring, Real.exp_zero]
    _ ≤ (1 / 2) * ε := by nlinarith [Real.exp_pos (-2 * t)]

/-- Existential Hyers–Ulam stability of `(D + 1)(D + 2) y = 0` on `(0, ∞)`. -/
theorem isFactoredConstHyersUlamStableOn_pair_one_two_Ioi_zero :
    IsFactoredConstHyersUlamStableOn ℂ ![1, 2] (Set.Ioi 0) :=
  hasFactoredConstHyersUlamConstantOn_pair_one_two_Ioi_zero.isFactoredConstHyersUlamStableOn

/-- **Sharpness of `K = 1 / 2`**: no constant `K < 1 / 2` is a Hyers–Ulam stability constant for
`(D + 1)(D + 2) y = 0` on `(0, ∞)`. -/
theorem not_hasFactoredConstHyersUlamConstantOn_pair_one_two_Ioi_zero_of_lt_half {K : ℝ}
    (hK : K < 1 / 2) : ¬ HasFactoredConstHyersUlamConstantOn ℂ ![1, 2] (Set.Ioi 0) K := by
  intro hHU
  let x : ℝ → ℂ := fun _ ↦ (1 / 2 : ℂ)
  have hx_diff : IsTimesDifferentiableOn 2 x (Set.Ioi 0) :=
    isTimesDifferentiableOn_const 2 (1 / 2) _
  have hx_op : ∀ s ∈ Set.Ioi (0 : ℝ), ‖factoredConstOp ![1, 2] x s‖ ≤ 1 := by
    intro s _
    have h1 : constFirstOrderOp 2 x = fun _ : ℝ ↦ (1 : ℂ) := by
      ext u
      simp [constFirstOrderOp_apply, x]
    have hconst : factoredConstOp ![1, 2] x s = 1 := by
      rw [factoredConstOp_pair, h1]
      simp [constFirstOrderOp_apply]
    rw [hconst, norm_one]
  obtain ⟨y, hy_diff, hy_sol, hy_est⟩ := (hasFactoredConstHyersUlamConstantOn_iff.mp hHU).2
    1 zero_lt_one x hx_diff hx_op
  obtain ⟨c₁, c₂, hy_eq⟩ :=
    exists_coeff_eq_add_mul_exp_of_factoredConstOp_pair_one_eq_zero_Ioi
      (by norm_num : (2 : ℂ) ≠ 1) hy_diff hy_sol
  have hlim_exp1 : Filter.Tendsto (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) Filter.atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hnorm : (fun t : ℝ ↦ ‖Complex.exp (-(t : ℂ))‖) = fun t : ℝ ↦ Real.exp (-t) := by
      ext t
      rw [show -(t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; rfl, Complex.norm_exp_ofReal]
    rw [hnorm]
    exact Real.tendsto_exp_neg_atTop_nhds_zero
  have hlim_exp2 : Filter.Tendsto (fun t : ℝ ↦ Complex.exp (-2 * (t : ℂ))) Filter.atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hnorm : (fun t : ℝ ↦ ‖Complex.exp (-2 * (t : ℂ))‖) = fun t : ℝ ↦ Real.exp (-2 * t) := by
      ext t
      rw [show -2 * (t : ℂ) = ((-2 * t : ℝ) : ℂ) by push_cast; rfl, Complex.norm_exp_ofReal]
    rw [hnorm]
    have h2 : Filter.Tendsto (fun t : ℝ ↦ (-2 : ℝ) * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) Filter.tendsto_id
    exact Real.tendsto_exp_atBot.comp h2
  have hlim_y : Filter.Tendsto y Filter.atTop (𝓝 0) := by
    have hcomb : Filter.Tendsto (fun t : ℝ ↦ c₁ * Complex.exp (-t) + c₂ * Complex.exp (-2 * t))
        Filter.atTop (𝓝 (c₁ * 0 + c₂ * 0)) :=
      (tendsto_const_nhds.mul hlim_exp1).add (tendsto_const_nhds.mul hlim_exp2)
    rw [mul_zero, mul_zero, add_zero] at hcomb
    exact hcomb.congr' (Filter.eventually_of_mem (Filter.mem_atTop 1) fun t ht ↦
      (hy_eq t (lt_of_lt_of_le zero_lt_one ht)).symm)
  have hlim_norm : Filter.Tendsto (fun t : ℝ ↦ ‖y t - x t‖) Filter.atTop (𝓝 (1 / 2)) := by
    have hlim := ((hlim_y.sub tendsto_const_nhds).norm :
      Filter.Tendsto (fun t : ℝ ↦ ‖y t - (1 / 2 : ℂ)‖) Filter.atTop (𝓝 ‖(0 : ℂ) - (1 / 2 : ℂ)‖))
    have hhalf : ‖(0 : ℂ) - (1 / 2 : ℂ)‖ = 1 / 2 := by
      rw [zero_sub, norm_neg, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    rwa [hhalf] at hlim
  have hle_K : (1 / 2 : ℝ) ≤ K :=
    le_of_tendsto_of_tendsto hlim_norm tendsto_const_nhds
      (Filter.eventually_of_mem (Filter.mem_atTop 1) fun t ht ↦ by
        simpa [mul_one] using hy_est t (lt_of_lt_of_le zero_lt_one ht))
  linarith

end StrictlyDampedBenchmark

/-! ### 2. Resonant Damped-Oscillatory Benchmark: `(D + 1)(D + i) y = 0` -/

section ResonantDampedOscillatoryBenchmark

/-- Explicit action of `(D + 1)(D + i)` on the secular trial function
`u ↦ (1 - i)⁻¹ u e^{-i u}`. -/
theorem factoredConstOp_pair_one_I_explicit (s : ℝ) :
    factoredConstOp ![1, Complex.I]
      (fun u : ℝ ↦ (1 - Complex.I)⁻¹ * u * Complex.exp (-Complex.I * u)) s =
      Complex.exp (-Complex.I * s) := by
  let f : ℝ → ℂ := fun u ↦ (1 - Complex.I)⁻¹ * u * Complex.exp (-Complex.I * u)
  have hf1 : ∀ u : ℝ, constFirstOrderOp Complex.I f u =
      (1 - Complex.I)⁻¹ * Complex.exp (-Complex.I * u) := by
    intro u
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 - Complex.I)⁻¹ * (t : ℂ)) (1 - Complex.I)⁻¹ u := by
      simpa using ((hasDerivAt_id u).ofReal_comp).const_mul (1 - Complex.I)⁻¹
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * t))
        (Complex.exp (-Complex.I * u) * (-Complex.I)) u :=
      hasDerivAt_cexp_const_mul (-Complex.I) u
    have hprod := hlin.fun_mul hexp
    simp only [constFirstOrderOp_apply, smul_eq_mul, f, hprod.deriv]
    ring
  rw [factoredConstOp_pair,
    show constFirstOrderOp Complex.I f =
      fun u : ℝ ↦ (1 - Complex.I)⁻¹ * Complex.exp (-Complex.I * u) from funext hf1,
    constFirstOrderOp_const_mul, constFirstOrderOp_exp_neg_mul]
  have h1I : (1 - Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  calc
    (1 - Complex.I)⁻¹ * ((1 - Complex.I) * Complex.exp (-Complex.I * s))
      = ((1 - Complex.I)⁻¹ * (1 - Complex.I)) * Complex.exp (-Complex.I * s) := by ring
    _ = Complex.exp (-Complex.I * s) := by rw [inv_mul_cancel₀ h1I, one_mul]

/-- The scaled secular trial function `u ↦ (ε / √2) u e^{-i u}` has constant residual norm `ε`
under `(D + 1)(D + i)` for all `ε ≥ 0`. -/
theorem norm_factoredConstOp_pair_one_I_secular {ε : ℝ} (hε : 0 ≤ ε) (s : ℝ) :
    ‖factoredConstOp ![1, Complex.I]
      (fun u : ℝ ↦ ((ε / Real.sqrt 2 : ℝ) : ℂ) * u * Complex.exp (-Complex.I * u)) s‖ = ε := by
  let c : ℂ := ((ε / Real.sqrt 2 : ℝ) : ℂ) * (1 - Complex.I)
  have h1I : (1 - Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hfun : (fun u : ℝ ↦ ((ε / Real.sqrt 2 : ℝ) : ℂ) * u * Complex.exp (-Complex.I * u)) =
      fun u : ℝ ↦ c * ((1 - Complex.I)⁻¹ * u * Complex.exp (-Complex.I * u)) := by
    ext u
    dsimp [c]
    field_simp [h1I]
  rw [hfun, factoredConstOp_const_mul, factoredConstOp_pair_one_I_explicit, norm_mul,
    norm_cexp_neg_I_mul, mul_one]
  have hnorm_1I : ‖1 - Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    norm_num
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hdiv_nonneg : 0 ≤ ε / Real.sqrt 2 := div_nonneg hε hsqrt_pos.le
  dsimp [c]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiv_nonneg, hnorm_1I,
    div_mul_cancel₀ _ hsqrt_pos.ne']

/-- Exact kernel classification on `(0, ∞)`: every twice differentiable solution of
`(D + 1)(D + i) Y = 0` on `Set.Ioi 0` has the form
`Y t = c₁ * exp (-t) + c₂ * exp (-i * t)` on `Set.Ioi 0`. -/
theorem exists_coeff_eq_add_mul_exp_of_factoredConstOp_pair_one_I_eq_zero_Ioi {Y : ℝ → ℂ}
    (hY : IsTimesDifferentiableOn 2 Y (Set.Ioi 0))
    (hker : ∀ s ∈ Set.Ioi (0 : ℝ), factoredConstOp ![1, Complex.I] Y s = 0) :
    ∃ c₁ c₂ : ℂ, ∀ t ∈ Set.Ioi (0 : ℝ),
      Y t = c₁ * Complex.exp (-t) + c₂ * Complex.exp (-Complex.I * t) := by
  have hI_ne : Complex.I ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  exact exists_coeff_eq_add_mul_exp_of_factoredConstOp_pair_one_eq_zero_Ioi hI_ne hY hker

/-- For `ε > 0`, the distance between any exact twice differentiable solution of
`(D + 1)(D + i) Y = 0` on `(0, ∞)` and the secular trial function
`t ↦ (ε / √2) t e^{-i t}` tends to `+∞` as `t → +∞`. -/
theorem tendsto_norm_sub_pair_one_I_atTop {ε : ℝ} (hε : 0 < ε) {Y : ℝ → ℂ}
    (hY : IsTimesDifferentiableOn 2 Y (Set.Ioi 0))
    (hker : ∀ s ∈ Set.Ioi (0 : ℝ), factoredConstOp ![1, Complex.I] Y s = 0) :
    Filter.Tendsto
      (fun t : ℝ ↦ ‖Y t - ((ε / Real.sqrt 2 : ℝ) : ℂ) * t * Complex.exp (-Complex.I * t)‖)
      Filter.atTop Filter.atTop := by
  obtain ⟨c₁, c₂, hY_eq⟩ :=
    exists_coeff_eq_add_mul_exp_of_factoredConstOp_pair_one_I_eq_zero_Ioi hY hker
  let α : ℝ := ε / Real.sqrt 2
  have hα_pos : 0 < α := div_pos hε (Real.sqrt_pos.mpr (by norm_num))
  have hlb : ∀ᶠ t : ℝ in Filter.atTop,
      α * t - ‖c₂‖ - ‖c₁‖ ≤
        ‖Y t - ((ε / Real.sqrt 2 : ℝ) : ℂ) * t * Complex.exp (-Complex.I * t)‖ := by
    refine Filter.eventually_of_mem (Filter.mem_atTop (1 : ℝ)) fun t ht ↦ ?_
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hnorm_c1 : ‖c₁ * Complex.exp (-t)‖ ≤ ‖c₁‖ := by
      rw [norm_mul, show -(t : ℂ) = ((-t : ℝ) : ℂ) by push_cast; rfl, Complex.norm_exp_ofReal]
      exact mul_le_of_le_one_right (norm_nonneg c₁) hexp_le
    have hnorm_lin : α * t - ‖c₂‖ ≤ ‖(c₂ - (α : ℂ) * t) * Complex.exp (-Complex.I * t)‖ := by
      rw [norm_mul, norm_cexp_neg_I_mul, mul_one]
      have htri : ‖(α : ℂ) * t‖ - ‖c₂‖ ≤ ‖(α : ℂ) * t - c₂‖ := norm_sub_norm_le _ _
      rw [norm_sub_rev] at htri
      have hnorm_at : ‖(α : ℂ) * t‖ = α * t := by
        rw [← Complex.ofReal_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg hα_pos.le ht0.le)]
      linarith
    have hrew : Y t - ((ε / Real.sqrt 2 : ℝ) : ℂ) * t * Complex.exp (-Complex.I * t) =
        (c₂ - (α : ℂ) * t) * Complex.exp (-Complex.I * t) - (-c₁ * Complex.exp (-t)) := by
      rw [hY_eq t ht0]
      dsimp [α]
      ring
    have htri2 := norm_sub_norm_le
      ((c₂ - (α : ℂ) * t) * Complex.exp (-Complex.I * t)) (-c₁ * Complex.exp (-t))
    rw [hrew]
    have hneg_norm : ‖-c₁ * Complex.exp (-t)‖ = ‖c₁ * Complex.exp (-t)‖ := by
      rw [neg_mul, norm_neg]
    linarith
  have hlin_tend : Filter.Tendsto (fun t : ℝ ↦ α * t - ‖c₂‖ - ‖c₁‖) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ α * t) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hα_pos Filter.tendsto_id
    exact (h1.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
  exact Filter.tendsto_atTop_mono' Filter.atTop hlb hlin_tend

/-- For every `ε > 0`, the smooth secular function `X(u) = (ε / √2) u e^{-i u}` satisfies
`‖(D + 1)(D + i) X s‖ ≤ ε` everywhere on `ℝ` while staying at unbounded distance on `(0, ∞)`
from every exact solution of `(D + 1)(D + i) Y = 0` on `(0, ∞)`. -/
theorem exists_contDiff_unbounded_sub_pair_one_I {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ → ℂ, ContDiff ℝ ⊤ X ∧ (∀ s : ℝ, ‖factoredConstOp ![1, Complex.I] X s‖ ≤ ε) ∧
      ∀ Y : ℝ → ℂ, IsTimesDifferentiableOn 2 Y (Set.Ioi 0) →
        (∀ s ∈ Set.Ioi (0 : ℝ), factoredConstOp ![1, Complex.I] Y s = 0) →
        ∀ B : ℝ, ∃ s ∈ Set.Ioi (0 : ℝ), B < ‖Y s - X s‖ := by
  let X : ℝ → ℂ := fun u ↦ ((ε / Real.sqrt 2 : ℝ) : ℂ) * u * Complex.exp (-Complex.I * u)
  have hX_smooth : ContDiff ℝ ⊤ X :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).mul
      ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)
  refine ⟨X, hX_smooth, fun s ↦ (norm_factoredConstOp_pair_one_I_secular hε.le s).le,
    fun Y hY hker B ↦ ?_⟩
  have htend := tendsto_norm_sub_pair_one_I_atTop hε hY hker
  have hev_gt : ∀ᶠ s : ℝ in Filter.atTop, B < ‖Y s - X s‖ := htend (Filter.Ioi_mem_atTop B)
  have hev_pos : ∀ᶠ s : ℝ in Filter.atTop, s ∈ Set.Ioi (0 : ℝ) := Filter.Ioi_mem_atTop 0
  obtain ⟨s, hs_gt, hs_pos⟩ := (hev_gt.and hev_pos).exists
  exact ⟨s, hs_pos, hs_gt⟩

/-- **Negative second-order benchmark**: the resonant equation `(D + 1)(D + i) y = 0` is not
Hyers–Ulam stable on `(0, ∞)`. -/
theorem not_isFactoredConstHyersUlamStableOn_pair_one_I_Ioi_zero :
    ¬ IsFactoredConstHyersUlamStableOn ℂ ![1, Complex.I] (Set.Ioi 0) :=
  not_isFactoredConstHyersUlamStableOn_of_exists_re_eq_zero_Ioi ![1, Complex.I]
    ⟨1, by simp⟩ 0

end ResonantDampedOscillatoryBenchmark

end PaperLib.ODE
