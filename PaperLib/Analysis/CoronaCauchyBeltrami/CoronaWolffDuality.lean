module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaWolffEmbed
public import Mathlib.Algebra.Polynomial.Roots

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Wirtinger.DolbeaultLemma
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Polynomial Riesz Factorization and Wolff's $H^1$-Duality Estimate

Building on `PaperLib.Analysis.CoronaCauchyBeltrami.CoronaWolffEmbed`, this module establishes:

1. **Elementary polynomial $H^1 = H^2 \cdot H^2$ factorization** (`exists_poly_factor_on_ball`):
   every complex polynomial with no roots on the unit circle factors on some `ball 0 R` (`1 < R`)
   as `Q = g₁ * g₂` with `‖g₁ (e^{iθ})‖ ^ 2 = ‖g₂ (e^{iθ})‖ ^ 2 = ‖Q (e^{iθ})‖`.
2. **Wirtinger quotient rules** (`wirtingerDeriv_fun_div_one`, `conjWirtingerDeriv_fun_div_one`)
   and **polar-to-area conversion** (`ofReal_polar_neg_log_eq_lintegral_ball`).
3. **Wolff's $H^1$-duality estimate** (`exists_dolbeault_wolff_pairing_le`): solving
   `\bar∂ b₀ = G` via `TauCeti.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq_of_ball` and
   bounding `‖∫_0^{2π} b₀(e^{iθ}) P(e^{iθ}) dθ‖ ≤ (10^13 / δ^6) ∫_0^{2π} ‖P(e^{iθ})‖ dθ` for every
   polynomial `P` with `P.eval 0 = 0`.
-/

public section

open Set Metric Filter MeasureTheory Complex TauCeti Polynomial
open scoped ComplexConjugate Topology Real Interval ENNReal NNReal

namespace Complex

namespace CoronaWolff

/-! ### Section 1: Elementary polynomial $H^1 = H^2 \cdot H^2$ factorization -/

/-- Factor a linear polynomial `z - w` with `‖w‖ ≠ 1` into `h₁ * h₂` holomorphic on `ball 0 R`
for some `1 < R`, with equal moduli on the unit circle `‖h₁ (e^{iθ})‖ = ‖h₂ (e^{iθ})‖`. -/
private theorem exists_linear_factor_on_ball (w : ℂ) (hw : ‖w‖ ≠ 1) :
    ∃ R : ℝ, 1 < R ∧ ∃ h₁ h₂ : ℂ → ℂ,
      DifferentiableOn ℂ h₁ (ball 0 R) ∧
      DifferentiableOn ℂ h₂ (ball 0 R) ∧
      (∀ z ∈ ball (0 : ℂ) R, z - w = h₁ z * h₂ z) ∧
      (∀ θ : ℝ, ‖h₁ (Complex.exp (θ * I))‖ = ‖h₂ (Complex.exp (θ * I))‖) := by
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · by_cases hw0 : w = 0
    · refine ⟨2, by norm_num, fun z ↦ z, fun _ ↦ 1, differentiableOn_id,
        differentiableOn_const 1, fun z _ ↦ by simp [hw0], fun θ ↦ by simp⟩
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      refine ⟨‖w‖⁻¹, one_lt_inv_iff₀.mpr ⟨hw_pos, hlt⟩, ?_⟩
      let s : ℂ → ℂ := fun z ↦ Complex.exp (Complex.log (1 - conj w * z) / 2)
      let h₁ : ℂ → ℂ := fun z ↦ ((z - w) / (1 - conj w * z)) * s z
      have hslit : ∀ z ∈ ball (0 : ℂ) ‖w‖⁻¹, 1 - conj w * z ∈ Complex.slitPlane := fun z hz ↦ by
        rw [mem_ball_zero_iff] at hz
        have hmul : ‖conj w * z‖ < 1 := by
          rw [norm_mul, Complex.norm_conj]
          exact (mul_lt_mul_of_pos_left hz hw_pos).trans_eq (mul_inv_cancel₀ hw_pos.ne')
        have hre : 0 < (1 - conj w * z).re := by
          rw [Complex.sub_re, Complex.one_re]
          linarith [Complex.re_le_norm (conj w * z)]
        exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
      have hne0 : ∀ z ∈ ball (0 : ℂ) ‖w‖⁻¹, 1 - conj w * z ≠ 0 := fun z hz ↦
        Complex.slitPlane_ne_zero (hslit z hz)
      have hs_diff : DifferentiableOn ℂ s (ball 0 ‖w‖⁻¹) := fun z hz ↦ by
        have hlin : DifferentiableAt ℂ (fun u : ℂ ↦ 1 - conj w * u) z := by fun_prop
        have hlog : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.log (1 - conj w * u)) z :=
          DifferentiableAt.comp z (Complex.differentiableAt_log (hslit z hz)) hlin
        exact ((hlog.div_const 2).cexp).differentiableWithinAt
      have hh₁_diff : DifferentiableOn ℂ h₁ (ball 0 ‖w‖⁻¹) :=
        (DifferentiableOn.div (by fun_prop) (by fun_prop) hne0).mul hs_diff
      have hsq : ∀ z ∈ ball (0 : ℂ) ‖w‖⁻¹, s z * s z = 1 - conj w * z := fun z hz ↦ by
        dsimp only [s]
        rw [← Complex.exp_add, add_halves, Complex.exp_log (hne0 z hz)]
      refine ⟨h₁, s, hh₁_diff, hs_diff, fun z hz ↦ ?_, fun θ ↦ ?_⟩
      · dsimp only [h₁]
        rw [mul_assoc, hsq z hz, div_mul_cancel₀ _ (hne0 z hz)]
      · set ζ : ℂ := Complex.exp (θ * I)
        have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
        have hζ_mul : ζ * conj ζ = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_norm]; norm_num
        have hden_eq : 1 - conj w * ζ = ζ * conj (ζ - w) := by
          rw [map_sub, mul_sub, hζ_mul]; ring
        have hden_norm : ‖1 - conj w * ζ‖ = ‖ζ - w‖ := by
          rw [hden_eq, norm_mul, hζ_norm, one_mul, Complex.norm_conj]
        have hζ_mem : ζ ∈ ball (0 : ℂ) ‖w‖⁻¹ := by
          rw [mem_ball_zero_iff, hζ_norm]
          exact one_lt_inv_iff₀.mpr ⟨hw_pos, hlt⟩
        have hden_ne : ‖1 - conj w * ζ‖ ≠ 0 := norm_ne_zero_iff.mpr (hne0 ζ hζ_mem)
        dsimp only [h₁]
        rw [norm_mul, norm_div, hden_norm, div_self (hden_norm ▸ hden_ne), one_mul]
  · have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hmw0 : -w ≠ 0 := neg_ne_zero.mpr hw0
    refine ⟨‖w‖, hgt, ?_⟩
    let c : ℂ := Complex.exp (Complex.log (-w) / 2)
    let s : ℂ → ℂ := fun z ↦ c * Complex.exp (Complex.log (1 - z / w) / 2)
    have hc_sq : c * c = -w := by
      dsimp only [c]
      rw [← Complex.exp_add, add_halves, Complex.exp_log hmw0]
    have hslit : ∀ z ∈ ball (0 : ℂ) ‖w‖, 1 - z / w ∈ Complex.slitPlane := fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz
      have hdiv : ‖z / w‖ < 1 := by
        rw [norm_div, div_lt_one (by linarith)]
        exact hz
      have hre : 0 < (1 - z / w).re := by
        rw [Complex.sub_re, Complex.one_re]
        linarith [Complex.re_le_norm (z / w)]
      exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
    have hs_diff : DifferentiableOn ℂ s (ball 0 ‖w‖) := fun z hz ↦ by
      have hlin : DifferentiableAt ℂ (fun u : ℂ ↦ 1 - u / w) z := by fun_prop
      have hlog : DifferentiableAt ℂ (fun u : ℂ ↦ Complex.log (1 - u / w)) z :=
        DifferentiableAt.comp z (Complex.differentiableAt_log (hslit z hz)) hlin
      exact (((hlog.div_const 2).cexp).const_mul c).differentiableWithinAt
    refine ⟨s, s, hs_diff, hs_diff, fun z hz ↦ ?_, fun _ ↦ rfl⟩
    have hne : 1 - z / w ≠ 0 := Complex.slitPlane_ne_zero (hslit z hz)
    have hexp_sq : Complex.exp (Complex.log (1 - z / w) / 2) *
        Complex.exp (Complex.log (1 - z / w) / 2) = 1 - z / w := by
      rw [← Complex.exp_add, add_halves, Complex.exp_log hne]
    dsimp only [s]
    calc z - w = (-w) * (1 - z / w) := by field_simp [hw0]; ring
      _ = (c * c) * (Complex.exp (Complex.log (1 - z / w) / 2) *
            Complex.exp (Complex.log (1 - z / w) / 2)) := by rw [hc_sq, hexp_sq]
      _ = c * Complex.exp (Complex.log (1 - z / w) / 2) *
            (c * Complex.exp (Complex.log (1 - z / w) / 2)) := by ring

/-- Factor a product `∏_{w ∈ m} (z - w)` (with `‖w‖ ≠ 1` for all `w ∈ m`) into `g₁ * g₂`
holomorphic on `ball 0 R` (`1 < R`) with `‖g₁ (e^{iθ})‖ = ‖g₂ (e^{iθ})‖`. -/
private theorem exists_multiset_factor_on_ball (m : Multiset ℂ) (hm : ∀ w ∈ m, ‖w‖ ≠ 1) :
    ∃ R : ℝ, 1 < R ∧ ∃ g₁ g₂ : ℂ → ℂ,
      DifferentiableOn ℂ g₁ (ball 0 R) ∧
      DifferentiableOn ℂ g₂ (ball 0 R) ∧
      (∀ z ∈ ball (0 : ℂ) R, (m.map (z - ·)).prod = g₁ z * g₂ z) ∧
      (∀ θ : ℝ, ‖g₁ (Complex.exp (θ * I))‖ = ‖g₂ (Complex.exp (θ * I))‖) := by
  induction m using Multiset.induction_on with
  | empty =>
    exact ⟨2, by norm_num, fun _ ↦ 1, fun _ ↦ 1, differentiableOn_const 1,
      differentiableOn_const 1, fun _ _ ↦ by simp, fun _ ↦ rfl⟩
  | @cons w m ih =>
    have hw : ‖w‖ ≠ 1 := hm w (Multiset.mem_cons_self w m)
    have hm' : ∀ u ∈ m, ‖u‖ ≠ 1 := fun u hu ↦ hm u (Multiset.mem_cons_of_mem hu)
    obtain ⟨R₀, hR₀, h₁, h₂, hh₁, hh₂, hfac₀, hnorm₀⟩ := exists_linear_factor_on_ball w hw
    obtain ⟨R₁, hR₁, g₁, g₂, hg₁, hg₂, hfac₁, hnorm₁⟩ := ih hm'
    refine ⟨min R₀ R₁, lt_min hR₀ hR₁, fun z ↦ h₁ z * g₁ z, fun z ↦ h₂ z * g₂ z,
      (hh₁.mono (ball_subset_ball (min_le_left _ _))).mul
        (hg₁.mono (ball_subset_ball (min_le_right _ _))),
      (hh₂.mono (ball_subset_ball (min_le_left _ _))).mul
        (hg₂.mono (ball_subset_ball (min_le_right _ _))),
      fun z hz ↦ ?_, fun θ ↦ ?_⟩
    · have hz₀ : z ∈ ball (0 : ℂ) R₀ := ball_subset_ball (min_le_left _ _) hz
      have hz₁ : z ∈ ball (0 : ℂ) R₁ := ball_subset_ball (min_le_right _ _) hz
      rw [Multiset.map_cons, Multiset.prod_cons, hfac₀ z hz₀, hfac₁ z hz₁]
      ring
    · rw [norm_mul, norm_mul, hnorm₀ θ, hnorm₁ θ]

/-- **Polynomial Riesz factorization**: every complex polynomial `Q` having no roots on the unit
circle factors on some disc `ball 0 R` (`1 < R`) as `Q.eval z = g₁ z * g₂ z` with `g₁, g₂`
holomorphic on `ball 0 R` and `‖g₁ (e^{iθ})‖ ^ 2 = ‖g₂ (e^{iθ})‖ ^ 2 = ‖Q.eval (e^{iθ})‖`. -/
theorem exists_poly_factor_on_ball (Q : Polynomial ℂ) (hQ : ∀ w ∈ Q.roots, ‖w‖ ≠ 1) :
    ∃ R : ℝ, 1 < R ∧ ∃ g₁ g₂ : ℂ → ℂ,
      DifferentiableOn ℂ g₁ (ball 0 R) ∧
      DifferentiableOn ℂ g₂ (ball 0 R) ∧
      (∀ z ∈ ball (0 : ℂ) R, Q.eval z = g₁ z * g₂ z) ∧
      (∀ θ : ℝ, ‖g₁ (Complex.exp (θ * I))‖ ^ 2 = ‖Q.eval (Complex.exp (θ * I))‖) ∧
      (∀ θ : ℝ, ‖g₂ (Complex.exp (θ * I))‖ ^ 2 = ‖Q.eval (Complex.exp (θ * I))‖) := by
  by_cases hlead : Q.leadingCoeff = 0
  · have hQ0 : Q = 0 := Polynomial.leadingCoeff_eq_zero.mp hlead
    exact ⟨2, by norm_num, fun _ ↦ 0, fun _ ↦ 0, differentiableOn_const 0,
      differentiableOn_const 0, fun _ _ ↦ by simp [hQ0], fun _ ↦ by simp [hQ0],
      fun _ ↦ by simp [hQ0]⟩
  · obtain ⟨R, hR, g₁, g₂, hg₁, hg₂, hfac, hnorm⟩ :=
      exists_multiset_factor_on_ball Q.roots hQ
    let c : ℂ := Complex.exp (Complex.log Q.leadingCoeff / 2)
    have hc_sq : c * c = Q.leadingCoeff := by
      dsimp only [c]
      rw [← Complex.exp_add, add_halves, Complex.exp_log hlead]
    have hsplit : ∀ z : ℂ, Q.eval z = Q.leadingCoeff * (Q.roots.map (z - ·)).prod :=
      (IsAlgClosed.splits Q).eval_eq_prod_roots
    refine ⟨R, hR, fun z ↦ c * g₁ z, fun z ↦ c * g₂ z, hg₁.const_mul c, hg₂.const_mul c,
      fun z hz ↦ ?_, fun θ ↦ ?_, fun θ ↦ ?_⟩
    · rw [hsplit z, hfac z hz, ← hc_sq]; ring
    · have hζ : Complex.exp (θ * I) ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, Complex.norm_exp_ofReal_mul_I]; exact hR
      have heq : ‖c * g₁ (Complex.exp (θ * I))‖ = ‖c * g₂ (Complex.exp (θ * I))‖ := by
        rw [norm_mul, norm_mul, hnorm θ]
      calc ‖c * g₁ (Complex.exp (θ * I))‖ ^ 2
          = ‖c * g₁ (Complex.exp (θ * I))‖ * ‖c * g₂ (Complex.exp (θ * I))‖ := by
            rw [sq, ← heq]
        _ = ‖(c * g₁ (Complex.exp (θ * I))) * (c * g₂ (Complex.exp (θ * I)))‖ :=
            (norm_mul _ _).symm
        _ = ‖Q.eval (Complex.exp (θ * I))‖ := by
            rw [hsplit _, hfac _ hζ, ← hc_sq]; congr 1; ring
    · have hζ : Complex.exp (θ * I) ∈ ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, Complex.norm_exp_ofReal_mul_I]; exact hR
      have heq : ‖c * g₁ (Complex.exp (θ * I))‖ = ‖c * g₂ (Complex.exp (θ * I))‖ := by
        rw [norm_mul, norm_mul, hnorm θ]
      calc ‖c * g₂ (Complex.exp (θ * I))‖ ^ 2
          = ‖c * g₁ (Complex.exp (θ * I))‖ * ‖c * g₂ (Complex.exp (θ * I))‖ := by
            rw [sq, heq]
        _ = ‖(c * g₁ (Complex.exp (θ * I))) * (c * g₂ (Complex.exp (θ * I)))‖ :=
            (norm_mul _ _).symm
        _ = ‖Q.eval (Complex.exp (θ * I))‖ := by
            rw [hsplit _, hfac _ hζ, ← hc_sq]; congr 1; ring

/-! ### Section 2: Wirtinger quotient rules and polar-to-area conversion -/

/-- Quotient rule for the complex-linear Wirtinger derivative `∂(u / v)`. -/
theorem wirtingerDeriv_fun_div_one {u v : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (hv0 : v z ≠ 0) :
    wirtingerDeriv (fun w ↦ u w / v w) z 1 =
      (wirtingerDeriv u z 1 * v z - u z * wirtingerDeriv v z 1) / v z ^ 2 := by
  have hq : DifferentiableAt ℝ (fun w ↦ u w / v w) z := by
    have heq : (fun w ↦ u w / v w) = fun w ↦ u w * (v w)⁻¹ := by
      ext w; exact div_eq_mul_inv (u w) (v w)
    rw [heq]
    exact hu.mul (hv.inv hv0)
  have hev : (fun w ↦ (u w / v w) * v w) =ᶠ[𝓝 z] u := by
    filter_upwards [hv.continuousAt.eventually_ne hv0] with w hw
    exact div_mul_cancel₀ (u w) hw
  have hmul := wirtingerDeriv_fun_mul_one hq hv
  rw [hev.wirtingerDeriv_eq] at hmul
  have hsolve : wirtingerDeriv (fun w ↦ u w / v w) z 1 * v z =
      wirtingerDeriv u z 1 - (u z / v z) * wirtingerDeriv v z 1 := by
    linear_combination -hmul
  rw [eq_div_iff (pow_ne_zero 2 hv0)]
  calc wirtingerDeriv (fun w ↦ u w / v w) z 1 * v z ^ 2
      = (wirtingerDeriv (fun w ↦ u w / v w) z 1 * v z) * v z := by ring
    _ = (wirtingerDeriv u z 1 - (u z / v z) * wirtingerDeriv v z 1) * v z := by rw [hsolve]
    _ = wirtingerDeriv u z 1 * v z - u z * wirtingerDeriv v z 1 := by field_simp [hv0]

/-- Quotient rule for the conjugate Wirtinger derivative `\bar∂(u / v)`. -/
theorem conjWirtingerDeriv_fun_div_one {u v : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) (hv0 : v z ≠ 0) :
    conjWirtingerDeriv (fun w ↦ u w / v w) z 1 =
      (conjWirtingerDeriv u z 1 * v z - u z * conjWirtingerDeriv v z 1) / v z ^ 2 := by
  have hq : DifferentiableAt ℝ (fun w ↦ u w / v w) z := by
    have heq : (fun w ↦ u w / v w) = fun w ↦ u w * (v w)⁻¹ := by
      ext w; exact div_eq_mul_inv (u w) (v w)
    rw [heq]
    exact hu.mul (hv.inv hv0)
  have hev : (fun w ↦ (u w / v w) * v w) =ᶠ[𝓝 z] u := by
    filter_upwards [hv.continuousAt.eventually_ne hv0] with w hw
    exact div_mul_cancel₀ (u w) hw
  have hmul := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) (conjWirtingerDeriv_fun_mul hq hv)
  rw [hev.conjWirtingerDeriv_eq] at hmul
  simp only [add_apply, smul_apply, smul_eq_mul] at hmul
  have hsolve : conjWirtingerDeriv (fun w ↦ u w / v w) z 1 * v z =
      conjWirtingerDeriv u z 1 - (u z / v z) * conjWirtingerDeriv v z 1 := by
    linear_combination -hmul
  rw [eq_div_iff (pow_ne_zero 2 hv0)]
  calc conjWirtingerDeriv (fun w ↦ u w / v w) z 1 * v z ^ 2
      = (conjWirtingerDeriv (fun w ↦ u w / v w) z 1 * v z) * v z := by ring
    _ = (conjWirtingerDeriv u z 1 - (u z / v z) * conjWirtingerDeriv v z 1) * v z := by
        rw [hsolve]
    _ = conjWirtingerDeriv u z 1 * v z - u z * conjWirtingerDeriv v z 1 := by field_simp [hv0]

/-- Polar-to-area `lintegral` conversion for a nonnegative continuous function on `closedBall 0 1`
weighted by `-Real.log ‖z‖`. -/
theorem ofReal_polar_neg_log_eq_lintegral_ball {h : ℂ → ℝ}
    (hh_cont : ContinuousOn h (closedBall 0 1))
    (hh_nn : ∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ h z) :
    ENNReal.ofReal (∫ r in (0 : ℝ)..1, (-(r * Real.log r)) *
        ∫ θ in (0 : ℝ)..(2 * π), h (r • Complex.exp (θ * I))) =
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (h z * (-Real.log ‖z‖)) := by
  symm
  set F : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator
    (fun z ↦ ENNReal.ofReal (h z * (-Real.log ‖z‖)))
  have hball_eq : ∫⁻ z in ball (0 : ℂ) 1,
      ENNReal.ofReal (h z * (-Real.log ‖z‖)) = ∫⁻ z, F z :=
    (lintegral_indicator measurableSet_ball _).symm
  have hF_meas : Measurable F := by
    classical
    have hh_ind : Measurable ((ball (0 : ℂ) 1).piecewise h (fun _ ↦ 0)) :=
      (hh_cont.mono ball_subset_closedBall).measurable_piecewise continuousOn_const
        isOpen_ball.measurableSet
    have heq : F = (ball (0 : ℂ) 1).indicator (fun z ↦
        ENNReal.ofReal ((ball (0 : ℂ) 1).piecewise h (fun _ ↦ 0) z * (-Real.log ‖z‖))) := by
      ext z
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp [F, Set.indicator_of_mem hz, Set.piecewise_eq_of_mem _ _ _ hz]
      · simp [F, Set.indicator_of_notMem hz]
    rw [heq]
    exact (ENNReal.measurable_ofReal.comp
      (hh_ind.mul (Real.measurable_log.comp measurable_norm).neg)).indicator
      isOpen_ball.measurableSet
  rw [hball_eq, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod, setLIntegral_prod]
  · have hinner_r : ∀ r : ℝ,
        ∫⁻ θ in Ioo (-π) π,
          ENNReal.ofReal r • F (Complex.polarCoord.symm (r, θ)) =
        if r ∈ Ioo (0 : ℝ) 1 then
          ENNReal.ofReal ((-(r * Real.log r)) *
            ∫ θ in (0 : ℝ)..(2 * π), h (r • Complex.exp (θ * I)))
        else 0 := fun r ↦ by
      by_cases hr : r ∈ Ioo (0 : ℝ) 1
      · simp only [hr, ↓reduceIte]
        have hF_eval : ∀ θ : ℝ,
            ENNReal.ofReal r • F (Complex.polarCoord.symm (r, θ)) =
              ENNReal.ofReal ((-(r * Real.log r)) *
                h (r • Complex.exp (θ * I))) := fun θ ↦ by
          have hpol : Complex.polarCoord.symm (r, θ) = r • Complex.exp (θ * I) := by
            rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.real_smul]; simp
          have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
            rw [Complex.norm_polarCoord_symm, abs_of_pos hr.1]
          have hmem : Complex.polarCoord.symm (r, θ) ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball_zero_iff, hnorm]; exact hr.2
          dsimp only [F]
          rw [Set.indicator_of_mem hmem, hnorm, hpol, smul_eq_mul,
            ← ENNReal.ofReal_mul hr.1.le]
          congr 1; ring
        simp_rw [hF_eval]
        have hcont : ContinuousOn (fun θ : ℝ ↦
            (-(r * Real.log r)) * h (r • Complex.exp (θ * I))) (Icc (-π) π) := by
          refine continuousOn_const.mul (hh_cont.comp (by fun_prop) fun θ _ ↦ ?_)
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hr.2.le
        have hnonneg : ∀ θ : ℝ,
            0 ≤ (-(r * Real.log r)) * h (r • Complex.exp (θ * I)) := fun θ ↦ by
          have hmem : r • Complex.exp (θ * I) ∈ closedBall (0 : ℂ) 1 := by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hr.2.le
          exact mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr.1.le
            (Real.log_nonpos hr.1.le hr.2.le))) (hh_nn _ hmem)
        rw [← ofReal_integral_eq_lintegral_ofReal
          (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (ae_of_all _ hnonneg)]
        congr 1
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
          intervalIntegral.integral_const_mul]
        congr 1
        have hper : Function.Periodic (fun θ : ℝ ↦ h (r • Complex.exp (θ * I))) (2 * π) :=
          fun θ ↦ by
            dsimp only
            have : ((θ + 2 * π : ℝ) : ℂ) * I = (θ : ℂ) * I + 2 * π * I := by push_cast; ring
            rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        have hshift := hper.intervalIntegral_add_eq (-π) 0
        have hpi : -π + 2 * π = π := by ring
        rw [hpi, zero_add] at hshift
        exact hshift
      · simp only [hr, ↓reduceIte]
        trans ∫⁻ _ in Ioo (-π) π, (0 : ℝ≥0∞)
        · refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
          by_cases hr0 : r ≤ 0
          · simp [ENNReal.ofReal_eq_zero.mpr hr0]
          · push Not at hr0
            have hr1 : 1 ≤ r := by by_contra hlt; push Not at hlt; exact hr ⟨hr0, hlt⟩
            have hnot : Complex.polarCoord.symm (r, θ) ∉ ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr0]
              exact not_lt.mpr hr1
            dsimp only [F]
            rw [Set.indicator_of_notMem hnot, smul_zero]
        · exact lintegral_zero
    have hsplit : ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-π) π,
        ENNReal.ofReal r • F (Complex.polarCoord.symm (r, θ)) =
        ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal ((-(r * Real.log r)) *
          ∫ θ in (0 : ℝ)..(2 * π), h (r • Complex.exp (θ * I))) := by
      simp_rw [hinner_r]
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun r ↦ ?_
      by_cases hr : r ∈ Ioo (0 : ℝ) 1
      · have hr0 : r ∈ Ioi (0 : ℝ) := hr.1
        simp only [Set.indicator_of_mem hr0, Set.indicator_of_mem hr, hr, ↓reduceIte]
      · by_cases hr0 : r ∈ Ioi (0 : ℝ)
        · simp only [Set.indicator_of_mem hr0, Set.indicator_of_notMem hr, hr, ↓reduceIte]
        · simp only [Set.indicator_of_notMem hr0, Set.indicator_of_notMem hr]
    rw [hsplit]
    have hcont_r : ContinuousOn (fun r : ℝ ↦
        (-(r * Real.log r)) * ∫ θ in (0 : ℝ)..(2 * π), h (r • Complex.exp (θ * I)))
        (Icc 0 1) := by
      have hcomp' : ContinuousOn
          (fun p : ℝ × ℝ ↦ h (p.1 • Complex.exp (p.2 * I)))
          (Icc (0 : ℝ) 1 ×ˢ [[(0 : ℝ), 2 * π]]) := by
        refine hh_cont.comp (by fun_prop) fun p hp ↦ ?_
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hp.1.1,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hp.1.2
      have hint_cont : ContinuousOn (fun r : ℝ ↦
          ∫ θ in (0 : ℝ)..(2 * π), h (r • Complex.exp (θ * I))) (Icc 0 1) := by
        intro r hr
        rw [ContinuousWithinAt, Metric.tendsto_nhds]
        intro ε hε
        have hunif := (isCompact_Icc.prod isCompact_uIcc).uniformContinuousOn_of_continuous hcomp'
        rw [Metric.uniformContinuousOn_iff] at hunif
        obtain ⟨δ, hδ, hδ_le⟩ := hunif (ε / (2 * π + 1)) (by positivity)
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds r hδ), self_mem_nhdsWithin] with
          r' hr' hr'_mem
        have hr'_int : IntervalIntegrable (fun θ : ℝ ↦ h (r' • Complex.exp (θ * I))) volume
            0 (2 * π) :=
          (hcomp'.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
            fun θ hθ ↦ ⟨hr'_mem, hθ⟩).intervalIntegrable
        have hr_int : IntervalIntegrable (fun θ : ℝ ↦ h (r • Complex.exp (θ * I))) volume
            0 (2 * π) :=
          (hcomp'.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
            fun θ hθ ↦ ⟨hr, hθ⟩).intervalIntegrable
        rw [Real.dist_eq, ← intervalIntegral.integral_sub hr'_int hr_int]
        have hbound : |∫ θ in (0 : ℝ)..(2 * π),
            (h (r' • Complex.exp (θ * I)) - h (r • Complex.exp (θ * I)))| ≤
            (ε / (2 * π + 1)) * |2 * π - 0| := by
          rw [← Real.norm_eq_abs]
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
          rw [uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * π)] at hθ
          have hθ_mem : θ ∈ [[(0 : ℝ), 2 * π]] := by
            rw [uIcc_of_le (by positivity)]; exact ⟨hθ.1.le, hθ.2⟩
          have hdist : dist (r', θ) (r, θ) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
            exact mem_ball.mp hr'
          rw [← dist_eq_norm]
          exact (hδ_le (r', θ) ⟨hr'_mem, hθ_mem⟩ (r, θ) ⟨hr, hθ_mem⟩ hdist).le
        have hpi_abs : |(2 * π : ℝ) - 0| = 2 * π := by
          rw [sub_zero, abs_of_pos (by positivity)]
        rw [hpi_abs] at hbound
        have hlt : (ε / (2 * π + 1)) * (2 * π) < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          linarith
        exact hbound.trans_lt hlt
      exact (Real.continuous_mul_log.neg.continuousOn).mul hint_cont
    have hnn_r : ∀ r ∈ Ioo (0 : ℝ) 1,
        0 ≤ (-(r * Real.log r)) * ∫ θ in (0 : ℝ)..(2 * π), h (r • Complex.exp (θ * I)) :=
      fun r hr ↦ by
        refine mul_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr.1.le
          (Real.log_nonpos hr.1.le hr.2.le))) ?_
        refine intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ hh_nn _ ?_
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hr.2.le
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont_r.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hnn_r)),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
  · have hpol_meas : Measurable (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
      have : (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) = fun p ↦
          (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * I) := by
        ext p; exact Complex.polarCoord_symm_apply p
      rw [this]; fun_prop
    exact ((ENNReal.measurable_ofReal.comp measurable_fst).smul
      (hF_meas.comp hpol_meas)).aemeasurable

/-! ### Section 3: Wolff's $H^1$-duality estimate -/

/-- Auxiliary ENNReal linearity helper for the 6-term Wolff majorant integral. -/
private theorem lintegral_wolff_majorant {μ : Measure ℂ} {cA cB : ℝ≥0∞}
    {a₁ a₂ a₃ a₄ b₁ b₂ : ℂ → ℝ≥0∞}
    (ha₁ : AEMeasurable a₁ μ) (ha₂ : AEMeasurable a₂ μ)
    (ha₃ : AEMeasurable a₃ μ) (ha₄ : AEMeasurable a₄ μ)
    (hb₁ : AEMeasurable b₁ μ) (hb₂ : AEMeasurable b₂ μ) :
    ∫⁻ z, (cA * (a₁ z + a₂ z + a₃ z + a₄ z) + cB * (b₁ z + b₂ z)) ∂μ =
      cA * ((∫⁻ z, a₁ z ∂μ) + (∫⁻ z, a₂ z ∂μ) + (∫⁻ z, a₃ z ∂μ) + (∫⁻ z, a₄ z ∂μ)) +
        cB * ((∫⁻ z, b₁ z ∂μ) + (∫⁻ z, b₂ z ∂μ)) := by
  have h12 : AEMeasurable (fun z ↦ a₁ z + a₂ z) μ := ha₁.add ha₂
  have h123 : AEMeasurable (fun z ↦ a₁ z + a₂ z + a₃ z) μ := h12.add ha₃
  have hmA : AEMeasurable (fun z ↦ a₁ z + a₂ z + a₃ z + a₄ z) μ := h123.add ha₄
  have hmB : AEMeasurable (fun z ↦ b₁ z + b₂ z) μ := hb₁.add hb₂
  rw [lintegral_add_left' (hmA.const_mul cA),
    lintegral_const_mul'' cA hmA, lintegral_const_mul'' cB hmB,
    lintegral_add_left' h123, lintegral_add_left' h12,
    lintegral_add_left' ha₁, lintegral_add_left' hb₁]

/-- Step 4 of Wolff's $H^1$-duality estimate: pairing bound for a polynomial `Q` vanishing at `0`
and having no roots on the unit circle `sphere 0 1`. -/
private theorem wolff_pairing_bound_of_no_unit_roots {f₁ f₂ G b₀ : ℂ → ℂ} {R R' δ : ℝ}
    (hR : 1 < R) (hR'1 : 1 < R') (hδ : 0 < δ) (hδ_le2 : δ ≤ 2)
    (hf₁ : DifferentiableOn ℂ f₁ (ball 0 R)) (hf₂ : DifferentiableOn ℂ f₂ (ball 0 R))
    (hf₁_le : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f₁ z‖ ≤ 1)
    (hf₂_le : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f₂ z‖ ≤ 1)
    (hG_cd : ContDiffOn ℝ 2 G (ball 0 R'))
    (hb₀_cd : ContDiffOn ℝ 2 b₀ (ball 0 R'))
    (hb₀_dbar : ∀ z ∈ ball (0 : ℂ) R', conjWirtingerDeriv b₀ z 1 = G z)
    (hG'_cont : ContinuousOn (fun z : ℂ ↦ wirtingerDeriv G z 1) (ball 0 R'))
    (hG_bound : ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖G z‖ ≤ (4 / δ ^ 4) * (‖deriv f₁ z‖ + ‖deriv f₂ z‖))
    (hdG_bound : ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖wirtingerDeriv G z 1‖ ≤ (32 / δ ^ 6) * (‖deriv f₁ z‖ ^ 2 + ‖deriv f₂ z‖ ^ 2))
    (Q : Polynomial ℂ) (hQ0 : Q.eval 0 = 0) (hQ_roots : ∀ w ∈ Q.roots, ‖w‖ ≠ 1) :
    ‖∫ θ in (0 : ℝ)..(2 * π),
        b₀ (Complex.exp (θ * I)) * Q.eval (Complex.exp (θ * I))‖ ≤
      (10 : ℝ) ^ 13 / δ ^ 6 *
        ∫ θ in (0 : ℝ)..(2 * π), ‖Q.eval (Complex.exp (θ * I))‖ := by
  obtain ⟨R₁, hR₁, g₁, g₂, hg₁, hg₂, hQ_fac, hg₁_sq, hg₂_sq⟩ :=
    exists_poly_factor_on_ball Q hQ_roots
  let u : ℂ → ℂ := fun z ↦ b₀ z * Q.eval z
  have hQ_hol : Differentiable ℂ (fun z : ℂ ↦ Q.eval z) := Q.differentiable_aeval
  have hQ_cd : ContDiffOn ℝ 2 (fun z : ℂ ↦ Q.eval z) (ball 0 R') :=
    (((hQ_hol.differentiableOn.analyticOnNhd isOpen_univ).contDiffOn
      uniqueDiffOn_univ).of_le le_top |>.restrict_scalars ℝ).mono (subset_univ _)
  have hu_cd : ContDiffOn ℝ 2 u (ball 0 R') := hb₀_cd.mul hQ_cd
  have hgreen := integral_circle_sub_eq_polar_laplacian hR'1 hu_cd
  have hu0 : u 0 = 0 := by simp [u, hQ0]
  rw [hu0, smul_zero, sub_zero] at hgreen
  -- Compute `laplacianC u z` for `z ∈ ball 0 R'`.
  have hlap_u : ∀ z ∈ ball (0 : ℂ) R',
      laplacianC u z = 4 * (wirtingerDeriv G z 1 * Q.eval z +
        G z * deriv (fun w ↦ Q.eval w) z) := fun z hz ↦ by
    have hdbar_ev : (fun y ↦ conjWirtingerDeriv u y 1) =ᶠ[𝓝 z]
        fun y ↦ G y * Q.eval y := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      have hb_diff : DifferentiableAt ℝ b₀ y :=
        (hb₀_cd.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)
      have hq_diff : DifferentiableAt ℂ (fun w ↦ Q.eval w) y := hQ_hol y
      have hmul := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1)
        (conjWirtingerDeriv_fun_mul hb_diff (hq_diff.restrictScalars ℝ))
      simp only [add_apply, smul_apply, smul_eq_mul,
        hq_diff.conjWirtingerDeriv_eq_zero, zero_apply, mul_zero,
        zero_add, hb₀_dbar y hy] at hmul
      simpa only [u, mul_comm] using hmul
    rw [laplacianC_def, hdbar_ev.wirtingerDeriv_eq]
    have hGz : DifferentiableAt ℝ G z :=
      (hG_cd.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
    have hQz : DifferentiableAt ℂ (fun w ↦ Q.eval w) z := hQ_hol z
    rw [wirtingerDeriv_fun_mul_one hGz (hQz.restrictScalars ℝ),
      hQz.wirtingerDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]
  -- Pointwise norm bound on `laplacianC u z` for `z ∈ ball 0 1` using `Q = g₁ * g₂` and AM-GM.
  have hlap_norm : ∀ z ∈ ball (0 : ℂ) 1,
      ‖laplacianC u z‖ ≤
        (64 / δ ^ 6 + 8 / δ ^ 4) *
          (‖g₁ z‖ ^ 2 * ‖deriv f₁ z‖ ^ 2 + ‖g₁ z‖ ^ 2 * ‖deriv f₂ z‖ ^ 2 +
            ‖g₂ z‖ ^ 2 * ‖deriv f₁ z‖ ^ 2 + ‖g₂ z‖ ^ 2 * ‖deriv f₂ z‖ ^ 2) +
        (16 / δ ^ 4) * (‖deriv g₁ z‖ ^ 2 + ‖deriv g₂ z‖ ^ 2) := fun z hz ↦ by
    have hz_cl : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have hz_R' : z ∈ ball (0 : ℂ) R' := ball_subset_ball hR'1.le hz
    have hz_R₁ : z ∈ ball (0 : ℂ) R₁ := ball_subset_ball hR₁.le hz
    have hQ_eq : Q.eval z = g₁ z * g₂ z := hQ_fac z hz_R₁
    have hQ'_eq : deriv (fun w ↦ Q.eval w) z = deriv g₁ z * g₂ z + g₁ z * deriv g₂ z := by
      have hev : (fun w ↦ Q.eval w) =ᶠ[𝓝 z] fun w ↦ g₁ w * g₂ w := by
        filter_upwards [isOpen_ball.mem_nhds hz_R₁] with w hw
        exact hQ_fac w hw
      rw [hev.deriv_eq]
      exact deriv_mul (hg₁.differentiableAt (isOpen_ball.mem_nhds hz_R₁))
        (hg₂.differentiableAt (isOpen_ball.mem_nhds hz_R₁))
    rw [hlap_u z hz_R', norm_mul, norm_ofNat, hQ_eq, hQ'_eq]
    have h1 : ‖wirtingerDeriv G z 1 * (g₁ z * g₂ z) +
        G z * (deriv g₁ z * g₂ z + g₁ z * deriv g₂ z)‖ ≤
        ‖wirtingerDeriv G z 1‖ * (‖g₁ z‖ * ‖g₂ z‖) +
        ‖G z‖ * (‖deriv g₁ z‖ * ‖g₂ z‖ + ‖g₁ z‖ * ‖deriv g₂ z‖) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul]
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by rw [norm_mul, norm_mul]))
          (norm_nonneg _)
    have h2 := hdG_bound z hz_cl
    have h3 := hG_bound z hz_cl
    have ham0 : ‖g₁ z‖ * ‖g₂ z‖ ≤ (‖g₁ z‖ ^ 2 + ‖g₂ z‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖g₁ z‖ - ‖g₂ z‖)]
    have ham11 : ‖deriv f₁ z‖ * (‖deriv g₁ z‖ * ‖g₂ z‖) ≤
        (‖g₂ z‖ ^ 2 * ‖deriv f₁ z‖ ^ 2 + ‖deriv g₁ z‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖g₂ z‖ * ‖deriv f₁ z‖ - ‖deriv g₁ z‖)]
    have ham21 : ‖deriv f₂ z‖ * (‖deriv g₁ z‖ * ‖g₂ z‖) ≤
        (‖g₂ z‖ ^ 2 * ‖deriv f₂ z‖ ^ 2 + ‖deriv g₁ z‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖g₂ z‖ * ‖deriv f₂ z‖ - ‖deriv g₁ z‖)]
    have ham12 : ‖deriv f₁ z‖ * (‖g₁ z‖ * ‖deriv g₂ z‖) ≤
        (‖g₁ z‖ ^ 2 * ‖deriv f₁ z‖ ^ 2 + ‖deriv g₂ z‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖g₁ z‖ * ‖deriv f₁ z‖ - ‖deriv g₂ z‖)]
    have ham22 : ‖deriv f₂ z‖ * (‖g₁ z‖ * ‖deriv g₂ z‖) ≤
        (‖g₁ z‖ ^ 2 * ‖deriv f₂ z‖ ^ 2 + ‖deriv g₂ z‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖g₁ z‖ * ‖deriv f₂ z‖ - ‖deriv g₂ z‖)]
    have ht1 : ‖wirtingerDeriv G z 1‖ * (‖g₁ z‖ * ‖g₂ z‖) ≤
        (16 / δ ^ 6) * (‖g₁ z‖ ^ 2 * ‖deriv f₁ z‖ ^ 2 + ‖g₁ z‖ ^ 2 * ‖deriv f₂ z‖ ^ 2 +
          ‖g₂ z‖ ^ 2 * ‖deriv f₁ z‖ ^ 2 + ‖g₂ z‖ ^ 2 * ‖deriv f₂ z‖ ^ 2) :=
      (mul_le_mul h2 ham0 (by positivity) (by positivity)).trans_eq (by ring)
    have ht2 : ‖G z‖ * (‖deriv g₁ z‖ * ‖g₂ z‖ + ‖g₁ z‖ * ‖deriv g₂ z‖) ≤
        (2 / δ ^ 4) * (‖g₁ z‖ ^ 2 * ‖deriv f₁ z‖ ^ 2 + ‖g₁ z‖ ^ 2 * ‖deriv f₂ z‖ ^ 2 +
          ‖g₂ z‖ ^ 2 * ‖deriv f₁ z‖ ^ 2 + ‖g₂ z‖ ^ 2 * ‖deriv f₂ z‖ ^ 2) +
        (4 / δ ^ 4) * (‖deriv g₁ z‖ ^ 2 + ‖deriv g₂ z‖ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right h3
        (by positivity : 0 ≤ ‖deriv g₁ z‖ * ‖g₂ z‖ + ‖g₁ z‖ * ‖deriv g₂ z‖)
      rw [mul_assoc] at hmul
      have hpos4 : 0 ≤ 4 / δ ^ 4 := by positivity
      have hsum : (‖deriv f₁ z‖ + ‖deriv f₂ z‖) *
          (‖deriv g₁ z‖ * ‖g₂ z‖ + ‖g₁ z‖ * ‖deriv g₂ z‖) ≤
          (‖g₁ z‖ ^ 2 * ‖deriv f₁ z‖ ^ 2 + ‖g₁ z‖ ^ 2 * ‖deriv f₂ z‖ ^ 2 +
            ‖g₂ z‖ ^ 2 * ‖deriv f₁ z‖ ^ 2 + ‖g₂ z‖ ^ 2 * ‖deriv f₂ z‖ ^ 2) / 2 +
          (‖deriv g₁ z‖ ^ 2 + ‖deriv g₂ z‖ ^ 2) := by
        linarith
      exact hmul.trans ((mul_le_mul_of_nonneg_left hsum hpos4).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left (h1.trans (add_le_add ht1 ht2)) (by norm_num)).trans_eq
      (by ring)
  -- Continuity of `laplacianC u` on `ball 0 R'` for polar-to-ball conversion.
  have hcont_ball : ContinuousOn (laplacianC u) (ball 0 R') :=
    (continuousOn_const.mul ((hG'_cont.mul hQ_hol.continuous.continuousOn).add
      (hG_cd.continuousOn.mul (hQ_hol.deriv.continuous.continuousOn)))).congr
      fun z hz ↦ hlap_u z hz
  have hlap_cont : ContinuousOn (fun z : ℂ ↦ ‖laplacianC u z‖) (closedBall 0 1) :=
    (hcont_ball.mono (closedBall_subset_ball hR'1)).norm
  -- Bound the norm of the LHS by the polar integral of `‖laplacianC u‖`.
  have hnorm_le_polar :
      ‖∫ θ in (0 : ℝ)..(2 * π), u (Complex.exp (θ * I))‖ ≤
        ∫ r in (0 : ℝ)..1, (-(r * Real.log r)) *
          ∫ θ in (0 : ℝ)..(2 * π), ‖laplacianC u (r • Complex.exp (θ * I))‖ := by
    have hmap_ball : ∀ p ∈ Ioo (-R') R' ×ˢ [[(0 : ℝ), 2 * π]],
        p.1 • Complex.exp (p.2 * I) ∈ ball (0 : ℂ) R' := fun p hp ↦ by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact abs_lt.mpr hp.1
    rw [hgreen]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun r hr ↦ ?_
    · have hcd0 : ContDiffOn ℝ 0 (fun r : ℝ ↦
          ∫ θ in (0 : ℝ)..(2 * π), laplacianC u (r • Complex.exp (θ * I))) (Ioo (-R') R') :=
        (contDiffOn_zero.mpr (hcont_ball.comp (by fun_prop) hmap_ball)).parametric_intervalIntegral
          isOpen_Ioo
      have hL_cont : ContinuousOn (fun r : ℝ ↦
          ∫ θ in (0 : ℝ)..(2 * π), laplacianC u (r • Complex.exp (θ * I))) (Icc 0 1) :=
        (contDiffOn_zero.mp hcd0).mono fun r hr ↦ ⟨by linarith [hr.1], hr.2.trans_lt hR'1⟩
      exact ((Real.continuous_mul_log.neg.continuousOn).smul hL_cont).norm.intervalIntegrable_of_Icc
        zero_le_one
    · have hcd0 : ContDiffOn ℝ 0 (fun r : ℝ ↦
          ∫ θ in (0 : ℝ)..(2 * π), ‖laplacianC u (r • Complex.exp (θ * I))‖) (Ioo (-R') R') :=
        (contDiffOn_zero.mpr
          (hcont_ball.norm.comp (by fun_prop) hmap_ball)).parametric_intervalIntegral isOpen_Ioo
      have hcont : ContinuousOn (fun r : ℝ ↦ (-(r * Real.log r)) *
          ∫ θ in (0 : ℝ)..(2 * π), ‖laplacianC u (r • Complex.exp (θ * I))‖) (Icc 0 1) :=
        (Real.continuous_mul_log.neg.continuousOn).mul
          ((contDiffOn_zero.mp hcd0).mono fun r hr ↦ ⟨by linarith [hr.1], hr.2.trans_lt hR'1⟩)
      exact hcont.intervalIntegrable_of_Icc zero_le_one
    · have hnn_log : 0 ≤ -(r * Real.log r) :=
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr.1 (Real.log_nonpos hr.1 hr.2))
      rw [norm_smul, Real.norm_of_nonneg hnn_log]
      exact mul_le_mul_of_nonneg_left
        (intervalIntegral.norm_integral_le_integral_norm (by positivity)) hnn_log
  -- Pass to `ENNReal`, apply Section 1 Carleson embedding and Littlewood–Paley.
  set I_Q : ℝ := ∫ θ in (0 : ℝ)..(2 * π), ‖Q.eval (Complex.exp (θ * I))‖
  have hI_Q_nn : 0 ≤ I_Q :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ norm_nonneg _
  have hg₁_int : ∫ θ in (0 : ℝ)..(2 * π), ‖g₁ (Complex.exp (θ * I))‖ ^ 2 = I_Q :=
    intervalIntegral.integral_congr fun θ _ ↦ hg₁_sq θ
  have hg₂_int : ∫ θ in (0 : ℝ)..(2 * π), ‖g₂ (Complex.exp (θ * I))‖ ^ 2 = I_Q :=
    intervalIntegral.integral_congr fun θ _ ↦ hg₂_sq θ
  have hRmin : 1 < min R R₁ := lt_min hR hR₁
  have hc11 := lintegral_ball_norm_sq_mul_norm_deriv_sq_mul_neg_log_le hRmin
    (hf₁.mono (ball_subset_ball (min_le_left _ _))) hf₁_le
    (hg₁.mono (ball_subset_ball (min_le_right _ _)))
  have hc12 := lintegral_ball_norm_sq_mul_norm_deriv_sq_mul_neg_log_le hRmin
    (hf₂.mono (ball_subset_ball (min_le_left _ _))) hf₂_le
    (hg₁.mono (ball_subset_ball (min_le_right _ _)))
  have hc21 := lintegral_ball_norm_sq_mul_norm_deriv_sq_mul_neg_log_le hRmin
    (hf₁.mono (ball_subset_ball (min_le_left _ _))) hf₁_le
    (hg₂.mono (ball_subset_ball (min_le_right _ _)))
  have hc22 := lintegral_ball_norm_sq_mul_norm_deriv_sq_mul_neg_log_le hRmin
    (hf₂.mono (ball_subset_ball (min_le_left _ _))) hf₂_le
    (hg₂.mono (ball_subset_ball (min_le_right _ _)))
  have hlp1 := lintegral_ball_norm_deriv_sq_mul_neg_log_le hR₁ hg₁
  have hlp2 := lintegral_ball_norm_deriv_sq_mul_neg_log_le hR₁ hg₂
  rw [hg₁_int] at hc11 hc12 hlp1
  rw [hg₂_int] at hc21 hc22 hlp2
  set cA : ℝ := 64 / δ ^ 6 + 8 / δ ^ 4
  set cB : ℝ := 16 / δ ^ 4
  have hcA_nn : 0 ≤ cA := by positivity
  have hcB_nn : 0 ≤ cB := by positivity
  have hm_g1 : AEMeasurable (fun z : ℂ ↦ ‖g₁ z‖) (volume.restrict (ball 0 1)) :=
    (hg₁.continuousOn.mono (ball_subset_ball hR₁.le)).norm.aemeasurable measurableSet_ball
  have hm_g2 : AEMeasurable (fun z : ℂ ↦ ‖g₂ z‖) (volume.restrict (ball 0 1)) :=
    (hg₂.continuousOn.mono (ball_subset_ball hR₁.le)).norm.aemeasurable measurableSet_ball
  have hm_log : AEMeasurable (fun z : ℂ ↦ -Real.log ‖z‖) (volume.restrict (ball 0 1)) :=
    (Real.measurable_log.comp measurable_norm).neg.aemeasurable
  have hm_f1' : AEMeasurable (fun z : ℂ ↦ ‖deriv f₁ z‖) (volume.restrict (ball 0 1)) :=
    (measurable_deriv f₁).norm.aemeasurable
  have hm_f2' : AEMeasurable (fun z : ℂ ↦ ‖deriv f₂ z‖) (volume.restrict (ball 0 1)) :=
    (measurable_deriv f₂).norm.aemeasurable
  have hm_g1' : AEMeasurable (fun z : ℂ ↦ ‖deriv g₁ z‖) (volume.restrict (ball 0 1)) :=
    (measurable_deriv g₁).norm.aemeasurable
  have hm_g2' : AEMeasurable (fun z : ℂ ↦ ‖deriv g₂ z‖) (volume.restrict (ball 0 1)) :=
    (measurable_deriv g₂).norm.aemeasurable
  have hm11 : AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal
      (‖g₁ z‖ ^ 2 * (‖deriv f₁ z‖ ^ 2 * (-Real.log ‖z‖)))) (volume.restrict (ball 0 1)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((hm_g1.pow_const 2).mul ((hm_f1'.pow_const 2).mul hm_log))
  have hm12 : AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal
      (‖g₁ z‖ ^ 2 * (‖deriv f₂ z‖ ^ 2 * (-Real.log ‖z‖)))) (volume.restrict (ball 0 1)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((hm_g1.pow_const 2).mul ((hm_f2'.pow_const 2).mul hm_log))
  have hm21 : AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal
      (‖g₂ z‖ ^ 2 * (‖deriv f₁ z‖ ^ 2 * (-Real.log ‖z‖)))) (volume.restrict (ball 0 1)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((hm_g2.pow_const 2).mul ((hm_f1'.pow_const 2).mul hm_log))
  have hm22 : AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal
      (‖g₂ z‖ ^ 2 * (‖deriv f₂ z‖ ^ 2 * (-Real.log ‖z‖)))) (volume.restrict (ball 0 1)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((hm_g2.pow_const 2).mul ((hm_f2'.pow_const 2).mul hm_log))
  have hmg1' : AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal
      (‖deriv g₁ z‖ ^ 2 * (-Real.log ‖z‖))) (volume.restrict (ball 0 1)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((hm_g1'.pow_const 2).mul hm_log)
  have hmg2' : AEMeasurable (fun z : ℂ ↦ ENNReal.ofReal
      (‖deriv g₂ z‖ ^ 2 * (-Real.log ‖z‖))) (volume.restrict (ball 0 1)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable ((hm_g2'.pow_const 2).mul hm_log)
  have hconst_le : cA * (4 * (10 : ℝ) ^ 10) + cB * (1 / 2) ≤ (10 : ℝ) ^ 13 / δ ^ 6 := by
    have hδ2 : δ ^ 2 ≤ 4 := by nlinarith
    have hinv4 : 1 / δ ^ 4 ≤ 4 * (1 / δ ^ 6) := by
      have h : 1 / δ ^ 4 ≤ 4 / δ ^ 6 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos hδ 4]
      linarith [h, show 4 / δ ^ 6 = 4 * (1 / δ ^ 6) by ring]
    dsimp only [cA, cB]
    have h64 : 64 / δ ^ 6 = 64 * (1 / δ ^ 6) := by ring
    have h8 : 8 / δ ^ 4 = 8 * (1 / δ ^ 4) := by ring
    have h16 : 16 / δ ^ 4 = 16 * (1 / δ ^ 4) := by ring
    have h13 : (10 : ℝ) ^ 13 / δ ^ 6 = (10 : ℝ) ^ 13 * (1 / δ ^ 6) := by ring
    have hpos6 : 0 < 1 / δ ^ 6 := by positivity
    linarith
  have h10_nn : (0 : ℝ) ≤ (10 : ℝ) ^ 10 * I_Q := mul_nonneg (by positivity) hI_Q_nn
  have hI4_nn : 0 ≤ I_Q / 4 := div_nonneg hI_Q_nn (by norm_num)
  have hsum4_eq : ENNReal.ofReal ((10 : ℝ) ^ 10) * ENNReal.ofReal I_Q +
      ENNReal.ofReal ((10 : ℝ) ^ 10) * ENNReal.ofReal I_Q +
      ENNReal.ofReal ((10 : ℝ) ^ 10) * ENNReal.ofReal I_Q +
      ENNReal.ofReal ((10 : ℝ) ^ 10) * ENNReal.ofReal I_Q =
      ENNReal.ofReal (4 * (10 : ℝ) ^ 10 * I_Q) := by
    rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 10 ^ 10),
      ← ENNReal.ofReal_add h10_nn h10_nn,
      ← ENNReal.ofReal_add (add_nonneg h10_nn h10_nn) h10_nn,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg h10_nn h10_nn) h10_nn) h10_nn]
    congr 1; ring
  have hsum2_eq : ENNReal.ofReal (I_Q / 4) + ENNReal.ofReal (I_Q / 4) =
      ENNReal.ofReal ((1 / 2 : ℝ) * I_Q) := by
    rw [← ENNReal.ofReal_add hI4_nn hI4_nn]
    congr 1; ring
  have henn : ENNReal.ofReal ‖∫ θ in (0 : ℝ)..(2 * π), u (Complex.exp (θ * I))‖ ≤
      ENNReal.ofReal ((10 : ℝ) ^ 13 / δ ^ 6 * I_Q) := by
    calc ENNReal.ofReal ‖∫ θ in (0 : ℝ)..(2 * π), u (Complex.exp (θ * I))‖
        ≤ ENNReal.ofReal (∫ r in (0 : ℝ)..1, (-(r * Real.log r)) *
            ∫ θ in (0 : ℝ)..(2 * π), ‖laplacianC u (r • Complex.exp (θ * I))‖) :=
          ENNReal.ofReal_le_ofReal hnorm_le_polar
      _ = ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (‖laplacianC u z‖ * (-Real.log ‖z‖)) :=
          ofReal_polar_neg_log_eq_lintegral_ball hlap_cont fun _ _ ↦ norm_nonneg _
      _ ≤ ∫⁻ z in ball (0 : ℂ) 1,
            (ENNReal.ofReal cA *
              (ENNReal.ofReal (‖g₁ z‖ ^ 2 * (‖deriv f₁ z‖ ^ 2 * (-Real.log ‖z‖))) +
               ENNReal.ofReal (‖g₁ z‖ ^ 2 * (‖deriv f₂ z‖ ^ 2 * (-Real.log ‖z‖))) +
               ENNReal.ofReal (‖g₂ z‖ ^ 2 * (‖deriv f₁ z‖ ^ 2 * (-Real.log ‖z‖))) +
               ENNReal.ofReal (‖g₂ z‖ ^ 2 * (‖deriv f₂ z‖ ^ 2 * (-Real.log ‖z‖)))) +
             ENNReal.ofReal cB *
              (ENNReal.ofReal (‖deriv g₁ z‖ ^ 2 * (-Real.log ‖z‖)) +
               ENNReal.ofReal (‖deriv g₂ z‖ ^ 2 * (-Real.log ‖z‖)))) := by
          refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun z hz ↦ ?_)
          have hlog_nn : 0 ≤ -Real.log ‖z‖ :=
            neg_nonneg.mpr (Real.log_nonpos (norm_nonneg z) (mem_ball_zero_iff.mp hz).le)
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hcA_nn,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul hcB_nn,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpt := mul_le_mul_of_nonneg_right (hlap_norm z hz) hlog_nn
          linarith
      _ = ENNReal.ofReal cA *
            ((∫⁻ z in ball (0 : ℂ) 1,
                ENNReal.ofReal (‖g₁ z‖ ^ 2 * (‖deriv f₁ z‖ ^ 2 * (-Real.log ‖z‖)))) +
             (∫⁻ z in ball (0 : ℂ) 1,
                ENNReal.ofReal (‖g₁ z‖ ^ 2 * (‖deriv f₂ z‖ ^ 2 * (-Real.log ‖z‖)))) +
             (∫⁻ z in ball (0 : ℂ) 1,
                ENNReal.ofReal (‖g₂ z‖ ^ 2 * (‖deriv f₁ z‖ ^ 2 * (-Real.log ‖z‖)))) +
             (∫⁻ z in ball (0 : ℂ) 1,
                ENNReal.ofReal (‖g₂ z‖ ^ 2 * (‖deriv f₂ z‖ ^ 2 * (-Real.log ‖z‖))))) +
          ENNReal.ofReal cB *
            ((∫⁻ z in ball (0 : ℂ) 1,
                ENNReal.ofReal (‖deriv g₁ z‖ ^ 2 * (-Real.log ‖z‖))) +
             (∫⁻ z in ball (0 : ℂ) 1,
                ENNReal.ofReal (‖deriv g₂ z‖ ^ 2 * (-Real.log ‖z‖)))) :=
          lintegral_wolff_majorant hm11 hm12 hm21 hm22 hmg1' hmg2'
      _ ≤ ENNReal.ofReal cA *
            (ENNReal.ofReal ((10 : ℝ) ^ 10) * ENNReal.ofReal I_Q +
             ENNReal.ofReal ((10 : ℝ) ^ 10) * ENNReal.ofReal I_Q +
             ENNReal.ofReal ((10 : ℝ) ^ 10) * ENNReal.ofReal I_Q +
             ENNReal.ofReal ((10 : ℝ) ^ 10) * ENNReal.ofReal I_Q) +
          ENNReal.ofReal cB *
            (ENNReal.ofReal (I_Q / 4) + ENNReal.ofReal (I_Q / 4)) :=
          add_le_add
            (mul_le_mul_right (add_le_add (add_le_add (add_le_add hc11 hc12) hc21) hc22) _)
            (mul_le_mul_right (add_le_add hlp1 hlp2) _)
      _ = ENNReal.ofReal ((cA * (4 * (10 : ℝ) ^ 10) + cB * (1 / 2)) * I_Q) := by
          rw [hsum4_eq, hsum2_eq, ← ENNReal.ofReal_mul hcA_nn, ← ENNReal.ofReal_mul hcB_nn,
            ← ENNReal.ofReal_add (mul_nonneg hcA_nn (by positivity))
              (mul_nonneg hcB_nn (by positivity))]
          congr 1; ring
      _ ≤ ENNReal.ofReal ((10 : ℝ) ^ 13 / δ ^ 6 * I_Q) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hconst_le hI_Q_nn)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henn

/-- Step 5 of Wolff's $H^1$-duality estimate: remove the no-unit-circle-root assumption on `P`
by radial contraction `z ↦ r_n * z` (`r_n → 1⁻`) and dominated convergence. -/
theorem wolff_pairing_bound_of_poly {b₀ : ℂ → ℂ} {C : ℝ}
    (hb₀_cont : ContinuousOn b₀ (closedBall 0 1))
    (hQ_bound : ∀ Q : Polynomial ℂ, Q.eval 0 = 0 → (∀ w ∈ Q.roots, ‖w‖ ≠ 1) →
      ‖∫ θ in (0 : ℝ)..(2 * π),
          b₀ (Complex.exp (θ * I)) * Q.eval (Complex.exp (θ * I))‖ ≤
        C * ∫ θ in (0 : ℝ)..(2 * π), ‖Q.eval (Complex.exp (θ * I))‖)
    (P : Polynomial ℂ) (hP0 : P.eval 0 = 0) :
    ‖∫ θ in (0 : ℝ)..(2 * π),
        b₀ (Complex.exp (θ * I)) * P.eval (Complex.exp (θ * I))‖ ≤
      C * ∫ θ in (0 : ℝ)..(2 * π), ‖P.eval (Complex.exp (θ * I))‖ := by
  by_cases hP_zero : P = 0
  · simp [hP_zero]
  · let S : Finset ℝ := P.roots.toFinset.image norm
    have hr_exists : ∀ n : ℕ, ∃ r : ℝ,
        r ∈ Ioo (1 - 1 / ((n : ℝ) + 2)) 1 ∧ r ∉ (S : Set ℝ) := fun n ↦ by
      have hinf : (Ioo (1 - 1 / ((n : ℝ) + 2)) 1).Infinite :=
        Set.Ioo_infinite (by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith)
      exact (hinf.sdiff S.finite_toSet).nonempty
    choose r hr_mem hr_not using hr_exists
    have hr_lim : Tendsto r atTop (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) (h := fun _ ↦ (1 : ℝ)) ?_ tendsto_const_nhds
        (fun n ↦ (hr_mem n).1.le) (fun n ↦ (hr_mem n).2.le)
      have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have hcomp : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
        refine hcomp.congr fun n ↦ ?_
        push_cast
        ring_nf
      simpa using tendsto_const_nhds.sub h0
    have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      linarith [(hr_mem n).1]
    have hstep : ∀ n : ℕ,
        ‖∫ θ in (0 : ℝ)..(2 * π),
            b₀ (Complex.exp (θ * I)) * P.eval ((r n : ℂ) * Complex.exp (θ * I))‖ ≤
          C * ∫ θ in (0 : ℝ)..(2 * π), ‖P.eval ((r n : ℂ) * Complex.exp (θ * I))‖ := fun n ↦ by
      let Q : Polynomial ℂ := P.comp (Polynomial.C ((r n : ℝ) : ℂ) * Polynomial.X)
      have hQ_eval : ∀ z : ℂ, Q.eval z = P.eval ((r n : ℂ) * z) := fun z ↦ by
        simp [Q, Polynomial.eval_comp]
      have hQ0 : Q.eval 0 = 0 := by rw [hQ_eval, mul_zero, hP0]
      have hQ_roots : ∀ w ∈ Q.roots, ‖w‖ ≠ 1 := fun w hw hnorm1 ↦ by
        have hQ_ne : Q ≠ 0 := fun h0 ↦ by
          have hP_eq : ∀ z : ℂ, P.eval z = 0 := fun z ↦ by
            have := hQ_eval (((r n : ℝ) : ℂ)⁻¹ * z)
            rw [h0, Polynomial.eval_zero, ← mul_assoc,
              mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hr_pos n).ne'), one_mul] at this
            exact this.symm
          exact hP_zero (Polynomial.funext fun z ↦ by simp [hP_eq z])
        have hroot : P.eval ((r n : ℂ) * w) = 0 := by
          rw [← hQ_eval w]
          exact (Polynomial.mem_roots hQ_ne).mp hw
        have hmemP : (r n : ℂ) * w ∈ P.roots := (Polynomial.mem_roots hP_zero).mpr hroot
        have hmemS : ‖(r n : ℂ) * w‖ ∈ (S : Set ℝ) := by
          simp only [S, Finset.coe_image, mem_image, Finset.mem_coe, Multiset.mem_toFinset]
          exact ⟨(r n : ℂ) * w, hmemP, rfl⟩
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le, hnorm1,
          mul_one] at hmemS
        exact hr_not n hmemS
      simpa only [hQ_eval] using hQ_bound Q hQ0 hQ_roots
    obtain ⟨Mb, hMb⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hb₀_cont
    obtain ⟨MP, hMP⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      P.continuous_aeval.continuousOn
    have hMb_nn : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0 (mem_closedBall_self zero_le_one))
    have hmem_cl : ∀ (n : ℕ) (θ : ℝ), (r n : ℂ) * Complex.exp (θ * I) ∈ closedBall (0 : ℂ) 1 :=
      fun n θ ↦ by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hr_pos n).le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (hr_mem n).2.le
    have hlhs_lim : Tendsto (fun n : ℕ ↦
        ‖∫ θ in (0 : ℝ)..(2 * π),
            b₀ (Complex.exp (θ * I)) * P.eval ((r n : ℂ) * Complex.exp (θ * I))‖)
        atTop (𝓝 ‖∫ θ in (0 : ℝ)..(2 * π),
            b₀ (Complex.exp (θ * I)) * P.eval (Complex.exp (θ * I))‖) := by
      refine Tendsto.norm ?_
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ Mb * MP) ?_ ?_ intervalIntegrable_const ?_
      · refine Eventually.of_forall fun n ↦ ?_
        have hcont : Continuous (fun θ : ℝ ↦
            b₀ (Complex.exp (θ * I)) * P.eval ((r n : ℂ) * Complex.exp (θ * I))) :=
          (hb₀_cont.comp_continuous (by fun_prop) fun θ ↦ by simp).mul
            (P.continuous_aeval.comp (by fun_prop))
        exact hcont.aestronglyMeasurable
      · refine Eventually.of_forall fun n ↦ ae_of_all _ fun θ _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul (hMb _ (by simp)) (hMP _ (hmem_cl n θ)) (norm_nonneg _) hMb_nn
      · refine ae_of_all _ fun θ _ ↦ ?_
        have hmul_lim : Tendsto (fun n : ℕ ↦ (r n : ℂ) * Complex.exp (θ * I)) atTop
            (𝓝 (Complex.exp (θ * I))) := by
          simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hr_lim).mul_const
            (Complex.exp (θ * I))
        exact tendsto_const_nhds.mul (P.continuous_aeval.continuousAt.tendsto.comp hmul_lim)
    have hrhs_lim : Tendsto (fun n : ℕ ↦
        C * ∫ θ in (0 : ℝ)..(2 * π), ‖P.eval ((r n : ℂ) * Complex.exp (θ * I))‖)
        atTop (𝓝 (C * ∫ θ in (0 : ℝ)..(2 * π), ‖P.eval (Complex.exp (θ * I))‖)) := by
      refine Tendsto.const_mul _ ?_
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ MP) ?_ ?_ intervalIntegrable_const ?_
      · refine Eventually.of_forall fun n ↦ ?_
        exact ((P.continuous_aeval.comp (by fun_prop)).norm).aestronglyMeasurable
      · refine Eventually.of_forall fun n ↦ ae_of_all _ fun θ _ ↦ ?_
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hMP _ (hmem_cl n θ)
      · refine ae_of_all _ fun θ _ ↦ ?_
        have hmul_lim : Tendsto (fun n : ℕ ↦ (r n : ℂ) * Complex.exp (θ * I)) atTop
            (𝓝 (Complex.exp (θ * I))) := by
          simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hr_lim).mul_const
            (Complex.exp (θ * I))
        exact (P.continuous_aeval.continuousAt.tendsto.comp hmul_lim).norm
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall hstep)

/-- **Wolff's $H^1$-duality estimate**: for holomorphic `f₁, f₂` on `ball 0 R` (`1 < R`) with
`‖f₁‖, ‖f₂‖ ≤ 1` and `δ ≤ ‖f₁‖ + ‖f₂‖` on `closedBall 0 1`, there exist `1 < R' ≤ R` (on which
`δ^2 / 4 < ‖f₁‖^2 + ‖f₂‖^2`) and a `C²` solution `b₀` on `ball 0 R'` of
`\bar∂ b₀ = (conj f₁ * conj f₂' - conj f₂ * conj f₁') / (|f₁|^2 + |f₂|^2)^2`
satisfying `‖∫_0^{2π} b₀(e^{iθ}) P(e^{iθ}) dθ‖ ≤ (10^13 / δ^6) * ∫_0^{2π} ‖P(e^{iθ})‖ dθ`
for every polynomial `P` with `P.eval 0 = 0`. -/
theorem exists_dolbeault_wolff_pairing_le {f₁ f₂ : ℂ → ℂ} {R δ : ℝ}
    (hR : 1 < R) (hδ : 0 < δ)
    (hf₁ : DifferentiableOn ℂ f₁ (ball 0 R)) (hf₂ : DifferentiableOn ℂ f₂ (ball 0 R))
    (hf₁_le : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f₁ z‖ ≤ 1)
    (hf₂_le : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f₂ z‖ ≤ 1)
    (hlow : ∀ z ∈ closedBall (0 : ℂ) 1, δ ≤ ‖f₁ z‖ + ‖f₂ z‖) :
    ∃ R' : ℝ, 1 < R' ∧ R' ≤ R ∧
      (∀ z ∈ ball (0 : ℂ) R', δ ^ 2 / 4 < ‖f₁ z‖ ^ 2 + ‖f₂ z‖ ^ 2) ∧
      ∃ b₀ : ℂ → ℂ, ContDiffOn ℝ 2 b₀ (ball 0 R') ∧
        (∀ z ∈ ball (0 : ℂ) R', conjWirtingerDeriv b₀ z 1 =
          (conj (f₁ z) * conj (deriv f₂ z) - conj (f₂ z) * conj (deriv f₁ z)) /
            (f₁ z * conj (f₁ z) + f₂ z * conj (f₂ z)) ^ 2) ∧
        (∀ P : Polynomial ℂ, P.eval 0 = 0 →
          ‖∫ θ in (0 : ℝ)..(2 * π),
              b₀ (Complex.exp (θ * I)) * P.eval (Complex.exp (θ * I))‖ ≤
            (10 : ℝ) ^ 13 / δ ^ 6 *
              ∫ θ in (0 : ℝ)..(2 * π), ‖P.eval (Complex.exp (θ * I))‖) := by
  -- Step 1: Shrink `R` to `R' ∈ (1, R]` so that `‖f₁ z‖^2 + ‖f₂ z‖^2 > δ^2 / 4` on `ball 0 R'`.
  have hδ_le2 : δ ≤ 2 := by
    have h0 := hlow 0 (mem_closedBall_self zero_le_one)
    have h1 := hf₁_le 0 (mem_closedBall_self zero_le_one)
    have h2 := hf₂_le 0 (mem_closedBall_self zero_le_one)
    linarith
  have hsq_low_cl : ∀ z ∈ closedBall (0 : ℂ) 1, δ ^ 2 / 2 ≤ ‖f₁ z‖ ^ 2 + ‖f₂ z‖ ^ 2 :=
    fun z hz ↦ by
      have h := hlow z hz
      nlinarith [sq_nonneg (‖f₁ z‖ - ‖f₂ z‖), norm_nonneg (f₁ z), norm_nonneg (f₂ z)]
  let U : Set ℂ := ball (0 : ℂ) R ∩ {z : ℂ | δ ^ 2 / 4 < ‖f₁ z‖ ^ 2 + ‖f₂ z‖ ^ 2}
  have hU_open : IsOpen U := by
    have hcont : ContinuousOn (fun z : ℂ ↦ ‖f₁ z‖ ^ 2 + ‖f₂ z‖ ^ 2) (ball 0 R) :=
      (hf₁.continuousOn.norm.pow 2).add (hf₂.continuousOn.norm.pow 2)
    exact hcont.isOpen_inter_preimage isOpen_ball (isOpen_Ioi (a := δ ^ 2 / 4))
  have hcl_sub : closedBall (0 : ℂ) 1 ⊆ U := fun z hz ↦ by
    refine ⟨closedBall_subset_ball hR hz, ?_⟩
    change δ ^ 2 / 4 < ‖f₁ z‖ ^ 2 + ‖f₂ z‖ ^ 2
    have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
    linarith [hsq_low_cl z hz]
  obtain ⟨ε, hε, hthick⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hU_open hcl_sub
  let R' : ℝ := min R (1 + ε)
  have hR'1 : 1 < R' := lt_min hR (by linarith)
  have hR'R : R' ≤ R := min_le_left _ _
  have hR'_sub : ball (0 : ℂ) R' ⊆ U := fun z hz ↦ by
    refine hthick ?_
    rw [Metric.mem_thickening_iff]
    by_cases hz1 : ‖z‖ ≤ 1
    · exact ⟨z, mem_closedBall_zero_iff.mpr hz1, by simpa using hε⟩
    · push Not at hz1
      have hz_pos : 0 < ‖z‖ := by linarith
      refine ⟨(‖z‖⁻¹ : ℝ) • z, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
          inv_mul_cancel₀ hz_pos.ne']
      · rw [dist_eq_norm, show z - (‖z‖⁻¹ : ℝ) • z = (1 - ‖z‖⁻¹ : ℝ) • z by
            rw [sub_smul, one_smul],
          norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hz1.le)),
          sub_mul, one_mul, inv_mul_cancel₀ hz_pos.ne']
        have hzlt : ‖z‖ < 1 + ε := (mem_ball_zero_iff.mp hz).trans_le (min_le_right _ _)
        linarith
  have hlow_R' : ∀ z ∈ ball (0 : ℂ) R', δ ^ 2 / 4 < ‖f₁ z‖ ^ 2 + ‖f₂ z‖ ^ 2 := fun z hz ↦
    (hR'_sub hz).2
  -- Step 2: Construct `D` and `G` on `ball 0 R'` and solve `\bar∂ b₀ = G` via Dolbeault's lemma.
  let D : ℂ → ℂ := fun z ↦ f₁ z * conj (f₁ z) + f₂ z * conj (f₂ z)
  let N : ℂ → ℂ := fun z ↦ conj (f₁ z) * conj (deriv f₂ z) - conj (f₂ z) * conj (deriv f₁ z)
  let G : ℂ → ℂ := fun z ↦ N z / D z ^ 2
  have hD_eq : ∀ z : ℂ, D z = ((‖f₁ z‖ ^ 2 + ‖f₂ z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    dsimp only [D]
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hD_ne : ∀ z ∈ ball (0 : ℂ) R', D z ≠ 0 := fun z hz ↦ by
    rw [hD_eq z]
    exact Complex.ofReal_ne_zero.mpr (by nlinarith [hlow_R' z hz])
  have hf₁_R' : DifferentiableOn ℂ f₁ (ball 0 R') := hf₁.mono (ball_subset_ball hR'R)
  have hf₂_R' : DifferentiableOn ℂ f₂ (ball 0 R') := hf₂.mono (ball_subset_ball hR'R)
  have hf₁_cd : ContDiffOn ℝ 2 f₁ (ball 0 R') :=
    (((hf₁_R'.analyticOnNhd isOpen_ball).contDiffOn
      isOpen_ball.uniqueDiffOn).of_le le_top).restrict_scalars ℝ
  have hf₂_cd : ContDiffOn ℝ 2 f₂ (ball 0 R') :=
    (((hf₂_R'.analyticOnNhd isOpen_ball).contDiffOn
      isOpen_ball.uniqueDiffOn).of_le le_top).restrict_scalars ℝ
  have hf₁'_cd : ContDiffOn ℝ 2 (deriv f₁) (ball 0 R') :=
    ((((hf₁_R'.deriv isOpen_ball).analyticOnNhd isOpen_ball).contDiffOn
      isOpen_ball.uniqueDiffOn).of_le le_top).restrict_scalars ℝ
  have hf₂'_cd : ContDiffOn ℝ 2 (deriv f₂) (ball 0 R') :=
    ((((hf₂_R'.deriv isOpen_ball).analyticOnNhd isOpen_ball).contDiffOn
      isOpen_ball.uniqueDiffOn).of_le le_top).restrict_scalars ℝ
  have hD_cd : ContDiffOn ℝ 2 D (ball 0 R') :=
    (hf₁_cd.mul (Complex.conjCLE.contDiff.comp_contDiffOn hf₁_cd)).add
      (hf₂_cd.mul (Complex.conjCLE.contDiff.comp_contDiffOn hf₂_cd))
  have hN_cd : ContDiffOn ℝ 2 N (ball 0 R') :=
    ((Complex.conjCLE.contDiff.comp_contDiffOn hf₁_cd).mul
        (Complex.conjCLE.contDiff.comp_contDiffOn hf₂'_cd)).sub
      ((Complex.conjCLE.contDiff.comp_contDiffOn hf₂_cd).mul
        (Complex.conjCLE.contDiff.comp_contDiffOn hf₁'_cd))
  have hG_cd : ContDiffOn ℝ 2 G (ball 0 R') := by
    have hG_eq : G = fun z ↦ N z * (D z ^ 2)⁻¹ := by
      ext z; exact div_eq_mul_inv (N z) (D z ^ 2)
    rw [hG_eq]
    exact hN_cd.mul ((hD_cd.pow 2).inv fun z hz ↦ pow_ne_zero 2 (hD_ne z hz))
  obtain ⟨b₀, hb₀_cd, hb₀_dbar⟩ :=
    TauCeti.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq_of_ball (n := 2) (by norm_num) hG_cd
  -- Step 3: Exact formula for `∂G` and pointwise bounds on `G` and `∂G` on `closedBall 0 1`.
  have hdD : ∀ z ∈ ball (0 : ℂ) R',
      wirtingerDeriv D z 1 = deriv f₁ z * conj (f₁ z) + deriv f₂ z * conj (f₂ z) := fun z hz ↦ by
    have h1 : DifferentiableAt ℂ f₁ z := hf₁_R'.differentiableAt (isOpen_ball.mem_nhds hz)
    have h2 : DifferentiableAt ℂ f₂ z := hf₂_R'.differentiableAt (isOpen_ball.mem_nhds hz)
    have hc1 : DifferentiableAt ℝ (fun w ↦ conj (f₁ w)) z :=
      Complex.conjCLE.differentiableAt.comp z (h1.restrictScalars ℝ)
    have hc2 : DifferentiableAt ℝ (fun w ↦ conj (f₂ w)) z :=
      Complex.conjCLE.differentiableAt.comp z (h2.restrictScalars ℝ)
    have hm1 : DifferentiableAt ℝ (fun w ↦ f₁ w * conj (f₁ w)) z :=
      (h1.restrictScalars ℝ).mul hc1
    have hm2 : DifferentiableAt ℝ (fun w ↦ f₂ w * conj (f₂ w)) z :=
      (h2.restrictScalars ℝ).mul hc2
    have hadd := congrArg (fun L : ℂ →L[ℂ] ℂ ↦ L 1) (wirtingerDeriv_add hm1 hm2)
    have hDeq : D = (fun w ↦ f₁ w * conj (f₁ w)) + (fun w ↦ f₂ w * conj (f₂ w)) := rfl
    rw [hDeq, hadd]
    simp only [add_apply,
      wirtingerDeriv_fun_mul_one (h1.restrictScalars ℝ) hc1,
      wirtingerDeriv_fun_mul_one (h2.restrictScalars ℝ) hc2,
      wirtingerDeriv_conj_comp_eq_zero h1, wirtingerDeriv_conj_comp_eq_zero h2,
      h1.wirtingerDeriv_eq_fderiv, h2.wirtingerDeriv_eq_fderiv,
      fderiv_apply_one_eq_deriv, mul_zero, add_zero]
  have hdN : ∀ z ∈ ball (0 : ℂ) R', wirtingerDeriv N z 1 = 0 := fun z hz ↦ by
    have hhol : DifferentiableAt ℂ (fun w ↦ f₁ w * deriv f₂ w - f₂ w * deriv f₁ w) z := by
      have h1 := hf₁_R'.differentiableAt (isOpen_ball.mem_nhds hz)
      have h2 := hf₂_R'.differentiableAt (isOpen_ball.mem_nhds hz)
      have h1' := (hf₁_R'.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)
      have h2' := (hf₂_R'.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)
      exact (h1.mul h2').sub (h2.mul h1')
    have hN_eq : N = fun w ↦ conj (f₁ w * deriv f₂ w - f₂ w * deriv f₁ w) := by
      ext w; simp [N, map_sub, map_mul]
    rw [hN_eq]
    exact wirtingerDeriv_conj_comp_eq_zero hhol
  have hdG : ∀ z ∈ ball (0 : ℂ) R',
      wirtingerDeriv G z 1 = -2 * N z * wirtingerDeriv D z 1 / D z ^ 3 := fun z hz ↦ by
    have hNz : DifferentiableAt ℝ N z :=
      (hN_cd.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
    have hDz : DifferentiableAt ℝ D z :=
      (hD_cd.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
    have hD2 : DifferentiableAt ℝ (fun w ↦ D w ^ 2) z := hDz.pow 2
    have hdD2 : wirtingerDeriv (fun w ↦ D w ^ 2) z 1 = 2 * D z * wirtingerDeriv D z 1 := by
      have heq : (fun w ↦ D w ^ 2) = fun w ↦ D w * D w := by ext w; ring
      rw [heq, wirtingerDeriv_fun_mul_one hDz hDz]; ring
    dsimp only [G]
    rw [wirtingerDeriv_fun_div_one hNz hD2 (pow_ne_zero 2 (hD_ne z hz)),
      hdN z hz, hdD2]
    have hD0 := hD_ne z hz
    field_simp [hD0]
    ring
  have hG_bound : ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖G z‖ ≤ (4 / δ ^ 4) * (‖deriv f₁ z‖ + ‖deriv f₂ z‖) := fun z hz ↦ by
    have hD_norm : δ ^ 2 / 2 ≤ ‖D z‖ := by
      rw [hD_eq z, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact hsq_low_cl z hz
    have hN_norm : ‖N z‖ ≤ ‖deriv f₁ z‖ + ‖deriv f₂ z‖ := by
      calc ‖N z‖ ≤ ‖conj (f₁ z) * conj (deriv f₂ z)‖ + ‖conj (f₂ z) * conj (deriv f₁ z)‖ :=
            norm_sub_le _ _
        _ = ‖f₁ z‖ * ‖deriv f₂ z‖ + ‖f₂ z‖ * ‖deriv f₁ z‖ := by
            simp only [norm_mul, Complex.norm_conj]
        _ ≤ 1 * ‖deriv f₂ z‖ + 1 * ‖deriv f₁ z‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (hf₁_le z hz) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hf₂_le z hz) (norm_nonneg _))
        _ = ‖deriv f₁ z‖ + ‖deriv f₂ z‖ := by ring
    dsimp only [G]
    rw [norm_div, norm_pow]
    have hden_ge : (δ ^ 2 / 2) ^ 2 ≤ ‖D z‖ ^ 2 := by nlinarith [norm_nonneg (D z)]
    calc ‖N z‖ / ‖D z‖ ^ 2
        ≤ (‖deriv f₁ z‖ + ‖deriv f₂ z‖) / (δ ^ 2 / 2) ^ 2 :=
          div_le_div₀ (by positivity) hN_norm (by positivity) hden_ge
      _ = (4 / δ ^ 4) * (‖deriv f₁ z‖ + ‖deriv f₂ z‖) := by field_simp [hδ.ne']; ring
  have hdG_bound : ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖wirtingerDeriv G z 1‖ ≤ (32 / δ ^ 6) * (‖deriv f₁ z‖ ^ 2 + ‖deriv f₂ z‖ ^ 2) :=
    fun z hz ↦ by
      have hz' : z ∈ ball (0 : ℂ) R' := closedBall_subset_ball hR'1 hz
      have hD_norm : δ ^ 2 / 2 ≤ ‖D z‖ := by
        rw [hD_eq z, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact hsq_low_cl z hz
      have hN_norm : ‖N z‖ ≤ ‖deriv f₁ z‖ + ‖deriv f₂ z‖ := by
        calc ‖N z‖ ≤ ‖conj (f₁ z) * conj (deriv f₂ z)‖ + ‖conj (f₂ z) * conj (deriv f₁ z)‖ :=
              norm_sub_le _ _
          _ = ‖f₁ z‖ * ‖deriv f₂ z‖ + ‖f₂ z‖ * ‖deriv f₁ z‖ := by
              simp only [norm_mul, Complex.norm_conj]
          _ ≤ 1 * ‖deriv f₂ z‖ + 1 * ‖deriv f₁ z‖ :=
              add_le_add (mul_le_mul_of_nonneg_right (hf₁_le z hz) (norm_nonneg _))
                (mul_le_mul_of_nonneg_right (hf₂_le z hz) (norm_nonneg _))
          _ = ‖deriv f₁ z‖ + ‖deriv f₂ z‖ := by ring
      have hdD_norm : ‖wirtingerDeriv D z 1‖ ≤ ‖deriv f₁ z‖ + ‖deriv f₂ z‖ := by
        rw [hdD z hz']
        calc ‖deriv f₁ z * conj (f₁ z) + deriv f₂ z * conj (f₂ z)‖
            ≤ ‖deriv f₁ z * conj (f₁ z)‖ + ‖deriv f₂ z * conj (f₂ z)‖ := norm_add_le _ _
          _ = ‖deriv f₁ z‖ * ‖f₁ z‖ + ‖deriv f₂ z‖ * ‖f₂ z‖ := by
              simp only [norm_mul, Complex.norm_conj]
          _ ≤ ‖deriv f₁ z‖ * 1 + ‖deriv f₂ z‖ * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left (hf₁_le z hz) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (hf₂_le z hz) (norm_nonneg _))
          _ = ‖deriv f₁ z‖ + ‖deriv f₂ z‖ := by ring
      rw [hdG z hz', norm_div, norm_mul, norm_mul, norm_neg, norm_ofNat, norm_pow]
      have hden_ge : (δ ^ 2 / 2) ^ 3 ≤ ‖D z‖ ^ 3 :=
        pow_le_pow_left₀ (by positivity) hD_norm 3
      have hnum_le : 2 * ‖N z‖ * ‖wirtingerDeriv D z 1‖ ≤
          4 * (‖deriv f₁ z‖ ^ 2 + ‖deriv f₂ z‖ ^ 2) := by
        have hprod : ‖N z‖ * ‖wirtingerDeriv D z 1‖ ≤ (‖deriv f₁ z‖ + ‖deriv f₂ z‖) ^ 2 := by
          rw [sq]
          exact mul_le_mul hN_norm hdD_norm (norm_nonneg _) (by positivity)
        nlinarith [sq_nonneg (‖deriv f₁ z‖ - ‖deriv f₂ z‖)]
      calc 2 * ‖N z‖ * ‖wirtingerDeriv D z 1‖ / ‖D z‖ ^ 3
          ≤ (4 * (‖deriv f₁ z‖ ^ 2 + ‖deriv f₂ z‖ ^ 2)) / (δ ^ 2 / 2) ^ 3 :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = (32 / δ ^ 6) * (‖deriv f₁ z‖ ^ 2 + ‖deriv f₂ z‖ ^ 2) := by
            field_simp [hδ.ne']; ring
  have hG'_cont : ContinuousOn (fun z : ℂ ↦ wirtingerDeriv G z 1) (ball 0 R') := by
    have hcd1 : ContinuousOn (fderiv ℝ G) (ball 0 R') :=
      (hG_cd.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).continuousOn
    have hcont_rhs : ContinuousOn (fun z : ℂ ↦
        (2 : ℂ)⁻¹ • (fderiv ℝ G z 1 - I • fderiv ℝ G z (I • 1))) (ball 0 R') :=
      ((hcd1.clm_apply continuousOn_const).sub
        ((hcd1.clm_apply continuousOn_const).const_smul I)).const_smul (2 : ℂ)⁻¹
    exact hcont_rhs.congr fun z _ ↦ wirtingerDeriv_apply G z 1
  -- Steps 4 & 5: Apply the no-unit-circle-root Wolff bound and pass to arbitrary `P`.
  refine ⟨R', hR'1, hR'R, hlow_R', b₀, hb₀_cd, hb₀_dbar, fun P hP0 ↦ ?_⟩
  exact wolff_pairing_bound_of_poly (hb₀_cd.continuousOn.mono (closedBall_subset_ball hR'1))
    (wolff_pairing_bound_of_no_unit_roots hR hR'1 hδ hδ_le2 hf₁ hf₂ hf₁_le hf₂_le
      hG_cd hb₀_cd hb₀_dbar hG'_cont hG_bound hdG_bound) P hP0

end CoronaWolff

end Complex
