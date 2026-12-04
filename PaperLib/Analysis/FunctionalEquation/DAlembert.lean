module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# d'Alembert's Functional Equation

Foundational real-analytic theory of **d'Alembert's functional equation** (also known as the
cosine functional equation)
$$H(x + y) + H(x - y) = 2 H(x) H(y) \qquad (x, y \in \mathbb{R}),$$
following Aczél (1966). We prove elementary algebraic consequences, exhibit standard positive
and negative witnesses on `ℝ`, bootstrap continuity to `C²` regularity via integral averaging
and the Fundamental Theorem of Calculus, derive the second-order ODE `H''(x) = H''(0) * H(x)`,
classify all continuous solutions into `1`, `cos (k * ·)`, and `cosh (k * ·)` (together with
the zero solution), and establish calibrated uniqueness of `Real.cosh`.

## Main declarations

- `Real.IsDAlembert`, `Real.isDAlembert_def`, `Real.isDAlembert_iff`, `Real.isDAlembert_congr`,
  `Real.IsDAlembert.comp_mul_left`, `Real.IsDAlembert.apply_zero_eq_zero_or_one`,
  `Real.IsDAlembert.eq_zero_of_apply_zero_eq_zero`,
  `Real.IsDAlembert.even_of_apply_zero_eq_one`, `Real.IsDAlembert.even`:
  definition and algebraic API for d'Alembert's functional equation.
- `Real.isDAlembert_const_zero`, `Real.isDAlembert_const_one`, `Real.isDAlembert_cos_mul`,
  `Real.isDAlembert_cosh_mul`, `Real.not_isDAlembert_exp`, `Real.not_isDAlembert_id`:
  positive and negative witnesses on `ℝ`.
- `Real.IsDAlembert.contDiff_two_of_continuous`, `Real.IsDAlembert.hasDerivAt_zero`,
  `Real.IsDAlembert.deriv_zero_eq_zero`, `Real.IsDAlembert.deriv_deriv_eq`:
  `C²` smoothness bootstrapping via integral averaging and derivation of the second-order ODE.
- `Real.IsDAlembert.eq_one_or_cos_or_cosh`, `Real.IsDAlembert.eq_zero_or_one_or_cos_or_cosh`:
  complete classification of continuous solutions of d'Alembert's functional equation.
- `Real.IsDAlembert.eq_cosh_of_second_deriv_zero_eq_one`,
  `Real.IsDAlembert.eq_cosh_of_tendsto_two_sub_one_div_sq`:
  calibrated uniqueness of `Real.cosh`.
-/

@[expose] public section

namespace Real

section Basic

/-- A function `H : ℝ → ℝ` satisfies **d'Alembert's functional equation** (the cosine
functional equation) if `H (x + y) + H (x - y) = 2 * H x * H y` for all `x, y : ℝ`. -/
def IsDAlembert (H : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, H (x + y) + H (x - y) = 2 * H x * H y

/-- Definitional equality for `Real.IsDAlembert`. -/
theorem isDAlembert_def (H : ℝ → ℝ) :
    IsDAlembert H = ∀ x y : ℝ, H (x + y) + H (x - y) = 2 * H x * H y :=
  rfl

/-- Characterization of `Real.IsDAlembert` by d'Alembert's functional equation. -/
@[simp, grind =]
theorem isDAlembert_iff (H : ℝ → ℝ) :
    IsDAlembert H ↔ ∀ x y : ℝ, H (x + y) + H (x - y) = 2 * H x * H y :=
  Iff.rfl

/-- Congruence for `Real.IsDAlembert` under pointwise equality of functions. -/
theorem isDAlembert_congr {H₁ H₂ : ℝ → ℝ} (h : ∀ x, H₁ x = H₂ x) :
    IsDAlembert H₁ ↔ IsDAlembert H₂ := by
  simp only [isDAlembert_iff, h]

/-- Precomposing a solution of d'Alembert's functional equation with a linear scaling yields a
solution of d'Alembert's functional equation. -/
theorem IsDAlembert.comp_mul_left {H : ℝ → ℝ} (hH : IsDAlembert H) (c : ℝ) :
    IsDAlembert (fun t ↦ H (c * t)) := by
  intro x y
  simpa only [mul_add, mul_sub] using hH (c * x) (c * y)

/-- Any solution `H` of d'Alembert's functional equation satisfies `H 0 = 0` or `H 0 = 1`. -/
theorem IsDAlembert.apply_zero_eq_zero_or_one {H : ℝ → ℝ} (hH : IsDAlembert H) :
    H 0 = 0 ∨ H 0 = 1 := by
  have h := hH 0 0
  simp only [add_zero, sub_zero] at h
  have hfac : H 0 * (H 0 - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- If a solution `H` of d'Alembert's functional equation vanishes at `0`, then `H` is
identically zero. -/
theorem IsDAlembert.eq_zero_of_apply_zero_eq_zero {H : ℝ → ℝ} (hH : IsDAlembert H)
    (h0 : H 0 = 0) (x : ℝ) : H x = 0 := by
  have h := hH x 0
  simp only [add_zero, sub_zero, h0, mul_zero] at h
  linarith

/-- If a solution `H` of d'Alembert's functional equation satisfies `H 0 = 1`, then `H` is an
even function. -/
theorem IsDAlembert.even_of_apply_zero_eq_one {H : ℝ → ℝ} (hH : IsDAlembert H)
    (h0 : H 0 = 1) : Function.Even H := by
  intro x
  have h := hH 0 x
  simp only [zero_add, zero_sub, h0, mul_one] at h
  linarith

/-- Every solution of d'Alembert's functional equation is an even function. -/
theorem IsDAlembert.even {H : ℝ → ℝ} (hH : IsDAlembert H) : Function.Even H := by
  rcases hH.apply_zero_eq_zero_or_one with h0 | h1
  · intro x
    rw [hH.eq_zero_of_apply_zero_eq_zero h0 (-x), hH.eq_zero_of_apply_zero_eq_zero h0 x]
  · exact hH.even_of_apply_zero_eq_one h1

end Basic

section Witnesses

/-- The identically zero function satisfies d'Alembert's functional equation. -/
theorem isDAlembert_const_zero : IsDAlembert (fun _ ↦ 0) := by
  intro _ _
  norm_num

/-- The constant function `1` satisfies d'Alembert's functional equation. -/
theorem isDAlembert_const_one : IsDAlembert (fun _ ↦ 1) := by
  intro _ _
  norm_num

/-- For every `k : ℝ`, `t ↦ Real.cos (k * t)` satisfies d'Alembert's functional equation. -/
theorem isDAlembert_cos_mul (k : ℝ) : IsDAlembert (fun t ↦ Real.cos (k * t)) := by
  intro x y
  dsimp only
  rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]
  ring

/-- For every `k : ℝ`, `t ↦ Real.cosh (k * t)` satisfies d'Alembert's functional equation. -/
theorem isDAlembert_cosh_mul (k : ℝ) : IsDAlembert (fun t ↦ Real.cosh (k * t)) := by
  intro x y
  dsimp only
  rw [mul_add, mul_sub, Real.cosh_add, Real.cosh_sub]
  ring

/-- `Real.exp` does not satisfy d'Alembert's functional equation. -/
theorem not_isDAlembert_exp : ¬ IsDAlembert Real.exp := by
  intro h
  have h01 := h 0 1
  simp only [zero_add, zero_sub, Real.exp_zero, mul_one] at h01
  have hlt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- The identity function `id : ℝ → ℝ` does not satisfy d'Alembert's functional equation. -/
theorem not_isDAlembert_id : ¬ IsDAlembert id := by
  intro h
  have h10 := h 1 0
  simp only [id_eq, add_zero, sub_zero, mul_zero] at h10
  norm_num at h10

end Witnesses

section Smoothness

/-- If `H` is continuous with `H 0 = 1`, there exists `a > 0` such that the integral of `H` over
`[0, a]` is strictly positive. -/
private theorem exists_pos_integral_pos {H : ℝ → ℝ} (hcont : Continuous H) (h0 : H 0 = 1) :
    ∃ a > 0, 0 < ∫ y in (0 : ℝ)..a, H y := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp hcont.continuousAt (1 / 2) (by norm_num)
  refine ⟨δ / 2, by linarith, ?_⟩
  have h_le : ∀ y ∈ Set.Icc (0 : ℝ) (δ / 2), (1 / 2 : ℝ) ≤ H y := by
    intro y hy
    have hdist : dist y 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
      linarith [hy.2]
    have hHdist := hδ hdist
    rw [Real.dist_eq, h0, abs_lt] at hHdist
    linarith [hHdist.1]
  have hint_const : ∫ _ in (0 : ℝ)..(δ / 2), (1 / 2 : ℝ) = δ / 4 := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hint_le :
      ∫ _ in (0 : ℝ)..(δ / 2), (1 / 2 : ℝ) ≤ ∫ y in (0 : ℝ)..(δ / 2), H y :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (hcont.intervalIntegrable _ _) h_le
  linarith

/-- Integrating d'Alembert's functional equation over `y ∈ [0, a]` expresses `2 * I * H x` as the
difference of two translates of the antiderivative `t ↦ ∫ u in 0..t, H u`. -/
private theorem integral_averaging_identity {H : ℝ → ℝ} (hH : IsDAlembert H)
    (hcont : Continuous H) (a x : ℝ) :
    2 * (∫ y in (0 : ℝ)..a, H y) * H x =
      (∫ u in (0 : ℝ)..(x + a), H u) - ∫ u in (0 : ℝ)..(x - a), H u := by
  have h_int : ∫ y in (0 : ℝ)..a, (H (x + y) + H (x - y)) =
      ∫ y in (0 : ℝ)..a, (2 * H x) * H y := by
    refine intervalIntegral.integral_congr (fun y _ ↦ ?_)
    simpa [mul_assoc] using hH x y
  have h_rhs : ∫ y in (0 : ℝ)..a, (2 * H x) * H y = 2 * (∫ y in (0 : ℝ)..a, H y) * H x := by
    rw [intervalIntegral.integral_const_mul]
    ring
  have h_add : ∫ y in (0 : ℝ)..a, (H (x + y) + H (x - y)) =
      (∫ y in (0 : ℝ)..a, H (x + y)) + ∫ y in (0 : ℝ)..a, H (x - y) :=
    intervalIntegral.integral_add
      ((hcont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      ((hcont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
  have h_plus : ∫ y in (0 : ℝ)..a, H (x + y) = ∫ u in x..(x + a), H u := by
    simpa only [add_zero] using intervalIntegral.integral_comp_add_left H x (a := 0) (b := a)
  have h_minus : ∫ y in (0 : ℝ)..a, H (x - y) = ∫ u in (x - a)..x, H u := by
    simpa only [sub_zero] using intervalIntegral.integral_comp_sub_left H x (a := 0) (b := a)
  have h_join : (∫ u in (x - a)..x, H u) + ∫ u in x..(x + a), H u =
      ∫ u in (x - a)..(x + a), H u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have h_split : (∫ u in (0 : ℝ)..(x - a), H u) + ∫ u in (x - a)..(x + a), H u =
      ∫ u in (0 : ℝ)..(x + a), H u :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  linarith

/-- Every continuous solution `H` of d'Alembert's functional equation with `H 0 = 1` is twice
continuously differentiable on `ℝ`. -/
theorem IsDAlembert.contDiff_two_of_continuous {H : ℝ → ℝ} (hH : IsDAlembert H)
    (hcont : Continuous H) (h0 : H 0 = 1) : ContDiff ℝ 2 H := by
  obtain ⟨a, _, hI_pos⟩ := exists_pos_integral_pos hcont h0
  set I : ℝ := ∫ y in (0 : ℝ)..a, H y
  set G : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, H u
  have hI_ne : 2 * I ≠ 0 := by linarith
  have hH_eq : H = fun x ↦ (2 * I)⁻¹ * (G (x + a) - G (x - a)) := by
    ext x
    have hid := integral_averaging_identity hH hcont a x
    calc H x = (2 * I)⁻¹ * (2 * I * H x) := by field_simp [hI_ne]
      _ = (2 * I)⁻¹ * (G (x + a) - G (x - a)) := by rw [hid]
  have hG_hasDeriv : ∀ t, HasDerivAt G (H t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hG_diff : Differentiable ℝ G := fun t ↦ (hG_hasDeriv t).differentiableAt
  have hG_deriv : deriv G = H := funext fun t ↦ (hG_hasDeriv t).deriv
  have hG1 : ContDiff ℝ 1 G := contDiff_one_iff_deriv.mpr ⟨hG_diff, by rwa [hG_deriv]⟩
  have hH1 : ContDiff ℝ 1 H := by
    rw [hH_eq]
    exact contDiff_const.mul
      ((hG1.comp (contDiff_id.add contDiff_const)).sub
        (hG1.comp (contDiff_id.sub contDiff_const)))
  have hG2 : ContDiff ℝ 2 G := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨hG_diff, by simp, ?_⟩
    rwa [hG_deriv]
  rw [hH_eq]
  exact contDiff_const.mul
    ((hG2.comp (contDiff_id.add contDiff_const)).sub
      (hG2.comp (contDiff_id.sub contDiff_const)))

/-- Every continuous solution `H` of d'Alembert's functional equation with `H 0 = 1` has
derivative `0` at `0`. -/
theorem IsDAlembert.hasDerivAt_zero {H : ℝ → ℝ} (hH : IsDAlembert H)
    (hcont : Continuous H) (h0 : H 0 = 1) : HasDerivAt H 0 0 := by
  have hC2 := hH.contDiff_two_of_continuous hcont h0
  have hd : HasDerivAt H (deriv H 0) 0 := (hC2.differentiable (by norm_num) 0).hasDerivAt
  have hd_at_neg : HasDerivAt H (deriv H 0) (-(0 : ℝ)) := by simpa only [neg_zero] using hd
  have hd_neg : HasDerivAt (fun x ↦ H (-x)) (deriv H 0 * (-1)) 0 :=
    hd_at_neg.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have heven : (fun x ↦ H (-x)) = H := funext (hH.even_of_apply_zero_eq_one h0)
  rw [heven] at hd_neg
  have heq : deriv H 0 = deriv H 0 * (-1) := hd.unique hd_neg
  have hdz : deriv H 0 = 0 := by linarith
  rwa [hdz] at hd

/-- For any continuous solution `H` of d'Alembert's functional equation with `H 0 = 1`,
`deriv H 0 = 0`. -/
theorem IsDAlembert.deriv_zero_eq_zero {H : ℝ → ℝ} (hH : IsDAlembert H)
    (hcont : Continuous H) (h0 : H 0 = 1) : deriv H 0 = 0 :=
  (hH.hasDerivAt_zero hcont h0).deriv

/-- Every continuous solution `H` of d'Alembert's functional equation with `H 0 = 1` satisfies
the second-order linear ODE `deriv (deriv H) x = deriv (deriv H) 0 * H x` for all `x : ℝ`. -/
theorem IsDAlembert.deriv_deriv_eq {H : ℝ → ℝ} (hH : IsDAlembert H)
    (hcont : Continuous H) (h0 : H 0 = 1) (x : ℝ) :
    deriv (deriv H) x = deriv (deriv H) 0 * H x := by
  have hC2 := hH.contDiff_two_of_continuous hcont h0
  have hdiff : Differentiable ℝ H := hC2.differentiable (by norm_num)
  have hdiff' : Differentiable ℝ (deriv H) := hC2.differentiable_deriv_two
  have hfirst : ∀ y : ℝ, deriv H (x + y) - deriv H (x - y) = 2 * H x * deriv H y := by
    intro y
    have hL1 : HasDerivAt (fun t ↦ H (x + t)) (deriv H (x + y)) y := by
      have hc := (hdiff (x + y)).hasDerivAt.comp y ((hasDerivAt_id y).const_add x)
      simpa only [Function.comp_def, mul_one] using hc
    have hL2 : HasDerivAt (fun t ↦ H (x - t)) (-deriv H (x - y)) y := by
      have hc := (hdiff (x - y)).hasDerivAt.comp y ((hasDerivAt_id y).const_sub x)
      simpa only [Function.comp_def, mul_neg, mul_one] using hc
    have hL : HasDerivAt (fun t ↦ H (x + t) + H (x - t))
        (deriv H (x + y) + -deriv H (x - y)) y := hL1.add hL2
    have hR : HasDerivAt (fun t ↦ 2 * H x * H t) (2 * H x * deriv H y) y :=
      (hdiff y).hasDerivAt.const_mul (2 * H x)
    have hfun : (fun t ↦ H (x + t) + H (x - t)) = (fun t ↦ 2 * H x * H t) := funext (hH x)
    rw [hfun] at hL
    have heq := hL.unique hR
    linarith
  have hL1' : HasDerivAt (fun t ↦ deriv H (x + t)) (deriv (deriv H) x) 0 := by
    have hc := (hdiff' (x + 0)).hasDerivAt.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add x)
    simpa only [Function.comp_def, add_zero, mul_one] using hc
  have hL2' : HasDerivAt (fun t ↦ deriv H (x - t)) (-deriv (deriv H) x) 0 := by
    have hc := (hdiff' (x - 0)).hasDerivAt.comp 0 ((hasDerivAt_id (0 : ℝ)).const_sub x)
    simpa only [Function.comp_def, sub_zero, mul_neg, mul_one] using hc
  have hL' : HasDerivAt (fun t ↦ deriv H (x + t) - deriv H (x - t))
      (deriv (deriv H) x - -deriv (deriv H) x) 0 := hL1'.sub hL2'
  have hR' : HasDerivAt (fun t ↦ 2 * H x * deriv H t) (2 * H x * deriv (deriv H) 0) 0 :=
    (hdiff' 0).hasDerivAt.const_mul (2 * H x)
  have hfun' : (fun t ↦ deriv H (x + t) - deriv H (x - t)) = (fun t ↦ 2 * H x * deriv H t) :=
    funext hfirst
  rw [hfun'] at hL'
  have heq := hL'.unique hR'
  linarith

end Smoothness

section Classification

/-- Uniqueness for the initial-value problem `H'' = k^2 H`, `H 0 = 1`, `H' 0 = 0` with `k > 0`. -/
private theorem eq_cosh_mul_of_deriv_deriv_eq {H : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hdiff : Differentiable ℝ H) (hdiff' : Differentiable ℝ (deriv H))
    (h0 : H 0 = 1) (hd0 : deriv H 0 = 0)
    (hode : ∀ x, deriv (deriv H) x = k ^ 2 * H x) (t : ℝ) :
    H t = Real.cosh (k * t) := by
  let f₁ : ℝ → ℝ := fun s ↦ Real.exp (-k * s) * (deriv H s + k * H s)
  have hf₁ : ∀ s, HasDerivAt f₁ 0 s := by
    intro s
    have hE : HasDerivAt (fun u ↦ Real.exp (-k * u)) (Real.exp (-k * s) * (-k)) s := by
      have hc := (Real.hasDerivAt_exp (-k * s)).comp s ((hasDerivAt_id s).const_mul (-k))
      simpa only [Function.comp_def, mul_one] using hc
    have hA : HasDerivAt (fun u ↦ deriv H u + k * H u)
        (deriv (deriv H) s + k * deriv H s) s :=
      (hdiff' s).hasDerivAt.add ((hdiff s).hasDerivAt.const_mul k)
    convert hE.mul hA using 1
    rw [hode s]
    ring
  have hf₁_const : f₁ t = f₁ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hf₁ s).differentiableAt) (fun s ↦ (hf₁ s).deriv) t 0
  let f₂ : ℝ → ℝ := fun s ↦ Real.exp (k * s) * (deriv H s - k * H s)
  have hf₂ : ∀ s, HasDerivAt f₂ 0 s := by
    intro s
    have hE : HasDerivAt (fun u ↦ Real.exp (k * u)) (Real.exp (k * s) * k) s := by
      have hc := (Real.hasDerivAt_exp (k * s)).comp s ((hasDerivAt_id s).const_mul k)
      simpa only [Function.comp_def, mul_one] using hc
    have hA : HasDerivAt (fun u ↦ deriv H u - k * H u)
        (deriv (deriv H) s - k * deriv H s) s :=
      (hdiff' s).hasDerivAt.sub ((hdiff s).hasDerivAt.const_mul k)
    convert hE.mul hA using 1
    rw [hode s]
    ring
  have hf₂_const : f₂ t = f₂ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hf₂ s).differentiableAt) (fun s ↦ (hf₂ s).deriv) t 0
  have h1 : deriv H t + k * H t = k * Real.exp (k * t) := by
    have hval : Real.exp (-k * t) * (deriv H t + k * H t) = k := by
      simpa [f₁, h0, hd0] using hf₁_const
    have hmul := congrArg (Real.exp (k * t) * ·) hval
    have hexp : Real.exp (k * t) * Real.exp (-k * t) = 1 := by
      rw [← Real.exp_add]
      have : k * t + -k * t = 0 := by ring
      rw [this, Real.exp_zero]
    calc deriv H t + k * H t = 1 * (deriv H t + k * H t) := (one_mul _).symm
      _ = Real.exp (k * t) * (Real.exp (-k * t) * (deriv H t + k * H t)) := by
          rw [← mul_assoc, hexp]
      _ = Real.exp (k * t) * k := hmul
      _ = k * Real.exp (k * t) := mul_comm _ _
  have h2 : deriv H t - k * H t = -k * Real.exp (-(k * t)) := by
    have hval : Real.exp (k * t) * (deriv H t - k * H t) = -k := by
      simpa [f₂, h0, hd0] using hf₂_const
    have hmul := congrArg (Real.exp (-(k * t)) * ·) hval
    have hexp : Real.exp (-(k * t)) * Real.exp (k * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc deriv H t - k * H t = 1 * (deriv H t - k * H t) := (one_mul _).symm
      _ = Real.exp (-(k * t)) * (Real.exp (k * t) * (deriv H t - k * H t)) := by
          rw [← mul_assoc, hexp]
      _ = Real.exp (-(k * t)) * (-k) := hmul
      _ = -k * Real.exp (-(k * t)) := mul_comm _ _
  have h2k : 2 * k * H t = k * (Real.exp (k * t) + Real.exp (-(k * t))) := by linarith
  have hk_ne : k ≠ 0 := hk.ne'
  rw [Real.cosh_eq]
  have hmul_k : k * (2 * H t) = k * (Real.exp (k * t) + Real.exp (-(k * t))) := by linarith
  have hcancel := mul_left_cancel₀ hk_ne hmul_k
  linarith

/-- Uniqueness for the initial-value problem `H'' = -k^2 H`, `H 0 = 1`, `H' 0 = 0` with `k > 0`. -/
private theorem eq_cos_mul_of_deriv_deriv_eq {H : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hdiff : Differentiable ℝ H) (hdiff' : Differentiable ℝ (deriv H))
    (h0 : H 0 = 1) (hd0 : deriv H 0 = 0)
    (hode : ∀ x, deriv (deriv H) x = -(k ^ 2) * H x) (t : ℝ) :
    H t = Real.cos (k * t) := by
  let u : ℝ → ℝ := fun s ↦ H s - Real.cos (k * s)
  let v : ℝ → ℝ := fun s ↦ deriv H s + k * Real.sin (k * s)
  have hu : ∀ s, HasDerivAt u (v s) s := by
    intro s
    have hcos : HasDerivAt (fun r ↦ Real.cos (k * r)) (-Real.sin (k * s) * k) s := by
      have hc := (Real.hasDerivAt_cos (k * s)).comp s ((hasDerivAt_id s).const_mul k)
      simpa only [Function.comp_def, mul_one] using hc
    convert (hdiff s).hasDerivAt.sub hcos using 1
    simp only [v]
    ring
  have hv : ∀ s, HasDerivAt v (-(k ^ 2) * u s) s := by
    intro s
    have hsin : HasDerivAt (fun r ↦ k * Real.sin (k * r)) (k * (Real.cos (k * s) * k)) s := by
      have h1 : HasDerivAt (fun r ↦ Real.sin (k * r)) (Real.cos (k * s) * k) s := by
        have hc := (Real.hasDerivAt_sin (k * s)).comp s ((hasDerivAt_id s).const_mul k)
        simpa only [Function.comp_def, mul_one] using hc
      exact h1.const_mul k
    convert (hdiff' s).hasDerivAt.add hsin using 1
    simp only [u, hode s]
    ring
  let E : ℝ → ℝ := fun s ↦ v s * v s + k ^ 2 * (u s * u s)
  have hE : ∀ s, HasDerivAt E 0 s := by
    intro s
    have h1 := (hv s).mul (hv s)
    have h2 := ((hu s).mul (hu s)).const_mul (k ^ 2)
    convert h1.add h2 using 1
    ring
  have hE_const : E t = E 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hE s).differentiableAt) (fun s ↦ (hE s).deriv) t 0
  have hE0 : E 0 = 0 := by
    simp [E, u, v, h0, hd0]
  have hEt : v t * v t + k ^ 2 * (u t * u t) = 0 := hE_const.trans hE0
  have hu2 : u t * u t = 0 := by
    nlinarith [mul_self_nonneg (v t), mul_self_nonneg (u t), sq_pos_of_pos hk]
  have hut : u t = 0 := mul_self_eq_zero.mp hu2
  exact sub_eq_zero.mp hut

/-- **Classification of continuous solutions of d'Alembert's functional equation** (Aczél 1966):
every continuous function `H : ℝ → ℝ` satisfying `H (x + y) + H (x - y) = 2 * H x * H y` and
`H 0 = 1` is identically `1`, `t ↦ Real.cos (k * t)` for some `k > 0`, or
`t ↦ Real.cosh (k * t)` for some `k > 0`. -/
theorem IsDAlembert.eq_one_or_cos_or_cosh {H : ℝ → ℝ} (hH : IsDAlembert H)
    (hcont : Continuous H) (h0 : H 0 = 1) :
    (∀ t, H t = 1) ∨ (∃ k > 0, ∀ t, H t = Real.cos (k * t)) ∨
      (∃ k > 0, ∀ t, H t = Real.cosh (k * t)) := by
  have hC2 := hH.contDiff_two_of_continuous hcont h0
  have hdiff : Differentiable ℝ H := hC2.differentiable (by norm_num)
  have hdiff' : Differentiable ℝ (deriv H) := hC2.differentiable_deriv_two
  have hd0 : deriv H 0 = 0 := hH.deriv_zero_eq_zero hcont h0
  have hode := hH.deriv_deriv_eq hcont h0
  set c : ℝ := deriv (deriv H) 0
  rcases lt_trichotomy c 0 with hc_neg | hc_zero | hc_pos
  · right; left
    refine ⟨Real.sqrt (-c), Real.sqrt_pos.mpr (by linarith), fun t ↦ ?_⟩
    refine eq_cos_mul_of_deriv_deriv_eq (Real.sqrt_pos.mpr (by linarith)) hdiff hdiff' h0 hd0
      (fun x ↦ ?_) t
    rw [Real.sq_sqrt (by linarith)]
    simpa [neg_neg] using hode x
  · left
    intro t
    have hd_const : ∀ s, deriv H s = 0 := fun s ↦ by
      have := is_const_of_deriv_eq_zero hdiff' (fun x ↦ by simp [hode x, hc_zero]) s 0
      rwa [hd0] at this
    have hH_const : H t = H 0 := is_const_of_deriv_eq_zero hdiff hd_const t 0
    rwa [h0] at hH_const
  · right; right
    refine ⟨Real.sqrt c, Real.sqrt_pos.mpr hc_pos, fun t ↦ ?_⟩
    refine eq_cosh_mul_of_deriv_deriv_eq (Real.sqrt_pos.mpr hc_pos) hdiff hdiff' h0 hd0
      (fun x ↦ ?_) t
    rw [Real.sq_sqrt hc_pos.le]
    exact hode x

/-- Complete classification of all continuous solutions of d'Alembert's functional equation
on `ℝ`, including the identically zero solution. -/
theorem IsDAlembert.eq_zero_or_one_or_cos_or_cosh {H : ℝ → ℝ} (hH : IsDAlembert H)
    (hcont : Continuous H) :
    (∀ t, H t = 0) ∨ (∀ t, H t = 1) ∨ (∃ k > 0, ∀ t, H t = Real.cos (k * t)) ∨
      (∃ k > 0, ∀ t, H t = Real.cosh (k * t)) := by
  rcases hH.apply_zero_eq_zero_or_one with h0 | h1
  · exact Or.inl (hH.eq_zero_of_apply_zero_eq_zero h0)
  · exact Or.inr (hH.eq_one_or_cos_or_cosh hcont h1)

end Classification

section Uniqueness

/-- Calibrated uniqueness of `Real.cosh` via the second derivative at `0`: a continuous solution
`H` of d'Alembert's functional equation with `H 0 = 1` and `deriv (deriv H) 0 = 1` equals
`Real.cosh`. -/
theorem IsDAlembert.eq_cosh_of_second_deriv_zero_eq_one {H : ℝ → ℝ} (hH : IsDAlembert H)
    (hcont : Continuous H) (h0 : H 0 = 1) (hd2 : deriv (deriv H) 0 = 1) (t : ℝ) :
    H t = Real.cosh t := by
  have hC2 := hH.contDiff_two_of_continuous hcont h0
  have h := eq_cosh_mul_of_deriv_deriv_eq (k := 1) one_pos
    (hC2.differentiable (by norm_num)) hC2.differentiable_deriv_two h0
    (hH.deriv_zero_eq_zero hcont h0)
    (fun x ↦ by simpa [hd2] using hH.deriv_deriv_eq hcont h0 x) t
  simpa only [one_mul] using h

/-- For `k > 0`, the linear scaling `t ↦ k * t / 2` maps `nhdsWithin 0 {0}ᶜ` into itself. -/
private theorem tendsto_mul_div_two_nhdsWithin {k : ℝ} (hk : 0 < k) :
    Filter.Tendsto (fun t : ℝ ↦ k * t / 2) (nhdsWithin 0 {0}ᶜ) (nhdsWithin 0 {0}ᶜ) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous (fun t : ℝ ↦ k * t / 2) :=
      (continuous_const.mul continuous_id).div_const 2
    simpa only [mul_zero, zero_div] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
    exact div_ne_zero (mul_ne_zero hk.ne' ht) two_ne_zero

/-- Limit `2 * (cos (k * t) - 1) / t ^ 2 → -(k ^ 2)` as `t → 0` with `t ≠ 0`. -/
private theorem tendsto_two_cos_mul_sub_one_div_sq {k : ℝ} (hk : 0 < k) :
    Filter.Tendsto (fun t : ℝ ↦ 2 * (Real.cos (k * t) - 1) / t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (-(k ^ 2))) := by
  have hsin_slope :
      Filter.Tendsto (fun u : ℝ ↦ Real.sin u / u) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [Real.cos_zero, Real.sin_zero, div_eq_inv_mul] using h
  have hcomp : Filter.Tendsto (fun t : ℝ ↦ -(k ^ 2) * (Real.sin (k * t / 2) / (k * t / 2)) ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (-(k ^ 2))) := by
    simpa using (((hsin_slope.comp (tendsto_mul_div_two_nhdsWithin hk)).pow 2).const_mul (-(k ^ 2)))
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
  have hcos : Real.cos (k * t) - 1 = -(2 * Real.sin (k * t / 2) ^ 2) := by
    have h2 : k * t = 2 * (k * t / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul']
    have hsq := Real.sin_sq_add_cos_sq (k * t / 2)
    linarith
  rw [hcos]
  have hk_ne : k ≠ 0 := hk.ne'
  field_simp [ht, hk_ne]

/-- Limit `2 * (cosh (k * t) - 1) / t ^ 2 → k ^ 2` as `t → 0` with `t ≠ 0`. -/
private theorem tendsto_two_cosh_mul_sub_one_div_sq {k : ℝ} (hk : 0 < k) :
    Filter.Tendsto (fun t : ℝ ↦ 2 * (Real.cosh (k * t) - 1) / t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (k ^ 2)) := by
  have hsinh_slope :
      Filter.Tendsto (fun u : ℝ ↦ Real.sinh u / u) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
    simpa [Real.cosh_zero, Real.sinh_zero, div_eq_inv_mul] using h
  have hcomp : Filter.Tendsto (fun t : ℝ ↦ k ^ 2 * (Real.sinh (k * t / 2) / (k * t / 2)) ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (k ^ 2)) := by
    simpa using (((hsinh_slope.comp (tendsto_mul_div_two_nhdsWithin hk)).pow 2).const_mul (k ^ 2))
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
  have hcosh : Real.cosh (k * t) - 1 = 2 * Real.sinh (k * t / 2) ^ 2 := by
    have h2 : k * t = 2 * (k * t / 2) := by ring
    conv_lhs => rw [h2, Real.cosh_two_mul]
    have hsq := Real.cosh_sq_sub_sinh_sq (k * t / 2)
    linarith
  rw [hcosh]
  have hk_ne : k ≠ 0 := hk.ne'
  field_simp [ht, hk_ne]

/-- Calibrated uniqueness of `Real.cosh` via the quadratic asymptotic at `0`: a continuous
solution `H` of d'Alembert's functional equation with `H 0 = 1` and
`2 * (H t - 1) / t ^ 2 → 1` as `t → 0` (`t ≠ 0`) equals `Real.cosh`. -/
theorem IsDAlembert.eq_cosh_of_tendsto_two_sub_one_div_sq {H : ℝ → ℝ} (hH : IsDAlembert H)
    (hcont : Continuous H) (h0 : H 0 = 1)
    (hcal : Filter.Tendsto (fun t : ℝ ↦ 2 * (H t - 1) / t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds 1)) (t : ℝ) :
    H t = Real.cosh t := by
  rcases hH.eq_one_or_cos_or_cosh hcont h0 with h1 | ⟨k, hk, hcos⟩ | ⟨k, hk, hcosh⟩
  · have hzero : Filter.Tendsto (fun t : ℝ ↦ 2 * (H t - 1) / t ^ 2)
        (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have : (fun t : ℝ ↦ 2 * (H t - 1) / t ^ 2) = fun _ ↦ 0 := by
        ext s; simp [h1 s]
      rw [this]
      exact tendsto_const_nhds
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hzero hcal
    norm_num at h01
  · have hlim : Filter.Tendsto (fun t : ℝ ↦ 2 * (H t - 1) / t ^ 2)
        (nhdsWithin 0 {0}ᶜ) (nhds (-(k ^ 2))) := by
      have : (fun t : ℝ ↦ 2 * (H t - 1) / t ^ 2) =
          fun t : ℝ ↦ 2 * (Real.cos (k * t) - 1) / t ^ 2 := by
        ext s; rw [hcos s]
      rw [this]
      exact tendsto_two_cos_mul_sub_one_div_sq hk
    have heq : -(k ^ 2) = 1 := tendsto_nhds_unique hlim hcal
    nlinarith [sq_nonneg k]
  · have hlim : Filter.Tendsto (fun t : ℝ ↦ 2 * (H t - 1) / t ^ 2)
        (nhdsWithin 0 {0}ᶜ) (nhds (k ^ 2)) := by
      have : (fun t : ℝ ↦ 2 * (H t - 1) / t ^ 2) =
          fun t : ℝ ↦ 2 * (Real.cosh (k * t) - 1) / t ^ 2 := by
        ext s; rw [hcosh s]
      rw [this]
      exact tendsto_two_cosh_mul_sub_one_div_sq hk
    have hk2 : k ^ 2 = 1 := tendsto_nhds_unique hlim hcal
    have hk1 : k = 1 := by nlinarith
    rw [hcosh t, hk1, one_mul]

end Uniqueness

end Real
