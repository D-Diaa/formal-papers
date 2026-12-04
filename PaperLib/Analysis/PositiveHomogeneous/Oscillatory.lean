module

public import PaperLib.Analysis.ScatteringDispersionEstimates.VanDerCorput

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Van der Corput Lemma for $C^1$ Phases with Monotone Derivative

This module establishes the first-derivative Van der Corput estimate under minimal $C^1$
regularity: $f, g \in C^1([a, b])$, $f'$ monotone (increasing or decreasing) on $[a, b]$, and
$|f'(x)| \ge \lambda > 0$ on $[a, b]$, without assuming $f \in C^2$. We approximate $f'$ uniformly
by rescaled Bernstein polynomials $p_n$, integrate $p_n$ to $F_n(x) = f(a) + \int_a^x p_n(t)\,dt$,
apply `MeasureTheory.norm_oscillatoryIntervalIntegral_le_of_deriv_ge`, and let $n \to \infty$.

## Main declarations

- `MeasureTheory.exists_polynomial_seq_monotoneOn`,
  `MeasureTheory.exists_polynomial_seq_antitoneOn`: Bernstein approximation preserving monotonicity
  and endpoint bounds on $[a, b]$.
- `MeasureTheory.norm_oscillatoryIntervalIntegral_le_of_monotoneOn_deriv`,
  `MeasureTheory.norm_oscillatoryIntervalIntegral_one_le_of_monotoneOn_deriv`: $C^1$
  monotone-derivative bounds for `MeasureTheory.oscillatoryIntervalIntegral`.
- `MeasureTheory.norm_integral_cexp_neg_I_mul_le_of_monotoneOn_deriv`,
  `MeasureTheory.norm_integral_cexp_neg_I_mul_le_of_monotoneOn_deriv_of_continuousOn`,
  `MeasureTheory.norm_integral_cexp_neg_I_mul_le_sSup_of_monotoneOn_deriv`,
  `MeasureTheory.norm_integral_cexp_neg_I_mul_le_sSup_of_monotoneOn_deriv_of_continuousOn`,
  `MeasureTheory.norm_integral_cexp_I_mul_le_of_monotoneOn_deriv`,
  `MeasureTheory.norm_integral_cexp_I_mul_le_sSup_of_monotoneOn_deriv`,
  `MeasureTheory.norm_integral_cexp_neg_I_mul_le_of_monotoneOn_deriv_one`,
  `MeasureTheory.norm_integral_cexp_I_mul_le_of_monotoneOn_deriv_one`: explicit $e^{\mp i f(x)}$
  ($2/\lambda$ and $4/\lambda$ supremum-norm) bounds and unit-amplitude specializations.
- `MeasureTheory.norm_integral_cexp_neg_I_mul_rpow_three_halves_le`,
  `MeasureTheory.not_differentiableAt_deriv_nonC2_witness`,
  `MeasureTheory.norm_integral_cexp_neg_I_mul_nonC2_le`,
  `MeasureTheory.norm_integral_cexp_neg_I_mul_zero_phase`,
  `MeasureTheory.not_tendsto_integral_cexp_neg_I_mul_zero_phase`: positive power, non-$C^2$, and
  flat-phase non-decay sharpness witnesses on $[1, 2]$.
-/

@[expose] public section

open scoped Polynomial Topology

namespace MeasureTheory

/-! ### Monotone Bernstein polynomial approximation on `[a, b]` -/

private noncomputable def bernsteinPolyRescaled (a b : ℝ) (h : ℝ → ℝ) (n : ℕ) : ℝ[X] :=
  (∑ k : Fin (n + 1),
    Polynomial.C (h (a + ((k : ℝ) / n) * (b - a))) * bernsteinPolynomial ℝ n k).comp
      (Polynomial.C ((b - a)⁻¹) * (Polynomial.X - Polynomial.C a))

private lemma rescaled_mem_Icc {a b : ℝ} (hab : a < b) {t : ℝ} (ht : t ∈ unitInterval) :
    a + t * (b - a) ∈ Set.Icc a b :=
  ⟨by linarith [mul_nonneg ht.1 (sub_pos.mpr hab).le], by nlinarith [ht.2, sub_pos.mpr hab]⟩

private lemma unitInterval_mem_of_mem_Icc {a b : ℝ} (hab : a < b) {x : ℝ}
    (hx : x ∈ Set.Icc a b) : (b - a)⁻¹ * (x - a) ∈ unitInterval := by
  have hba : 0 < b - a := sub_pos.mpr hab
  exact ⟨mul_nonneg (inv_nonneg.mpr hba.le) (sub_nonneg.mpr hx.1),
    by rw [inv_mul_eq_div, div_le_one hba]; exact sub_le_sub_right hx.2 a⟩

private lemma eval_bernsteinPolyRescaled_eq {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Icc a b)) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    (bernsteinPolyRescaled a b h n).eval x =
      bernsteinApproximation n
        ⟨fun t : unitInterval ↦ h (a + (t : ℝ) * (b - a)),
          hh_cont.comp_continuous (continuous_const.add
            (continuous_subtype_val.mul continuous_const)) (fun t ↦ rescaled_mem_Icc hab t.2)⟩
        ⟨(b - a)⁻¹ * (x - a), unitInterval_mem_of_mem_Icc hab hx⟩ := by
  simp only [bernsteinPolyRescaled, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_finsetSum, bernsteinApproximation.apply,
    ContinuousMap.coe_mk, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm]; simp [bernstein, Polynomial.toContinuousMapOn, bernstein.z]

private lemma derivative_sum_bernsteinPolynomial (m : ℕ) (c : Fin (m + 2) → ℝ) :
    (∑ k : Fin (m + 2), Polynomial.C (c k) * bernsteinPolynomial ℝ (m + 1) k).derivative =
      ((m + 1 : ℕ) : ℝ[X]) *
        ∑ k : Fin (m + 1), Polynomial.C (c k.succ - c k.castSucc) * bernsteinPolynomial ℝ m k := by
  rw [Fin.sum_univ_succ, map_add, map_sum]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, Fin.val_zero]
  rw [bernsteinPolynomial.derivative_zero, Nat.add_sub_cancel]
  have hterm : ∀ k : Fin (m + 1),
      Polynomial.C (c k.succ) * (bernsteinPolynomial ℝ (m + 1) k.succ).derivative =
        ((m + 1 : ℕ) : ℝ[X]) * (Polynomial.C (c k.succ) * bernsteinPolynomial ℝ m k -
          Polynomial.C (c k.succ) * bernsteinPolynomial ℝ m (k + 1)) := fun k ↦ by
    simp only [Fin.val_succ, bernsteinPolynomial.derivative_succ_aux ℝ m k]; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hshift : ∑ k : Fin (m + 1), Polynomial.C (c k.succ) * bernsteinPolynomial ℝ m (k + 1) =
      ∑ k : Fin m, Polynomial.C (c k.castSucc.succ) * bernsteinPolynomial ℝ m (k + 1) := by
    rw [Fin.sum_univ_castSucc]; simp [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self m)]
  have hcast : ∑ k : Fin (m + 1), Polynomial.C (c k.castSucc) * bernsteinPolynomial ℝ m k =
      Polynomial.C (c 0) * bernsteinPolynomial ℝ m 0 +
        ∑ k : Fin m, Polynomial.C (c k.castSucc.succ) * bernsteinPolynomial ℝ m (k + 1) := by
    rw [Fin.sum_univ_succ]; simp [Fin.val_succ]
  rw [hshift, show Polynomial.C (c 0) * (-((m + 1 : ℕ) : ℝ[X]) * bernsteinPolynomial ℝ m 0) =
      ((m + 1 : ℕ) : ℝ[X]) * (-(Polynomial.C (c 0) * bernsteinPolynomial ℝ m 0)) by ring, ← mul_add]
  congr 1; simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib]; rw [hcast]; abel

/-- Uniform polynomial approximation of a continuous monotone function on `[a, b]` using rescaled
Bernstein polynomials, preserving nonnegative derivatives, monotonicity, and endpoint bounds
`h a ≤ p_n x ≤ h b`. -/
theorem exists_polynomial_seq_monotoneOn {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Icc a b)) (hh_mono : MonotoneOn h (Set.Icc a b)) :
    ∃ p : ℕ → ℝ[X],
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Set.Icc a b, |(p n).eval x - h x| < ε) ∧
      (∀ n : ℕ, ∀ x ∈ Set.Icc a b, 0 ≤ deriv (fun y ↦ (p n).eval y) x) ∧
      (∀ n : ℕ, MonotoneOn (fun y ↦ (p n).eval y) (Set.Icc a b)) ∧
      (∀ n : ℕ, ∀ x ∈ Set.Icc a b, h a ≤ (p n).eval x ∧ (p n).eval x ≤ h b) := by
  let p := bernsteinPolyRescaled a b h
  let φ : C(unitInterval, ℝ) :=
    ⟨fun t : unitInterval ↦ h (a + (t : ℝ) * (b - a)), hh_cont.comp_continuous
      (continuous_const.add (continuous_subtype_val.mul continuous_const))
      (fun t ↦ rescaled_mem_Icc hab t.2)⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  have hderiv_nonneg : ∀ n : ℕ, ∀ x ∈ Set.Icc a b, 0 ≤ deriv (fun y ↦ (p n).eval y) x := by
    intro n x hx; rw [Polynomial.deriv]
    cases n with
    | zero => simp [p, bernsteinPolyRescaled, bernsteinPolynomial]
    | succ m =>
      let q : ℝ[X] := ∑ k : Fin (m + 2), Polynomial.C
        (h (a + ((k : ℝ) / ((m + 1 : ℕ) : ℝ)) * (b - a))) * bernsteinPolynomial ℝ (m + 1) k
      have hlin : (Polynomial.C ((b - a)⁻¹) * (Polynomial.X - Polynomial.C a)).derivative =
          Polynomial.C ((b - a)⁻¹) := by simp [Polynomial.derivative_mul, Polynomial.derivative_sub]
      change 0 ≤
        (q.comp (Polynomial.C ((b - a)⁻¹) * (Polynomial.X - Polynomial.C a))).derivative.eval x
      rw [Polynomial.derivative_comp, hlin, Polynomial.eval_mul, Polynomial.eval_C]
      refine mul_nonneg (inv_nonneg.mpr hba.le) ?_
      simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_X, q, derivative_sum_bernsteinPolynomial, Polynomial.eval_natCast,
        Polynomial.eval_finsetSum]
      refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun k _ ↦ mul_nonneg
        (sub_nonneg.mpr (hh_mono (rescaled_mem_Icc hab (bernstein.z k.castSucc).2)
          (rescaled_mem_Icc hab (bernstein.z k.succ).2) ?_))
        (bernstein_nonneg (n := m) (ν := k)
          (x := ⟨(b - a)⁻¹ * (x - a), unitInterval_mem_of_mem_Icc hab hx⟩)))
      simpa [bernstein.z] using mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (by simp : ((k.castSucc : ℕ) : ℝ) ≤ ((k.succ : ℕ) : ℝ))
        (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))) hba.le
  refine ⟨p, ?_, hderiv_nonneg, ?_, ?_⟩
  · intro ε hε; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (bernsteinApproximation_uniform φ) ε hε
    refine ⟨N, fun n hn x hx ↦ ?_⟩
    rw [eval_bernsteinPolyRescaled_eq hab hh_cont n hx]
    let tI : unitInterval := ⟨(b - a)⁻¹ * (x - a), unitInterval_mem_of_mem_Icc hab hx⟩
    have hφt : φ tI = h x := by
      dsimp [φ, tI]; rw [mul_comm (b - a)⁻¹ _, mul_assoc, inv_mul_cancel₀ hba.ne', mul_one,
        add_sub_cancel]
    exact (le_of_eq (by rw [hφt, Real.dist_eq])).trans_lt
      ((ContinuousMap.dist_apply_le_dist tI).trans_lt (hN n hn))
  · exact fun n ↦ monotoneOn_of_deriv_nonneg (convex_Icc a b) (p n).continuous.continuousOn
      (p n).differentiable.differentiableOn fun x hx ↦ hderiv_nonneg n x (interior_subset hx)
  · intro n x hx
    rw [eval_bernsteinPolyRescaled_eq hab hh_cont n hx, bernsteinApproximation.apply]
    let tI : unitInterval := ⟨(b - a)⁻¹ * (x - a), unitInterval_mem_of_mem_Icc hab hx⟩
    have hprob : ∑ k : Fin (n + 1), bernstein n k tI = 1 := bernstein.probability n tI
    refine ⟨(le_of_eq (by rw [← Finset.sum_mul, hprob, one_mul])).trans
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (hh_mono ⟨le_rfl, hab.le⟩ (rescaled_mem_Icc hab (bernstein.z k).2)
          (by linarith [mul_nonneg (bernstein.z k).2.1 hba.le])) bernstein_nonneg),
      (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (hh_mono (rescaled_mem_Icc hab (bernstein.z k).2) ⟨hab.le, le_rfl⟩ (by
          have h1 := mul_le_mul_of_nonneg_right (bernstein.z k).2.2 hba.le
          rw [one_mul] at h1; linarith))
        bernstein_nonneg).trans_eq (by rw [← Finset.sum_mul, hprob, one_mul])⟩

/-- Uniform polynomial approximation of a continuous antitone function on `[a, b]` using rescaled
Bernstein polynomials, preserving nonpositive derivatives, antitonicity, and endpoint bounds
`h b ≤ p_n x ≤ h a`. -/
theorem exists_polynomial_seq_antitoneOn {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Icc a b)) (hh_anti : AntitoneOn h (Set.Icc a b)) :
    ∃ p : ℕ → ℝ[X],
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Set.Icc a b, |(p n).eval x - h x| < ε) ∧
      (∀ n : ℕ, ∀ x ∈ Set.Icc a b, deriv (fun y ↦ (p n).eval y) x ≤ 0) ∧
      (∀ n : ℕ, AntitoneOn (fun y ↦ (p n).eval y) (Set.Icc a b)) ∧
      (∀ n : ℕ, ∀ x ∈ Set.Icc a b, h b ≤ (p n).eval x ∧ (p n).eval x ≤ h a) := by
  obtain ⟨q, hconv, hderiv, _, hbounds⟩ :=
    exists_polynomial_seq_monotoneOn hab hh_cont.neg hh_anti.neg
  refine ⟨fun n ↦ -q n, ?_, ?_, ?_, ?_⟩
  · intro ε hε; obtain ⟨N, hN⟩ := hconv ε hε
    refine ⟨N, fun n hn x hx ↦ ?_⟩
    rw [Polynomial.eval_neg, show -(q n).eval x - h x = -((q n).eval x - (-h) x) by
      simp [sub_eq_add_neg]; ring, abs_neg]
    exact hN n hn x hx
  · intro n x hx
    simp only [Polynomial.eval_neg, deriv.fun_neg, neg_nonpos]; exact hderiv n x hx
  · refine fun n ↦ antitoneOn_of_deriv_nonpos (convex_Icc a b) (-q n).continuous.continuousOn
      (-q n).differentiable.differentiableOn fun x hx ↦ ?_
    simp only [Polynomial.eval_neg, deriv.fun_neg, neg_nonpos]
    exact hderiv n x (interior_subset hx)
  · intro n x hx; obtain ⟨hl, hu⟩ := hbounds n x hx
    simp only [Pi.neg_apply, Polynomial.eval_neg] at hl hu ⊢; exact ⟨by linarith, by linarith⟩

/-! ### $C^1$ monotone-derivative Van der Corput lemma -/

private lemma const_sign_of_abs_ge {f : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b) (hm : 0 < m)
    (hf : ContinuousOn f (Set.Icc a b)) (hge : ∀ x ∈ Set.Icc a b, m ≤ |f x|) :
    (∀ x ∈ Set.Icc a b, m ≤ f x) ∨ (∀ x ∈ Set.Icc a b, f x ≤ -m) := by
  rcases le_abs'.mp (hge a ⟨le_rfl, hab⟩) with ha | ha
  · right; intro x hx; rcases le_abs'.mp (hge x hx) with hx' | hx'
    · exact hx'
    · exfalso
      obtain ⟨c, hcm, hce⟩ := intermediate_value_Icc hx.1 (hf.mono (Set.Icc_subset_Icc_right hx.2))
        ((⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (f a) (f x)))
      have := hge c ⟨hcm.1, hcm.2.trans hx.2⟩; rw [hce, abs_zero] at this; linarith
  · left; intro x hx; rcases le_abs'.mp (hge x hx) with hx' | hx'
    · exfalso
      obtain ⟨c, hcm, hce⟩ := intermediate_value_Icc' hx.1 (hf.mono (Set.Icc_subset_Icc_right hx.2))
        ((⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (f x) (f a)))
      have := hge c ⟨hcm.1, hcm.2.trans hx.2⟩; rw [hce, abs_zero] at this; linarith
    · exact hx'

private lemma norm_cexp_I_mul_sub_le (ξ u v : ℝ) :
    ‖Complex.exp (((ξ * u : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((ξ * v : ℝ) : ℂ) * Complex.I)‖ ≤ |ξ| * |u - v| := by
  let φ : ℝ → ℂ := fun t ↦ Complex.exp (((ξ * t : ℝ) : ℂ) * Complex.I)
  have hderiv : ∀ t : ℝ, HasDerivAt φ (φ t * ((ξ : ℂ) * Complex.I)) t := fun t ↦
    ((by simpa only [mul_one] using (hasDerivAt_id' t).const_mul ξ :
      HasDerivAt (fun s : ℝ ↦ ξ * s) ξ t).ofReal_comp.mul_const Complex.I).cexp
  have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖φ t * ((ξ : ℂ) * Complex.I)‖ ≤ |ξ| := fun t _ ↦ by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  simpa [φ, Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ ↦ (hderiv t).hasDerivWithinAt) hbound (Set.mem_univ v) (Set.mem_univ u)

private lemma exists_poly_approx_for_vdc {f' : ℝ → ℝ} {a b lam : ℝ} (hab : a < b)
    (hlam : 0 < lam) (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf'_mono : MonotoneOn f' (Set.Icc a b) ∨ AntitoneOn f' (Set.Icc a b))
    (hf'_ge : ∀ x ∈ Set.Icc a b, lam ≤ |f' x|) :
    ∃ p : ℕ → ℝ[X],
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Set.Icc a b, |(p n).eval x - f' x| < ε) ∧
      (∀ n : ℕ, (∀ x ∈ Set.Icc a b, 0 ≤ (p n).derivative.eval x) ∨
        (∀ x ∈ Set.Icc a b, (p n).derivative.eval x ≤ 0)) ∧
      (∀ n : ℕ, ∀ x ∈ Set.Icc a b, lam ≤ |(p n).eval x|) := by
  rcases hf'_mono with hmono | hanti
  · obtain ⟨p, hconv, hderiv, _, hbounds⟩ := exists_polynomial_seq_monotoneOn hab hf'_cont hmono
    refine ⟨p, hconv, fun n ↦ Or.inl fun x hx ↦ by simpa [Polynomial.deriv] using hderiv n x hx,
      fun n x hx ↦ ?_⟩
    rcases const_sign_of_abs_ge hab.le hlam hf'_cont hf'_ge with hpos | hneg
    · exact (hpos a ⟨le_rfl, hab.le⟩).trans ((hbounds n x hx).1.trans (le_abs_self _))
    · exact (le_neg.mpr ((hbounds n x hx).2.trans (hneg b ⟨hab.le, le_rfl⟩))).trans (neg_le_abs _)
  · obtain ⟨p, hconv, hderiv, _, hbounds⟩ := exists_polynomial_seq_antitoneOn hab hf'_cont hanti
    refine ⟨p, hconv, fun n ↦ Or.inr fun x hx ↦ by simpa [Polynomial.deriv] using hderiv n x hx,
      fun n x hx ↦ ?_⟩
    rcases const_sign_of_abs_ge hab.le hlam hf'_cont hf'_ge with hpos | hneg
    · exact (hpos b ⟨hab.le, le_rfl⟩).trans ((hbounds n x hx).1.trans (le_abs_self _))
    · exact (le_neg.mpr ((hbounds n x hx).2.trans (hneg a ⟨le_rfl, hab.le⟩))).trans (neg_le_abs _)

/-- **First-derivative Van der Corput lemma for $C^1$ phases with monotone derivative**
(general `oscillatoryIntervalIntegral` form): for $a \le b$, $\xi \neq 0$, $\lambda > 0$,
$f$ with continuous monotone or antitone derivative $|f'| \ge \lambda$ on $[a, b]$, and $g$ with
interval-integrable derivative $g'$,
$\left\|\int_a^b e^{i \xi f(x)} g(x) \, dx\right\| \le \frac{2}{|\xi| \lambda}
\left(\|g(b)\| + \int_a^b \|g'(x)\| \, dx\right)$. -/
theorem norm_oscillatoryIntervalIntegral_le_of_monotoneOn_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f f' : ℝ → ℝ} {g g' : ℝ → E} {ξ lam a b : ℝ} (hab : a ≤ b) (hξ : ξ ≠ 0) (hlam : 0 < lam)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf'_mono : MonotoneOn f' (Set.Icc a b) ∨ AntitoneOn f' (Set.Icc a b))
    (hf'_ge : ∀ x ∈ Set.Icc a b, lam ≤ |f' x|) (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg'_int : IntervalIntegrable g' volume a b) :
    ‖oscillatoryIntervalIntegral f g ξ a b‖ ≤
      (2 / (|ξ| * lam)) * (‖g b‖ + ∫ x in a..b, ‖g' x‖) := by
  rcases hab.eq_or_lt with rfl | hlt
  · rw [oscillatoryIntervalIntegral_same, norm_zero, intervalIntegral.integral_same, add_zero]
    positivity
  obtain ⟨p, hp_conv, hp_deriv_sign, hp_ge⟩ :=
    exists_poly_approx_for_vdc hlt hlam hf'_cont hf'_mono hf'_ge
  have hf_cont : ContinuousOn f (Set.Icc a b) :=
    fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt
  let M : ℝ := max (sSup ((fun x ↦ ‖g x‖) '' Set.Icc a b)) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_ge : ∀ x ∈ Set.Icc a b, ‖g x‖ ≤ M := fun x hx ↦
    (le_csSup (isCompact_Icc.bddAbove_image hg_cont.norm) ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hba : 0 < b - a := sub_pos.mpr hlt; have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  let δ : ℝ := ε / (2 * |ξ| * (b - a) ^ 2 * M)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := hp_conv δ hδ_pos
  let F : ℝ → ℝ := fun x ↦ f a + ∫ t in a..x, (p N).eval t
  have hF_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt F ((p N).eval x) x := fun x _ ↦
    (intervalIntegral.integral_hasDerivAt_right ((p N).continuous.intervalIntegrable a x)
      (p N).continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
      (p N).continuous.continuousAt).const_add (f a)
  have hF_bound := norm_oscillatoryIntervalIntegral_le_of_deriv_ge hab hξ hlam hF_deriv
    (fun x _ ↦ (p N).hasDerivAt x) ((p N).derivative.continuous.intervalIntegrable a b)
    (hp_ge N) (hp_deriv_sign N) hg hg'_int
  have hF_diff : ∀ x ∈ Set.Icc a b, |F x - f x| ≤ (b - a) * δ := fun x hx ↦ by
    have hsub : Set.Icc a x ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hx.2
    have hf'_int_x : IntervalIntegrable f' volume a x :=
      (hf'_cont.mono hsub).intervalIntegrable_of_Icc hx.1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hf t (hsub (Set.uIcc_of_le hx.1 ▸ ht))) hf'_int_x
    rw [show F x - f x = ∫ t in a..x, ((p N).eval t - f' t) by
      rw [intervalIntegral.integral_sub ((p N).continuous.intervalIntegrable a x) hf'_int_x, hftc]
      dsimp [F]; ring, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_).trans
      ((mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
                                      exact sub_le_sub_right hx.2 a) hδ_pos.le).trans_eq
        (mul_comm _ _))
    rw [Set.uIoc_of_le hx.1] at ht; exact (hN N le_rfl t (hsub (Set.Ioc_subset_Icc_self ht))).le
  have hint : ∀ {ϕ : ℝ → ℝ}, ContinuousOn ϕ (Set.Icc a b) → IntervalIntegrable
      (fun x ↦ Complex.exp (((ξ * ϕ x : ℝ) : ℂ) * Complex.I) • g x) volume a b := fun hϕ ↦
    ContinuousOn.intervalIntegrable_of_Icc hab ((Complex.continuous_exp.comp_continuousOn
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul hϕ)).mul continuousOn_const)).smul hg_cont)
  have hdiff_int : ‖oscillatoryIntervalIntegral f g ξ a b -
      oscillatoryIntervalIntegral F g ξ a b‖ ≤ ε := by
    simp only [oscillatoryIntervalIntegral_def]
    rw [← intervalIntegral.integral_sub (hint hf_cont)
      (hint fun x hx ↦ (hF_deriv x hx).continuousAt.continuousWithinAt)]
    have hpt : ∀ x ∈ Set.uIoc a b, ‖Complex.exp (((ξ * f x : ℝ) : ℂ) * Complex.I) • g x -
        Complex.exp (((ξ * F x : ℝ) : ℂ) * Complex.I) • g x‖ ≤ |ξ| * ((b - a) * δ) * M :=
      fun x hx ↦ by
        rw [Set.uIoc_of_le hab] at hx; have hxIcc := Set.Ioc_subset_Icc_self hx
        rw [← sub_smul, norm_smul]
        exact mul_le_mul ((norm_cexp_I_mul_sub_le ξ (f x) (F x)).trans (mul_le_mul_of_nonneg_left
          (by simpa [abs_sub_comm] using hF_diff x hxIcc) hξ_pos.le))
          (hM_ge x hxIcc) (norm_nonneg _) (by positivity)
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans (by
      rw [abs_of_pos hba]; dsimp [δ]; have : |ξ| ≠ 0 := hξ_pos.ne'
      have : b - a ≠ 0 := hba.ne'; have : M ≠ 0 := hM_pos.ne'; field_simp; linarith)
  calc ‖oscillatoryIntervalIntegral f g ξ a b‖
      = ‖oscillatoryIntervalIntegral F g ξ a b + (oscillatoryIntervalIntegral f g ξ a b -
          oscillatoryIntervalIntegral F g ξ a b)‖ := by congr 1; abel
    _ ≤ (2 / (|ξ| * lam)) * (‖g b‖ + ∫ x in a..b, ‖g' x‖) + ε :=
        (norm_add_le _ _).trans (add_le_add hF_bound hdiff_int)

/-- **First-derivative Van der Corput lemma for $C^1$ phases with monotone derivative**
(unit-amplitude `oscillatoryIntervalIntegral` specialization). -/
theorem norm_oscillatoryIntervalIntegral_one_le_of_monotoneOn_deriv
    {f f' : ℝ → ℝ} {ξ lam a b : ℝ} (hab : a ≤ b) (hξ : ξ ≠ 0) (hlam : 0 < lam)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf'_mono : MonotoneOn f' (Set.Icc a b) ∨ AntitoneOn f' (Set.Icc a b))
    (hf'_ge : ∀ x ∈ Set.Icc a b, lam ≤ |f' x|) :
    ‖oscillatoryIntervalIntegral f (fun _ ↦ (1 : ℂ)) ξ a b‖ ≤ 2 / (|ξ| * lam) := by
  simpa using norm_oscillatoryIntervalIntegral_le_of_monotoneOn_deriv
    (g := fun _ ↦ (1 : ℂ)) (g' := fun _ ↦ (0 : ℂ)) hab hξ hlam hf hf'_cont hf'_mono hf'_ge
    (fun _ _ ↦ hasDerivAt_const _ (1 : ℂ)) intervalIntegrable_const

/-! ### Explicit `exp (±i f(x))` forms and `sSup` bounds -/

private lemma integral_cexp_neg_I_eq_oscillatory {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : ℝ → ℝ) (g : ℝ → E) (a b : ℝ) :
    ∫ x in a..b, Complex.exp (-Complex.I * (f x : ℂ)) • g x =
      oscillatoryIntervalIntegral f g (-1) a b := by
  rw [oscillatoryIntervalIntegral_def]; congr 1 with x; congr 2; push_cast; ring

private lemma integral_cexp_I_eq_oscillatory {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℝ → ℝ) (g : ℝ → E) (a b : ℝ) :
    ∫ x in a..b, Complex.exp (Complex.I * (f x : ℂ)) • g x =
      oscillatoryIntervalIntegral f g 1 a b := by
  rw [oscillatoryIntervalIntegral_def]; congr 1 with x; congr 2; push_cast; ring

private lemma two_div_le_four_div_sSup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g g' : ℝ → E} {lam a b : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) :
    (2 / lam) * (‖g b‖ + ∫ x in a..b, ‖g' x‖) ≤
      4 * (sSup ((fun x ↦ ‖g x‖) '' Set.Icc a b) + ∫ x in a..b, ‖g' x‖) / lam := by
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt
  have hgb := le_csSup (isCompact_Icc.bddAbove_image hg_cont.norm) ⟨b, ⟨hab, le_rfl⟩, rfl⟩
  have hint_nn : 0 ≤ ∫ x in a..b, ‖g' x‖ :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _
  calc (2 / lam) * (‖g b‖ + ∫ x in a..b, ‖g' x‖)
      ≤ (4 / lam) * (sSup ((fun x ↦ ‖g x‖) '' Set.Icc a b) + ∫ x in a..b, ‖g' x‖) :=
        mul_le_mul (div_le_div_of_nonneg_right (by norm_num) hlam.le)
          (add_le_add hgb le_rfl) (add_nonneg (norm_nonneg _) hint_nn) (by positivity)
    _ = 4 * (sSup ((fun x ↦ ‖g x‖) '' Set.Icc a b) + ∫ x in a..b, ‖g' x‖) / lam := by ring

section ExponentialForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {f f' : ℝ → ℝ} {g g' : ℝ → E} {lam a b : ℝ}

/-- $C^1$ monotone-derivative Van der Corput bound (`-Complex.I` phase, $2/\lambda$ form). -/
theorem norm_integral_cexp_neg_I_mul_le_of_monotoneOn_deriv (hab : a ≤ b) (hlam : 0 < lam)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf'_mono : MonotoneOn f' (Set.Icc a b) ∨ AntitoneOn f' (Set.Icc a b))
    (hf'_ge : ∀ x ∈ Set.Icc a b, lam ≤ |f' x|)
    (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x) (hg'_int : IntervalIntegrable g' volume a b) :
    ‖∫ x in a..b, Complex.exp (-Complex.I * (f x : ℂ)) • g x‖ ≤
      (2 / lam) * (‖g b‖ + ∫ x in a..b, ‖g' x‖) := by
  rw [integral_cexp_neg_I_eq_oscillatory]
  simpa using norm_oscillatoryIntervalIntegral_le_of_monotoneOn_deriv
    hab (by norm_num : (-1 : ℝ) ≠ 0) hlam hf hf'_cont hf'_mono hf'_ge hg hg'_int

/-- Corollary of `norm_integral_cexp_neg_I_mul_le_of_monotoneOn_deriv` under `ContinuousOn g'`. -/
theorem norm_integral_cexp_neg_I_mul_le_of_monotoneOn_deriv_of_continuousOn (hab : a ≤ b)
    (hlam : 0 < lam) (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf'_mono : MonotoneOn f' (Set.Icc a b) ∨ AntitoneOn f' (Set.Icc a b))
    (hf'_ge : ∀ x ∈ Set.Icc a b, lam ≤ |f' x|) (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Set.Icc a b)) :
    ‖∫ x in a..b, Complex.exp (-Complex.I * (f x : ℂ)) • g x‖ ≤
      (2 / lam) * (‖g b‖ + ∫ x in a..b, ‖g' x‖) :=
  norm_integral_cexp_neg_I_mul_le_of_monotoneOn_deriv hab hlam hf hf'_cont hf'_mono hf'_ge hg
    (hg'_cont.intervalIntegrable_of_Icc hab)

/-- $C^1$ monotone-derivative Van der Corput bound (`-Complex.I` phase, $4/\lambda$ `sSup` form). -/
theorem norm_integral_cexp_neg_I_mul_le_sSup_of_monotoneOn_deriv (hab : a ≤ b) (hlam : 0 < lam)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf'_mono : MonotoneOn f' (Set.Icc a b) ∨ AntitoneOn f' (Set.Icc a b))
    (hf'_ge : ∀ x ∈ Set.Icc a b, lam ≤ |f' x|) (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg'_int : IntervalIntegrable g' volume a b) :
    ‖∫ x in a..b, Complex.exp (-Complex.I * (f x : ℂ)) • g x‖ ≤
      4 * (sSup ((fun x ↦ ‖g x‖) '' Set.Icc a b) + ∫ x in a..b, ‖g' x‖) / lam :=
  (norm_integral_cexp_neg_I_mul_le_of_monotoneOn_deriv
    hab hlam hf hf'_cont hf'_mono hf'_ge hg hg'_int).trans (two_div_le_four_div_sSup hab hlam hg)

/-- Corollary of `norm_integral_cexp_neg_I_mul_le_sSup_of_monotoneOn_deriv` under
`ContinuousOn g'`. -/
theorem norm_integral_cexp_neg_I_mul_le_sSup_of_monotoneOn_deriv_of_continuousOn (hab : a ≤ b)
    (hlam : 0 < lam) (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf'_mono : MonotoneOn f' (Set.Icc a b) ∨ AntitoneOn f' (Set.Icc a b))
    (hf'_ge : ∀ x ∈ Set.Icc a b, lam ≤ |f' x|) (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg'_cont : ContinuousOn g' (Set.Icc a b)) :
    ‖∫ x in a..b, Complex.exp (-Complex.I * (f x : ℂ)) • g x‖ ≤
      4 * (sSup ((fun x ↦ ‖g x‖) '' Set.Icc a b) + ∫ x in a..b, ‖g' x‖) / lam :=
  norm_integral_cexp_neg_I_mul_le_sSup_of_monotoneOn_deriv hab hlam hf hf'_cont hf'_mono hf'_ge hg
    (hg'_cont.intervalIntegrable_of_Icc hab)

/-- $C^1$ monotone-derivative Van der Corput bound (`+Complex.I` phase, $2/\lambda$ form). -/
theorem norm_integral_cexp_I_mul_le_of_monotoneOn_deriv (hab : a ≤ b) (hlam : 0 < lam)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf'_mono : MonotoneOn f' (Set.Icc a b) ∨ AntitoneOn f' (Set.Icc a b))
    (hf'_ge : ∀ x ∈ Set.Icc a b, lam ≤ |f' x|) (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg'_int : IntervalIntegrable g' volume a b) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (f x : ℂ)) • g x‖ ≤
      (2 / lam) * (‖g b‖ + ∫ x in a..b, ‖g' x‖) := by
  rw [integral_cexp_I_eq_oscillatory]
  simpa using norm_oscillatoryIntervalIntegral_le_of_monotoneOn_deriv
    hab one_ne_zero hlam hf hf'_cont hf'_mono hf'_ge hg hg'_int

/-- $C^1$ monotone-derivative Van der Corput bound (`+Complex.I` phase, $4/\lambda$ `sSup` form). -/
theorem norm_integral_cexp_I_mul_le_sSup_of_monotoneOn_deriv (hab : a ≤ b) (hlam : 0 < lam)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf'_mono : MonotoneOn f' (Set.Icc a b) ∨ AntitoneOn f' (Set.Icc a b))
    (hf'_ge : ∀ x ∈ Set.Icc a b, lam ≤ |f' x|) (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg'_int : IntervalIntegrable g' volume a b) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (f x : ℂ)) • g x‖ ≤
      4 * (sSup ((fun x ↦ ‖g x‖) '' Set.Icc a b) + ∫ x in a..b, ‖g' x‖) / lam :=
  (norm_integral_cexp_I_mul_le_of_monotoneOn_deriv
    hab hlam hf hf'_cont hf'_mono hf'_ge hg hg'_int).trans (two_div_le_four_div_sSup hab hlam hg)

end ExponentialForms

/-- Unit-amplitude specialization ($g \equiv 1$, `-Complex.I` phase). -/
theorem norm_integral_cexp_neg_I_mul_le_of_monotoneOn_deriv_one {f f' : ℝ → ℝ} {lam a b : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf'_mono : MonotoneOn f' (Set.Icc a b) ∨ AntitoneOn f' (Set.Icc a b))
    (hf'_ge : ∀ x ∈ Set.Icc a b, lam ≤ |f' x|) :
    ‖∫ x in a..b, Complex.exp (-Complex.I * (f x : ℂ))‖ ≤ 2 / lam := by
  simpa using norm_integral_cexp_neg_I_mul_le_of_monotoneOn_deriv (g := fun _ ↦ (1 : ℂ))
    (g' := fun _ ↦ (0 : ℂ)) hab hlam hf hf'_cont hf'_mono hf'_ge
    (fun _ _ ↦ hasDerivAt_const _ (1 : ℂ)) intervalIntegrable_const

/-- Unit-amplitude specialization ($g \equiv 1$, `+Complex.I` phase). -/
theorem norm_integral_cexp_I_mul_le_of_monotoneOn_deriv_one {f f' : ℝ → ℝ} {lam a b : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam) (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Set.Icc a b))
    (hf'_mono : MonotoneOn f' (Set.Icc a b) ∨ AntitoneOn f' (Set.Icc a b))
    (hf'_ge : ∀ x ∈ Set.Icc a b, lam ≤ |f' x|) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (f x : ℂ))‖ ≤ 2 / lam := by
  simpa using norm_integral_cexp_I_mul_le_of_monotoneOn_deriv (g := fun _ ↦ (1 : ℂ))
    (g' := fun _ ↦ (0 : ℂ)) hab hlam hf hf'_cont hf'_mono hf'_ge
    (fun _ _ ↦ hasDerivAt_const _ (1 : ℂ)) intervalIntegrable_const

/-! ### Positive and sharpness witnesses -/

/-- **Positive fractional-power witness on `[1, 2]`**: for $f(x) = t x^{3/2}$ ($t \ne 0$),
$\left\|\int_1^2 e^{-i t x^{3/2}} \, dx\right\| \le \frac{4}{3 |t|}$. -/
theorem norm_integral_cexp_neg_I_mul_rpow_three_halves_le {t : ℝ} (ht : t ≠ 0) :
    ‖∫ x in (1 : ℝ)..2, Complex.exp (-Complex.I * ((t * x ^ (3 / 2 : ℝ) : ℝ) : ℂ))‖ ≤
      4 / (3 * |t|) := by
  let f' : ℝ → ℝ := fun x ↦ t * ((3 / 2 : ℝ) * x ^ (3 / 2 - 1 : ℝ))
  have hf : ∀ x ∈ Set.Icc (1 : ℝ) 2, HasDerivAt (fun y : ℝ ↦ t * y ^ (3 / 2 : ℝ)) (f' x) x :=
    fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl (by linarith [hx.1]))).const_mul t
  have hf'_cont : ContinuousOn f' (Set.Icc (1 : ℝ) 2) := ContinuousOn.mul continuousOn_const
    (ContinuousOn.mul continuousOn_const
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by linarith [hx.1])))
  have hf'_mono : MonotoneOn f' (Set.Icc (1 : ℝ) 2) ∨ AntitoneOn f' (Set.Icc (1 : ℝ) 2) := by
    rcases le_or_gt 0 t with ht0 | ht0
    · exact Or.inl fun x hx y _ hxy ↦ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith [hx.1]) hxy (by norm_num)) (by norm_num)) ht0
    · exact Or.inr fun x hx y _ hxy ↦ mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith [hx.1]) hxy (by norm_num)) (by norm_num)) ht0.le
  have hf'_ge : ∀ x ∈ Set.Icc (1 : ℝ) 2, (3 / 2 : ℝ) * |t| ≤ |f' x| := fun x hx ↦ by
    have hx1 : 1 ≤ x ^ (3 / 2 - 1 : ℝ) := Real.one_le_rpow hx.1 (by norm_num)
    dsimp [f']; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      abs_of_pos (Real.rpow_pos_of_pos (by linarith [hx.1]) _)]; nlinarith [abs_nonneg t]
  have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht
  exact (norm_integral_cexp_neg_I_mul_le_of_monotoneOn_deriv_one (by norm_num : (1 : ℝ) ≤ 2)
    (by positivity : 0 < (3 / 2 : ℝ) * |t|) hf hf'_cont hf'_mono hf'_ge).trans_eq
    (by field_simp; norm_num)

private lemma hasDerivAt_nonC2Phase (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y + (max (y - 3 / 2) 0) ^ 2 / 2) (1 + max (x - 3 / 2) 0) x := by
  rcases lt_trichotomy x (3 / 2 : ℝ) with hlt | rfl | hgt
  · rw [max_eq_right (sub_nonpos.mpr hlt.le), add_zero]
    exact (hasDerivAt_id' x).congr_of_eventuallyEq (by
      filter_upwards [eventually_lt_nhds hlt] with y hy
      simp [max_eq_right (sub_nonpos.mpr hy.le)])
  · rw [max_eq_right (sub_self (3 / 2 : ℝ)).le, add_zero, ← hasDerivWithinAt_univ,
      ← Set.Iic_union_Ici (a := (3 / 2 : ℝ))]
    refine HasDerivWithinAt.union ((hasDerivWithinAt_id (3 / 2 : ℝ) _).congr_of_mem
        (fun y hy ↦ by simp [max_eq_right (sub_nonpos.mpr hy)]) Set.self_mem_Iic) ?_
    have h2 := (((hasDerivWithinAt_id (3 / 2 : ℝ) (Set.Ici (3 / 2))).sub_const
        (3 / 2)).pow 2).div_const 2
    have hd : HasDerivWithinAt (fun y : ℝ ↦ y + (y - 3 / 2) ^ 2 / 2)
        1 (Set.Ici (3 / 2)) (3 / 2) := by
      simpa using (hasDerivWithinAt_id (3 / 2 : ℝ) (Set.Ici (3 / 2))).fun_add h2
    exact hd.congr_of_mem (fun y hy ↦ by simp [max_eq_left (sub_nonneg.mpr hy)]) Set.self_mem_Ici
  · rw [max_eq_left (sub_nonneg.mpr hgt.le)]
    have hd : HasDerivAt (fun y : ℝ ↦ y + (y - 3 / 2) ^ 2 / 2) (1 + (x - 3 / 2)) x := by
      simpa [mul_comm] using (hasDerivAt_id' x).fun_add
        ((((hasDerivAt_id' x).sub_const (3 / 2)).pow 2).div_const 2)
    exact hd.congr_of_eventuallyEq (by
      filter_upwards [eventually_gt_nhds hgt] with y hy
      simp [max_eq_left (sub_nonneg.mpr hy.le)])

/-- **Non-$C^2$ separation witness**: `x ↦ 1 + max (x - 3/2) 0` is not differentiable at
`3/2 ∈ [1, 2]`, so $C^2$ Van der Corput theorems do not apply. -/
theorem not_differentiableAt_deriv_nonC2_witness :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ 1 + max (x - 3 / 2) 0) (3 / 2) := by
  intro hdiff
  have h1 : deriv (fun x : ℝ ↦ 1 + max (x - 3 / 2) 0) (3 / 2) = 1 :=
    (uniqueDiffOn_Ici _ _ Set.self_mem_Ici).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt <|
      ((hasDerivWithinAt_id (3 / 2 : ℝ) _).sub_const (1 / 2 : ℝ)).congr_of_mem
        (fun y hy ↦ by dsimp only [id]; rw [max_eq_left (sub_nonneg.mpr hy)]; ring) Set.self_mem_Ici
  have h0 : deriv (fun x : ℝ ↦ 1 + max (x - 3 / 2) 0) (3 / 2) = 0 :=
    (uniqueDiffOn_Iic _ _ Set.self_mem_Iic).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt <|
      (hasDerivWithinAt_const (3 / 2 : ℝ) _ (1 : ℝ)).congr_of_mem
        (fun y hy ↦ by rw [max_eq_right (sub_nonpos.mpr hy), add_zero]) Set.self_mem_Iic
  linarith

/-- **Positive genuinely non-$C^2$ witness on `[1, 2]`**: for $f(x) = t (x + \frac{1}{2}
\max(x - 3/2, 0)^2)$ ($t \ne 0$), $f \in C^1([1, 2]) \setminus C^2([1, 2])$ satisfies
$\left\|\int_1^2 e^{-i f(x)} \, dx\right\| \le \frac{2}{|t|}$. -/
theorem norm_integral_cexp_neg_I_mul_nonC2_le {t : ℝ} (ht : t ≠ 0) :
    ‖∫ x in (1 : ℝ)..2, Complex.exp (-Complex.I *
      ((t * (x + (max (x - 3 / 2) 0) ^ 2 / 2) : ℝ) : ℂ))‖ ≤ 2 / |t| := by
  have hf : ∀ x ∈ Set.Icc (1 : ℝ) 2, HasDerivAt (fun y : ℝ ↦ t * (y + (max (y - 3 / 2) 0) ^ 2 / 2))
      (t * (1 + max (x - 3 / 2) 0)) x := fun x _ ↦ (hasDerivAt_nonC2Phase x).const_mul t
  have hf'_mono : MonotoneOn (fun x : ℝ ↦ t * (1 + max (x - 3 / 2) 0)) (Set.Icc (1 : ℝ) 2) ∨
      AntitoneOn (fun x : ℝ ↦ t * (1 + max (x - 3 / 2) 0)) (Set.Icc (1 : ℝ) 2) := by
    have hbase : Monotone fun x : ℝ ↦ 1 + max (x - 3 / 2) 0 :=
      fun x y hxy ↦ add_le_add_right (max_le_max (sub_le_sub_right hxy _) le_rfl) _
    rcases le_or_gt 0 t with ht0 | ht0
    · exact Or.inl fun x _ y _ hxy ↦ mul_le_mul_of_nonneg_left (hbase hxy) ht0
    · exact Or.inr fun x _ y _ hxy ↦ mul_le_mul_of_nonpos_left (hbase hxy) ht0.le
  have hf'_ge : ∀ x ∈ Set.Icc (1 : ℝ) 2, |t| ≤ |t * (1 + max (x - 3 / 2) 0)| := fun x _ ↦ by
    have hge1 : 1 ≤ 1 + max (x - 3 / 2) 0 := by linarith [le_max_right (x - 3 / 2) 0]
    rw [abs_mul, abs_of_pos (zero_lt_one.trans_le hge1)]
    exact le_mul_of_one_le_right (abs_nonneg t) hge1
  exact norm_integral_cexp_neg_I_mul_le_of_monotoneOn_deriv_one (by norm_num : (1 : ℝ) ≤ 2)
    (abs_pos.mpr ht) hf (by fun_prop) hf'_mono hf'_ge

/-- **Flat-phase sharpness witness**: when $f \equiv 0$, the integral on $[1, 2]$ has norm $1$. -/
theorem norm_integral_cexp_neg_I_mul_zero_phase :
    ‖∫ _x in (1 : ℝ)..2, Complex.exp (-Complex.I * ((0 : ℝ) : ℂ))‖ = 1 := by norm_num

/-- **Flat-phase non-decay witness**: without a derivative lower bound $\lambda > 0$, the flat
phase $f \equiv 0$ yields a constant integral $1 \not\to 0$ as frequency $t \to \infty$. -/
theorem not_tendsto_integral_cexp_neg_I_mul_zero_phase :
    ¬ Filter.Tendsto (fun t : ℝ ↦ ∫ _x in (1 : ℝ)..2, Complex.exp (-Complex.I * ((t * 0 : ℝ) : ℂ)))
      Filter.atTop (𝓝 0) := by
  have heq : (fun t : ℝ ↦ ∫ _x in (1 : ℝ)..2, Complex.exp (-Complex.I * ((t * 0 : ℝ) : ℂ))) =
      fun _ ↦ (1 : ℂ) := by ext t; norm_num
  rw [heq]; exact fun h ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

end MeasureTheory
